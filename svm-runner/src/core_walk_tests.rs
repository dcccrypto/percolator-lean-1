//! Core on the real virtual machine: a random walk. Prices, trades, keepers, takeovers, closings and ends of markets
//! in any order. After every step the vault holds what is recorded. Every kind of step must have worked a number of
//! times, or the walk shows nothing about it.
use super::*;
use crate::world::*;

/// How often each kind of step worked.
#[derive(Default, Debug)]
struct Count {
    trades: u32,
    takeovers: u32,
    broke_closed: u32,
    /// A trade or Op 13 left a record without contracts, because its gain is not paid yet.
    flat_with_a_gain: u32,
    dust_cleared: u32,
    winding_down_cleared: u32,
    markets_ended: u32,
}

struct Walk {
    w: World,
    /// The open markets. A market that has ended is replaced by a new one.
    markets: [Address; 3],
    rising: [bool; 3],
    /// They trade with little margin.
    small: Vec<Owner>,
    /// They hold a few millionths of a contract.
    tiny: Vec<Owner>,
    /// They take the other side of every trade.
    large: Vec<Owner>,
    /// They take positions over.
    takers: Vec<Owner>,
    seed: u64,
    count: Count,
}

fn new_market(w: &mut World) -> Address {
    let m = w.market();
    w.donate(DEPOSIT_BUFFER, m, 5_000 * U);
    w.donate(DEPOSIT_INSURANCE, m, 10 * U); // so little that many gains have to wait
    m
}

/// Both are settled, as far as anybody can. False if one is broke.
fn settle(w: &mut World, a: &Owner, b: &Owner) -> bool {
    let mut fine = true;
    // what the second pays can be the gain of the first
    for o in [a, b, a, b] {
        fine &= w.send(w.whole_portfolio_ix(vec![10], o.pfl), &[]).is_ok();
    }
    fine
}

/// Whoever is settled is never told that their records are out of date.
fn worked(sent: &Sent, settled: bool) -> bool {
    if let (Err(error), true) = (sent, settled) {
        assert!(!error.contains("InvalidAccountData"), "both are settled: {error}");
    }
    sent.is_ok()
}

impl Walk {
    fn new() -> Self {
        let mut w = World::new();
        let markets = [(); 3].map(|_| new_market(&mut w));
        let mut owners = |n: usize, money: u64| -> Vec<Owner> { (0..n).map(|_| w.owner(money)).collect() };
        let (small, tiny) = (owners(6, 150 * U), owners(4, 10 * U));
        let (large, takers) = (owners(2, 50_000 * U), owners(2, 20_000 * U));
        let (rising, seed, count) = ([true; 3], 0x9E37_79B9_7F4A_7C15 ^ crate::twin_walk::seed().wrapping_mul(0xD134_2543_DE82_EF95), Count::default());
        Walk { w, markets, rising, small, tiny, large, takers, seed, count }
    }

    fn any(&mut self, n: usize) -> usize {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        (self.seed >> 11) as usize % n
    }

    fn step(&mut self) {
        let (at, i, j) = (self.any(3), self.any(6), self.any(2));
        let m = self.markets[at];
        match self.any(20) {
            0..=3 => self.new_prices(1),
            4 => self.new_prices(8),
            5..=8 => {
                let units = (self.any(150) as u64 + 1) * U / 10;
                self.trade(m, i, j, units);
            }
            9 => {
                // rather somebody who waits for a gain
                let waits = self.find(|w, o, m| w.units(o, m) > 0 && w.of_position(o, m, "posPnl") > 0);
                let (i, m) = waits.unwrap_or((i, m));
                self.leave(m, i, j);
            }
            10 => self.a_little(m, i % 4, j),
            11 if self.any(2) == 0 => self.w.keeper_if(),
            11 | 12 => {
                let ix = self.w.whole_portfolio_ix(vec![12], self.small[i].pfl);
                self.count.broke_closed += self.w.send(ix, &[]).is_ok() as u32;
            }
            13 => self.clear(m),
            14 if self.any(15) == 0 => self.start_the_end(at),
            14 => self.end(at),
            15 => self.more_money(i),
            _ => {
                // rather somebody whose lock is not full
                let short = |w: &World, o: &Owner, m| w.of_position(o, m, "lockedMm") < w.of_position(o, m, "cachedMm");
                let (i, m) = self.find(short).unwrap_or((i, m));
                self.take_over(m, i, j);
            }
        }
        self.w.check();
    }

    /// A small owner and one of their positions for which `wanted` holds, if there is one.
    fn find(&self, wanted: impl Fn(&World, &Owner, Address) -> bool) -> Option<(usize, Address)> {
        let all = (0..self.small.len()).flat_map(|i| self.markets.map(|m| (i, m)));
        all.into_iter().find(|(i, m)| wanted(&self.w, &self.small[*i], *m))
    }

    fn new_prices(&mut self, times: usize) {
        for _ in 0..times {
            self.w.wait(2);
            for at in 0..3 {
                let old = self.w.of_market(self.markets[at], "markPrice");
                let step = self.any((old * MAX_MOVE_BPS / 10_000) as usize + 1) as u64;
                self.rising[at] ^= self.any(30) == 0; // a trend lasts for about thirty prices
                let new = if self.rising[at] { old + step } else { old - step };
                let _ = self.w.price_if(self.markets[at], new); // refused in a market that winds down
            }
        }
    }

    fn trade(&mut self, m: Address, i: usize, j: usize, units: u64) {
        let buys = self.any(2) == 0;
        let (o, other) = (&self.small[i], &self.large[j]);
        let settled = settle(&mut self.w, o, other);
        let (a, b) = if buys { (o, other) } else { (other, o) };
        self.count.trades += worked(&self.w.trade(m, a, b, units), settled) as u32;
    }

    /// A small owner or a taker closes a position.
    fn leave(&mut self, m: Address, i: usize, j: usize) {
        let (o, other) = (if i < 4 { &self.small[i] } else { &self.takers[i - 4] }, &self.large[j]);
        let settled = settle(&mut self.w, o, other);
        let (units, long) = (self.w.units(o, m), self.w.of_position(o, m, "side") == 1);
        if units == 0 {
            return;
        }
        let (a, b) = if long { (other, o) } else { (o, other) };
        if worked(&self.w.trade(m, a, b, units), settled) {
            self.count.trades += 1;
            let waits = self.w.units(o, m) == 0 && self.w.of_position(o, m, "posPnl") > 0;
            self.count.flat_with_a_gain += waits as u32;
        }
    }

    /// One to three millionths of a contract. After a cut of its side such a position is dust.
    fn a_little(&mut self, m: Address, i: usize, j: usize) {
        let (units, buys) = (self.any(3) as u64 + 1, self.any(2) == 0);
        let (o, other) = (&self.tiny[i], &self.large[j]);
        let settled = settle(&mut self.w, o, other);
        let (a, b) = if buys { (o, other) } else { (other, o) };
        worked(&self.w.trade(m, a, b, units), settled);
    }

    /// Op 13 for everybody in this market.
    fn clear(&mut self, m: Address) {
        let ends = self.w.of_market(m, "status") == WINDING_DOWN;
        for pfl in self.w.portfolios.clone() {
            if self.w.position(pfl, m).is_none() {
                continue;
            }
            let _ = self.w.send(self.w.whole_portfolio_ix(vec![10], pfl), &[]);
            if self.w.position(pfl, m).is_some() && self.w.send(self.w.clear_ix(m, pfl), &[]).is_ok() {
                let count = if ends { &mut self.count.winding_down_cleared } else { &mut self.count.dust_cleared };
                *count += 1;
                self.count.flat_with_a_gain += self.w.position(pfl, m).is_some() as u32;
            }
            self.w.check();
        }
    }

    /// The price of one market dies, and anybody starts its end. The other markets get their price again.
    fn start_the_end(&mut self, at: usize) {
        if self.markets.iter().any(|m| self.w.of_market(*m, "status") != ACTIVE) {
            return;
        }
        self.w.wait(MAX_STALENESS + 1);
        self.w.send(self.w.market_ix(START_WIND_DOWN, self.markets[at]), &[]).unwrap();
        self.new_prices(1);
    }

    /// Closes what is left in a market that winds down, ends it, pays the claims and opens a new market.
    fn end(&mut self, at: usize) {
        let m = self.markets[at];
        if self.w.of_market(m, "status") != WINDING_DOWN || self.any(4) != 0 {
            return;
        }
        for pfl in self.w.portfolios.clone() {
            let _ = self.w.send(self.w.whole_portfolio_ix(vec![12], pfl), &[]);
        }
        self.clear(m);
        self.w.send(self.w.market_ix(RESOLVE, m), &[]).unwrap();
        for pfl in self.w.portfolios.clone() {
            if self.w.position(pfl, m).is_some() {
                self.w.send(self.w.claim_ix(m, pfl), &[]).unwrap();
            }
        }
        self.markets[at] = new_market(&mut self.w);
        self.count.markets_ended += 1;
    }

    fn more_money(&mut self, i: usize) {
        let (w, o) = (&mut self.w, &self.small[i]);
        if w.money(o) < 20 * U && w.markets_of(o.pfl).is_empty() {
            let tok = create_tok_acc(&mut w.svm, &w.mint, &o.kp.pubkey(), 100 * U);
            w.send(w.pay_ix(DEPOSIT, o.pfl, o.kp.pubkey(), tok, 100 * U), &[&o.kp]).unwrap();
        }
    }

    /// A takeover touches no pot and nobody else.
    fn take_over(&mut self, m: Address, i: usize, j: usize) {
        let asked = if self.any(2) == 0 { u64::MAX } else { (self.any(30) as u64 + 1) * U / 10 };
        let (w, o, taker) = (&mut self.w, &self.small[i], &self.takers[j]);
        // in a market that winds down nobody is taken over
        let settled = settle(w, o, taker) && w.of_market(m, "status") == ACTIVE;
        let mut others = w.portfolios.clone();
        others.retain(|p| *p != o.pfl && *p != taker.pfl);
        others.extend(w.markets.iter().filter(|x| **x != m));
        let state = |w: &World| -> (Vec<Vec<u8>>, u64) {
            let pots = ["realizedPool", "insurance", "insFronted", "buffer", "rewardAccrued"];
            let pots: Vec<u8> = pots.iter().flat_map(|p| w.of_market(m, p).to_le_bytes()).collect();
            let all = others.iter().map(|a| w.data(*a)).chain([pots]).collect();
            (all, w.money(o) + w.money(taker))
        };
        let before = state(w);
        let sent = w.send(w.takeover_ix(m, o.pfl, taker, asked), &[&taker.kp]);
        if worked(&sent, settled) {
            assert!(state(w) == before, "a takeover touches something else");
            self.count.takeovers += 1;
        }
    }
}

#[test]
fn random_steps() {
    let mut walk = Walk::new();
    for _ in 0..crate::twin_walk::steps(4_000) {
        walk.step();
    }
    println!("       [core] random steps: {:?}", walk.count);
    let n = &walk.count;
    if crate::twin_walk::seed() != 0 || crate::twin_walk::steps(0) != 0 { return; }
    for (what, worked, least) in [
        ("trades", n.trades, 200),
        ("takeovers", n.takeovers, 30),
        ("closings of broke positions", n.broke_closed, 5),
        ("records that wait for a gain", n.flat_with_a_gain, 10),
        ("dust cleared", n.dust_cleared, 5),
        ("positions cleared at the end of a market", n.winding_down_cleared, 30),
        ("markets ended", n.markets_ended, 3),
    ] {
        assert!(worked >= least, "only {worked} {what}");
    }
}
