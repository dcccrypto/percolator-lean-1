//! #478, a search. Eve and her friends have two markets of their own with hostile terms and a borrowed purse. In one
//! slot they do up to twelve random things. A find: one of them holds a new position in `btc` with less money than its
//! initial margin, the purse is full again, and together they have as much money as before. `SECONDS`, `THREADS` and `SEED` from the environment.
use super::*;
use crate::borrowed_margin_tests::search::Op::*;

const FRIENDS: usize = 7;
const PURSE: u64 = 1_000_000 * U;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn to(&mut self, n: usize) -> usize {
        ((self.next() >> 33) % n as u64) as usize
    }
    fn of<T: Copy>(&mut self, all: &[T]) -> T {
        all[self.to(all.len())]
    }
}

#[derive(Clone, Copy, Debug)]
enum Op {
    Pot(u8, usize, u64),          // pay into or out of a pot of a market of theirs
    Fees(usize),
    Put(usize, u64),
    Take(usize),                  // all that Op 7 lets out
    Btc(usize, u64, bool),
    Own(usize, usize, usize, u64, i64), // market, buyer, seller, units, price in parts of the band
    Pass(usize, usize, u64),      // a position in `btc` from one friend to another
    Refresh(usize),
    Broke(usize),
    Clear(usize, usize),
    Claim(usize, usize),
    Resolve(usize),
    Price(usize, bool),
    Over(bool, usize, usize, usize), // takeover: `btc` or their market
    PayLoser(usize, u64),         // pay into a portfolio and refresh it
    Flash(usize, usize),          // insurance for one refresh of a friend, and out again
}

struct Gang {
    w: World,
    btc: Address,
    own: [Address; 2],
    f: Vec<Owner>,
    bob: Owner,
    purse: Address,
}

fn copy(o: &Owner) -> Owner {
    Owner { kp: o.kp.insecure_clone(), ..*o }
}

impl Gang {
    fn new(r: &mut Rng) -> Gang {
        let mut w = World::new();
        // the program looks at who signed, not at the signature
        w.svm = std::mem::take(&mut w.svm).with_sigverify(false);
        let btc = w.market();
        let bob = w.owner(1_000_000 * U);
        let f: Vec<Owner> = (0..FRIENDS).map(|i| w.owner(if i < 3 { 1_000 * U } else { 100 * U })).collect();
        let eve = f[0].kp.pubkey();
        let own = [0, 1].map(|_| {
            let (im, mm, liq, fee, step) = r.of(&[(1_000, 500, 50, 0, 75), (1_000, 500, 0, 1_000, 75),
                (9_920, 8_610, 0, 0, 1_310), (10_000, 5_000, 100, 1_000, 800), (2_000, 1_900, 1_000, 0, 100)]);
            let key = |yes: usize| if yes > 0 { eve } else { NOBODY };
            let terms = Terms {
                im_bps: im, mm_bps: mm, liq_fee_bps: liq, trade_fee_bps: fee, max_move_bps: step,
                min_mm: r.of(&[1, 1, 300 * U]), max_front_bps: r.of(&[10_000, 10_000, 5_000, 0]),
                insurance_auth: key(r.to(3)), buffer_auth: key(r.to(2)), reward_recipient: eve, ..w.terms()
            };
            w.market_with(&terms)
        });
        let purse = create_tok_acc(&mut w.svm, &w.mint, &eve, PURSE);
        Gang { w, btc, own, f, bob, purse }
    }

    fn copy(&self) -> Gang {
        let w = &self.w;
        let w = World {
            svm: w.svm.clone(), payer: w.payer.insecure_clone(), admin: w.admin.insecure_clone(),
            markets: w.markets.clone(), portfolios: w.portfolios.clone(), used: vec![], inner: vec![], ..*w
        };
        Gang { w, f: self.f.iter().map(copy).collect(), bob: copy(&self.bob), ..*self }
    }

    fn units_for(&self, m: Address, money: u64) -> u64 {
        let (price, im) = (self.w.of_market(m, "markPrice"), self.w.of_market(m, "imBps"));
        (money as u128 * 10_000 * U as u128 / im as u128 / price as u128) as u64
    }

    fn some_op(&self, r: &mut Rng) -> Op {
        let money = [10 * U, 100 * U, 500 * U, 1_000 * U, 1_900 * U, 3_000 * U, 10_000 * U];
        let (m, a, b) = (r.to(2), r.to(FRIENDS), r.to(FRIENDS));
        match r.to(36) {
            0..=3 => {
                let owed = self.w.of_market(self.own[m], "totalPosPnl");
                let other = r.of(&money);
                Pot(DEPOSIT_INSURANCE, m, r.of(&[owed, owed, owed * 9 / 10, other]).max(1))
            }
            4..=6 => Pot(WITHDRAW_INSURANCE, m, 0),
            7 => Pot(DEPOSIT_BUFFER, m, r.of(&money)),
            8 => Pot(WITHDRAW_BUFFER, m, 0),
            9 => Fees(m),
            10 | 11 => Put(a, r.of(&money)),
            12 | 13 => Take(a),
            14..=18 => {
                let who = r.to(3);
                let waits: u64 = self.own.iter().map(|m| self.w.of_position(&self.f[who], *m, "posPnl")).sum();
                let has = self.w.money(&self.f[who]).saturating_sub(self.w.of_portfolio(self.f[who].pfl, "totalIm"));
                // what main lets such a gain count for, with all insurance and without it
                let counts = |pots: &[&str]| self.own.iter().map(|m| {
                    let of = |name: &str| self.w.of_market(*m, name);
                    let (gain, owed) = (self.w.of_position(&self.f[who], *m, "posPnl"), of("totalPosPnl"));
                    let there = pots.iter().map(|p| of(p)).sum::<u64>().min(owed);
                    if owed == 0 { 0 } else { (gain as u128 * there as u128 / owed as u128) as u64 }
                }).sum::<u64>();
                let (all, cash) = (counts(&["realizedPool", "insurance"]), counts(&["realizedPool"]));
                let n = r.of(&[has, has + all, has + all, has + cash, has + waits, has / 2]);
                Btc(who, self.units_for(self.btc, n).max(1), r.to(4) > 0)
            }
            19 | 20 => {
                let has = self.w.money(&self.f[a]).min(self.w.money(&self.f[b]));
                let held = self.w.units(&self.f[b], self.own[m]);
                let n = r.of(&[self.units_for(self.own[m], has), held, held, held / 2, self.units_for(self.own[m], has / 2)]);
                Own(m, a, b, n.max(1), r.of(&[0, 0, 100, -100, 50, -50, 300, -300]))
            }
            21 => Pass(r.to(3), r.to(3), self.units_for(self.btc, r.of(&money))),
            22 | 23 => Refresh(a),
            24 => Broke(a),
            25 => Clear(m, a),
            26 => Claim(m, a),
            27 => Resolve(m),
            28 => Price(m, r.to(2) == 0),
            29 => Over(r.to(2) == 0, m, a, b),
            30..=32 => PayLoser(3 + r.to(4), r.of(&money)),
            _ => Flash(m, r.to(3)),
        }
    }

    fn act(&mut self, op: Op) -> bool {
        match op {
            PayLoser(a, n) => return self.act(Put(a, n)) & self.act(Refresh(a)),
            Flash(m, a) => {
                let owed = self.w.of_market(self.own[m], "totalPosPnl");
                return self.act(Pot(DEPOSIT_INSURANCE, m, owed.max(1))) & self.act(Refresh(a))
                    & self.act(Pot(WITHDRAW_INSURANCE, m, 0));
            }
            _ => {}
        }
        let (w, f, eve) = (&self.w, &self.f, self.f[0].kp.pubkey());
        let ix = match op {
            PayLoser(..) | Flash(..) => unreachable!(),
            Pot(op, m, n) => {
                let pot = if op == WITHDRAW_INSURANCE { "insurance" } else { "buffer" };
                let n = if n == 0 { w.of_market(self.own[m], pot) } else { n };
                w.pay_ix(op, self.own[m], eve, self.purse, n)
            }
            Fees(m) => ix_claim_reward(w.core, w.dex, self.own[m], eve, self.purse, w.mint, w.vault, TOKEN_PROGRAM_ID, 0),
            Put(a, n) => w.pay_ix(DEPOSIT, f[a].pfl, eve, self.purse, n),
            Take(a) => {
                let (money, margin) = (w.money(&f[a]), w.of_portfolio(f[a].pfl, "totalIm"));
                let free = w.of_portfolio(f[a].pfl, "capital").min(money.saturating_sub(margin));
                w.pay_ix(WITHDRAW, f[a].pfl, f[a].kp.pubkey(), self.purse, free)
            }
            Btc(a, n, buys) if buys => w.trade_ix(self.btc, &f[a], &self.bob, n, 0),
            Btc(a, n, _) => w.trade_ix(self.btc, &self.bob, &f[a], n, 0),
            Own(m, a, b, ..) if a == b || w.of_market(self.own[m], "markPrice") == 0 => return false,
            Own(m, a, b, n, part) => {
                let of = |name: &str| w.of_market(self.own[m], name) as i64;
                let mark = of("markPrice");
                let gap = mark * (of("imBps") - of("mmBps")) / 10_000 * part / 100;
                w.trade_ix(self.own[m], &f[a], &f[b], n, if part == 0 { 0 } else { (mark + gap).max(1) as u64 })
            }
            Pass(a, b, _) if a == b => return false,
            Pass(a, b, n) => w.trade_ix(self.btc, &f[a], &f[b], n.max(1), 0),
            Refresh(a) => w.whole_portfolio_ix(vec![10], f[a].pfl),
            Broke(a) => w.whole_portfolio_ix(vec![12], f[a].pfl),
            Clear(m, a) => w.clear_ix(self.own[m], f[a].pfl),
            Claim(m, a) if w.position(f[a].pfl, self.own[m]).is_none() => return false,
            Claim(m, a) => w.claim_ix(self.own[m], f[a].pfl),
            Resolve(m) => w.market_ix(RESOLVE, self.own[m]),
            Price(m, up) => {
                let (old, step) = (w.of_market(self.own[m], "markPrice"), w.of_market(self.own[m], "maxMoveBps"));
                let d = old * step / 10_000;
                ix_update_oracle(w.core, self.own[m], w.admin.pubkey(), if up { old + d } else { (old - d).max(1) })
            }
            Over(_, _, a, b) if a == b => return false,
            Over(btc, m, a, b) => w.takeover_ix(if btc { self.btc } else { self.own[m] }, f[a].pfl, &f[b], u64::MAX),
        };
        let all: Vec<Keypair> = self.f.iter().chain([&self.bob]).map(|o| &o.kp).chain([&self.w.admin])
            .filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey()))
            .map(|k| k.insecure_clone()).collect();
        self.w.send(ix, &all.iter().collect::<Vec<_>>()).is_ok()
    }

    /// Before the slot that counts: gains and losses in their markets that nobody has settled.
    fn before(&mut self, r: &mut Rng) {
        for _ in 0..2 + r.to(5) {
            let (m, a, b) = (r.to(2), r.to(3), 3 + r.to(4));
            let n = self.units_for(self.own[m], self.w.money(&self.f[b]) * 9 / 10);
            self.act(Own(m, a, b, n.max(1), 0));
        }
        let up = [r.to(4) > 0, r.to(4) > 0];
        for _ in 0..1 + r.to(30) {
            self.w.wait(2);
            self.w.price(self.btc, PRICE);
            for m in 0..2 {
                self.act(Price(m, up[m]));
            }
        }
        for _ in 0..r.to(6) {
            let op = match (r.to(3), r.to(2), r.to(FRIENDS)) {
                (0, _, a) => Refresh(a),
                (1, m, a) => {
                    let held = self.w.units(&self.f[a], self.own[m]);
                    let c = r.to(FRIENDS);
                    if a % 2 == 0 { Own(m, c, a, held.max(1), 0) } else { Own(m, a, c, held.max(1), 0) }
                }
                (_, m, _) => Pot(DEPOSIT_INSURANCE, m, 100 * U),
            };
            self.act(op);
        }
        // the winners are settled, their losers mostly not
        for a in 0..3 {
            self.act(Refresh(a));
        }
        if r.to(2) == 0 {
            self.w.wait(2);
            self.w.price(self.btc, PRICE);
        }
    }

    fn holds(&self) -> Vec<u64> {
        self.f[..].iter().map(|o| self.w.units(o, self.btc)).collect()
    }

    /// What a friend's new position in `btc` lacks of its initial margin, the largest of all friends.
    fn short(&self, held: &[u64]) -> u64 {
        let lacks = |(o, before): (&Owner, &u64)| {
            let units = self.w.units(o, self.btc);
            if units <= *before { 0 } else { (units / 10 * (PRICE / U)).saturating_sub(self.w.money(o)) }
        };
        self.f.iter().zip(held).map(lacks).max().unwrap()
    }

    /// Their money: the purse, and what is paid in all their portfolios. Not what is in the pots of their markets.
    fn theirs(&self) -> u64 {
        token_amount(&self.w.svm, &self.purse) + self.f.iter().map(|o| self.w.money(o)).sum::<u64>()
    }

    /// What lies in the pots of their markets, and gains of theirs that wait: `theirs` leaves it out.
    fn in_pots(&self) -> u64 {
        let pots = ["insurance", "buffer", "rewardAccrued", "realizedPool"];
        self.own.iter().map(|m| pots.iter().map(|p| self.w.of_market(*m, p)).sum::<u64>()).sum()
    }

    fn tell(&self, title: &str) {
        println!("  {title}: slot {}, purse {}, theirs {}, in pots {}", get_slot(&self.w.svm), token_amount(&self.w.svm, &self.purse) as i64
            - PURSE as i64, self.theirs() as i64 - PURSE as i64, self.in_pots());
        for m in self.own {
            let of = |n: &str| self.w.of_market(m, n);
            println!("    own: status {} since {}, insurance {}, lent {}, pool {}, owed {}, buffer {}, front {}, last price {}", of("status"),
                if world::has("Market", "windDownSlot") { of("windDownSlot") } else { 0 }, of("insurance"), of("insFronted"),
                of("realizedPool"), of("totalPosPnl"), of("buffer"), of("maxFrontBps"), of("lastOracleSlot"));
        }
        for (i, o) in self.f.iter().enumerate() {
            let gains = self.own.map(|m| (self.w.units(o, m), self.w.of_position(o, m, "posPnl")));
            println!("    {i}: money {}, margin {}, btc {}, own (units, unpaid) {gains:?}", self.w.money(o),
                self.w.of_portfolio(o.pfl, "totalIm"), self.w.units(o, self.btc));
        }
    }

    /// They take out all they can. True if the purse is full again, and not from money that one of them had before:
    /// together they have what they had.
    fn home(&mut self, had: u64) -> bool {
        for _ in 0..2 {
            for a in 0..FRIENDS {
                self.act(Refresh(a));
            }
        }
        for m in 0..2 {
            self.act(Pot(WITHDRAW_INSURANCE, m, 0));
            self.act(Pot(WITHDRAW_BUFFER, m, 0));
            self.act(Fees(m));
        }
        for a in 0..FRIENDS {
            self.act(Take(a));
        }
        token_amount(&self.w.svm, &self.purse) >= PURSE && self.theirs() + 100 >= had
    }
}

#[test]
#[ignore = "a search, run by hand"]
fn search() {
    let env = |name: &str, or: u64| std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(or);
    let (seconds, threads, seed) = (env("SECONDS", 50), env("THREADS", 3), env("SEED", 1));
    let trace = std::env::var("TRACE").is_ok();
    let run = move |t: u64| {
        let mut r = Rng((seed * 1_000 + t + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let end = std::time::Instant::now() + std::time::Duration::from_secs(seconds);
        // slots, calls that worked, slots with a new position, short of margin, finds
        let (mut n, mut first, mut worst) = ([0u64; 5], None, 0);
        while std::time::Instant::now() < end {
            let mut start = Gang::new(&mut r);
            start.before(&mut r);
            // without a gain that waits there is nothing to find on any program
            if !(0..3).any(|a| start.own.iter().any(|m| start.w.of_position(&start.f[a], *m, "posPnl") > 0)) {
                continue;
            }
            let (held, had) = (start.holds(), start.theirs());
            for _ in 0..60 {
                let mut g = start.copy();
                let mut done = vec![];
                for _ in 0..4 + r.to(9) {
                    let op = g.some_op(&mut r);
                    if g.act(op) {
                        done.push(op);
                    }
                }
                n[0] += 1;
                n[1] += done.len() as u64;
                n[2] += (g.holds().iter().zip(&held).any(|(now, was)| now > was)) as u64;
                // some atoms of rounding do not count
                let short = g.short(&held);
                if short > 100 {
                    n[3] += 1;
                    let end_ = trace.then(|| g.copy());
                    // money that stays in their pots behind the gain is no trick: only what is missing beyond it counts
                    if g.home(had) && g.short(&held) > g.in_pots() + 100 {
                        if let Some(e) = end_ {
                            println!("FIND short {short}: {done:?}");
                            start.tell("before the slot");
                            e.tell("after the calls");
                            g.tell("after they took out all they can");
                        }
                        n[4] += 1;
                        worst = worst.max(short);
                        if first.as_ref().map_or(true, |(_, d): &(u64, Vec<Op>)| done.len() < d.len()) {
                            first = Some((short, done));
                        }
                    }
                }
            }
        }
        (n, first, worst)
    };
    let all: Vec<_> = (0..threads).map(|t| std::thread::spawn(move || run(t))).collect();
    let all: Vec<_> = all.into_iter().map(|t| t.join().unwrap()).collect();
    let sum = |i: usize| all.iter().map(|(n, ..)| n[i]).sum::<u64>();
    println!("slots {}, calls that worked {}, slots that opened {}, short of initial margin {}, and the purse full again {}",
        sum(0), sum(1), sum(2), sum(3), sum(4));
    if let Some((short, ops)) = all.iter().filter_map(|(_, f, _)| f.as_ref()).min_by_key(|(_, d)| d.len()) {
        println!("shortest: short by {short}: {ops:?}");
    }
    println!("largest shortage {}", all.iter().map(|(.., w)| *w).max().unwrap());
}
