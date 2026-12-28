//! Random calls through the PropAmm and a limit book, takeovers, closings of broke portfolios and refreshes, with one to
//! eight markets, for `twin`.
use super::*;
use crate::amm::*;
use crate::new_market::Terms;
use crate::world::*;

pub(crate) fn seed() -> u64 { std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0) }
/// All money and all quantities times SCALE: from 1,000 on, products pass 2^32 and 2^64.
pub(crate) fn scaled() -> u64 { U * std::env::var("SCALE").ok().and_then(|s| s.parse().ok()).unwrap_or(1) }
pub(crate) fn steps(plain: u64) -> u64 { std::env::var("STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(plain) }

struct Dice(u64);
impl Dice {
    fn any(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
}

fn walk(n: usize, salt: u64) {
    let u = scaled();
    let mut d = Dice((seed() + 1).wrapping_mul(0xA076_1D64_78BD_642F) ^ salt);
    let mut worked = std::collections::BTreeMap::<&str, (u32, u32)>::new();
    let mut left = steps(1_500);
    while left > 0 {
        let mut w = World::new();
        let bps = [0, 5, 10, 37][d.any(4)];
        let terms = Terms { trade_fee_bps: bps, funding_cfg: [0, 100 << 32, pack_funding_cfg(3, 1, 20, 50)][d.any(3)], ..w.terms() };
        let markets: Vec<Address> = (0..n).map(|_| w.market_with(&terms)).collect();
        for m in &markets { w.donate(DEPOSIT_BUFFER, *m, 300 * u); w.donate(DEPOSIT_INSURANCE, *m, 20 * u); }
        let amm = prop_amm(&mut w, 5_000 * u, &markets);
        let program = Address::new_unique();
        w.svm.add_program(program, &elf("limit_book.so")).unwrap();
        let book = limit_book(&mut w, program, 5_000 * u);
        let small: Vec<Owner> = (0..3).map(|_| w.owner((60 + d.any(200) as u64) * u)).collect();
        let (taker, large) = (w.owner(10_000 * u), w.owner(20_000 * u));
        let mut rising = vec![true; n];
        for _ in 0..left.min(250) {
            left -= 1;
            let (m, o) = (markets[d.any(n)], &small[d.any(3)]);
            // sometimes nearly as much as their money allows
            let money = w.of_portfolio(o.pfl, "capital");
            let most = (money as u128 * 9 * U as u128 / w.of_market(m, "markPrice") as u128) as u64;
            let units = if d.any(3) > 0 && most > u / 10 { most * (60 + d.any(45) as u64) / 100 } else {
                (1 + d.any(300) as u64) * u / 100 + d.any(3) as u64 };
            let (what, sent) = match d.any(16) {
                0..=2 => {
                    let long = d.any(3) == 0;
                    for _ in 0..if long { 8 + d.any(12) } else { 1 + d.any(4) } {
                        w.wait(1 + d.any(3) as u64);
                        for i in 0..n {
                            let old = w.of_market(markets[i], "markPrice");
                            let most = (old * MAX_MOVE_BPS / 10_000) as usize;
                            let step = if long { most - d.any(most / 4) } else { d.any(most + 1) } as u64;
                            rising[i] ^= d.any(if long { 60 } else { 15 }) == 0;
                            let _ = w.price_if(markets[i], if rising[i] { old + step } else { old - step });
                        }
                    }
                    ("prices", Ok((0, 0)))
                }
                3..=6 => {
                    let mut asks = vec![];
                    for x in &markets {
                        if *x == m || d.any(3) == 0 {
                            let mark = w.of_market(*x, "markPrice");
                            let buys = d.any(2) == 0;
                            let near = d.any(4) == 0;
                            let limit = match (buys, near) { (true, true) => mark + mark / 180, (false, true) => mark - mark / 180,
                                (true, false) => 10 * mark, (false, false) => 1 };
                            asks.push(Ask { mkt: *x, buys, units: units + d.any(9) as u64, limit, only_reduces: d.any(5) == 0 });
                        }
                    }
                    for p in [o.pfl, amm.owner.pfl] { let _ = w.send(w.whole_portfolio_ix(vec![10], p), &[]); }
                    ("fill by the PropAmm", fill(&mut w, &amm, o, &asks))
                }
                7 => {
                    let mark = w.of_market(m, "markPrice");
                    let buys = d.any(2) == 0;
                    let price = if d.any(2) == 0 { mark } else { mark + d.any(1_000_000) as u64 };
                    rest(&mut w, &book, m, buys, units * 2, price);
                    for p in [o.pfl, book.owner.pfl] { let _ = w.send(w.whole_portfolio_ix(vec![10], p), &[]); }
                    let ask = if buys { sell(m, units) } else { buy(m, units) };
                    let ix = fill_ix(&w, &book, o, &[ask]);
                    ("fill by the book", w.send(ix, &[&o.kp]))
                }
                8 | 9 => {
                    for p in [o.pfl, large.pfl] { let _ = w.send(w.whole_portfolio_ix(vec![10], p), &[]); }
                    let order = Order { price: if d.any(3) == 0 { w.of_market(m, "markPrice") + d.any(100_000) as u64 } else { 0 },
                        buyer_only_reduces: d.any(6) == 0, seller_only_reduces: d.any(6) == 0, ..Order::of(m, units) };
                    let (a, b) = if d.any(2) == 0 { (o, &large) } else { (&large, o) };
                    ("trade", w.send(w.trades_ix(a, b, &[order]), &[&a.kp, &b.kp]))
                }
                10..=12 => {
                    for p in [o.pfl, taker.pfl] { let _ = w.send(w.whole_portfolio_ix(vec![10], p), &[]); }
                    let held = w.markets_of(o.pfl);
                    let m = if held.is_empty() { m } else { held[d.any(held.len())] };
                    let most = if d.any(2) == 0 { u64::MAX } else { units };
                    ("takeover", w.send(w.takeover_ix(m, o.pfl, &taker, most), &[&taker.kp]))
                }
                13 => ("closing", w.send(w.whole_portfolio_ix(vec![12], o.pfl), &[])),
                14 => ("refresh", w.send(w.whole_portfolio_ix(vec![10], o.pfl), &[])),
                _ => {
                    let money = w.of_portfolio(o.pfl, "capital");
                    if money < 20 * u {
                        let tok = create_tok_acc(&mut w.svm, &w.mint, &o.kp.pubkey(), 80 * u);
                        ("deposit", w.send(w.pay_ix(DEPOSIT, o.pfl, o.kp.pubkey(), tok, 80 * u), &[&o.kp]))
                    } else { ("withdrawal", w.withdraw(o, money / (1 + d.any(9) as u64))) }
                }
            };
            let e = worked.entry(what).or_default();
            if sent.is_ok() { e.0 += 1 } else { e.1 += 1 }
        }
    }
    println!("WALK {n} markets, worked and refused: {worked:?}");
}

#[test] fn walk_1() { walk(1, 1); }
#[test] fn walk_2() { walk(2, 2); }
#[test] fn walk_4() { walk(4, 4); }
#[test] fn walk_8() { walk(8, 8); }
