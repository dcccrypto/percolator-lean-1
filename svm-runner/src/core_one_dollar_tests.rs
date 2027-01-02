//! A takeover for one dollar: how much of a position goes when its lock lacks exactly $1.
use super::*;
use crate::new_market::{market_at, Terms};
use crate::world::*;

/// Alice is long $1,000 at `start` with $106, 5% maintenance margin, a takeover fee of 0.5% and `minMm`. The price falls
/// by 6%: she has $46 and needs $47. Bob asks for everything that is needed. Then the price comes back.
fn one_dollar(name: &str, start: u64, min_mm: u64) -> (u64, u64) {
    let mut w = World::new();
    let terms = Terms { min_mm, ..w.terms() };
    let (dex, mint) = (w.dex, w.mint);
    let btc = market_at(&mut w.svm, &w.payer, w.core, dex, mint, &w.admin, start, &terms);
    w.markets.push(btc);
    let size = (1_000 * U as u128 * U as u128 / start as u128) as u64;
    let (alice, carl, bob) = (w.owner(106 * U), w.owner(2_000 * U), w.owner(1_000 * U));
    w.trade(btc, &alice, &carl, size).unwrap();
    w.prices_without_keeper(&[(btc, start / 100 * 94)]);
    w.refresh(alice.pfl);
    w.refresh(bob.pfl);
    let lacks = w.of_position(&alice, btc, "cachedMm") - w.of_position(&alice, btc, "lockedMm");
    let before = w.money(&alice);
    w.takeover(btc, &alice, &bob).unwrap();
    let (left, took) = (w.units(&alice, btc), w.units(&bob, btc));
    let (a1, b1) = (w.money(&alice), w.money(&bob));
    w.prices_without_keeper(&[(btc, start)]);
    w.refresh(carl.pfl);
    w.refresh(alice.pfl);
    w.refresh(bob.pfl);
    let (a2, b2) = (w.money(&alice), w.money(&bob));
    let d = |x: u64| x as f64 / U as f64;
    println!(
        "STORY {name}: price {} -> {}, minMm {}: lock lacks {}, money {} | taken {:.6} of {:.6} ({:.1}%), left {:.6}, \
         fee {:.6}, Alice {:.6}, Bob {:.6} | price back: Alice {:.6}, Bob {:.6}",
        d(start), d(start / 100 * 94), d(min_mm), d(lacks), d(before), d(took), d(size),
        100.0 * took as f64 / size as f64, d(left), d(b1) - 1000.0, d(a1), d(b1), d(a2), d(b2)
    );
    w.check();
    (took, size)
}

#[test]
fn one_dollar_short() {
    let all = [
        ("usual", 100 * U, 2 * U),
        ("small minMm", 100 * U, U),
        ("dear coin", 10_000 * U, U),
        ("dear coin, usual minMm", 10_000 * U, 2 * U),
    ]
    .map(|(name, start, min_mm)| one_dollar(name, start, min_mm));
    for (took, size) in all {
        assert!(took * 20 < size, "one dollar is missing and {took} of {size} go");
    }
}
