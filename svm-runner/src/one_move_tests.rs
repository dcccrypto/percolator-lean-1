//! Op 2: a market at the least initial margin it takes, and one largest step against a new short.
use crate::world::*;
use crate::new_market::Terms;

fn dollars(x: u64) -> f64 {
    x as f64 / U as f64
}

/// A position of 100 contracts at $100, opened with exactly the initial margin, then one largest step against it.
/// Returns (takeover worked, money before the takeover, money after, contracts left, one-move loss).
fn one_move(im: u64, mm: u64, mv: u64, fee: u64, short: bool) -> (bool, u64, u64, u64) {
    let mut w = World::new();
    let terms = Terms { im_bps: im, mm_bps: mm, max_move_bps: mv, liq_fee_bps: fee, min_mm: 1, ..w.terms() };
    let m = w.market_with(&terms);
    let alice = w.owner(10_000 * U * im / 10_000);
    let bob = w.owner(100_000 * U);
    let carol = w.owner(100_000 * U);
    if short {
        w.trade(m, &bob, &alice, 100 * U).unwrap();
    } else {
        w.trade(m, &alice, &bob, 100 * U).unwrap();
    }
    w.wait(2);
    let new = if short { PRICE + PRICE * mv / 10_000 } else { PRICE - PRICE * mv / 10_000 };
    w.price(m, new);
    // A takeover settles nothing: everybody is refreshed first.
    w.keeper();
    let before = w.money(&alice);
    let took = w.takeover(m, &alice, &carol).is_ok();
    let after = w.money(&alice);
    w.check();
    (took, before, after, w.units(&alice, m))
}

#[test]
fn one_move_short() {
    // (im, mm, move, fee): the first three have im = mm + move, the least that Op 2 takes
    for (im, mm, mv, fee) in [(1100, 1000, 100, 50), (1100, 1000, 100, 460), (3400, 2900, 500, 50), (7250, 6250, 1000, 25)] {
        let (took, before, after, left) = one_move(im, mm, mv, fee, true);
        eprintln!(
            "short im={im} mm={mm} move={mv} fee={fee}: taken over={took}, money ${} -> ${} (cost ${}), contracts left {}",
            dollars(before), dollars(after), dollars(before - after), dollars(left)
        );
        assert!(took);
        let (took_long, ..) = one_move(im, mm, mv, fee, false);
        assert!(!took_long, "control: the long survives");
        let need = mm + mv + (mm * mv).div_ceil(10_000);
        let (took_fixed, ..) = one_move(need, mm, mv, fee, true);
        assert!(!took_fixed, "control: with the second-order term the short survives (im={need})");
        let (took_less, ..) = one_move(need - 1, mm, mv, fee, true);
        eprintln!("  smallest im that protects the short: {need}; at {} taken over={took_less}", need - 1);
    }
}

/// How much can the owner lose to one step? Terms at the edge of what Op 2 takes, and what a full takeover costs.
#[test]
fn one_move_range() {
    for (mm, mv, fee) in [(600, 100, 1), (1000, 100, 50), (2000, 300, 200), (5000, 500, 1000), (8000, 1000, 500)] {
        let im = mm + mv;
        let (took, before, after, left) = one_move(im, mm, mv, fee, true);
        eprintln!(
            "im={im} mm={mm} move={mv} fee={fee}: taken over={took}, cost ${} on $10,000, contracts left {}",
            dollars(before - after), dollars(left)
        );
    }
    // the terms of the example history, Core/Proofs/StoryBegin.lean: IM 60%, MM 50%, step 8%
    let (took, before, after, _) = one_move(6000, 5000, 800, 50, true);
    eprintln!("StoryBegin terms: new short taken over={took}, cost ${}", dollars(before - after));
    assert!(took);
    assert!(!one_move(6200, 5000, 800, 50, true).0, "at 62% it survives");
}
