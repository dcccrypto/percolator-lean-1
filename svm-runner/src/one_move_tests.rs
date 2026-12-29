//! Op 2: with the least initial margin that a market may have, a new position survives one largest step against it.
use super::*;
use crate::new_market::{ix_new_market, Terms};
use crate::world::*;

/// Alice opens 100 contracts at $100 with exactly the initial margin. Then the price takes one step against her.
/// Is part of the position taken over?
fn taken_after_one_move(terms: &Terms, short: bool) -> bool {
    let mut w = World::new();
    let m = w.market_with(terms);
    let (alice, bob, carol) = (w.owner(U * terms.im_bps), w.owner(100_000 * U), w.owner(100_000 * U));
    let (buyer, seller) = if short { (&bob, &alice) } else { (&alice, &bob) };
    w.trade(m, buyer, seller, 100 * U).unwrap();
    w.wait(2);
    let step = PRICE * terms.max_move_bps / 10_000;
    w.price(m, if short { PRICE + step } else { PRICE - step });
    w.keeper();
    let before = w.money(&alice);
    let taken = w.takeover(m, &alice, &carol).is_ok();
    assert!(taken || w.money(&alice) == before);
    w.check();
    taken
}

#[test]
fn a_new_position_survives_one_move() {
    // maintenance margin, largest step, takeover fee, and the least initial margin
    for (mm_bps, max_move_bps, liq_fee_bps, least) in
        [(1_000, 100, 50, 1_110), (1_000, 100, 460, 1_110), (2_900, 500, 50, 3_545), (6_250, 1_000, 25, 7_875)]
    {
        let terms = |w: &World, im_bps| Terms { im_bps, mm_bps, max_move_bps, liq_fee_bps, min_mm: 1, ..w.terms() };
        let mut w = World::new();
        let less = terms(&w, least - 1);
        let market = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
        let ix = ix_new_market(w.core, w.dex, market.pubkey(), w.mint, w.admin.pubkey(), &less);
        assert!(w.send(ix, &[&market]).is_err(), "one less is refused");
        for short in [false, true] {
            assert!(!taken_after_one_move(&terms(&w, least), short), "{mm_bps} {max_move_bps} short {short}");
        }
    }
}
