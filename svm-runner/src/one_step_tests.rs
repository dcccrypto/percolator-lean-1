//! "No free ride" (#457) in a market whose takeover fee is below one price step. Markets as the test default: start at
//! $100, 10% initial and 5% maintenance margin, 0.75% per price update, $500 in the buffer.
use super::*;
use crate::new_market::Terms;
use crate::world::{Owner, World, DEPOSIT_BUFFER, U};

fn to(w: &mut World, m: Address, target: u64) {
    let step_bps = w.of_market(m, "maxMoveBps");
    loop {
        let old = w.of_market(m, "markPrice");
        if old == target {
            return;
        }
        w.wait(2);
        let step = old * step_bps / 10_000;
        w.price(m, target.clamp(old.saturating_sub(step), old.saturating_add(step)));
    }
}

/// Ann has $1,000 and buys 100 coins at $100. Dan is long too, Bob is short against both. The price falls to $90.01:
/// Ann has $1 left. Somebody calls Op 12. Then one more price update, and Op 12 again.
/// Gives: whether the first Op 12 closed her, what the last update cost the buffer, and Ann's money if the price goes
/// back to $100 instead.
fn ann(fee_bps: u64) -> (bool, u64, u64) {
    let build = || {
        let mut w = World::new();
        let admin = w.admin.pubkey();
        let m = w.market_with(&Terms { liq_fee_bps: fee_bps, ..Terms::of(admin) });
        w.donate(DEPOSIT_BUFFER, m, 500 * U);
        let (ann, dan, bob): (Owner, Owner, Owner) = (w.owner(1_000 * U), w.owner(2_000 * U), w.owner(5_000 * U));
        w.trade(m, &ann, &bob, 100 * U).unwrap();
        w.trade(m, &dan, &bob, 100 * U).unwrap();
        to(&mut w, m, 90_010_000);
        w.refresh(ann.pfl);
        assert_eq!(w.money(&ann), U, "Ann has $1 left");
        w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
        (w, m, ann)
    };
    // the price goes on down by one update
    let (mut w, m, a) = build();
    let closed = w.markets_of(a.pfl).is_empty();
    let before = w.of_market(m, "buffer");
    to(&mut w, m, 89_335_000);
    if !closed {
        w.send(w.whole_portfolio_ix(vec![12], a.pfl), &[]).unwrap();
    }
    let cost = before - w.of_market(m, "buffer");
    w.check();
    // or it comes back
    let (mut w, m, a) = build();
    to(&mut w, m, 100 * U);
    w.refresh(a.pfl);
    w.check();
    (closed, cost, w.money(&a))
}

/// The same moment, but somebody takes her over instead: what the taker is paid.
fn taker_gets(fee_bps: u64) -> u64 {
    let mut w = World::new();
    let admin = w.admin.pubkey();
    let m = w.market_with(&Terms { liq_fee_bps: fee_bps, ..Terms::of(admin) });
    w.donate(DEPOSIT_BUFFER, m, 500 * U);
    let (ann, dan, bob, tom) = (w.owner(1_000 * U), w.owner(2_000 * U), w.owner(5_000 * U), w.owner(5_000 * U));
    w.trade(m, &ann, &bob, 100 * U).unwrap();
    w.trade(m, &dan, &bob, 100 * U).unwrap();
    to(&mut w, m, 90_010_000);
    w.refresh(ann.pfl);
    w.takeover(m, &ann, &tom).unwrap();
    w.check();
    w.money(&tom) - 5_000 * U
}

/// "A position either has something at stake, or anybody can close it": with $1 left on $9,001, whatever the fee.
#[test]
fn a_dollar_left_and_the_takeover_fee() {
    let mut rows = vec![];
    for fee in [100u64, 75, 1, 0] {
        let (closed, cost, back) = ann(fee);
        println!("FEE {fee} bps: a taker gets {} atoms; Op 12 at $90.01 closed her = {closed}; next update costs the \
                  buffer {cost} atoms; if the price goes back to $100 she has {back} atoms", taker_gets(fee));
        rows.push((fee, closed, cost));
    }
    assert_eq!(rows, vec![(100, true, 0), (75, true, 0), (1, true, 0), (0, true, 0)], "(fee, closed, buffer's cost)");
}
