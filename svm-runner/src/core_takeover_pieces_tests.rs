//! Core Op 15: pieces take no more contracts than one takeover that asks for everything. A piece is refused if less than
//! two of the smallest pieces would still be needed after it.
//! Margins 10% / 5%, takeover fee 0.5%, one price drop $100 -> $90. `min_mm` = $90, so the smallest piece is 20 coins.
use super::*;
use crate::new_market::Terms;
use crate::world::*;

const ALL: u64 = u64::MAX;
const MARK: u64 = 90 * U;
const MM: u64 = 500;
const FEE: u64 = 50;
const RICH: u64 = 1_000_000 * U;
const SMALLEST: u64 = 20 * U;
/// Millionths of a coin that pay for the rounding of one piece: `spare` in `Audit/TakeoverWords.lean`.
const SPARE: u64 = 2;

fn up(a: u64, b: u64, d: u64) -> u64 {
    (a as u128 * b as u128).div_ceil(d as u128) as u64
}

/// Alice is long `held` coins, bought at $100. At $90 her lock lacks what `needed` coins bring.
fn story(held: u64, needed: u64) -> (World, Address, Owner, Owner) {
    let mut w = World::new();
    let terms = Terms { min_mm: 90 * U, ..w.terms() };
    assert_eq!((terms.mm_bps, terms.liq_fee_bps), (MM, FEE));
    let btc = w.market_with(&terms);
    let short = needed * (MM - FEE) * 9 / 1_000 - 6;
    let money = held * 10 + up(up(held, MARK, U), MM, 10_000) - short;
    let (alice, other, bob) = (w.owner(money), w.owner(RICH), w.owner(RICH));
    w.trade(btc, &alice, &other, held).unwrap();
    w.prices_without_keeper(&[(btc, MARK)]);
    w.refresh(alice.pfl);
    w.refresh(bob.pfl);
    assert_eq!(w.of_position(&alice, btc, "cachedMm") - w.of_position(&alice, btc, "lockedMm"), short);
    (w, btc, alice, bob)
}

/// Bob asks for these quantities, one after the other, in one transaction. What Alice has lost, or the refusal.
fn takes(held: u64, needed: u64, asks: &[u64]) -> Result<u64, String> {
    let (mut w, btc, alice, bob) = story(held, needed);
    let calls: Vec<Instruction> = asks.iter().map(|a| w.takeover_ix(btc, alice.pfl, &bob, *a)).collect();
    w.send_all(&calls, &[&bob.kp])?;
    w.check();
    Ok(held - w.units(&alice, btc))
}

/// 35 coins are needed. A first piece that leaves a little would make the second one take 20 more.
#[test]
fn a_piece_leaves_enough_for_the_next() {
    let needed = 35 * U;
    assert_eq!(takes(200 * U, needed, &[ALL]), Ok(needed));
    for first in [SMALLEST, 30 * U, needed - 10] {
        let error = takes(200 * U, needed, &[first, ALL]).expect_err("less than two pieces would still be needed");
        assert!(error.contains("InstructionError(0, "), "the first piece is refused: {error}");
    }
}

/// 80 coins are needed: up to 40 can go first, and then the rest, but nothing more.
#[test]
fn pieces_take_what_one_takeover_takes() {
    let needed = 80 * U;
    assert_eq!(takes(400 * U, needed, &[ALL]), Ok(needed));
    for first in [SMALLEST, 30 * U, 2 * SMALLEST] {
        let taken = takes(400 * U, needed, &[first, ALL]).unwrap();
        assert!(needed <= taken + SPARE && taken <= needed + SPARE, "{first}: {taken}");
    }
    let taken = takes(400 * U, needed, &[SMALLEST, SMALLEST, ALL]).unwrap();
    assert!(taken <= needed + 2 * SPARE, "{taken}");
    for first in [SMALLEST - 1, 2 * SMALLEST + 2] {
        takes(400 * U, needed, &[first]).expect_err("too small, or too little would be left");
    }
}
