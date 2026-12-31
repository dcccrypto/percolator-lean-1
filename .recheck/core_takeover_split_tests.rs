//! Core Op 15: two takeovers take more contracts than one takeover that asks for everything.
//! `percolator.so` 66e48161, every state made by calls. Margins 10% / 5%, takeover fee 0.5%, one price drop $100 -> $90.
//! `minMm` = $90, so the smallest piece is exactly 20 coins at $90. `e` = the coins that one takeover needs.
//!
//! The tests PASS while the behaviour is there. With the fix the first piece in `attack` is refused and they fail
//! (all but `the_rule_with_and_without_the_fix`, which works on a model of the rule).
use super::*;
use crate::new_market::Terms;
use crate::world::*;

const ALL: u64 = u64::MAX;
const MARK: u64 = 90 * U;
const MM: u64 = 500;
const FEE: u64 = 50;
const RICH: u64 = 1_000_000 * U;
/// A first piece that stops 0.00001 coin short of what is needed. (0.000001 short is inside the rounding: lock full.)
const SHY: u64 = 10;

fn up(a: u64, b: u64, d: u64) -> u64 {
    ((a as u128 * b as u128 + d as u128 - 1) / d as u128) as u64
}

// ---- the rule of `Impl/Takeover.lean` on a side that was not cut ----

fn enough(short: u64) -> u64 {
    up(up(short + 6, 10_000, MM - FEE), U, MARK)
}
fn smallest(min_mm: u64) -> u64 {
    up(up(min_mm, 10_000, MM), U, MARK).max(enough(0)).max(1)
}
fn needed(held: u64, short: u64, s: u64) -> u64 {
    let n = s.max(enough(short));
    if held.saturating_sub(n) <= s { held } else { n }
}
/// The maintenance margin of `units` at the mark.
fn margin(units: u64) -> u64 {
    up(up(units, MARK, U), MM, 10_000)
}
fn fee_of(units: u64, held: u64, lock: u64) -> u64 {
    let value = (units as u128 * MARK as u128 / U as u128) as u64;
    let fee = (value as u128 * FEE as u128 / 10_000) as u64;
    fee.min((lock as u128 * units as u128 / held as u128) as u64)
}

// ---- the story ----

struct Story {
    w: World,
    btc: Address,
    alice: Owner,
    bob: Owner,
    dan: Owner,
    held: u64,
}

/// Alice buys `held` at $100 with just so much money that at $90 one takeover needs `e` contracts.
fn story(held: u64, e: u64, min_mm: u64) -> Story {
    let mut w = World::new();
    let terms = Terms { min_mm, ..w.terms() };
    assert_eq!((terms.mm_bps, terms.liq_fee_bps), (MM, FEE));
    let btc = w.market_with(&terms);
    // `short` is what the lock will lack at $90: the reverse of `enough`
    let short = e * (MM - FEE) * 9 / 1_000 - 6;
    let money = held * 10 + margin(held) - short;
    let (alice, other) = (w.owner(money), w.owner(RICH));
    let (bob, dan) = (w.owner(RICH), w.owner(RICH));
    w.trade(btc, &alice, &other, held).unwrap();
    w.prices_without_keeper(&[(btc, MARK)]);
    w.refresh(alice.pfl);
    w.refresh(bob.pfl);
    w.refresh(dan.pfl);
    assert_eq!(lacking(&w, &alice, btc), short);
    assert_eq!(enough(short), e);
    Story { w, btc, alice, bob, dan, held }
}

fn lacking(w: &World, o: &Owner, mkt: Address) -> u64 {
    w.of_position(o, mkt, "cachedMm") - w.of_position(o, mkt, "lockedMm")
}

impl Story {
    fn take_ix(&self, taker: &Owner, asks: u64) -> Instruction {
        self.w.takeover_ix(self.btc, self.alice.pfl, taker, asks)
    }
    /// One transaction of `taker` with these quantities, one instruction each.
    fn takes(&mut self, dan: bool, asks: &[u64]) -> Sent {
        let taker = if dan { &self.dan } else { &self.bob };
        let ixs: Vec<Instruction> = asks.iter().map(|a| self.take_ix(taker, *a)).collect();
        let kp = taker.kp.insecure_clone();
        self.w.send_all(&ixs, &[&kp])
    }
    fn gone(&self) -> u64 {
        self.held - self.w.units(&self.alice, self.btc)
    }
    fn alice_paid(&self, before: u64) -> u64 {
        before - self.w.money(&self.alice)
    }
}

/// What one call with "everything" takes, and what `first` and then "everything" take in one transaction.
/// `None`: the program refuses `first` as a piece.
fn attack(held: u64, e: u64, min_mm: u64, first: u64) -> Option<(u64, u64, u64, u64)> {
    let mut one = story(held, e, min_mm);
    let had = one.w.money(&one.alice);
    one.takes(false, &[ALL]).unwrap();
    let (need, fee1) = (one.gone(), one.alice_paid(had));
    assert_eq!(need, needed(held, one_short(e), smallest(min_mm)), "the model of `needed`");

    let mut two = story(held, e, min_mm);
    let had = two.w.money(&two.alice);
    if first >= need {
        return None;
    }
    if let Err(error) = two.takes(false, &[first, ALL]) {
        assert!(error.contains("InstructionError(0, InvalidArgument)")
            || error.contains("InstructionError(0, InvalidInstructionData)")
            || error.contains("InstructionError(0, Custom("), "{error}");
        assert_eq!(two.gone(), 0, "a refused transaction takes nothing");
        return None;
    }
    let (taken, fee2) = (two.gone(), two.alice_paid(had));
    assert_eq!(two.w.units(&two.bob, two.btc), taken, "Bob holds what Alice lost");
    assert_eq!(two.w.money(&two.bob), RICH + fee2, "the whole fee goes to Bob, and nothing else moves");
    two.w.check();
    Some((need, taken, fee1, fee2))
}
fn one_short(e: u64) -> u64 {
    e * (MM - FEE) * 9 / 1_000 - 6
}

const MIN_MM: u64 = 90 * U;
const S: u64 = 20 * U;
const E: u64 = 35 * U;

/// A large position: the two calls take `e + s`, not `e`. Alice loses 20 coins more and pays $9 more.
#[test]
fn a_large_position_loses_the_smallest_piece_on_top() {
    assert_eq!(smallest(MIN_MM), S);
    // the best first piece leaves one millionth of a coin still needed
    let (need, taken, fee1, fee2) = attack(200 * U, E, MIN_MM, E - SHY).unwrap();
    println!("held 200: one call {need}, two calls {taken}; fee {fee1} -> {fee2}");
    assert_eq!((need, taken), (E, E + S - SHY));
    assert_eq!(fee1, fee_of(E, 200 * U, u64::MAX / 1_000_000_000));
    assert_eq!(fee2 - fee1, 8_999_995, "$9.00 more");
    // first piece = the smallest: 40, not 55
    let (_, taken, ..) = attack(200 * U, E, MIN_MM, S).unwrap();
    assert_eq!(taken, 2 * S);
    // below the smallest piece: refused
    assert!(attack(200 * U, E, MIN_MM, S - 1).is_none());
}

/// Which positions: held, one call, the best two calls.
#[test]
fn the_range_of_positions() {
    let rows: [(u64, u64, u64); 8] = [
        (40 * U, 40 * U, 40 * U),           // held <= e + s: one call takes all anyway
        (55 * U, 55 * U, 55 * U),           //
        (60 * U - 1, E, E),                 // e + s < held < 3 s: no piece is allowed
        (60 * U, E, 60 * U),                // 3 s <= held < e + 2 s: ALL of it goes
        (70 * U, E, 70 * U),                //
        (75 * U - SHY, E, 75 * U - SHY),    //
        (75 * U, E, E + S - SHY),             // e + 2 s <= held: e + s
        (1_000 * U, E, E + S - SHY),
    ];
    for (held, one, two) in rows {
        let mut best = one;
        // the first pieces that can matter: the smallest, the one that leaves exactly 2 s, and the largest
        for first in [S, held.saturating_sub(2 * S), E - SHY] {
            if let Some((need, taken, ..)) = attack(held, E, MIN_MM, first) {
                assert_eq!(need, one);
                best = best.max(taken);
            }
        }
        if held < 60 * U {
            for first in [S, S + 1, E - SHY] {
                assert!(attack(held, E, MIN_MM, first).is_none_or(|a| a.1 <= a.0), "{held} {first}");
            }
        }
        println!("held {held}: one call {one}, best {best}");
        assert_eq!(best, two, "held {held}");
    }
}

/// Almost three times only at an edge: held = 3 s and the lock short by just more than the smallest piece brings.
#[test]
fn three_times_is_the_edge() {
    let e = S + 100;
    let (need, taken, fee1, fee2) = attack(60 * U, e, MIN_MM, S).unwrap();
    println!("3x: one call {need} fee {fee1}; two calls {taken} fee {fee2}");
    assert_eq!((need, taken), (e, 60 * U));
    // if the lock lacks no more than the smallest piece brings, there is no piece at all
    for first in [S - 1, S, S + 1] {
        assert!(attack(60 * U, S, MIN_MM, first).is_none());
    }
    // at $1 of `minMm` (s = 0.222223 coins, $20) the extra is $0.10 for any size
    let s = smallest(U);
    let (need, taken, fee1, fee2) = attack(200 * U, E, U, E - SHY).unwrap();
    println!("minMm $1: s {s}; one call {need} fee {fee1}; two calls {taken} fee {fee2}");
    assert_eq!(taken, need + s - SHY);
    assert!(fee2 - fee1 <= 100_002);
}

/// No new price, no new slot, no special transaction: any second liquidator gets the extra piece.
/// After one honest call the same second liquidator is refused.
#[test]
fn a_second_liquidator_in_his_own_transaction() {
    let mut t = story(200 * U, E, MIN_MM);
    t.takes(false, &[ALL]).unwrap();
    let error = t.takes(true, &[ALL]).expect_err("the lock is full");
    assert!(error.contains("Custom(116)"), "{error}");
    assert_eq!(t.gone(), E);

    let mut t = story(200 * U, E, MIN_MM);
    t.takes(false, &[E - SHY]).unwrap();
    t.takes(true, &[ALL]).unwrap();
    assert_eq!((t.w.units(&t.bob, t.btc), t.w.units(&t.dan, t.btc)), (E - SHY, S));
    let error = t.takes(true, &[ALL]).expect_err("no third piece");
    assert!(error.contains("Custom(116)"), "{error}");
}

/// Alice can stop the second piece only between two transactions. Then one atom or so is enough.
#[test]
fn alice_adds_money_between() {
    for (atoms_less, refused) in [(0, true), (1, false)] {
        let mut t = story(200 * U, E, MIN_MM);
        t.takes(false, &[E - SHY]).unwrap();
        let pay = lacking(&t.w, &t.alice, t.btc) - atoms_less;
        println!("after the first piece the lock lacks {} atoms", pay + atoms_less);
        let tok = create_tok_acc(&mut t.w.svm, &t.w.mint, &t.alice.kp.pubkey(), pay);
        let deposit = t.w.pay_ix(DEPOSIT, t.alice.pfl, t.alice.kp.pubkey(), tok, pay);
        let refresh = t.w.whole_portfolio_ix(vec![10], t.alice.pfl);
        let kp = t.alice.kp.insecure_clone();
        t.w.send_all(&[deposit, refresh], &[&kp]).unwrap();
        let second = t.takes(true, &[ALL]);
        assert_eq!(second.is_err(), refused, "{second:?}");
    }
}

/// The rule on its own, any number of pieces, any asks. Today: at most `needed + 2 s` contracts. With one more
/// condition for a piece, `s <= needed - qty`: at most `needed` and a few millionths of a coin.
/// A MODEL of the rule (checked against the program above), not the compiled program.
#[test]
fn the_rule_with_and_without_the_fix() {
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut rnd = move |n: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % n
    };
    for fixed in [false, true] {
        let (mut most_extra, mut most_ratio) = (0i64, 0f64);
        for _ in 0..400_000 {
            let min_mm = 1 + rnd(200 * U);
            let s = smallest(min_mm);
            let held = 1 + rnd(8 * s);
            let full = margin(held);
            // the lock lacks anything from one atom to everything
            let short = 1 + if rnd(2) == 0 { rnd(full.max(1)) } else { rnd(margin(s).min(full).max(1) * 2).min(full - 1) };
            if short > full {
                continue;
            }
            let need = needed(held, short, s);
            let (mut left, mut lock) = (held, full - short);
            for _ in 0..6 {
                if left == 0 || lock >= margin(left) {
                    break;
                }
                let n = needed(left, margin(left) - lock, s);
                let asks = match rnd(6) {
                    0 => s,
                    1 => n.saturating_sub(1),
                    2 => left.saturating_sub(2 * s),
                    3 => n.saturating_sub(s),
                    4 => rnd(n + 1),
                    _ => ALL,
                };
                let q = asks.min(n);
                let piece = s <= q && s <= (left - q) / 2 && (!fixed || s <= n - q);
                if q == 0 || !(q == n || piece) {
                    continue;
                }
                lock -= fee_of(q, left, lock);
                left -= q;
            }
            let taken = held - left;
            most_extra = most_extra.max(taken as i64 - need as i64 - if fixed { 0 } else { 2 * s as i64 });
            if taken > need + 10 {
                most_ratio = most_ratio.max(taken as f64 / need as f64);
                assert!(!fixed || taken <= need + 10, "fix: held {held} short {short} s {s}: {taken} > {need}");
            }
        }
        println!("fixed {fixed}: most above the bound {most_extra}, most taken / needed {most_ratio:.6}");
        assert!(most_extra <= 10);
        assert_eq!(most_ratio > 2.9, !fixed);
    }
}
