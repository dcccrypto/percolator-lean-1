//! #488: a LimitBook order whose expiry is a Unix time (`EXPIRY_UNIX`, flag 32).
use super::*;
use crate::amm::*;
use crate::new_market::Terms;
use crate::world::*;

const LIMIT: u8 = 0;
const STOP: u8 = 1;
const TWAP: u8 = 4;
const FIRED: u8 = 16;
const EXPIRY_UNIX: u8 = 32;
const NONE: u8 = 0xFF;

// Mainnet, 6 February 2024 (getBlockTime). The restart was at slot 246464040; blocks 041 and 042 still showed the time
// before the halt. So the last slot with the old time, and the first with the new one:
const OLD_CLOCK_SLOT: u64 = 246_464_042;
const OLD_CLOCK_UNIX: i64 = 1_707_213_181;
const NEW_CLOCK_SLOT: u64 = 246_464_043;
const NEW_CLOCK_UNIX: i64 = 1_707_231_076; // +17,895 s, +1 slot

fn set_clock(svm: &mut LiteSVM, slot: u64, unix_timestamp: i64) {
    let mut clock: Clock = svm.get_sysvar();
    clock.slot = slot;
    clock.unix_timestamp = unix_timestamp;
    svm.set_sysvar(&clock);
    svm.expire_blockhash();
}

#[allow(clippy::too_many_arguments)]
fn place_order(
    w: &mut World, book: &Amm, place: u8, kind: u8, buys: bool, flags: u8, link: u8,
    mkt: Address, limit: u64, trigger: u64, qty: u64, expiry: u64, param: u64,
) {
    let mut data = vec![1, place, kind, buys as u8, flags, link];
    for word in [w.of_market(mkt, "marketId"), limit, trigger, qty, expiry, param] {
        data.extend(word.to_le_bytes());
    }
    let owner = book.owner.kp.pubkey();
    let accounts = vec![AccountMeta::new(book.context, false), AccountMeta::new_readonly(owner, true)];
    w.send(Instruction { program_id: book.program, accounts, data }, &[&book.owner.kp]).unwrap();
}

fn order_flags(w: &World, book: &Amm, slot: usize) -> u8 {
    w.data(book.context)[256 + 80 * slot + 3]
}

fn order_remaining(w: &World, book: &Amm, slot: usize) -> u64 {
    let off = 256 + 80 * slot + 32;
    u64::from_le_bytes(w.data(book.context)[off..off + 8].try_into().unwrap())
}

fn quoted_price(w: &World, book: &Amm) -> u64 {
    u64::from_le_bytes(w.data(book.context)[16..24].try_into().unwrap())
}

/// Alice's sell is meant to live for 60 seconds. The clock jumps five hours in one slot, with and without a keeper's
/// crank before Bob.
#[test]
fn limitbook_halt_unix_expiry_refuses_the_old_order() {
    for crank_first in [false, true] {
        let mut w = World::new();
        let lb_prog = Address::new_unique();
        w.svm.add_program(lb_prog, &elf("limit_book.so")).unwrap();
        set_clock(&mut w.svm, OLD_CLOCK_SLOT - 1, OLD_CLOCK_UNIX);
        let terms = Terms { max_move_bps: 5, max_staleness: 50, ..w.terms() };
        let mkt = w.market_with(&terms);
        let book = limit_book(&mut w, lb_prog, 5_000 * U);
        let bob = w.owner(5_000 * U);
        place_order(&mut w, &book, 0, LIMIT, false, EXPIRY_UNIX, NONE,
            mkt, 100_500_000, 0, 100 * U, (OLD_CLOCK_UNIX + 60) as u64, 0);
        // while the clock still shows the old time, the order is young by it
        let mut left = 100 * U;
        set_clock(&mut w.svm, OLD_CLOCK_SLOT, OLD_CLOCK_UNIX + 1);
        if !crank_first {
            w.send(fill_ix(&w, &book, &bob, &[buy(mkt, 1 * U)]), &[&bob.kp]).unwrap();
            left -= 1 * U;
        }

        set_clock(&mut w.svm, NEW_CLOCK_SLOT, NEW_CLOCK_UNIX);
        if crank_first {
            w.price(mkt, 100_020_000);
        }
        let err = w.send(fill_ix(&w, &book, &bob, &[buy(mkt, left)]), &[&bob.kp])
            .expect_err("the order expired during the halt");
        assert!(err.contains("Custom(301)"), "expected noMatchingOrder (301): {err}");
        assert_eq!(order_remaining(&w, &book, 0), left);
    }
}

/// The last second fills and the next does not; `expiry = 0` never expires; `FIRED` sits beside the flag; TWAP's wait
/// stays in slots; an order without the flag keeps its slot expiry.
#[test]
fn limitbook_unix_expiry_boundary_and_other_orders() {
    let mut w = World::new();
    let lb_prog = Address::new_unique();
    w.svm.add_program(lb_prog, &elf("limit_book.so")).unwrap();
    set_clock(&mut w.svm, OLD_CLOCK_SLOT, OLD_CLOCK_UNIX);
    let mkt = w.market(); // mark = $100
    let book = limit_book(&mut w, lb_prog, 5_000 * U);
    let bob = w.owner(5_000 * U);
    let until = (OLD_CLOCK_UNIX + 60) as u64;

    // slot 1: TWAP sell at the mark, 5 per 10 slots, with a long expiry; its first slice is taken now
    place_order(&mut w, &book, 1, TWAP, false, EXPIRY_UNIX, NONE, mkt, 0, 5 * U, 10 * U, until + 1000, 10);
    set_clock(&mut w.svm, OLD_CLOCK_SLOT, OLD_CLOCK_UNIX);
    w.send(fill_ix(&w, &book, &bob, &[buy(mkt, 5 * U)]), &[&bob.kp]).unwrap();
    // slot 0: STOP sell, already triggered, at a better price for the buyer
    place_order(&mut w, &book, 0, STOP, false, EXPIRY_UNIX, NONE, mkt, 99 * U, 100 * U, 100 * U, until, 100);
    w.send(fill_ix(&w, &book, &bob, &[buy(mkt, 5 * U)]), &[&bob.kp]).unwrap();

    set_clock(&mut w.svm, OLD_CLOCK_SLOT + 1, OLD_CLOCK_UNIX + 60);
    w.send(fill_ix(&w, &book, &bob, &[buy(mkt, 5 * U)]), &[&bob.kp]).expect("at the expiry itself");
    set_clock(&mut w.svm, OLD_CLOCK_SLOT + 2, OLD_CLOCK_UNIX + 61);
    let err = w.send(fill_ix(&w, &book, &bob, &[buy(mkt, 5 * U)]), &[&bob.kp])
        .expect_err("one second later; the TWAP waits 10 slots, not 10 seconds");
    assert!(err.contains("Custom(301)"), "expected noMatchingOrder (301): {err}");
    set_clock(&mut w.svm, OLD_CLOCK_SLOT + 10, OLD_CLOCK_UNIX + 61);
    w.send(fill_ix(&w, &book, &bob, &[buy(mkt, 5 * U)]), &[&bob.kp]).expect("the second slice");
    assert_eq!(order_remaining(&w, &book, 0), 90 * U);
    assert_eq!(order_remaining(&w, &book, 1), 0);
    assert_eq!(order_flags(&w, &book, 0), FIRED | EXPIRY_UNIX);

    // slot 2: no expiry; slot 3: expiry by slot, as before
    place_order(&mut w, &book, 2, LIMIT, false, EXPIRY_UNIX, NONE, mkt, 100_500_000, 0, 5 * U, 0, 0);
    place_order(&mut w, &book, 3, LIMIT, false, 0, NONE, mkt, 101 * U, 0, 5 * U, OLD_CLOCK_SLOT + 300, 0);
    set_clock(&mut w.svm, OLD_CLOCK_SLOT + 11, NEW_CLOCK_UNIX);
    w.send(fill_ix(&w, &book, &bob, &[buy(mkt, 5 * U)]), &[&bob.kp]).unwrap();
    assert_eq!(quoted_price(&w, &book), 100_500_000);
    w.send(fill_ix(&w, &book, &bob, &[buy(mkt, 5 * U)]), &[&bob.kp]).unwrap();
    assert_eq!(quoted_price(&w, &book), 101 * U);
}
