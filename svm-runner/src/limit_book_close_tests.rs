//! The Limit order book: an order "only reduce" is over once its fill has closed the owner's position.
//! The promise is `DoneWhenClosed` in `Percolator/Matchers/Audit/LimitBook.lean`.
use super::*;
use crate::amm::*;
use crate::world::*;

const LIMIT: u8 = 0;
const TAKE: u8 = 2;
const REDUCE_ONLY: u8 = 4;
const NONE: u8 = 0xFF;

/// The owner's sell "only reduce" of 10, in this place, linked to the order in the place `link`.
fn sell_ten(w: &mut World, book: &Amm, place: u8, kind: u8, link: u8, limit: u64, trigger: u64, mkt: Address) {
    let mut data = vec![1, place, kind, 0, REDUCE_ONLY, link];
    for word in [w.of_market(mkt, "marketId"), limit, trigger, 10 * U, 0, 0] {
        data.extend(word.to_le_bytes());
    }
    let owner = book.owner.kp.pubkey();
    let accounts = vec![AccountMeta::new(book.context, false), AccountMeta::new_readonly(owner, true)];
    w.send(Instruction { program_id: book.program, accounts, data }, &[&book.owner.kp]).unwrap();
}

/// Is the order in this place live, and what is left of it?
fn left(w: &World, book: &Amm, place: usize) -> (u8, u64) {
    let at = 256 + 80 * place;
    let data = w.data(book.context);
    (data[at], u64::from_le_bytes(data[at + 32..at + 40].try_into().unwrap()))
}

/// Lena is long 10 and leaves a sell at $99 and, linked to it, a take-profit at $108, both of 10 and "only reduce".
/// She sells 2 herself. The book closes the other 8, first 3 and then 5. At $103 she buys 2 again: her old orders must
/// not sell them at $99.
#[test]
fn old_orders_do_not_sell_a_new_position() {
    let mut w = World::new();
    let btc = w.market();
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("limit_book.so")).unwrap();
    let lena = limit_book(&mut w, program, 1_000 * U);
    let (cat, sam) = (w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &lena.owner, &cat, 10 * U).unwrap();
    sell_ten(&mut w, &lena, 0, LIMIT, NONE, 99 * U, 0, btc);
    sell_ten(&mut w, &lena, 1, TAKE, 0, 0, 108 * U, btc);
    w.trade(btc, &cat, &lena.owner, 2 * U).unwrap();

    // a part of the position: both orders lose as much, and stay
    let (cu, _) = fill(&mut w, &lena, &sam, &[buy(btc, 3 * U)]).unwrap();
    println!("       [core] a limit book with two linked orders, a part: {cu} CU");
    assert_eq!((left(&w, &lena, 0), left(&w, &lena, 1)), ((1, 7 * U), (1, 7 * U)));

    let (cu, _) = fill(&mut w, &lena, &sam, &[buy(btc, 5 * U)]).unwrap();
    println!("       [core] a limit book with two linked orders, the rest: {cu} CU");
    assert_eq!(w.units(&lena.owner, btc), 0);

    w.prices(&[(btc, 103 * U)]);
    w.trade(btc, &lena.owner, &cat, 2 * U).unwrap();
    let error = fill(&mut w, &lena, &sam, &[buy(btc, 2 * U)]).expect_err("sold at $99 what she bought at $103");
    assert!(error.contains("Custom(301)"), "{error}");
    assert_eq!(w.units(&lena.owner, btc), 2 * U);
    assert_eq!((left(&w, &lena, 0), left(&w, &lena, 1)), ((0, 0), (0, 0)));
    w.check();
}

/// An order without the mark is not cut: the owner sells 10 with it, whatever she has.
#[test]
fn a_plain_order_stays_after_the_close() {
    let mut w = World::new();
    let btc = w.market();
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("limit_book.so")).unwrap();
    let lena = limit_book(&mut w, program, 1_000 * U);
    let (cat, sam) = (w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &lena.owner, &cat, 8 * U).unwrap();
    rest(&mut w, &lena, btc, false, 10 * U, 99 * U);
    let (cu, _) = fill(&mut w, &lena, &sam, &[buy(btc, 8 * U)]).unwrap();
    println!("       [core] a limit book with one plain order: {cu} CU");
    assert_eq!(left(&w, &lena, 0), (1, 2 * U));
    w.check();
}
