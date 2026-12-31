//! Core on the real virtual machine: what Op 12 does with a position that has nothing left at stake (`CloseThin`).
//! The promises cover the operation; these are spot checks. Markets start at $100, with 10% initial and 5% maintenance
//! margin and a liquidation fee of 0.5%.
use super::*;
use crate::world::*;

fn close_broken(w: &World, o: &Owner) -> Instruction {
    w.whole_portfolio_ix(vec![12], o.pfl)
}

/// Ann and Dan have ten long each, Bob has the other side. Ann has `money`.
fn two_longs(money: u64) -> (World, Address, Owner) {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob, dan) = (w.owner(money), w.owner(2_000 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.trade(btc, &dan, &bob, 10 * U).unwrap();
    (w, btc, ann)
}

/// Ann has $4 left on $904, which is less than the $4.52 that taking the position over would cost. The position goes,
/// and the $4 go to the bankruptcy buffer of the market.
#[test]
fn a_thin_position_is_closed() {
    let (mut w, btc, ann) = two_longs(100 * U);
    w.prices(&[(btc, 90_400_000)]);
    assert_eq!(w.money(&ann), 4 * U);
    let bankruptcy_buffer = w.of_market(btc, "bankruptcyBuffer");
    w.send(close_broken(&w, &ann), &[]).unwrap();
    assert!(w.markets_of(ann.pfl).is_empty());
    assert_eq!((w.money(&ann), w.of_market(btc, "bankruptcyBuffer") - bankruptcy_buffer), (0, 4 * U));
    assert_eq!(w.of_market(btc, "status"), ACTIVE);
    w.check();
}

/// The price loss takes exactly the whole lock. Nothing is unpaid, and nothing is at stake. With a bankruptcy buffer
/// the market stays, so the position goes.
#[test]
fn an_empty_lock_is_closed() {
    let (mut w, btc, ann) = two_longs(100 * U);
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, U);
    w.prices(&[(btc, 90 * U)]);
    assert_eq!(w.money(&ann), 0);
    w.send(close_broken(&w, &ann), &[]).unwrap();
    assert!(w.markets_of(ann.pfl).is_empty());
    w.check();
}

/// The same with an empty bankruptcy buffer: without the position the market would end. So the position stays.
#[test]
fn it_stays_when_the_market_would_end() {
    let (mut w, btc, ann) = two_longs(100 * U);
    w.prices(&[(btc, 90 * U)]);
    assert_eq!((w.money(&ann), w.of_market(btc, "bankruptcyBuffer")), (0, 0));
    let _ = w.send(close_broken(&w, &ann), &[]);
    assert_eq!(w.units(&ann, btc), 10 * U);
    assert_eq!(w.of_market(btc, "status"), ACTIVE);
    w.check();
}

/// Nobody is broke. Ann has $4 left, and Dan is long one unit beside her. Without Ann the one unit would be too few for
/// Bob's side, so nobody keeps a contract: everybody is out, and the market stays open (#481). After the units are
/// cleared, positions open again.
#[test]
fn a_thin_close_puts_everybody_out() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob, dan) = (w.owner(100 * U), w.owner(2_000 * U), w.owner(10 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.trade(btc, &dan, &bob, 1).unwrap();
    w.prices(&[(btc, 90_400_000)]);
    assert_eq!(w.money(&ann), 4 * U);
    w.send(close_broken(&w, &ann), &[]).unwrap();
    assert_eq!(["status", "bankruptcyBuffer", "oiLong", "oiShort"].map(|p| w.of_market(btc, p)), [ACTIVE, 4 * U, 0, 0]);
    for o in [&dan, &bob] {
        w.refresh(o.pfl);
        w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
    }
    w.trade(btc, &dan, &bob, U / 100).unwrap();
    w.check();
}

/// Three millionths of a contract. Its margin is a few millionths of a dollar.
#[test]
fn dust_is_closed() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob) = (w.owner(30), w.owner(1_000 * U));
    let dan = w.owner(1_000 * U);
    w.trade(btc, &ann, &bob, 3).unwrap();
    w.trade(btc, &dan, &bob, 10 * U).unwrap();
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, U);
    w.prices_without_keeper(&[(btc, 90 * U)]);
    w.send(close_broken(&w, &ann), &[]).unwrap();
    assert!(w.markets_of(ann.pfl).is_empty());
    w.check();
}

/// Ann cannot pay the loss in one market, and has $4 left on a position in another. One call closes both, and anybody
/// may then close the empty portfolio.
#[test]
fn broke_and_thin_in_one_call() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob, dan) = (w.owner(200 * U), w.owner(3_000 * U), w.owner(3_000 * U));
    for m in [btc, eth] {
        w.trade(m, &ann, &bob, 10 * U).unwrap();
        w.trade(m, &dan, &bob, 10 * U).unwrap();
    }
    w.prices_without_keeper(&[(btc, 80 * U), (eth, 95_400_000)]);
    let bankruptcy_buffer = w.of_market(eth, "bankruptcyBuffer");
    w.send(close_broken(&w, &ann), &[]).unwrap();
    assert!(w.markets_of(ann.pfl).is_empty());
    assert_eq!((w.money(&ann), w.of_market(eth, "bankruptcyBuffer") - bankruptcy_buffer), (0, 4 * U));
    w.check();
    w.send(w.close_emptied_ix(ann.pfl, w.payer.pubkey()), &[]).unwrap();
}
