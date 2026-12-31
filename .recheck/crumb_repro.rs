use super::*;
use crate::new_market::Terms;
use crate::world::*;

/// Ann is the only long but for Dan, who has next to nothing: one smallest unit, or 0.004 of a coin for $0.52. She is
/// closed as broke, and the buffer pays her $20 and has $30 left. So the market goes on, as it does without Dan
/// (#481): nobody has a contract any more, anybody clears what is left, and new traders come.
#[test]
fn a_crumb_does_not_end_the_market() {
    for crumb in [1, 4_000] {
        let mut w = World::new();
        let btc = w.market();
        w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
        w.prices(&[(btc, 130 * U)]);
        let (ann, bob, dan) = (w.owner(52 * U), w.owner(1_000 * U), w.owner(100 * U));
        w.trade(btc, &ann, &bob, 4 * U).unwrap();
        w.trade(btc, &dan, &bob, crumb).unwrap();
        w.prices_without_keeper(&[(btc, 112 * U)]);
        let (cu, _) = w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
        println!("       [core] closing a broke position that leaves a crumb of {crumb}: {cu} CU");
        assert_eq!(["status", "bankruptcyBuffer", "oiLong", "oiShort"].map(|p| w.of_market(btc, p)), [ACTIVE, 30 * U, 0, 0]);
        for o in [&dan, &bob] {
            w.refresh(o.pfl);
            w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
        }
        // Dan paid the $18 a coin that his crumb lost, Bob got $72 from Ann and it from Dan, at most a unit each off
        let lost = 18 * crumb;
        assert!((100 * U - lost).abs_diff(w.money(&dan)) <= 1, "{}", w.money(&dan));
        assert!((1_072 * U + lost).abs_diff(w.money(&bob)) <= 2, "{}", w.money(&bob));
        w.trade(btc, &dan, &bob, U / 2).unwrap();
        assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "bankruptcyBuffer")), (ACTIVE, 30 * U));
        w.check();
    }
}
