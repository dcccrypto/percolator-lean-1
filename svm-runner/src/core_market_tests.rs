//! Core on the real virtual machine: what a market does with fees, funding, its cross-margin buffer and its bankruptcy
//! buffer.
use super::*;
use crate::new_market::Terms;
use crate::world::*;

/// Contracts of the owner in this market: long is positive, short is negative.
fn contracts(w: &World, o: &Owner, mkt: Address) -> i64 {
    let units = w.units(o, mkt) as i64;
    w.position(o.pfl, mkt).map_or(0, |p| if number(&p, 0, "Leg", "side") == 1 { units } else { -units })
}

/// Who opens or takes over pays the fee, who closes or hands over does not. All fees go to the market's reward account.
#[test]
fn fees_handovers_and_a_flip() {
    let mut w = World::new();
    let btc = w.market_with(&Terms { trade_fee_bps: 20, ..w.terms() });
    let all = [0; 4].map(|_| w.owner(500 * U));
    let [ann, bob, cat, dan] = &all;
    let now = |w: &World| all.each_ref().map(|o| contracts(w, o, btc) / U as i64);
    let cents = |w: &World| all.each_ref().map(|o| (500 * U - w.money(o)) / (U / 100));
    w.trade(btc, ann, bob, 2 * U).unwrap();
    assert_eq!((now(&w), cents(&w)), ([2, -2, 0, 0], [40, 40, 0, 0]));
    w.trade(btc, cat, ann, U).unwrap(); // Ann hands one over to Cat
    w.trade(btc, bob, dan, U).unwrap(); // and Bob one to Dan
    assert_eq!((now(&w), cents(&w)), ([1, -1, 1, -1], [40, 40, 20, 20]));
    w.trade(btc, bob, ann, 3 * U).unwrap(); // both close one and turn around
    assert_eq!((now(&w), cents(&w)), ([-2, 2, 1, -1], [80, 80, 20, 20]));
    assert_eq!((w.of_market(btc, "oiLong"), w.of_market(btc, "rewardAccrued")), (3 * U, 2 * U));
    w.trade(btc, ann, bob, 2 * U).unwrap();
    w.trade(btc, dan, cat, U).unwrap();
    assert_eq!((now(&w), cents(&w)), ([0; 4], [80, 80, 20, 20]));
    w.check();
}

/// A market with funding, a premium that does not fade, and a fee, so that trades move the premium.
fn funding_terms(w: &World, cap_bps: u64) -> Terms {
    Terms { funding_cfg: cap_bps << 32, trade_fee_bps: 10, max_staleness: 100_000, ..w.terms() }
}

/// `buyer` buys a coin from `seller` above the mark: this moves the premium up.
fn buy_dear(w: &mut World, mkt: Address, buyer: &Owner, seller: &Owner, price: u64) {
    w.send(w.trade_ix(mkt, buyer, seller, U, price), &[&buyer.kp, &seller.kp]).unwrap();
}

/// A premium of 0.1% for eight hours on $10,000: the long pays the short $10.
#[test]
fn eight_hours_of_premium() {
    let mut w = World::new();
    let btc = w.market_with(&funding_terms(&w, 100));
    let (ann, bob) = (w.owner(2_000 * U), w.owner(2_000 * U));
    // 100 coins at 0.4% above the mark of $100: the premium moves a quarter of the way there, to 0.1%
    w.send(w.trade_ix(btc, &ann, &bob, 100 * U, 100_400_000), &[&ann.kp, &bob.kp]).unwrap();
    w.keeper();
    let start = (w.money(&ann), w.money(&bob));
    w.wait(72_000);
    w.price(btc, PRICE);
    w.keeper();
    assert_eq!((start.0 - w.money(&ann), w.money(&bob) - start.1), (10 * U, 10 * U));
    w.check();
}

/// Ten updates charge what one update over the same slots charges.
#[test]
fn funding_does_not_depend_on_who_cranks() {
    let mut w = World::new();
    let terms = funding_terms(&w, 100);
    let (often, once) = (w.market_with(&terms), w.market_with(&terms));
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    let (cat, dan) = (w.owner(100 * U), w.owner(100 * U));
    buy_dear(&mut w, often, &ann, &bob, 102 * U);
    buy_dear(&mut w, once, &cat, &dan, 102 * U);
    w.keeper();
    let start = (w.money(&ann), w.money(&bob), w.money(&cat), w.money(&dan));
    for _ in 0..10 {
        w.wait(720);
        w.price(often, PRICE);
    }
    w.price(once, PRICE);
    w.keeper();
    let paid = (start.0 - w.money(&ann), w.money(&bob) - start.1);
    assert_eq!(paid, (start.2 - w.money(&cat), w.money(&dan) - start.3));
    // the largest premium is the market's step, 0.75%: a quarter of it for eight hours, on $100, for a tenth of that
    assert_eq!(paid, (18_750, 18_750));
    w.check();
}

/// A premium counts from its trade on: who moves it just before an update earns nothing.
#[test]
fn a_trade_before_the_update_earns_nothing() {
    let mut w = World::new();
    let btc = w.market_with(&funding_terms(&w, 100));
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    let (eve, other) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(btc, &ann, &bob, U).unwrap();
    w.keeper();
    let start = (w.money(&ann), w.money(&bob));
    w.wait(7_200);
    buy_dear(&mut w, btc, &eve, &other, 102 * U);
    w.price(btc, PRICE);
    w.keeper();
    assert_eq!((w.money(&ann), w.money(&bob)), start);
    w.check();
}

/// What does not fit into the price step of a late update stays owed, and the next update charges it.
#[test]
fn a_late_update_carries_the_rest() {
    let mut w = World::new();
    let btc = w.market_with(&funding_terms(&w, 1_000));
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    buy_dear(&mut w, btc, &ann, &bob, 104_900_000);
    w.keeper();
    let start = w.money(&ann);
    w.wait(432_000);
    w.price(btc, PRICE);
    w.keeper();
    // the largest step is 0.75%
    assert_eq!(start - w.money(&ann), 750_000);
    w.wait(2);
    w.price(btc, PRICE);
    w.keeper();
    // 0.1875% per eight hours, on $100, for 48 hours and two more slots
    assert_eq!(start - w.money(&ann), 1_125_006);
    w.check();
}

/// The cross-margin buffer pays a winner before the loser has paid, up to half of it. What the loser and the bankruptcy
/// buffer pay later goes to the cross-margin buffer first.
#[test]
fn cross_margin_buffer_lends_to_a_winner() {
    let mut w = World::new();
    let btc = w.market_with(&Terms { max_front_bps: 5_000, ..w.terms() });
    w.donate(DEPOSIT_CROSS_MARGIN_BUFFER, btc, 80 * U);
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
    let (ann, bob) = (w.owner(40 * U), w.owner(200 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    let pots = |w: &World| ["crossMarginBuffer", "crossMarginLent", "bankruptcyBuffer",
        "realizedPool"].map(|p| w.of_market(btc, p) / U);
    w.prices_without_keeper(&[(btc, 91 * U)]);
    w.refresh(bob.pfl);
    assert_eq!((w.money(&bob), pots(&w)), (236 * U, [44, 36, 50, 0]));
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.refresh(bob.pfl);
    assert_eq!((w.money(&bob), pots(&w)), (236 * U, [44, 36, 50, 0]), "$12 more would be more than half");
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap(); // she owes $48 and has $40
    assert_eq!((w.money(&ann), pots(&w)), (0, [80, 0, 42, 12]));
    w.refresh(bob.pfl);
    assert_eq!((w.money(&bob), pots(&w)), (248 * U, [80, 0, 42, 0]));
    w.check();
}

/// A cross-margin buffer that a gain needs stays. What is above that can leave.
#[test]
fn cross_margin_buffer_stays_for_a_gain() {
    let mut w = World::new();
    let cross_margin_funder = Keypair::new();
    let btc = w.market_with(&Terms { cross_margin_buffer_auth: cross_margin_funder.pubkey(), ..w.terms() });
    let (ann, bob) = (w.owner(200 * U), w.owner(200 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.refresh(bob.pfl); // Ann has not paid: the market owes Bob $48
    assert_eq!(w.of_market(btc, "totalPosPnl"), 48 * U);
    w.donate(DEPOSIT_CROSS_MARGIN_BUFFER, btc, 200 * U);
    // half of the cross-margin buffer can be lent, so $96 stay for the $48
    let tok = create_tok_acc(&mut w.svm, &w.mint, &cross_margin_funder.pubkey(), 0);
    let take = |w: &World, amount| w.pay_ix(WITHDRAW_CROSS_MARGIN_BUFFER, btc, cross_margin_funder.pubkey(), tok,
        amount);
    w.refused(take(&w, 104 * U + 1), &[&cross_margin_funder], "the gain needs it");
    let (units, _) = w.send(take(&w, 104 * U), &[&cross_margin_funder]).unwrap();
    println!("       [core] cross-margin buffer above what a gain needs: {units} CU");
    w.refused(take(&w, 1), &[&cross_margin_funder], "the gain needs the rest");
    w.check();
}

/// While positions are open the bankruptcy buffer keeps the market's share of their worth. What is above that can
/// leave.
#[test]
fn the_bankruptcy_buffer_keeps_its_share() {
    let mut w = World::new();
    let backer = Keypair::new();
    let btc = w.market_with(&Terms { bankruptcy_buffer_auth: backer.pubkey(), min_bankruptcy_buffer_bps: 500,
        ..w.terms() });
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
    let (ann, bob) = (w.owner(200 * U), w.owner(200 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    // 5% of the $400 that are open
    let tok = create_tok_acc(&mut w.svm, &w.mint, &backer.pubkey(), 0);
    let take = |w: &World, amount| w.pay_ix(WITHDRAW_BANKRUPTCY_BUFFER, btc, backer.pubkey(), tok, amount);
    w.refused(take(&w, 30 * U + 1), &[&backer], "below the share");
    let (units, _) = w.send(take(&w, 30 * U), &[&backer]).unwrap();
    println!("       [core] bankruptcy buffer above the share: {units} CU");
    w.refused(take(&w, 1), &[&backer], "the share stays");
    // a new position is not refused, though the bankruptcy buffer is now below the share
    w.trade(btc, &ann, &bob, U).unwrap();
    w.refused(take(&w, 1), &[&backer], "below the share, nothing leaves");
    w.trade(btc, &bob, &ann, 5 * U).unwrap();
    assert_eq!(w.of_market(btc, "activeLegs"), 0);
    w.send(take(&w, 20 * U), &[&backer]).unwrap();
    assert_eq!(w.of_market(btc, "bankruptcyBuffer"), 0);
    w.check();
}

/// A market with a share of 0 keeps nothing: the whole bankruptcy buffer leaves with positions open.
#[test]
fn a_share_of_nothing() {
    let mut w = World::new();
    let backer = Keypair::new();
    let btc = w.market_with(&Terms { bankruptcy_buffer_auth: backer.pubkey(), ..w.terms() });
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
    let (ann, bob) = (w.owner(200 * U), w.owner(200 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    let tok = create_tok_acc(&mut w.svm, &w.mint, &backer.pubkey(), 0);
    w.send(w.pay_ix(WITHDRAW_BANKRUPTCY_BUFFER, btc, backer.pubkey(), tok, 50 * U), &[&backer]).unwrap();
    w.check();
}

/// Ann is long 4 coins and broke, and Dan is long one unit beside her. The one unit that would be left is too few for
/// Bob's side, so nobody keeps a contract, and the market stays open: the bankruptcy buffer is not empty (#481).
/// Nothing leaves the bankruptcy buffer until the units are cleared. Then positions open again.
#[test]
fn a_speck_does_not_end_the_market() {
    let mut w = World::new();
    let backer = Keypair::new();
    let btc = w.market_with(&Terms { bankruptcy_buffer_auth: backer.pubkey(), ..w.terms() });
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
    w.prices(&[(btc, 130 * U)]);
    let (ann, bob, dan) = (w.owner(52 * U), w.owner(1_000 * U), w.owner(10 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.trade(btc, &dan, &bob, 1).unwrap();
    w.prices_without_keeper(&[(btc, 112 * U)]);
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    let left = w.of_market(btc, "bankruptcyBuffer");
    assert_eq!(["status", "oiLong", "oiShort"].map(|p| w.of_market(btc, p)), [ACTIVE, 0, 0]);
    assert!(left > 0);
    let tok = create_tok_acc(&mut w.svm, &w.mint, &backer.pubkey(), 0);
    let take = |w: &World, amount| w.pay_ix(WITHDRAW_BANKRUPTCY_BUFFER, btc, backer.pubkey(), tok, amount);
    w.refused(take(&w, 1), &[&backer], "units without a contract are not cleared");
    for o in [&dan, &bob] {
        w.refresh(o.pfl);
        w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
    }
    w.trade(btc, &dan, &bob, U / 100).unwrap();
    assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "bankruptcyBuffer")), (ACTIVE, left));
    w.send(take(&w, left), &[&backer]).unwrap();
    w.check();
}

/// The loser is $80 short and there is no bankruptcy buffer. Both winners get the same share, whoever comes first.
#[test]
fn a_shortfall_is_shared() {
    for first in [0, 1] {
        let mut w = World::new();
        let btc = w.market();
        let (winners, loser) = ([w.owner(200 * U), w.owner(200 * U)], w.owner(220 * U));
        for o in &winners {
            w.trade(btc, o, &loser, 5 * U).unwrap();
        }
        w.prices_without_keeper(&[(btc, 130 * U)]);
        w.send(w.whole_portfolio_ix(vec![12], loser.pfl), &[]).unwrap();
        assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "realizedPool")), (WINDING_DOWN, 220 * U));
        let order = [&winners[first], &winners[1 - first]];
        for o in order {
            w.refresh(o.pfl);
            w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
            w.refresh(o.pfl);
            assert_eq!(w.money(o), 200 * U, "nobody is paid before the end");
        }
        w.refused(w.market_ix(RESOLVE, btc), &[], "in the slot of the wind-down");
        w.wait(1);
        w.send(w.market_ix(RESOLVE, btc), &[]).unwrap();
        for o in order {
            w.send(w.claim_ix(btc, o.pfl), &[]).unwrap();
            assert_eq!(w.money(o), 310 * U);
        }
        w.check();
    }
}

/// Ann is the only long, against three shorts of Bob and one of Cat, who has only `cats` dollars. Then Ann is closed as
/// broke, the bankruptcy buffer pays the $20 that are missing, and the shorts stand against nobody.
fn shorts_against_nobody(cats: u64) -> (World, Address, Owner, Owner) {
    let mut w = World::new();
    let btc = w.market();
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
    w.prices(&[(btc, 130 * U)]);
    let (ann, bob, cat) = (w.owner(52 * U), w.owner(1_000 * U), w.owner(cats * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.prices_without_keeper(&[(btc, 100 * U)]);
    w.trade(btc, &bob, &cat, U).unwrap();
    w.prices_without_keeper(&[(btc, 112 * U)]);
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    assert_eq!(["status", "bankruptcyBuffer", "oiLong", "oiShort"].map(|p| w.of_market(btc, p)), [ACTIVE, 30 * U, 0,
        0]);
    (w, btc, bob, cat)
}

/// The market stays open. Anybody can clear the shorts, they get what they won, and new traders come.
#[test]
fn a_side_without_the_other() {
    let (mut w, btc, bob, cat) = shorts_against_nobody(100);
    for o in [&cat, &bob] {
        w.refresh(o.pfl);
        w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
    }
    assert_eq!((w.money(&cat), w.money(&bob)), (88 * U, 1_084 * U));
    w.trade(btc, &cat, &bob, U).unwrap();
    assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "bankruptcyBuffer")), (ACTIVE, 30 * U));
    w.check();
}

/// The same with a short that is broke itself. The bankruptcy buffer pays the $2 and the market stays open: a side that
/// had no contract before cannot be cut further (#56, item 10).
#[test]
fn a_broke_side_without_the_other() {
    let (mut w, btc, bob, cat) = shorts_against_nobody(10);
    w.send(w.whole_portfolio_ix(vec![12], cat.pfl), &[]).unwrap();
    assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "bankruptcyBuffer")), (ACTIVE, 28 * U));
    w.refresh(bob.pfl);
    w.send(w.clear_ix(btc, bob.pfl), &[]).unwrap();
    let (dan, eve) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(btc, &dan, &eve, U).unwrap();
    assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "bankruptcyBuffer")), (ACTIVE, 28 * U));
    w.check();
}

/// A cut can leave a position that is worth no contract. It still locks the least margin, and nobody has to wait for
/// its owner: anybody can clear it, and then the owner can open again. It never stops the other side from closing
/// (#236).
#[test]
fn dust_keeps_its_margin() {
    let mut w = World::new();
    let btc = w.market_with(&Terms { min_mm: U, ..w.terms() });
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
    let (ann, bob, cat) = (w.owner(40 * U), w.owner(500 * U), w.owner(300 * U));
    let (dan, eve, fay) = (w.owner(10 * U), w.owner(10 * U), w.owner(10 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.trade(btc, &cat, &bob, 6 * U).unwrap();
    w.trade(btc, &cat, &dan, 1).unwrap();
    w.trade(btc, &cat, &eve, 5).unwrap();
    w.trade(btc, &fay, &bob, 2).unwrap();
    // Ann is broke, and six of ten shorts are left
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    w.keeper();
    w.trade(btc, &eve, &cat, 2).unwrap(); // two of the three contracts that Eve has left
    w.trade(btc, &bob, &fay, 2).unwrap(); // Fay closes everything
    assert!(w.markets_of(fay.pfl).is_empty());
    for o in [&dan, &eve] {
        assert_eq!(w.units(o, btc), 1);
        assert_eq!(w.of_portfolio(o.pfl, "totalLockedMm"), U);
        let free = w.of_portfolio(o.pfl, "capital");
        w.withdraw(o, free + 1).expect_err("the least margin");
        w.withdraw(o, free).unwrap();
        w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
        w.trade(btc, &cat, o, U / 100).unwrap();
        assert_eq!(w.of_portfolio(o.pfl, "totalLockedMm"), U);
    }
    w.refused(w.clear_ix(btc, bob.pfl), &[], "to clear a position that is worth something");
    w.keeper();
    w.check();
}

/// After a crash the mark lags. Who only closes agrees on any price; nobody opens there. Then the empty market takes
/// the real price at once.
#[test]
fn out_at_the_real_price() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob, cat) = (w.owner(25 * U), w.owner(50 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, U).unwrap();
    w.wait(2);
    let admin = w.admin.insecure_clone();
    let real = ix_update_oracle(w.core, btc, admin.pubkey(), 80 * U);
    w.refused(real, &[&admin], "too far for a market with positions");
    let open = w.trade_ix(btc, &cat, &bob, U, 82 * U);
    w.refused(open, &[&cat.kp, &bob.kp], "to open so far from the mark");
    let close = w.trade_ix(btc, &bob, &ann, U, 82 * U);
    w.send(close, &[&bob.kp, &ann.kp]).unwrap();
    assert_eq!((w.money(&ann), w.money(&bob)), (7 * U, 68 * U));
    w.price(btc, 80 * U);
    w.trade(btc, &cat, &bob, U).unwrap();
    w.check();
}

/// The maintenance margin pays five full price moves in which no keeper comes. Eight are too many: the bankruptcy
/// buffer pays.
#[test]
fn five_moves_without_a_keeper() {
    for moves in [5, 8] {
        let mut w = World::new();
        let btc = w.market();
        w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
        let (ann, bob) = (w.owner(100 * U), w.owner(1_000 * U));
        w.trade(btc, &bob, &ann, 10 * U).unwrap();
        w.prices(&[(btc, 104_700_000)]); // $53 are left, and $52.35 is the maintenance margin
        let mut price = 104_700_000;
        for _ in 0..moves {
            price += price * MAX_MOVE_BPS / 10_000;
            w.wait(2);
            w.price(btc, price);
        }
        let owes = 10 * (price - PRICE);
        let close = w.whole_portfolio_ix(vec![12], ann.pfl);
        if moves == 5 {
            w.refused(close, &[], "she can pay");
            w.refresh(ann.pfl);
            assert_eq!((w.money(&ann), w.of_market(btc, "bankruptcyBuffer")), (100 * U - owes, 50 * U));
        } else {
            w.send(close, &[]).unwrap();
            assert_eq!((w.money(&ann), w.of_market(btc, "bankruptcyBuffer")), (0, 150 * U - owes));
        }
        w.check();
    }
}

/// Two losses in two markets, and no keeper came. Both are paid out of the same purse, and no bankruptcy buffer pays
/// for a trader who still has money. (In the old Core the order of the refreshes could make a bankruptcy buffer pay.)
#[test]
fn two_losses_and_one_purse() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 1_000 * U);
    let (ann, bob) = (w.owner(2_000 * U), w.owner(5_000 * U));
    w.trade(btc, &bob, &ann, 10 * U).unwrap();
    w.trade(eth, &ann, &bob, 180 * U).unwrap();
    w.prices_without_keeper(&[(btc, 112 * U), (eth, 94 * U)]);
    let close = w.whole_portfolio_ix(vec![12], ann.pfl);
    w.refused(close, &[], "she can pay both");
    w.refresh(ann.pfl);
    assert_eq!((w.money(&ann), w.of_market(btc, "bankruptcyBuffer")), (800 * U, 1_000 * U));
    w.check();
}
