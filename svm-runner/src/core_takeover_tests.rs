//! Core on the real virtual machine: takeovers (Op 15). Stories that a trader or a liquidator would tell.
//! The promises cover the operation; these are spot checks. Markets start at $100, with 10% initial and 5% maintenance
//! margin and a liquidation fee of 0.5%.
use super::*;
use crate::world::*;

/// Closes what is broke in the portfolio. Anybody may call it.
fn close_broken(w: &World, o: &Owner) -> Instruction {
    w.whole_portfolio_ix(vec![12], o.pfl)
}

fn lock_is_full(w: &World, o: &Owner, mkt: Address) -> bool {
    w.of_position(o, mkt, "lockedMm") == w.of_position(o, mkt, "cachedMm")
}

/// The program says "this position is healthy", and not any other error.
fn healthy(w: &mut World, ix: &Instruction, taker: &Owner, why: &str) {
    let error = w.send(ix.clone(), &[&taker.kp]).expect_err(why);
    assert!(error.contains("Custom(116)"), "{why}: {error}");
}

/// Ann has $100 and ten long, Bob is on the other side, and Cat has money.
fn ten_long() -> (World, Address, Owner, Owner, Owner) {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob, cat) = (w.owner(100 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    (w, btc, ann, bob, cat)
}

/// A part is taken, and what is left has its full margin (#107). So nobody can take more, until the price falls again.
/// Then the rest goes. A few millionths of a dollar are left, from
/// settling losses that were rounded up. When the market ends, its creator gets them, and the vault is empty.
#[test]
fn a_part_and_then_the_rest() {
    let (mut w, btc, ann, bob, cat) = ten_long();
    let ix = w.takeover_ix(btc, ann.pfl, &cat, u64::MAX);
    healthy(&mut w, &ix, &cat, "nothing has happened yet");
    w.prices(&[(btc, 93 * U)]);
    assert_eq!(w.money(&ann), 30 * U);
    let (units, bytes) = w.takeover(btc, &ann, &cat).unwrap();
    println!("       [core] a takeover: {units} CU, {bytes} bytes");
    // $30 less the fee is 5% of what is left: 16.50 / (93 * 0.045)
    let left = w.units(&ann, btc);
    assert!((6 * U..61 * U / 10).contains(&left), "{left} are left");
    assert_eq!(w.units(&cat, btc) + left, 10 * U);
    assert!(lock_is_full(&w, &ann, btc) && lock_is_full(&w, &cat, btc));
    assert_eq!(w.money(&cat) - 1_000 * U, 30 * U - w.money(&ann), "the fee");
    let again = w.takeover_ix(btc, ann.pfl, &cat, u64::MAX);
    healthy(&mut w, &again, &cat, "the lock is full again");
    w.prices(&[(btc, 88_500_000)]);
    let pool = w.of_market(btc, "realizedPool");
    w.takeover(btc, &ann, &cat).unwrap();
    assert!(w.markets_of(ann.pfl).is_empty());
    assert_eq!(w.of_market(btc, "realizedPool"), pool, "a takeover rounds nothing into the pool");
    w.prices(&[(btc, 80 * U)]);
    w.trade(btc, &bob, &cat, 10 * U).unwrap();
    assert_eq!(w.money(&bob), 1_200 * U, "Bob gets everything he won");
    w.check();
    assert_eq!(w.money(&ann), 0, "her last money was the fee");
    w.all_withdraw([&bob, &cat]);
    let rest = token_amount(&w.svm, &w.vault);
    assert!(rest < 10 && rest == w.of_market(btc, "realizedPool"), "only roundings are left: {rest}");
    w.wait(MAX_STALENESS + 1);
    w.send(w.market_ix(START_WIND_DOWN, btc), &[]).unwrap();
    w.wait(1);
    w.send(w.market_ix(RESOLVE, btc), &[]).unwrap();
    let admin = w.admin.insecure_clone();
    let (key, prog) = (admin.pubkey(), TOKEN_PROGRAM_ID);
    let tok = create_tok_acc(&mut w.svm, &w.mint, &key, 0);
    w.send(ix_claim_reward(w.core, w.dex, btc, key, tok, w.mint, w.vault, prog, rest), &[&admin]).unwrap();
    assert_eq!(token_amount(&w.svm, &w.vault), 0);
    w.send(w.close_market_ix(btc, key), &[]).unwrap();
}

/// The whole position changes hands. The market keeps its contracts, the lock is the fee, and Cat wins when the price
/// comes back.
#[test]
fn the_whole_position() {
    let (mut w, btc, ann, bob, cat) = ten_long();
    w.prices(&[(btc, 90_400_000)]);
    let sides = ["oiLong", "oiShort", "rawBasisLong", "rawBasisShort", "activeLegs"];
    let before = sides.map(|s| w.of_market(btc, s));
    w.takeover(btc, &ann, &cat).unwrap();
    assert_eq!(sides.map(|s| w.of_market(btc, s)), before);
    assert!(w.markets_of(ann.pfl).is_empty());
    assert_eq!((w.units(&cat, btc), w.money(&ann), w.money(&cat)), (10 * U, 0, 1_004 * U));
    w.prices(&[(btc, 100 * U)]);
    assert_eq!((w.money(&cat), w.money(&bob)), (1_100 * U, 1_000 * U));
    w.check();
}

/// A piece takes no larger part of the lock than of the position (#107), and it helps: less is missing than before.
#[test]
fn the_fee_of_a_piece() {
    let (mut w, btc, ann, _bob, cat) = ten_long();
    w.prices(&[(btc, 90_400_000)]);
    let missing = |w: &World| w.of_position(&ann, btc, "cachedMm") - w.of_position(&ann, btc, "lockedMm");
    let before = missing(&w);
    let piece = w.takeover_ix(btc, ann.pfl, &cat, 2 * U);
    w.send(piece, &[&cat.kp]).unwrap();
    assert!(missing(&w) < before);
    // 0.5% of $180.80 would be $0.904
    assert_eq!((w.units(&ann, btc), w.money(&ann)), (8 * U, 3_200_000));
    assert_eq!(w.money(&cat), 1_000_800_000);
    w.check();
}

/// Five price moves without a keeper take a position from its maintenance margin to less, but not to zero. It is still
/// taken over, and no pot pays.
#[test]
fn after_five_moves_without_a_keeper() {
    let (mut w, btc, ann, bob, cat) = ten_long();
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
    w.donate(DEPOSIT_CROSS_MARGIN_BUFFER, btc, 50 * U);
    w.prices(&[(btc, 95 * U)]);
    let mut price = 95 * U;
    for _ in 0..5 {
        price -= price * MAX_MOVE_BPS / 10_000;
    }
    w.prices_without_keeper(&[(btc, price)]);
    let late = w.takeover_ix(btc, ann.pfl, &cat, u64::MAX);
    w.refused(late, &[&cat.kp], "the loss is not booked yet");
    w.refresh(ann.pfl);
    w.takeover(btc, &ann, &cat).unwrap();
    w.refresh(bob.pfl);
    assert_eq!(["bankruptcyBuffer", "crossMarginBuffer", "crossMarginLent"].map(|p| w.of_market(btc, p)), [50 * U,
        50 * U, 0]);
    w.check();
}

/// Ann is long BTC and short ETH, with $200 and ten of each.
fn hedge() -> (World, Address, Address, Owner, Owner, Owner, Owner) {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob, late, cat) = (w.owner(200 * U), w.owner(1_000 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.trade(eth, &late, &ann, 10 * U).unwrap();
    (w, btc, eth, ann, bob, late, cat)
}

/// Both prices fall. Ann loses in BTC and wins as much in ETH, but the losers there have not paid. The gain holds a
/// takeover off (#265), only as long as its price is young. The healthy side is never taken (#338).
#[test]
fn a_gain_holds_it_off_while_its_price_is_young() {
    let (mut w, btc, eth, ann, _bob, _late, cat) = hedge();
    w.prices_without_keeper(&[(btc, 87 * U), (eth, 87 * U)]);
    w.refresh(ann.pfl);
    assert_eq!((w.money(&ann), w.of_portfolio(ann.pfl, "totalMm")), (70 * U, 87 * U));
    let [losing, winning] = [btc, eth].map(|m| w.takeover_ix(m, ann.pfl, &cat, u64::MAX));
    healthy(&mut w, &losing, &cat, "all of it together covers the margins");
    healthy(&mut w, &winning, &cat, "the winning side");
    w.wait(MAX_STALENESS - 1);
    w.price(btc, 87 * U);
    healthy(&mut w, &losing, &cat, "the price of ETH is just young enough");
    w.wait(2);
    w.price(btc, 87 * U);
    let error = w.send(winning, &[&cat.kp]).unwrap_err();
    assert!(error.contains("Custom(106)"), "nothing is taken over at an old price: {error}");
    w.send(losing, &[&cat.kp]).unwrap();
    assert!(lock_is_full(&w, &ann, btc) && w.units(&ann, eth) == 10 * U);
    w.check();
}

/// The same hedge a dollar lower: the losing side has less than three fifths of its margin and is taken, also in the
/// slot of the new price. Once the losers of ETH have paid, the gain is money, and nobody can take anything.
#[test]
fn the_losing_side_of_a_hedge() {
    let (mut w, btc, eth, ann, _bob, late, cat) = hedge();
    w.prices_without_keeper(&[(btc, 86 * U), (eth, 86 * U)]);
    w.refresh(ann.pfl);
    let mut hidden = w.takeover_ix(btc, ann.pfl, &cat, u64::MAX);
    hidden.accounts.pop();
    hidden.data.truncate(9);
    w.refused(hidden, &[&cat.kp], "her gain in ETH is left out");
    let winning = w.takeover_ix(eth, ann.pfl, &cat, u64::MAX);
    healthy(&mut w, &winning, &cat, "the winning side");
    let piece = w.takeover_ix(btc, ann.pfl, &cat, U);
    w.send(piece, &[&cat.kp]).unwrap();
    assert_eq!((w.units(&ann, btc), w.units(&ann, eth)), (9 * U, 10 * U));
    w.refresh(late.pfl);
    w.refresh(ann.pfl);
    assert!(lock_is_full(&w, &ann, btc));
    let losing = w.takeover_ix(btc, ann.pfl, &cat, u64::MAX);
    healthy(&mut w, &losing, &cat, "the gain is paid");
    w.check();
}

/// Ann is long in two markets, and one of them falls by 30%. Somebody takes pieces in time: the bankruptcy buffer pays
/// nothing, and the lock of the other position stays whole (#336).
#[test]
fn taken_over_in_time() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    for m in [btc, eth] {
        w.donate(DEPOSIT_BANKRUPTCY_BUFFER, m, 50 * U);
    }
    let (ann, bob, cat) = (w.owner(200 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.trade(eth, &ann, &bob, 10 * U).unwrap();
    let (mut price, mut taken) = (100 * U, 0);
    while price > 70 * U {
        price -= price * MAX_MOVE_BPS / 10_000;
        w.prices(&[(btc, price)]);
        if w.units(&ann, btc) > 0 && !lock_is_full(&w, &ann, btc) {
            w.takeover(btc, &ann, &cat).unwrap();
            taken += 1;
        }
        assert_eq!((w.of_position(&ann, eth, "lockedMm"), w.units(&ann, eth)), (50 * U, 10 * U));
    }
    println!("       [core] {taken} takeovers in time, {} contracts left", w.units(&ann, btc));
    assert!(taken > 1);
    for m in [btc, eth] {
        assert_eq!((w.of_market(m, "status"), w.of_market(m, "bankruptcyBuffer")), (ACTIVE, 50 * U));
    }
    w.check();
}

/// A loss in BTC takes all of Ann's free money. Then a small loss in ETH is enough to take that position over, and no
/// pot pays. The lock of the BTC position is full, so it stays.
#[test]
fn after_a_loss_in_another_market() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let pots = [(DEPOSIT_BANKRUPTCY_BUFFER, "bankruptcyBuffer"), (DEPOSIT_CROSS_MARGIN_BUFFER, "crossMarginBuffer")];
    for m in [btc, eth] {
        for (op, _) in pots {
            w.donate(op, m, 50 * U);
        }
    }
    let (ann, bob, cat) = (w.owner(160 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.trade(eth, &ann, &bob, 5 * U).unwrap();
    w.prices(&[(btc, 92 * U)]);
    let early = w.takeover_ix(eth, ann.pfl, &cat, u64::MAX);
    healthy(&mut w, &early, &cat, "$80 are more than the $71 of margin");
    w.prices(&[(eth, 98 * U)]);
    let other = w.takeover_ix(btc, ann.pfl, &cat, u64::MAX);
    healthy(&mut w, &other, &cat, "this lock is full");
    w.takeover(eth, &ann, &cat).unwrap();
    assert!(w.units(&ann, btc) == 10 * U && lock_is_full(&w, &ann, btc) && lock_is_full(&w, &ann, eth));
    for m in [btc, eth] {
        assert_eq!(pots.map(|(_, pot)| w.of_market(m, pot)), [50 * U; 2]);
    }
    w.check();
}

/// Who is broke cannot be taken over, and the attempt changes nothing. Closing is the way, and the bankruptcy buffer
/// pays.
#[test]
fn a_broke_position_is_not_taken() {
    let (mut w, btc, ann, _bob, cat) = ten_long();
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 100 * U);
    w.prices_without_keeper(&[(btc, 85 * U)]);
    let before = [ann.pfl, cat.pfl, btc].map(|a| w.data(a));
    let ix = w.takeover_ix(btc, ann.pfl, &cat, u64::MAX);
    w.refused(ix.clone(), &[&cat.kp], "a broke position");
    let settle = w.whole_portfolio_ix(vec![10], ann.pfl);
    w.send_all(&[settle, ix], &[&cat.kp]).expect_err("nobody can settle it either");
    assert!([ann.pfl, cat.pfl, btc].map(|a| w.data(a)) == before);
    w.send(close_broken(&w, &ann), &[]).unwrap();
    assert_eq!(w.of_market(btc, "bankruptcyBuffer"), 50 * U);
    w.check();
}

/// Who may take: an owner who signs, has the money, and does not hold the other side.
#[test]
fn who_may_take_over() {
    let (mut w, btc, ann, bob, cat) = ten_long();
    let poor = w.owner(U);
    w.prices(&[(btc, 90_400_000)]);
    let ix = w.takeover_ix(btc, ann.pfl, &poor, u64::MAX);
    w.refused(ix, &[&poor.kp], "no money for the margin");
    let ix = w.takeover_ix(btc, ann.pfl, &bob, u64::MAX);
    w.refused(ix, &[&bob.kp], "a taker on the other side");
    let ix = w.takeover_ix(btc, ann.pfl, &ann, u64::MAX);
    w.refused(ix, &[&ann.kp], "to take over oneself");
    let mut ix = w.takeover_ix(btc, ann.pfl, &cat, u64::MAX);
    ix.accounts[3] = AccountMeta::new_readonly(poor.kp.pubkey(), true);
    w.refused(ix, &[&poor.kp], "for somebody else's portfolio");
    let mut ix = w.takeover_ix(btc, ann.pfl, &cat, u64::MAX);
    ix.accounts[3].is_signer = false;
    w.refused(ix, &[], "the taker's owner does not sign");
    let ix = w.takeover_ix(btc, ann.pfl, &cat, 0);
    w.refused(ix, &[&cat.kp], "nothing is asked for");
    for account in [ann.pfl, cat.pfl, btc, w.dex] {
        let ix = w.takeover_ix(btc, ann.pfl, &cat, u64::MAX);
        w.wrong_lengths(account, &ix, &[&cat.kp]);
    }
    w.takeover(btc, &ann, &cat).unwrap();
    w.check();
}

/// Ann and Cat have positions in `each` markets, and `same` of these markets are the same. One of them falls, and
/// nothing is settled yet. Returns that market, Ann and Cat.
pub(crate) fn many_markets(w: &mut World, each: usize, same: usize) -> (Address, Owner, Owner) {
    w.new_dex();
    let markets: Vec<Address> = (0..2 * each - same).map(|_| w.market()).collect();
    let (ann, cat, bob) = (w.owner((5 * each as u64 + 50) * U), w.owner(1_000 * U), w.owner(2_000 * U));
    let common = markets[each - 1];
    for (o, theirs) in [(&ann, &markets[..each]), (&cat, &markets[each - same..])] {
        for m in theirs {
            w.trade(*m, o, &bob, U).unwrap();
            let next = w.owner(200 * U);
            w.trade(*m, &bob, &next, U).unwrap(); // Bob needs the place again
        }
    }
    w.prices_without_keeper(&[(common, 46 * U)]);
    (common, ann, cat)
}

/// Both are settled and Cat takes the position, in one transaction: with the most markets that there can be, and with
/// the most positions in the same markets.
#[test]
fn fifteen_markets_in_a_takeover() {
    for same in [1, 8] {
        let mut w = World::new();
        let (mkt, ann, cat) = many_markets(&mut w, 8, same);
        let [one, two] = [&ann, &cat].map(|o| w.whole_portfolio_ix(vec![10], o.pfl));
        let take = w.takeover_ix(mkt, ann.pfl, &cat, u64::MAX);
        let (units, bytes) = w.send_all(&[one, two, take], &[&cat.kp]).unwrap();
        println!("       [core] settle both and take over, {} markets: {units} CU, {bytes} bytes", 16 - same);
        assert!(w.units(&ann, mkt) < U);
        assert_eq!(w.units(&ann, mkt) + w.units(&cat, mkt), 2 * U);
        w.check();
    }
}

/// Two hundred moves down and back up on a side that was cut, where each move leaves something over (#440). Nobody
/// settles in between. Both indexes come back to the unit.
#[test]
fn down_and_up_on_a_cut_side() {
    let mut w = World::new();
    let btc = w.market();
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
    let (ann, bob, dan) = (w.owner(100 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.trade(btc, &dan, &bob, 3 * U).unwrap();
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.send(close_broken(&w, &ann), &[]).unwrap();
    assert_eq!(w.of_market(btc, "oiShort"), 3 * U);
    assert_eq!(w.of_market(btc, "rawBasisShort"), 13 * U, "the short side is cut");
    let before = (w.of_market(btc, "kLong"), w.of_market(btc, "kShort"));
    for _ in 0..200 {
        for price in [88 * U - 1_000, 88 * U] {
            w.wait(1);
            w.price(btc, price);
        }
    }
    assert_eq!((w.of_market(btc, "kLong"), w.of_market(btc, "kShort")), before);
    assert_eq!(w.of_market(btc, "remShort"), 0);
}
