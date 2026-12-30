//! The rule "insurance leaves only when no gain needs it" (76357670).
use super::*;

impl Scene {
    /// Bob's loss, printed with what was reached.
    fn says(&mut self, what: &str) {
        let coins = self.w.units(&self.eve, self.btc) / U;
        println!("OPEN {what}: Eve holds {coins} coins with ${}, Bob loses {}", self.w.money(&self.eve) / U, self.bob_loses());
    }
}

/// The routes of the matrix that end her own market, with the end one slot later.
#[test]
fn the_market_ends_one_slot_later() {
    for keyed in [true, false] {
        let mut s = scene_with(false, keyed);
        let (tok, own) = (s.borrowed(1_000 * U), s.own);
        let key = s.eve.kp.pubkey();
        s.send(&[
            s.pay(DEPOSIT_INSURANCE, own, tok, 1_000),
            s.buys(200),
            s.w.whole_portfolio_ix(vec![12], s.losers[0].pfl),
            s.w.clear_ix(own, s.cat.pfl),
        ]).unwrap();
        s.w.wait(1);
        let w = &s.w;
        let fees = ix_claim_reward(w.core, w.dex, own, key, tok, w.mint, w.vault, TOKEN_PROGRAM_ID, 1_000 * U);
        let out = if keyed { s.pay(WITHDRAW_INSURANCE, own, tok, 1_000) } else { fees };
        let sent = s.send(&[s.w.market_ix(RESOLVE, own), s.w.claim_ix(own, s.eve.pfl), out]);
        assert!(sent.is_ok(), "{sent:?}");
        assert_eq!(token_amount(&s.w.svm, &tok), 1_000 * U, "the loan is back after one slot");
        s.says(&format!("loan for one slot, keyed {keyed}"));
    }
}

/// Eve and her friends have $1,000 each and trade in a market of their own. Each books the gain there only when it is
/// their turn. `trick`: the same $1,000 of insurance is in that market while they open, for one slot.
fn friends_open(trick: bool) -> (u64, u64, u64) {
    const COINS: [u64; 4] = [10, 40, 160, 640];
    let mut w = World::new();
    let btc = w.market();
    let bob = w.owner(1_000_000 * U);
    let friends: Vec<Owner> = COINS.iter().map(|_| w.owner(1_000 * U)).collect();
    let key = friends[0].kp.insecure_clone();
    let own = w.market_with(&Terms {
        im_bps: 125, mm_bps: 105, liq_fee_bps: 0, max_move_bps: 20, max_front_bps: 10_000,
        insurance_auth: key.pubkey(), reward_recipient: key.pubkey(), ..w.terms()
    });
    let (loser, cat) = (w.owner(1_100 * U), w.owner(2_200 * U));
    for (f, n) in friends.iter().zip(COINS) {
        w.trade(own, f, &loser, n * U).unwrap();
    }
    let mut price = PRICE;
    while price < 2 * PRICE {
        price = (price + price * 20 / 10_000).min(2 * PRICE);
        w.wait(2);
        w.price(own, price);
        w.price(btc, PRICE);
    }
    let tok = create_tok_acc(&mut w.svm, &w.mint, &key.pubkey(), 1_000 * U);
    let all = |w: &World| friends.iter().chain([&loser, &cat]).map(|o| w.money(o)).sum::<u64>();
    let (had, slot) = (all(&w), get_slot(&w.svm));
    let mut coins = 0;
    for (i, (f, n)) in friends.iter().zip(COINS).enumerate() {
        if trick {
            w.trade(own, &cat, f, n * U).unwrap();
            if i == 0 {
                w.send(w.pay_ix(DEPOSIT_INSURANCE, own, key.pubkey(), tok, 1_000 * U), &[&key]).unwrap();
            }
        }
        // the most that this friend can open now
        let (gain, owed) = (w.of_position(f, own, "posPnl"), w.of_market(own, "totalPosPnl"));
        let funds = w.of_market(own, "insurance") + w.of_market(own, "realizedPool");
        let counts = if owed == 0 { 0 } else { (gain as u128 * funds.min(owed) as u128 / owed as u128) as u64 };
        let margin = if trick { 0 } else { w.of_portfolio(f.pfl, "totalIm") };
        let units = (w.money(f) - margin + counts) / 10; // 10% of $100
        if !trick {
            // without the trick they first close at home, and the losers pay what they have
            w.trade(own, &cat, f, n * U).unwrap();
        }
        let units = if trick { units } else { w.money(f) / 10 };
        w.trade(btc, f, &bob, units).unwrap();
        println!("  friend {i}: money {}, unpaid gain {}, counts {counts}, opens {} coins", w.money(f) / U, gain / U, units / U);
        coins += units / U;
    }
    if trick {
        w.send(w.whole_portfolio_ix(vec![12], loser.pfl), &[]).unwrap();
        w.send(w.clear_ix(own, cat.pfl), &[]).unwrap();
        w.wait(1);
        let ixs = [w.market_ix(RESOLVE, own), w.pay_ix(WITHDRAW_INSURANCE, own, key.pubkey(), tok, 1_000 * U)];
        w.send_all(&ixs, &[&key]).unwrap();
        assert_eq!((token_amount(&w.svm, &tok), get_slot(&w.svm) - slot), (1_000 * U, 1));
        for f in &friends {
            w.send(w.claim_ix(own, f.pfl), &[]).unwrap();
        }
        assert!(had - all(&w) < 10, "but for roundings they have what they had");
    }
    let lack: u64 = friends.iter().map(|f| w.of_portfolio(f.pfl, "totalIm").saturating_sub(w.money(f))).sum();
    // nobody comes for eight updates
    w.refresh(bob.pfl);
    let before = w.money(&bob);
    let mut price = PRICE;
    for _ in 0..8 {
        price -= price * MAX_MOVE_BPS / 10_000;
        w.wait(2);
        w.price(btc, price);
    }
    let units: u64 = friends.iter().map(|f| w.units(f, btc)).sum();
    let won = (units as u128 * (PRICE - price) as u128 / U as u128) as u64;
    for f in &friends {
        if w.send(w.whole_portfolio_ix(vec![12], f.pfl), &[]).is_err() {
            w.refresh(f.pfl);
        }
    }
    w.refresh(bob.pfl);
    if w.of_market(btc, "status") == WINDING_DOWN {
        for o in friends.iter().chain([&bob]) {
            if w.units(o, btc) > 0 {
                w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
            }
        }
        w.wait(1);
        w.send(w.market_ix(RESOLVE, btc), &[]).unwrap();
        w.send(w.claim_ix(btc, bob.pfl), &[]).unwrap();
    }
    (coins, lack, won - (w.money(&bob) - before))
}

#[test]
fn one_loan_for_four_openings() {
    for trick in [false, true] {
        let (coins, lack, lost) = friends_open(trick);
        println!("trick {trick}: four friends with $1,000 each hold {coins} coins, {lack} short of the initial margins; Bob loses {lost}");
    }
}

/// The rule counts booked gains. Ann has won, and nobody has refreshed her yet.
#[test]
fn a_gain_that_is_not_booked_keeps_nothing() {
    for first in [false, true] {
        let mut w = World::new();
        let insurer = w.owner(U);
        let btc = w.market_with(&Terms { insurance_auth: insurer.kp.pubkey(), max_front_bps: 10_000, ..w.terms() });
        let (ann, bob) = (w.owner(200 * U), w.owner(200 * U));
        w.donate(DEPOSIT_INSURANCE, btc, 40 * U);
        w.trade(btc, &ann, &bob, 4 * U).unwrap();
        w.prices_without_keeper(&[(btc, 112 * U)]);
        if first {
            w.refresh(ann.pfl);
        }
        let owed = w.of_market(btc, "totalPosPnl");
        let sent = w.send(w.pay_ix(WITHDRAW_INSURANCE, btc, insurer.kp.pubkey(), insurer.tok, 40 * U), &[&insurer.kp]);
        println!("Ann has won $48. Refreshed before: {first}. The market says it owes {owed}. All insurance out: {:?}",
            sent.map(|_| "paid"));
    }
}

/// The market winds down. No gain is paid from the insurance any more, but it stays locked until the end.
#[test]
fn locked_while_the_market_winds_down() {
    for front in [10_000, 5_000, 100] {
        let mut w = World::new();
        let insurer = w.owner(U);
        let btc = w.market_with(&Terms { insurance_auth: insurer.kp.pubkey(), max_front_bps: front, ..w.terms() });
        let (ann, bob) = (w.owner(200 * U), w.owner(200 * U));
        w.donate(DEPOSIT_INSURANCE, btc, 1_000 * U);
        w.trade(btc, &ann, &bob, 4 * U).unwrap();
        w.prices_without_keeper(&[(btc, 112 * U)]);
        w.wait(MAX_STALENESS + 1);
        w.send(w.market_ix(START_WIND_DOWN, btc), &[]).unwrap();
        w.refresh(ann.pfl);
        w.refresh(ann.pfl);
        let owed = w.of_market(btc, "totalPosPnl");
        let most = |w: &World| {
            let (mut low, mut high) = (0, w.of_market(btc, "insurance"));
            while low < high {
                let n = low + (high - low + 1) / 2;
                let mut t = World { svm: w.svm.clone(), payer: w.payer.insecure_clone(), admin: w.admin.insecure_clone(),
                    markets: w.markets.clone(), portfolios: w.portfolios.clone(), used: vec![], inner: vec![], ..*w };
                let ix = t.pay_ix(WITHDRAW_INSURANCE, btc, insurer.kp.pubkey(), insurer.tok, n);
                if t.send(ix, &[&insurer.kp]).is_ok() { low = n } else { high = n - 1 }
            }
            low
        };
        let free = most(&w);
        // the end: Bob pays, Ann is paid, and the insurance was not touched
        w.refresh(bob.pfl);
        for o in [&ann, &bob] {
            w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
        }
        let before_end = most(&w);
        w.wait(1);
        w.send(w.market_ix(RESOLVE, btc), &[]).unwrap();
        w.send(w.claim_ix(btc, ann.pfl), &[]).unwrap();
        println!("maxFrontBps {front}: winds down, owes {owed}; of 1000000000 insurance {free} can leave, {before_end} once Bob has \
            paid; at the end Ann has {}, insurance {}", w.money(&ann), w.of_market(btc, "insurance"));
    }
}

/// While the market trades: a gain that is a little more than the market may lend holds all of the insurance.
#[test]
fn a_small_gain_holds_all() {
    for (front, more) in [(100, false), (100, true)] {
        let mut w = World::new();
        let insurer = w.owner(U);
        let btc = w.market_with(&Terms { insurance_auth: insurer.kp.pubkey(), max_front_bps: front, ..w.terms() });
        let (ann, bob) = (w.owner(200 * U), w.owner(200 * U));
        w.donate(DEPOSIT_INSURANCE, btc, 1_000 * U);
        w.trade(btc, &ann, &bob, 4 * U).unwrap();
        // $1 a coin is $4, $3 a coin is $12, and the market may lend $10
        w.prices_without_keeper(&[(btc, if more { 103 * U } else { 101 * U })]);
        w.refresh(ann.pfl);
        let take = |w: &World, n| w.pay_ix(WITHDRAW_INSURANCE, btc, insurer.kp.pubkey(), insurer.tok, n);
        let (all, some) = (w.of_market(btc, "insurance"), 100);
        let sent = [all, some].map(|n| w.send(take(&w, n), &[&insurer.kp]).map(|_| "paid"));
        println!("maxFrontBps {front}, owes {}, lent {}: all of {all}: {:?}, {some} atoms: {:?}", w.of_market(btc, "totalPosPnl"),
            w.of_market(btc, "insFronted"), sent[0], sent[1]);
        if more {
            w.refresh(bob.pfl);
            w.refresh(ann.pfl);
            let left = w.of_market(btc, "insurance");
            println!("  after two refreshes: {:?}", w.send(take(&w, left), &[&insurer.kp]).map(|_| "paid"));
        }
    }
}

/// Issue 457: Eve's lock is empty and nothing is free. `atom`: the price then rises by its smallest step, and the
/// market cannot pay that gain, because another loser has not been refreshed.
#[test]
fn one_atom_keeps_an_empty_position() {
    for (atom, losers_first) in [(false, false), (true, false), (true, true)] {
        let mut w = World::new();
        let btc = w.market();
        w.donate(DEPOSIT_BUFFER, btc, 100 * U);
        let (eve, bob) = (w.owner(10 * U), w.owner(1_000 * U));
        let (winner, loser) = (w.owner(1_000 * U), w.owner(1_000 * U));
        w.trade(btc, &loser, &winner, 10 * U).unwrap();
        w.trade(btc, &eve, &bob, U).unwrap();
        w.prices_without_keeper(&[(btc, 90 * U)]);
        w.refresh(winner.pfl);
        w.refresh(eve.pfl);
        if atom {
            w.wait(2);
            w.price(btc, 90 * U + 1);
        }
        if losers_first {
            w.refresh(loser.pfl);
        }
        let mut calls = vec![];
        for op in [10, 12, 10, 12] {
            let sent = w.send(w.whole_portfolio_ix(vec![op], eve.pfl), &[]).map(|_| "ok");
            calls.push((op, sent, w.units(&eve, btc) / U));
        }
        let has = (w.money(&eve), w.of_position(&eve, btc, "posPnl"));
        let before = w.of_market(btc, "buffer");
        w.wait(2);
        let price = w.of_market(btc, "markPrice");
        w.price(btc, price - price * MAX_MOVE_BPS / 10_000);
        let _ = w.send(w.whole_portfolio_ix(vec![12], eve.pfl), &[]);
        println!("atom {atom}, losers first {losers_first}: money and gain {has:?}, (op, result, coins left) {calls:?}; the next step \
            costs the buffer {}", before as i64 - w.of_market(btc, "buffer") as i64);
    }
}

/// A market ends as most do: a loser is broke and there is no buffer. Its insurance pays no gain any more, and it is
/// held until the last position is cleared. Dan holds one contract and hands it on before each attempt to clear it.
#[test]
fn held_for_nothing_after_a_shortfall() {
    for front in [10_000, 1_000, 100] {
        let mut w = World::new();
        let insurer = w.owner(U);
        let btc = w.market_with(&Terms { insurance_auth: insurer.kp.pubkey(), max_front_bps: front, ..w.terms() });
        w.donate(DEPOSIT_INSURANCE, btc, 1_000 * U);
        let (ann, bob, dan) = (w.owner(1_000 * U), w.owner(400 * U), w.owner(U));
        w.trade(btc, &ann, &bob, 40 * U).unwrap();
        w.trade(btc, &dan, &ann, 1).unwrap();
        w.prices_without_keeper(&[(btc, 112 * U)]);
        w.send(w.whole_portfolio_ix(vec![12], bob.pfl), &[]).unwrap();
        assert_eq!(w.of_market(btc, "status"), WINDING_DOWN);
        w.refresh(ann.pfl);
        w.refresh(dan.pfl);
        w.send(w.clear_ix(btc, ann.pfl), &[]).unwrap();
        let state = ["realizedPool", "totalPosPnl", "insurance"].map(|n| w.of_market(btc, n));
        let copy = |w: &World| World { svm: w.svm.clone(), payer: w.payer.insecure_clone(), admin: w.admin.insecure_clone(),
            markets: w.markets.clone(), portfolios: w.portfolios.clone(), used: vec![], inner: vec![], ..*w };
        let most = |w: &World| {
            let (mut low, mut high) = (0, w.of_market(btc, "insurance"));
            while low < high {
                let n = low + (high - low + 1) / 2;
                let mut t = copy(w);
                let ix = t.pay_ix(WITHDRAW_INSURANCE, btc, insurer.kp.pubkey(), insurer.tok, n);
                if t.send(ix, &[&insurer.kp]).is_ok() { low = n } else { high = n - 1 }
            }
            low
        };
        let free = most(&w);
        // Dan moves on, for two signatures and one new portfolio each time
        let (mut holder, mut moved, mut units) = (dan, 0, 0);
        for _ in 0..30 {
            w.wait(100);
            let next = w.owner(U);
            let clears = w.clear_ix(btc, holder.pfl);
            match w.trade(btc, &next, &holder, 1) {
                Ok((n, _)) => units = n,
                Err(e) => { println!("  the hand-over is refused: {e}"); break }
            }
            w.send(clears, &[]).expect_err("nothing is there any more");
            w.refused(w.market_ix(RESOLVE, btc), &[], "a position is left");
            moved += 1;
            holder = next;
        }
        let later = most(&w);
        w.refresh(holder.pfl);
        w.send(w.clear_ix(btc, holder.pfl), &[]).unwrap();
        w.wait(1);
        w.send(w.market_ix(RESOLVE, btc), &[]).unwrap();
        let before = w.money(&ann);
        w.send(w.claim_ix(btc, ann.pfl), &[]).unwrap();
        println!("maxFrontBps {front}: pool, owed, insurance {state:?}; {free} of the insurance can leave; after {moved} hand-overs \
            ({units} CU each) and {} slots {later}; at the end Ann is paid {}, insurance {}", moved * 100, w.money(&ann) - before,
            w.of_market(btc, "insurance"));
    }
}
