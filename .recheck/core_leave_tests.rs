//! Core Op 7 with the amount 0, then Op 19: an owner leaves with all money and the rent, whatever strangers pay in.
//! The promise is `OwnerCanAlwaysClose` in `Percolator/Core/Audit/Exit.lean`.
use super::*;
use crate::incentives_kit::lamports;
use crate::world::*;

const INVALID_PARAMS: &str = "Custom(";

/// Ann signs "take my 100, close my portfolio". Before it arrives, Sam pays one unit into her portfolio.
#[test]
fn a_stranger_cannot_keep_an_owner_from_her_rent() {
    let mut w = World::new();
    let ann = w.owner(100 * U);
    let (owner, sam) = (ann.kp.pubkey(), Keypair::new());
    let pennies = create_tok_acc(&mut w.svm, &w.mint, &sam.pubkey(), 2);
    let close = w.close_portfolio_ix(ann.pfl, owner);
    let exact = w.pay_ix(WITHDRAW, ann.pfl, owner, ann.tok, 100 * U);
    let all = w.pay_ix(WITHDRAW, ann.pfl, owner, ann.tok, 0);
    w.send(w.pay_ix(DEPOSIT, ann.pfl, sam.pubkey(), pennies, 1), &[&sam]).unwrap();

    // the exact amount leaves his unit behind, so the portfolio does not close and nothing happens
    w.send_all(&[exact, close.clone()], &[&ann.kp]).expect_err("one unit is left");
    assert_eq!(w.money(&ann), 100 * U + 1);

    // "all of it" is right whatever he paid in
    let (sol, rent) = (lamports(&w.svm, &owner), lamports(&w.svm, &ann.pfl));
    let (cu, _) = w.send_all(&[all.clone(), close], &[&ann.kp]).unwrap();
    println!("       [core] take everything out and close: {cu} CU");
    assert_eq!(token_amount(&w.svm, &ann.tok), 100 * U + 1);
    assert_eq!((lamports(&w.svm, &owner), lamports(&w.svm, &ann.pfl)), (sol + rent, 0));
    w.portfolios.retain(|p| *p != ann.pfl);
    w.check();
}

/// With an open position "all of it" is all free money, and the margin check is the same as for that amount.
#[test]
fn everything_with_an_open_position_is_the_free_money() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    let nobody = w.owner(1);
    w.withdraw(&nobody, 1).unwrap();
    let error = w.withdraw(&nobody, 0).expect_err("nothing is free");
    assert!(error.contains(INVALID_PARAMS), "{error}");
    w.trade(btc, &ann, &bob, U).unwrap();
    let free = w.of_portfolio(ann.pfl, "capital");
    let exact = w.withdraw(&ann, free).map(|_| ());
    let all = w.withdraw(&ann, 0).map(|_| ());
    assert_eq!(exact, all, "the same answer for the same amount");
    assert!(all.is_err(), "the position needs its initial margin");
    w.check();
}
