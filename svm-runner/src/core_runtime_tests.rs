//! Core and the real runtime: cases that lie outside of one instruction, or outside of what a promise speaks of.
use super::*;
use crate::new_market::{ix_new_market, Terms};
use crate::world::*;

pub(crate) fn sol_ix(from: Address, to: Address, lamports: u64) -> Instruction {
    let data = [&2u32.to_le_bytes()[..], &lamports.to_le_bytes()].concat();
    Instruction {
        program_id: SYSTEM_PROGRAM_ID,
        accounts: vec![AccountMeta::new(from, true), AccountMeta::new(to, false)],
        data,
    }
}

/// A real bug of an old version: close a portfolio, send SOL back to it, and use it again, all in one transaction.
#[test]
fn closed_and_used_again_in_one_transaction() {
    let mut w = World::new();
    let ann = w.owner(U);
    let open = w.data(ann.pfl);
    let owner = ann.kp.pubkey();
    let close = [w.pay_ix(WITHDRAW, ann.pfl, owner, ann.tok, U), w.close_portfolio_ix(ann.pfl, owner),
        sol_ix(w.payer.pubkey(), ann.pfl, 10_000_000)];
    for again in [w.pay_ix(DEPOSIT, ann.pfl, owner, ann.tok, U), w.whole_portfolio_ix(vec![10], ann.pfl)] {
        let error = w.send_all(&[&close[..], &[again]].concat(), &[&ann.kp]).expect_err("it is closed");
        assert!(error.contains("InstructionError(3, "), "only the last one is refused: {error}");
        assert!(w.data(ann.pfl) == open, "and the whole transaction with it");
    }
    w.send_all(&close, &[&ann.kp]).unwrap();
    let left = w.svm.get_account(&ann.pfl).unwrap();
    assert_eq!((left.lamports, left.data.len(), left.owner), (10_000_000, 0, SYSTEM_PROGRAM_ID));
    w.portfolios.clear();
    w.check();
}

/// The same with a market: close it, send SOL back, and create a market there, all in one transaction.
#[test]
fn a_closed_market_is_not_used_again() {
    let mut w = World::new();
    let key = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
    let create = ix_new_market(w.core, w.dex, key.pubkey(), w.mint, w.admin.pubkey(), &w.terms());
    w.send(create.clone(), &[&key]).unwrap();
    w.wait(MAX_STALENESS + 1);
    for op in [START_WIND_DOWN, RESOLVE] {
        w.send(w.market_ix(op, key.pubkey()), &[]).unwrap();
        w.wait(1);
    }
    let close = w.close_market_ix(key.pubkey(), w.admin.pubkey());
    let refill = sol_ix(w.payer.pubkey(), key.pubkey(), 10_000_000);
    let error = w.send_all(&[close.clone(), refill.clone(), create], &[&key]).expect_err("it is closed");
    assert!(error.contains("InstructionError(2, "), "only the last one is refused: {error}");
    w.send_all(&[close, refill], &[]).unwrap();
    let left = w.svm.get_account(&key.pubkey()).unwrap();
    assert_eq!((left.lamports, left.data.len(), left.owner), (10_000_000, 0, SYSTEM_PROGRAM_ID));
}

/// A DEX, a market and a portfolio each start in an account that was made for them. Without SOL it would be gone after
/// the transaction, so it is refused. What it held before does not matter.
#[test]
fn a_new_record_starts_clean() {
    let mut w = World::new();
    let key = Keypair::new();
    let at = key.pubkey();
    let (admin, old_dex) = (w.admin.insecure_clone(), (w.dex, w.vault));
    let market = ix_new_market(w.core, w.dex, at, w.mint, admin.pubkey(), &w.terms());
    let portfolio = w.new_portfolio_ix(at, admin.pubkey());
    (w.dex, w.vault) = (at, derive_dex_vault(&w.core, &at).0);
    let dex = w.new_dex_ix();
    (w.dex, w.vault) = old_dex;
    let sizes = [size("Dex"), size("Market"), size("Portfolio") + MAX_LEGS * size("Leg")];
    let before = w.svm.clone();
    for (ix, length) in [dex, market, portfolio].into_iter().zip(sizes) {
        let signers = if ix.accounts.iter().any(|a| a.pubkey == admin.pubkey() && a.is_signer) {
            vec![&key, &admin]
        } else {
            vec![&key]
        };
        let system = |data: &[u8]| {
            Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, data, vec![AccountMeta::new(at, true)])
        };
        let allocate = system(&[&8u32.to_le_bytes()[..], &(length as u64).to_le_bytes()].concat());
        let assign = system(&[&1u32.to_le_bytes()[..], w.core.as_ref()].concat());
        let error = w.send_all(&[allocate, assign, ix.clone()], &signers).expect_err("it has no SOL");
        assert!(error.contains("InstructionError(2, "), "Op {}: {error}", ix.data[0]);

        let [clean, dirty] = [0, 0xFF].map(|byte| {
            w.svm = before.clone();
            let mut data = vec![byte; length];
            data[..4].fill(0); // these four bytes say that the account was never used
            let owner = w.core;
            w.svm.set_account(at, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 })
                .unwrap();
            w.send(ix.clone(), &signers).unwrap();
            w.data(at)
        });
        assert!(clean == dirty, "Op {}", ix.data[0]);
        let error = w.send(ix, &signers).expect_err("it is in use now");
        assert!(error.contains("AccountAlreadyInitialized"), "{error}");
        w.svm = before.clone();
    }
}

/// Anybody can send SOL to the address of a vault before its DEX exists. It must not stop the DEX.
#[test]
fn sol_waits_at_the_address_of_the_vault() {
    let rent = World::new().svm.minimum_balance_for_rent_exemption(165);
    for lamports in [1, rent - 1, rent, 5 * rent] {
        let mut w = World::new();
        let dex = create_prog_acc_kp(&mut w.svm, &w.core, size("Dex"));
        (w.dex, w.vault) = (dex.pubkey(), derive_dex_vault(&w.core, &dex.pubkey()).0);
        let (data, owner) = (vec![], SYSTEM_PROGRAM_ID);
        w.svm.set_account(w.vault, Account { lamports, data, owner, executable: false, rent_epoch: 0 }).unwrap();
        w.send(w.new_dex_ix(), &[&dex]).unwrap();
        assert_eq!(w.svm.get_account(&w.vault).unwrap().lamports, lamports.max(rent));
        let ann = w.owner(U);
        w.check();
        w.all_withdraw([&ann]);
    }
}

/// A token program that says yes and moves nothing.
#[test]
fn a_token_program_that_does_nothing() {
    let mut w = World::new();
    let fake = Address::new_unique();
    w.svm.add_program(fake, &elf("noop.so")).unwrap();
    let (mkt, ann) = (w.market(), w.owner(10 * U));
    let with_fake = |mut ix: Instruction| {
        let place = ix.accounts.iter_mut().find(|a| a.pubkey == TOKEN_PROGRAM_ID).unwrap();
        place.pubkey = fake;
        ix
    };
    for (op, place) in [(DEPOSIT, ann.pfl), (WITHDRAW, ann.pfl), (DEPOSIT_CROSS_MARGIN_BUFFER, mkt),
        (DEPOSIT_BANKRUPTCY_BUFFER, mkt)] {
        let ix = with_fake(w.pay_ix(op, place, ann.kp.pubkey(), ann.tok, U));
        w.refused(ix, &[&ann.kp], &format!("Op {op} with a fake token program"));
    }
    let dex = create_prog_acc_kp(&mut w.svm, &w.core, size("Dex"));
    let ours = (w.dex, w.vault);
    (w.dex, w.vault) = (dex.pubkey(), derive_dex_vault(&w.core, &dex.pubkey()).0);
    let ix = with_fake(w.new_dex_ix());
    w.refused(ix, &[&dex], "a DEX with a fake token program");
    (w.dex, w.vault) = ours;
    w.check();
}

/// Ann loses all they have, a bankruptcy closes what they hold, and anybody takes the SOL of what is left. A portfolio
/// that its owner merely emptied stays, and so does one that its owner paid into since. (#457)
#[test]
fn only_a_bankrupt_empty_portfolio_is_closed_by_anybody() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob, cat) = (w.owner(20 * U), w.owner(100 * U), w.owner(U));
    w.withdraw(&cat, U).unwrap();
    let taker = Keypair::new().pubkey();
    let fresh = w.close_emptied_ix(cat.pfl, taker);
    w.refused(fresh, &[], "an empty portfolio that no bankruptcy emptied");
    w.trade(btc, &ann, &bob, U).unwrap();
    w.prices_without_keeper(&[(btc, 70 * U)]);
    let close = w.close_emptied_ix(ann.pfl, taker);
    w.refused(close.clone(), &[], "not yet emptied");
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    assert_eq!(w.money(&ann), 0);
    // a payment in clears the mark, also when the money is taken out again
    let owner = ann.kp.pubkey();
    let tok = create_tok_acc(&mut w.svm, &w.mint, &owner, U);
    let undo = [w.pay_ix(DEPOSIT, ann.pfl, owner, tok, U), w.pay_ix(WITHDRAW, ann.pfl, owner, tok, U), close.clone()];
    let error = w.send_all(&undo, &[&ann.kp]).expect_err("the payment cleared the mark");
    assert!(error.contains("InstructionError(2, "), "only the last one is refused: {error}");
    let rent = w.svm.get_account(&ann.pfl).unwrap().lamports;
    w.send(close, &[]).unwrap();
    assert!(w.svm.get_account(&ann.pfl).map_or(true, |a| a.data.is_empty()));
    assert_eq!(w.svm.get_account(&taker).unwrap().lamports, rent);
    w.portfolios.retain(|p| *p != ann.pfl);
    w.check();
}

/// Each account of the program is too short or too long, with the right bytes as far as it goes. The program says no;
/// it does not crash. (#235)
fn a_wrong_length(op: u8) {
    let mut w = World::new();
    let admin = w.admin.insecure_clone();
    let btc = w.market_with(&Terms { cross_margin_buffer_auth: admin.pubkey(), bankruptcy_buffer_auth: admin.pubkey(),
        ..w.terms() });
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(btc, &ann, &bob, U).unwrap();
    let [new_dex, new_market, new_portfolio] =
        [size("Dex"), size("Market"), size("Portfolio") + MAX_LEGS * size("Leg")]
            .map(|length| create_prog_acc_kp(&mut w.svm, &w.core, length));
    let ours = (w.dex, w.vault);
    (w.dex, w.vault) = (new_dex.pubkey(), derive_dex_vault(&w.core, &new_dex.pubkey()).0);
    let make_dex = w.new_dex_ix();
    (w.dex, w.vault) = ours;
    let owner = ann.kp.pubkey();
    let tok = create_tok_acc(&mut w.svm, &w.mint, &owner, 10 * U);
    let all = [
        make_dex,
        ix_new_market(w.core, w.dex, new_market.pubkey(), w.mint, admin.pubkey(), &w.terms()),
        w.new_portfolio_ix(new_portfolio.pubkey(), owner),
        w.pay_ix(DEPOSIT, ann.pfl, owner, tok, U),
        w.pay_ix(WITHDRAW, ann.pfl, owner, tok, U),
        w.pay_ix(DEPOSIT_CROSS_MARGIN_BUFFER, btc, owner, tok, U),
        w.pay_ix(DEPOSIT_BANKRUPTCY_BUFFER, btc, owner, tok, U),
        w.pay_ix(WITHDRAW_CROSS_MARGIN_BUFFER, btc, admin.pubkey(), tok, U),
        w.pay_ix(WITHDRAW_BANKRUPTCY_BUFFER, btc, admin.pubkey(), tok, U),
        ix_claim_reward(w.core, w.dex, btc, admin.pubkey(), tok, w.mint, w.vault, TOKEN_PROGRAM_ID, 0),
        ix_set_portfolio_matcher(w.core, ann.pfl, owner, Some(SYSTEM_PROGRAM_ID)),
        w.whole_portfolio_ix(vec![10], ann.pfl),
        w.whole_portfolio_ix(vec![12], ann.pfl),
        w.clear_ix(btc, ann.pfl),
        w.claim_ix(btc, ann.pfl),
        w.market_ix(START_WIND_DOWN, btc),
        w.market_ix(RESOLVE, btc),
        w.close_portfolio_ix(ann.pfl, owner),
        w.close_market_ix(btc, admin.pubkey()),
        w.close_emptied_ix(ann.pfl, admin.pubkey()),
        ix_update_oracle(w.core, btc, admin.pubkey(), PRICE),
        w.trade_ix(btc, &ann, &bob, U, 0),
    ];
    let keys = [&ann.kp, &bob.kp, &admin, &new_dex, &new_market, &new_portfolio];
    let ix = all.into_iter().find(|ix| ix.data[0] == op).unwrap();
    let signers: Vec<&Keypair> = keys.iter().copied()
        .filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect();
    let ours: Vec<Address> = ix.accounts.iter().map(|a| a.pubkey)
        .filter(|a| w.svm.get_account(a).is_some_and(|a| a.owner == w.core)).collect();
    assert!(!ours.is_empty());
    for account in ours {
        w.wrong_lengths(account, &ix, &signers);
    }
    w.check();
}

macro_rules! accounts_of_a_wrong_length {
    ($($name:ident $op:literal)*) => { $(#[test] fn $name() { a_wrong_length($op); })* };
}
accounts_of_a_wrong_length! {
    wrong_length_op_00_init_dex 0
    wrong_length_op_02_create_market 2
    wrong_length_op_04_update_oracle 4
    wrong_length_op_05_init_portfolio 5
    wrong_length_op_06_deposit 6
    wrong_length_op_07_withdraw 7
    wrong_length_op_08_deposit_cross_margin_buffer 8
    wrong_length_op_09_withdraw_cross_margin_buffer 9
    wrong_length_op_10_refresh 10
    wrong_length_op_11_trade 11
    wrong_length_op_12_liquidate 12
    wrong_length_op_13_clear 13
    wrong_length_op_14_wind_down 14
    wrong_length_op_16_resolve 16
    wrong_length_op_17_claim 17
    wrong_length_op_19_close_portfolio 19
    wrong_length_op_21_claim_reward 21
    wrong_length_op_22_set_matcher 22
    wrong_length_op_24_deposit_bankruptcy_buffer 24
    wrong_length_op_25_withdraw_bankruptcy_buffer 25
    wrong_length_op_26_close_market 26
    wrong_length_op_27_close_emptied 27
}
