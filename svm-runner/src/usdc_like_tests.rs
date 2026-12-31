//! A DEX whose money is a token like USDC: 6 decimals, and its issuer can freeze accounts. `InitDex` takes such a mint
//! only with `allowFreeze = 1`.
use super::*;
use crate::core_reward_tests::Reward;
use crate::buffer_pools_tests::{Kind, Pool};
use crate::world::*;

/// A world in which the mint has a freeze authority. The DEX is made with `allowFreeze = 1`, after the same call with 0
/// was refused.
pub(crate) fn usdc_like() -> World {
    let mut w = World::new();
    let mut mint = w.svm.get_account(&w.mint).unwrap();
    mint.data[46..50].copy_from_slice(&1u32.to_le_bytes());
    mint.data[50..82].copy_from_slice(w.admin.pubkey().as_ref());
    assert_eq!(mint.data[44], 6, "decimals");
    w.svm.set_account(w.mint, mint).unwrap();
    let dex = create_prog_acc_kp(&mut w.svm, &w.core, size("Dex"));
    w.dex = dex.pubkey();
    w.vault = derive_dex_vault(&w.core, &w.dex).0;
    let mut ix = w.new_dex_ix();
    let error = w.send(ix.clone(), &[&dex]).expect_err("nobody may freeze the money of a dex with allowFreeze = 0");
    assert!(error.contains("InvalidAccountData"), "{error}");
    ix.data = vec![0, 1];
    w.send(ix, &[&dex]).unwrap();
    w
}

#[test]
fn money_goes_in_and_out() {
    let mut w = usdc_like();
    w.market();
    let ann = w.owner(100 * U);
    w.withdraw(&ann, 40 * U).unwrap();
    assert_eq!((w.money(&ann), token_amount(&w.svm, &ann.tok)), (60 * U, 40 * U));
    w.check();
}

#[test]
fn a_pool_takes_it() {
    for kind in [Kind::CrossMarginBuffer, Kind::BankruptcyBuffer] {
        // `InitPool` and two deposits of 100.
        let p = Pool::new_in(usdc_like(), kind, 0);
        assert_eq!(token_amount(&p.w.svm, &p.tok), 0);
        assert_eq!(token_amount(&p.w.svm, &p.w.vault), 200 * U);
        p.w.check();
    }
}

#[test]
fn a_reward_sells_it_for_one_epoch() {
    let mut r = Reward::new_in(usdc_like());
    for op in 0..=4 {
        r.step(op);
    }
    r.w.check();
}
