//! Minimal repro for Issue 1:
//! 1. Reward::StartEpoch with read-only `dex` succeeds on a rollover epoch (claim == 0)
//!    and aborts with `PrivilegeEscalation` once trades accrue fees (claim > 0), while
//!    a permissionless writable-`dex` control succeeds immediately.
//! 2. Insurance::Deposit rejects read-only `dex` (`InvalidAccountData`), while Core
//!    DepositInsurance and Insurance::Withdraw both succeed with read-only `dex`.
//!
//! Drop into `svm-runner/src/` and add `mod dex_readonly_repro;` to `svm-runner/src/lib.rs`.
use super::*;
use crate::new_market::{ix_new_market, Terms};
use crate::world::*;

const RECEIPT_SIZE: usize = 128;

#[test]
fn repro_dex_readonly_start_epoch_and_insurance_deposit() {
    let mut w = World::new();
    let rew = Address::new_unique();
    let ins = Address::new_unique();
    w.svm.add_program(rew, &elf("reward_module.so")).unwrap();
    w.svm.add_program(ins, &elf("buffer_pools.so")).unwrap();

    // --- Part 1: Reward::StartEpoch ---
    let cfg = create_prog_acc_kp(&mut w.svm, &rew, REW_SIZE);
    let authority = Address::find_program_address(&[b"rewm", cfg.pubkey().as_ref()], &rew).0;
    let mkt = w.market_with(&Terms { trade_fee_bps: 20, reward_recipient: authority, ..w.terms() });
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));

    let target_mint = Address::new_unique();
    w.svm.set_account(target_mint, Account {
        lamports: 10_000_000,
        data: make_spl_mint(6, 100 * U, &w.admin.pubkey()),
        owner: TOKEN_PROGRAM_ID,
        executable: false,
        rent_epoch: 0,
    }).unwrap();
    let quote_vault = create_tok_acc(&mut w.svm, &w.mint, &authority, 0);
    let target_escrow = create_tok_acc(&mut w.svm, &target_mint, &authority, 0);

    let slots: u64 = 32;
    let mut init_data = vec![0u8];
    for v in [slots, 1_000u64, U, 300_000u64] {
        init_data.extend_from_slice(&v.to_le_bytes());
    }
    w.send(Instruction::new_with_bytes(rew, &init_data, vec![
        AccountMeta::new(cfg.pubkey(), true),
        AccountMeta::new_readonly(w.core, false),
        AccountMeta::new_readonly(w.dex, false),
        AccountMeta::new_readonly(mkt, false),
        AccountMeta::new_readonly(authority, false),
        AccountMeta::new_readonly(w.mint, false),
        AccountMeta::new_readonly(quote_vault, false),
        AccountMeta::new_readonly(target_mint, false),
        AccountMeta::new_readonly(target_escrow, false),
        AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
    ]), &[&cfg]).unwrap();

    let start_epoch_ix = |w: &World, ep: Address, dex_writable: bool| {
        let dex_m = if dex_writable { AccountMeta::new(w.dex, false) } else { AccountMeta::new_readonly(w.dex, false) };
        Instruction::new_with_bytes(rew, &[1], vec![
            AccountMeta::new(cfg.pubkey(), false),
            AccountMeta::new(ep, true),
            dex_m,
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(authority, false),
            AccountMeta::new_readonly(w.mint, false),
            AccountMeta::new(w.vault, false),
            AccountMeta::new(quote_vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(w.core, false),
        ])
    };
    let settle_ix = |ep: Address| {
        Instruction::new_with_bytes(rew, &[3], vec![
            AccountMeta::new(cfg.pubkey(), false),
            AccountMeta::new(ep, false),
            AccountMeta::new_readonly(authority, false),
            AccountMeta::new(target_escrow, false),
            AccountMeta::new(target_mint, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ])
    };

    // Trade #1 -> Epoch 1 (writable dex) -> settle with 0 bids => rollover > 0, rewardAccrued == 0.
    w.trade(mkt, &ann, &bob, U).unwrap();
    let ep1 = create_prog_acc_kp(&mut w.svm, &rew, EPOCH_SIZE);
    w.send(start_epoch_ix(&w, ep1.pubkey(), true), &[&ep1]).unwrap();
    w.wait(slots);
    w.send(settle_ix(ep1.pubkey()), &[]).unwrap();

    // Rollover epoch (claim == 0): StartEpoch with READ-ONLY dex succeeds.
    let ep2 = create_prog_acc_kp(&mut w.svm, &rew, EPOCH_SIZE);
    w.send(start_epoch_ix(&w, ep2.pubkey(), false), &[&ep2]).unwrap();
    w.wait(slots);
    w.send(settle_ix(ep2.pubkey()), &[]).unwrap();

    // Trade #2 accrues fees (claim > 0): exact same READ-ONLY dex StartEpoch crashes with PrivilegeEscalation.
    w.price(mkt, PRICE);
    w.trade(mkt, &ann, &bob, U).unwrap();
    let ep3 = create_prog_acc_kp(&mut w.svm, &rew, EPOCH_SIZE);
    let err = w.send(start_epoch_ix(&w, ep3.pubkey(), false), &[&ep3]).unwrap_err();
    assert!(err.contains("PrivilegeEscalation"), "expected PrivilegeEscalation, got {err}");

    // Honest control: permissionless caller marking dex writable succeeds immediately.
    w.send(start_epoch_ix(&w, ep3.pubkey(), true), &[&ep3]).unwrap();

    // --- Part 2: Insurance::Deposit vs Core DepositInsurance & Insurance::Withdraw ---
    let mkt2_kp = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
    let mkt2 = mkt2_kp.pubkey();
    let pool = Address::find_program_address(&[b"insp", mkt2.as_ref(), &0u64.to_le_bytes(), &0u64.to_le_bytes()], &ins).0;
    let terms2 = Terms { cross_margin_buffer_auth: pool, ..w.terms() };
    w.send(ix_new_market(w.core, w.dex, mkt2, w.mint, w.admin.pubkey(), &terms2), &[&mkt2_kp]).unwrap();
    w.markets.push(mkt2);
    w.wait(1);
    w.price(mkt2, PRICE);

    let mut init_pool = vec![0u8];
    init_pool.extend_from_slice(&0u64.to_le_bytes());
    init_pool.extend_from_slice(&0u64.to_le_bytes());
    w.send(Instruction::new_with_bytes(ins, &init_pool, vec![
        AccountMeta::new(pool, false),
        AccountMeta::new(w.payer.pubkey(), true),
        AccountMeta::new_readonly(mkt2, false),
        AccountMeta::new_readonly(w.dex, false),
        AccountMeta::new_readonly(w.mint, false),
        AccountMeta::new_readonly(w.core, false),
        AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
    ]), &[]).unwrap();

    // Core DepositInsurance directly with READ-ONLY dex succeeds.
    let direct = Keypair::new();
    let direct_tok = create_tok_acc(&mut w.svm, &w.mint, &direct.pubkey(), 10 * U);
    w.send(w.pay_ix(DEPOSIT_CROSS_MARGIN_BUFFER, mkt2, direct.pubkey(), direct_tok, 10 * U), &[&direct]).unwrap();

    // Insurance::Deposit with READ-ONLY dex is rejected (InvalidAccountData).
    let lp = Keypair::new();
    let lp_tok = create_tok_acc(&mut w.svm, &w.mint, &lp.pubkey(), 100 * U);
    let lp_rec = create_prog_acc_kp(&mut w.svm, &ins, RECEIPT_SIZE);
    let (dex, mint, vault, core) = (w.dex, w.mint, w.vault, w.core);
    let ins_dep = |dex_writable: bool| {
        let mut d = vec![1u8];
        d.extend_from_slice(&(50 * U).to_le_bytes());
        d.extend_from_slice(&0u64.to_le_bytes());
        let dex_m = if dex_writable { AccountMeta::new(dex, false) } else { AccountMeta::new_readonly(dex, false) };
        Instruction::new_with_bytes(ins, &d, vec![
            AccountMeta::new(pool, false), AccountMeta::new(lp_rec.pubkey(), true),
            AccountMeta::new_readonly(lp.pubkey(), true), dex_m, AccountMeta::new(mkt2, false),
            AccountMeta::new(lp_tok, false), AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false), AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(core, false),
        ])
    };
    let err = w.send(ins_dep(false), &[&lp_rec, &lp]).unwrap_err();
    assert!(err.contains("InvalidAccountData"), "expected InvalidAccountData, got {err}");

    // Writable dex succeeds, and Insurance::Withdraw with READ-ONLY dex succeeds.
    w.send(ins_dep(true), &[&lp_rec, &lp]).unwrap();
    let mut wd = vec![2u8];
    wd.extend_from_slice(&(10 * U).to_le_bytes());
    wd.extend_from_slice(&1u64.to_le_bytes());
    w.send(Instruction::new_with_bytes(ins, &wd, vec![
        AccountMeta::new(pool, false), AccountMeta::new(lp_rec.pubkey(), false),
        AccountMeta::new_readonly(lp.pubkey(), true), AccountMeta::new_readonly(w.dex, false),
        AccountMeta::new(mkt2, false), AccountMeta::new(lp_tok, false),
        AccountMeta::new_readonly(w.mint, false), AccountMeta::new(w.vault, false),
        AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false), AccountMeta::new_readonly(w.core, false),
    ]), &[&lp]).unwrap();
}
