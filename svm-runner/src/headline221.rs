//! toly-headline-221: a market closed by Op 19 is reaped on Agave; its keypair holder re-creates the
//! SAME pubkey with a foreign `rewardRecipient`. `RewardModule` pins the market by pubkey only
//! (`RewOff.market`), so every later `StartEpoch` CPIs `ClaimReward` for the new market's accrued
//! reward and Core rejects the reward PDA (`PErr.unauthorized = 102`). The cfg's `rolloverQuote`
//! (quote tokens already sitting in `quoteVault`) can never be paid out again.
//!
//! Everything below is a real instruction on the certified ELFs, including the re-creation
//! (System `CreateAccount` signed by the market keypair). Only fixtures: the reward cfg / epoch /
//! bid-receipt accounts and token accounts are pre-allocated with `set_account`, as in Toly's tests.
use super::*;

const SYS_CREATE_ACCOUNT: u32 = 0;

fn ix_sys_create_account(from: Address, to: Address, lamports: u64, space: u64, owner: Address) -> Instruction {
    let mut data = Vec::with_capacity(52);
    data.extend_from_slice(&SYS_CREATE_ACCOUNT.to_le_bytes());
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(owner.as_ref());
    Instruction {
        program_id: SYSTEM_PROGRAM_ID,
        accounts: vec![AccountMeta::new(from, true), AccountMeta::new(to, true)],
        data,
    }
}

fn try_send(e: &mut BoringEnv, ix: Instruction, signers: &[&Keypair]) -> Result<(), String> {
    e.svm.expire_blockhash();
    let bh = e.svm.latest_blockhash();
    let msg = Message::new(&[ix], Some(&e.payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    e.svm.send_transaction(tx).map(|_| ()).map_err(|err| format!("{:?}", err.err))
}

pub struct H221Outcome {
    pub quote_vault_after: u64,
    pub rollover_after: u64,
    pub drained_to_bidders: u64,
    pub start_epoch_err: Option<String>,
}

/// `recreate == false` is the control (same trace, the market key is simply left closed).
pub fn test_h221_reward_rollover_frozen_by_recreated_market(elf: &[u8], reward_elf: &[u8], recreate: bool) -> H221Outcome {
    let tag = if recreate { "ATTACK" } else { "CONTROL" };
    let mut e = BoringEnv::new(elf);
    let rew_prog = Address::new_unique();
    e.svm.add_program(rew_prog, reward_elf).unwrap();

    // ---- Mallory creates market M from her own keypair (real System CreateAccount + Core CreateMarket).
    let mallory = Keypair::new();
    e.svm.airdrop(&mallory.pubkey(), 10_000_000_000).unwrap();
    let mkt_kp = Keypair::new();
    let mkt = mkt_kp.pubkey();
    let mkt_rent = e.svm.minimum_balance_for_rent_exemption(MKT_SIZE);
    let rew_cfg_kp = create_prog_acc_kp(&mut e.svm, &rew_prog, REW_SIZE);
    let rew_cfg = rew_cfg_kp.pubkey();
    let (rew_pda, rew_bump) = Address::find_program_address(&[b"rewm", rew_cfg.as_ref()], &rew_prog);
    send_ok(&mut e.svm, ix_sys_create_account(mallory.pubkey(), mkt, mkt_rent, MKT_SIZE as u64, e.prog_id),
        &e.payer, &[&e.payer, &mallory, &mkt_kp]);
    // $1 market, 10 bps trade fee -> 100% of fees to rewardRecipient = reward PDA, maxStaleness 50.
    send_ok(&mut e.svm, ix_create_market_full_buf(
            e.prog_id, e.dex, mkt, e.mint, e.oracle.pubkey(), mallory.pubkey(),
            POS_SCALE, 1000, 500, 50, 10, 50, 1_000_000 * POS_SCALE, 10, 50, 1,
            Some(rew_pda), 0, None, None, None),
        &e.payer, &[&e.payer, &mallory]);
    e.markets.push(mkt);
    let old_id = read_u64(&e.svm, &mkt, MKT_MARKET_ID);

    // ---- Buy-and-burn reward cfg bound to M (minBatch $10, 32-slot epochs, reserve rate 1.0).
    let t_mint = Address::new_unique();
    let mut md = vec![0u8; 82];
    md[36..44].copy_from_slice(&(10_000_000 * POS_SCALE).to_le_bytes());
    md[44] = 6;
    md[45] = 1;
    e.svm.set_account(t_mint, Account { lamports: 10_000_000, data: md, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let rew_qv = create_tok_acc(&mut e.svm, &e.mint, &rew_pda, 0);
    let rew_esc = create_tok_acc(&mut e.svm, &t_mint, &rew_pda, 0);
    send_ok(&mut e.svm, ix_init_reward(
            rew_prog, rew_cfg, mallory.pubkey(), e.prog_id, e.dex, mkt, rew_pda,
            e.mint, rew_qv, TOKEN_PROGRAM_ID, t_mint, rew_esc, TOKEN_PROGRAM_ID, None,
            rew_bump, 0, 32, 10 * POS_SCALE, POS_SCALE),
        &e.payer, &[&e.payer, &rew_cfg_kp]);

    // ---- Alice and Bob open and then close a $50,000-notional position; trade fees go to rewardAccrued.
    let alice = e.create_trader(20_000 * POS_SCALE, 15_000 * POS_SCALE);
    let bob = e.create_trader(20_000 * POS_SCALE, 15_000 * POS_SCALE);
    e.trade(mkt, &alice, &bob, 0, 50_000 * POS_SCALE);
    e.touch_oracle(mkt);
    e.trade(mkt, &alice, &bob, 1, 50_000 * POS_SCALE);
    let fees = read_u64(&e.svm, &mkt, MKT_REWARD_ACCRUED);
    println!("[{tag}] fees accrued to reward = {} atoms (${:.2})", fees, fees as f64 / 1e6);
    assert!(fees > 10 * POS_SCALE);

    // ---- Market ends: oracle goes stale -> anyone winds down -> resolve.
    let keeper = Keypair::new();
    e.svm.airdrop(&keeper.pubkey(), 1_000_000_000).unwrap();
    e.advance_slot(60);
    send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, mkt, keeper.pubkey()), &e.payer, &[&e.payer, &keeper]);
    send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, mkt), &e.payer, &[&e.payer]);
    assert_eq!(read_u8(&e.svm, &mkt, MKT_STATUS), 2);

    // ---- Final StartEpoch (terminal) pulls all fees into quoteVault; epoch E1 opens.
    let ep1 = create_prog_acc(&mut e.svm, &rew_prog, EPOCH_SIZE);
    send_ok(&mut e.svm, ix_start_epoch(rew_prog, rew_cfg, ep1, e.dex, mkt, rew_pda, e.mint, e.dex_vault, rew_qv, TOKEN_PROGRAM_ID, e.prog_id),
        &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_REWARD_ACCRUED), 0);
    let qv0 = token_amount(&e.svm, &rew_qv);
    println!("[{tag}] E1 opened: quoteVault = {} (Q_e = {}, B_virt = {})", qv0, read_u64(&e.svm, &ep1, 48), read_u64(&e.svm, &ep1, 56));

    // ---- M is fully drained: anyone (the keeper) closes it with Op 19; Agave reaps the 0-lamport account.
    send_ok(&mut e.svm, ix_close_account(e.prog_id, mkt, keeper.pubkey(), keeper.pubkey()), &e.payer, &[&e.payer, &keeper]);
    assert!(e.svm.get_account(&mkt).map_or(true, |a| a.lamports == 0 && a.data.is_empty()), "closed market reaped");
    e.markets.retain(|m| *m != mkt);

    let nobody = Address::find_program_address(&[b"no-one-can-sign-this"], &SYSTEM_PROGRAM_ID).0;
    if recreate {
        // ---- Mallory re-creates the SAME pubkey (real CreateAccount, she holds mkt_kp) with
        //      rewardRecipient = an off-curve address nobody can sign for, and bufferAuth = 0.
        send_ok(&mut e.svm, ix_sys_create_account(mallory.pubkey(), mkt, mkt_rent, MKT_SIZE as u64, e.prog_id),
            &e.payer, &[&e.payer, &mallory, &mkt_kp]);
        send_ok(&mut e.svm, ix_create_market_full_buf(
                e.prog_id, e.dex, mkt, e.mint, mallory.pubkey(), mallory.pubkey(),
                POS_SCALE, 1000, 500, 50, 10, 50, 1_000_000 * POS_SCALE, 10, 1, 1,
                Some(nobody), 0, None, None, None),
            &e.payer, &[&e.payer, &mallory]);
        e.markets.push(mkt);
        let new_id = read_u64(&e.svm, &mkt, MKT_MARKET_ID);
        println!("[{tag}] re-created M at same pubkey: marketId {} -> {}, rewardRecipient = {}", old_id, new_id, nobody);
        // 1-atom donation to the donate-only buffer; stale after 1 slot; resolve sweeps it to rewardAccrued.
        e.deposit_buffer(mkt, 1);
        e.advance_slot(3);
        send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, mkt, mallory.pubkey()), &e.payer, &[&e.payer, &mallory]);
        send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, mkt), &e.payer, &[&e.payer]);
        assert_eq!(read_u64(&e.svm, &mkt, MKT_REWARD_ACCRUED), 1, "1 atom stuck in rewardAccrued");
        // Nobody can ever clear it: ClaimReward needs `nobody` to sign, CloseAccount needs rewardAccrued == 0.
        send_err_custom(&mut e.svm, ix_close_account(e.prog_id, mkt, keeper.pubkey(), keeper.pubkey()),
            &e.payer, &[&e.payer, &keeper], 119, "re-created market can never be closed");
    }

    // ---- Carol bids into E1 (epoch was already open; unaffected): partial clearing leaves a rollover.
    let carol = Keypair::new();
    e.svm.airdrop(&carol.pubkey(), 1_000_000_000).unwrap();
    let carol_t = create_tok_acc(&mut e.svm, &t_mint, &carol.pubkey(), 1_000 * POS_SCALE);
    let carol_q = create_tok_acc(&mut e.svm, &e.mint, &carol.pubkey(), 0);
    let rec_kp = create_prog_acc_kp(&mut e.svm, &rew_prog, BID_SIZE);
    send_ok(&mut e.svm, ix_submit_bid_fresh(rew_prog, rew_cfg, ep1, rec_kp.pubkey(), carol.pubkey(), carol_t, rew_esc, t_mint, TOKEN_PROGRAM_ID, 50 * POS_SCALE),
        &e.payer, &[&e.payer, &carol, &rec_kp]);
    e.advance_slot(40);
    send_ok(&mut e.svm, ix_settle_epoch(rew_prog, rew_cfg, ep1, rew_pda, rew_esc, t_mint, TOKEN_PROGRAM_ID, None), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_claim_quote(rew_prog, rew_cfg, ep1, rec_kp.pubkey(), carol.pubkey(), rew_pda, rew_qv, carol_q, e.mint, TOKEN_PROGRAM_ID),
        &e.payer, &[&e.payer, &carol]);
    let roll = read_u64(&e.svm, &rew_cfg, 368);
    let qv1 = token_amount(&e.svm, &rew_qv);
    println!("[{tag}] after E1: Carol paid {} ; rolloverQuote = {} ; quoteVault = {}", token_amount(&e.svm, &carol_q), roll, qv1);
    assert!(roll > 0 && qv1 >= roll);

    // ---- Next StartEpoch: control drains the rollover to bidders; attack reverts forever.
    let mut start_err = None;
    let mut drained = 0u64;
    for (i, gap) in [1u64, 1_000, 216_000, 10_000_000].iter().enumerate() {
        e.advance_slot(*gap);
        let ep = create_prog_acc(&mut e.svm, &rew_prog, EPOCH_SIZE);
        let ix = ix_start_epoch(rew_prog, rew_cfg, ep, e.dex, mkt, rew_pda, e.mint, e.dex_vault, rew_qv, TOKEN_PROGRAM_ID, e.prog_id);
        let payer = e.payer.insecure_clone();
        match try_send(&mut e, ix, &[&payer]) {
            Ok(()) => {
                println!("[{tag}] StartEpoch #{} at slot {}: OK, Q_e = {}, B_virt = {}", i + 2, e.slot, read_u64(&e.svm, &ep, 48), read_u64(&e.svm, &ep, 56));
                // Dave bids and claims the whole terminal pot.
                let dave = Keypair::new();
                e.svm.airdrop(&dave.pubkey(), 1_000_000_000).unwrap();
                let dave_t = create_tok_acc(&mut e.svm, &t_mint, &dave.pubkey(), 1_000 * POS_SCALE);
                let dave_q = create_tok_acc(&mut e.svm, &e.mint, &dave.pubkey(), 0);
                let drec = create_prog_acc_kp(&mut e.svm, &rew_prog, BID_SIZE);
                send_ok(&mut e.svm, ix_submit_bid_fresh(rew_prog, rew_cfg, ep, drec.pubkey(), dave.pubkey(), dave_t, rew_esc, t_mint, TOKEN_PROGRAM_ID, 100 * POS_SCALE),
                    &e.payer, &[&e.payer, &dave, &drec]);
                e.advance_slot(40);
                send_ok(&mut e.svm, ix_settle_epoch(rew_prog, rew_cfg, ep, rew_pda, rew_esc, t_mint, TOKEN_PROGRAM_ID, None), &e.payer, &[&e.payer]);
                send_ok(&mut e.svm, ix_claim_quote(rew_prog, rew_cfg, ep, drec.pubkey(), dave.pubkey(), rew_pda, rew_qv, dave_q, e.mint, TOKEN_PROGRAM_ID),
                    &e.payer, &[&e.payer, &dave]);
                drained += token_amount(&e.svm, &dave_q);
                println!("[{tag}]   Dave paid {} ; rolloverQuote now {}", token_amount(&e.svm, &dave_q), read_u64(&e.svm, &rew_cfg, 368));
                if read_u64(&e.svm, &rew_cfg, 368) == 0 { break; }
            }
            Err(err) => {
                println!("[{tag}] StartEpoch #{} at slot {}: ERR {}", i + 2, e.slot, err);
                start_err = Some(err);
            }
        }
    }
    // ---- Escape attempts on the frozen state (attack only). Every one must fail and change nothing.
    if recreate {
        fn esc(e: &mut BoringEnv, label: &str, ix: Instruction, sg: &[&Keypair]) {
            match try_send(e, ix, sg) {
                Ok(()) => panic!("ESCAPE SUCCEEDED: {label}"),
                Err(err) => println!("[ESCAPE] {label}: rejected ({err})"),
            }
        }
        let payer = e.payer.insecure_clone();
        let (pid, dx, dvt, mnt) = (e.prog_id, e.dex, e.dex_vault, e.mint);
        let qv_before = token_amount(&e.svm, &rew_qv);
        let roll_before = read_u64(&e.svm, &rew_cfg, 368);
        let mkt_before = e.svm.get_account(&mkt).unwrap().data;
        // Core ClaimReward signed by anyone who can sign: only mkt.rewardRecipient may.
        for (who, kp) in [("mallory (creator/admin)", &mallory), ("keeper", &keeper)] {
            esc(&mut e, &format!("Core ClaimReward signed by {who}"),
                ix_claim_reward(pid, dx, mkt, kp.pubkey(), mnt, dvt, rew_qv, TOKEN_PROGRAM_ID, 0),
                &[&payer, kp]);
        }
        // Op 19 CloseAccount by creator / keeper (needs rewardAccrued == 0).
        esc(&mut e, "Op 19 CloseAccount by mallory", ix_close_account(pid, mkt, mallory.pubkey(), mallory.pubkey()), &[&payer, &mallory]);
        esc(&mut e, "Op 19 CloseAccount by keeper", ix_close_account(pid, mkt, keeper.pubkey(), keeper.pubkey()), &[&payer, &keeper]);
        // Op 18 (removed tombstone op).
        esc(&mut e, "Op 18 tombstoneMarket", ix_tombstone_market(pid, mkt), &[&payer]);
        // Re-creating / re-initialising the market again.
        esc(&mut e, "CreateMarket again on same key",
            ix_create_market_full_buf(pid, dx, mkt, mnt, mallory.pubkey(), mallory.pubkey(),
                POS_SCALE, 1000, 500, 50, 10, 50, 1_000_000 * POS_SCALE, 10, 1, 1, Some(rew_pda), 0, None, None, None),
            &[&payer, &mallory]);
        esc(&mut e, "System CreateAccount on live market key",
            ix_sys_create_account(mallory.pubkey(), mkt, mkt_rent, MKT_SIZE as u64, pid), &[&payer, &mallory, &mkt_kp]);
        // RewardModule ops.
        esc(&mut e, "RewardModule InitReward again on same cfg",
            ix_init_reward(rew_prog, rew_cfg, mallory.pubkey(), pid, dx, mkt, rew_pda, mnt, rew_qv, TOKEN_PROGRAM_ID,
                t_mint, rew_esc, TOKEN_PROGRAM_ID, None, rew_bump, 0, 32, 10 * POS_SCALE, POS_SCALE),
            &[&payer, &rew_cfg_kp]);
        let ep_x = create_prog_acc(&mut e.svm, &rew_prog, EPOCH_SIZE);
        esc(&mut e, "StartEpoch passing another account as market",
            ix_start_epoch(rew_prog, rew_cfg, ep_x, dx, carol.pubkey(), rew_pda, mnt, dvt, rew_qv, TOKEN_PROGRAM_ID, pid),
            &[&payer]);
        esc(&mut e, "StartEpoch (genuine accounts) again",
            ix_start_epoch(rew_prog, rew_cfg, ep_x, dx, mkt, rew_pda, mnt, dvt, rew_qv, TOKEN_PROGRAM_ID, pid),
            &[&payer]);
        let rec2 = create_prog_acc_kp(&mut e.svm, &rew_prog, BID_SIZE);
        esc(&mut e, "SubmitBid into settled epoch",
            ix_submit_bid_fresh(rew_prog, rew_cfg, ep1, rec2.pubkey(), carol.pubkey(), carol_t, rew_esc, t_mint, TOKEN_PROGRAM_ID, POS_SCALE),
            &[&payer, &carol, &rec2]);
        esc(&mut e, "SettleEpoch on settled epoch",
            ix_settle_epoch(rew_prog, rew_cfg, ep1, rew_pda, rew_esc, t_mint, TOKEN_PROGRAM_ID, None), &[&payer]);
        assert_eq!(token_amount(&e.svm, &rew_qv), qv_before, "quoteVault unchanged by escape attempts");
        assert_eq!(read_u64(&e.svm, &rew_cfg, 368), roll_before, "rolloverQuote unchanged by escape attempts");
        assert_eq!(e.svm.get_account(&mkt).unwrap().data, mkt_before, "market data (incl. rewardRecipient/rewardAccrued) unchanged");
        println!("[ESCAPE] all attempts failed; quoteVault={} rolloverQuote={} rewardAccrued={}", qv_before, roll_before, read_u64(&e.svm, &mkt, MKT_REWARD_ACCRUED));
    }
    let out = H221Outcome {
        quote_vault_after: token_amount(&e.svm, &rew_qv),
        rollover_after: read_u64(&e.svm, &rew_cfg, 368),
        drained_to_bidders: drained,
        start_epoch_err: start_err,
    };
    println!("[{tag}] FINAL quoteVault = {} ; rolloverQuote = {} ; paid to later bidders = {}", out.quote_vault_after, out.rollover_after, out.drained_to_bidders);
    out
}

/// Same-transaction revival: [Op 19 close, System Transfer back into the account] in ONE tx.
/// Returns (owner_is_core, lamports, magic, create_market_err).
pub fn test_h221_same_tx_revival(elf: &[u8]) -> (bool, u64, u32, String) {
    let mut e = BoringEnv::new(elf);
    let mallory = Keypair::new();
    e.svm.airdrop(&mallory.pubkey(), 10_000_000_000).unwrap();
    let mkt_kp = Keypair::new();
    let mkt = mkt_kp.pubkey();
    let rent = e.svm.minimum_balance_for_rent_exemption(MKT_SIZE);
    send_ok(&mut e.svm, ix_sys_create_account(mallory.pubkey(), mkt, rent, MKT_SIZE as u64, e.prog_id),
        &e.payer, &[&e.payer, &mallory, &mkt_kp]);
    send_ok(&mut e.svm, ix_create_market_full_buf(e.prog_id, e.dex, mkt, e.mint, e.oracle.pubkey(), mallory.pubkey(),
        POS_SCALE, 1000, 500, 50, 0, 50, 1_000_000 * POS_SCALE, 10, 1, 1, None, 0, None, None, None),
        &e.payer, &[&e.payer, &mallory]);
    e.advance_slot(3);
    send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, mkt, mallory.pubkey()), &e.payer, &[&e.payer, &mallory]);
    send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, mkt), &e.payer, &[&e.payer]);
    // System Transfer (index 2): [from (S,W), to (W)], data = [2u32, lamports u64]
    let mut d = Vec::new();
    d.extend_from_slice(&2u32.to_le_bytes());
    d.extend_from_slice(&rent.to_le_bytes());
    let revive = Instruction { program_id: SYSTEM_PROGRAM_ID,
        accounts: vec![AccountMeta::new(mallory.pubkey(), true), AccountMeta::new(mkt, false)], data: d };
    send_ixs_ok(&mut e.svm, &[ix_close_account(e.prog_id, mkt, mallory.pubkey(), mallory.pubkey()), revive],
        &e.payer, &[&e.payer, &mallory]);
    let acc = e.svm.get_account(&mkt).expect("revived account persists");
    let magic = u32::from_le_bytes(acc.data[0..4].try_into().unwrap());
    let rest_zero = acc.data[4..].iter().all(|b| *b == 0);
    println!("[REVIVE] owner_is_core={} lamports={} len={} magic=0x{:08x} rest_zero={}", acc.owner == e.prog_id, acc.lamports, acc.data.len(), magic, rest_zero);
    let ix = ix_create_market_full_buf(e.prog_id, e.dex, mkt, e.mint, mallory.pubkey(), mallory.pubkey(),
        POS_SCALE, 1000, 500, 50, 0, 50, 1_000_000 * POS_SCALE, 10, 1, 1, None, 0, None, None, None);
    let m2 = mallory.insecure_clone();
    let p2 = e.payer.insecure_clone();
    let err = try_send(&mut e, ix, &[&p2, &m2]).err().unwrap_or_else(|| "OK".into());
    println!("[REVIVE] CreateMarket on revived tombstone: {}", err);
    let ix2 = ix_close_account(e.prog_id, mkt, mallory.pubkey(), mallory.pubkey());
    let err2 = try_send(&mut e, ix2, &[&p2, &m2]).err().unwrap_or_else(|| "OK".into());
    println!("[REVIVE] second Op 19 on tombstone: {}", err2);
    (acc.owner == e.prog_id, acc.lamports, magic, err)
}

#[cfg(test)]
mod t {
    use super::*;
    fn load(name: &str) -> Vec<u8> {
        let dir = std::env::var("H221_BUILD").map(std::path::PathBuf::from)
            .unwrap_or_else(|_| crate::repo_root().join("build"));
        std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"))
    }

    #[test]
    fn h221_control_closed_market_rollover_drains() {
        let o = test_h221_reward_rollover_frozen_by_recreated_market(&load("percolator.so"), &load("reward_module.so"), false);
        assert!(o.start_epoch_err.is_none());
        assert_eq!(o.rollover_after, 0, "control: rollover fully paid out");
    }

    #[test]
    fn h221_attack_recreated_market_freezes_rollover() {
        let o = test_h221_reward_rollover_frozen_by_recreated_market(&load("percolator.so"), &load("reward_module.so"), true);
        let err = o.start_epoch_err.expect("StartEpoch must fail");
        assert!(err.contains("Custom(102)"), "Core unauthorized via ClaimReward CPI: {err}");
        assert!(o.rollover_after > 0 && o.quote_vault_after >= o.rollover_after);
        assert_eq!(o.drained_to_bidders, 0);
    }

    #[test]
    fn h221_same_tx_revival_is_a_dead_tombstone() {
        let (core, lam, magic, err) = test_h221_same_tx_revival(&load("percolator.so"));
        assert!(core && lam > 0 && magic == 0x44454144, "revived = Core-owned MAGIC_CLOSED tombstone");
        assert!(err != "OK", "CreateMarket must reject the revived tombstone");
    }
}
