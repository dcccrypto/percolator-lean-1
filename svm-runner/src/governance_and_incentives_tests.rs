//! Governance and Incentives on the real virtual machine: votes, vetoes, rates and shares over time.
use super::*;
use crate::incentives_kit::*;
use crate::world::elf;

#[test]
fn the_first_vote_of_a_realm_can_pass() {
    let gov_elf = &elf("governance_module.so");
    let inc_elf = &elf("incentives_module.so");

    // Account sizes from the Lean source
    const GOV_REALM_SIZE: usize = 88;
    const GOV_PROP_SIZE: usize = 144;

    // Magics
    const GOV_REALM_MAGIC: u32 = 0x4C525647;

    let mut svm = mainnet_svm();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();

    // Deploy governance and incentives programs
    let gov_id = Keypair::new().pubkey();
    let inc_id = Keypair::new().pubkey();
    svm.add_program(gov_id, gov_elf).expect("gov ELF load");
    svm.add_program(inc_id, inc_elf).expect("inc ELF load");

    set_slot(&mut svm, 100);

    // Create a 0-supply SPL mint with PDA authority
    // The incentives mint authority is PDA ["incm", cfg.key]
    // We need cfg.key first, so create the cfg account keypair
    let cfg_kp = Keypair::new();
    let cfg_key = cfg_kp.pubkey();

    // Derive the mint authority PDA: ["incm", cfg.key]
    let tag_incm: [u8; 4] = 0x6D636E69u32.to_le_bytes();
    let seeds: &[&[u8]] = &[&tag_incm, cfg_key.as_ref()];
    let (mint_auth_pda, _bump) =
        Address::find_program_address(seeds, &inc_id);

    // Create SPL mint with supply=0, authority=mint_auth_pda
    let mint_kp = Keypair::new();
    let mint_data = make_spl_mint(6, 0, &mint_auth_pda);
    svm.set_account(
        mint_kp.pubkey(),
        Account {
            lamports: SPL_TOKEN_RENT_MIN,
            data: mint_data,
            owner: TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();

    // Create GovRealm
    let realm_kp = create_prog_acc_kp(&mut svm, &gov_id, GOV_REALM_SIZE);

    // Derive escrow authority PDA for the gov realm: ["govv", realm.key]
    let tag_govv: [u8; 4] = 0x76766F67u32.to_le_bytes();
    let realm_key = realm_kp.pubkey();
    let esc_seeds: &[&[u8]] =
        &[&tag_govv, realm_key.as_ref()];
    let (esc_auth_pda, _) =
        Address::find_program_address(esc_seeds, &gov_id);

    // Create escrow vault token account owned by esc_auth_pda
    let vault_addr = create_tok_acc(
        &mut svm,
        &mint_kp.pubkey(),
        &esc_auth_pda,
        0,
    );

    // InitGovRealm: [0, votingPeriodSlots=100]
    let mut init_realm_data = vec![0u8; 9];
    init_realm_data[0] = 0; // op
    init_realm_data[1..9].copy_from_slice(&100u64.to_le_bytes());

    let init_realm_ix = Instruction::new_with_bytes(
        gov_id,
        &init_realm_data,
        vec![
            AccountMeta::new(realm_kp.pubkey(), true),
            AccountMeta::new_readonly(mint_kp.pubkey(), false),
            AccountMeta::new_readonly(vault_addr, false),
            AccountMeta::new_readonly(esc_auth_pda, false),
        ],
    );
    send_ok(
        &mut svm,
        init_realm_ix,
        &payer,
        &[&payer, &realm_kp],
    );
    assert_eq!(
        read_u32(&svm, &realm_kp.pubkey(), 0),
        GOV_REALM_MAGIC,
        "realm magic"
    );

    // CreateProposal FAILS with error 709 (supply==0)
    let prop_kp =
        create_prog_acc_kp(&mut svm, &gov_id, GOV_PROP_SIZE);
    let target_key = Keypair::new().pubkey();
    let receipt_prog = Keypair::new().pubkey();

    // CreateProposal: [3, actionKind=0, targetKind=0, newValue=5000,
    //                  targetKey:32, receiptProgram:32]
    let mut create_prop_data = vec![0u8; 75];
    create_prop_data[0] = 3; // op
    create_prop_data[1] = 0; // actionKind (AddTarget)
    create_prop_data[2] = 0; // targetKind (Vault)
    create_prop_data[3..11]
        .copy_from_slice(&5000u64.to_le_bytes());
    create_prop_data[11..43]
        .copy_from_slice(target_key.as_ref());
    create_prop_data[43..75]
        .copy_from_slice(receipt_prog.as_ref());

    let create_prop_ix = Instruction::new_with_bytes(
        gov_id,
        &create_prop_data,
        vec![
            AccountMeta::new(realm_kp.pubkey(), false),
            AccountMeta::new(prop_kp.pubkey(), true),
            AccountMeta::new_readonly(mint_kp.pubkey(), false),
        ],
    );
    send_err_custom(
        &mut svm,
        create_prop_ix,
        &payer,
        &[&payer, &prop_kp],
        709,
        "CreateProposal with 0-supply mint",
    );

    // op 0, then op 5 with the genesis target
    // Init leaves the config building until the first targets are added.
    set_slot(&mut svm, 100);
    let cfg_size = CFG_SIZE;
    svm.set_account(cfg_key, Account {
        lamports: 100_000_000, data: vec![0u8; cfg_size], owner: inc_id, executable: false, rent_epoch: 0,
    }).unwrap();
    let schedule = Schedule {
        init_mint: 1_000_000, ramp: 100_000, terminal: 10_000_000, epoch_len: 1000, delay: 2, max_targets: 10,
    };
    let genesis_weight: u64 = 5000;
    let genesis_target = First { key: Keypair::new().pubkey(), kind: 0, program: receipt_prog, weight: genesis_weight };
    let tgt = target_of(inc_id, cfg_key, genesis_target.key);
    send_ok(&mut svm, ix_init(inc_id, cfg_key, mint_kp.pubkey(), &schedule, gov_id, realm_key),
        &payer, &[&payer, &cfg_kp]);
    assert_eq!(read_u32(&svm, &cfg_key, 0), CFG_BUILDING, "config is building");
    assert_eq!(read_u64(&svm, &cfg_key, 184), 0, "no targets yet");

    // a genesis target of weight 0 is refused
    let zero = First { weight: 0, ..genesis_target };
    let before = svm.get_account(&cfg_key).unwrap();
    let err = send_ixs_try(&mut svm, &[ix_add_first(inc_id, cfg_key, payer.pubkey(), zero, true)],
        &payer, &[&payer, &cfg_kp]).expect_err("genesis target with weight=0");
    assert!(err.contains("InvalidArgument"), "{err}");
    assert_eq!(svm.get_account(&cfg_key).unwrap(), before);
    assert!(svm.get_account(&tgt).is_none());

    // the last first target makes the config active; its weight is in force at once
    send_ok(&mut svm, ix_add_first(inc_id, cfg_key, payer.pubkey(), genesis_target, true),
        &payer, &[&payer, &cfg_kp]);
    assert_eq!(read_u32(&svm, &cfg_key, 0), CFG_MAGIC, "cfg magic");
    assert_eq!(read_u64(&svm, &cfg_key, 184), 1, "cfg targetCount");
    assert_eq!(read_u64(&svm, &cfg_key, 136), 100, "schedule starts with the last first target");
    assert_eq!(read_u32(&svm, &tgt, 0), TARGET_MAGIC, "target magic");
    assert_eq!(read_u64(&svm, &tgt, 104), genesis_weight, "target activeWeight");
    assert_eq!(read_u64(&svm, &tgt, 112), 0, "target pendingWeight must be 0");
    assert_eq!(read_u64(&svm, &tgt, 120), 0, "target pendingActivateEpoch must be 0");

}

#[test]
fn a_veto_stops_a_pending_change() {
    let gov_elf = &elf("governance_module.so");
    let inc_elf = &elf("incentives_module.so");

    const GOV_REALM_SIZE: usize = 88;
    const GOV_PROP_SIZE: usize = 144;
    const VOTE_ESCROW_SIZE: usize = 88;

    const TAG_GOVV: [u8; 4] = 0x76766F67u32.to_le_bytes();
    const TAG_GOVR: [u8; 4] = 0x72766F67u32.to_le_bytes();

    let mut svm = mainnet_svm();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();

    let gov_id = Keypair::new().pubkey();
    let inc_id = Keypair::new().pubkey();
    svm.add_program(gov_id, gov_elf).expect("gov ELF load");
    svm.add_program(inc_id, inc_elf).expect("inc ELF load");

    let mut slot: u64 = 1000;
    set_slot(&mut svm, slot);

    // Incentives cfg + mint (total supply = 100)
    let cfg_kp = Keypair::new();
    let cfg_key = cfg_kp.pubkey();
    let mint_auth_pda = mint_auth(inc_id, cfg_key);
    let mint_kp = Keypair::new();
    let mint_key = mint_kp.pubkey();
    svm.set_account(
        mint_key,
        Account {
            lamports: SPL_TOKEN_RENT_MIN,
            data: make_spl_mint(0, 100, &mint_auth_pda),
            owner: TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();

    // Realm + escrow vault
    let realm_kp = create_prog_acc_kp(&mut svm, &gov_id, GOV_REALM_SIZE);
    let realm_key = realm_kp.pubkey();
    let (esc_auth_pda, _) =
        Address::find_program_address(&[&TAG_GOVV, realm_key.as_ref()], &gov_id);
    let vault_addr = create_tok_acc(&mut svm, &mint_key, &esc_auth_pda, 0);

    let voting_period: u64 = 100;
    let mut init_realm_data = vec![0u8; 9];
    init_realm_data[0] = 0;
    init_realm_data[1..9].copy_from_slice(&voting_period.to_le_bytes());
    send_ok(
        &mut svm,
        Instruction::new_with_bytes(
            gov_id,
            &init_realm_data,
            vec![
                AccountMeta::new(realm_key, true),
                AccountMeta::new_readonly(mint_key, false),
                AccountMeta::new_readonly(vault_addr, false),
                AccountMeta::new_readonly(esc_auth_pda, false),
            ],
        ),
        &payer,
        &[&payer, &realm_kp],
    );

    // InitIncentives (op 0), then the genesis target of weight 5000 (op 5)
    let epoch_len: u64 = 1000;
    let init_mint: u64 = 1_000_000;
    let receipt_prog = Keypair::new().pubkey();
    let genesis_first = First { key: Keypair::new().pubkey(), kind: 0, program: receipt_prog, weight: 5000 };
    let gen_tgt_pda = target_of(inc_id, cfg_key, genesis_first.key);
    svm.set_account(cfg_key, Account {
        lamports: 100_000_000, data: vec![0u8; CFG_SIZE], owner: inc_id, executable: false, rent_epoch: 0,
    }).unwrap();
    let schedule = Schedule {
        init_mint, ramp: 0, terminal: init_mint, epoch_len, delay: 2, max_targets: 4,
    };
    init_with_targets(&mut svm, inc_id, &payer, &cfg_kp, mint_key, &schedule, gov_id, realm_key, &[genesis_first]);

    // 7 voters with weights [53, 2, 1, 4, 1, 38, 1] summing to 100
    let weights: [u64; 7] = [53, 2, 1, 4, 1, 38, 1];
    let mut voters: Vec<(Keypair, Address, Address)> = Vec::new();
    for &w in &weights {
        let vkp = Keypair::new();
        svm.airdrop(&vkp.pubkey(), 1_000_000_000).unwrap();
        let vtok = create_tok_acc(&mut svm, &mint_key, &vkp.pubkey(), w);
        let ekp = create_prog_acc_kp(&mut svm, &gov_id, VOTE_ESCROW_SIZE);
        let mut lock_data = vec![0u8; 9];
        lock_data[0] = 1;
        lock_data[1..9].copy_from_slice(&w.to_le_bytes());
        send_ok(
            &mut svm,
            Instruction::new_with_bytes(
                gov_id,
                &lock_data,
                vec![
                    AccountMeta::new_readonly(realm_key, false),
                    AccountMeta::new(ekp.pubkey(), true),
                    AccountMeta::new_readonly(vkp.pubkey(), true),
                    AccountMeta::new(vtok, false),
                    AccountMeta::new_readonly(mint_key, false),
                    AccountMeta::new(vault_addr, false),
                    AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                ],
            ),
            &payer,
            &[&payer, &vkp, &ekp],
        );
        voters.push((vkp, vtok, ekp.pubkey()));
    }

    let create_prop = |svm: &mut LiteSVM,
                       action_kind: u8,
                       target_kind: u8,
                       new_val: u64,
                       target_key: &Address|
     -> Address {
        // A veto names the number of its proposal. Its `new_val` here is the distance from the right one.
        let new_val = if action_kind == 3 { read_u64(svm, target_key, 40) + new_val } else { new_val };
        let pkp = create_prog_acc_kp(svm, &gov_id, GOV_PROP_SIZE);
        let mut data = vec![0u8; 75];
        data[0] = 3;
        data[1] = action_kind;
        data[2] = target_kind;
        data[3..11].copy_from_slice(&new_val.to_le_bytes());
        data[11..43].copy_from_slice(target_key.as_ref());
        data[43..75].copy_from_slice(receipt_prog.as_ref());
        send_ok(
            svm,
            Instruction::new_with_bytes(
                gov_id,
                &data,
                vec![
                    AccountMeta::new(realm_key, false),
                    AccountMeta::new(pkp.pubkey(), true),
                    AccountMeta::new_readonly(mint_key, false),
                ],
            ),
            &payer,
            &[&payer, &pkp],
        );
        pkp.pubkey()
    };

    let cast_votes = |svm: &mut LiteSVM, prop: &Address, indices: &[usize]| {
        for &idx in indices {
            let (ref vkp, _, escrow) = voters[idx];
            let (rec_pda, _) = Address::find_program_address(
                &[&TAG_GOVR, prop.as_ref(), vkp.pubkey().as_ref()],
                &gov_id,
            );
            send_ok(
                svm,
                Instruction::new_with_bytes(
                    gov_id,
                    &[4],
                    vec![
                        AccountMeta::new(*prop, false),
                        AccountMeta::new(escrow, false),
                        AccountMeta::new(rec_pda, false),
                        AccountMeta::new(vkp.pubkey(), true),
                        AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                    ],
                ),
                &payer,
                &[&payer, vkp],
            );
        }
    };

    let finalize_prop = |svm: &mut LiteSVM, prop: &Address| {
        send_ok(
            svm,
            Instruction::new_with_bytes(
                gov_id,
                &[5],
                vec![
                    AccountMeta::new(*prop, false),
                    AccountMeta::new_readonly(realm_key, false),
                    AccountMeta::new_readonly(mint_key, false),
                ],
            ),
            &payer,
            &[&payer],
        );
    };

    let veto_ix = |veto_prop: &Address, orig_prop: &Address| -> Instruction {
        Instruction::new_with_bytes(
            gov_id,
            &[9],
            vec![
                AccountMeta::new(*veto_prop, false),
                AccountMeta::new(*orig_prop, false),
                AccountMeta::new_readonly(realm_key, false),
                AccountMeta::new_readonly(mint_key, false),
            ],
        )
    };

    // The payer of the records that applying a proposal creates.
    let pk = payer.pubkey();
    let refused = |svm: &mut LiteSVM, ix: Instruction, error: &str, label: &str| {
        let err = send_ixs_try(svm, &[ix], &payer, &[&payer]).expect_err(label);
        assert!(err.contains(error), "{label}: {err}");
    };

    // -----------------------------------------------------------------------
    // Case 1: Veto BEFORE ApplyGovProposal (60% passed -> 60% veto fails -> 61% instant veto)
    // -----------------------------------------------------------------------
    let p_pre = create_prop(&mut svm, 2, 0, 100, &cfg_key);
    cast_votes(&mut svm, &p_pre, &[0, 1, 2, 3]); // 53+2+1+4 = 60
    finalize_prop(&mut svm, &p_pre);
    assert_eq!(read_u8(&svm, &p_pre, 4), 1, "p_pre passed");

    let v_pre = create_prop(&mut svm, 3, 0, 0, &p_pre);
    cast_votes(&mut svm, &v_pre, &[0, 1, 2, 3]); // 60 == origYes
    // Equal votes to origYes must fail noMajority (706)
    send_err_custom(&mut svm, veto_ix(&v_pre, &p_pre), &payer, &[&payer], 706, "veto == origYes");
    // FinalizeProposal on actionKind == 3 must fail badParams (709)
    let fin_veto_ix = Instruction::new_with_bytes(
        gov_id,
        &[5],
        vec![
            AccountMeta::new(v_pre, false),
            AccountMeta::new_readonly(realm_key, false),
            AccountMeta::new_readonly(mint_key, false),
        ],
    );
    send_err_custom(&mut svm, fin_veto_ix, &payer, &[&payer], 709, "finalize on VetoProposal");

    // A veto with the votes, but for another number at this address, fails badParams (709)
    let v_other = create_prop(&mut svm, 3, 0, 1, &p_pre);
    cast_votes(&mut svm, &v_other, &[0, 1, 2, 3, 4]);
    send_err_custom(&mut svm, veto_ix(&v_other, &p_pre), &payer, &[&payer], 709, "veto of another number");

    // Cast +1 vote (total 61 > 60) -> VetoProposal succeeds INSTANTLY before votingEndSlot
    cast_votes(&mut svm, &v_pre, &[4]);
    send_ok(&mut svm, veto_ix(&v_pre, &p_pre), &payer, &[&payer]);
    assert_eq!(read_u8(&svm, &v_pre, 4), 1, "v_pre marked passed=1");
    assert_eq!(read_u8(&svm, &p_pre, 4), 2, "p_pre marked passed=2 (vetoed)");

    // ApplyGovProposal(p_pre) must fail notPassed (813)
    let app_pre = applied_of(inc_id, cfg_key, p_pre);
    refused(&mut svm, ix_apply_rate(inc_id, cfg_key, p_pre, pk), "InvalidArgument", "apply vetoed proposal");
    assert!(svm.get_account(&app_pre).is_none());

    // Double veto or vetoing a VetoProposal fails
    let v_dup = create_prop(&mut svm, 3, 0, 0, &p_pre);
    cast_votes(&mut svm, &v_dup, &[0, 1, 2, 3, 4, 5]);
    send_err_custom(&mut svm, veto_ix(&v_dup, &p_pre), &payer, &[&payer], 709, "double veto");
    let v_meta = create_prop(&mut svm, 3, 0, 0, &v_pre);
    cast_votes(&mut svm, &v_meta, &[0, 1, 2, 3, 4, 5]);
    send_err_custom(&mut svm, veto_ix(&v_meta, &v_pre), &payer, &[&payer], 709, "veto a veto");

    // CloseProposal(v_pre) before finalSlot fails badParams (709); after finalSlot succeeds!
    // CloseProposal(p_pre) after finalSlot fails alreadyPassed (705) since passed==2 & actionKind!=3.
    let close_ix = |prop: &Address| -> Instruction {
        Instruction::new_with_bytes(
            gov_id,
            &[8],
            vec![
                AccountMeta::new(*prop, false),
                AccountMeta::new_readonly(realm_key, false),
                AccountMeta::new(payer.pubkey(), false),
            ],
        )
    };
    send_err_custom(&mut svm, close_ix(&v_pre), &payer, &[&payer], 709, "close v_pre early");
    slot += 2 * voting_period;
    set_slot(&mut svm, slot);
    send_ok(&mut svm, close_ix(&v_pre), &payer, &[&payer]);
    send_err_custom(
        &mut svm,
        close_ix(&p_pre),
        &payer,
        &[&payer],
        705,
        "cannot close vetoed origProp",
    );

    // #373: dust sent to the purged proposal's address must not lock a voter's VoteRecord rent.
    assert!(
        svm.get_account(&v_pre).map_or(true, |acc| acc.lamports == 0),
        "Op 9 purged v_pre"
    );
    svm.airdrop(&v_pre, 890_880).unwrap();
    let dusted = svm.get_account(&v_pre).unwrap();
    assert_eq!(dusted.owner, Address::default(), "v_pre is system-owned");
    assert!(dusted.data.is_empty(), "v_pre has no data");
    assert_eq!(dusted.lamports, 890_880, "v_pre holds only the dust");
    let voter = &voters[0].0;
    let (rec, _) = Address::find_program_address(
        &[&TAG_GOVR, v_pre.as_ref(), voter.pubkey().as_ref()],
        &gov_id,
    );
    let rec_rent = svm.get_account(&rec).unwrap().lamports;
    assert!(rec_rent > 0, "record holds rent");
    let held = svm.get_account(&voter.pubkey()).unwrap().lamports;
    send_ok(
        &mut svm,
        Instruction::new_with_bytes(
            gov_id,
            &[7],
            vec![
                AccountMeta::new(rec, false),
                AccountMeta::new_readonly(v_pre, false),
                AccountMeta::new(voter.pubkey(), true),
            ],
        ),
        &payer,
        &[&payer, voter],
    );
    assert_eq!(svm.get_account(&voter.pubkey()).unwrap().lamports, held + rec_rent);
    assert_eq!(svm.get_account(&rec).map_or(0, |acc| acc.lamports), 0, "record drained");

    // -----------------------------------------------------------------------
    // Case 2: Exact 55 -> 56 -> 53 sequence on SetMintRateBps (supply = 100)
    // -----------------------------------------------------------------------
    // Current epoch = (slot - 1000) / 1000 = 0
    let p1 = create_prop(&mut svm, 2, 0, 200, &cfg_key);
    cast_votes(&mut svm, &p1, &[0, 1]); // 53 + 2 = 55
    finalize_prop(&mut svm, &p1);
    let app1 = applied_of(inc_id, cfg_key, p1);
    send_ok(&mut svm, ix_apply_rate(inc_id, cfg_key, p1, pk), &payer, &[&payer]);
    assert_eq!(read_u32(&svm, &app1, 0), 0x41434E49);
    assert_eq!(read_u64(&svm, &cfg_key, 168), 200, "pendingMintBps = 200");
    assert_eq!(read_u64(&svm, &cfg_key, 176), 2, "pendingMintActivateEpoch = 2");

    // VetoPendingActivation with non-vetoed P1 (passed==1) is refused
    refused(&mut svm, ix_veto_rate(inc_id, cfg_key, p1), "InvalidArgument", "veto rate of a non-vetoed proposal");

    // 55-vote veto V1 fails (706), 56-vote V1 succeeds!
    let v1 = create_prop(&mut svm, 3, 0, 0, &p1);
    cast_votes(&mut svm, &v1, &[0, 1]); // 55
    send_err_custom(&mut svm, veto_ix(&v1, &p1), &payer, &[&payer], 706, "55-vote veto on 55");
    cast_votes(&mut svm, &v1, &[2]); // +1 = 56
    send_ok(&mut svm, veto_ix(&v1, &p1), &payer, &[&payer]);
    assert_eq!(read_u8(&svm, &p1, 4), 2, "p1 vetoed");

    // VetoPendingActivation clears P1 from pending instantly
    send_ok(&mut svm, ix_veto_rate(inc_id, cfg_key, p1), &payer, &[&payer]);
    assert_eq!(read_u64(&svm, &cfg_key, 160), 10_000, "activeMintBps unchanged");
    assert_eq!(read_u64(&svm, &cfg_key, 168), 0, "pendingMintBps cleared");
    assert_eq!(read_u64(&svm, &cfg_key, 176), 0, "pendingMintActivateEpoch cleared");
    assert_eq!(read_u64(&svm, &cfg_key, 192), 0, "pendingMintPropId cleared");

    // Fresh 53-vote proposal P2 reintroduces change into pending activation
    let p2 = create_prop(&mut svm, 2, 0, 300, &cfg_key);
    cast_votes(&mut svm, &p2, &[0]); // 53 > 50
    finalize_prop(&mut svm, &p2);
    let app2 = applied_of(inc_id, cfg_key, p2);
    send_ok(&mut svm, ix_apply_rate(inc_id, cfg_key, p2, pk), &payer, &[&payer]);
    assert_eq!(read_u32(&svm, &app2, 0), 0x41434E49);
    assert_eq!(read_u64(&svm, &cfg_key, 168), 300, "P2 pendingMintBps = 300");
    assert_eq!(read_u64(&svm, &cfg_key, 176), 2, "P2 pendingMintActivateEpoch = 2");

    // Old vetoed P1 CANNOT cancel P2 (pendingMintPropId mismatch)
    refused(&mut svm, ix_veto_rate(inc_id, cfg_key, p1), "InvalidArgument", "stale P1 cannot veto P2");

    // 54-vote V2 can veto P2 (no high-water mark memory of cleared P1)
    let v2 = create_prop(&mut svm, 3, 0, 0, &p2);
    cast_votes(&mut svm, &v2, &[0, 2]); // 53 + 1 = 54
    send_ok(&mut svm, veto_ix(&v2, &p2), &payer, &[&payer]);
    send_ok(&mut svm, ix_veto_rate(inc_id, cfg_key, p2), &payer, &[&payer]);
    assert_eq!(read_u64(&svm, &cfg_key, 176), 0, "P2 cleared");

    // Advance to epoch 2 (oldActivateEpoch): InitEpochPool uses activeMintBps (10_000)
    slot = 3000;
    set_slot(&mut svm, slot);
    let epoch2: u64 = 2;
    let pool2 = pool_of(inc_id, gen_tgt_pda, epoch2);
    send_ok(&mut svm, ix_open_pool(inc_id, cfg_key, gen_tgt_pda, pk, epoch2), &payer, &[&payer]);
    assert_eq!(
        read_u64(&svm, &pool2, 48),
        init_mint / 2,
        "epoch 2 target cap retains its 5000 weight slice (vetoed rates never activated)"
    );

    // -----------------------------------------------------------------------
    // Case 3: SetTargetWeight & AddTarget veto while pending + re-add
    // -----------------------------------------------------------------------
    // 3a: SetTargetWeight pending at epoch 2 + delay = 4, vetoed at epoch 2
    let pw = create_prop(&mut svm, 1, 0, 9000, &gen_tgt_pda);
    cast_votes(&mut svm, &pw, &[0, 1]); // 55
    finalize_prop(&mut svm, &pw);
    let app_w = applied_of(inc_id, cfg_key, pw);
    send_ok(&mut svm, ix_apply_weight(inc_id, cfg_key, pw, pk, gen_tgt_pda), &payer, &[&payer]);
    assert_eq!(read_u32(&svm, &app_w, 0), 0x41434E49);
    assert_eq!(read_u64(&svm, &gen_tgt_pda, 112), 9000, "pendingWeight = 9000");
    assert_eq!(read_u64(&svm, &cfg_key, 200), 9000, "pending increase reserves its maximum");
    assert_eq!(read_u64(&svm, &gen_tgt_pda, 120), 4, "pendingActivateEpoch = 4");

    let vw = create_prop(&mut svm, 3, 0, 0, &pw);
    cast_votes(&mut svm, &vw, &[0, 1, 2]); // 56
    send_ok(&mut svm, veto_ix(&vw, &pw), &payer, &[&payer]);
    // A malformed reserve must reject atomically instead of replacing it with activeWeight.
    let valid_cfg = svm.get_account(&cfg_key).unwrap();
    let mut malformed_cfg = valid_cfg.clone();
    malformed_cfg.data[200..208].copy_from_slice(&8_999u64.to_le_bytes());
    svm.set_account(cfg_key, malformed_cfg.clone()).unwrap();
    let pending_target = svm.get_account(&gen_tgt_pda).unwrap().data;
    send_ixs_try(&mut svm, &[ix_veto_weight(inc_id, cfg_key, pw, gen_tgt_pda)], &payer, &[&payer])
        .expect_err("veto reservation subtraction underflow");
    assert_eq!(svm.get_account(&cfg_key).unwrap().data, malformed_cfg.data);
    assert_eq!(svm.get_account(&gen_tgt_pda).unwrap().data, pending_target);
    svm.set_account(cfg_key, valid_cfg).unwrap();
    send_ok(&mut svm, ix_veto_weight(inc_id, cfg_key, pw, gen_tgt_pda), &payer, &[&payer]);
    assert_eq!(read_u64(&svm, &gen_tgt_pda, 104), 5000, "activeWeight preserved");
    assert_eq!(read_u64(&svm, &gen_tgt_pda, 112), 0, "pendingWeight cleared");
    assert_eq!(read_u64(&svm, &gen_tgt_pda, 120), 0, "pendingActivateEpoch cleared");
    assert_eq!(read_u64(&svm, &gen_tgt_pda, 128), 0, "pendingPropId cleared");
    assert_eq!(read_u64(&svm, &cfg_key, 200), 5000, "weight veto releases only the pending increase");

    // 3b: AddTarget creates the record (op 9), is vetoed (op 11), and the key is added again.
    // Adding a target makes no applied mark: the target record is the mark.
    let new_vault = Keypair::new().pubkey();
    let new_tgt_pda = target_of(inc_id, cfg_key, new_vault);

    let pa1 = create_prop(&mut svm, 0, 0, 2500, &new_vault);
    cast_votes(&mut svm, &pa1, &[0, 1]);
    finalize_prop(&mut svm, &pa1);
    send_ok(&mut svm, ix_add_target(inc_id, cfg_key, pa1, pk, new_vault), &payer, &[&payer]);
    assert_eq!(svm.get_account(&new_tgt_pda).unwrap().data.len(), TARGET_SIZE);
    assert_eq!(read_u32(&svm, &new_tgt_pda, 0), TARGET_MAGIC);
    assert!(svm.get_account(&applied_of(inc_id, cfg_key, pa1)).is_none());
    assert_eq!(read_u64(&svm, &cfg_key, 184), 2, "targetCount incremented to 2");
    assert_eq!(read_u64(&svm, &cfg_key, 200), 7500, "new target reserves its pending weight");
    assert!(send_ixs_try(&mut svm, &[ix_add_target(inc_id, cfg_key, pa1, pk, new_vault)], &payer, &[&payer])
        .is_err(), "the same target cannot be added twice");

    let va1 = create_prop(&mut svm, 3, 0, 0, &pa1);
    cast_votes(&mut svm, &va1, &[0, 1, 2]);
    send_ok(&mut svm, veto_ix(&va1, &pa1), &payer, &[&payer]);
    // The record is closed to its payer.
    let rent = lamports(&svm, &new_tgt_pda);
    let before_payer = lamports(&svm, &pk);
    send_ok(&mut svm, ix_veto_add(inc_id, cfg_key, pa1, new_tgt_pda, pk), &payer, &[&payer]);
    assert_eq!(lamports(&svm, &new_tgt_pda), 0, "target closed");
    assert_eq!(lamports(&svm, &pk), before_payer + rent - 5_000);
    assert_eq!(read_u64(&svm, &cfg_key, 184), 1, "targetCount decremented back to 1");
    assert_eq!(read_u64(&svm, &cfg_key, 200), 5000, "add veto returns the full reservation");

    // Re-add same targetKey cleanly with AddTarget
    let pa2 = create_prop(&mut svm, 0, 0, 2000, &new_vault);
    cast_votes(&mut svm, &pa2, &[0]); // 53
    finalize_prop(&mut svm, &pa2);
    send_ok(&mut svm, ix_add_target(inc_id, cfg_key, pa2, pk, new_vault), &payer, &[&payer]);
    assert_eq!(read_u32(&svm, &new_tgt_pda, 0), TARGET_MAGIC);
    assert_eq!(read_u64(&svm, &cfg_key, 184), 2, "targetCount = 2 after clean re-add");
    assert_eq!(read_u64(&svm, &cfg_key, 200), 7000, "re-add accounts for the new reservation");
    // Another individually valid weight must still fit the combined active/pending reservation.
    let overweight = create_prop(&mut svm, 1, 0, 9000, &gen_tgt_pda);
    cast_votes(&mut svm, &overweight, &[0]);
    finalize_prop(&mut svm, &overweight);
    refused(&mut svm, ix_apply_weight(inc_id, cfg_key, overweight, pk, gen_tgt_pda), "InvalidArgument",
        "combined target reservations exceed 10000");
    assert_eq!(read_u64(&svm, &cfg_key, 200), 7000, "failed reweight preserves reservation");
    assert!(svm.get_account(&applied_of(inc_id, cfg_key, overweight)).is_none(), "no mark is left");
    let extra_key = Keypair::new().pubkey();
    let over_add = create_prop(&mut svm, 0, 0, 3001, &extra_key);
    cast_votes(&mut svm, &over_add, &[0]);
    finalize_prop(&mut svm, &over_add);
    refused(&mut svm, ix_add_target(inc_id, cfg_key, over_add, pk, extra_key), "InvalidArgument",
        "combined AddTarget reservations exceed 10000");
    assert_eq!(read_u64(&svm, &cfg_key, 200), 7000);
    assert!(svm.get_account(&target_of(inc_id, cfg_key, extra_key)).is_none());

    // 3c (#492): the first weight of an added target waits untouched, so the veto of the adding proposal finds it.
    let late_vault = Keypair::new().pubkey();
    let late_tgt = target_of(inc_id, cfg_key, late_vault);
    let p0 = create_prop(&mut svm, 0, 0, 0, &late_vault);
    cast_votes(&mut svm, &p0, &[0]); // 53
    finalize_prop(&mut svm, &p0);
    send_ok(&mut svm, ix_add_target(inc_id, cfg_key, p0, pk, late_vault), &payer, &[&payer]);
    let p1 = create_prop(&mut svm, 1, 0, 100, &late_tgt);
    cast_votes(&mut svm, &p1, &[0]);
    finalize_prop(&mut svm, &p1);
    let before = svm.get_account(&late_tgt).unwrap().data;
    refused(&mut svm, ix_apply_weight(inc_id, cfg_key, p1, pk, late_tgt), "InvalidArgument",
        "a weight for a target whose first weight still waits");
    assert_eq!(svm.get_account(&late_tgt).unwrap().data, before);
    assert!(svm.get_account(&applied_of(inc_id, cfg_key, p1)).is_none(), "no mark is left");
    let v0 = create_prop(&mut svm, 3, 0, 0, &p0);
    cast_votes(&mut svm, &v0, &[0, 1]); // 55
    // Governance's veto and the distributor's `VetoAdd` in one transaction.
    let both = [veto_ix(&v0, &p0), ix_veto_add(inc_id, cfg_key, p0, late_tgt, pk)];
    send_ixs_ok(&mut svm, &both, &payer, &[&payer]);
    assert_eq!(lamports(&svm, &late_tgt), 0, "the vetoed target is closed");
    assert_eq!(read_u64(&svm, &cfg_key, 184), 2);
    assert_eq!(read_u64(&svm, &cfg_key, 200), 7000);

    // -----------------------------------------------------------------------
    // Case 4: Unanimous 100% proposal vetoed by unanimous 100% veto + post-activation rejection
    // -----------------------------------------------------------------------
    let pu = create_prop(&mut svm, 2, 0, 500, &cfg_key);
    cast_votes(&mut svm, &pu, &[0, 1, 2, 3, 4, 5, 6]); // 100 / 100
    finalize_prop(&mut svm, &pu);
    let app_u = applied_of(inc_id, cfg_key, pu);
    send_ok(&mut svm, ix_apply_rate(inc_id, cfg_key, pu, pk), &payer, &[&payer]);
    let act_epoch_u = read_u64(&svm, &cfg_key, 176); // epoch 2 + 2 = 4

    // 99/100 veto fails (706); 100/100 veto succeeds!
    let vu = create_prop(&mut svm, 3, 0, 0, &pu);
    cast_votes(&mut svm, &vu, &[0, 1, 2, 3, 4, 5]); // 99
    send_err_custom(&mut svm, veto_ix(&vu, &pu), &payer, &[&payer], 706, "99 vs 100 fails");
    cast_votes(&mut svm, &vu, &[6]); // +1 = 100
    send_ok(&mut svm, veto_ix(&vu, &pu), &payer, &[&payer]);
    assert_eq!(read_u8(&svm, &pu, 4), 2, "100% proposal vetoed by 100% veto");

    // Advance to act_epoch_u (epoch 4 -> slot 5000): VetoPendingActivation MUST fail (800)!
    slot = 1000 + act_epoch_u * epoch_len;
    set_slot(&mut svm, slot);
    refused(&mut svm, ix_veto_rate(inc_id, cfg_key, pu), "InvalidArgument",
        "VetoPendingActivation rejected after activation epoch");

    // CloseAppliedProposal (op 7): not before the slot the mark stores; after it, the mark's payer is paid.
    // Closing a mark pays the payer it records.
    let close_slot = read_u64(&svm, &app_u, 80);
    let thief = Keypair::new().pubkey();
    refused(&mut svm, ix_close_applied(inc_id, app_u, pk), "InvalidArgument", "close a mark early");
    set_slot(&mut svm, close_slot);
    refused(&mut svm, ix_close_applied(inc_id, app_u, thief), "IllegalOwner", "close a mark to another account");
    let rent = lamports(&svm, &app_u);
    assert!(rent > 0);
    let before_payer = lamports(&svm, &pk);
    send_ok(&mut svm, ix_close_applied(inc_id, app_u, pk), &payer, &[&payer]);
    assert_eq!(lamports(&svm, &app_u), 0);
    assert_eq!(lamports(&svm, &pk), before_payer + rent - 5_000);

    // -----------------------------------------------------------------------
    // Case 5 (#411): a weight cut frees its room when a pool is opened for the target
    // -----------------------------------------------------------------------
    assert_eq!(read_u64(&svm, &cfg_key, 200), 7000);
    let cut = create_prop(&mut svm, 1, 0, 1000, &gen_tgt_pda);
    cast_votes(&mut svm, &cut, &[0]);
    finalize_prop(&mut svm, &cut);
    send_ok(&mut svm, ix_apply_weight(inc_id, cfg_key, cut, pk, gen_tgt_pda), &payer, &[&payer]);
    let from = read_u64(&svm, &gen_tgt_pda, 120);
    set_slot(&mut svm, 1000 + from * epoch_len);
    // The cut has taken force, and the old weight is still held.
    assert_eq!(read_u64(&svm, &cfg_key, 200), 7000);
    let third = Keypair::new().pubkey();
    let big = create_prop(&mut svm, 0, 0, 6000, &third);
    cast_votes(&mut svm, &big, &[0]);
    finalize_prop(&mut svm, &big);
    refused(&mut svm, ix_add_target(inc_id, cfg_key, big, pk, third), "InvalidArgument",
        "no room before the pool is opened");
    send_ok(&mut svm, ix_open_pool(inc_id, cfg_key, gen_tgt_pda, pk, from), &payer, &[&payer]);
    assert_eq!(read_u64(&svm, &cfg_key, 200), 3000, "the reserve holds only the new weight");
    assert_eq!(read_u64(&svm, &gen_tgt_pda, 104), 1000);
    assert_eq!(read_u64(&svm, &gen_tgt_pda, 112), 0);
    assert_eq!(read_u64(&svm, &gen_tgt_pda, 120), 0);
    assert!(read_u64(&svm, &pool_of(inc_id, gen_tgt_pda, from), 48) > 0);
    send_ok(&mut svm, ix_add_target(inc_id, cfg_key, big, pk, third), &payer, &[&payer]);
    assert_eq!(read_u64(&svm, &cfg_key, 200), 9000, "the new target takes the freed room");

    // A cut to nothing: one pool of no size is opened, and the share comes back.
    let none = create_prop(&mut svm, 1, 0, 0, &gen_tgt_pda);
    cast_votes(&mut svm, &none, &[0]);
    finalize_prop(&mut svm, &none);
    send_ok(&mut svm, ix_apply_weight(inc_id, cfg_key, none, pk, gen_tgt_pda), &payer, &[&payer]);
    let gone = read_u64(&svm, &gen_tgt_pda, 120);
    set_slot(&mut svm, 1000 + gone * epoch_len);
    send_ok(&mut svm, ix_open_pool(inc_id, cfg_key, gen_tgt_pda, pk, gone), &payer, &[&payer]);
    assert_eq!(read_u64(&svm, &pool_of(inc_id, gen_tgt_pda, gone), 48), 0);
    assert_eq!(read_u64(&svm, &cfg_key, 200), 8000);
    assert_eq!(read_u64(&svm, &gen_tgt_pda, 104), 0);
    set_slot(&mut svm, 1000 + (gone + 1) * epoch_len);
    refused(&mut svm, ix_open_pool(inc_id, cfg_key, gen_tgt_pda, pk, gone + 1), "InvalidArgument",
        "a target with no weight has no pool");
}

#[test]
fn a_score_is_submitted_once() {
    let incentives = &elf("incentives_module.so");
    let mut svm = mainnet_svm();
    let payer = Keypair::new();
    let owner = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    svm.airdrop(&owner.pubkey(), 1_000_000_000).unwrap();
    let inc_id = Keypair::new().pubkey();
    svm.add_program(inc_id, incentives).unwrap();
    set_slot(&mut svm, 100);
    let cfg = create_prog_acc_kp(&mut svm, &inc_id, CFG_SIZE);
    let cfg_key = cfg.pubkey();
    let first = First {
        key: Keypair::new().pubkey(), kind: 0, program: Keypair::new().pubkey(), weight: 10_000,
    };
    let auth = mint_auth(inc_id, cfg_key);
    let mint = Keypair::new().pubkey();
    svm.set_account(mint, Account {
        lamports: SPL_TOKEN_RENT_MIN, data: make_spl_mint(6, 0, &auth),
        owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0,
    }).unwrap();
    let schedule = Schedule { init_mint: 1_000, ramp: 0, terminal: 1_000, epoch_len: 100, delay: 2, max_targets: 1 };
    init_with_targets(&mut svm, inc_id, &payer, &cfg, mint, &schedule, Address::default(), Address::default(),
        &[first]);
    let target = target_of(inc_id, cfg_key, first.key);
    let genesis = read_u64(&svm, &cfg_key, 136);
    let pool = pool_of(inc_id, target, 0);
    send_ok(&mut svm, ix_open_pool(inc_id, cfg_key, target, payer.pubkey(), 0), &payer, &[&payer]);
    let receipt = Keypair::new().pubkey();
    set_vault_receipt(&mut svm, receipt, first.program, first.key, owner.pubkey(), 1, 0, genesis);
    let chk = checkpoint_of(inc_id, cfg_key, receipt);
    send_ok(&mut svm, ix_open_checkpoint(inc_id, cfg_key, target, receipt, owner.pubkey()),
        &payer, &[&payer, &owner]);
    let submit = |key, signer| ix_submit(inc_id, cfg_key, target, pool, chk, receipt, key, signer);
    set_slot(&mut svm, genesis + 1);
    let before_chk = svm.get_account(&chk).unwrap().data;
    let before_pool = svm.get_account(&pool).unwrap().data;
    let unsigned = send_ixs_try(&mut svm, &[submit(owner.pubkey(), false)], &payer, &[&payer])
        .expect_err("unsigned owner must be rejected");
    assert!(unsigned.contains("MissingRequiredSignature"), "{unsigned}");
    let wrong = send_ixs_try(&mut svm, &[submit(payer.pubkey(), true)], &payer, &[&payer])
        .expect_err("wrong owner must be rejected");
    assert!(wrong.contains("IllegalOwner"), "{wrong}");
    assert_eq!(svm.get_account(&chk).unwrap().data, before_chk);
    assert_eq!(svm.get_account(&pool).unwrap().data, before_pool);
    send_ok(&mut svm, submit(owner.pubkey(), true), &payer, &[&payer, &owner]);
    assert_eq!(read_u64(&svm, &chk, 144), 0);
    assert_eq!(read_u64(&svm, &chk, 152), 0);
    assert_eq!(read_u64(&svm, &pool, 56), 0);
    set_slot(&mut svm, genesis + 100);
    send_ok(&mut svm, submit(owner.pubkey(), true), &payer, &[&payer, &owner]);
    assert_eq!(read_u64(&svm, &chk, 144), genesis + 100);
    assert_eq!(read_u64(&svm, &chk, 152), 1);
    assert_eq!(read_u64(&svm, &pool, 56), 1);
    let destination = create_tok_acc(&mut svm, &mint, &owner.pubkey(), 0);
    set_slot(&mut svm, genesis + 150);
    send_ok(&mut svm, ix_claim(inc_id, cfg_key, pool, chk, owner.pubkey(), mint, destination),
        &payer, &[&payer, &owner]);
    assert_eq!(token_amount(&svm, &destination), 1_000);
    assert_eq!(read_u64(&svm, &pool, 64), 1_000);
}

/// Queued shares earn nothing and the other shares go on earning.
#[test]
fn queued_shares_earn_nothing() {
    let incentives = &elf("incentives_module.so");
    let mut svm = mainnet_svm();
    let payer = Keypair::new();
    let owner = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    svm.airdrop(&owner.pubkey(), 1_000_000_000).unwrap();
    let inc_id = Keypair::new().pubkey();
    svm.add_program(inc_id, incentives).unwrap();
    set_slot(&mut svm, 100);
    let cfg = create_prog_acc_kp(&mut svm, &inc_id, CFG_SIZE);
    let first = First {
        key: Keypair::new().pubkey(), kind: 0, program: Keypair::new().pubkey(), weight: 10_000,
    };
    let mint = Keypair::new().pubkey();
    svm.set_account(mint, Account {
        lamports: SPL_TOKEN_RENT_MIN, data: make_spl_mint(6, 0, &mint_auth(inc_id, cfg.pubkey())),
        owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0,
    }).unwrap();
    let schedule = Schedule { init_mint: 1_000, ramp: 0, terminal: 1_000, epoch_len: 100, delay: 2, max_targets: 1 };
    init_with_targets(&mut svm, inc_id, &payer, &cfg, mint, &schedule, Address::default(), Address::default(),
        &[first]);
    let target = target_of(inc_id, cfg.pubkey(), first.key);
    let pool = pool_of(inc_id, target, 0);
    send_ok(&mut svm, ix_open_pool(inc_id, cfg.pubkey(), target, payer.pubkey(), 0), &payer, &[&payer]);
    let receipt = Keypair::new().pubkey();
    // 10 shares, 4 of them queued, requested at the start of the epoch
    set_vault_receipt(&mut svm, receipt, first.program, first.key, owner.pubkey(), 10, 4, 100);
    let mut account = svm.get_account(&receipt).unwrap();
    account.data[112..120].copy_from_slice(&101u64.to_le_bytes());
    svm.set_account(receipt, account).unwrap();
    let chk = checkpoint_of(inc_id, cfg.pubkey(), receipt);
    send_ok(&mut svm, ix_open_checkpoint(inc_id, cfg.pubkey(), target, receipt, owner.pubkey()),
        &payer, &[&payer, &owner]);
    set_slot(&mut svm, 200);
    send_ok(&mut svm, ix_submit(inc_id, cfg.pubkey(), target, pool, chk, receipt, owner.pubkey(), true),
        &payer, &[&payer, &owner]);
    assert_eq!(read_u64(&svm, &chk, 152), 6, "6 unqueued shares over the whole epoch");
    assert_eq!(read_u64(&svm, &pool, 56), 6);
}

#[test]
fn a_proposal_needs_the_signature_of_its_account() {
    const GOV_PROP_MAGIC: u32 = 0x50525647;
    let mut svm = mainnet_svm();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    let gov_id = Keypair::new().pubkey();
    svm.add_program(gov_id, &elf("governance_module.so")).unwrap();
    set_slot(&mut svm, 100);

    let mint = Keypair::new().pubkey();
    svm.set_account(mint, Account {
        lamports: SPL_TOKEN_RENT_MIN,
        data: make_spl_mint(6, 1_000, &payer.pubkey()),
        owner: TOKEN_PROGRAM_ID,
        executable: false,
        rent_epoch: 0,
    }).unwrap();
    let realm = create_prog_acc_kp(&mut svm, &gov_id, 88);
    let realm_key = realm.pubkey();
    let (esc_auth, _) = Address::find_program_address(&[b"govv", realm_key.as_ref()], &gov_id);
    let vault = create_tok_acc(&mut svm, &mint, &esc_auth, 0);
    let mut init = vec![0u8; 9];
    init[1..9].copy_from_slice(&100u64.to_le_bytes());
    send_ok(&mut svm, Instruction::new_with_bytes(gov_id, &init, vec![
        AccountMeta::new(realm_key, true),
        AccountMeta::new_readonly(mint, false),
        AccountMeta::new_readonly(vault, false),
        AccountMeta::new_readonly(esc_auth, false),
    ]), &payer, &[&payer, &realm]);

    // Pre-fund a fresh, program-owned proposal with its own signing key.
    let prop = create_prog_acc_kp(&mut svm, &gov_id, 144);
    let before_prop = svm.get_account(&prop.pubkey()).unwrap();
    let before_realm = svm.get_account(&realm_key).unwrap();
    assert_eq!(before_prop.owner, gov_id);
    assert!(before_prop.lamports > 0);
    assert_eq!(read_u32(&svm, &prop.pubkey(), 0), 0);
    let mut data = vec![0u8; 75];
    data[0] = 3;
    data[1] = 2;
    data[3..11].copy_from_slice(&5_000u64.to_le_bytes());
    data[11..43].copy_from_slice(realm_key.as_ref());
    let create = |signed| Instruction::new_with_bytes(gov_id, &data, vec![
        AccountMeta::new(realm_key, false),
        AccountMeta::new(prop.pubkey(), signed),
        AccountMeta::new_readonly(mint, false),
    ]);
    svm.expire_blockhash();
    let message = Message::new(&[create(false)], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer], message, svm.latest_blockhash());
    let error = svm.send_transaction(tx).expect_err("unsigned proposal must fail");
    assert_eq!(format!("{:?}", error.err), "InstructionError(0, MissingRequiredSignature)");
    assert_eq!(read_u32(&svm, &prop.pubkey(), 0), 0);
    assert_eq!(svm.get_account(&prop.pubkey()).unwrap(), before_prop);
    assert_eq!(svm.get_account(&realm_key).unwrap(), before_realm);

    send_ok(&mut svm, create(true), &payer, &[&payer, &prop]);
    assert_eq!(read_u32(&svm, &prop.pubkey(), 0), GOV_PROP_MAGIC);
    assert_eq!(read_u64(&svm, &prop.pubkey(), 128), 1_000);
    assert_eq!(read_u64(&svm, &realm_key, 48), 1);
}

/// Whether a veto with `veto_yes` votes cancels a proposal that passed with 501,000 of 1,000,000 coins. The veto was
/// opened when there were `opened` coins, and `now` there are `now`. The records are written directly.
fn veto_works(opened: u64, now: u64, veto_yes: u64) -> bool {
    let gov_id = Keypair::new().pubkey();
    let mut svm = mainnet_svm();
    svm.add_program(gov_id, &elf("governance_module.so")).expect("gov ELF load");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    set_slot(&mut svm, 100);
    let [realm, mint, veto, target] = std::array::from_fn(|_| Keypair::new().pubkey());
    let mut put = |key: Address, owner: Address, data: Vec<u8>| {
        let account = Account { lamports: 100_000_000, data, owner, executable: false, rent_epoch: 0 };
        svm.set_account(key, account).unwrap();
    };
    put(mint, TOKEN_PROGRAM_ID, make_spl_mint(6, now, &payer.pubkey()));
    let mut data = vec![0u8; 88];
    data[0..4].copy_from_slice(&0x4C525647u32.to_le_bytes());
    data[8..40].copy_from_slice(mint.as_ref());
    data[40..48].copy_from_slice(&100u64.to_le_bytes());
    put(realm, gov_id, data);
    // magic, passed, kind, realm, number, target key, new value, last slot of the vote, supply at opening, yes votes
    let proposal = |passed: u8, kind: u8, number: u64, aim: Address, new_value: u64, supply: u64, yes: u64| {
        let mut data = vec![0u8; 144];
        data[0..4].copy_from_slice(&0x50525647u32.to_le_bytes());
        data[4] = passed;
        data[5] = kind;
        data[8..40].copy_from_slice(realm.as_ref());
        data[40..48].copy_from_slice(&number.to_le_bytes());
        data[48..80].copy_from_slice(aim.as_ref());
        for (at, value) in [(112, new_value), (120, 150), (128, supply), (136, yes)] {
            data[at..at + 8].copy_from_slice(&value.to_le_bytes());
        }
        data
    };
    put(target, gov_id, proposal(1, 2, 0, mint, 0, 1_000_000, 501_000));
    put(veto, gov_id, proposal(0, 3, 1, target, 0, opened, veto_yes));
    let ix = Instruction::new_with_bytes(
        gov_id,
        &[9],
        vec![
            AccountMeta::new(veto, false),
            AccountMeta::new(target, false),
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new_readonly(mint, false),
        ],
    );
    match send_ixs_try(&mut svm, &[ix], &payer, &[&payer]) {
        Ok(_) => {
            assert_eq!(read_u8(&svm, &target, 4), 2, "vetoed");
            true
        }
        Err(error) => {
            assert!(error.contains("Custom(706)"), "{error}");
            false
        }
    }
}

#[test]
fn coins_burned_before_a_veto_do_not_raise_the_share_it_needs() {
    // Half of the coins burned: more than 50.1% of the 500,000 that are left.
    assert!(veto_works(500_000, 500_000, 250_501));
    assert!(!veto_works(500_000, 500_000, 250_500));
    // Nothing burned: more votes than the proposal got.
    assert!(veto_works(1_000_000, 1_000_000, 501_001));
    assert!(!veto_works(1_000_000, 1_000_000, 501_000));
    // Coins minted: more than half of all, as before.
    assert!(veto_works(2_000_000, 2_000_000, 1_000_001));
    assert!(!veto_works(2_000_000, 2_000_000, 1_000_000));
    // One coin left.
    assert!(veto_works(1, 1, 1));
    assert!(!veto_works(1, 1, 0));
    // Coins burned while the veto runs still count for it.
    assert!(!veto_works(1_000_000, 500_000, 500_000));
}
