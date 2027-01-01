//! Independent LiteSVM repro for IncentivesModule retired-target maxTargets exhaustion
//! and permanent mint-authority stranding.
//!
//! Every start state is reached solely via real Solana instructions (SystemProgram,
//! SPL Token, certified GovernanceModule, certified IncentivesModule) with sigverify=true.
//! Zero `svm.set_account` calls.
use super::*;
use crate::incentives_kit::*;
use crate::world::elf;

const GOV_REALM_SIZE: usize = 88;
const GOV_ESCROW_SIZE: usize = 88;
const GOV_PROP_SIZE: usize = 144;
const SPL_MINT_SIZE: usize = 82;
const SPL_TOKEN_ACC_SIZE: usize = 165;

fn ix_system_create_account(
    payer: Address,
    new_acc: Address,
    lamports: u64,
    space: u64,
    owner: Address,
) -> Instruction {
    let mut data = Vec::with_capacity(52);
    data.extend_from_slice(&0u32.to_le_bytes()); // SystemInstruction::CreateAccount
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(owner.as_ref());
    Instruction::new_with_bytes(
        SYSTEM_PROGRAM_ID,
        &data,
        vec![AccountMeta::new(payer, true), AccountMeta::new(new_acc, true)],
    )
}

fn ix_spl_init_mint2(mint: Address, decimals: u8, mint_auth: Address) -> Instruction {
    let mut data = Vec::with_capacity(35);
    data.push(20); // InitializeMint2
    data.push(decimals);
    data.extend_from_slice(mint_auth.as_ref());
    data.push(0); // freeze_authority = None
    Instruction::new_with_bytes(TOKEN_PROGRAM_ID, &data, vec![AccountMeta::new(mint, false)])
}

fn ix_spl_init_account3(acc: Address, mint: Address, owner: Address) -> Instruction {
    let mut data = Vec::with_capacity(33);
    data.push(18); // InitializeAccount3
    data.extend_from_slice(owner.as_ref());
    Instruction::new_with_bytes(
        TOKEN_PROGRAM_ID,
        &data,
        vec![AccountMeta::new(acc, false), AccountMeta::new_readonly(mint, false)],
    )
}

fn ix_spl_mint_to(mint: Address, dest: Address, mint_auth: Address, amount: u64) -> Instruction {
    let mut data = Vec::with_capacity(9);
    data.push(7); // MintTo
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction::new_with_bytes(
        TOKEN_PROGRAM_ID,
        &data,
        vec![
            AccountMeta::new(mint, false),
            AccountMeta::new(dest, false),
            AccountMeta::new_readonly(mint_auth, true),
        ],
    )
}

fn ix_spl_set_mint_authority(mint: Address, cur_auth: Address, new_auth: Address) -> Instruction {
    let mut data = Vec::with_capacity(35);
    data.push(6); // SetAuthority
    data.push(0); // AuthorityType::MintTokens
    data.push(1); // COption::Some
    data.extend_from_slice(new_auth.as_ref());
    Instruction::new_with_bytes(
        TOKEN_PROGRAM_ID,
        &data,
        vec![AccountMeta::new(mint, false), AccountMeta::new_readonly(cur_auth, true)],
    )
}

fn gov_escrow_auth(gov: Address, realm: Address) -> Address {
    Address::find_program_address(&[b"govv", realm.as_ref()], &gov).0
}

fn gov_vote_record(gov: Address, prop: Address, voter: Address) -> Address {
    Address::find_program_address(&[b"govr", prop.as_ref(), voter.as_ref()], &gov).0
}

fn ix_gov_init_realm(gov: Address, realm: Address, mint: Address, vault: Address, period: u64) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 0;
    data[1..9].copy_from_slice(&period.to_le_bytes());
    Instruction::new_with_bytes(
        gov,
        &data,
        vec![
            AccountMeta::new(realm, true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(vault, false),
            AccountMeta::new_readonly(gov_escrow_auth(gov, realm), false),
        ],
    )
}

fn ix_gov_lock(
    gov: Address,
    realm: Address,
    escrow: Address,
    voter: Address,
    coins: Address,
    mint: Address,
    vault: Address,
    amount: u64,
    is_new: bool,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 1;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    Instruction::new_with_bytes(
        gov,
        &data,
        vec![
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new(escrow, is_new),
            AccountMeta::new_readonly(voter, true),
            AccountMeta::new(coins, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
    )
}

fn ix_gov_create_proposal(
    gov: Address,
    realm: Address,
    prop: Address,
    mint: Address,
    action_kind: u8,
    target_kind: u8,
    new_value: u64,
    target_key: Address,
    receipt_prog: Address,
) -> Instruction {
    let mut data = vec![0u8; 75];
    data[0] = 3;
    data[1] = action_kind;
    data[2] = target_kind;
    data[3..11].copy_from_slice(&new_value.to_le_bytes());
    data[11..43].copy_from_slice(target_key.as_ref());
    data[43..75].copy_from_slice(receipt_prog.as_ref());
    Instruction::new_with_bytes(
        gov,
        &data,
        vec![
            AccountMeta::new(realm, false),
            AccountMeta::new(prop, true),
            AccountMeta::new_readonly(mint, false),
        ],
    )
}

fn ix_gov_cast_vote(gov: Address, prop: Address, escrow: Address, voter: Address) -> Instruction {
    Instruction::new_with_bytes(
        gov,
        &[4],
        vec![
            AccountMeta::new(prop, false),
            AccountMeta::new(escrow, false),
            AccountMeta::new(gov_vote_record(gov, prop, voter), false),
            AccountMeta::new(voter, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    )
}

fn ix_gov_finalize(gov: Address, prop: Address, realm: Address, mint: Address) -> Instruction {
    Instruction::new_with_bytes(
        gov,
        &[5],
        vec![
            AccountMeta::new(prop, false),
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new_readonly(mint, false),
        ],
    )
}

fn ix_gov_veto(gov: Address, veto_prop: Address, target_prop: Address, realm: Address, mint: Address) -> Instruction {
    Instruction::new_with_bytes(
        gov,
        &[9],
        vec![
            AccountMeta::new(veto_prop, false),
            AccountMeta::new(target_prop, false),
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new_readonly(mint, false),
        ],
    )
}

struct World {
    svm: LiteSVM,
    gov_id: Address,
    inc_id: Address,
    alice: Keypair,
    bob: Keypair,
    mint: Address,
    realm: Address,
    alice_escrow: Address,
    bob_escrow: Address,
    cfg: Address,
    receipt_prog: Address,
    t1_key: Address,
}

fn setup_world_via_calls(max_targets: u64, alice_supply: u64, bob_supply: u64) -> World {
    let mut svm = mainnet_svm();
    let gov_id = Keypair::new().pubkey();
    let inc_id = Keypair::new().pubkey();
    svm.add_program(gov_id, &elf("governance_module.so")).unwrap();
    svm.add_program(inc_id, &elf("incentives_module.so")).unwrap();

    let alice = Keypair::new();
    let bob = Keypair::new();
    svm.airdrop(&alice.pubkey(), 100_000_000_000).unwrap();
    svm.airdrop(&bob.pubkey(), 100_000_000_000).unwrap();
    set_slot(&mut svm, 100);

    let cfg_kp = Keypair::new();
    let mint_auth = mint_auth(inc_id, cfg_kp.pubkey());

    // 1. Create real SPL mint, mint initial governance supply to Alice & Bob, then hand mint authority to ["incm", cfg].
    let mint_kp = Keypair::new();
    let alice_tok_kp = Keypair::new();
    let bob_tok_kp = Keypair::new();
    let mint_rent = svm.minimum_balance_for_rent_exemption(SPL_MINT_SIZE);
    let tok_rent = svm.minimum_balance_for_rent_exemption(SPL_TOKEN_ACC_SIZE);

    send_ixs_ok(
        &mut svm,
        &[
            ix_system_create_account(alice.pubkey(), mint_kp.pubkey(), mint_rent, SPL_MINT_SIZE as u64, TOKEN_PROGRAM_ID),
            ix_spl_init_mint2(mint_kp.pubkey(), 6, alice.pubkey()),
            ix_system_create_account(alice.pubkey(), alice_tok_kp.pubkey(), tok_rent, SPL_TOKEN_ACC_SIZE as u64, TOKEN_PROGRAM_ID),
            ix_spl_init_account3(alice_tok_kp.pubkey(), mint_kp.pubkey(), alice.pubkey()),
            ix_spl_mint_to(mint_kp.pubkey(), alice_tok_kp.pubkey(), alice.pubkey(), alice_supply),
        ],
        &alice,
        &[&alice, &mint_kp, &alice_tok_kp],
    );
    if bob_supply > 0 {
        send_ixs_ok(
            &mut svm,
            &[
                ix_system_create_account(bob.pubkey(), bob_tok_kp.pubkey(), tok_rent, SPL_TOKEN_ACC_SIZE as u64, TOKEN_PROGRAM_ID),
                ix_spl_init_account3(bob_tok_kp.pubkey(), mint_kp.pubkey(), bob.pubkey()),
                ix_spl_mint_to(mint_kp.pubkey(), bob_tok_kp.pubkey(), alice.pubkey(), bob_supply),
            ],
            &bob,
            &[&bob, &bob_tok_kp, &alice],
        );
    }
    send_ok(
        &mut svm,
        ix_spl_set_mint_authority(mint_kp.pubkey(), alice.pubkey(), mint_auth),
        &alice,
        &[&alice],
    );

    // 2. Create GovRealm + escrow vault via calls and lock Alice & Bob vote coins.
    let realm_kp = Keypair::new();
    let vault_kp = Keypair::new();
    let realm_rent = svm.minimum_balance_for_rent_exemption(GOV_REALM_SIZE);
    let esc_auth = gov_escrow_auth(gov_id, realm_kp.pubkey());
    send_ixs_ok(
        &mut svm,
        &[
            ix_system_create_account(alice.pubkey(), vault_kp.pubkey(), tok_rent, SPL_TOKEN_ACC_SIZE as u64, TOKEN_PROGRAM_ID),
            ix_spl_init_account3(vault_kp.pubkey(), mint_kp.pubkey(), esc_auth),
            ix_system_create_account(alice.pubkey(), realm_kp.pubkey(), realm_rent, GOV_REALM_SIZE as u64, gov_id),
            ix_gov_init_realm(gov_id, realm_kp.pubkey(), mint_kp.pubkey(), vault_kp.pubkey(), 100),
        ],
        &alice,
        &[&alice, &vault_kp, &realm_kp],
    );

    let esc_rent = svm.minimum_balance_for_rent_exemption(GOV_ESCROW_SIZE);
    let alice_escrow_kp = Keypair::new();
    send_ixs_ok(
        &mut svm,
        &[
            ix_system_create_account(alice.pubkey(), alice_escrow_kp.pubkey(), esc_rent, GOV_ESCROW_SIZE as u64, gov_id),
            ix_gov_lock(
                gov_id, realm_kp.pubkey(), alice_escrow_kp.pubkey(), alice.pubkey(),
                alice_tok_kp.pubkey(), mint_kp.pubkey(), vault_kp.pubkey(), alice_supply, true,
            ),
        ],
        &alice,
        &[&alice, &alice_escrow_kp],
    );

    let bob_escrow_kp = Keypair::new();
    if bob_supply > 0 {
        send_ixs_ok(
            &mut svm,
            &[
                ix_system_create_account(bob.pubkey(), bob_escrow_kp.pubkey(), esc_rent, GOV_ESCROW_SIZE as u64, gov_id),
                ix_gov_lock(
                    gov_id, realm_kp.pubkey(), bob_escrow_kp.pubkey(), bob.pubkey(),
                    bob_tok_kp.pubkey(), mint_kp.pubkey(), vault_kp.pubkey(), bob_supply, true,
                ),
            ],
            &bob,
            &[&bob, &bob_escrow_kp],
        );
    }

    // 3. Create IncentiveConfig via SystemProgram + Init + AddFirst(T1, weight=5000, last=true).
    let cfg_rent = svm.minimum_balance_for_rent_exemption(CFG_SIZE);
    let schedule = Schedule {
        init_mint: 1_000_000,
        ramp: 0,
        terminal: 1_000_000,
        epoch_len: 1000,
        delay: 2,
        max_targets,
    };
    let receipt_prog = Keypair::new().pubkey();
    let t1_key = Keypair::new().pubkey();
    let t1 = First { key: t1_key, kind: 0, program: receipt_prog, weight: 5000 };
    send_ixs_ok(
        &mut svm,
        &[
            ix_system_create_account(alice.pubkey(), cfg_kp.pubkey(), cfg_rent, CFG_SIZE as u64, inc_id),
            ix_init(inc_id, cfg_kp.pubkey(), mint_kp.pubkey(), &schedule, gov_id, realm_kp.pubkey()),
            ix_add_first(inc_id, cfg_kp.pubkey(), alice.pubkey(), t1, true),
        ],
        &alice,
        &[&alice, &cfg_kp],
    );

    World {
        svm,
        gov_id,
        inc_id,
        alice,
        bob,
        mint: mint_kp.pubkey(),
        realm: realm_kp.pubkey(),
        alice_escrow: alice_escrow_kp.pubkey(),
        bob_escrow: bob_escrow_kp.pubkey(),
        cfg: cfg_kp.pubkey(),
        receipt_prog,
        t1_key,
    }
}

fn pass_proposal(
    w: &mut World,
    voters: &[(&Keypair, Address)],
    action_kind: u8,
    target_kind: u8,
    new_value: u64,
    target_key: Address,
) -> Address {
    let prop_kp = Keypair::new();
    let prop_rent = w.svm.minimum_balance_for_rent_exemption(GOV_PROP_SIZE);
    let proposer = voters[0].0;
    send_ixs_ok(
        &mut w.svm,
        &[
            ix_system_create_account(proposer.pubkey(), prop_kp.pubkey(), prop_rent, GOV_PROP_SIZE as u64, w.gov_id),
            ix_gov_create_proposal(
                w.gov_id, w.realm, prop_kp.pubkey(), w.mint,
                action_kind, target_kind, new_value, target_key, w.receipt_prog,
            ),
        ],
        proposer,
        &[proposer, &prop_kp],
    );
    for &(voter, escrow) in voters {
        send_ok(
            &mut w.svm,
            ix_gov_cast_vote(w.gov_id, prop_kp.pubkey(), escrow, voter.pubkey()),
            voter,
            &[voter],
        );
    }
    send_ok(
        &mut w.svm,
        ix_gov_finalize(w.gov_id, prop_kp.pubkey(), w.realm, w.mint),
        proposer,
        &[proposer],
    );
    prop_kp.pubkey()
}

fn pass_veto(w: &mut World, voters: &[(&Keypair, Address)], target_prop: Address) -> Address {
    let target_prop_id = read_u64(&w.svm, &target_prop, 40);
    let veto_kp = Keypair::new();
    let prop_rent = w.svm.minimum_balance_for_rent_exemption(GOV_PROP_SIZE);
    let proposer = voters[0].0;
    send_ixs_ok(
        &mut w.svm,
        &[
            ix_system_create_account(proposer.pubkey(), veto_kp.pubkey(), prop_rent, GOV_PROP_SIZE as u64, w.gov_id),
            ix_gov_create_proposal(
                w.gov_id, w.realm, veto_kp.pubkey(), w.mint,
                3, 0, target_prop_id, target_prop, Address::new_from_array([0u8; 32]),
            ),
        ],
        proposer,
        &[proposer, &veto_kp],
    );
    for &(voter, escrow) in voters {
        send_ok(
            &mut w.svm,
            ix_gov_cast_vote(w.gov_id, veto_kp.pubkey(), escrow, voter.pubkey()),
            voter,
            &[voter],
        );
    }
    send_ok(
        &mut w.svm,
        ix_gov_veto(w.gov_id, veto_kp.pubkey(), target_prop, w.realm, w.mint),
        proposer,
        &[proposer],
    );
    veto_kp.pubkey()
}

/// Core honest-rotation scenario:
/// Fault (`max_targets = 2`) vs honest control (`max_targets = 3`).
fn run_honest_rotation(max_targets: u64) -> Result<(), String> {
    let mut w = setup_world_via_calls(max_targets, 1_000_000, 0);
    let _ = w.t1_key;
    assert_eq!(read_u64(&w.svm, &w.cfg, 184), 1); // targetCount = 1
    assert_eq!(read_u64(&w.svm, &w.cfg, 200), 5000); // weightReserve = 5000

    // Epoch 0 (slot 100): governance adds active target T2 (weight 5000).
    let t2_key = Keypair::new().pubkey();
    let t2_pda = target_of(w.inc_id, w.cfg, t2_key);
    let p_add_t2 = {
        let a = w.alice.insecure_clone();
        let ae = w.alice_escrow;
        pass_proposal(&mut w, &[(&a, ae)], 0, 0, 5000, t2_key)
    };
    send_ok(
        &mut w.svm,
        ix_add_target(w.inc_id, w.cfg, p_add_t2, w.alice.pubkey(), t2_key),
        &w.alice,
        &[&w.alice],
    );
    assert_eq!(read_u64(&w.svm, &w.cfg, 184), 2); // targetCount = 2
    assert_eq!(read_u64(&w.svm, &w.cfg, 200), 10_000); // weightReserve = 10000

    // Epoch 2 (slot 2100): T2 activates cleanly; OpenPool promotes T2 to activeWeight = 5000.
    set_slot(&mut w.svm, 2100);
    send_ok(
        &mut w.svm,
        ix_open_pool(w.inc_id, w.cfg, t2_pda, w.alice.pubkey(), 2),
        &w.alice,
        &[&w.alice],
    );
    assert_eq!(read_u64(&w.svm, &t2_pda, 104), 5000); // activeWeight = 5000
    assert_eq!(read_u64(&w.svm, &t2_pda, 112), 0); // pendingWeight = 0
    assert_eq!(read_u64(&w.svm, &t2_pda, 120), 0); // pendingActivateEpoch = 0

    // Epoch 2 (slot 2100): governance legitimately retires T2 via ApplyWeight(0) -> activates epoch 4.
    let p_cut_t2 = {
        let a = w.alice.insecure_clone();
        let ae = w.alice_escrow;
        pass_proposal(&mut w, &[(&a, ae)], 1, 0, 0, t2_pda)
    };
    send_ok(
        &mut w.svm,
        ix_apply_weight(w.inc_id, w.cfg, p_cut_t2, w.alice.pubkey(), t2_pda),
        &w.alice,
        &[&w.alice],
    );

    // Epoch 4 (slot 4100): OpenPool(#411) settles T2 to weight 0 and frees all 5000 bps of weightReserve.
    set_slot(&mut w.svm, 4100);
    send_ok(
        &mut w.svm,
        ix_open_pool(w.inc_id, w.cfg, t2_pda, w.alice.pubkey(), 4),
        &w.alice,
        &[&w.alice],
    );
    assert_eq!(read_u64(&w.svm, &t2_pda, 104), 0, "T2 activeWeight == 0");
    assert_eq!(read_u64(&w.svm, &t2_pda, 112), 0, "T2 pendingWeight == 0");
    assert_eq!(read_u64(&w.svm, &t2_pda, 120), 0, "T2 pendingActivateEpoch == 0");
    assert_eq!(read_u64(&w.svm, &w.cfg, 200), 5000, "weightReserve freed back to 5000");
    assert_eq!(read_u64(&w.svm, &w.cfg, 184), 2, "targetCount STILL 2");
    let locked_rent = lamports(&w.svm, &t2_pda);
    assert!(locked_rent > 0, "T2 account stays open holding rent");

    // Even a 100% unanimous veto on the original AddTarget proposal cannot close retired T2 via VetoAdd.
    {
        let a = w.alice.insecure_clone();
        let ae = w.alice_escrow;
        pass_veto(&mut w, &[(&a, ae)], p_add_t2);
    }
    let veto_err = send_ixs_try(
        &mut w.svm,
        &[ix_veto_add(w.inc_id, w.cfg, p_add_t2, t2_pda, w.alice.pubkey())],
        &w.alice,
        &[&w.alice],
    )
    .expect_err("VetoAdd must fail on retired active target");
    assert!(veto_err.contains("InvalidArgument"), "unexpected veto_err: {veto_err}");

    // Governance votes to onboard new market T3 (weight 5000, fits in free 5000 bps of weightReserve).
    let t3_key = Keypair::new().pubkey();
    let p_add_t3 = {
        let a = w.alice.insecure_clone();
        let ae = w.alice_escrow;
        pass_proposal(&mut w, &[(&a, ae)], 0, 0, 5000, t3_key)
    };
    let add_t3_res = send_ixs_try(
        &mut w.svm,
        &[ix_add_target(w.inc_id, w.cfg, p_add_t3, w.alice.pubkey(), t3_key)],
        &w.alice,
        &[&w.alice],
    );

    if max_targets == 2 {
        let err = add_t3_res.expect_err("Expected AddTarget(T3) to fail when maxTargets == 2");
        assert!(err.contains("InvalidArgument"), "Expected InvalidArgument, got: {err}");

        // Prove mint authority is permanently stranded on cfg1: Alice cannot init a replacement cfg2 on the same mint.
        let cfg2_kp = Keypair::new();
        let cfg_rent = w.svm.minimum_balance_for_rent_exemption(CFG_SIZE);
        let sched2 = Schedule {
            init_mint: 1_000_000, ramp: 0, terminal: 1_000_000, epoch_len: 1000, delay: 2, max_targets: 10,
        };
        send_ok(
            &mut w.svm,
            ix_system_create_account(w.alice.pubkey(), cfg2_kp.pubkey(), cfg_rent, CFG_SIZE as u64, w.inc_id),
            &w.alice,
            &[&w.alice, &cfg2_kp],
        );
        let migrate_err = send_ixs_try(
            &mut w.svm,
            &[ix_init(w.inc_id, cfg2_kp.pubkey(), w.mint, &sched2, w.gov_id, w.realm)],
            &w.alice,
            &[&w.alice, &cfg2_kp],
        )
        .expect_err("Replacement IncentiveConfig Init must fail: mint authority is permanently on cfg1");
        assert!(migrate_err.contains("InvalidArgument"), "unexpected migrate_err: {migrate_err}");

        println!(
            "[FAULT CONFIRMED] maxTargets=2: T2 retired (active=0, pending=0, reserve=5000/10000), \
             locked_rent={locked_rent} lamports, targetCount=2/2 -> VetoAdd=InvalidArgument, \
             AddTarget(T3)=InvalidArgument, Init(cfg2)=InvalidArgument (mint authority stranded)"
        );
        Err(err)
    } else {
        add_t3_res.expect("Control maxTargets=3 must allow AddTarget(T3)");
        assert_eq!(read_u64(&w.svm, &w.cfg, 184), 3);
        assert_eq!(read_u64(&w.svm, &w.cfg, 200), 10_000);
        println!(
            "[CONTROL CONFIRMED] maxTargets=3: identical T2 retirement (locked_rent={locked_rent} lamports) \
             -> AddTarget(T3) succeeded (targetCount=3/3, weightReserve=10000/10000)"
        );
        Ok(())
    }
}

#[test]
fn t1_retired_target_exhausts_max_targets_and_strands_mint_authority() {
    assert!(run_honest_rotation(2).is_err(), "fault case must reject AddTarget(T3)");
    assert!(run_honest_rotation(3).is_ok(), "honest control must accept AddTarget(T3)");
}

/// Independent of #492 (no ApplyWeight call): a 0-weight AddTarget accepted by 51% governance
/// consumes 0 weightReserve and, once activationDelayEpochs elapses, cannot be closed by a 100% veto.
/// Honest control: vetoing BEFORE activationDelayEpochs closes T2, refunds rent, and frees the slot.
#[test]
fn t2_zero_weight_add_target_past_activation_vs_pre_activation_veto_control() {
    for veto_before_activation in [false, true] {
        // Bob holds 510_000 (51%), Alice holds 490_000 (49%).
        let mut w = setup_world_via_calls(2, 490_000, 510_000);
        let t2_key = Keypair::new().pubkey();
        let t2_pda = target_of(w.inc_id, w.cfg, t2_key);

        // Bob (51%) passes 0-weight AddTarget(T2) using 0 weightReserve.
        let p_zero = {
            let b = w.bob.insecure_clone();
            let be = w.bob_escrow;
            pass_proposal(&mut w, &[(&b, be)], 0, 0, 0, t2_key)
        };
        send_ok(
            &mut w.svm,
            ix_add_target(w.inc_id, w.cfg, p_zero, w.bob.pubkey(), t2_key),
            &w.bob,
            &[&w.bob],
        );
        assert_eq!(read_u64(&w.svm, &w.cfg, 184), 2);
        assert_eq!(read_u64(&w.svm, &w.cfg, 200), 5000); // 0 weightReserve used!
        let t2_rent = lamports(&w.svm, &t2_pda);

        if veto_before_activation {
            // Control: 100% governance vetoes BEFORE epoch 2 (slot 150, epoch 0 < 2).
            set_slot(&mut w.svm, 150);
        } else {
            // Fault: activationDelayEpochs elapses (slot 2100, epoch 2 >= 2), NO ApplyWeight needed.
            set_slot(&mut w.svm, 2100);
        }

        // 100% (Alice + Bob) pass veto proposal on p_zero (note: p_zero is still open to veto).
        {
            let a = w.alice.insecure_clone();
            let b = w.bob.insecure_clone();
            let (ae, be) = (w.alice_escrow, w.bob_escrow);
            pass_veto(&mut w, &[(&a, ae), (&b, be)], p_zero);
        }

        let bob_before = lamports(&w.svm, &w.bob.pubkey());
        let veto_res = send_ixs_try(
            &mut w.svm,
            &[ix_veto_add(w.inc_id, w.cfg, p_zero, t2_pda, w.bob.pubkey())],
            &w.alice,
            &[&w.alice],
        );
        let bob_after_veto = lamports(&w.svm, &w.bob.pubkey());

        let t3_key = Keypair::new().pubkey();
        let p_t3 = {
            let a = w.alice.insecure_clone();
            let b = w.bob.insecure_clone();
            let (ae, be) = (w.alice_escrow, w.bob_escrow);
            pass_proposal(&mut w, &[(&a, ae), (&b, be)], 0, 0, 5000, t3_key)
        };
        let add_t3 = send_ixs_try(
            &mut w.svm,
            &[ix_add_target(w.inc_id, w.cfg, p_t3, w.alice.pubkey(), t3_key)],
            &w.alice,
            &[&w.alice],
        );

        if veto_before_activation {
            veto_res.expect("Pre-activation VetoAdd must succeed");
            assert_eq!(lamports(&w.svm, &t2_pda), 0, "T2 closed");
            assert_eq!(bob_after_veto, bob_before + t2_rent, "rent refunded to payer");
            add_t3.expect("AddTarget(T3) succeeds after pre-activation VetoAdd freed slot");
            assert_eq!(read_u64(&w.svm, &w.cfg, 184), 2);
            println!("[CONTROL 2 CONFIRMED] Pre-activation VetoAdd closed T2, refunded {t2_rent} lamports, AddTarget(T3) OK");
        } else {
            let verr = veto_res.expect_err("Post-activation VetoAdd must fail");
            assert!(verr.contains("InvalidArgument"), "unexpected verr: {verr}");
            let aerr = add_t3.expect_err("AddTarget(T3) must fail: targetCount=2/2 permanently");
            assert!(aerr.contains("InvalidArgument"), "unexpected aerr: {aerr}");
            println!("[FAULT 2 CONFIRMED] 0-weight AddTarget past delay (no ApplyWeight): VetoAdd=InvalidArgument, AddTarget(T3)=InvalidArgument");
        }
    }
}
