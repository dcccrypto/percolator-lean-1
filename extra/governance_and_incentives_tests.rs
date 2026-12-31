
/// 100 shares. A first submit at `first` without a request, then all 100 are asked for at `asked`, then a submit at
/// `last`, and one more a few slots later.
fn story_score(kind: u8, first: u64, asked: u64, last: u64) -> (u64, u64, u64) {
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
    let target_of_first = First {
        key: Keypair::new().pubkey(), kind, program: Keypair::new().pubkey(), weight: 10_000,
    };
    let mint = Keypair::new().pubkey();
    svm.set_account(mint, Account {
        lamports: SPL_TOKEN_RENT_MIN, data: make_spl_mint(6, 0, &mint_auth(inc_id, cfg.pubkey())),
        owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0,
    }).unwrap();
    let schedule = Schedule { init_mint: 1_000, ramp: 0, terminal: 1_000, epoch_len: 100, delay: 2, max_targets: 1 };
    let realm = set_realm(&mut svm, Address::default(), 100);
    init_with_targets(&mut svm, inc_id, &payer, &cfg, mint, &schedule, Address::default(), realm, &[target_of_first]);
    let target = target_of(inc_id, cfg.pubkey(), target_of_first.key);
    let pool = pool_of(inc_id, target, 0);
    send_ok(&mut svm, ix_open_pool(inc_id, cfg.pubkey(), target, payer.pubkey(), 0), &payer, &[&payer]);
    let receipt = Keypair::new().pubkey();
    if kind == 0 {
        set_vault_receipt(&mut svm, receipt, target_of_first.program, target_of_first.key, owner.pubkey(), 100, 0, 100);
    } else {
        set_pool_receipt(&mut svm, receipt, target_of_first.program, target_of_first.key, owner.pubkey(), 100, 0, 100);
    }
    let chk = checkpoint_of(inc_id, cfg.pubkey(), receipt);
    send_ok(&mut svm, ix_open_checkpoint(inc_id, cfg.pubkey(), target, receipt, owner.pubkey()),
        &payer, &[&payer, &owner]);
    let submit = |svm: &mut LiteSVM, slot: u64| {
        set_slot(svm, slot);
        send_ok(svm, ix_submit(inc_id, cfg.pubkey(), target, pool, chk, receipt, owner.pubkey(), true),
            &payer, &[&payer, &owner]);
        read_u64(svm, &chk, 152)
    };
    let one = submit(&mut svm, first);
    let mut account = svm.get_account(&receipt).unwrap();
    let at = if kind == 0 { 112 } else { 96 };
    account.data[88..96].copy_from_slice(&100u64.to_le_bytes());
    account.data[at..at + 8].copy_from_slice(&asked.to_le_bytes());
    svm.set_account(receipt, account).unwrap();
    let two = submit(&mut svm, last);
    let three = submit(&mut svm, last + 5);
    (one, two, three)
}

#[test]
fn story_c() {
    for kind in [0, 1] {
        for (first, asked, last, want) in
            [(120, 200, 200, (20, 100, 100)), (120, 210, 220, (20, 100, 100)), (140, 150, 220, (40, 50, 50))]
        {
            let got = story_score(kind, first, asked, last);
            println!("story_c: kind {kind} submit {first} ask {asked} submit {last}: {got:?}");
            assert_eq!(got, want);
        }
    }
}
