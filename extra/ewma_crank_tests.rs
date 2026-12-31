
#[test]
fn story_a() {
    const PENNY: u64 = 10_000;
    let mut w = World::new();
    let ewo = Address::new_unique();
    w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
    let publisher = Address::new_unique();
    let live = create_prog_acc(&mut w.svm, &publisher, 32);
    let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
    let cfg = kp.pubkey();
    let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
    let funding_cfg = pack_funding_cfg(100, 500, 80, 1000);
    let terms = Terms { trade_fee_bps: 20, max_move_bps: 80, funding_cfg, ..w.terms() };
    let m = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
    w.markets.push(m);
    publish(&mut w, live, publisher, 10_200);
    let data = init_data(CUSTOM, [300, 60, 10_000, 10_000, 10_000], [0; 32]);
    let accounts = vec![
        AccountMeta::new(cfg, true),
        AccountMeta::new_readonly(pda, false),
        AccountMeta::new_readonly(w.core, false),
        AccountMeta::new_readonly(m, false),
        AccountMeta::new_readonly(live, false),
    ];
    w.send(Instruction { program_id: ewo, accounts, data }, &[&kp]).unwrap();
    let crank = Instruction {
        program_id: ewo,
        accounts: vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new(m, false),
            AccountMeta::new_readonly(live, false),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(w.core, false),
        ],
        data: vec![1, CUSTOM],
    };
    w.wait(1);
    w.send(crank.clone(), &[]).unwrap();
    let (ann, bob) = (w.owner(5_000 * U), w.owner(5_000 * U));
    w.trade(m, &ann, &bob, 10 * U).unwrap();
    // The state that a drift with the feed down leaves: the mark at $0.01, the last good price (10_200) above it.
    // Set by hand, as other stories set single words: find the word of the mark, then write it.
    let mut account = w.svm.get_account(&m).unwrap();
    let probe: u64 = 0x1122_3344_5566;
    let at = (0..account.data.len() - 7).step_by(8).find(|&at| {
        let mut copy = account.data.clone();
        copy[at..at + 8].copy_from_slice(&probe.to_le_bytes());
        crate::world::number(&copy, 0, "Market", "markPrice") == probe
    }).unwrap();
    account.data[at..at + 8].copy_from_slice(&PENNY.to_le_bytes());
    w.svm.set_account(m, account).unwrap();
    assert_eq!(w.of_market(m, "markPrice"), PENNY);
    let mut taken = 0;
    for _ in 0..3 * MAX_STALENESS {
        w.wait(2);
        publish(&mut w, live, publisher, PENNY / 2);
        if w.send(crank.clone(), &[]).is_ok() {
            taken += 1;
        }
    }
    println!("story_a: cranks taken at the floor with half a cent: {taken}");
    assert_eq!(taken, 1, "the last good price above $0.01 allows one crank, then none");
    w.send(w.market_ix(START_WIND_DOWN, m), &[]).unwrap();
}
