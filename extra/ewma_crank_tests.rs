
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
    // The feed goes quiet and trades go on under the mark: the mark drifts to $0.01 while the last good price is above.
    for round in 0..200 {
        let traded = w.send(w.trade_ix(m, &ann, &bob, U, 9_700), &[&ann.kp, &bob.kp]);
        w.wait(40);
        let cranked = w.send(crank.clone(), &[]);
        if round < 5 || round % 20 == 0 {
            println!("round {round} mark {} trade {traded:?} crank {cranked:?}", w.of_market(m, "markPrice"));
        }
        if w.of_market(m, "markPrice") == PENNY {
            break;
        }
    }
    assert_eq!(w.of_market(m, "markPrice"), PENNY, "the drift reaches the floor");
    let mut taken = 0;
    for _ in 0..3 * MAX_STALENESS {
        w.wait(2);
        publish(&mut w, live, publisher, PENNY / 2);
        if w.send(crank.clone(), &[]).is_ok() {
            taken += 1;
        }
    }
    println!("story_a: cranks taken at the floor with half a cent: {taken}");
    assert!(taken <= 1);
    w.send(w.market_ix(START_WIND_DOWN, m), &[]).unwrap();
}
