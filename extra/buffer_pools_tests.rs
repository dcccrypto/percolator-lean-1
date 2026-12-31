
#[test]
fn story_d() {
    for kind in [Kind::CrossMarginBuffer, Kind::BankruptcyBuffer] {
        let mut p = Pool::new(kind, 0);
        let mut account = p.w.svm.get_account(&p.pool).unwrap();
        let start = 1_000 * p.cash() - 1;
        account.data[POOL_SHARES..POOL_SHARES + 8].copy_from_slice(&start.to_le_bytes());
        p.w.svm.set_account(p.pool, account).unwrap();
        let mut taken = 0;
        for (i, amount) in [1u64, 1, 2, 3, 7, 999, 1_001, U - 1, U + 1, 12_345_677, 1, 5, 1].into_iter().enumerate() {
            let who = Keypair::new();
            let from = create_tok_acc(&mut p.w.svm, &p.w.mint, &who.pubkey(), amount);
            let receipt = create_prog_acc_kp(&mut p.w.svm, &p.ins, RECEIPT_SIZE);
            let mut ix = p.deposit(receipt.pubkey(), who.pubkey(), from, amount);
            // a client of before passes the DEX writable
            ix.accounts[3].is_writable = i % 2 == 1;
            let sent = p.w.send(ix, &[&receipt, &who]);
            let (shares, cash) = (p.word(p.pool, POOL_SHARES), p.cash());
            println!("story_d: {amount}: {} shares {shares} cash {cash}", sent.is_ok());
            assert!(sent.is_ok(), "no accepted deposit shuts the pool for the next one: {sent:?}");
            assert!(shares as u128 <= 1_000 * cash as u128);
            taken += 1;
        }
        assert_eq!(taken, 13);
    }
}
