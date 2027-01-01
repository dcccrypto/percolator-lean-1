
/// Small pots of a live market, and the rate after epochs without a bid.
#[test]
fn p07_small_pots() {
    for (batch, lowest) in [(1u64, 1u64), (1_000, 1), (1_000, LOWEST)] {
        let mut r = Reward::new();
        let config = r.config.insecure_clone();
        let mut ix = r.ix(0);
        ix.data[9..17].copy_from_slice(&batch.to_le_bytes());
        ix.data[25..33].copy_from_slice(&lowest.to_le_bytes());
        r.w.send(ix, &[&config]).unwrap();
        let fill = |r: &mut Reward, x: u64| {
            let mut vault = r.w.svm.get_account(&r.quote).unwrap();
            vault.data[64..72].copy_from_slice(&x.to_le_bytes());
            r.w.svm.set_account(r.quote, vault).unwrap();
        };
        fill(&mut r, batch);
        r.step(1);
        let epoch = r.epoch.pubkey();
        println!("p07 batch {batch} lowest {lowest}: pot {} reserve {}", read_u64(&r.w.svm, &epoch, 48), read_u64(&r.w.svm, &epoch, 56));
        r.step(2);
        r.step(3);
        r.step(4);
        println!("p07 batch {batch} lowest {lowest}: 10 tokens bid, paid {}; rate {}", token_amount(&r.w.svm, &r.paid), read_u64(&r.w.svm, &config.pubkey(), 280));
        fill(&mut r, batch);
        let mut n = 0;
        while read_u64(&r.w.svm, &config.pubkey(), 280) > lowest && n < 40 {
            r.epoch = create_prog_acc_kp(&mut r.w.svm, &r.program, EPOCH_SIZE);
            r.step(1);
            r.step(3);
            n += 1;
        }
        println!("p07 batch {batch} lowest {lowest}: {n} epochs without a bid, rate {}, vault {}", read_u64(&r.w.svm, &config.pubkey(), 280), token_amount(&r.w.svm, &r.quote));
        r.epoch = create_prog_acc_kp(&mut r.w.svm, &r.program, EPOCH_SIZE);
        r.receipt = create_prog_acc_kp(&mut r.w.svm, &r.program, BID_SIZE);
        let had = token_amount(&r.w.svm, &r.paid);
        r.step(5);
        r.step(1);
        let epoch = r.epoch.pubkey();
        let pot = read_u64(&r.w.svm, &epoch, 48);
        let mut ix = r.ix(2);
        ix.data[1..9].copy_from_slice(&1_000u64.to_le_bytes());
        let (receipt, bidder) = (r.receipt.insecure_clone(), r.bidder.insecure_clone());
        r.w.send(ix, &[&receipt, &bidder]).unwrap();
        r.step(3);
        r.step(4);
        println!("p07 batch {batch} lowest {lowest}: then a bid of 1000 atoms gets {} of {pot}", token_amount(&r.w.svm, &r.paid) - had);
    }
}
