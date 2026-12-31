
#[test]
fn story_e() {
    let mut r = Reward::new();
    for op in [0, 5, 1, 2, 3] {
        r.step(op);
    }
    let owed = read_u64(&r.w.svm, &r.config.pubkey(), 312);
    let held = token_amount(&r.w.svm, &r.quote);
    // the Core of this reward and the owner of its market are now a program that does nothing
    let other = Address::new_unique();
    r.w.svm.add_program(other, &elf("noop.so")).unwrap();
    let mut config = r.w.svm.get_account(&r.config.pubkey()).unwrap();
    assert_eq!(&config.data[8..40], r.w.core.as_ref());
    config.data[8..40].copy_from_slice(other.as_ref());
    r.w.svm.set_account(r.config.pubkey(), config).unwrap();
    let mut market = r.w.svm.get_account(&r.mkt).unwrap();
    market.owner = other;
    r.w.svm.set_account(r.mkt, market).unwrap();
    r.w.core = other;
    // the made-up Core says that the market owes a million: the word of `rewardAccrued`, found by name
    let mut market = r.w.svm.get_account(&r.mkt).unwrap();
    let probe: u64 = 0x1122_3344_5566;
    let at = (0..market.data.len() - 7).step_by(8).find(|&at| {
        let mut copy = market.data.clone();
        copy[at..at + 8].copy_from_slice(&probe.to_le_bytes());
        crate::world::number(&copy, 0, "Market", "rewardAccrued") == probe
    }).unwrap();
    market.data[at..at + 8].copy_from_slice(&1_000_000_000_000u64.to_le_bytes());
    r.w.svm.set_account(r.mkt, market).unwrap();
    // the signature that the made-up Core gets owns neither the vault nor the bids
    for tokens in [r.quote, r.escrow] {
        assert_ne!(&r.w.svm.get_account(&tokens).unwrap().data[32..64], r.claim.as_ref());
        assert_eq!(&r.w.svm.get_account(&tokens).unwrap().data[32..64], r.authority.as_ref());
    }
    let collected = r.send(5);
    println!("story_e: collect {collected:?} calls made {} held {held} owed {owed}", r.w.inner.len());
    assert!(collected.is_ok());
    assert_eq!(r.w.inner.len(), 1, "the made-up Core is called");
    assert_eq!(token_amount(&r.w.svm, &r.quote), held);
    // the vault's owner is never the address that signs, also when the made-up market names it as the recipient
    let claim = r.claim;
    let authority = r.authority;
    let swapped = |ix: &mut Instruction| {
        for meta in ix.accounts.iter_mut() {
            if meta.pubkey == claim {
                meta.pubkey = authority;
            }
        }
    };
    for named in [false, true] {
        if named {
            let mut market = r.w.svm.get_account(&r.mkt).unwrap();
            let at = market.data.windows(32).position(|w| w == claim.as_ref()).unwrap();
            market.data[at..at + 32].copy_from_slice(authority.as_ref());
            r.w.svm.set_account(r.mkt, market).unwrap();
        }
        let mut wrong = r.ix(5);
        swapped(&mut wrong);
        let refused = r.w.send(wrong, &[]);
        println!("story_e: vault owner signs collect, named {named}: {refused:?} calls made {}", r.w.inner.len());
        assert!(refused.is_err());
        assert!(r.w.inner.is_empty());
    }
    let next = create_prog_acc_kp(&mut r.w.svm, &r.program, EPOCH_SIZE);
    let first = std::mem::replace(&mut r.epoch, next);
    let started = r.send(1);
    let pot = read_u64(&r.w.svm, &r.epoch.pubkey(), 48);
    println!("story_e: start {started:?} calls made {} pot {pot}", r.w.inner.len());
    assert!(r.w.inner.is_empty(), "StartEpoch calls no program");
    assert!(pot <= held - owed);
    let _second = std::mem::replace(&mut r.epoch, first);
    r.step(4);
    assert_eq!(token_amount(&r.w.svm, &r.paid), owed);
}
