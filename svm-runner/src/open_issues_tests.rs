//! Open issues, each shown on the certified files. A test passes while its issue is still true.
use super::*;
use crate::amm::*;
use crate::incentives_kit::*;
use crate::new_market::*;
use crate::world::*;

/// #481: the buffer pays Ann's debt and has money left. One more long, of one atom, and the market ends all the same.
#[test]
fn issue_481_one_atom_ends_the_market() {
    for (atoms, status) in [(0, ACTIVE), (1, WINDING_DOWN)] {
        let mut w = World::new();
        let btc = w.market();
        w.donate(DEPOSIT_BUFFER, btc, 50 * U);
        w.prices(&[(btc, 130 * U)]);
        let (ann, bob, dan) = (w.owner(52 * U), w.owner(1_000 * U), w.owner(100 * U));
        w.trade(btc, &ann, &bob, 4 * U).unwrap();
        if atoms > 0 {
            w.trade(btc, &dan, &bob, atoms).unwrap();
        }
        w.prices_without_keeper(&[(btc, 112 * U)]);
        w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
        println!("481: {atoms} atoms, status {}, buffer {}", w.of_market(btc, "status"), w.of_market(btc, "buffer"));
        assert_eq!(w.of_market(btc, "status"), status);
        assert!(w.of_market(btc, "buffer") >= 29 * U);
    }
}

/// #483: on a side that was cut, one atom opened and cleared again leaves a contract behind. Bob did nothing, the
/// price did not move, and his position and its margin grow.
#[test]
fn issue_483_a_cut_side_grows() {
    let mut w = World::new();
    let btc = w.market();
    w.donate(DEPOSIT_BUFFER, btc, 50 * U);
    let (ann, bob, cat) = (w.owner(40 * U), w.owner(500 * U), w.owner(300 * U));
    let eve = w.owner(10 * U);
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.trade(btc, &cat, &bob, 6 * U).unwrap();
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    w.keeper();
    let see = |w: &World| ["status", "oiShort", "rawBasisShort"].map(|f| w.of_market(btc, f));
    let (before, margin) = (see(&w), w.of_portfolio(bob.pfl, "totalLockedMm"));
    for _ in 0..100 {
        w.trade(btc, &cat, &eve, 1).unwrap();
        w.send(w.clear_ix(btc, eve.pfl), &[]).unwrap();
    }
    w.keeper();
    let (after, later) = (see(&w), w.of_portfolio(bob.pfl, "totalLockedMm"));
    println!("483: before {before:?} margin {margin}, after {after:?} margin {later}");
    assert_eq!((after[0], after[1], after[2]), (ACTIVE, before[1] + 100, before[2]));
    assert!(later > margin);
}

/// #461: in an empty market sixteen trades of one atom bring the funding premium almost to its cap, for a few atoms of
/// fees. The next real position pays that funding.
#[test]
fn issue_461_sixteen_atoms_move_the_premium() {
    let mut w = World::new();
    let btc = w.market_with(&Terms { funding_cfg: 100 << 32, trade_fee_bps: 10, max_staleness: 100_000, ..w.terms() });
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    for _ in 0..16 {
        w.send(w.trade_ix(btc, &ann, &bob, 1, 104 * U), &[&ann.kp, &bob.kp]).unwrap();
    }
    let zero = 1u64 << 62; // how the market stores a premium of 0
    let premium = w.of_market(btc, "premiumEwma") - zero;
    let small = w.market_with(&Terms { funding_cfg: 100 << 32, trade_fee_bps: 10, max_staleness: 100_000, ..w.terms() });
    let (cat, dan) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(small, &cat, &dan, U).unwrap();
    for _ in 0..16 {
        w.send(w.trade_ix(small, &ann, &bob, 1, 104 * U), &[&ann.kp, &bob.kp]).unwrap();
    }
    let control = w.of_market(small, "premiumEwma") - zero;
    println!("461: premium {premium}, fees {}, the same beside one coin {control}", w.of_market(btc, "rewardAccrued"));
    assert!(w.of_market(btc, "rewardAccrued") <= 64);
    // the cap is the largest step, 0.75%, in parts of 10^12
    assert!(premium > 6_900_000_000 && control < premium / 100, "{premium} {control}");
}

/// #462: a market whose rent goes to itself can be created, ends, and can never be closed.
#[test]
fn issue_462_a_market_that_cannot_be_closed() {
    let mut w = World::new();
    let key = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
    let mkt = key.pubkey();
    let create = ix_new_market(w.core, w.dex, mkt, w.mint, w.admin.pubkey(), &Terms { rent_to: mkt, ..w.terms() });
    w.send(create, &[&key]).unwrap();
    w.wait(MAX_STALENESS + 1);
    for op in [START_WIND_DOWN, RESOLVE] {
        w.send(w.market_ix(op, mkt), &[]).unwrap();
    }
    for to in [mkt, w.admin.pubkey()] {
        println!("462: {:?}", w.send(w.close_market_ix(mkt, to), &[]).expect_err("closed"));
    }
}

/// #479: a stop at $95 of which one atom was filled is a market order for good. Back at $100 the book sells the rest
/// at $98; the same order without that atom sells nothing.
#[test]
fn issue_479_one_atom_fires_a_stop() {
    for touched in [false, true] {
        let mut w = World::new();
        let btc = w.market();
        let program = Address::new_unique();
        w.svm.add_program(program, &elf("limit_book.so")).unwrap();
        let lena = limit_book(&mut w, program, 1_000 * U);
        let (cat, sam) = (w.owner(1_000 * U), w.owner(1_000 * U));
        w.trade(btc, &lena.owner, &cat, 10 * U).unwrap();
        let mut data = vec![1, 0, 1, 0, 0, 0xFF]; // a stop, sells
        for word in [w.of_market(btc, "marketId"), 0, 95 * U, 10 * U, 0, 200] {
            data.extend(word.to_le_bytes());
        }
        let owner = lena.owner.kp.pubkey();
        let accounts = vec![AccountMeta::new(lena.context, false), AccountMeta::new_readonly(owner, true)];
        w.send(Instruction { program_id: program, accounts, data }, &[&lena.owner.kp]).unwrap();
        w.prices(&[(btc, 95 * U)]);
        if touched {
            fill(&mut w, &lena, &sam, &[buy(btc, 1)]).unwrap();
        }
        w.prices(&[(btc, 100 * U)]);
        let before = w.money(&lena.owner);
        let sold = fill(&mut w, &lena, &sam, &[buy(btc, 9 * U)]);
        w.keeper();
        println!("479: touched {touched}, sold {}, lost {}", sold.is_ok(), before - w.money(&lena.owner));
        assert_eq!(sold.is_ok(), touched, "{sold:?}");
        assert_eq!(before - w.money(&lena.owner), if touched { 18 * U } else { 0 });
    }
}

/// #459: ten shares stood through the whole epoch. Who asks for them back before she submits has a score of 0.
#[test]
fn issue_459_a_request_takes_the_past_score() {
    for (queued, score) in [(0, 10), (10, 0)] {
        let mut svm = mainnet_svm();
        let (payer, owner) = (Keypair::new(), Keypair::new());
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        svm.airdrop(&owner.pubkey(), 1_000_000_000).unwrap();
        let inc = Keypair::new().pubkey();
        svm.add_program(inc, &elf("incentives_module.so")).unwrap();
        set_slot(&mut svm, 100);
        let cfg = create_prog_acc_kp(&mut svm, &inc, CFG_SIZE);
        let key = cfg.pubkey();
        let first =
            First { key: Keypair::new().pubkey(), kind: 0, program: Keypair::new().pubkey(), weight: 10_000 };
        let mint = Keypair::new().pubkey();
        svm.set_account(mint, Account {
            lamports: SPL_TOKEN_RENT_MIN, data: make_spl_mint(6, 0, &mint_auth(inc, key)),
            owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0,
        }).unwrap();
        let schedule =
            Schedule { init_mint: 1_000, ramp: 0, terminal: 1_000, epoch_len: 100, delay: 2, max_targets: 1 };
        init_with_targets(&mut svm, inc, &payer, &cfg, mint, &schedule, Address::default(), Address::default(),
            &[first]);
        let target = target_of(inc, key, first.key);
        let pool = pool_of(inc, target, 0);
        send_ok(&mut svm, ix_open_pool(inc, key, target, payer.pubkey(), 0), &payer, &[&payer]);
        let receipt = Keypair::new().pubkey();
        set_vault_receipt(&mut svm, receipt, first.program, first.key, owner.pubkey(), 10, 0, 100);
        let chk = checkpoint_of(inc, key, receipt);
        send_ok(&mut svm, ix_open_checkpoint(inc, key, target, receipt, owner.pubkey()), &payer, &[&payer, &owner]);
        set_slot(&mut svm, 210); // the epoch is over
        let mut account = svm.get_account(&receipt).unwrap();
        account.data[88..96].copy_from_slice(&u64::to_le_bytes(queued)); // what a request writes
        svm.set_account(receipt, account).unwrap();
        send_ok(&mut svm, ix_submit(inc, key, target, pool, chk, receipt, owner.pubkey(), true), &payer,
            &[&payer, &owner]);
        println!("459: {queued} queued after the epoch, score {}", read_u64(&svm, &chk, 152));
        assert_eq!(read_u64(&svm, &chk, 152), score);
    }
}
