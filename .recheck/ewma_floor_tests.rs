//! EwmaOracle with a feed under $0.01. Alice is short and Bob long 100,000 coins, opened at $0.02.
use super::*;
use crate::world::*;
use crate::new_market::{market_without_price, Terms};

fn dollars(x: u64) -> f64 {
    x as f64 / U as f64
}

fn custom_feed(w: &mut World, at: Address, owner: Address, price: u64) {
    let slot = w.svm.get_sysvar::<Clock>().slot;
    let mut data = vec![0u8; 32];
    data[0..4].copy_from_slice(b"FEED");
    data[8..16].copy_from_slice(&price.to_le_bytes());
    data[16..24].copy_from_slice(&1u64.to_le_bytes());
    data[24..32].copy_from_slice(&slot.to_le_bytes());
    w.svm.set_account(at, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
}

/// Alice short and Bob long 100,000 coins at $0.02 on an EwmaOracle market. The token falls to `to`.
fn crash(to: u64, cranks: bool) -> (u64, u64, bool, bool) {
    let mut w = World::new();
    let ewo = Address::new_unique();
    w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
    let (publisher, perc) = (Address::new_unique(), w.core);
    let live = create_prog_acc(&mut w.svm, &publisher, 32);
    let kp = create_prog_acc_kp(&mut w.svm, &ewo, crate::ewma_crank_tests::EWO_SIZE);
    let cfg = kp.pubkey();
    let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
    let terms = Terms { trade_fee_bps: 10, max_move_bps: 80, funding_cfg: pack_funding_cfg(100, 500, 80, 1800), ..w.terms() };
    let m = market_without_price(&mut w.svm, &w.payer, perc, w.dex, w.mint, pda, &terms);
    w.markets.push(m);
    custom_feed(&mut w, live, publisher, 20_000);
    let init = Instruction {
        program_id: ewo,
        accounts: vec![
            AccountMeta::new(cfg, true),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(perc, false),
            AccountMeta::new_readonly(m, false),
            AccountMeta::new_readonly(live, false),
        ],
        data: crate::ewma_crank_tests::init_data(0, [300, 60, 500, 72_000, 10_000], [0; 32]),
    };
    w.send(init, &[&kp]).unwrap();
    let crank = Instruction {
        program_id: ewo,
        accounts: vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new(m, false),
            AccountMeta::new_readonly(live, false),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(perc, false),
        ],
        data: vec![1, 0],
    };
    w.wait(1);
    custom_feed(&mut w, live, publisher, 20_000);
    w.send(crank.clone(), &[]).unwrap();
    let (alice, bob) = (w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(m, &bob, &alice, 100_000 * U).unwrap();
    let mut ok = 0;
    for _ in 0..200 {
        w.wait(2);
        custom_feed(&mut w, live, publisher, to);
        if cranks {
            ok += w.send(crank.clone(), &[]).is_ok() as u32;
        }
    }
    let age = w.svm.get_sysvar::<Clock>().slot - w.of_market(m, "lastOracleSlot");
    // the loser is refreshed first, so that the gain is paid
    let _ = w.send(w.whole_portfolio_ix(vec![10], bob.pfl), &[]);
    let _ = w.send(w.whole_portfolio_ix(vec![10], alice.pfl), &[]);
    let wind = w.send(w.market_ix(START_WIND_DOWN, m), &[]).is_ok();
    let alone = w.send(w.clear_ix(m, alice.pfl), &[]).is_ok();
    eprintln!(
        "feed ${} cranks={cranks}: {ok} cranks ok, mark ${}, price age {age} slots, StartWindDown works={wind}, Alice out alone={alone}, locked ${}",
        dollars(to), dollars(w.of_market(m, "markPrice")), dollars(w.of_portfolio(alice.pfl, "totalLockedMm"))
    );
    (w.of_market(m, "markPrice"), age, wind, alone)
}

#[test]
fn ewma_mark_under_one_cent_stays_fresh() {
    // $0.0005: the mark stops at $0.01, every crank renews its age, nobody can wind down
    assert_eq!(crash(500, true), (10_000, 0, false, false));
    // control: above one cent the mark follows the feed
    assert_eq!(crash(12_000, true).0, 12_000);
    // control: without cranks the price goes stale and Alice gets out alone
    let (_, _, wound, alone) = crash(500, false);
    assert!(wound && alone);
}
