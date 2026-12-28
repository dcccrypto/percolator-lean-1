//! A stopped feed after hours (#464), with the compiled programs. The adapter's average holds for a while, but the same
//! mark again does not keep the price looking new, so anybody can start to wind the market down.
use super::*;
use crate::ewma_crank_tests::publish;
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

const ADAPTER_SIZE: usize = 464;

/// The feed says $100 once and then nothing more. Ann and Bob have open positions.
#[test]
fn a_stopped_feed_does_not_keep_the_price_looking_new() {
    let mut w = World::new();
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("oracle_adapter.so")).unwrap();
    let publisher = Address::new_unique();
    let feed = create_prog_acc(&mut w.svm, &publisher, 32);
    publish(&mut w, feed, publisher, 100 * U);
    let kp = create_prog_acc_kp(&mut w.svm, &program, ADAPTER_SIZE);
    let adapter = kp.pubkey();
    let (pda, _) = Address::find_program_address(&[b"orac", adapter.as_ref()], &program);
    let terms = Terms { max_staleness: 200, ..w.terms() };
    let m = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
    w.markets.push(m);
    // op 0: no quote, a custom feed, prices at most 60 slots old and 1% uncertain; after hours, with an average that
    // takes each new price whole
    let mut data = vec![0u8, 0, 0, 0];
    data.extend_from_slice(&60u64.to_le_bytes());
    data.extend_from_slice(&100u64.to_le_bytes());
    data.extend_from_slice(&[0; 64]);
    data.push(1);
    data.extend_from_slice(&10_000u64.to_le_bytes());
    data.extend_from_slice(&0u64.to_le_bytes());
    let accounts = vec![
        AccountMeta::new(adapter, true),
        AccountMeta::new_readonly(pda, false),
        AccountMeta::new_readonly(w.core, false),
        AccountMeta::new_readonly(m, false),
        AccountMeta::new_readonly(feed, false),
    ];
    w.send(Instruction { program_id: program, accounts, data }, &[&kp]).unwrap();
    // a Record (op 2) and a crank (op 1), in one transaction
    let accounts = vec![AccountMeta::new(adapter, false), AccountMeta::new_readonly(feed, false)];
    let look = Instruction { program_id: program, accounts, data: vec![2, 0] };
    let accounts = vec![
        AccountMeta::new(adapter, false),
        AccountMeta::new(m, false),
        AccountMeta::new_readonly(pda, false),
        AccountMeta::new_readonly(w.core, false),
    ];
    let crank = [look, Instruction { program_id: program, accounts, data: vec![1] }];
    w.wait(1);
    w.send_all(&crank, &[]).unwrap();
    let (ann, bob) = (w.owner(10_000 * U), w.owner(10_000 * U));
    w.trade(m, &ann, &bob, 10 * U).unwrap();
    // 150 slots later the feed is too old, the average still holds, and the mark is there already
    w.wait(150);
    let error = w.send_all(&crank, &[]).expect_err("the same mark again");
    assert!(error.contains("Custom(300)"), "{error}");
    // 201 slots after the last price
    w.wait(51);
    let ix = w.market_ix(14, m);
    w.send(ix, &[]).unwrap();
}
