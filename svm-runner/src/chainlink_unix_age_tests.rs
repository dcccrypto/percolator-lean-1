//! #488: Chainlink ages by the Unix time of its report (`u32` at entry + 8), not by its slot. One story per
//! program that reads it (PropAMM, the ratio adapter, EwmaOracle), and the limits of the age in seconds.
use super::*;
use crate::amm::*;
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

const DISC_PYTH_V2: u64 = 0xCDF47E9D6323F122;
const DISC_CHAINLINK: u64 = 0x754981804245B360;
const ADAPTER_SIZE: usize = 464;
const EWO_SIZE: usize = 264;

const FEED_PYTH_V2: u8 = 1;
const FEED_CHAINLINK: u8 = 2;

// Mainnet, 6 February 2024 (getBlockTime). The restart was at slot 246464040 (`LastRestartSlot`); blocks 041 and
// 042 still showed the time before the halt. So the last slot with the old time, and the first with the new one:
const OLD_CLOCK_SLOT: u64 = 246_464_042;
const OLD_CLOCK_UNIX: i64 = 1_707_213_181;
const NEW_CLOCK_SLOT: u64 = 246_464_043;
const NEW_CLOCK_UNIX: i64 = 1_707_231_076; // +17,895 s, +1 slot

fn set_clock(svm: &mut LiteSVM, slot: u64, unix_timestamp: i64) {
    let mut clock: Clock = svm.get_sysvar();
    clock.slot = slot;
    clock.unix_timestamp = unix_timestamp;
    svm.set_sysvar(&clock);
    svm.expire_blockhash();
}

fn make_pyth(feed_id: [u8; 32], price_e6: i64, conf_e6: u64, publish_time: i64, posted_slot: u64) -> Vec<u8> {
    let mut d = vec![0u8; 133];
    d[0..8].copy_from_slice(&DISC_PYTH_V2.to_le_bytes());
    d[40] = 1;
    d[41..73].copy_from_slice(&feed_id);
    d[73..81].copy_from_slice(&price_e6.to_le_bytes());
    d[81..89].copy_from_slice(&conf_e6.to_le_bytes());
    d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    d[93..101].copy_from_slice(&publish_time.to_le_bytes());
    d[125..133].copy_from_slice(&posted_slot.to_le_bytes());
    d
}

/// Chainlink store `Transmissions`, 8 decimals, a ring of one: `Transmission { slot: u64 @ 0, timestamp: u32 @ 8,
/// _padding0: u32 @ 12, answer: i128 @ 16 }` at byte 200. The live SOL/USD feed has this shape.
fn make_chainlink(price_e6: u64, entry_slot: u64, entry_unix: u32, round: u32) -> Vec<u8> {
    let mut d = vec![0u8; 248];
    d[0..8].copy_from_slice(&DISC_CHAINLINK.to_le_bytes());
    d[8] = 2;
    d[138] = 8;
    d[143..147].copy_from_slice(&round.to_le_bytes());
    d[148..152].copy_from_slice(&1u32.to_le_bytes());
    d[152..156].copy_from_slice(&1u32.to_le_bytes());
    d[200..208].copy_from_slice(&entry_slot.to_le_bytes());
    d[208..212].copy_from_slice(&entry_unix.to_le_bytes());
    let answer_i128: i128 = (price_e6 as i128) * 100;
    d[216..232].copy_from_slice(&answer_i128.to_le_bytes());
    d
}

fn ix_init_adapter(
    adapter_prog: Address, adapter: Address, orac_auth: Address, core: Address, mkt: Address,
    feed: Address, quote_feed: Option<Address>, feed_type: u8, quote_feed_type: u8,
    max_feed_age: u64, max_conf_bps: u64, feed_id: [u8; 32], quote_feed_id: [u8; 32],
) -> Instruction {
    let has_quote = quote_feed.is_some();
    let mut data = vec![0u8; 101];
    data[0] = 0;
    data[1] = has_quote as u8;
    data[2] = feed_type;
    data[3] = if has_quote { quote_feed_type } else { 0 };
    data[4..12].copy_from_slice(&max_feed_age.to_le_bytes());
    data[12..20].copy_from_slice(&max_conf_bps.to_le_bytes());
    data[20..52].copy_from_slice(&feed_id);
    data[52..84].copy_from_slice(&quote_feed_id);
    let mut accounts = vec![
        AccountMeta::new(adapter, true),
        AccountMeta::new_readonly(orac_auth, false),
        AccountMeta::new_readonly(core, false),
        AccountMeta::new_readonly(mkt, false),
        AccountMeta::new_readonly(feed, false),
    ];
    if let Some(qf) = quote_feed {
        accounts.push(AccountMeta::new_readonly(qf, false));
    }
    Instruction { program_id: adapter_prog, accounts, data }
}

fn ix_adapter_record(adapter_prog: Address, adapter: Address, feed: Address, format: u8, is_quote: bool) -> Instruction {
    Instruction {
        program_id: adapter_prog,
        accounts: vec![AccountMeta::new(adapter, false), AccountMeta::new_readonly(feed, false)],
        data: vec![2, format + if is_quote { 4 } else { 0 }],
    }
}

fn ix_adapter_crank(adapter_prog: Address, adapter: Address, mkt: Address, orac_auth: Address, core: Address) -> Instruction {
    Instruction {
        program_id: adapter_prog,
        accounts: vec![
            AccountMeta::new_readonly(adapter, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(orac_auth, false),
            AccountMeta::new_readonly(core, false),
        ],
        data: vec![1],
    }
}

/// Helper: single-feed Chainlink OracleAdapter + PropAMM setup at `OLD_CLOCK_SLOT`/`OLD_CLOCK_UNIX`.
struct ChainlinkRig {
    w: World,
    adp_prog: Address,
    adp: Address,
    orac_auth: Address,
    mkt: Address,
    feed: Address,
    feed_owner: Address,
    amm: Amm,
    bob: Owner,
}

fn setup_chainlink_propamm(adapter_max_age: u64, propamm_max_age: u64) -> ChainlinkRig {
    let mut w = World::new();
    let adp_prog = Address::new_unique();
    let amm_prog = Address::new_unique();
    w.svm.add_program(adp_prog, &elf("oracle_adapter.so")).unwrap();
    w.svm.add_program(amm_prog, &elf("propamm.so")).unwrap();
    let feed_owner = Address::new_unique();
    set_clock(&mut w.svm, OLD_CLOCK_SLOT - 1, OLD_CLOCK_UNIX);

    let feed = create_prog_acc(&mut w.svm, &feed_owner, 248);
    set_record(&mut w, feed, feed_owner, make_chainlink(100 * U, OLD_CLOCK_SLOT - 1, OLD_CLOCK_UNIX as u32, 1));

    let adp_kp = create_prog_acc_kp(&mut w.svm, &adp_prog, ADAPTER_SIZE);
    let adp = adp_kp.pubkey();
    let (orac_auth, _) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
    let terms = Terms { max_staleness: 50, ..w.terms() };
    let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, orac_auth, &terms);
    w.markets.push(mkt);

    w.send(
        ix_init_adapter(adp_prog, adp, orac_auth, w.core, mkt, feed, None,
            FEED_CHAINLINK, 0, adapter_max_age, 100, [0; 32], [0; 32]),
        &[&adp_kp],
    ).unwrap();

    set_clock(&mut w.svm, OLD_CLOCK_SLOT, OLD_CLOCK_UNIX);
    set_record(&mut w, feed, feed_owner, make_chainlink(100 * U, OLD_CLOCK_SLOT, OLD_CLOCK_UNIX as u32, 2));
    w.send_all(&[
        ix_adapter_record(adp_prog, adp, feed, FEED_CHAINLINK, false),
        ix_adapter_crank(adp_prog, adp, mkt, orac_auth, w.core),
    ], &[]).unwrap();

    let alice = w.owner(5_000 * U);
    let ctx_kp = create_prog_acc_kp(&mut w.svm, &amm_prog, PROP_AMM_SIZE);
    let mid = w.of_market(mkt, "marketId");
    w.send(
        ix_init_prop_amm(amm_prog, ctx_kp.pubkey(), alice.kp.pubkey(), 0, 5, 0, 100 * U,
            &[mid], adp_prog, &[adp], propamm_max_age, 200),
        &[&alice.kp, &ctx_kp],
    ).unwrap();
    let amm = Amm { program: amm_prog, context: ctx_kp.pubkey(), owner: alice };
    w.send(ix_set_portfolio_matcher(w.core, amm.owner.pfl, amm.owner.kp.pubkey(), Some(amm.context)),
        &[&amm.owner.kp]).unwrap();
    w.send(note_ix(&amm, adp, 0), &[]).unwrap();

    let bob = w.owner(5_000 * U);
    ChainlinkRig { w, adp_prog, adp, orac_auth, mkt, feed, feed_owner, amm, bob }
}

/// Helper: Chainlink EwmaOracle setup at `OLD_CLOCK_SLOT`/`OLD_CLOCK_UNIX` with an open position.
struct EwmaChainlinkRig {
    w: World,
    ewo: Address,
    cfg: Address,
    pda: Address,
    mkt: Address,
    cl: Address,
    publisher: Address,
}

impl EwmaChainlinkRig {
    fn crank_ix(&self) -> Instruction {
        Instruction {
            program_id: self.ewo,
            accounts: vec![
                AccountMeta::new(self.cfg, false),
                AccountMeta::new(self.mkt, false),
                AccountMeta::new_readonly(self.cl, false),
                AccountMeta::new_readonly(self.pda, false),
                AccountMeta::new_readonly(self.w.core, false),
            ],
            data: vec![1, FEED_CHAINLINK],
        }
    }
}

fn setup_ewma_chainlink(max_age: u64) -> EwmaChainlinkRig {
    let mut w = World::new();
    let ewo = Address::new_unique();
    w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
    let publisher = Address::new_unique();
    set_clock(&mut w.svm, OLD_CLOCK_SLOT - 1, OLD_CLOCK_UNIX);
    let cl = create_prog_acc(&mut w.svm, &publisher, 248);
    set_record(&mut w, cl, publisher, make_chainlink(100 * U, OLD_CLOCK_SLOT - 1, OLD_CLOCK_UNIX as u32, 1));
    let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
    let cfg = kp.pubkey();
    let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
    let funding_cfg = pack_funding_cfg(100, 500, 80, 1800);
    let terms = Terms { trade_fee_bps: 10, max_move_bps: 80, funding_cfg, max_staleness: 50, ..w.terms() };
    let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
    w.markets.push(mkt);
    let mut init_d = vec![0, FEED_CHAINLINK];
    for n in [300u64, max_age, 500, 72_000, 10_000] { init_d.extend(n.to_le_bytes()); }
    init_d.extend([0u8; 32]);
    w.send(Instruction {
        program_id: ewo,
        accounts: vec![
            AccountMeta::new(cfg, true), AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(w.core, false), AccountMeta::new_readonly(mkt, false),
            AccountMeta::new_readonly(cl, false),
        ],
        data: init_d,
    }, &[&kp]).unwrap();
    let mut rig = EwmaChainlinkRig { w, ewo, cfg, pda, mkt, cl, publisher };
    set_clock(&mut rig.w.svm, OLD_CLOCK_SLOT, OLD_CLOCK_UNIX);
    set_record(&mut rig.w, cl, publisher, make_chainlink(100 * U, OLD_CLOCK_SLOT, OLD_CLOCK_UNIX as u32, 2));
    rig.w.send(rig.crank_ix(), &[]).unwrap();
    let (ann, bob) = (rig.w.owner(5_000 * U), rig.w.owner(5_000 * U));
    rig.w.trade(mkt, &ann, &bob, 10 * U).unwrap();
    rig
}

/// Alice's PropAMM allows a price of one second. The clock jumps five hours in one slot.
#[test]
fn chainlink_halt_propamm_refuses_the_old_price() {
    let mut rig = setup_chainlink_propamm(60, 1);
    // while the clock still shows the old time, no age can tell: the fill passes, before and after this change
    set_clock(&mut rig.w.svm, OLD_CLOCK_SLOT, OLD_CLOCK_UNIX + 1);
    rig.w.send(fill_ix(&rig.w, &rig.amm, &rig.bob, &[buy(rig.mkt, 1 * U)]), &[&rig.bob.kp]).unwrap();

    set_clock(&mut rig.w.svm, NEW_CLOCK_SLOT, NEW_CLOCK_UNIX);
    let err = rig.w.send(fill_ix(&rig.w, &rig.amm, &rig.bob, &[buy(rig.mkt, 100 * U)]), &[&rig.bob.kp])
        .expect_err("the price from before the halt must not fill");
    assert!(err.contains("Custom(106)"), "expected PErr.oracleStale (106): {err}");
    let err = rig.w.send(note_ix(&rig.amm, rig.adp, 0), &[]).expect_err("nor be noted again");
    assert!(err.contains("Custom(106)"), "expected PErr.oracleStale (106): {err}");

    // the next report trades at once
    set_record(&mut rig.w, rig.feed, rig.feed_owner,
        make_chainlink(101 * U, NEW_CLOCK_SLOT, NEW_CLOCK_UNIX as u32, 3));
    rig.w.send_all(&[
        ix_adapter_record(rig.adp_prog, rig.adp, rig.feed, FEED_CHAINLINK, false),
        note_ix(&rig.amm, rig.adp, 0),
        fill_ix(&rig.w, &rig.amm, &rig.bob, &[buy(rig.mkt, 10 * U)]),
    ], &[&rig.bob.kp]).unwrap();
    let exec_price = u64::from_le_bytes(rig.w.data(rig.amm.context)[16..24].try_into().unwrap());
    assert!(exec_price >= 101 * U, "the quote must be from $101, got {exec_price}");
}

/// A ratio market ETH/SOL, ETH from Pyth and SOL from Chainlink. ETH has moved during the halt; SOL has not posted yet.
#[test]
fn chainlink_halt_ratio_adapter_refuses_the_old_price() {
    let eth_fid = [0xAA; 32];
    let mut w = World::new();
    let adp_prog = Address::new_unique();
    w.svm.add_program(adp_prog, &elf("oracle_adapter.so")).unwrap();
    let feed_owner = Address::new_unique();
    set_clock(&mut w.svm, OLD_CLOCK_SLOT - 1, OLD_CLOCK_UNIX);
    let base_feed = create_prog_acc(&mut w.svm, &feed_owner, 133);
    let quote_feed = create_prog_acc(&mut w.svm, &feed_owner, 248);
    set_record(&mut w, base_feed, feed_owner,
        make_pyth(eth_fid, 3_000 * U as i64, 0, OLD_CLOCK_UNIX, OLD_CLOCK_SLOT - 1));
    set_record(&mut w, quote_feed, feed_owner,
        make_chainlink(100 * U, OLD_CLOCK_SLOT - 1, OLD_CLOCK_UNIX as u32, 1));

    let adp_kp = create_prog_acc_kp(&mut w.svm, &adp_prog, ADAPTER_SIZE);
    let adp = adp_kp.pubkey();
    let (orac_auth, _) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
    let terms = Terms { im_bps: 1000, mm_bps: 600, liq_fee_bps: 50, max_move_bps: 100, max_staleness: 200, ..w.terms() };
    let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, orac_auth, &terms);
    w.markets.push(mkt);
    w.send(
        ix_init_adapter(adp_prog, adp, orac_auth, w.core, mkt, base_feed, Some(quote_feed),
            FEED_PYTH_V2, FEED_CHAINLINK, 60, 100, eth_fid, [0; 32]),
        &[&adp_kp],
    ).unwrap();

    set_clock(&mut w.svm, OLD_CLOCK_SLOT, OLD_CLOCK_UNIX);
    set_record(&mut w, base_feed, feed_owner,
        make_pyth(eth_fid, 3_000 * U as i64, 0, OLD_CLOCK_UNIX, OLD_CLOCK_SLOT));
    set_record(&mut w, quote_feed, feed_owner,
        make_chainlink(100 * U, OLD_CLOCK_SLOT, OLD_CLOCK_UNIX as u32, 2));
    w.send_all(&[
        ix_adapter_record(adp_prog, adp, base_feed, FEED_PYTH_V2, false),
        ix_adapter_record(adp_prog, adp, quote_feed, FEED_CHAINLINK, true),
        ix_adapter_crank(adp_prog, adp, mkt, orac_auth, w.core),
    ], &[]).unwrap();

    let alice = w.owner(350 * U);
    let bob = w.owner(3_000 * U);
    w.trade(mkt, &alice, &bob, 100 * U).unwrap();

    set_clock(&mut w.svm, NEW_CLOCK_SLOT, NEW_CLOCK_UNIX);
    set_record(&mut w, base_feed, feed_owner,
        make_pyth(eth_fid, 2_400 * U as i64, 0, NEW_CLOCK_UNIX, NEW_CLOCK_SLOT));
    let err = w.send_all(&[
        ix_adapter_record(adp_prog, adp, base_feed, FEED_PYTH_V2, false),
        ix_adapter_record(adp_prog, adp, quote_feed, FEED_CHAINLINK, true),
        ix_adapter_crank(adp_prog, adp, mkt, orac_auth, w.core),
    ], &[]).expect_err("new ETH over old SOL must not be cranked");
    assert!(err.contains("Custom(300)"), "expected OErr.feedStale (300): {err}");
    assert_eq!(w.of_market(mkt, "markPrice"), 30 * U);
    assert_eq!(w.units(&alice, mkt), 100 * U);
}

#[test]
fn chainlink_halt_ewma_refuses_the_old_price() {
    let mut ewo = setup_ewma_chainlink(60);
    set_clock(&mut ewo.w.svm, NEW_CLOCK_SLOT, NEW_CLOCK_UNIX);
    let err = ewo.w.send(ewo.crank_ix(), &[]).expect_err("a price five hours old must not be cranked");
    assert!(err.contains("Custom(300)"), "expected OErr.feedStale (300): {err}");
    assert_eq!(ewo.w.of_market(ewo.mkt, "lastOracleSlot"), OLD_CLOCK_SLOT);
}

/// `maxFeedAge = 60` is 60 seconds, a report may be 30 seconds ahead of the clock, and it must be posted by now.
/// The refusals are all in one slot, so that a count of slots cannot give these answers.
#[test]
fn chainlink_age_is_in_seconds() {
    let mut rig = setup_chainlink_propamm(60, 60);
    set_clock(&mut rig.w.svm, NEW_CLOCK_SLOT, NEW_CLOCK_UNIX);
    let mut round = 2;
    let mut crank = |rig: &mut ChainlinkRig, slot: u64, unix: i64| {
        round += 1;
        set_record(&mut rig.w, rig.feed, rig.feed_owner, make_chainlink(101 * U, slot, unix as u32, round));
        rig.w.send_all(&[
            ix_adapter_record(rig.adp_prog, rig.adp, rig.feed, FEED_CHAINLINK, false),
            ix_adapter_crank(rig.adp_prog, rig.adp, rig.mkt, rig.orac_auth, rig.w.core),
        ], &[])
    };
    crank(&mut rig, NEW_CLOCK_SLOT, NEW_CLOCK_UNIX - 61).expect_err("61 s old");
    crank(&mut rig, NEW_CLOCK_SLOT, NEW_CLOCK_UNIX + 31).expect_err("31 s ahead");
    crank(&mut rig, NEW_CLOCK_SLOT + 1, NEW_CLOCK_UNIX).expect_err("posted in a later slot");
    crank(&mut rig, NEW_CLOCK_SLOT, NEW_CLOCK_UNIX + 30).expect("30 s ahead");
    // Core takes one price a slot
    set_clock(&mut rig.w.svm, NEW_CLOCK_SLOT + 1, NEW_CLOCK_UNIX);
    crank(&mut rig, NEW_CLOCK_SLOT + 1, NEW_CLOCK_UNIX - 60).expect("60 s old");
}
