//! An EwmaOracle whose feed falls below $0.01, with the compiled programs. The mark stops at $0.01. Its price gets old
//! there, so the market can be wound down and everybody gets out alone.
use super::*;
use crate::ewma_crank_tests::{init_data, EWO_SIZE};
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

const CUSTOM: u8 = 0;
const FLOOR: u64 = 10_000;

/// The feed says `price` now, and is certain to a millionth of a dollar.
fn publish(w: &mut World, at: Address, owner: Address, price: u64) {
    crate::ewma_crank_tests::publish(w, at, owner, price);
    let mut account = w.svm.get_account(&at).unwrap();
    account.data[16..24].copy_from_slice(&1u64.to_le_bytes());
    w.svm.set_account(at, account).unwrap();
}

struct Floor {
    w: World,
    ewo: Address,
    cfg: Address,
    m: Address,
    pda: Address,
    live: Address,
    publisher: Address,
    alice: Owner,
    bob: Owner,
}

impl Floor {
    /// Alice is short and Bob long 50,000 coins, opened at $0.02.
    fn new() -> Self {
        let mut w = World::new();
        let ewo = Address::new_unique();
        w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
        let publisher = Address::new_unique();
        let live = create_prog_acc(&mut w.svm, &publisher, 32);
        publish(&mut w, live, publisher, 2 * FLOOR);
        let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
        let cfg = kp.pubkey();
        let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
        let terms = Terms {
            trade_fee_bps: 10, max_move_bps: 80, max_staleness: 200, funding_cfg: pack_funding_cfg(100, 500, 80, 1800),
            ..w.terms()
        };
        let m = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
        w.markets.push(m);
        let data = init_data(CUSTOM, [300, 60, 500, 72_000, 10_000], [0; 32]);
        let accounts = vec![
            AccountMeta::new(cfg, true),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(w.core, false),
            AccountMeta::new_readonly(m, false),
            AccountMeta::new_readonly(live, false),
        ];
        w.send(Instruction { program_id: ewo, accounts, data }, &[&kp]).unwrap();
        let (alice, bob) = (w.owner(1_000 * U), w.owner(1_000 * U));
        let mut f = Floor { w, ewo, cfg, m, pda, live, publisher, alice, bob };
        f.crank(2 * FLOOR).unwrap();
        f.w.trade(m, &f.bob, &f.alice, 50_000 * U).unwrap();
        f
    }

    /// Two slots later the feed says `price`, and somebody cranks.
    fn crank(&mut self, price: u64) -> Sent {
        self.w.wait(2);
        publish(&mut self.w, self.live, self.publisher, price);
        let accounts = vec![
            AccountMeta::new(self.cfg, false),
            AccountMeta::new(self.m, false),
            AccountMeta::new_readonly(self.live, false),
            AccountMeta::new_readonly(self.pda, false),
            AccountMeta::new_readonly(self.w.core, false),
        ];
        self.w.send(Instruction { program_id: self.ewo, accounts, data: vec![1, CUSTOM] }, &[])
    }

    fn mark(&self) -> u64 {
        self.w.of_market(self.m, "markPrice")
    }

    /// The feed says $0.0005 until the mark is at $0.01.
    fn fall(&mut self) {
        for _ in 0..200 {
            let units = self.crank(500).unwrap().0;
            if self.mark() == FLOOR {
                println!("       [ewma] a crank: {units} CU");
                return;
            }
        }
        panic!("the mark is at {}", self.mark());
    }
}

#[test]
fn below_one_cent_the_price_gets_old() {
    let mut f = Floor::new();
    f.fall();
    for _ in 0..101 {
        let error = f.crank(500).expect_err("the mark is at $0.01, and the feed below");
        assert!(error.contains("Custom(300)"), "{error}");
    }
    assert_eq!(f.mark(), FLOOR);
    // more than 200 slots without a price
    f.w.send(f.w.market_ix(START_WIND_DOWN, f.m), &[]).unwrap();
    // the loser is refreshed first, so that the gain is paid
    f.w.refresh(f.bob.pfl);
    f.w.refresh(f.alice.pfl);
    f.w.send(f.w.clear_ix(f.m, f.alice.pfl), &[]).unwrap();
    assert_eq!(f.w.of_portfolio(f.alice.pfl, "totalLockedMm"), 0, "Alice is out alone");
}

#[test]
fn the_mark_follows_the_feed_back() {
    // exactly $0.01 is taken
    let mut f = Floor::new();
    f.fall();
    f.crank(FLOOR).unwrap();
    f.crank(FLOOR - 1).expect_err("below $0.01");
    f.crank(FLOOR + 50).unwrap();
    assert_eq!(f.mark(), FLOOR + 50);
}
