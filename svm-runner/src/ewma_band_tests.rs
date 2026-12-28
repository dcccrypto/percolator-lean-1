//! The band of the EwmaOracle after outages (#449), with the compiled programs. The last good price goes only as far
//! as it must to lie between the mark and a good feed, so a feed that says $100 keeps the band around $100.
use super::*;
use crate::ewma_crank_tests::{init_data, publish, EWO_SIZE};
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

const CUSTOM: u8 = 0;
/// $100 plus and minus the widest band that these margins allow, 476 basis points.
const UPPER: u64 = 104_760_000;

/// One market whose prices come from an EwmaOracle, with a Custom feed that said $100. Ann and Bob trade with
/// each other above or below the mark while the feed is down.
struct Outages {
    w: World,
    ewo: Address,
    cfg: Address,
    m: Address,
    pda: Address,
    live: Address,
    publisher: Address,
    ann: Owner,
    bob: Owner,
    turn: bool,
}

impl Outages {
    /// The mark's horizon is 10 slots and the trading fee 0.2%.
    fn new() -> Self {
        Self::with(10, 20)
    }

    fn with(horizon: u64, trade_fee_bps: u64) -> Self {
        let mut w = World::new();
        let ewo = Address::new_unique();
        w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
        let publisher = Address::new_unique();
        let live = create_prog_acc(&mut w.svm, &publisher, 32);
        publish(&mut w, live, publisher, 100 * U);
        let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
        let cfg = kp.pubkey();
        let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
        // at most 5 basis points a step and per 8 hours, a premium that lasts 10 slots, a fee of 0.2%
        let terms = Terms {
            trade_fee_bps, max_move_bps: 5, max_staleness: 200, funding_cfg: pack_funding_cfg(0, 0, 5, 10),
            ..w.terms()
        };
        let m = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
        w.markets.push(m);
        // band, feed age, feed confidence, horizon, slots of drift
        let data = init_data(CUSTOM, [476, 60, 500, horizon, 10_000], [0; 32]);
        let accounts = vec![
            AccountMeta::new(cfg, true),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(w.core, false),
            AccountMeta::new_readonly(m, false),
            AccountMeta::new_readonly(live, false),
        ];
        w.send(Instruction { program_id: ewo, accounts, data }, &[&kp]).unwrap();
        let (ann, bob) = (w.owner(100_000 * U), w.owner(100_000 * U));
        let mut o = Outages { w, ewo, cfg, m, pda, live, publisher, ann, bob, turn: false };
        o.w.wait(1);
        o.crank().unwrap();
        o.w.trade(o.m, &o.ann, &o.bob, 40 * U).unwrap();
        o
    }

    fn crank(&mut self) -> Sent {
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

    fn last_good(&self) -> u64 {
        u64::from_le_bytes(self.w.data(self.cfg)[216..224].try_into().unwrap())
    }

    /// The feed gets old. People trade at `percent` of the mark and somebody cranks, until no crank moves the mark.
    fn outage(&mut self, percent: u64) {
        self.w.wait(61);
        // a crank moves by what is owed, about half of the premium for each of these rounds
        for _ in 0..400 {
            self.w.wait(10);
            // the premium has faded: eight trades, each a quarter of the way, bring it most of the way back
            for _ in 0..8 {
                self.turn = !self.turn;
                let price = self.mark() * percent / 100;
                let (buyer, seller) = if self.turn { (&self.ann, &self.bob) } else { (&self.bob, &self.ann) };
                let ix = self.w.trade_ix(self.m, buyer, seller, 40 * U, price);
                self.w.send(ix, &[&buyer.kp, &seller.kp]).unwrap();
            }
            // one slot later: a premium that was set in this slot owes nothing yet
            self.w.wait(1);
            if self.crank().is_err() {
                return;
            }
        }
        panic!("the mark does not stop: {}", self.mark());
    }

    /// The feed says `price` once, and a keeper cranks in every slot while that publication counts.
    fn feed_once(&mut self, price: u64) {
        publish(&mut self.w, self.live, self.publisher, price);
        for _ in 0..60 {
            self.w.wait(1);
            self.crank().unwrap();
        }
    }
}

/// The story of #449: Ann has $1,000 of margin and is short 100 contracts at $100. After each of four outages the mark
/// stands at $104.76, not higher, and nobody can take her position.
#[test]
fn a_flat_feed_keeps_the_band() {
    let mut o = Outages::new();
    let (alice, carl) = (o.w.owner(1_020 * U), o.w.owner(100_000 * U));
    let rich = o.w.owner(100_000 * U);
    o.w.trade(o.m, &rich, &alice, 100 * U).unwrap();
    for round in 1..=4 {
        o.outage(101);
        assert_eq!((o.mark(), o.last_good()), (UPPER, 100 * U), "round {round}");
        // settle first: a short has earned funding from the premium
        o.w.refresh(alice.pfl);
        let ix = o.w.takeover_ix(o.m, alice.pfl, &carl, u64::MAX);
        let error = o.w.send(ix, &[&carl.kp]).expect_err("she has her maintenance margin");
        assert!(error.contains("Custom(116)"), "round {round}: {error}");
        o.feed_once(100 * U);
        assert!(o.mark() > 103 * U, "the mark has not arrived: {}", o.mark());
        assert_eq!(o.last_good(), 100 * U, "round {round}");
    }
    assert_eq!(o.w.units(&alice, o.m), 100 * U);
}

/// A real move takes the band along, also when the mark had drifted past the old price.
#[test]
fn a_real_move_moves_the_band() {
    let mut o = Outages::new();
    o.outage(101);
    o.feed_once(105 * U);
    assert_eq!((o.mark(), o.last_good()), (105 * U, 105 * U));
    o.outage(99);
    assert_eq!((o.mark(), o.last_good()), (100_002_000, 105 * U));
}

/// One publication far away moves the last good price no further than the mark, as before (#432).
#[test]
fn one_spike() {
    let mut o = Outages::new();
    publish(&mut o.w, o.live, o.publisher, 150 * U);
    o.w.wait(1);
    o.crank().unwrap();
    assert_eq!((o.mark(), o.last_good()), (100_020_000, 100_020_000));
    publish(&mut o.w, o.live, o.publisher, 100 * U);
    o.w.wait(1);
    o.crank().unwrap();
    assert_eq!((o.mark(), o.last_good()), (100 * U, 100 * U));
}

/// The story of #455: the last price is 62 slots old when somebody trades 1% above the mark. The crank one slot later
/// moves the mark by that one slot of the premium, not by as many slots as the price is old. Core charges it as funding
/// in the same update, so what stays owed is less than one index unit's worth.
#[test]
fn slots_before_the_trade_do_not_move_the_mark() {
    let mut o = Outages::new();
    o.w.wait(61);
    let price = o.mark() * 101 / 100;
    let ix = o.w.trade_ix(o.m, &o.ann, &o.bob, 40 * U, price);
    o.w.send(ix, &[&o.ann.kp, &o.bob.kp]).unwrap();
    o.w.wait(1);
    o.crank().unwrap();
    // a quarter of the largest premium of 5 basis points, for one slot, over a horizon of 10
    assert_eq!(o.mark(), 100_001_249);
    let owed = o.w.of_market(o.m, "fundingOwed") as i64 - (1i64 << 62);
    assert!((0..72_000).contains(&owed), "still owed: {owed}");
}

/// Core charges funding in whole index units, and less than one unit of it stays owed. That rest does not move the
/// mark: it never goes away, so a mark that moved by it would walk to the edge of the band without any funding.
/// A horizon of 1 slot and a mark of $101 show it.
#[test]
fn what_core_cannot_charge_does_not_move_the_mark() {
    // a horizon of 1 slot needs a fee of 2%
    let mut o = Outages::with(1, 200);
    o.feed_once(101 * U);
    assert_eq!(o.mark(), 101 * U);
    o.w.wait(61);
    let price = o.mark() * 101 / 100;
    let ix = o.w.trade_ix(o.m, &o.ann, &o.bob, 40 * U, price);
    o.w.send(ix, &[&o.ann.kp, &o.bob.kp]).unwrap();
    // the premium fades within 10 slots; after that only the rest is owed
    for _ in 0..20 {
        o.w.wait(1);
        let _ = o.crank();
    }
    let stopped = o.mark();
    assert!(stopped > 101 * U, "the premium has moved the mark: {stopped}");
    for _ in 0..40 {
        o.w.wait(1);
        assert!(o.crank().is_err(), "moved again, from {stopped} to {}", o.mark());
    }
    assert_eq!(o.mark(), stopped);
}
