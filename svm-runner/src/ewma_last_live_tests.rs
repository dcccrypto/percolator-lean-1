//! EwmaOracle: the last good price follows the mark, so a flat live price that comes back after the mark drifted
//! moves the band of the next outage. A trader with full initial margin at $100 is then taken over, while the feed
//! never printed anything but $100.
//! Settings: margins 10% / 5%, the widest band Init takes (4.76%), 5 bps per update, a publication counts for 60 slots.
use super::*;
use crate::ewma_crank_tests::{init_data, EWO_SIZE};
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

const LAST_LIVE: usize = 216; // `lastLivePrice` in the oracle's record
const AGE: u64 = 60;

fn feed_bytes(price: u64, slot: u64) -> Vec<u8> {
    let mut d = vec![0u8; 32];
    d[0..4].copy_from_slice(b"FEED");
    d[8..16].copy_from_slice(&price.to_le_bytes());
    d[24..32].copy_from_slice(&slot.to_le_bytes());
    d
}

struct Ew {
    w: World,
    ewo: Address,
    cfg: Address,
    pda: Address,
    mkt: Address,
    feed: Address,
    publisher: Address,
    alice: Owner,
    carol: Owner,
    dave: Owner,
    taker: Owner,
}

impl Ew {
    fn new() -> Ew {
        let mut w = World::new();
        let ewo = Address::new_unique();
        w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
        let publisher = Address::new_unique();
        let feed = create_prog_acc(&mut w.svm, &publisher, 32);
        let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
        let cfg = kp.pubkey();
        let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
        let terms = Terms {
            im_bps: 1000, mm_bps: 500, liq_fee_bps: 50, trade_fee_bps: 20, max_move_bps: 5, max_staleness: 150_000,
            funding_cfg: pack_funding_cfg(0, 0, 5, 100), ..w.terms()
        };
        let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
        w.markets.push(mkt);
        let accounts = vec![
            AccountMeta::new(cfg, true),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(w.core, false),
            AccountMeta::new_readonly(mkt, false),
            AccountMeta::new_readonly(feed, false),
        ];
        // band 476 bps, feed age 60, confidence 5%, horizon 200, drift for at most 150,000 slots
        let data = init_data(0, [476, AGE, 500, 200, 150_000], [0; 32]);
        w.send(Instruction { program_id: ewo, accounts, data }, &[&kp]).unwrap();
        let (alice, bob) = (w.owner(1_020 * U), w.owner(50_000 * U));
        let (carol, dave, taker) = (w.owner(5_000_000 * U), w.owner(5_000_000 * U), w.owner(50_000 * U));
        let mut e = Ew { w, ewo, cfg, pda, mkt, feed, publisher, alice, carol, dave, taker };
        // the first price is $100; Alice is short 100 contracts ($10,000) with $1,000 of margin
        e.w.wait(1);
        e.publish(100 * U);
        e.crank().unwrap();
        e.w.trade(e.mkt, &bob, &e.alice, 100 * U).unwrap();
        e
    }

    fn publish(&mut self, price: u64) {
        let data = feed_bytes(price, get_slot(&self.w.svm));
        let acc = Account { lamports: 10_000_000, data, owner: self.publisher, executable: false, rent_epoch: 0 };
        self.w.svm.set_account(self.feed, acc).unwrap();
    }

    fn crank(&mut self) -> Result<(), String> {
        let accounts = vec![
            AccountMeta::new(self.cfg, false),
            AccountMeta::new(self.mkt, false),
            AccountMeta::new_readonly(self.feed, false),
            AccountMeta::new_readonly(self.pda, false),
            AccountMeta::new_readonly(self.w.core, false),
        ];
        self.w.send(Instruction { program_id: self.ewo, accounts, data: vec![1, 0] }, &[]).map(|_| ())
    }

    fn mark(&self) -> u64 { self.w.of_market(self.mkt, "markPrice") }
    fn last_live(&self) -> u64 { read_u64(&self.w.svm, &self.cfg, LAST_LIVE) }

    /// The feed is silent. People trade 5 bps above the mark, and somebody cranks every 100 slots, until a crank
    /// is refused: the mark is at the edge of the band.
    fn outage(&mut self) {
        self.w.wait(AGE + 2);
        for i in 0..1200 {
            let mark = self.mark();
            let price = mark + mark * 5 / 10_000;
            for t in 0..4 {
                let (b, s) = if (i + t) % 2 == 0 { (&self.carol, &self.dave) } else { (&self.dave, &self.carol) };
                self.w.send(self.w.trade_ix(self.mkt, b, s, 35 * U, price), &[&b.kp, &s.kp]).unwrap();
            }
            self.w.wait(100);
            if self.crank().is_err() {
                break;
            }
        }
    }

    /// The feed publishes $100 once, and somebody cranks in every slot while it counts. With `renew` it
    /// is published again whenever it would get old.
    fn flat_feed(&mut self, slots: u64, renew: bool) {
        self.w.wait(1);
        self.publish(100 * U);
        let start = get_slot(&self.w.svm);
        while get_slot(&self.w.svm) < start + slots {
            if renew && get_slot(&self.w.svm) - start >= AGE {
                self.publish(100 * U);
            }
            let _ = self.crank();
            self.w.wait(1);
        }
    }

    /// Core Op 15 on Alice, after a refresh. Her contracts after it, or the error.
    fn takeover(&mut self) -> Result<u64, String> {
        let _ = self.w.send(self.w.whole_portfolio_ix(vec![10], self.alice.pfl), &[]);
        let t = self.w.takeover(self.mkt, &self.alice, &self.taker);
        t.map(|_| self.w.units(&self.alice, self.mkt))
    }
}

/// Outage, then `slots` of a flat $100 feed (none if 0), then the same outage again.
/// Returns: `lastLive` after the flat feed, the mark at the end, and what Op 15 did to Alice.
fn two_outages(slots: u64, renew: bool) -> (u64, u64, Result<u64, String>, u64, u64) {
    let mut e = Ew::new();
    let start = e.w.money(&e.alice);
    e.outage();
    assert_eq!(e.mark(), 104_760_000, "the mark is at the edge of the band, 4.76% above $100");
    let first = e.takeover();
    assert!(first.is_err(), "inside the first band Alice is not taken over: {first:?}");
    if slots > 0 {
        e.flat_feed(slots, renew);
    }
    let last_live = e.last_live();
    e.outage();
    let (mark, t) = (e.mark(), e.takeover());
    (last_live, mark, t, start, e.w.money(&e.alice))
}

#[test]
fn flat_feed_moves_the_band_of_the_next_outage() {
    // Without the flat feed (the drift alone): the band holds, Alice is not taken over.
    let (live, mark, t, ..) = two_outages(0, false);
    assert_eq!((live, mark), (100 * U, 104_760_000));
    assert!(t.is_err(), "{t:?}");

    // Control: the feed stays at $100 for 250 slots (a new publication every 60). The mark comes home,
    // and the band stays around $100.
    let (live, mark, t, ..) = two_outages(250, true);
    assert_eq!((live, mark), (100 * U, 104_760_000));
    assert!(t.is_err(), "{t:?}");

    // One publication of $100 that counts for 60 slots, a crank in every one of them. The mark is only
    // 3.5% above $100 when it ends, and that is where the band is centred now.
    let (live, mark, t, start, end) = two_outages(AGE, false);
    println!("lastLive ${:.4}, mark after the second outage ${:.4}, takeover {t:?}, Alice ${:.2} -> ${:.2}",
        live as f64 / 1e6, mark as f64 / 1e6, start as f64 / 1e6, end as f64 / 1e6);
    assert!(live > 103 * U && live < 104 * U, "lastLive left $100: {live}");
    assert!(mark > 108 * U, "the second outage went past the first band: {mark}");
    let left = t.expect("Alice is taken over");
    assert!(left < 30 * U, "Alice keeps {left} of 100 contracts");
    assert!(end < start - 800 * U, "Alice lost more than $800 of her $1,000 margin");
}
