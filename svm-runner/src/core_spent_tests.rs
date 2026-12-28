//! Core on the real virtual machine: positions that nothing pays for any more (#457). Ann is long in a good market
//! and has free money. In a bad market, whose price she makes herself, she loses all of it to a friend. Her good
//! position is left with an empty lock, and the good market's buffer would pay for its next loss.
//! Each story of the first part is one way to get there. Then anybody does what they have a reason to do, and the next
//! price must not cost the buffer anything. The second part is what closing such a position must not do to others.
use super::*;
use crate::new_market::Terms;
use crate::world::*;

struct Story {
    w: World,
    good: Address,
    bad: Address,
    /// Long 20 contracts in both markets, with $1100. Each needs a lock of $100.
    ann: Owner,
    /// Short in the good market. Dan is long 5 there, so that the market does not end without Ann.
    bob: Owner,
    /// Takes positions over if the fee is paid.
    cat: Owner,
}

const HERS: u64 = 20 * U;

/// The good market is the older one, or the newer one.
fn story(older: bool, terms: fn(&World) -> Terms) -> Story {
    let mut s = without_buffer(older, terms);
    s.w.donate(DEPOSIT_BUFFER, s.good, 1_000 * U);
    s
}

fn without_buffer(older: bool, terms: fn(&World) -> Terms) -> Story {
    let mut w = World::new();
    let terms = terms(&w);
    let (one, two) = (w.market_with(&terms), w.market_with(&terms));
    let (good, bad) = if older { (one, two) } else { (two, one) };
    let [ann, bob, cat, dan, friend] = [1_100, 1_000, 1_000, 1_000, 1_000].map(|money| w.owner(money * U));
    w.trade(good, &ann, &bob, HERS).unwrap();
    w.trade(good, &dan, &bob, 5 * U).unwrap();
    w.trade(bad, &ann, &friend, HERS).unwrap();
    Story { w, good, bad, ann, bob, cat }
}

impl Story {
    fn lock(&self) -> u64 {
        self.w.of_position(&self.ann, self.good, "lockedMm")
    }

    fn whole(&mut self, op: u8) -> Sent {
        self.w.send(self.w.whole_portfolio_ix(vec![op], self.ann.pfl), &[])
    }

    /// The fee for all of her contracts in the good market.
    fn fee(&self) -> u64 {
        let value = self.w.units(&self.ann, self.good) * self.w.of_market(self.good, "markPrice") / U;
        value * self.w.of_market(self.good, "liqFeeBps") / 10_000
    }

    /// What anybody may do. All portfolios are refreshed, twice, so that the losers pay the winners. Cat comes only for
    /// the full fee, and not for nothing.
    fn somebody_comes(&mut self) {
        self.w.keeper_if();
        self.w.keeper_if();
        let _ = self.whole(12);
        let (lock, needed) = (self.lock(), self.w.of_position(&self.ann, self.good, "cachedMm"));
        let fee = self.fee();
        if lock < needed && 0 < fee && fee <= lock {
            self.w.refresh(self.cat.pfl);
            self.w.takeover(self.good, &self.ann, &self.cat).unwrap();
        }
        self.w.check();
    }

    /// Somebody comes, the good market falls by one step, and somebody comes again. Returns what its buffer paid.
    fn next_step(&mut self) -> u64 {
        self.somebody_comes();
        let before = self.w.of_market(self.good, "buffer");
        let price = self.w.of_market(self.good, "markPrice");
        self.w.wait(2);
        self.w.price(self.good, price - price * MAX_MOVE_BPS / 10_000);
        self.somebody_comes();
        before.saturating_sub(self.w.of_market(self.good, "buffer"))
    }

    fn costs_nothing(mut self) {
        let paid = self.next_step();
        assert_eq!(paid, 0, "the buffer of the good market pays ${}.{:06}", paid / U, paid % U);
        assert_eq!(self.w.of_market(self.good, "status"), ACTIVE);
    }
}

/// The story of #457: $150 lost in the good market, and one step more in the bad one than she can pay.
#[test]
fn broke_in_the_other_market() {
    let mut s = story(true, World::terms);
    s.w.prices_without_keeper(&[(s.good, 92_500_000), (s.bad, 52 * U)]);
    s.whole(12).unwrap();
    assert_eq!(s.w.units(&s.ann, s.bad), 0);
    s.costs_nothing();
}

/// The same with a few of the smallest units left in the lock.
#[test]
fn almost_nothing_is_left() {
    let mut s = story(false, World::terms);
    s.w.prices_without_keeper(&[(s.good, 95 * U + 1), (s.bad, 49 * U)]);
    s.whole(12).unwrap();
    s.costs_nothing();
}

/// The bad market takes exactly her free money. Nothing is broke, so the refresh works, and the lock is just as empty.
#[test]
fn nobody_is_broke() {
    let mut s = story(true, World::terms);
    s.w.prices_without_keeper(&[(s.good, 92_500_000), (s.bad, 52_500_000)]);
    s.whole(10).unwrap();
    assert_eq!((s.lock(), s.w.money(&s.ann)), (0, 0));
    s.costs_nothing();
}

/// The bad market leaves her a few of the smallest units of free money.
#[test]
fn a_little_free_money() {
    let mut s = story(true, World::terms);
    s.w.prices_without_keeper(&[(s.good, 92_500_000), (s.bad, 52_500_001)]);
    s.costs_nothing();
}

/// A gain that the market cannot pay yet: Bob got all that the pool had, and has not paid his last loss. Nobody takes
/// the position over, because the fee comes out of the lock. The gain is tiny, or almost as much as one price step.
#[test]
fn an_unpaid_gain() {
    for (price, gain) in [(92_500_001, 20), (92_970_000, 9_400_000)] {
        let mut s = story(true, World::terms);
        s.w.prices_without_keeper(&[(s.good, 92_500_000), (s.bad, 52_500_000)]);
        s.whole(10).unwrap();
        s.w.refresh(s.bob.pfl);
        s.w.prices_without_keeper(&[(s.good, price)]);
        s.whole(10).unwrap();
        assert_eq!((s.lock(), s.w.of_position(&s.ann, s.good, "posPnl")), (0, gain));
        s.costs_nothing();
    }
}

/// The good market has no buffer. Nobody failed to pay there yet, so it goes on.
#[test]
fn a_market_without_a_buffer() {
    let mut s = without_buffer(true, World::terms);
    s.w.prices_without_keeper(&[(s.good, 92_500_000), (s.bad, 52_500_000)]);
    s.costs_nothing();
}

/// The good market has no price while she loses her money. Her position stays, because nothing is closed at an old
/// price. With the next price anybody can close it.
#[test]
fn while_the_price_is_old() {
    let mut s = story(true, World::terms);
    s.w.prices_without_keeper(&[(s.good, 92_500_000), (s.bad, 53 * U)]);
    let good = s.w.markets.remove(0); // `update` leaves it alone
    for price in [52_700_000, 52_400_000, 52_100_000] {
        s.w.wait(MAX_STALENESS / 2);
        s.w.price(s.bad, price);
    }
    s.w.markets.insert(0, good);
    s.whole(12).unwrap();
    assert_eq!((s.w.units(&s.ann, s.bad), s.w.units(&s.ann, s.good)), (0, HERS));
    s.w.price(s.good, 92_500_000);
    s.costs_nothing();
}

/// A market whose creator wants no takeover fee: nobody ever takes a position over there.
#[test]
fn a_market_without_a_fee() {
    let mut s = story(true, |w| Terms { liq_fee_bps: 0, ..w.terms() });
    s.w.prices_without_keeper(&[(s.good, 92_500_000), (s.bad, 52_500_000)]);
    s.costs_nothing();
}

// ---- what it must not do

/// Ann's good position keeps `lock` for its 20 contracts, and she has no free money.
fn with_lock(lock: u64, terms: fn(&World) -> Terms) -> Story {
    let mut s = story(true, terms);
    s.w.prices_without_keeper(&[(s.good, PRICE - (100 * U - lock) / 20), (s.bad, 60 * U)]);
    s.w.refused(s.w.whole_portfolio_ix(vec![12], s.ann.pfl), &[], "she has free money");
    s.w.prices_without_keeper(&[(s.bad, 50 * U)]);
    s.whole(10).unwrap();
    assert_eq!((s.lock(), s.w.of_portfolio(s.ann.pfl, "capital")), (lock, 0));
    s
}

/// If the lock pays the whole fee of a takeover, the position is left to Cat. She gets the fee, and Bob keeps his
/// contracts. With less, anybody can close it, and what it had left goes to the buffer.
#[test]
fn who_takes_it_over_comes_first() {
    for (lock, stays) in [(14 * U, true), (9_547_740, true), (9_547_720, false)] {
        let mut s = with_lock(lock, World::terms);
        let (fee, buffer) = (s.fee(), s.w.of_market(s.good, "buffer"));
        assert_eq!(fee <= lock, stays);
        s.whole(12).unwrap();
        if stays {
            s.w.takeover(s.good, &s.ann, &s.cat).unwrap();
            assert!(s.w.money(&s.cat) > 1_009 * U);
            assert_eq!(s.w.of_market(s.good, "oiShort"), 25 * U);
        } else {
            assert_eq!((s.w.units(&s.ann, s.good), s.w.money(&s.ann)), (0, 0));
            assert_eq!(s.w.of_market(s.good, "buffer"), buffer + lock);
            assert_eq!(s.w.of_market(s.good, "oiShort"), 5 * U);
        }
        s.w.check();
    }
}

/// The fee is 1% here, more than a price step. If the lock pays for the next step, the position stays, and the step
/// costs nobody else anything.
#[test]
fn who_pays_the_next_step_stays() {
    for (lock, stays) in [(14_357_700, true), (14_357_680, false)] {
        let mut s = with_lock(lock, |w| Terms { liq_fee_bps: 100, ..w.terms() });
        let (price, buffer) = (s.w.of_market(s.good, "markPrice"), s.w.of_market(s.good, "buffer"));
        assert_eq!(20 * price * MAX_MOVE_BPS / 10_000 <= lock, stays);
        s.whole(12).unwrap();
        assert_eq!(s.w.units(&s.ann, s.good), if stays { HERS } else { 0 });
        if stays {
            s.w.wait(2);
            s.w.price(s.good, price - price * MAX_MOVE_BPS / 10_000);
            s.whole(10).unwrap();
            assert_eq!(s.w.of_market(s.good, "buffer"), buffer);
        }
        s.w.check();
    }
}

/// Ann has a gain that waits until the losers of the market pay. A stranger who calls Op 12 first takes nothing from
/// her.
#[test]
fn a_gain_that_waits_is_not_lost() {
    let mut s = story(true, World::terms);
    s.w.prices_without_keeper(&[(s.good, 92_500_000), (s.bad, 52_500_000)]);
    s.whole(10).unwrap();
    s.w.refresh(s.bob.pfl);
    s.w.prices_without_keeper(&[(s.good, 93_190_000)]);
    let _ = s.whole(12);
    s.w.keeper();
    assert_eq!((s.w.units(&s.ann, s.good), s.w.money(&s.ann)), (HERS, 13_800_000));
}

/// Ann and a friend hold all but one of 1101 contracts. Closing hers would leave one contract on the long side for the
/// 1101 units on the short side, and that ends a market. Without a debt nobody can do that, whatever she burns.
#[test]
fn without_a_debt_no_market_ends() {
    let mut w = World::new();
    let (good, bad) = (w.market(), w.market());
    w.donate(DEPOSIT_BUFFER, good, 1_000_000 * U);
    let [ann, friend, dan, eve] = [22_000, 44_000, 1_000, 1_000].map(|money| w.owner(money * U));
    w.trade(good, &dan, &eve, U).unwrap();
    w.trade(good, &ann, &friend, 1_100 * U).unwrap();
    w.trade(bad, &ann, &friend, 1_100 * U).unwrap();
    w.prices_without_keeper(&[(good, 95 * U + 1), (bad, 85 * U)]);
    w.refresh(ann.pfl);
    assert_eq!((w.of_position(&ann, good, "lockedMm"), w.of_portfolio(ann.pfl, "capital")), (1_100, 0));
    let _ = w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]);
    assert_eq!((w.of_market(good, "status"), w.of_market(good, "oiShort")), (ACTIVE, 1_101 * U));
    assert_eq!(w.of_market(good, "buffer"), 1_000_000 * U);
    w.check();
}
