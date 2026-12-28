import LeanSVM.Verify.CalleeDeployed
import LeanSVM.Verify.DslPdaGate
import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Audit.Funding
import Percolator.Core.Audit.Positions
import Percolator.Core.Audit.PriceAnswers
import Percolator.EwmaOracle
import Percolator.Oracles.Audit.AdapterRead
import Percolator.Oracles.Audit.EwmaInit

/-!
# EWMA oracle Op 1 `Crank`

Gives the market its next price, with a call of Percolator Core. Anybody can do it, once in a slot. There are two
cases:
* The feed is good: the mark goes to the feed's price.
* The feed is down, that is, its price is too old, from the future or too uncertain. Then the mark drifts with the
  market's funding: by what is owed since the last price, over `horizon` (`Core/Audit/Funding.lean`). So it goes the
  way the premium pointed, which says how far people trade above or below the mark, and each slot of a premium counts
  once. Less than one index unit of funding, which Core cannot charge, moves nothing. It stays near the last good
  price: at first the market's mark at Init, and a crank with a good feed moves it only as far as it must to lie between
  the new mark and the feed's price. That goes on for the slots that Init chose (`maxDrift`) after that crank, or after
  Init.
  Then every crank is refused until the feed is good again, so the market's price gets old, and anybody can start to
  wind the market down (Core Op 14).

In a market with open positions the mark goes there in steps. All prices are in millionths of a dollar. So
`BPS_DEN ≤ p` (10,000) says that the price `p` is at least $0.01.
The oracle takes the feed's price as it is: it has no ratio.

Accounts: oracle (writable), market (writable), feed, the oracle's signing address, Percolator Core.
Data: `[1, format of the feed]`.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaCrank
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.EwmaOracle Percolator.Core.Audit Percolator.Core.Audit.PriceAnswers
open Percolator.Oracles.Audit.AdapterRead (Young)

accounts CrankAccounts := oracle, market, feed, authority, core

svm_call Crank accounts CrankAccounts entry Percolator.EwmaOracle.dispatch opcode 1
  records oracle : Percolator.EwmaOracle.Rec.Oracle, market : Percolator.Rec.Market

/-! ### The price -/

/-- All that decides the price: `cfg` is what the oracle's record holds, `mkt` the market, and `feed` what the feed says
    now. -/
abbrev Facts := CrankIn

namespace Facts
variable (x : Facts)

/-- What the program decides: the new mark, the new last good price, and the slot of the last good crank. Or an
    error. -/
def decides : Except UInt64 CrankOut := (crankPlan x).eval

/-- The feed is good: its price is fresh, and certain enough. The oracle's `maxConf` is the widest confidence that it
    takes, in basis points of the price. -/
def Good : Prop := x.feed.fresh = true ∧ 0 < x.feed.price ∧
  x.feed.conf.toNat ≤ x.feed.price.toNat * x.cfg.maxConf.toNat / 10000

/-- The most that the mark moves in one crank. In the very next slot it is half. -/
def allowed : Nat :=
  let m := x.mkt
  m.mark.toNat * (if x.slot = m.lastSlot + 1 then m.maxMove.toNat / 2 else m.maxMove.toNat) / 10000

/-- The mark goes to `target`: at once in an empty market, otherwise by at most `allowed`. -/
def GoesTo (target next : UInt64) : Prop :=
  let mark := x.mkt.mark.toNat
  next.toNat = if x.mkt.empty then target.toNat
    else if mark ≤ target.toNat then min target.toNat (mark + x.allowed) else max target.toNat (mark - x.allowed)

/-- The funding that is owed, without its sign: parts of `PREM_FULL` (100% of the mark), one for each slot. -/
def owedSize : Nat := (x.mkt.owed.toNat - PREM_ZERO.toNat) + (PREM_ZERO.toNat - x.mkt.owed.toNat)

/-- What is owed, in Core's whole index units at the mark: that is what a price update can charge (`Price.funding`,
    `Core/Audit/Cranks.lean`). Less than one index unit counts as nothing. -/
def chargeable : Nat := x.mkt.mark.toNat * x.owedSize / Cranks.Price.perUnit

/-- How far that moves the mark: `SLOTS_PER_8H / horizon` times as far as the funding, with `horizon` the slots that
    Init chose. So it is the share of the mark that is owed, over `horizon`. A price unit is `K_SCALE` index units. -/
def due : Nat := x.chargeable * SLOTS_PER_8H.toNat / (K_SCALE.toNat * x.cfg.horizon.toNat)

/-- The most that the drift takes of a step. The rest of `allowed` stays for the funding of the same update
    (`ChargedWithIt`). -/
def most : Nat := x.allowed * SLOTS_PER_8H.toNat / (SLOTS_PER_8H.toNat + x.cfg.horizon.toNat)

/-- How far the mark moves while the feed is down: by what is due, and by at most `most`. -/
def push : Nat := min x.most x.due

/-- The next mark while the feed is down. It goes up when the longs owe (`owed` above `PREM_ZERO`), and down when the
    shorts do.
    It does not leave the band around the last good price (`band`, in basis points of that price), or the range from
    $0.01 to `MAX_PRICE`. A mark that is already beyond stays where it is. -/
def drift : Nat :=
  let mark := x.mkt.mark.toNat
  let last := x.cfg.lastLive.toNat
  let band := last * x.cfg.band.toNat / 10000
  if x.mkt.owed = 0 then mark
  else if PREM_ZERO < x.mkt.owed then max mark (min (mark + x.push) (min (last + band) MAX_PRICE.toNat))
  else min mark (max (mark - x.push) (max (last - band) BPS_DEN.toNat))

/-- A crank with a good feed, or Init, was at most `maxDrift` slots ago. -/
def Recent : Prop := x.slot - x.cfg.liveSlot ≤ x.cfg.maxDrift

/-- The market can take a price. There is one crank in a slot. A market without a price (mark 0) must be empty, and its
    first price is at least $0.01. While the feed is down there must be open positions and a last good price, the
    drift must be `Recent`, and the mark must move: a crank that repeats the mark does not keep an old price
    looking new. -/
def Takes : Prop :=
  let m := x.mkt
  m.lastSlot < x.slot ∧ m.mark ≤ MAX_PRICE ∧ 2 ≤ m.maxMove ∧ m.maxMove ≤ BPS_DEN ∧
  (m.mark = 0 ∧ m.empty = true ∧ BPS_DEN ≤ x.feed.price ∨ BPS_DEN ≤ m.mark) ∧
  (x.Good ∨ m.empty = false ∧ x.cfg.lastLive ≠ 0 ∧ x.Recent ∧ x.drift ≠ m.mark.toNat)

/-- The price from `a` to `b`, in either order, that is nearest to `p`. -/
def nearest (p a b : UInt64) : UInt64 := max (min a b) (min p (max a b))

/-- What comes out, in the two cases. A good price below $0.01 counts as $0.01. With a good feed the new last good price
    is the price between the new mark and the feed's that is nearest to the old one. So it goes along with the mark
    after a real move. After a jump of the feed that the mark has not reached, it is still on the way there, like the
    mark. And a mark on its way back to the feed after a drift does not take it along (`FlatFeedStays`). -/
def Gives (o : CrankOut) : Prop :=
  let price := max x.feed.price BPS_DEN
  (x.Good → x.GoesTo price o.mark ∧ o.lastLive = nearest x.cfg.lastLive o.mark price ∧ o.liveSlot = x.slot) ∧
  (¬ x.Good → o.mark.toNat = x.drift ∧ o.lastLive = x.cfg.lastLive ∧ o.liveSlot = x.cfg.liveSlot)

/-- The settings are in the range that Init asks for, and the last good price is one that a crank or Init stored. -/
def InRange : Prop := x.cfg.maxConf ≤ BPS_DEN ∧ x.cfg.horizon ≠ 0 ∧ x.cfg.horizon ≤ MAX_MARK_HORIZON_SLOTS ∧
  x.cfg.lastLive ≤ MAX_PRICE
end Facts

/-- 1. The market gets nothing but the price above. So its first mark is exactly the price of the feed (`firstPrice`
    in `Proofs/EwmaCrankPlan.lean`). And the mark stays between $0.01 and `MAX_PRICE`, as long as the feed's price
    does (`inRange`). -/
def ThePrice : Prop := ∀ (x : Facts) (o : CrankOut), x.decides = .ok o → x.Takes ∧ x.Gives o

/-- 2. And whenever the market can take a price, it gets it. -/
def AlwaysWhenItCan : Prop := ∀ x : Facts, x.InRange → x.Takes → ∃ o, x.decides = .ok o

/-- 3. The mark does not stand still short of its target. In a market with open positions every crank moves it, until it
    is at the price of a good feed. -/
def NeverStuck : Prop := ∀ (x : Facts) (o : CrankOut), x.decides = .ok o → x.mkt.empty = false →
  x.Good → x.mkt.mark ≠ max x.feed.price BPS_DEN → o.mark ≠ x.mkt.mark

/-- 4. With the feed down, the funding that moved the mark is charged by the same price update. A move of `moved` needs
    `moved * horizon * K_SCALE / SLOTS_PER_8H` index units of funding. Core takes what is owed, but no more than the
    move leaves of the step (`Price.funding`, `Core/Audit/Cranks.lean`), and both are enough. So the mark moves only when
    Core can charge something, and what it charges does not move the mark again. -/
def ChargedWithIt : Prop := ∀ (x : Facts) (o : CrankOut), x.decides = .ok o → ¬ x.Good →
  let moved := (o.mark.toNat - x.mkt.mark.toNat) + (x.mkt.mark.toNat - o.mark.toNat)
  moved * x.cfg.horizon.toNat * K_SCALE.toNat ≤
    min x.chargeable ((x.allowed - moved) * K_SCALE.toNat) * SLOTS_PER_8H.toNat

/-! ### The feed -/

/-- How a feed account is read, by its format: 0 custom, 1 Pyth, 2 Chainlink, 3 Switchboard. What the bytes mean is on
    the page `AdapterRead`. A Pyth account must be of the feed `id`. -/
def reader {n : Nat} (format : UInt8) (feed : Fin n) (id : Query.Key (Fin n)) (now : Now) :
    Query (Fin n) 2 Seen :=
  if format = FEED_PYTH_V2 then seePyth feed now true id
  else if format = FEED_CHAINLINK then seeChainlink feed now
  else if format = FEED_SWITCHBOARD then seeSwitchboard feed now
  else seeCustom feed now

/-- What the reading `s` is worth. It must be a publication of its format. It is fresh if it is not from the future and
    at most `maxAge` old. A fresh price must be above 0 and at most `MAX_PRICE`. -/
def Judged (pyth : Bool) (now : Now) (maxAge : UInt64) (s : Seen) (q : Quote) : Prop :=
  s.formed = true ∧ q.price = s.price ∧ q.conf = s.conf ∧
  (q.fresh = true ↔ s.dated = true ∧ Young pyth now maxAge s.time) ∧
  (q.fresh = true → 0 < q.price ∧ q.price ≤ MAX_PRICE)

/-! ### The program -/

/-- The data of Core's Op 4: the mark. -/
def request (o : CrankOut) : List UInt8 := IxOp.updateOracle :: u64ToLeBytes o.mark

namespace Crank
variable (d : Crank)

/-- The second byte of the data: the format of the feed. -/
def kind : UInt8 := byteArrayRead d.ix 1

/-- The feed says `q` now. It is the account that Init fixed, with the same owner and format. -/
def Reads (q : Quote) : Prop :=
  let o := d.oracle.before
  let now : Now := ⟨d.c.slot, d.c.unixTimestamp⟩
  (o.feedKind, o.liveFeed, o.liveFeedOwner) = (d.kind, d.feed.key, d.feed.old.owner) ∧
    ∃ s, (reader d.kind 2 (.field 0 Rec.Oracle.liveFeedIdOff) now).eval d.inputs = .ok s ∧
      Judged (d.kind == FEED_PYTH_V2) now o.maxFeedAge s q

/-- What it reads in the oracle and in the market, with what the feed says. `owed` is the funding owed at this slot, as
    Core computes it (`OwedAsCoreCountsIt`). -/
def facts (q : Quote) : Facts :=
  let o := d.oracle.before
  let m := d.market.before
  let top := Core.Impl.Funding.top m.fundingCfg m.maxMoveBps
  { slot := d.c.slot, feed := q
    cfg := {
      lastLive := o.lastLivePrice, liveSlot := o.lastLiveSlot, maxDrift := o.maxDriftSlots
      horizon := o.markHorizonSlots, maxConf := o.maxConfBps, maxAge := o.maxFeedAge, band := o.ahBandBps
      feedKind := o.feedKind, bump := o.pdaBump }
    mkt := {
      mark := m.markPrice, lastSlot := m.lastOracleSlot, maxMove := m.maxMoveBps
      owed := Core.Impl.Funding.owedAt (Core.Impl.Funding.speed m.fundingCfg top) m.premiumEwma m.premiumSlot
        m.fundingOwed m.lastOracleSlot d.c.slot
      empty := m.oiLong == 0 && m.oiShort == 0 && m.rawBasisLong == 0 && m.rawBasisShort == 0 } }

/-- The feed says something, and from that the program decides `o`. -/
def Decides (o : CrankOut) : Prop := ∃ q, d.Reads q ∧ (d.facts q).decides = .ok o

/-- Five different accounts: an oracle and the market that it was set up for, not only by its address but also by its
    DEX and its number. The market belongs to the Core that the oracle names.
    And there is a price for it. -/
def Allowed : Prop :=
  let o := d.oracle.before
  let m := d.market.before
  2 ≤ d.ix.size ∧ d.kind ≤ FEED_SWITCHBOARD ∧
  [d.oracle.key, d.market.key, d.feed.key, d.authority.key, d.core.key].Nodup ∧
  IsRecord d.oracle.old d.pid Rec.Oracle.size Rec.Oracle.marker ∧ d.oracle.writable ∧
  IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧
  (o.percProg, o.market, o.dex, o.marketId) = (d.core.key, d.market.key, m.dex, m.marketId) ∧
  ∃ u, d.Decides u

/-- The fourth account is the oracle's own address, made with the bump that Init stored. -/
def SignsAsItself : Prop :=
  IsProgramAddress (EwmaInit.seeds d.oracle.key) d.oracle.before.pdaBump d.pid d.authority.key

/-- What Core is asked: its Op 4, with the market (writable) and the signer. -/
def asked : List (Pubkey × Bool × Bool) := [(d.market.key, true, false), (d.authority.key, false, true)]

/-- Core accepts the call, whatever program it is. The market is writable and its account is not a program. -/
def CoreAccepts : Prop := d.market.writable ∧ d.market.old.executable = false ∧
  ∀ o, d.Decides o → Accepts d.cpi d.core.key (request o) d.asked d.c

/-- The real Core would take the price (`CoreWouldTake`: its own `Allowed` of Op 4). ASSUMED about Solana: a call of the
    real Core that would succeed does succeed (`CoreAnswers`). -/
def TheRealCoreTakesIt : Prop := d.market.writable ∧ d.market.old.executable = false ∧ ∀ o, d.Decides o →
  CoreWouldTake d.c d.pid d.core.key d.market.key d.authority.key (request o) ∧
  CoreAnswers d.cpi d.c d.pid d.core.key d.market.key d.authority.key [] (request o)
end Crank

/-- 5. Anybody can crank, and only when it is allowed. The signer for Core is the oracle itself, or somebody who has
    signed this transaction, so nobody else can be made to sign. When it is allowed and Core accepts, it succeeds. That
    is promised only for the oracle's own address as the signer: with somebody else's signature it may work, and
    nothing is said about it. -/
def WhoCan : Prop := Crank.AtLeastThisManyAccounts ∧ ∀ d : Crank,
  (d.ok → d.Allowed ∧ (d.SignsAsItself ∨ d.authority.signed)) ∧
  (d.Allowed → d.SignsAsItself → d.CoreAccepts → d.ok)

/-- 6. If Core is the real one, it is enough that Core's own conditions hold. -/
def SucceedsWithTheRealCore : Prop := ∀ d : Crank, d.Allowed → d.SignsAsItself → d.TheRealCoreTakesIt → d.ok

/-- 7. Core is asked once, for exactly the mark that was decided. The oracle notes the last good price and the slot of
    the last good crank. -/
def AsksCoreForThePrice : Prop := ∀ d : Crank, d.ok → ∃ o made, d.Decides o ∧ d.calls = [made] ∧
  made.Is d.core.key d.asked (request o) ∧
  let old := d.oracle.before
  d.oracle.after = { old with lastLiveSlot := o.liveSlot, lastLivePrice := o.lastLive }

/-- 8. Nothing else changes: only the market, by Core's hand, and the data of the oracle. -/
def NothingElse : Prop := ∀ d : Crank, d.ok → d.OnlyChanges [d.oracle.key, d.market.key] ∧
  d.oracle.OnlyDataChanges ∧ IsRecord d.oracle.new d.pid Rec.Oracle.size Rec.Oracle.marker

/-- 9. There are examples that work: with a custom feed, with a Pyth feed that is good and with one that is down. And
    one with the real Core that meets all that 6 asks, with a custom feed. In all of them the oracle's address is the
    one that Init asks for (`CanonicalBump`), and it meets `SignsAsItself`. -/
def SomeCallSucceeds : Prop :=
  let ownAddress (d : Crank) :=
    CanonicalBump (EwmaInit.seeds d.oracle.key) d.pid d.authority.key d.oracle.before.pdaBump
  (∀ k ∈ [(FEED_CUSTOM, true), (FEED_PYTH_V2, true), (FEED_PYTH_V2, false)],
    ∃ d q, d.ok ∧ ownAddress d ∧ d.kind = k.1 ∧ d.Reads q ∧ q.fresh = k.2) ∧
  ∃ d : Crank, d.kind = FEED_CUSTOM ∧ d.Allowed ∧ ownAddress d ∧
    d.TheRealCoreTakesIt ∧ Deployed d.core.key Percolator.Core.program d.cpi d.linked

/-- 10. A feed that says the price that is already the last good price leaves it there, wherever the mark is. So outages
    with a feed that says the same price between them keep the same band. -/
def FlatFeedStays : Prop := ∀ (x : Facts) (o : CrankOut),
  x.decides = .ok o → x.cfg.lastLive = max x.feed.price BPS_DEN → o.lastLive = x.cfg.lastLive

/-- 11. The funding that the oracle drifts by is Core's: in a market within Core's limits (`Core/Audit/Positions.lean`),
    it is what the funding page says is owed at this slot. -/
def OwedAsCoreCountsIt : Prop := ∀ (d : Crank) (q : Quote), Positions.Limits d.market.before →
  ((d.facts q).mkt.owed.toNat : Int) - PREM_ZERO.toNat = Funding.owedAt d.market.before d.c.slot.toNat

def Promises : Prop :=
  ThePrice ∧ AlwaysWhenItCan ∧ NeverStuck ∧ ChargedWithIt ∧ WhoCan ∧ SucceedsWithTheRealCore ∧ AsksCoreForThePrice ∧
  NothingElse ∧ SomeCallSucceeds ∧ FlatFeedStays ∧ OwedAsCoreCountsIt
end Percolator.Oracles.Audit.EwmaCrank
