import Percolator.Core.Audit.Trade
import Percolator.Core.Proofs.TradeBatchWorks

/-!
# What an accepted trade did (Op 11 and Op 23), as one statement

The shape between the program and the sentences. Whoever proves the program shows `Done d` for every accepted call;
the sentences are proved from `Done d` alone.

`Done d`: the header checks passed, the plain calculation (`TradeBatch.whole`: every fill by `TradeFill.fill`, the two
purses, the two checks) succeeds on the numbers read from the records before, the records after hold its results, and
nothing else changed.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl (Settle.Side Settle.Pool TradeStep.Terms)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole)

-- what was asked and consent, shown next to `Done`, are words of the page
export Percolator.Core.Audit.TradeText (Request Asked Signed)

/-! ### The numbers that the program reads -/

/-- The rules and the price of a market. -/
def termsOf (m : Rec.Market) : TradeStep.Terms where
  mark := m.markPrice
  imBps := m.imBps
  mmBps := m.mmBps
  minMargin := m.minMm
  lendBps := m.maxFrontBps.toUInt64
  active := m.status == STATUS_ACTIVE
  feeBps := m.tradeFeeBps
  maxContracts := m.maxOi
  premTop := Impl.Funding.top m.fundingCfg m.maxMoveBps
  premSpeed := Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps)
  lastSlot := m.lastOracleSlot
  premium := m.tradeFeeBps != 0

/-- The numbers of a market that a fill changes. -/
def bookOf (m : Rec.Market) : Book where
  long := ⟨m.kLong, m.oiLong, m.rawBasisLong⟩
  short := ⟨m.kShort, m.oiShort, m.rawBasisShort⟩
  pool := ⟨m.realizedPool, m.crossMarginBuffer, m.totalPosPnl, m.crossMarginLent⟩
  openLegs := m.activeLegs
  fees := m.rewardAccrued
  premium := m.premiumEwma
  premiumSlot := m.premiumSlot
  fundingOwed := m.fundingOwed

/-- The market with these numbers. Nothing else of it changes. -/
def marketWith (m : Rec.Market) (b : Book) : Rec.Market :=
  { m with
    oiLong := b.long.contracts, rawBasisLong := b.long.units, oiShort := b.short.contracts
    rawBasisShort := b.short.units, realizedPool := b.pool.cash, crossMarginBuffer := b.pool.crossMarginBuffer
    totalPosPnl := b.pool.owed, crossMarginLent := b.pool.lent, activeLegs := b.openLegs, rewardAccrued := b.fees
    premiumEwma := b.premium, premiumSlot := b.premiumSlot, fundingOwed := b.fundingOwed }

/-- The position that a record holds. -/
def positionOf (l : Rec.Leg) : Position where
  long := if l.side = SIDE_LONG then l.rawBasis else 0
  short := if l.side = SIDE_SHORT then l.rawBasis else 0
  entryK := l.entryK
  unpaid := l.posPnl
  mm := l.cachedMm
  im := l.cachedIm
  lock := l.lockedMm

/-- The position of `p` in market `k`; all zero if it has none. -/
def read (c : Chain) (p k : Pubkey) : Position :=
  match legsIn c p k with
  | l :: _ => positionOf l
  | [] => ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- A portfolio's free money and sums, before any fill. -/
def purseOf (c : Chain) (p : Pubkey) : Purse :=
  let h := portfolioAt c p
  ⟨h.capital, h.totalLockedMm, h.totalMm, h.totalIm, ⟨0, 0, 0, 0, false⟩⟩

/-- One fill as the calculation takes it. `d.a` is the taker. "Only reduce" is checked in the header. -/
def offerOf (d : Deal) (f : Fill) : Offer :=
  ⟨termsOf (f.m d.before), ⟨UInt64.ofNat f.qty, UInt64.ofNat f.price⟩, d.before.slot, bookOf (f.m d.before),
    f.buyer = d.a,
    read d.before d.a f.market, read d.before d.b f.market⟩

/-! ### The header checks -/

/-- Checked per fill, before the calculation. -/
structure Header (c : Chain) (f : Fill) : Prop where
  sizes : f.qty < 2 ^ 64 ∧ f.price ≤ MAX_PRICE.toNat
  market : 0 < (f.m c).markPrice ∧ ((f.m c).status = STATUS_ACTIVE ∨ (f.m c).status = STATUS_WINDDOWN)
  reduces : (f.buyerOnlyReduces → position c f.buyer f.market ≤ -f.qty) ∧
    (f.sellerOnlyReduces → f.qty ≤ position c f.seller f.market)
  /-- Unless both only close, an active market has a young price. -/
  young : f.bothClose c < f.qty → (f.m c).status = STATUS_ACTIVE → Young c (f.m c)

/-- Every active market where `p` has units, and every active traded one, has a young price. -/
def YoungFor (c : Chain) (p : Pubkey) (fills : List Fill) : Prop :=
  Priced c p ∧ ∀ f ∈ fills, (f.m c).status = STATUS_ACTIVE → Young c (f.m c)

/-- What the unpaid gains of `p` count in the markets that are not traded. -/
def otherCredit (c : Chain) (p : Pubkey) (traded : List Pubkey) : Nat :=
  (((positions c p).filter (·.market ∉ traded)).map fun l =>
    share (marketAt c l.market) l.posPnl.toNat (marketAt c l.market).totalPosPnl.toNat).sum

/-! ### What is written -/

/-- The record of a position after the trade. -/
structure Holds (l : Rec.Leg) (k : Pubkey) (marketId : UInt64) (y : Position) : Prop where
  place : l.active ≠ 0 ∧ l.market = k ∧ l.marketId = marketId
  side : l.side = if y.long ≠ 0 then SIDE_LONG else if y.short ≠ 0 then SIDE_SHORT else SIDE_FLAT
  numbers : l.rawBasis = y.long + y.short ∧ l.entryK = y.entryK ∧ l.posPnl = y.unpaid ∧ l.cachedMm = y.mm ∧
    l.cachedIm = y.im ∧ l.lockedMm = y.lock

/-- Portfolio `p` holds position `y` in market `k` afterwards: no record if nothing is left of it. -/
def Stored (c : Chain) (p k : Pubkey) (marketId : UInt64) (y : Position) : Prop :=
  if y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0 then legsIn c p k = []
  else ∃ l, legsIn c p k = [l] ∧ Holds l k marketId y

/-- A record's account stays what it was, but for its data. -/
def SameAccount (c c' : Chain) (k : Pubkey) : Prop :=
  (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (c'.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports ∧
  (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size ∧
  byteArrayReadU32 (c'.acctOrEmpty k).data 0 = byteArrayReadU32 (c.acctOrEmpty k).data 0

/-- One portfolio after the trade: `w` its purse, `ys` its traded positions in the order of the fills. -/
structure Trader (d : Deal) (p : Pubkey) (w : Purse) (ys : List Position) : Prop where
  account : SameAccount d.before d.after p
  header : portfolioAt d.after p = { portfolioAt d.before p with
    capital := w.free, totalLockedMm := w.locked, totalMm := w.allMm, totalIm := w.allIm }
  traded : ∀ x ∈ d.fills.zip ys, Stored d.after p x.1.market (x.1.m d.before).marketId x.2
  /-- The other positions, record for record. -/
  others : ∀ k, k ∉ d.fills.map (·.market) → legsIn d.after p k = legsIn d.before p k
  /-- A free place is all zeros, and the header's sums are those of the positions. -/
  sound : (∀ j < 8, (positionIn (d.after.acctOrEmpty p).data j).active = 0 →
    positionIn (d.after.acctOrEmpty p).data j = noPosition) ∧ SumsExact (d.after.acctOrEmpty p).data

/-- An account with the marker of an answer is no market and no portfolio. -/
theorem not_record_of_answer {c : Chain} {k : Pubkey} (answer : byteArrayReadU32 (c.acctOrEmpty k).data 0 = MAGIC_MRET)
    (pid dex : Pubkey) : ¬ MarketOf c pid dex k ∧ ¬ PortfolioOf c pid dex k :=
  ⟨fun h => (by decide : MAGIC_MRET ≠ Rec.Market.marker) (answer.symm.trans h.2.2.1),
    fun h => (by decide : MAGIC_MRET ≠ Rec.Portfolio.marker) (answer.symm.trans h.2.2.1)⟩

/-- `matcher` is the one account besides the records that a call may write: the matcher's, in Op 23. -/
structure Written (d : Deal) (matcher : List Pubkey) (rs : List (Offer × Result)) (a b : Purse × List Position) :
    Prop where
  markets : ∀ x ∈ d.fills.zip rs, SameAccount d.before d.after x.1.market ∧
    marketAt d.after x.1.market = marketWith (x.1.m d.before) x.2.2.book
  first : Trader d d.a a.1 a.2
  second : Trader d d.b b.1 b.2
  only : ∀ k, k ∉ d.a :: d.b :: matcher ++ d.fills.map (·.market) → d.after.acctOrEmpty k = d.before.acctOrEmpty k
  /-- The matcher's account is not the program's before the call, and afterwards it holds an answer, so no record: the
  program looks at its marker after the call, not at its owner. -/
  stranger : ∀ k ∈ matcher, (d.before.acctOrEmpty k).owner ≠ d.pid ∧
    byteArrayReadU32 (d.after.acctOrEmpty k).data 0 = MAGIC_MRET

open Classical in
/-- **What an accepted trade did.** `d.a` is the buyer (Op 11) or the taker (Op 23). The fills are in ascending market
    number, one for each traded market. -/
structure Done (d : Deal) (matcher : List Pubkey) : Prop where
  two : d.a ≠ d.b
  apart : (d.fills.map (·.market)).Nodup
  few : d.fills.length ≤ 8
  /-- A call does not move the clock. -/
  slot : d.after.slot = d.before.slot
  records : PortfolioOf d.before d.pid d.dex d.a ∧ PortfolioOf d.before d.pid d.dex d.b
  markets : ∀ f ∈ d.fills, MarketOf d.before d.pid d.dex f.market ∧
    (f.buyer = d.a ∧ f.seller = d.b ∨ f.buyer = d.b ∧ f.seller = d.a)
  /-- Afterwards neither holds two positions with one market number: the passed markets are in strictly ascending
      number and include all that are held. -/
  once : ∀ p ∈ [d.a, d.b], ((positions d.after p).map (·.marketId)).Nodup
  /-- The matcher's account is no token account. -/
  plain : ∀ k ∈ matcher, (d.before.acctOrEmpty k).owner ≠ splTokenProgId ∧
    (d.before.acctOrEmpty k).owner ≠ splToken2022ProgId
  header : ∀ f ∈ d.fills, Header d.before f
  fresh : Fresh d.before d.a (d.fills.map (·.market)) ∧ Fresh d.before d.b (d.fills.map (·.market))
  /-- Op 23: the maker is up to date everywhere, the traded markets too. -/
  maker : matcher ≠ [] → Fresh d.before d.b []
  calculation : ∃ (otherA otherB : UInt64) (rs : List (Offer × Result)) (a b : Purse × List Position),
    otherA.toNat = min (otherCredit d.before d.a (d.fills.map (·.market))) (2 ^ 64 - 1) ∧
    otherB.toNat = min (otherCredit d.before d.b (d.fills.map (·.market))) (2 ^ 64 - 1) ∧
    (whole (decide (YoungFor d.before d.a d.fills)) (decide (YoungFor d.before d.b d.fills)) otherA otherB
      (purseOf d.before d.a) (purseOf d.before d.b) (d.fills.map (offerOf d))).eval = .ok (rs, a, b) ∧
    Written d matcher rs a b

end Percolator.Core.Proofs.TradeDone
