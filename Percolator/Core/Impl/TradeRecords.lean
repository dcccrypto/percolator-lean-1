import Percolator.Core.Impl.TradeFill
import Percolator.Core.Impl.Portfolio
import Percolator.Records
import LeanSVM.Verify.OfferCall
import LeanSVM.Verify.PassedWalkCommand

/-!
# What the two trades share

Op 11 (`Trade`) and Op 23 (`TradeWithMatcher`) differ in who decides price and size. They read the same records, check
positions in the same way, add up the fills in the same sums and end alike (`atEnd`). "Taker" and "maker" are in Op 11
the buyer and the seller.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TradeRecords

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.OfferCall Percolator
open LeanSVM.Verify.PassedWalk (View Table)
open LeanSVM.Verify.VerifiedHandler (AccountSpec)
open Percolator.Core.Impl.TradeFill (Position Book Tally pick)

/-- Where a market's first word starts: the marker, the status and the share of cross-margin buffer that may be lent. -/
def MARKET_HEAD : UInt64 := 0

/-- How many markets one trade may be passed: taker and maker hold up to `MAX_LEGS` positions each, and the market of
every position of both must be passed. With less, two full portfolios could not trade at all. -/
abbrev MAX_PASSED_MARKETS : Nat := 2 * MAX_LEGS.toNat

/-! The 18 bytes of a leg: two flags of the operation, the quantity and the price. -/
abbrev LegAt.qty : UInt64 := 2
abbrev LegAt.price : UInt64 := 10

/-! ### What is carried from market to market -/

/-- From the accounts: the free money of taker and maker, and the number of the last request to the matcher. -/
structure Read where
  (capT capM seq : UInt64)

/-- The sums over the traded markets, `T` for the taker and `M` for the maker: debts, freed money, gains and payments
(see `TradeFill.Tally`), and what the unpaid gains count as margin. -/
structure St where
  (dT fT gT pT : UInt64)
  /-- Fills of the taker that need initial margin, plus `65536` times those of the maker, plus `2^32` if a market of
  the taker has no young price, plus `2^33` for the maker. -/
  counts : UInt64
  (dM fM gM pM slot credT credM : UInt64)

/-- What the top-up reads of a record. -/
structure Held where
  (lock mm raw unpaid : UInt64)

/-- What goes into the two portfolio headers. -/
structure Sums where
  (capT lockT mmT imT capM lockM mmM imM : UInt64)

/-- What a top-up writes, and the carried state after it. -/
structure Top (σ : Type) where
  (lock raw unpaid : UInt64)
  s : σ

/-! ### The records on chain -/

/-- Each portfolio has a table of 8 positions of 96 bytes. -/
def holdings {n : Nat} (account : Fin n) : Table n :=
  { acc := account, first := Rec.Portfolio.size, size := Rec.Leg.size, count := MAX_LEGS, used := Rec.Leg.activeOff,
    id := Rec.Leg.marketIdOff, key := Rec.Leg.marketOff, accId := Rec.Market.marketIdOff }

/-- What the first pass reads of a market. -/
structure MarketAsk where
  (id : UInt64)
  (long short : Settle.Side)
  (cash crossMarginBuffer owed lent mark imBps mmBps minMargin word0 lastSlot maxStale : UInt64)

def marketAsk : View (Rec.Market.size.toNat) MarketAsk := do
  let long : Settle.Side := ⟨← View.u64 Rec.Market.kLongOff, ← View.u64 Rec.Market.oiLongOff,
    ← View.u64 Rec.Market.rawBasisLongOff⟩
  let short : Settle.Side := ⟨← View.u64 Rec.Market.kShortOff, ← View.u64 Rec.Market.oiShortOff,
    ← View.u64 Rec.Market.rawBasisShortOff⟩
  return ⟨← View.u64 Rec.Market.marketIdOff, long, short, ← View.u64 Rec.Market.realizedPoolOff,
    ← View.u64 Rec.Market.crossMarginBufferOff, ← View.u64 Rec.Market.totalPosPnlOff,
    ← View.u64 Rec.Market.crossMarginLentOff, ← View.u64 Rec.Market.markPriceOff,
    ← View.u64 Rec.Market.imBpsOff, ← View.u64 Rec.Market.mmBpsOff, ← View.u64 Rec.Market.minMmOff,
    ← View.u64 MARKET_HEAD, ← View.u64 Rec.Market.lastOracleSlotOff, ← View.u64 Rec.Market.maxStalenessOff⟩

/-- What a fill reads of a market. -/
structure Market where
  (kL cL uL kS cS uS : UInt64)
  (cash crossMarginBuffer owed lent openLegs fees premium : UInt64)
  (mark imBps mmBps minMargin word0 feeBps maxContracts maxMoveBps fundingCfg lastSlot premiumSlot fundingOwed : UInt64)

def market : View (Rec.Market.size.toNat) Market := do
  return ⟨← View.u64 Rec.Market.kLongOff, ← View.u64 Rec.Market.oiLongOff, ← View.u64 Rec.Market.rawBasisLongOff,
    ← View.u64 Rec.Market.kShortOff, ← View.u64 Rec.Market.oiShortOff, ← View.u64 Rec.Market.rawBasisShortOff,
    ← View.u64 Rec.Market.realizedPoolOff, ← View.u64 Rec.Market.crossMarginBufferOff,
    ← View.u64 Rec.Market.totalPosPnlOff, ← View.u64 Rec.Market.crossMarginLentOff,
    ← View.u64 Rec.Market.activeLegsOff, ← View.u64 Rec.Market.rewardAccruedOff,
    ← View.u64 Rec.Market.premiumEwmaOff,
    ← View.u64 Rec.Market.markPriceOff, ← View.u64 Rec.Market.imBpsOff, ← View.u64 Rec.Market.mmBpsOff,
    ← View.u64 Rec.Market.minMmOff, ← View.u64 MARKET_HEAD, ← View.u64 Rec.Market.tradeFeeBpsOff,
    ← View.u64 Rec.Market.maxOiOff,
    ← View.u64 Rec.Market.maxMoveBpsOff, ← View.u64 Rec.Market.fundingCfgOff, ← View.u64 Rec.Market.lastOracleSlotOff,
    ← View.u64 Rec.Market.premiumSlotOff, ← View.u64 Rec.Market.fundingOwedOff⟩

/-- A position record. The second byte of its first word is the side (1 long, 2 short), the units are one number. -/
@[inline] def positionOf (word0 units entryK unpaid mm im lock : UInt64) : Position :=
  let side := (word0 >>> 8) &&& 0xFF
  ⟨pick (side ^^^ 1) 0 units, pick (side ^^^ 2) 0 units, entryK, unpaid, mm, im, lock⟩

def position : View 96 Position := do
  return positionOf (← View.u64 Rec.Leg.activeOff) (← View.u64 Rec.Leg.rawBasisOff) (← View.u64 Rec.Leg.entryKOff)
    (← View.u64 Rec.Leg.posPnlOff) (← View.u64 Rec.Leg.cachedMmOff) (← View.u64 Rec.Leg.cachedImOff)
    (← View.u64 Rec.Leg.lockedMmOff)

/-! ### The accounts that both operations check -/

/-- A portfolio account: ours, of the exact length, marked. -/
def portfolioSpec {ι : Type} : AccountSpec ι :=
  { writable := true, owner := .program, minSize := Rec.Portfolio.accountSize,
    exactSize := some Rec.Portfolio.accountSize, tag := some (0, Rec.Portfolio.marker) }

def dexSpec {ι : Type} : AccountSpec ι :=
  { owner := .program, minSize := Rec.Dex.size, exactSize := some Rec.Dex.size, tag := some (0, Rec.Dex.marker) }

/-- A market that is passed: ours, writable, of the exact length, marked. -/
def marketSpec {ι : Type} : AccountSpec ι :=
  { owner := .program, writable := true, minSize := Rec.Market.size, exactSize := some Rec.Market.size,
    tag := some (0, Rec.Market.marker) }

/-! ### Settled and up to date -/

/-- The side of the market on which the position is; zeros if it is on neither. -/
@[inline] def sideOf (m : MarketAsk) (p : Position) : Settle.Side :=
  ⟨pick p.long m.long.k (pick p.short m.short.k 0),
    pick p.long m.long.contracts (pick p.short m.short.contracts 0),
    pick p.long m.long.units (pick p.short m.short.units 0)⟩

@[inline] def isActive (word0 : UInt64) : Bool := (word0 >>> 32) &&& 0xFF == 0

/-- The position is up to date in this market: its price counter and margins are those of now, and its lock is full
if the trader has free money. An empty record passes. A record without units keeps the price counter it had: a flat
record with a gain that is still to be paid must not stop the trader from trading elsewhere. -/
@[inline] def upToDate (m : MarketAsk) (p : Position) (capital : UInt64) : Scalar Unit := do
  let side := sideOf m p
  let units ← checkedAdd p.long p.short
  let contracts ← Settle.contractsOf side units
  let t : Settle.Terms :=
    { mark := m.mark, imBps := m.imBps, mmBps := m.mmBps, minMargin := m.minMargin, lendBps := 0, active := true }
  let mm ← Settle.marginFor t side units contracts m.mmBps
  let im ← Settle.marginFor t side units contracts m.imBps
  Scalar.require (units == 0 || p.entryK == side.k) Err.invalidAccountData
  Scalar.require (p.mm == mm) Err.invalidAccountData
  Scalar.require (p.im == im) Err.invalidAccountData
  Scalar.require (p.lock ≤ p.mm) Err.invalidAccountData
  if capital != 0 then Scalar.require (p.lock == p.mm) Err.invalidAccountData

/-- What an unpaid gain in this market counts towards the initial margin (`Settle.credit`). -/
@[inline] def creditOf (m : MarketAsk) (unpaid : UInt64) : Scalar UInt64 :=
  Settle.credit { mark := 0, imBps := 0, mmBps := 0, minMargin := 0, lendBps := m.word0 >>> 48,
                  active := isActive m.word0 }
    ⟨m.cash, m.crossMarginBuffer, m.owed, m.lent⟩ unpaid

/-- 1 if the market is active and has no young price. -/
@[inline] def staleOf (m : MarketAsk) (slot : UInt64) : UInt64 :=
  if isActive m.word0 && !(Portfolio.young m.mark slot m.lastSlot m.maxStale) then 1 else 0

/-! ### One fill -/

/-- The numbers of a market that decide a fill. -/
@[inline] def termsOf (w : Market) : TradeStep.Terms :=
  { mark := w.mark, imBps := w.imBps, mmBps := w.mmBps, minMargin := w.minMargin, lendBps := w.word0 >>> 48
    active := isActive w.word0, feeBps := w.feeBps, maxContracts := w.maxContracts, lastSlot := w.lastSlot
    premTop := Funding.top w.fundingCfg w.maxMoveBps
    premSpeed := Funding.speed w.fundingCfg (Funding.top w.fundingCfg w.maxMoveBps)
    premium := w.feeBps != 0 }

/-- The numbers of a market that a fill changes. -/
@[inline] def bookOf (w : Market) : Book :=
  ⟨⟨w.kL, w.cL, w.uL⟩, ⟨w.kS, w.cS, w.uS⟩, ⟨w.cash, w.crossMarginBuffer, w.owed, w.lent⟩, w.openLegs, w.fees, w.premium,
    w.premiumSlot, w.fundingOwed⟩

/-- What a fill gives: the market, both positions, both tallies and the two credits. -/
structure Filled where
  (book : Book) (a b : Position) (n k : Tally) (creditA creditB : UInt64)

structure Stepped where
  (filled : Filled) (next : St)

/-- Both tallies and credits of one fill, added to the sums. -/
def tally (s : St) (v : Filled) : Scalar Stepped := do
  let dT ← checkedAdd s.dT v.n.debt
  let fT ← checkedAdd s.fT v.n.freed
  let gT ← checkedAdd s.gT v.n.gets
  let pT ← checkedAdd s.pT v.n.pays
  let counts ← checkedAdd s.counts
    ((if v.n.needsInitial then 1 else 0) + (if v.k.needsInitial then 65536 else 0))
  let dM ← checkedAdd s.dM v.k.debt
  let fM ← checkedAdd s.fM v.k.freed
  let gM ← checkedAdd s.gM v.k.gets
  let pM ← checkedAdd s.pM v.k.pays
  let credT ← checkedAdd s.credT v.creditA
  let credM ← checkedAdd s.credM v.creditB
  return ⟨v, ⟨dT, fT, gT, pT, counts, dM, fM, gM, pM, s.slot, credT, credM⟩⟩

/-! ### What is written back -/

/-- A position record: in use, its side, the units and the numbers. -/
@[inline] def positionWords (x : Position) : LeanSVM.Writes :=
  .put Rec.Leg.activeOff (1 + pick x.long 256 (pick x.short 512 0)) <|
    .put Rec.Leg.rawBasisOff (x.long + x.short) <|
  .put Rec.Leg.entryKOff x.entryK <| .put Rec.Leg.posPnlOff x.unpaid <| .put Rec.Leg.cachedMmOff x.mm <|
    .put Rec.Leg.cachedImOff x.im <| .put Rec.Leg.lockedMmOff x.lock .nil

@[inline] def bookWords (m : Book) : LeanSVM.Writes :=
  .put Rec.Market.oiLongOff m.long.contracts <| .put Rec.Market.rawBasisLongOff m.long.units <|
    .put Rec.Market.oiShortOff m.short.contracts <| .put Rec.Market.rawBasisShortOff m.short.units <|
  .put Rec.Market.realizedPoolOff m.pool.cash <| .put Rec.Market.crossMarginBufferOff m.pool.crossMarginBuffer <|
    .put Rec.Market.totalPosPnlOff m.pool.owed <| .put Rec.Market.crossMarginLentOff m.pool.lent <|
  .put Rec.Market.activeLegsOff m.openLegs <| .put Rec.Market.rewardAccruedOff m.fees <|
    .put Rec.Market.premiumEwmaOff m.premium <| .put Rec.Market.premiumSlotOff m.premiumSlot <|
    .put Rec.Market.fundingOwedOff m.fundingOwed .nil

/-! ### The end -/

def held : View 96 Held := do
  return ⟨← View.u64 Rec.Leg.lockedMmOff, ← View.u64 Rec.Leg.cachedMmOff, ← View.u64 Rec.Leg.rawBasisOff,
    ← View.u64 Rec.Leg.posPnlOff⟩

/-- The three words of a record that a portfolio's header sums. -/
def legSums : List Nat := [Rec.Leg.lockedMmOff.toNat, Rec.Leg.cachedMmOff.toNat, Rec.Leg.cachedImOff.toNat]

/-- A portfolio's free money and its three sums over the records. -/
@[inline] def headWords (capital lock mm im : UInt64) : LeanSVM.Writes :=
  .put Rec.Portfolio.capitalOff capital <| .put Rec.Portfolio.totalLockedMmOff lock <|
    .put Rec.Portfolio.totalMmOff mm <| .put Rec.Portfolio.totalImOff im .nil

/-- Free money after the fills (`TradeFill.Purse.settled`). -/
@[inline] def settled (capital debt freed gets pays : UInt64) : Scalar UInt64 := do
  let p ← TradeFill.Purse.settled ⟨capital, 0, 0, 0, ⟨debt, freed, gets, pays, false⟩⟩
  return p.free

/-- Fill up the lock of one traded position from the free money (`TradeFill.topUp`). A record with nothing in it is
erased. -/
def topUp : TopUp 96 St Held (Top St) where
  view := held
  compute maker s p := do
    let free := if maker then s.fM else s.fT
    let (purse, x) := TradeFill.topUp ⟨free, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩ ⟨0, 0, 0, 0, p.mm, 0, p.lock⟩
    Scalar.pure ⟨x.lock, p.raw, p.unpaid, ⟨s.dT, if maker then s.fT else purse.free, s.gT, s.pT, s.counts, s.dM,
      if maker then purse.free else s.fM, s.gM, s.pM, s.slot, s.credT, s.credM⟩⟩
  next t := t.s
  words t := .put Rec.Leg.lockedMmOff t.lock .nil
  empty t := t.lock == 0 && t.raw == 0 && t.unpaid == 0

/-- One side, after all fills (`TradeFill.Purse.check`). `need`: how many of its fills need initial margin. `stale`:
1 if one of its markets has no young price. -/
@[inline] def check (need gets pays stale free locked allMm allIm credit : UInt64) : Scalar Unit :=
  TradeFill.Purse.check ⟨free, locked, allMm, allIm, ⟨0, 0, gets, pays, need != 0⟩⟩ (stale == 0) credit

/-- Both sides are settled, the locks are filled up, both are checked, and the header of each portfolio gets its free
money and its three sums over the records. -/
def atEnd : AtEnd 96 Read Held Unit St (Top St) Sums where
  settle s a _ := do
    let t ← settled a.capT s.dT s.fT s.gT s.pT
    let m ← settled a.capM s.dM s.fM s.gM s.pM
    return ⟨s.dT, t, s.gT, s.pT, s.counts, s.dM, m, s.gM, s.pM, s.slot, s.credT, s.credM⟩
  topUp := some topUp
  takerSums := legSums
  makerSums := legSums
  check s _ _ t m :=
    match t, m with
    | [lockT, mmT, imT], [lockM, mmM, imM] => do
      check (s.counts &&& 0xFFFF) s.gT s.pT ((s.counts >>> 32) &&& 1) s.fT lockT mmT imT s.credT
      check ((s.counts >>> 16) &&& 0xFFFF) s.gM s.pM ((s.counts >>> 33) &&& 1) s.fM lockM mmM imM s.credM
      return ⟨s.fT, lockT, mmT, imT, s.fM, lockM, mmM, imM⟩
    | _, _ => Scalar.pure ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  takerHead c := headWords c.capT c.lockT c.mmT c.imT
  makerHead c := headWords c.capM c.lockM c.mmM c.imM

end Percolator.Core.Impl.TradeRecords
