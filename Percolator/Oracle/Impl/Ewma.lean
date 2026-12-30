import LeanSVM.Program
import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.DslBoundCpiExt
import Percolator.Oracle.Compiled
import Percolator.Oracle.Records
import Percolator.Records
import Percolator.Oracle.Impl.Feed
import Percolator.Layout
import Percolator.Core.Impl.Funding
import Percolator.Oracle.Impl.Formats

/-!
# The crank of the EWMA oracle
-/

set_option autoImplicit false

namespace Percolator.EwmaOracle

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslPostStage LeanSVM.Verify.DslBranch LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslIxSysvar (queryU16)
open Percolator
open Percolator.OracleAdapter
open Percolator.Oracle

/-! ### Constants & Error Codes -/

def MAGIC_EWMA_ORACLE : UInt32 := 0x4F415745 -- "EWAO"

def MAX_MARK_HORIZON_SLOTS : UInt64 := 10_000_000 -- ~46 days at 400ms/slot (overflow-free birth check!)

namespace EErr
  def badFeeBudget    : UInt64 := 704
  def badPda          : UInt64 := 705
end EErr

/-! ### Pure Step & Birth-Check Specifications (shared by runtime & formal proofs!) -/

/-- Exact integer EV≤0 birth-check predicate (zero overflow in `UInt64` when
    `maxMoveBps ≤ BPS_DEN`, `maxFundBps ≤ MAX_FUND_8H_BPS`, `decaySlots ≤ 65535`,
    `irrecFeeBps ≤ BPS_DEN`, `markHorizonSlots ≤ MAX_MARK_HORIZON_SLOTS`):
    `2 * max(maxFundBps, maxMoveBps) * decaySlots * (markHorizonSlots + 72_000)
       ≤ irrecFeeBps * 72_000 * markHorizonSlots`. -/
@[inline] def evBudgetOkU64
    (maxMoveBps maxFundBps decaySlots irrecFeeBps markHorizonSlots : UInt64) : Bool :=
  let effRate := if maxFundBps > maxMoveBps then maxFundBps else maxMoveBps
  let lhs := 2 * effRate * decaySlots * (markHorizonSlots + SLOTS_PER_8H)
  let rhs := irrecFeeBps * SLOTS_PER_8H * markHorizonSlots
  lhs <= rhs

/-- Pure clamp-safe monotonic step from `curMark` toward `target` bounded by `maxStep`
    (with instant snap when `isEmpty = true`). -/
@[inline] def stepTowardU64
    (curMark target maxStep : UInt64) (isEmpty : Bool) : UInt64 :=
  if isEmpty then target
  else if target >= curMark then
    let d := target - curMark
    let s := if d < maxStep then d else maxStep
    curMark + s
  else
    let d := curMark - target
    let s := if d < maxStep then d else maxStep
    curMark - s

/-! ### Op 1 (`Crank`)

One declared handler. The second instruction byte names how the price is read, and the handler
checks that the config says the same. Accounts: `0: cfg (W)`, `1: mkt (W)`, `2: liveFeed`,
`3: ewoPda`, `4: percProg`. -/

/-- The config words a crank uses. -/
structure CrankCfg where
  lastLive : UInt64
  liveSlot : UInt64
  maxDrift : UInt64
  decay    : UInt64
  horizon  : UInt64
  maxConf  : UInt64
  maxAge   : UInt64
  band     : UInt16
  feedKind : UInt8
  bump     : UInt8

/-- The market words a crank uses. -/
structure CrankMkt where
  mark     : UInt64
  lastSlot : UInt64
  maxMove  : UInt64
  empty    : Bool
  premium  : UInt64

/-- A feed reading. `price` and `conf` count only when `fresh`. -/
structure Quote where
  fresh : Bool
  price : UInt64
  conf  : UInt64

/-- Everything the price decision of a crank depends on. -/
structure CrankIn where
  cfg   : CrankCfg
  mkt   : CrankMkt
  slot  : UInt64
  feed  : Quote

/-- The result: the pushed mark, and the new `lastLivePrice` and `lastLiveSlot`. -/
structure CrankOut where
  mark     : UInt64
  lastLive : UInt64
  liveSlot : UInt64

/-- `lastLive + d` and `lastLive - d`, kept inside `[BPS_DEN, MAX_PRICE]`, stop the mark. A mark
already past the edge in the direction of the push stays where it is. -/
@[inline] def clampToBand (mark cand lastLive d : UInt64) (up : Bool) : UInt64 :=
  if up then
    let hi := if d <= MAX_PRICE && lastLive <= MAX_PRICE - d then lastLive + d else MAX_PRICE
    if mark >= hi then mark else if cand <= hi then cand else hi
  else
    let lo := if lastLive > d && lastLive - d > BPS_DEN then lastLive - d else BPS_DEN
    if mark <= lo then mark else if cand >= lo then cand else lo

/-- The price decision of Op 1. Straight-line: every case is computed, then one is chosen. -/
@[inline] def crankPlan (i : CrankIn) : Query.Scalar CrankOut := do
  let m := i.mkt
  -- A mark of 0 is a market without a price yet.
  Query.Scalar.require ((m.mark == 0 || m.mark >= BPS_DEN) && m.mark <= MAX_PRICE &&
    m.maxMove >= 2 && m.maxMove <= BPS_DEN) PErr.invalidParams
  -- Without a price yet: only an empty market, and never a first price below $0.01.
  Query.Scalar.require (m.mark != 0 || (m.empty && i.feed.price >= BPS_DEN))
    PErr.invalidParams
  -- One step per slot.
  Query.Scalar.require (i.slot > m.lastSlot) OErr.feedStale
  let allowed ← Query.Scalar.mulDiv m.mark
    (if i.slot == m.lastSlot + 1 then m.maxMove >>> 1 else m.maxMove) BPS_DEN
  let limit ← Query.Scalar.mulDiv i.feed.price i.cfg.maxConf BPS_DEN
  let usable := i.feed.fresh && i.feed.price > 0 && i.feed.conf <= limit
  let target := if i.feed.price < BPS_DEN then BPS_DEN else i.feed.price
  -- The drift with the feed down: the premium, at most `maxMove` basis points, over `horizon`.
  let up := m.premium > PREM_ZERO
  let mag := if m.premium == 0 then 0 else
    if up then m.premium - PREM_ZERO else PREM_ZERO - m.premium
  let cap := m.maxMove * 100 * POS_SCALE
  let prem := if mag < cap then mag else cap
  let since := i.slot - m.lastSlot
  let dt := if since < i.cfg.decay then since else i.cfg.decay
  let perHorizon ← Query.Scalar.mulDiv m.mark prem PREM_FULL
  -- the whole units that fall into these slots: what one crank leaves of a unit, the next one counts
  let a := m.lastSlot % i.cfg.horizon
  let upTo ← Query.Scalar.mulDiv perHorizon (← DslArith.checkedAdd a dt) i.cfg.horizon
  let before ← Query.Scalar.mulDiv perHorizon a i.cfg.horizon
  let raw := upTo - before
  let nudge := if raw < allowed then raw else allowed
  let cand := if up then
      (if nudge <= MAX_PRICE - m.mark then m.mark + nudge else MAX_PRICE)
    else
      (if m.mark > nudge && m.mark - nudge > BPS_DEN then m.mark - nudge else BPS_DEN)
  let d ← Query.Scalar.mulDiv i.cfg.lastLive i.cfg.band.toUInt64 BPS_DEN
  let drift := clampToBand m.mark cand i.cfg.lastLive d up
  -- C-1: with the feed down, a repeat of the same price would keep `lastOracleSlot` fresh forever.
  Query.Scalar.require
    (usable || (!m.empty && i.cfg.lastLive != 0 && drift != m.mark && i.slot - i.cfg.liveSlot <= i.cfg.maxDrift))
      OErr.feedStale
  -- A mark at $0.01 does not follow a price below that. If it stood there and stayed fresh, nobody could leave alone.
  Query.Scalar.require (!usable || i.feed.price >= BPS_DEN || m.mark != BPS_DEN) OErr.feedStale
  let next := if usable then stepTowardU64 m.mark target allowed m.empty else drift
  -- The last good price goes only as far as it must to lie between the new mark and the feed: a mark on its way
  -- back after a drift does not take the band along.
  let lo := Min.min next target
  let hi := Max.max next target
  let near := Max.max lo (Min.min i.cfg.lastLive hi)
  return ⟨next, if usable then near else i.cfg.lastLive, if usable then i.slot else i.cfg.liveSlot⟩

/-- What the checks of one crank read. -/
structure CrankView where
  cfg   : CrankCfg
  mkt   : CrankMkt
  feed  : Quote

variable {ι : Type} {l : Nat}

@[inline] def crankCfgQ : Query (Fin 5) l CrankCfg := do
  let lastLive ← Query.word 0 Rec.Oracle.lastLivePriceOff
  let liveSlot ← Query.word 0 Rec.Oracle.lastLiveSlotOff
  let maxDrift ← Query.word 0 Rec.Oracle.maxDriftSlotsOff
  let decay ← Query.word 0 Rec.Oracle.decaySlotsOff
  let horizon ← Query.word 0 Rec.Oracle.markHorizonSlotsOff
  let maxConf ← Query.word 0 Rec.Oracle.maxConfBpsOff
  let maxAge ← Query.word 0 Rec.Oracle.maxFeedAgeOff
  let band ← queryU16 0 Rec.Oracle.ahBandBpsOff
  let feedKind ← Query.byte 0 Rec.Oracle.feedKindOff
  let bump ← Query.byte 0 Rec.Oracle.pdaBumpOff
  return { lastLive, liveSlot, maxDrift, decay, horizon, maxConf, maxAge, band, feedKind, bump }

/-- The premium is what is left of the market's premium at `now` (`Core/Audit/Funding.lean`). -/
@[inline] def crankMktQ (now : UInt64) : Query (Fin 5) l CrankMkt := do
  let mark ← Query.word 1 Percolator.Rec.Market.markPriceOff
  let lastSlot ← Query.word 1 Percolator.Rec.Market.lastOracleSlotOff
  let maxMove ← Query.word 1 Percolator.Rec.Market.maxMoveBpsOff
  let oiL ← Query.word 1 Percolator.Rec.Market.oiLongOff
  let oiS ← Query.word 1 Percolator.Rec.Market.oiShortOff
  let rL ← Query.word 1 Percolator.Rec.Market.rawBasisLongOff
  let rS ← Query.word 1 Percolator.Rec.Market.rawBasisShortOff
  let stored ← Query.word 1 Percolator.Rec.Market.premiumEwmaOff
  let since ← Query.word 1 Percolator.Rec.Market.premiumSlotOff
  let cfg ← Query.word 1 Percolator.Rec.Market.fundingCfgOff
  let speed := Percolator.Core.Impl.Funding.speed cfg (Percolator.Core.Impl.Funding.top cfg maxMove)
  return { mark, lastSlot, maxMove, empty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0,
           premium := Percolator.Core.Impl.Funding.premiumAt speed stored since now }

/-- The config's program and market. -/
@[inline] def crankMarketQ : Query (Fin 5) l Unit := do
  Query.check (← Query.same (.account 4) (.field 0 Rec.Oracle.percProgOff)) OErr.progMismatch
  Query.check (← Query.same (.account 1) (.field 0 Rec.Oracle.marketOff)) PErr.marketMismatch
  -- the same market as at Init: an address can get a new market after the old one is closed, and another
  -- DEX counts its own numbers
  Query.check (← Query.same (.field 1 Percolator.Rec.Market.dexOff) (.field 0 Rec.Oracle.dexOff)) PErr.marketMismatch
  Query.check ((← Query.word 1 Percolator.Rec.Market.marketIdOff) == (← Query.word 0 Rec.Oracle.marketIdOff))
    PErr.marketMismatch

/-- The live feed: the account and owner fixed at Init, in the format `kind`. -/
@[inline] def liveFeedQ (kind : UInt8) : Query (Fin 5) l Unit := do
  Query.check ((← Query.byte 0 Rec.Oracle.feedKindOff) == kind) OErr.badFeedFormat
  Query.check (← Query.same (.account 2) (.field 0 Rec.Oracle.liveFeedOff)) OErr.feedMismatch
  Query.check (← Query.same (.owner 2) (.field 0 Rec.Oracle.liveFeedOwnerOff)) Err.illegalOwner

@[inline] def crankViewQ (now : UInt64) (quote : CrankCfg → Query (Fin 5) 2 Quote) :
    Query (Fin 5) 2 CrankView := do
  crankMarketQ
  let cfg ← crankCfgQ
  let mkt ← crankMktQ now
  let feed ← quote cfg
  return ⟨cfg, mkt, feed⟩

/-- What a feed says, against an age limit. `see` is the reader of its format: the account must be a
publication of that format, and it is fresh if it is not dated in the future and young enough. A fresh
price is positive and at most `MAX_PRICE`. -/
@[inline] def quoteOf (pyth : Bool) (now : Now) (maxAge : UInt64) (see : Now → Query ι l Seen) :
    Query ι l Quote := do
  let s ← see now
  Query.check s.formed OErr.badFeedFormat
  let fresh := s.dated && freshAt pyth now s.time maxAge
  Query.check (!fresh || (s.price > 0 && s.price <= MAX_PRICE)) PErr.invalidParams
  return ⟨fresh, s.price, s.conf⟩

@[inline] def customRead (now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ now fun c => do
    liveFeedQ FEED_CUSTOM
    quoteOf false ⟨now, 0⟩ c.maxAge (seeCustom (2 : Fin 5))

@[inline] def chainlinkRead (now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ now fun c => do
    liveFeedQ FEED_CHAINLINK
    quoteOf false ⟨now, 0⟩ c.maxAge (seeChainlink (2 : Fin 5))

@[inline] def switchboardRead (now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ now fun c => do
    liveFeedQ FEED_SWITCHBOARD
    quoteOf false ⟨now, 0⟩ c.maxAge (seeSwitchboard (2 : Fin 5))

/-- Pyth ages are in seconds, so the read takes the unix time. The feed id given at Init must match. -/
@[inline] def pythRead (ts now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ now fun c => do
    liveFeedQ FEED_PYTH_V2
    quoteOf true ⟨now, ts⟩ c.maxAge (seePyth (2 : Fin 5) · true (.field 0 Rec.Oracle.liveFeedIdOff))

/-- `percolator::UpdateOracle(mkt, ewoPda, price)`, signed by `["ewma", cfg, bump]`. -/
@[inline] def updateOracleCall : BoundCpiSpecExt (Fin 5) CrankView CrankOut :=
  .signed (.field 0 Rec.Oracle.percProgOff) 4 184 24
    (fun _ _ o => IxBytes.u8 IxOp.updateOracle
      (IxBytes.u64 o.mark IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 1 true false (BoundEntries.cons 3 false true BoundEntries.nil))
    (fun a _ _ => { tag := TAG_EWMA_AUTH, seed1 := some (.account 0), bump := a.cfg.bump })

/-- The crank over one way of reading the price. -/
@[inline] def crank (read : UInt64 → Query (Fin 5) 2 CrankView) (now : UInt64) :
    Handler 1 (Fin 5) 2 CrankView CrankOut where
  targets := fun _ => 0
  specs :=
    [(0, { writable := true, owner := .program, minSize := Rec.Oracle.size,
           exactSize := some Rec.Oracle.size, tag := some (0, MAGIC_EWMA_ORACLE) }),
     (1, { owner := .account 4, minSize := Percolator.Rec.Market.size, exactSize := some Percolator.Rec.Market.size,
           tag := some ((0 : UInt64), MAGIC_MARKET) })]
  errAlias := PErr.aliasedAccounts
  read := read now
  compute := fun a slot => crankPlan ⟨a.cfg, a.mkt, slot, a.feed⟩
  fields := fun _ _ _ o =>
    Writes.nil
      |>.put Rec.Oracle.lastLiveSlotOff o.liveSlot
      |>.put Rec.Oracle.lastLivePriceOff o.lastLive
  event := fun _ slot o => ⟨1, o.mark, slot, o.lastLive, 0⟩
  after := fun a _ o p => callUpdateOracle (p.slot 0) (p.slot 1) (p.slot 3) (p.slot 4) o.mark a.cfg.bump

/-- The compiled call is the declared one. -/
theorem crank_after (read : UInt64 → Query (Fin 5) 2 CrankView) (now : UInt64) (a : CrankView) (slot : UInt64)
    (o : CrankOut) (p : Query.Cursor (Fin 5)) :
    (crank read now).after a slot o p = updateOracleCall.toAfter a slot o p := rfl

end Percolator.EwmaOracle
