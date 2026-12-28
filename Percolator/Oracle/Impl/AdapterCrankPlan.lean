import LeanSVM.Verify.DslArith
import Percolator.Oracle.Impl.AdapterRecordPlan
import Percolator.Oracle.Impl.Now

/-!
# Percolator.Oracle.Impl.AdapterCrankPlan

What one adapter crank hands to Core, from the recorded sides and the market.
-/

set_option autoImplicit false

namespace Percolator.Oracle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith

/-- The limits the adapter was set up with, and the market's staleness limit. -/
structure CrankLimits where
  maxAge   : UInt64
  maxConf  : UInt64
  /-- Smoothing or after-hours: the base price is the average. -/
  smoothed : Bool
  /-- After-hours: the average is used even without a live base price. -/
  hybrid   : Bool
  /-- `market.maxStaleness`: how long an after-hours average is good. -/
  horizon  : UInt64

/-- The side was looked at in this slot, its newest publication is usable, and the stored one is
still inside the limits now. -/
@[inline] def liveNow (s : Side) (pyth : Bool) (lim : CrankLimits) (now : Now) : Bool :=
  s.lookedAt == now.slot && s.live && freshAt pyth now s.time lim.maxAge &&
    s.price != 0 && s.price <= MAX_PRICE && lim.maxConf <= BPS_DEN &&
    s.conf <= s.price * lim.maxConf / BPS_DEN

/-- The base price. An after-hours market takes the average, after a look at the base in this slot,
within `horizon` of the last publication that moved it. -/
@[inline] def basePrice (base : Side) (pyth : Bool) (a : Average) (lim : CrankLimits) (now : Now) :
    Query.Scalar UInt64 :=
  Query.Scalar.ite lim.hybrid
    (do
      Query.Scalar.require (base.lookedAt == now.slot && a.value != 0 && now.slot >= a.movedAt &&
        now.slot - a.movedAt <= lim.horizon) Percolator.OracleAdapter.OErr.feedStale
      return a.value)
    (do
      Query.Scalar.require (liveNow base pyth lim now) Percolator.OracleAdapter.OErr.feedStale
      return (if lim.smoothed then a.value else base.price))

/-- The price the market should move to: the base price, or base over quote in E6. -/
@[inline] def targetPrice (base : Side) (basePyth hasQuote : Bool) (quote : Side) (quotePyth : Bool)
    (a : Average) (lim : CrankLimits) (now : Now) : Query.Scalar UInt64 := do
  let b ← basePrice base basePyth a lim now
  Query.Scalar.require (b != 0 && b <= MAX_PRICE) PErr.invalidParams
  Query.Scalar.ite hasQuote
    (do
      Query.Scalar.require (liveNow quote quotePyth lim now) Percolator.OracleAdapter.OErr.feedStale
      let ratio := b * POS_SCALE / quote.price
      Query.Scalar.require (ratio > 0 && ratio <= MAX_PRICE) PErr.invalidParams
      return ratio)
    (Query.Scalar.pure b)

/-- The market words the step reads. -/
structure CrankMarket where
  mark     : UInt64
  maxMove  : UInt64
  lastSlot : UInt64
  /-- No open and no dead position. -/
  empty    : Bool

/-- From the mark towards `target`: straight there in an empty market. Otherwise at most `maxMove` of the mark (half
of it in the next slot). Refused: a price away from the mark when that share of the mark rounds to 0. -/
@[inline] def step (m : CrankMarket) (target slot : UInt64) : Query.Scalar UInt64 :=
  Query.Scalar.ite m.empty (Query.Scalar.pure target) do
    let eff := if slot == m.lastSlot + 1 && m.maxMove > 1 then m.maxMove >>> 1 else m.maxMove
    let allowed ← Query.Scalar.mulDiv m.mark eff BPS_DEN
    let gap := if target >= m.mark then target - m.mark else m.mark - target
    -- a crank that cannot move would only keep the old price looking new
    Query.Scalar.require (gap == 0 || allowed != 0) PErr.oracleClamp
    let s := if gap < allowed then gap else allowed
    return (if target >= m.mark then m.mark + s else m.mark - s)

/-- One crank. -/
@[inline] def adapterCrank (base : Side) (basePyth hasQuote : Bool) (quote : Side) (quotePyth : Bool)
    (a : Average) (lim : CrankLimits) (m : CrankMarket) (now : Now) : Query.Scalar UInt64 := do
  let target ← targetPrice base basePyth hasQuote quote quotePyth a lim now
  -- without a price yet: only an empty market, and never a first price below $0.01
  Query.Scalar.require (m.mark != 0 || (m.empty && target >= BPS_DEN)) PErr.invalidParams
  let next ← step m target now.slot
  -- with the base stopped, the mark again would keep the old price looking new
  Query.Scalar.require (!lim.hybrid || liveNow base basePyth lim now || next != m.mark)
    Percolator.OracleAdapter.OErr.feedStale
  return next

end Percolator.Oracle
