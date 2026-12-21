import Percolator.Matchers.Audit.LimitMatcher

/-!
# Witness: L3 `LimitFillLegBound` (after #268) leaves `limitPrice = 0` trigger orders unbounded
# when the taker sends `mode ∈ {1, 4}` with any `takerLim ≠ 0`

The `maxMove` band clause is
`¬ ((mode = 1 ∨ mode = 4) ∧ takerLim ≠ 0) → |execP − markP| ≤ markP * maxMove / BPS_DEN`,
and the only maker price clause is guarded by `s0.limitPrice ≠ 0`. So a market-type (SL / TP /
trailing / TWAP, `limitPrice = 0`) order filled against a `mode = 1` taker with `takerLim = 1` may
be filled at price 1. The code cannot do this: for every non-`limit` order type `execP` comes from
`computeTriggerExecPrice` (`Percolator/LimitMatcher.lean:414-433`), whose slip is capped by
`maxDelta = markP * maxMove / BPS_DEN` regardless of `allowWide`, and then `execP > takerLim`
fails at `:531`.

`allowWide_stopMarket_fill_at_1`: Alice's stop-loss MARKET sell (trigger 0.90, 10 units, no expiry,
`limitPrice = 0`) has fired (mark 0.85). A `mode = 1` taker buying (side 0) with `takerLim = 1`
gets all 10 units at `execP = 1`. Both L3 predicates hold. The code's band is 42_500 around
850_000. The same request in `mode = 0` violates the promise (`mode0_same_fill_rejected`), so the
gap is exactly the `allowWide` waiver.
-/
namespace Percolator.Witness.LimitFillAllowWide

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.LimitMatcher Percolator.Matchers.Impl Percolator.Matchers.Audit

/-- Slot 0 of an 896-byte book: active sell stop-loss MARKET order, market 7, trigger 900_000,
    10 units, no expiry, latch clear; quote 0 = (`px`, `qty`). -/
def book (act : UInt8) (rem px qty : UInt64) : ByteArray :=
  patchFieldList BookOff.size.toNat
    [ (256 + OrdOff.active.toNat,       [act])
    , (256 + OrdOff.orderType.toNat,    [OrdType.stopLoss])
    , (256 + OrdOff.makerIsBuy.toNat,   [0])
    , (256 + OrdOff.flags.toNat,        [0])
    , (256 + OrdOff.ocoLink.toNat,      [0xFF])
    , (256 + OrdOff.marketId.toNat,     u64ToLeBytes 7)
    , (256 + OrdOff.limitPrice.toNat,   u64ToLeBytes 0)
    , (256 + OrdOff.triggerPrice.toNat, u64ToLeBytes 900_000)
    , (256 + OrdOff.remainingQty.toNat, u64ToLeBytes rem)
    , (256 + OrdOff.expirySlot.toNat,   u64ToLeBytes 0)
    , (16, u64ToLeBytes px)
    , (24, u64ToLeBytes qty) ]

def ctx0 : ByteArray := book 1 10 0 0
/-- Post-image: slot 0 fully filled and deactivated, quote 0 = (price 1, qty 10). -/
def ctx1 : ByteArray := book 0 0 1 10

/-- Op 2 request as Core Op 23 builds it: `k = 1`, `curSlot = 100`, leg 0 = `mode`, side 0
    (in mode 1 the taker is buying), market 7, `maxQty = 10`, `takerLim = 1`,
    `markP = 850_000`, `maxMove = 500` (Core writes `imBps - mmBps`). -/
def ixFill (mode side : UInt8) : ByteArray :=
  patchFieldList 80
    [ (0, [2]), (1, [1]), (16, u64ToLeBytes 100)
    , (32, [mode]), (33, [side]), (40, u64ToLeBytes 7), (48, u64ToLeBytes 10)
    , (56, u64ToLeBytes 1), (64, u64ToLeBytes 850_000), (72, u64ToLeBytes 500) ]

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
theorem allowWide_stopMarket_fill_at_1 :
    LimitFillLegBound ctx0 ctx1 (ixFill 1 0) (fun _ => 0) 0 ∧
    LimitFillBookInvariants ctx0 ctx1 1 (fun _ => 0) ∧
    -- the maker's order: stop-loss MARKET sell, latch clear, fired at this mark
    (readOrderSlot ctx0 0).orderType = OrdType.stopLoss ∧
    (readOrderSlot ctx0 0).makerIsBuy = 0 ∧
    (readOrderSlot ctx0 0).limitPrice = 0 ∧
    byteArrayReadU64 (ixFill 1 0) 64 ≤ (readOrderSlot ctx0 0).triggerPrice ∧
    -- the fill: all 10 units at price 1, far outside the band the code enforces for this order
    readQuotePrice ctx1 0 = 1 ∧ readQuoteQty ctx1 0 = 10 ∧
    (byteArrayReadU64 (ixFill 1 0) 64).toNat * (byteArrayReadU64 (ixFill 1 0) 72).toNat
      / BPS_DEN.toNat = 42_500 ∧
    42_500 < (byteArrayReadU64 (ixFill 1 0) 64).toNat - (readQuotePrice ctx1 0).toNat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [LimitFillLegBound, orderTriggerFired]
    decide +kernel
  · simp only [LimitFillBookInvariants]; decide +kernel
  all_goals decide +kernel

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
/-- Control: the same book, post-image and leg in `mode = 0` (taker buying via side 1) does NOT
    satisfy `LimitFillLegBound`; only the `allowWide` waiver admits the price-1 fill. -/
theorem mode0_same_fill_rejected :
    ¬ LimitFillLegBound ctx0 ctx1 (ixFill 0 1) (fun _ => 0) 0 := by
  simp only [LimitFillLegBound, orderTriggerFired]
  decide +kernel

#print axioms allowWide_stopMarket_fill_at_1
#print axioms mode0_same_fill_rejected

end Percolator.Witness.LimitFillAllowWide
