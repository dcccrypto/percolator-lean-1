import Percolator.Matchers.Audit.LimitMatcher

/-!
# Witness: L3 (`LimitFillCallerAuthReturnAndFrame`) states no fill-eligibility gate for resting orders

L3 binds each leg by `LimitFillLegBound` and the book by `LimitFillBookInvariants`
(`Percolator/Matchers/Audit/LimitMatcher.lean`). Neither mentions the request's `curSlot`
(`ix[16..24)`), the slot's `expirySlot`, its `triggerPrice`, the leg's `maxMove`, or the
postOnly / FOK / reduceOnly / pauseOnRamp flags; the only maker price clause is guarded by
`s0.limitPrice ≠ 0`. `tryFillOrderSlot` (`Percolator/LimitMatcher.lean:439-530`) rejects each case below.

`expired_untriggered_stopMarket_fill_at_1`: an EXPIRED (`expirySlot = 50 < curSlot = 100`),
UNTRIGGERED (sell stop at `900_000`, mark `1_000_000`, latch clear) stop-loss MARKET sell
(`limitPrice = 0`) filled in full at `execP = 1` with no `maxMove` satisfies both predicates.
The code returns `false` at :447 (expiry), :494 (not fired) and :526 (outside mark ± maxMove).
-/
namespace Percolator.Witness.LimitFill

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.LimitMatcher Percolator.Matchers.Impl Percolator.Matchers.Audit

/-- Slot 0 of an 896-byte book: active sell stop-loss MARKET order, market 7, trigger 900_000,
    10 units, GTD expiry 50; `rem`/`act` vary between pre- and post-image; quote 0 = (`px`, `qty`). -/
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
    , (256 + OrdOff.expirySlot.toNat,   u64ToLeBytes 50)
    , (16, u64ToLeBytes px)
    , (24, u64ToLeBytes qty) ]

def ctx0 : ByteArray := book 1 10 0 0
/-- Post-image: slot 0 fully filled and deactivated, quote 0 = (price 1, qty 10). -/
def ctx1 : ByteArray := book 0 0 1 10

/-- Op 2 request: `k = 1`, `curSlot = 100`, leg 0 = mode 0, taker long (buys), market 7,
    `maxQty = 10`, `takerLim = 0`, `markP = 1_000_000`, `maxMove = 0`. -/
def ixFill : ByteArray :=
  patchFieldList 80
    [ (0, [2]), (1, [1]), (16, u64ToLeBytes 100)
    , (32, [0]), (33, [1]), (40, u64ToLeBytes 7), (48, u64ToLeBytes 10)
    , (56, u64ToLeBytes 0), (64, u64ToLeBytes 1_000_000), (72, u64ToLeBytes 0) ]

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
theorem expired_untriggered_stopMarket_fill_at_1 :
    LimitFillLegBound ctx0 ctx1 ixFill 0 0 ∧
    LimitFillBookInvariants ctx0 ctx1 1 (fun _ => 0) ∧
    -- the facts that make `tryFillOrderSlot` return `false` on this request
    (readOrderSlot ctx0 0).orderType = OrdType.stopLoss ∧
    (readOrderSlot ctx0 0).makerIsBuy = 0 ∧
    (readOrderSlot ctx0 0).limitPrice = 0 ∧
    ((readOrderSlot ctx0 0).flags &&& OrdFlag.triggered) = 0 ∧
    (readOrderSlot ctx0 0).triggerPrice < byteArrayReadU64 ixFill 64 ∧
    (readOrderSlot ctx0 0).expirySlot ≠ 0 ∧
    (readOrderSlot ctx0 0).expirySlot < byteArrayReadU64 ixFill 16 ∧
    readQuotePrice ctx1 0 = 1 ∧ readQuoteQty ctx1 0 = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [LimitFillLegBound]; decide +kernel
  · simp only [LimitFillBookInvariants]; decide +kernel
  all_goals decide +kernel

#print axioms expired_untriggered_stopMarket_fill_at_1

end Percolator.Witness.LimitFill
