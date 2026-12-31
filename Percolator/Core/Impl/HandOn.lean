import LeanSVM.Verify.Query

/-!
# When no gain is left, what is left in a resolved market goes home

Used by Ops 16 and 17. Three things go: the pool, a bankruptcy buffer that has no key, and a cross-margin buffer that
has no key. The pool goes to the cross-margin buffer if the market has a cross-margin buffer key, else to the rewards. A
bankruptcy buffer without a key goes to the rewards if the market names a reward recipient, else to the cross-margin
buffer. A cross-margin buffer without a key goes to the rewards. (A market with neither a cross-margin buffer key nor a
reward recipient is not meant to exist: all three then go to the rewards.)
-/
set_option autoImplicit false

namespace Percolator.Core.Impl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

/-- The four sums of a market afterwards. -/
structure Home where
  (pool crossMarginBuffer bankruptcyBuffer rewards : UInt64)

/-- Nothing moves while `gains` is not zero. Straight-line code: the amounts are zero when nothing moves. -/
@[inline] def handOn (gains pool crossMarginBuffer bankruptcyBuffer rewards : UInt64) (hasCrossMarginBuffer
    noBankruptcyBufferKey hasRecipient : Bool) :
    Scalar Home := do
  let done := gains == 0
  let fromPool := if done then pool else 0
  let loose := if done && noBankruptcyBufferKey then bankruptcyBuffer else 0
  let orphan := if done && !hasCrossMarginBuffer then crossMarginBuffer else 0
  -- what the cross-margin buffer receives; the rest goes to the rewards
  let poolIn := if hasCrossMarginBuffer then fromPool else 0
  let looseIn := if hasCrossMarginBuffer && !hasRecipient then loose else 0
  let toCrossMarginBuffer ← Scalar.add poolIn looseIn
  let crossMarginBuffer' ← Scalar.add (crossMarginBuffer - orphan) toCrossMarginBuffer
  let poolOut := if hasCrossMarginBuffer then 0 else fromPool
  let some_ ← Scalar.add poolOut (loose - looseIn)
  let toRewards ← Scalar.add some_ orphan
  let rewards' ← Scalar.add rewards toRewards
  return ⟨pool - fromPool, crossMarginBuffer', bankruptcyBuffer - loose, rewards'⟩

end Percolator.Core.Impl
