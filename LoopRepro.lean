import LeanSVM.Verify.StepLoop
import LeanSVM.Verify.DslGenericEntry
namespace Percolator.LoopRepro
open LeanSVM LeanSVM.Verify

@[noinline] def stamp (base off j : UInt64) : SolanaM Unit := do
  storeU64 base 40 (j + off)
  storeU64 base 48 j
  return ()

/-- One call as the body. -/
def one (input : Ptr) : SolanaM Unit :=
  unroll_entry (do
    let n ← rawLoadU64 (input + 200)
    SolanaM.require (n ≤ 4) 1
    StepLoop.steps (fun j => stamp input n j) 0 n)

structure Now where
  (slot time : UInt64)
@[inline, dsl_unroll] def body (now : Now) (input : Ptr) (j : UInt64) : SolanaM Unit := stamp input now.slot j

/-- The body under a name that is unfolded. -/
def named (input : Ptr) : SolanaM Unit :=
  unroll_entry (do
    let n ← rawLoadU64 (input + 200)
    SolanaM.require (n ≤ 4) 1
    StepLoop.steps (body ⟨n, n⟩ input) 0 n)

/-- The same without the unroller. -/
def plain (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 (input + 200)
  SolanaM.require (n ≤ 4) 1
  StepLoop.steps (body ⟨n, n⟩ input) 0 n
end Percolator.LoopRepro
