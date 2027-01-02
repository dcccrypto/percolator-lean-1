import LeanSVM.Verify.StepHandler
import LeanSVM.Compiler.CertifyDriver
namespace Guard
open LeanSVM LeanSVM.Verify

@[noinline] def mark (record a i : UInt64) : SolanaM Unit := do
  storeU64 record 48 a
  storeU64 record 56 i

/-- Nothing shared with the step. -/
def cancelEight (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  StepLoop.steps (fun i => mark input (n - (i + 8) + 8) i) 0 4

def selfSub (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  StepLoop.steps (fun i => mark input (n - n + i) i) 0 4

/-- The same terms without the cancelling. -/
def plain (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  StepLoop.steps (fun i => mark input (n - (i + 8) + 9) i) 0 4
end Guard
