import LeanSVM.Verify.StepHandler
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.TransactionHandler
namespace StepsRepro
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.StepHandler

@[noinline] def stamp (table ix j : UInt64) : SolanaM Unit := do
  storeU64 table 48 j
  storeU64 table 56 (ix + j)
  return ()

@[inline] def one (_now : UInt64) : Handler 1 (Fin 1) 8 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 64 })]
  errAlias := Err.invalidAccountData
  read := Query.arg 0
  compute := fun _ _ => return ()
  fields := fun _ v _ _ => Writes.nil |>.put 0 v
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

@[inline, dsl_unroll] def marks : Loop 1 UInt64 where
  table := 0
  count := fun _ => 4
  step := fun _ _ _ t => .ok t
  body := fun _ table ix j => stamp table ix j

/-- A handler with a loop. -/
def handlerEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (withLoop one marks) (pure 0 : SolanaM UInt64) Err.invalidAccountData input

/-- Only the walk and the loop. -/
def prefixEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (LeanSVM.Verify.DslGenericEntry.withPrefixFlat 1 input 7 fun p => do
    SolanaM.require (p.ix.len == 8) 1
    StepLoop.steps (marks.body 0 (AccountView.dataPtr (p.slot 0)) p.ix.ptr) 0 4)

/-- Without the unroller. -/
def plainEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  StepLoop.steps (fun j => stamp input (n + 8) j) 0 4
end StepsRepro
