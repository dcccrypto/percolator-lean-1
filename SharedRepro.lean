import LeanSVM.Verify.StepHandler

namespace SharedRepro
open LeanSVM LeanSVM.Verify

@[noinline] def mark (record a i : UInt64) : SolanaM Unit := do
  storeU64 record 48 a
  storeU64 record 56 i

def plusOne (input : Ptr) : SolanaM Unit :=
  StepLoop.steps (fun i => mark input (i + 1) i) 0 4

def minusOne (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  StepLoop.steps (fun i => mark input (n - 1) i) 0 4

-- neighbours, one loop each
def alone (input : Ptr) : SolanaM Unit :=
  StepLoop.steps (fun i => mark input 1 i) 0 4

def twice (input : Ptr) : SolanaM Unit :=
  StepLoop.steps (fun i => mark input (i + 1) (i + 1)) 0 4

def twoArgs (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  StepLoop.steps (fun i => mark (input + 1) (i + 1) (n - 1)) 0 n

def nested (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  StepLoop.steps (fun i => mark input (n - (i + 1)) (i + 1 + 1)) 0 n

def capturedOne (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  StepLoop.steps (fun i => mark input (n + 1) (1 - i)) 1 n

-- recursion written by hand: no `StepLoop`
@[noinline] def skip2 (base i n : UInt64) : SolanaM Unit := do
  if _h : i < n ∧ n < 1000 then
    storeU64 base 16 (i + 2)
    skip2 base (i + 2) n
  else return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have h1 := UInt64.lt_iff_toNat_lt.mp _h.1
  have h2 := UInt64.lt_iff_toNat_lt.mp _h.2
  have h3 : (1000 : UInt64).toNat = 1000 := rfl
  have h4 : (i + 2).toNat = i.toNat + 2 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
  omega

/-- A counter that goes up by two: no certificate, before and after. -/
def byTwo (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  skip2 input 0 n
end SharedRepro
