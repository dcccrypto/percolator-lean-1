import LeanSVM
import LeanSVM.Verify.StepLoop
open LeanSVM LeanSVM.Verify

@[noinline] def Near.put (base x : UInt64) : SolanaM Unit := do
  storeU64 base 40 x
  storeU64 base 48 x

/-- The step can fail. -/
@[noinline] def Near.may (base x : UInt64) : SolanaM Unit := do
  SolanaM.require (x != 7) 3
  storeU64 base 48 x

def Near.failing (input : Ptr) : SolanaM Unit := StepLoop.steps (fun j => Near.may input (j + 1)) 0 4
def Near.never (input : Ptr) : SolanaM Unit := StepLoop.steps (fun j => Near.put input (j + 1)) 0 4

/-- By hand, returns nothing. -/
def Near.handUnit (input : Ptr) (n : UInt64) : SolanaM Unit := do
  if h : n = 0 then return () else
    Near.put input n
    Near.handUnit input (n - 1)
termination_by n.toNat
decreasing_by exact (by have : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e); rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega)

/-- By hand, returns a value. -/
def Near.handValue (input : Ptr) (n acc : UInt64) : SolanaM UInt64 := do
  if h : n = 0 then return acc else
    Near.put input n
    Near.handValue input (n - 1) (acc + n)
termination_by n.toNat
decreasing_by exact (by have : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e); rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega)

/-- By hand, returns a truth value. -/
def Near.handBool (input : Ptr) (n : UInt64) : SolanaM Bool := do
  if h : n = 0 then return true else
    Near.put input n
    Near.handBool input (n - 1)
termination_by n.toNat
decreasing_by exact (by have : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e); rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega)

def Near.wrapUnit (input : Ptr) : SolanaM Unit := Near.handUnit input 4
def Near.wrapBool (input : Ptr) : SolanaM Bool := Near.handBool input 4
def Near.wrapValue (input : Ptr) : SolanaM UInt64 := Near.handValue input 4 0

def Near.e_failing (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  Near.failing input
  storeU64 input 8 n
def Near.e_failingLast (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  storeU64 input 8 n
  Near.failing input
def Near.e_never (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  Near.never input
  storeU64 input 8 n
def Near.e_neverTwice (input : Ptr) : SolanaM Unit := do
  Near.never input
  Near.failing input
  Near.never input
def Near.e_handUnit (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  Near.handUnit input 4
  storeU64 input 8 n
def Near.e_wrapUnit (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  Near.wrapUnit input
  storeU64 input 8 n
def Near.e_wrapValue (input : Ptr) : SolanaM Unit := do
  let r ← Near.wrapValue input
  storeU64 input 8 r
def Near.e_wrapBool (input : Ptr) : SolanaM Unit := do
  let r ← Near.wrapBool input
  if r then storeU64 input 8 1 else SolanaM.fail 9
