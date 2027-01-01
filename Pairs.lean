import LeanSVM
import LeanSVM.Compiler.CertifyDriver

/-! Pairs of programs. `*Src` is compiled as it is. `*Swap` has the same source, and the code of `*Other`. -/
set_option autoImplicit false
namespace LeanSVM.Lane
open LeanSVM

@[noinline] def mixed (x y : UInt64) : SolanaM UInt64 := do
  if x = 77 then SolanaM.fail 7
  return x + y + x

/-- a comparison -/
def cmpSrc (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p
  let b ← loadU64 p 8
  if a ≤ b then log64 1 a b 0 0 else log64 2 a b 0 0
def cmpOther (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p
  let b ← loadU64 p 8
  if a < b then log64 1 a b 0 0 else log64 2 a b 0 0
def cmpSwap (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p
  let b ← loadU64 p 8
  if a ≤ b then log64 1 a b 0 0 else log64 2 a b 0 0

/-- the words after a call -/
def callSrc (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p
  let b ← loadU64 p 8
  let r ← mixed a b
  storeU64 p 16 (r - b)
  log64 r a b 0 0
def callOther (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p
  let b ← loadU64 p 8
  let r ← mixed a b
  storeU64 p 16 (r - a)
  log64 r a b 0 0
def callSwap (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p
  let b ← loadU64 p 8
  let r ← mixed a b
  storeU64 p 16 (r - b)
  log64 r a b 0 0

/-- a condition asked twice, with a join between -/
@[inline] def twice (p : Ptr) (again : UInt64 → UInt64 → UInt64 → Bool) : SolanaM Unit := do
  let x ← loadU64 p
  let y ← loadU64 p 8
  let z ← loadU64 p 16
  let w := if x ≤ 5 then y else z
  let v ← loadU64 p 24
  storeU64 p 32 (w + v)
  if again x y z then storeU64 p 40 (w + 1) else storeU64 p 40 (w + 2)
def twiceSrc (p : Ptr) : SolanaM Unit := twice p fun x _ _ => x ≤ 5
def twiceOther (p : Ptr) : SolanaM Unit := twice p fun x y _ => if y ≤ 5 then x ≤ 5 else x ≤ 4
def twiceSwap (p : Ptr) : SolanaM Unit := twice p fun x _ _ => x ≤ 5

/-- a loop that is entered from two places -/
@[noinline] def mark (base i n : UInt64) : SolanaM Unit := do
  if _h : i < n then
    storeU64 base 16 i
    mark base (i + 1) n
  else return ()
termination_by (n - i).toNat
decreasing_by
  rw [UInt64.lt_iff_toNat_lt] at _h
  have hn := n.toNat_lt
  have h1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, UInt64.toNat_one]; omega
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega),
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), h1]
  omega
def loopSrc (p : Ptr) : SolanaM Unit := do
  let n ← loadU64 p
  let c ← loadU64 p 8
  if c = 0 then mark p 0 n else
    storeU64 p 24 c
    mark p 0 n
def loopOther (p : Ptr) : SolanaM Unit := do
  let n ← loadU64 p
  let c ← loadU64 p 8
  if c = 0 then mark p 0 n else
    storeU64 p 24 c
    mark p 1 n
def loopSwap (p : Ptr) : SolanaM Unit := do
  let n ← loadU64 p
  let c ← loadU64 p 8
  if c = 0 then mark p 0 n else
    storeU64 p 24 c
    mark p 0 n

/-- two facts that are opposite, and two that are nearly so -/
@[inline] def near (p : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← loadU64 p
  let y ← loadU64 p 8
  let w ← if x ≤ 5 then (if k < x then pure 9 else pure y) else pure (y + 1)
  storeU64 p 16 w
  storeU64 p 24 (w + x)
def nearSrc (p : Ptr) : SolanaM Unit := near p 5
def nearOther (p : Ptr) : SolanaM Unit := near p 4
def nearSwap (p : Ptr) : SolanaM Unit := near p 5

/-- what one path knows besides the condition that all of them decide -/
def keptSrc (p : Ptr) : SolanaM Unit := do
  let x ← loadU64 p
  let y ← loadU64 p 8
  let z ← loadU64 p 16
  let f := if x ≤ 5 then (0 : UInt64) else if y ≤ z then 0 else 1
  let s ← if x ≤ 5 then pure y else pure (y + z)
  storeU64 p 24 f
  storeU64 p 32 s
def keptOther (p : Ptr) : SolanaM Unit := do
  let x ← loadU64 p
  let y ← loadU64 p 8
  let z ← loadU64 p 16
  let f := if x ≤ 5 then (0 : UInt64) else if y ≤ x then 0 else 1
  let s ← if x ≤ 5 then pure y else pure (y + z)
  storeU64 p 24 f
  storeU64 p 32 s
def keptSwap (p : Ptr) : SolanaM Unit := do
  let x ← loadU64 p
  let y ← loadU64 p 8
  let z ← loadU64 p 16
  let f := if x ≤ 5 then (0 : UInt64) else if y ≤ z then 0 else 1
  let s ← if x ≤ 5 then pure y else pure (y + z)
  storeU64 p 24 f
  storeU64 p 32 s

/-- sums that are the same number, and sums that are not -/
def sumSrc (p : Ptr) : SolanaM Unit := do
  let x ← loadU64 p
  let a ← loadU64 p 8
  let b ← loadU64 p 16
  let n ← loadU64 p 24
  let t := if b = 0 then x - (a + b) else x - (a + b) + b
  if t ≤ n then (if x - a ≤ n then log64 1 t 0 0 0 else SolanaM.fail 3) else log64 2 t 0 0 0
def sumOther (p : Ptr) : SolanaM Unit := do
  let x ← loadU64 p
  let a ← loadU64 p 8
  let b ← loadU64 p 16
  let n ← loadU64 p 24
  let t := if b = 0 then x - (a + b) else x - (a + b) + b
  if t ≤ n then (if x - b ≤ n then log64 1 t 0 0 0 else SolanaM.fail 3) else log64 2 t 0 0 0
def sumSwap (p : Ptr) : SolanaM Unit := do
  let x ← loadU64 p
  let a ← loadU64 p 8
  let b ← loadU64 p 16
  let n ← loadU64 p 24
  let t := if b = 0 then x - (a + b) else x - (a + b) + b
  if t ≤ n then (if x - a ≤ n then log64 1 t 0 0 0 else SolanaM.fail 3) else log64 2 t 0 0 0

open Lean Compiler.LCNF in
run_cmd Lean.Elab.Command.liftCoreM do
  for n in [`cmp, `call, `twice, `loop, `near, `kept, `sum] do
    let at' (s : String) := (`LeanSVM.Lane).str (n.toString ++ s)
    let some d ← getMonoDecl? (at' "Other") | throwError "{n}"
    let d := { d with name := at' "Swap" }
    d.saveMono

end LeanSVM.Lane
