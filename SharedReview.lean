import LeanSVM.Verify.StepHandler
import LeanSVM.Verify.DslGenericEntry

set_option autoImplicit false

namespace SharedReview
open LeanSVM LeanSVM.Verify

theorem next {i n : UInt64} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have hlt := UInt64.lt_iff_toNat_lt.mp h
  have hn := n.toNat_lt
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)

/-- One join point gets `1`, the next counter, or a loaded word; `1` and the next counter are read again after it. -/
@[noinline] def joinLoop (base i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let x ← loadU64 base
    let y := if x == 7 then 1 else if x == 8 then i + 1 else x
    storeU64 base 16 y
    storeU64 base 24 1
    storeU64 base 32 (i + 1)
    joinLoop base (i + 1) n
  else return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  all_goals
    have hlt := UInt64.lt_iff_toNat_lt.mp h
    have h1 := next h
    omega

-- expect: passes
-- `jump` forgets `known`, so the join's parameter is an opaque word for all three jumps (Value.forget).
def joinEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  joinLoop input 0 n

/-- The bound is the literal `1`, which is the `1` of the step as well and is stored. -/
@[noinline] def belowOne (base i : UInt64) : SolanaM Unit := do
  if h : i < 1 then
    storeU64 base 16 1
    storeU64 base 24 (i + 1)
    belowOne base (i + 1)
  else return ()
termination_by (1 - i.toNat)
decreasing_by
  all_goals
    have hlt := UInt64.lt_iff_toNat_lt.mp h
    have one : (1 : UInt64).toNat = 1 := rfl
    have h1 := next h
    omega

-- expect: passes
-- The guard, the measure and the step all write `(1 : UInt64)` itself.
def boundOneEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input
  belowOne input i

structure Two where
  (first second : UInt64)

@[noinline] def put (base : UInt64) (p : Two) : SolanaM Unit := do
  storeU64 base 16 p.first
  storeU64 base 24 p.second

/-- A structure of the next counter and `1` lives across a call, and so does one with an opaque field. -/
@[noinline] def recordLoop (base i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let x ← loadU64 base
    let p : Two := ⟨i + 1, 1⟩
    let q : Two := ⟨x, i + 1⟩
    put base p
    put (base + 16) q
    put (base + 32) p
    put (base + 48) q
    recordLoop base (i + 1) n
  else return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  all_goals
    have hlt := UInt64.lt_iff_toNat_lt.mp h
    have h1 := next h
    omega

-- expect: passes
-- Value.abstract keeps the known fields of a record, vars and leaves both leave them out.
def recordEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  recordLoop input 0 n

/-- The next counter is stored first and then reaches the call of itself as a parameter of a join point
(`tally` of MeaningLoopTest with one more store). -/
@[noinline] def tallyNext (input : Ptr) (i count acc : UInt64) : SolanaM UInt64 := do
  if h : i < count then
    storeU64 input 8 (i + 1)
    let x ← loadU64 input
    if x == 7 then
      let s := acc + x
      let c := if s < acc then (1 : UInt64) else 0
      tallyNext input (i + 1) count (s + c)
    else
      let s := acc + (x ^^^ 5)
      let c := if s < acc then (3 : UInt64) else 0
      tallyNext input (i + 1) count (s + c)
  else return acc
termination_by (count.toNat - i.toNat)
decreasing_by
  all_goals
    have hlt := UInt64.lt_iff_toNat_lt.mp h
    have h1 := next h
    omega

-- expect: passes
-- The premise of the join is on a counter in its parameter; the jump proves it by `up_lt hg` for the known `i + 1`.
def tallyEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let sum ← tallyNext input 0 n 0
  storeU64 input 32 sum

/-- The `0` of the guard is shared with a store in front of the guard. -/
@[noinline] def zeroFirst (base n : UInt64) : SolanaM Unit := do
  storeU64 base 16 0
  if h : n = 0 then return ()
  else zeroFirst base (n - 1)
termination_by n.toNat
decreasing_by
  all_goals
    have h0 : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega), UInt64.toNat_one]
    omega

-- expect: refused
-- Before the commit too: only the step is `known`, the `0` is opaque after the store, so `Measure.decides` does not
-- find the guard. Message: "a call of SharedReview.zeroFirst where its counter is not checked".
def zeroSharedEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  zeroFirst input n

/-- Halving written as a division, shared with a store, and another word halved by the same `1`. -/
@[noinline] def halfLoop (base bit : UInt64) : SolanaM Unit := do
  if h : bit > 0 then
    let x ← loadU64 base
    storeU64 base 16 (bit / 2)
    storeU64 base 24 (x / 2)
    halfLoop base (bit / 2)
  else return ()
termination_by bit.toNat
decreasing_by
  all_goals
    have h0 : 0 < bit.toNat := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_div]
    exact Nat.div_lt_self h0 (by decide)

-- expect: passes
-- Measure.next writes `bit >>> 1`, which is what the compiler makes of the division; svm_same knows both.
def halfEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  halfLoop input n

/-- A long word made of the next counter is read twice, so it is bound by a `let` and then passed to a block. -/
@[noinline] def longLoop (base i n acc : UInt64) : SolanaM Unit := do
  if h : i < n then
    let a := (((((((((acc ^^^ (i + 1)) * 3 + 1) ^^^ 5) * 7 + 9) ^^^ 11) * 13 + 15) ^^^ 17) * 19 + 21) ^^^ 23) * 25
    storeU64 base 16 a
    storeU64 base 24 (i + 1)
    longLoop base (i + 1) n a
  else return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  all_goals
    have hlt := UInt64.lt_iff_toNat_lt.mp h
    have h1 := next h
    omega

-- expect: passes
-- The `let` names the long word only; the text of `i + 1` and `1` never names a `let`.
def longEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  longLoop input 0 n n

@[noinline] def note (base : UInt64) (last : Bool) (x : UInt64) : SolanaM Unit := do
  if last then storeU64 base 40 x else storeU64 base 48 x

/-- The next counter in a `Bool` that a join holds, `1` returned, and `1` as the code of a failure. -/
@[noinline] def answer (base i n : UInt64) : SolanaM UInt64 := do
  if h : i < n then
    storeU64 base 16 (i + 1)
    let x ← loadU64 base
    let last := x == 7 || i + 1 == n
    note base last 1
    note (base + 16) last (i + 1)
    if x == 9 then return 1
    if x == 10 then SolanaM.fail 1
    answer base (i + 1) n
  else return i
termination_by (n.toNat - i.toNat)
decreasing_by
  all_goals
    have hlt := UInt64.lt_iff_toNat_lt.mp h
    have h1 := next h
    omega

-- expect: passes
-- The function is read twice if the joins hold the `Bool` in two ways (`flags`); `known` is found again each time.
def answerEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let r ← answer input 0 n
  storeU64 input 64 r

end SharedReview
