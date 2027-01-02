import LeanSVM.Compiler.CertifyDriver
namespace Guard
open LeanSVM

/-- The guard is `0 < bit`. Nothing is shared with the step. -/
@[noinline] def halfPos (base bit : UInt64) : SolanaM Unit := do
  if h : bit > 0 then
    storeU64 base 16 bit
    halfPos base (bit / 2)
  else return ()
termination_by bit.toNat
decreasing_by
  have h0 : 0 < bit.toNat := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_div]
  exact Nat.div_lt_self h0 (by decide)

/-- The same loop with the guard `bit = 0`. -/
@[noinline] def halfZero (base bit : UInt64) : SolanaM Unit := do
  if h : bit = 0 then return ()
  else
    storeU64 base 16 bit
    halfZero base (bit / 2)
termination_by bit.toNat
decreasing_by
  have h0 : 0 < bit.toNat := Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_div]
  exact Nat.div_lt_self h0 (by decide)

@[noinline] def downPos (base n : UInt64) : SolanaM Unit := do
  if h : n > 0 then
    storeU64 base 16 n
    downPos base (n - 1)
  else return ()
termination_by n.toNat
decreasing_by
  have h0 : 0 < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega), UInt64.toNat_one]
  omega

def halfPosEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  halfPos input n

def halfZeroEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  halfZero input n

def downPosEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  downPos input n
end Guard
