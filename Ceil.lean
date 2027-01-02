import LeanSVM
open LeanSVM

/-- The program of lean-svm#225. -/
def CeilProbe.out (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (do
    let a ← loadU64 input 8
    let b ← loadU64 input 16
    let r ← LeanSVM.Math.mulDiv64Ceil a b 1000000
    SolanaM.require (r <= 5) 1) s

def CeilProbe.floor (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (do
    let a ← loadU64 input 8
    let b ← loadU64 input 16
    let r ← LeanSVM.Math.mulDiv64 a b 1000000
    SolanaM.require (r <= 5) 1) s

/-- Ends in a plain value or in `checkedAdd64` (inlined), like `mulDiv64Ceil`; no loop, no call. -/
@[noinline] def CeilProbe.up (a : UInt64) : SolanaM UInt64 := do
  if a == 9 then return a else checkedAdd64 a 1

def CeilProbe.tailValue (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (do
    let a ← loadU64 input 8
    let r ← CeilProbe.up a
    SolanaM.require (r <= 5) 1) s

/-- One level more: the call of `mulDiv64` and a plain value after it. -/
@[noinline] def CeilProbe.mid (a b : UInt64) : SolanaM UInt64 := do
  let q ← LeanSVM.Math.mulDiv64 a b 1000000
  return q + 1

def CeilProbe.nested (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (do
    let a ← loadU64 input 8
    let b ← loadU64 input 16
    let r ← CeilProbe.mid a b
    SolanaM.require (r <= 5) 1) s

/-- `mulDiv64Ceil` with the product in place of the call of `mulDiv64`: the same returns, no call. -/
@[noinline] def CeilProbe.flat (a b denom : UInt64) : SolanaM UInt64 := do
  SolanaM.require (denom != 0) Err.arithmeticOverflow
  if a == 0 || b == 0 then
    return 0
  let q := (a * b) / denom
  if (a ||| b) <= 0xFFFFFFFF then
    if (a * b) % denom == 0 then return q
    else checkedAdd64 q 1
  else
    if q * denom == a * b then return q
    else checkedAdd64 q 1

def CeilProbe.flatOut (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (do
    let a ← loadU64 input 8
    let b ← loadU64 input 16
    let r ← CeilProbe.flat a b 1000000
    SolanaM.require (r <= 5) 1) s
