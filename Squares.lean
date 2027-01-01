import LeanSVM
import LeanSVM.Compiler.CertifyDriver
set_option autoImplicit false
namespace LeanSVM.Lane.Squares
open LeanSVM

def s0 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let x ← loadU64 input 48
  let i ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  SolanaM.require (p ≤ n) 5
  if q ≤ n then log64 1 x 0 0 0 else
    if x + i * 0 ≤ 18446744073709551615 then log64 2 x 0 0 0 else SolanaM.fail 1

def s1 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let x ← loadU64 input 48
  let i ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  SolanaM.require (p ≤ n) 5
  if q ≤ n then log64 1 x 0 0 0 else
    if x + i * 0 ≤ 18446744073709551615 then log64 2 x 0 0 0 else SolanaM.fail 1

def s2 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let x ← loadU64 input 48
  let i ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  SolanaM.require (p ≤ n) 5
  if q ≤ n then log64 1 x 0 0 0 else
    if x + i * 0 ≤ 18446744073709551615 then log64 2 x 0 0 0 else SolanaM.fail 1

def s3 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let x ← loadU64 input 48
  let i ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  SolanaM.require (p ≤ n) 5
  if q ≤ n then log64 1 x 0 0 0 else
    if x + i * 0 ≤ 18446744073709551615 then log64 2 x 0 0 0 else SolanaM.fail 1

def s4 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let x ← loadU64 input 48
  let i ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  SolanaM.require (p ≤ n) 5
  if q ≤ n then log64 1 x 0 0 0 else
    if x + i * 0 ≤ 18446744073709551615 then log64 2 x 0 0 0 else SolanaM.fail 1

def s5 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let x ← loadU64 input 48
  let i ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  SolanaM.require (p ≤ n) 5
  if q ≤ n then log64 1 x 0 0 0 else
    if x + i * 0 ≤ 18446744073709551615 then log64 2 x 0 0 0 else SolanaM.fail 1

def s6 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let x ← loadU64 input 48
  let i ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  SolanaM.require (p ≤ n) 5
  if q ≤ n then log64 1 x 0 0 0 else
    if x + i * 0 ≤ 18446744073709551615 then log64 2 x 0 0 0 else SolanaM.fail 1

def s7 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let x ← loadU64 input 48
  let i ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  SolanaM.require (p ≤ n) 5
  if q ≤ n then log64 1 x 0 0 0 else
    if x + i * 0 ≤ 18446744073709551615 then log64 2 x 0 0 0 else SolanaM.fail 1

def s8 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let x ← loadU64 input 48
  let i ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  SolanaM.require (p ≤ n) 5
  if q ≤ n then log64 1 x 0 0 0 else
    if x + i * 0 ≤ 18446744073709551615 then log64 2 x 0 0 0 else SolanaM.fail 1

end LeanSVM.Lane.Squares
