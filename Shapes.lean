import LeanSVM
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.MeaningJoinTest
set_option autoImplicit false
namespace LeanSVM.Lane.Shapes
open LeanSVM LeanSVM.Verify.MeaningJoinTest

def v1k2 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let w := if z = 0 then p else p + 1
  SolanaM.require (w ≤ n) 5
  if q ≤ n then log64 1 w 0 0 0 else
    if x + z * 0 ≤ 18446744073709551615 then log64 2 w 0 0 0 else SolanaM.fail 1

def v2k2 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let w ← if z = 0 then pure p else pure (p + 1)
  SolanaM.require (w ≤ n) 5
  if q ≤ n then log64 1 w 0 0 0 else
    if x + z * 0 ≤ 18446744073709551615 then log64 2 w 0 0 0 else SolanaM.fail 1

def v3k2 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let w ← if z = 0 then pure p else pure (p + 1)
  let y ← if x = 0 then pure q else pure (q + 1)
  SolanaM.require (w ≤ n) 5
  if y ≤ n then log64 1 w y 0 0 else
    if x + z * 0 ≤ 18446744073709551615 then log64 2 w y 0 0 else SolanaM.fail 1

def v4k2 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let t := if z = 0 then p else p + z
  if t ≤ n then (if q ≤ n then log64 1 t 0 0 0 else SolanaM.fail 3) else log64 2 t 0 0 0

def v5k2 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let next := if q == 0 then p else towards q p z
  let next := max x (min next n)
  SolanaM.require (q == 0 || distance next p <= z) 5
  storeU64 input 8 next
  storeU64 input 48 (distance next p)

def v6k2 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let done := z == 0
  let fromPool := if done then p else 0
  let poolIn := if x != 0 then fromPool else 0
  let r ← plus (n - poolIn) poolIn
  let out := if x != 0 then 0 else fromPool
  let s ← plus q (← plus out (p - fromPool))
  storeU64 input 64 (p - fromPool)
  storeU64 input 72 r
  storeU64 input 80 s

def v7k2 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  SolanaM.require (freshAt (z != 0) p q x n) 9
  let now := if z != 0 then q else p
  let age := if now > x then now - x else 0
  log64 age 0 0 0 0

def v8k2 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
  let p := a + b + c + d
  let q := a + b + c + e
  let p := p * p
  let q := q * q
  let p := p * p
  let q := q * q
  let cap := if z == 1 then (if p ≤ x then p else x) else x
  let capped := if (e &&& 2) != 0 then (if cap ≤ q then cap else q) else cap
  if (e &&& 4) != 0 && !(cap ≤ n && capped == cap) then log64 0 0 0 0 0 else
    if z == 1 && n < capped then log64 1 0 0 0 0 else log64 capped 0 0 0 0

def v1k5 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let w := if z = 0 then p else p + 1
  SolanaM.require (w ≤ n) 5
  if q ≤ n then log64 1 w 0 0 0 else
    if x + z * 0 ≤ 18446744073709551615 then log64 2 w 0 0 0 else SolanaM.fail 1

def v2k5 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let w ← if z = 0 then pure p else pure (p + 1)
  SolanaM.require (w ≤ n) 5
  if q ≤ n then log64 1 w 0 0 0 else
    if x + z * 0 ≤ 18446744073709551615 then log64 2 w 0 0 0 else SolanaM.fail 1

def v3k5 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let w ← if z = 0 then pure p else pure (p + 1)
  let y ← if x = 0 then pure q else pure (q + 1)
  SolanaM.require (w ≤ n) 5
  if y ≤ n then log64 1 w y 0 0 else
    if x + z * 0 ≤ 18446744073709551615 then log64 2 w y 0 0 else SolanaM.fail 1

def v4k5 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let t := if z = 0 then p else p + z
  if t ≤ n then (if q ≤ n then log64 1 t 0 0 0 else SolanaM.fail 3) else log64 2 t 0 0 0

def v5k5 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let next := if q == 0 then p else towards q p z
  let next := max x (min next n)
  SolanaM.require (q == 0 || distance next p <= z) 5
  storeU64 input 8 next
  storeU64 input 48 (distance next p)

def v6k5 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let done := z == 0
  let fromPool := if done then p else 0
  let poolIn := if x != 0 then fromPool else 0
  let r ← plus (n - poolIn) poolIn
  let out := if x != 0 then 0 else fromPool
  let s ← plus q (← plus out (p - fromPool))
  storeU64 input 64 (p - fromPool)
  storeU64 input 72 r
  storeU64 input 80 s

def v7k5 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  SolanaM.require (freshAt (z != 0) p q x n) 9
  let now := if z != 0 then q else p
  let age := if now > x then now - x else 0
  log64 age 0 0 0 0

def v8k5 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let cap := if z == 1 then (if p ≤ x then p else x) else x
  let capped := if (e &&& 2) != 0 then (if cap ≤ q then cap else q) else cap
  if (e &&& 4) != 0 && !(cap ≤ n && capped == cap) then log64 0 0 0 0 0 else
    if z == 1 && n < capped then log64 1 0 0 0 0 else log64 capped 0 0 0 0

def v1k6 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let w := if z = 0 then p else p + 1
  SolanaM.require (w ≤ n) 5
  if q ≤ n then log64 1 w 0 0 0 else
    if x + z * 0 ≤ 18446744073709551615 then log64 2 w 0 0 0 else SolanaM.fail 1

def v2k6 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let w ← if z = 0 then pure p else pure (p + 1)
  SolanaM.require (w ≤ n) 5
  if q ≤ n then log64 1 w 0 0 0 else
    if x + z * 0 ≤ 18446744073709551615 then log64 2 w 0 0 0 else SolanaM.fail 1

def v3k6 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let w ← if z = 0 then pure p else pure (p + 1)
  let y ← if x = 0 then pure q else pure (q + 1)
  SolanaM.require (w ≤ n) 5
  if y ≤ n then log64 1 w y 0 0 else
    if x + z * 0 ≤ 18446744073709551615 then log64 2 w y 0 0 else SolanaM.fail 1

def v4k6 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let t := if z = 0 then p else p + z
  if t ≤ n then (if q ≤ n then log64 1 t 0 0 0 else SolanaM.fail 3) else log64 2 t 0 0 0

def v5k6 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let next := if q == 0 then p else towards q p z
  let next := max x (min next n)
  SolanaM.require (q == 0 || distance next p <= z) 5
  storeU64 input 8 next
  storeU64 input 48 (distance next p)

def v6k6 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let done := z == 0
  let fromPool := if done then p else 0
  let poolIn := if x != 0 then fromPool else 0
  let r ← plus (n - poolIn) poolIn
  let out := if x != 0 then 0 else fromPool
  let s ← plus q (← plus out (p - fromPool))
  storeU64 input 64 (p - fromPool)
  storeU64 input 72 r
  storeU64 input 80 s

def v7k6 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  SolanaM.require (freshAt (z != 0) p q x n) 9
  let now := if z != 0 then q else p
  let age := if now > x then now - x else 0
  log64 age 0 0 0 0

def v8k6 (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  let b ← loadU64 input 8
  let c ← loadU64 input 16
  let d ← loadU64 input 24
  let e ← loadU64 input 32
  let n ← loadU64 input 40
  let z ← loadU64 input 48
  let x ← loadU64 input 56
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
  let cap := if z == 1 then (if p ≤ x then p else x) else x
  let capped := if (e &&& 2) != 0 then (if cap ≤ q then cap else q) else cap
  if (e &&& 4) != 0 && !(cap ≤ n && capped == cap) then log64 0 0 0 0 0 else
    if z == 1 && n < capped then log64 1 0 0 0 0 else log64 capped 0 0 0 0

end LeanSVM.Lane.Shapes
