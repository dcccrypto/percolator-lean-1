import LeanSVM.Verify.StepHandler
import LeanSVM.Compiler.CertifyDriver
namespace Combo
open LeanSVM LeanSVM.Verify

@[noinline] def put (base x : UInt64) : SolanaM Unit := do
  storeU64 base 40 x
  storeU64 base 48 x

@[noinline] def get (base : UInt64) : SolanaM UInt64 := do
  let x ← loadU64 base 40
  loadU64 base (x &&& 8)

/-- Ends in the call of another function. -/
@[noinline] def viaPut (base x : UInt64) : SolanaM Unit := do
  storeU64 base 56 x
  put base (x + 1)

/-- The same and then `return ()`. -/
@[noinline] def viaPutReturn (base x : UInt64) : SolanaM Unit := do
  storeU64 base 56 x
  put base (x + 1)
  return ()

@[noinline] def viaPutStore (base x : UInt64) : SolanaM Unit := do
  put base (x + 1)
  storeU64 base 56 x

@[noinline] def viaGet (base x : UInt64) : SolanaM UInt64 := do
  storeU64 base 56 x
  get base

/-- Ends in a call on one side only. -/
@[noinline] def maybePut (base x : UInt64) : SolanaM Unit := do
  if x == 7 then storeU64 base 56 x else put base x

def c_tailThenStore (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  viaPut input n
  storeU64 input 8 n

def c_returnThenStore (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  viaPutReturn input n
  storeU64 input 8 n

def c_storeLastThenStore (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  viaPutStore input n
  storeU64 input 8 n

def c_tailLast (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  storeU64 input 8 n
  viaPut input n

def c_valueThenStore (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let r ← viaGet input n
  storeU64 input 8 r

def c_oneSideThenStore (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  maybePut input n
  storeU64 input 8 n

def c_directThenStore (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  put input n
  storeU64 input 8 n

def loops (input : Ptr) : SolanaM Unit :=
  StepLoop.steps (fun j => put input (j + 1)) 0 4

def c_loopThenStore (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  loops input
  storeU64 input 8 n

def c_loopLast (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  storeU64 input 8 n
  loops input
end Combo
