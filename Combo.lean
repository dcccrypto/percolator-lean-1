import LeanSVM.Verify.StepHandler
import LeanSVM.Compiler.CertifyDriver
namespace Combo
open LeanSVM LeanSVM.Verify

@[noinline] def stamp (base j off : UInt64) : SolanaM Unit := do
  storeU64 base 40 (j + off)
  storeU64 base 48 j
  return ()

def plusOne (input : Ptr) : SolanaM Unit :=
  StepLoop.steps (fun j => stamp input (j + 1) j) 0 4

def minusOne (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => stamp input (n - 1) j) 0 4

def c_P (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  storeU64 input 8 n
  plusOne input

def c_M (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  storeU64 input 8 n
  minusOne input

def c_PM (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  storeU64 input 8 n
  plusOne input
  minusOne input

def c_Ps (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  plusOne input
  storeU64 input 8 n

def c_Ms (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  minusOne input
  storeU64 input 8 n

def c_sP (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  storeU64 input 8 n
  plusOne input

def c_Pa (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  plusOne input
  StepLoop.steps (fun j => stamp input 1 j) 0 n

def c_Ma (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  minusOne input
  StepLoop.steps (fun j => stamp input 1 j) 0 n

def c_PMa (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  plusOne input
  minusOne input
  StepLoop.steps (fun j => stamp input 1 j) 0 n

def c_PMat (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  plusOne input
  minusOne input
  StepLoop.steps (fun j => stamp input 1 j) 0 n
  StepLoop.steps (fun j => stamp input (j + 1) (j + 1)) 0 n

def c_PMatw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  plusOne input
  minusOne input
  StepLoop.steps (fun j => stamp input 1 j) 0 n
  StepLoop.steps (fun j => stamp input (j + 1) (j + 1)) 0 n
  StepLoop.steps (fun j => stamp (input + 1) (j + 1) (n - 1)) 0 n

def c_at (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => stamp input 1 j) 0 n
  StepLoop.steps (fun j => stamp input (j + 1) (j + 1)) 0 n

def c_atw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => stamp input 1 j) 0 n
  StepLoop.steps (fun j => stamp input (j + 1) (j + 1)) 0 n
  StepLoop.steps (fun j => stamp (input + 1) (j + 1) (n - 1)) 0 n

def c_tw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => stamp input (j + 1) (j + 1)) 0 n
  StepLoop.steps (fun j => stamp (input + 1) (j + 1) (n - 1)) 0 n

def c_aw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => stamp input 1 j) 0 n
  StepLoop.steps (fun j => stamp (input + 1) (j + 1) (n - 1)) 0 n

def c_w (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => stamp (input + 1) (j + 1) (n - 1)) 0 n

def c_pa (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => stamp input (j + 1) j) 0 4
  StepLoop.steps (fun j => stamp input 1 j) 0 n

def c_pat (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => stamp input (j + 1) j) 0 4
  StepLoop.steps (fun j => stamp input 1 j) 0 n
  StepLoop.steps (fun j => stamp input (j + 1) (j + 1)) 0 n

def c_patw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => stamp input (j + 1) j) 0 4
  StepLoop.steps (fun j => stamp input 1 j) 0 n
  StepLoop.steps (fun j => stamp input (j + 1) (j + 1)) 0 n
  StepLoop.steps (fun j => stamp (input + 1) (j + 1) (n - 1)) 0 n

def c_PP (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  storeU64 input 8 n
  plusOne input
  plusOne input

def c_MM (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  storeU64 input 8 n
  minusOne input
  minusOne input

end Combo
