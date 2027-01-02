import LeanSVM.Verify.StepHandler
import LeanSVM.Compiler.CertifyDriver
namespace Combo
open LeanSVM LeanSVM.Verify

@[noinline] def mark (record a i : UInt64) : SolanaM Unit := do
  storeU64 record 48 a
  storeU64 record 56 i

def c_w (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark (input + 1) (j + 1) (n - 1)) 0 n

def c_pm (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (j + 1) j) 0 4
  StepLoop.steps (fun j => mark input (n - 1) j) 0 4

def c_at (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input 1 j) 0 n
  StepLoop.steps (fun j => mark input (j + 1) (j + 1)) 0 n

def c_tw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (j + 1) (j + 1)) 0 n
  StepLoop.steps (fun j => mark (input + 1) (j + 1) (n - 1)) 0 n

def c_pma (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (j + 1) j) 0 4
  StepLoop.steps (fun j => mark input (n - 1) j) 0 4
  StepLoop.steps (fun j => mark input 1 j) 0 n

def c_pmat (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (j + 1) j) 0 4
  StepLoop.steps (fun j => mark input (n - 1) j) 0 4
  StepLoop.steps (fun j => mark input 1 j) 0 n
  StepLoop.steps (fun j => mark input (j + 1) (j + 1)) 0 n

def c_pmatw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (j + 1) j) 0 4
  StepLoop.steps (fun j => mark input (n - 1) j) 0 4
  StepLoop.steps (fun j => mark input 1 j) 0 n
  StepLoop.steps (fun j => mark input (j + 1) (j + 1)) 0 n
  StepLoop.steps (fun j => mark (input + 1) (j + 1) (n - 1)) 0 n

def c_aw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input 1 j) 0 n
  StepLoop.steps (fun j => mark (input + 1) (j + 1) (n - 1)) 0 n

def c_pw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (j + 1) j) 0 4
  StepLoop.steps (fun j => mark (input + 1) (j + 1) (n - 1)) 0 n

def c_mw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (n - 1) j) 0 4
  StepLoop.steps (fun j => mark (input + 1) (j + 1) (n - 1)) 0 n

def c_mt (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (n - 1) j) 0 4
  StepLoop.steps (fun j => mark input (j + 1) (j + 1)) 0 n

def c_ma (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (n - 1) j) 0 4
  StepLoop.steps (fun j => mark input 1 j) 0 n

def c_pa (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (j + 1) j) 0 4
  StepLoop.steps (fun j => mark input 1 j) 0 n

def c_pt (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (j + 1) j) 0 4
  StepLoop.steps (fun j => mark input (j + 1) (j + 1)) 0 n

def c_xy (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input j j) 0 n
  StepLoop.steps (fun j => mark j input j) 0 n

def c_xyz (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input j j) 0 n
  StepLoop.steps (fun j => mark j input j) 0 n
  StepLoop.steps (fun j => mark j j input) 0 n

def c_xa (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input j j) 0 n
  StepLoop.steps (fun j => mark input 1 j) 0 n

def c_matw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (n - 1) j) 0 4
  StepLoop.steps (fun j => mark input 1 j) 0 n
  StepLoop.steps (fun j => mark input (j + 1) (j + 1)) 0 n
  StepLoop.steps (fun j => mark (input + 1) (j + 1) (n - 1)) 0 n

def c_patw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (j + 1) j) 0 4
  StepLoop.steps (fun j => mark input 1 j) 0 n
  StepLoop.steps (fun j => mark input (j + 1) (j + 1)) 0 n
  StepLoop.steps (fun j => mark (input + 1) (j + 1) (n - 1)) 0 n

def c_pmtw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (j + 1) j) 0 4
  StepLoop.steps (fun j => mark input (n - 1) j) 0 4
  StepLoop.steps (fun j => mark input (j + 1) (j + 1)) 0 n
  StepLoop.steps (fun j => mark (input + 1) (j + 1) (n - 1)) 0 n

def c_pmaw (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  StepLoop.steps (fun j => mark input (j + 1) j) 0 4
  StepLoop.steps (fun j => mark input (n - 1) j) 0 4
  StepLoop.steps (fun j => mark input 1 j) 0 n
  StepLoop.steps (fun j => mark (input + 1) (j + 1) (n - 1)) 0 n

end Combo
