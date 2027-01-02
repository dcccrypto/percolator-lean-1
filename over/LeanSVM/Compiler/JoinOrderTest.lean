/-
  Tests for `JoinOrder` (`lean-svm#228`): one definition, compiled four times in one file, each time after more internal
  ids have been used. Lean gives the join point another parameter order each time. The program is the same.
-/
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Runtime

set_option autoImplicit false

namespace LeanSVM.Compiler.JoinOrderTest

open Lean LeanSVM

/-- Use up `n` ids, as a theorem in front of the definition does. -/
elab "use_ids " n:num : command => do
  for _ in [0:n.getNat] do Elab.Command.liftCoreM (discard mkFreshId)

/-- The first `if` makes the rest a join point, and the second one a join point inside it. -/
macro "the_program " name:ident : command => `(
  def $name (input : Ptr) : SolanaM Unit := do
    let a ← loadU64 input 0
    let b ← loadU64 input 8
    let c ← loadU64 input 16
    let d ← loadU64 input 24
    let e ← loadU64 input 32
    let f ← loadU64 input 40
    if a == 0 then storeU64 input 48 1 else storeU64 input 48 2
    let mut x := 0
    if b == 0 then
      x := c + 1
      if d == 0 then storeU64 input 56 a else storeU64 input 56 b
      storeU64 input 64 (c * d + e * f)
    else
      storeU64 input 56 3
    storeU64 input 72 (x + f)
    storeU64 input 80 (e * d)
    storeU64 input 88 (c + b * a))

the_program first
use_ids 1
the_program second
use_ids 2
the_program third
use_ids 3
the_program fourth

def copies : List Name := [``first, ``second, ``third, ``fourth]

/-- The number of different source programs, as Lean compiled them, and of different ELF files. -/
def different (env : Environment) : Except String (Nat × Nat) := do
  let sources ← copies.mapM fun n => do
    let (m, _) ← LowerExtract.extractWritten env n
    return m.decls.map fun d => toString (repr (d.params, d.body))
  let files ← copies.mapM fun n => return (← compileEntrypointCertifiedStrict env n).elfBytes.data
  return (sources.eraseDups.length, files.eraseDups.length)

#eval show CoreM Unit from do
  match different (← getEnv) with
  | .error why => throwError why
  | .ok (sources, files) =>
    unless sources > 1 do throwError "Lean gives the four copies one parameter order: this tests nothing"
    unless files == 1 do throwError "{files} different ELF files of one program"

end LeanSVM.Compiler.JoinOrderTest
