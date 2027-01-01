import LeanSVM
import LeanSVM.Compiler.CertKernel

/-!
A flag that is 0 or 1 on every path. `--certify` accepts both programs. `svm_read_back` accepts `outlined` and
refuses `inlined`: after the join `svm_same` knows only that the flag is not 0, and needs that it is 1.

    lake build LeanSVM.Compiler.CertKernel && lake env lean Examples/FlagJoin.lean
-/

set_option autoImplicit false

namespace Examples.FlagJoin
open LeanSVM

@[noinline] def chooseCall (c : Bool) (a b : UInt64) : UInt64 := if c then a else b
@[inline] def choose (c : Bool) (a b : UInt64) : UInt64 := if c then a else b

def outlined (p : Ptr) : SolanaM Unit := do
  let was ← loadU64 p 0
  let a ← loadU64 p 8
  let b ← loadU64 p 16
  let c ← loadU64 p 24
  let live := chooseCall (a != 0) (chooseCall (b != 0 && c != 0) 1 0) (if was != 0 then 1 else 0) != 0
  storeU64 p 0 (if live then 1 else 0)

def inlined (p : Ptr) : SolanaM Unit := do
  let was ← loadU64 p 0
  let a ← loadU64 p 8
  let b ← loadU64 p 16
  let c ← loadU64 p 24
  let live := choose (a != 0) (choose (b != 0 && c != 0) 1 0) (if was != 0 then 1 else 0) != 0
  storeU64 p 0 (if live then 1 else 0)

end Examples.FlagJoin

namespace Outlined
svm_read_back Examples.FlagJoin.outlined
end Outlined

namespace Inlined
svm_read_back Examples.FlagJoin.inlined
end Inlined
