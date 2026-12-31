import LeanSVM
import LeanSVM.Verify.Harness

/-!
# A load that leaves the account's data and lands in the program's stack

The index `i` comes from the instruction, and the check `i < dataLen` is missing. The sum `dataPtr + i` wraps, so `i`
can name an address in the stack. The model has 0 there. The compiled program has its own words there: the count of
`stackAlloc`, and registers it has spilled. `svm-runner/tests/stray_loads.rs` runs the same programs on LiteSVM.
-/

open LeanSVM

namespace Examples.StrayLoads

/-- The account and the index in the instruction. -/
@[always_inline, inline] private def accountAndIndex (input : Ptr) : SolanaM (AccountView × UInt64) := do
  let (account, ix, _) ← Input.parse1 input
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  return (account, ← loadU64 ix.ptr 0)

/-- One flag byte per member. Member `i` passes if its flag is set. Also reads the clock into a buffer. -/
def gate (input : Ptr) : SolanaM Unit := do
  let (account, i) ← accountAndIndex input
  let clock ← stackAlloc 40
  let _ ← getClock clock
  let flag ← loadU8 (AccountView.dataPtr account + i)
  SolanaM.require (flag != 0) 7

/-- `gate` with the check. -/
def gateChecked (input : Ptr) : SolanaM Unit := do
  let (account, i) ← accountAndIndex input
  let clock ← stackAlloc 40
  let _ ← getClock clock
  SolanaM.require (i < (← AccountView.dataLen account)) 8
  let flag ← loadU8 (AccountView.dataPtr account + i)
  SolanaM.require (flag != 0) 7

/-- `gate` with the address checked to be in the input, not against the length of the data. -/
def gateInput (input : Ptr) : SolanaM Unit := do
  let (account, i) ← accountAndIndex input
  let clock ← stackAlloc 40
  let _ ← getClock clock
  let flag ← loadU8 (← inputAddr (AccountView.dataPtr account + i) 1)
  SolanaM.require (flag != 0) 7

/-- Returns the word at `i`: the load is made by a syscall. -/
def wordAt (input : Ptr) : SolanaM Unit := do
  let (account, i) ← accountAndIndex input
  let clock ← stackAlloc 40
  let _ ← getClock clock
  setReturnData (AccountView.dataPtr account + i) 8

/-- No stack buffer. Ten words stay live over the load, more than there are registers. Word 10 gets the word at `i`,
word 11 a mix of the ten. -/
def tenWords (input : Ptr) : SolanaM Unit := do
  let (account, i) ← accountAndIndex input
  let d := AccountView.dataPtr account
  let a0 ← loadU64 d 0
  let a1 ← loadU64 d 8
  let a2 ← loadU64 d 16
  let a3 ← loadU64 d 24
  let a4 ← loadU64 d 32
  let a5 ← loadU64 d 40
  let a6 ← loadU64 d 48
  let a7 ← loadU64 d 56
  let a8 ← loadU64 d 64
  let a9 ← loadU64 d 72
  let w ← loadU64 (d + i)
  storeU64 d 80 w
  storeU64 d 88 (((((((((a0 * a1) ^^^ a2) * a3) ^^^ a4) * a5) ^^^ a6) * a7) ^^^ a8) * a9 + (a0 ^^^ a5) * (a1 ^^^ a6))

open LeanSVM.Verify LeanSVM.Verify.Harness

private def program : Pubkey := testPubkey 9

/-- One account of the program with these data, and the index. -/
private def tx (data : List UInt8) (i : UInt64) : HarnessTx :=
  { programId := program
    accounts := [ { key := testPubkey 1, owner := program, data := bytesOfList data, isWritable := true } ]
    ixData := bytesOfList (u64LeBytes i) }

/-- The first account's data. -/
private def dataAt : UInt64 := ACC_MEM_LO + 96

private def noFlags : List UInt8 := List.replicate 16 0
private def words : List UInt8 := (List.range 96).map fun k => if k < 80 then UInt8.ofNat (k + 1) else 0

/-- The word at `0x20003FFF8`, the last of the stack. -/
private def lastWord : UInt64 := 0x20003FFF8 - dataAt

-- A set flag passes, an unset one does not.
#guard (tx (1 :: noFlags) 0).succeeds gate
#guard (tx noFlags 0).errCode? gate == some 7
-- In the model nobody passes with an index in the stack.
#guard (tx noFlags lastWord).errCode? gate == some 7
#guard (tx noFlags lastWord).errCode? gateChecked == some 8
#guard (tx noFlags lastWord).errCode? gateInput == some Err.invalidAccountData
#guard (tx noFlags lastWord).succeeds wordAt

/-- What `tenWords` reads at an address, in the model. -/
private def wordRead (address : UInt64) : Option UInt64 :=
  match (tx words (address - dataAt)).run tenWords with
  | SvmStep.ok _ s => some (s.readU64 (dataAt + 80))
  | SvmStep.err _ _ => none

-- In the model every word of the first stack frame is 0. A word of the account is what it is.
#guard (List.range 512).all fun k => wordRead (0x200000000 + 8 * UInt64.ofNat k) == some 0
#guard wordRead dataAt == some 0x0807060504030201

end Examples.StrayLoads
