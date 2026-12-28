import LeanSVM.Verify.DispatchRows
import Percolator.Incentives.Impl.Init
import Percolator.Incentives.Impl.ApplyRate
import Percolator.Incentives.Impl.ApplyWeight
import Percolator.Incentives.Impl.OpenPool
import Percolator.Incentives.Impl.Claim
import Percolator.Incentives.Impl.Close
import Percolator.Incentives.Impl.Veto
import Percolator.Incentives.Impl.AddFirst
import Percolator.Incentives.Impl.OpenCheckpoint
import Percolator.Incentives.Impl.Submit
import Percolator.Incentives.Impl.AddTarget

/-!
# The Incentives program, as compiled

Each entry checks the number of accounts and runs a handler of `Incentives/Impl` (`initRow` to `vetoAddRow` in
`Proofs/ChecksInsideIncentives.lean`). `entry` is the plain dispatch over the rows (`entry_rows`), and the promises in
`Incentives/Audit` are about it.
-/
set_option autoImplicit false

namespace Percolator.Incentives
open LeanSVM LeanSVM.Verify

def initChecked (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryPda initAuthority (fun _ now => init now) (input := input))

def initEntry (input : Ptr) : SolanaM Unit := CheckedDispatch.exactly 3 initChecked refused input

def openPoolCreate (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createEntry newPool openPool Err.invalidAccountData input)

def openPoolEntry (input : Ptr) : SolanaM Unit := CheckedDispatch.exactly 5 openPoolCreate refused input

def submitEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly submit getClockSlot 1 input

def claimSigned (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryPda mintAuthority claim (input := input))

def claimEntry (input : Ptr) : SolanaM Unit := CheckedDispatch.exactly 8 claimSigned Err.invalidArgument input

def applyRateCreate (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createEntry rateMark applyRate Err.invalidAccountData input)

def applyRateEntry (input : Ptr) : SolanaM Unit := CheckedDispatch.exactly 5 applyRateCreate refused input

def addFirstCreate (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createEntry firstTarget addFirst Err.invalidAccountData input)

def addFirstEntry (input : Ptr) : SolanaM Unit := CheckedDispatch.exactly 5 addFirstCreate refused input

def closeAppliedEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly closeApplied getClockSlot 1 input
def closeCheckpointEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly closeCheckpoint getClockSlot 1 input

def vetoRateEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly vetoRate getClockSlot 1 input
def vetoWeightEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly vetoWeight getClockSlot 1 input
def vetoAddEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly vetoAdd getClockSlot 1 input

def addTargetCreate (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createEntry addedTarget addTarget Err.invalidAccountData input)

def addTargetEntry (input : Ptr) : SolanaM Unit := CheckedDispatch.exactly 6 addTargetCreate refused input

def applyWeightCreate (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createEntry weightMark applyWeight Err.invalidAccountData input)

def applyWeightEntry (input : Ptr) : SolanaM Unit := CheckedDispatch.exactly 6 applyWeightCreate refused input

def openCheckpointCreate (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createEntry newCheckpoint openCheckpoint Err.invalidAccountData input)

def openCheckpointEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly 6 openCheckpointCreate refused input

def rows : CheckedDispatch.OpcodeRows :=
  [(0, initEntry), (1, openPoolEntry), (2, submitEntry), (3, claimEntry), (4, applyRateEntry), (5, addFirstEntry),
    (6, closeCheckpointEntry), (7, closeAppliedEntry), (8, vetoRateEntry),
    (9, addTargetEntry), (10, vetoWeightEntry), (11, vetoAddEntry), (12, applyWeightEntry),
    (13, openCheckpointEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

/-- The entry point is the table. -/
theorem entry_rows : entry = CheckedDispatch.dispatchRows rows Err.invalidInstructionData := rfl

end Percolator.Incentives
