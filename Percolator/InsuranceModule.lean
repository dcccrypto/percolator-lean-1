import LeanSVM.Verify.DispatchRows
import Percolator.Insurance.Impl.InitPool
import Percolator.Insurance.Impl.Deposit
import Percolator.Insurance.Impl.Withdraw
import Percolator.Insurance.Impl.Close
import Percolator.Insurance.Impl.Request
import Percolator.Insurance.Impl.Cancel
import Percolator.Insurance.Impl.Forfeit

/-!
# The Insurance program, as compiled

The pools own a market's insurance or its loss buffer. Nobody has a key to a pool: the market names the pool's address
as the one that may take the money out. Depositors hold shares.

Each entry checks the number of accounts and runs a handler of `Insurance/Impl` (`initInsuranceRow` to `forfeitRow` in
`Proofs/ChecksInsideInsurance.lean`). `dispatch` is the plain dispatch over the rows (`dispatch_rows`), and the promises
in `Insurance/Audit` are about it.
-/
set_option autoImplicit false

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator.InsuranceModule.Rec

def initInsuranceEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly InitPool.count (fun input =>
    unroll_entry (Handler.createEntry (newPool .insurance) (initPool .insurance) PErr.aliasedAccounts input))
    (input := input)

def initBufferEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly InitPool.count (fun input =>
    unroll_entry (Handler.createEntry (newPool .buffer) (initPool .buffer) PErr.aliasedAccounts input))
    (input := input)

def depositEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly deposit LeanSVM.getClockSlot PErr.aliasedAccounts input

def withdrawInsuranceEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Withdraw.count (fun input =>
    unroll_entry (Handler.entryPda ((poolSigns .insurance).storedBump Withdraw.pool Pool.bumpOff)
      (withdraw .insurance) PErr.aliasedAccounts (input := input)))
    (input := input)

def withdrawBufferEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Withdraw.count (fun input =>
    unroll_entry (Handler.entryPda ((poolSigns .buffer).storedBump Withdraw.pool Pool.bumpOff)
      (withdraw .buffer) PErr.aliasedAccounts (input := input)))
    (input := input)

def closeReceiptEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly closeReceipt LeanSVM.getClockSlot PErr.aliasedAccounts input

def requestEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly request LeanSVM.getClockSlot PErr.aliasedAccounts input

def cancelEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly cancel LeanSVM.getClockSlot PErr.aliasedAccounts input

def forfeitEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly forfeit LeanSVM.getClockSlot PErr.aliasedAccounts input

/-- One declared handler for each opcode. `InitPool` and `Withdraw` have two, one for each kind of pool. -/
def rows : CheckedDispatch.OpcodeRows :=
  [(0, initInsuranceEntry), (1, depositEntry), (2, withdrawInsuranceEntry), (3, closeReceiptEntry),
   (4, requestEntry), (5, cancelEntry), (6, forfeitEntry), (7, initBufferEntry), (8, withdrawBufferEntry)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)

/-- The program is the table. -/
theorem dispatch_rows : dispatch = CheckedDispatch.dispatchRows rows PErr.invalidInstruction := rfl

end Percolator.InsuranceModule
