import LeanSVM.Verify.DispatchRows
import Percolator.BufferPools.Impl.InitPool
import Percolator.BufferPools.Impl.Deposit
import Percolator.BufferPools.Impl.Withdraw
import Percolator.BufferPools.Impl.Close
import Percolator.BufferPools.Impl.Request
import Percolator.BufferPools.Impl.Cancel
import Percolator.BufferPools.Impl.Forfeit

/-!
# The BufferPools program, as compiled

The pools own a market's cross-margin buffer or its loss bankruptcy buffer. Nobody has a key to a pool: the market names
the pool's address as the one that may take the money out. Depositors hold shares.

Each entry checks the number of accounts and runs a handler of `BufferPools/Impl` (`initCrossMarginBufferRow` to
`forfeitRow` in `Proofs/ChecksInsideBufferPools.lean`). `dispatch` is the plain dispatch over the rows
(`dispatch_rows`), and the promises in `BufferPools/Audit` are about it.
-/
set_option autoImplicit false

namespace Percolator.BufferPoolsModule

open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator.BufferPoolsModule.Rec

def initCrossMarginBufferEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly InitPool.count (fun input =>
    unroll_entry (Handler.createEntry (newPool .crossMarginBuffer) (initPool .crossMarginBuffer) PErr.aliasedAccounts
        input))
    (input := input)

def initBankruptcyBufferEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly InitPool.count (fun input =>
    unroll_entry (Handler.createEntry (newPool .bankruptcyBuffer) (initPool .bankruptcyBuffer) PErr.aliasedAccounts
        input))
    (input := input)

def depositEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly deposit LeanSVM.getClockSlot PErr.aliasedAccounts input

def withdrawCrossMarginBufferEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Withdraw.count (fun input =>
    unroll_entry (Handler.entryPda ((poolSigns .crossMarginBuffer).storedBump Withdraw.pool Pool.bumpOff)
      (withdraw .crossMarginBuffer) PErr.aliasedAccounts (input := input)))
    (input := input)

def withdrawBankruptcyBufferEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Withdraw.count (fun input =>
    unroll_entry (Handler.entryPda ((poolSigns .bankruptcyBuffer).storedBump Withdraw.pool Pool.bumpOff)
      (withdraw .bankruptcyBuffer) PErr.aliasedAccounts (input := input)))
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
  [(0, initCrossMarginBufferEntry), (1, depositEntry), (2, withdrawCrossMarginBufferEntry), (3, closeReceiptEntry),
   (4, requestEntry), (5, cancelEntry), (6, forfeitEntry), (7, initBankruptcyBufferEntry),
   (8, withdrawBankruptcyBufferEntry)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)

/-- The program is the table. -/
theorem dispatch_rows : dispatch = CheckedDispatch.dispatchRows rows PErr.invalidInstruction := rfl

end Percolator.BufferPoolsModule
