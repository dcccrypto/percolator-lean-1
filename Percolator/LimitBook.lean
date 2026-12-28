import LeanSVM.Verify.DispatchRows
import Percolator.LimitBook.Impl.Handlers

/-!
# The limit order book, as compiled

The entry checks the number of accounts and runs the handler of the opcode; the handlers are in `Impl/Handlers.lean`.
`entry` is the plain dispatch over the rows (`table` in `Matchers/Proofs/LimitBook.lean`), and the promises in
`Matchers/Audit/LimitBook.lean` are about it.
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.Verify.Handler (ClockNow getClockNow)

def initEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => initHandler) getClockSlot PErr.aliasedAccounts input
def quoteEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun now : ClockNow => quoteSteps now.unixTime now.slot) getClockNow PErr.aliasedAccounts input
def cancelEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => cancelHandler) getClockSlot PErr.aliasedAccounts input
def cancelAllEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => cancelAllHandler) getClockSlot PErr.aliasedAccounts input

def placeEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => placeHandler) getClockSlot PErr.aliasedAccounts input
def crankEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => crankHandler) getClockSlot PErr.aliasedAccounts input

def rows : CheckedDispatch.OpcodeRows :=
  [(0, CheckedDispatch.exactly 4 initEntry), (1, CheckedDispatch.exactly 2 placeEntry),
    (2, CheckedDispatch.exactly 3 quoteEntry),
    (3, CheckedDispatch.exactly 2 cancelEntry), (4, CheckedDispatch.exactly 2 cancelAllEntry),
    (5, CheckedDispatch.exactly 2 crankEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)

end Percolator.LimitBook
