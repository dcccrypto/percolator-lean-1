import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.HandlerClosesForm
import Percolator.BufferPools.Impl.Records

/-!
# Percolator.BufferPools.Impl.Close

Op 3 `CloseReceipt`, as one declared handler.
-/

namespace Percolator.BufferPoolsModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator.BufferPoolsModule.Rec

accounts CloseReceipt := receipt, owner

open CloseReceipt LeanSVM.Verify.Query in
/-- The checks of Op 3 (`CloseReceipt`): only the owner, and only an empty receipt.
    Accounts: `receipt (W), owner (W, S)`. Ix data: `[3]`. More than two accounts are refused. -/
@[inline] def emptyReceipt (_ : UInt64) : Handler 1 (Fin CloseReceipt.count) 1 Unit Unit where
  targets := fun _ => receipt
  specs := [(receipt, Receipt.account { writable := true }), (owner, { writable := true, signer := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check (← same (Receipt.q.owner receipt) (.account owner)) PErr.ownerMismatch
    check ((← Receipt.q.shares receipt) == 0) IErr.sharesNonzero
  compute := fun _ _ => return ()
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ slot _ => ⟨EVT_POOL_CLOSE, slot, 0, 0, 0⟩

/-- Op 3: after the checks the receipt is closed, and all of its lamports go to the owner. -/
@[inline] def closeReceipt (now : UInt64) := (emptyReceipt now).closes 0 CloseReceipt.owner

end Percolator.BufferPoolsModule
