import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.HandlerForm
import Percolator.BufferPools.Impl.Records

/-!
# Percolator.BufferPools.Impl.Cancel

Op 5 `CancelWithdraw`, as one declared handler.
-/

namespace Percolator.BufferPoolsModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator.BufferPoolsModule.Rec

accounts Cancel := receipt, owner

open Cancel LeanSVM.Verify.Query in
/-- Op 5 (`CancelWithdraw`): take back a queued withdrawal, if there is one. `startSlot` restarts, so that the time
    in the queue earns no rewards.
    Accounts: `receipt (W), owner (S)`. Ix data: `[5]`. More than two accounts are refused. -/
@[inline] def cancel (_ : UInt64) : Handler 1 (Fin Cancel.count) 1 Unit Unit where
  targets := fun _ => receipt
  specs := [(receipt, Receipt.account { writable := true }), (owner, { signer := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check (← same (Receipt.q.owner receipt) (.account owner)) PErr.ownerMismatch
    check ((← Receipt.q.pendingWithdrawShares receipt) != 0) IErr.withdrawNotRequested
  compute := fun _ _ => return ()
  fields := fun _ _ slot _ => Receipt.set
    [.pendingWithdrawShares 0, .withdrawUnlockSlot 0, .exitCapPayout 0, .startSlot slot]
  event := fun _ slot _ => ⟨EVT_POOL_CANCEL_WITHDRAW, slot, 0, 0, 0⟩

end Percolator.BufferPoolsModule
