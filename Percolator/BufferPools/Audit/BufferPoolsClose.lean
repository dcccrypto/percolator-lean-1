import LeanSVM.Verify.PromiseSyntax
import Percolator.BufferPoolsModule

/-! Promises of Op 3 `CloseReceipt`.

Example of a whole way out (cancel, request, withdraw, close): `Proofs/ExitRow.lean`. -/

namespace Percolator.BufferPools.Audit
open LeanSVM LeanSVM.Verify Percolator.BufferPoolsModule
open Percolator.BufferPoolsModule.Rec (Receipt)

svm_call CloseReceipt accounts BufferPoolsModule.CloseReceipt entry BufferPoolsModule.dispatch opcode 3
  records receipt : Receipt

/-- Who may close, and when: exactly two different accounts, both writable, an empty receipt of this program, its owner
    signed. (Solana has far fewer than `2 ^ 64` lamports, so the last line always holds.) -/
def CloseReceipt.Allowed (d : CloseReceipt) : Prop :=
  d.metas.length = 2 ∧ d.Distinct ∧ d.receipt.writable ∧ d.owner.writable ∧
  IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧
  d.receipt.before.owner = d.owner.key ∧ d.owner.signed ∧ d.receipt.before.shares = 0 ∧
  d.owner.old.lamports.toNat + d.receipt.old.lamports.toNat < 2 ^ 64

/-- 1. Closing succeeds exactly when it is allowed. So nobody else can close your receipt, nobody can close a receipt
    that still has shares, and nothing can stop you from closing an empty one. -/
def CloseReceipt.OnlyAndAlwaysIfAllowed : Prop :=
  CloseReceipt.ExactlyThisManyAccounts ∧ ∀ d : CloseReceipt, d.ok ↔ d.Allowed

/-- 2. The receipt is gone: no lamports, no data, and it belongs to the System program. The owner gets exactly the
    lamports that it had. Nothing else changes, and no program is called. -/
def CloseReceipt.ReceiptIsGone : Prop := ∀ d : CloseReceipt, d.ok →
  d.receipt.Closed ∧ d.owner.committed = { d.owner.old with
    lamports := d.owner.old.lamports + d.receipt.old.lamports } ∧
  d.OnlyChanges [d.receipt.key, d.owner.key] ∧ d.calls = []

/-- 3. There is an example that works. -/
def CloseReceipt.SomeCallSucceeds : Prop := ∃ d : CloseReceipt, d.ok

def CloseReceipt.Promises : Prop := OnlyAndAlwaysIfAllowed ∧ ReceiptIsGone ∧ SomeCallSucceeds
end Percolator.BufferPools.Audit
