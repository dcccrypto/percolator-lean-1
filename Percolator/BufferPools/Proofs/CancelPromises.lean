import LeanSVM.Verify.HandlerMeets
import Percolator.BufferPools.Audit.BufferPoolsRequest
import Percolator.BufferPools.Proofs.ClosePromises
import Percolator.BufferPools.Proofs.CancelRun
import Percolator.BufferPools.Abi.BufferPools

/-!
# Percolator.BufferPools.Proofs.CancelPromises

Op 5: each promise about `Cancel` in `Audit/BufferPoolsRequest.lean`, on the deployed dispatcher.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.CancelPromises

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec Percolator.BufferPools.Abi
open Percolator.BufferPools.Audit
open Percolator.BufferPools.Proofs.CancelRun

theorem row : ((5 : UInt8), CheckedDispatch.exactly BufferPoolsModule.Cancel.count
    (Handler.entry cancel LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument) ∈ rows :=
  cancelEntry_eq ▸ .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem meets_iff (d : Cancel) : (1 ≤ d.ix.size ∧ d.Meets (cancel d.c.slot)) ↔ d.Allowed := by
  have specs : (∀ p ∈ (cancel d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.receipt.writable ∧ IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧ d.owner.signed := by
    spec_facts [cancel, Receipt.account, Receipt.accountOf]
    exact and_assoc
  have reads : (cancel d.c.slot).read.eval d.inputs = .ok () ↔
      d.receipt.before.owner = d.owner.key ∧ d.receipt.before.pendingWithdrawShares ≠ 0 := read_iff
  constructor
  · rintro ⟨_, count, distinct, sat, _, _, read, _⟩
    obtain ⟨writable, record, signed⟩ := specs.mp sat
    obtain ⟨owner, asked⟩ := reads.mp read
    exact ⟨count, distinct, record, writable, owner, signed, asked⟩
  · rintro ⟨count, distinct, record, writable, owner, signed, asked⟩
    exact ⟨d.opcode.1, count, distinct, specs.mpr ⟨writable, record, signed⟩, (), (), reads.mpr ⟨owner, asked⟩, rfl⟩

theorem succeeds_iff (d : Cancel) : d.ok ↔ 1 ≤ d.ix.size ∧ d.Meets (cancel d.c.slot) :=
  d.quiet_iff cancel dispatch_rows row (cancel_safe _) (cancel_bounded _) (fun _ _ _ _ => rfl) (fun _ no => nomatch no)

theorem only_and_always : Cancel.OnlyAndAlwaysIfAllowed :=
  ⟨Attempt.exactlyOf (inner := Handler.entry cancel LeanSVM.getClockSlot PErr.aliasedAccounts)
      (tooMany := Err.invalidArgument) fun d ok => d.row dispatch_rows row ok (by decide), fun d =>
    (succeeds_iff d).trans (meets_iff d)⟩

/-- The five fields that a cancellation writes. -/
def fields (slot : UInt64) : List Receipt.Put :=
  [.pendingWithdrawShares 0, .withdrawUnlockSlot 0, .exitCapPayout 0, .startSlot slot]

theorem wrote (d : Cancel) (ok : d.ok) :
    WroteBut d.c d.committed d.pid [(d.receipt.key, (Receipt.set (fields d.c.slot)).words)] [] ∧ d.calls = [] := by
  obtain ⟨_, _, _, _, _, _, read, _⟩ := (meets_iff d).mpr ((only_and_always.2 d).mp ok)
  obtain ⟨_, calls, wrote⟩ := d.quiet_did cancel dispatch_rows row (cancel_safe _) (cancel_bounded _)
    (fun _ _ _ _ => rfl) ok
  exact ⟨wrote () () read rfl, calls⟩

theorem receipt_new (d : Cancel) (ok : d.ok) : d.receipt.new =
    { d.receipt.old with data := afterWrites d.receipt.old (Receipt.set (fields d.c.slot)).words } :=
  d.newData ok (wrote d ok).1 (i := BufferPoolsModule.Cancel.receipt) (.head _) List.not_mem_nil
    ((only_and_always.2 d).mp ok).2.2.1.1 Receipt.readBytes

theorem data_eq (d : Cancel) (ok : d.ok) : d.receipt.new.data =
    DslLifecycle.applyWordsBytes d.receipt.old.data (Receipt.set (fields d.c.slot)).words := by
  rw [receipt_new d ok]
  exact DslLifecycle.contract_words_apply_data ..

theorem request_is_gone : Cancel.RequestIsGone := fun d ok => by
  change Receipt.readBytes d.receipt.new.data = _
  rw [data_eq d ok]
  exact Receipt.readBytes_set _ _ (Nat.le_of_eq ((only_and_always.2 d).mp ok).2.2.1.2.2.1.symm)

theorem nothing_else : Cancel.NothingElse := fun d ok => by
  obtain ⟨live, owned, size, marker⟩ := ((only_and_always.2 d).mp ok).2.2.1
  have only := d.onlyData ok (wrote d ok).1 (i := BufferPoolsModule.Cancel.receipt) (.head _) List.not_mem_nil live
    Receipt.readBytes
  refine ⟨d.onlyChanges (wrote d ok).1 (fun _ listed => ?_) (fun _ no => nomatch no), only, ⟨?_, ?_, ?_, ?_⟩,
    (wrote d ok).2⟩
  · exact List.mem_singleton.mpr (congrArg Prod.fst (List.mem_singleton.mp listed))
  · rw [receipt_new d ok]
    exact live
  · rw [receipt_new d ok]
    exact owned
  · exact only.2.2.trans size
  · rw [data_eq d ok]
    exact Receipt.set_marker _ _ (Nat.le_of_eq size.symm) marker

/-! ### An example that works -/

/-- A receipt with 1,000 shares, 400 of them requested at slot 50. -/
def queued : Chain := mkPoolsChain 80 cancelWithdrawAccts

def attempt : Audit.Cancel where
  c := queued
  pid := poolsPid
  sg := [poolsOwnerKey]
  ix := ⟨#[5]⟩
  metas := [⟨poolsReceiptKey, true⟩, ⟨poolsOwnerKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 2 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (by
      revert m
      decide +kernel : (queued.acctOrEmpty m.key).data.size ≤ 10_000) (by decide)
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested poolsPid
  unlinked := unlinked_nil

theorem someCallSucceeds : Cancel.SomeCallSucceeds :=
  ⟨attempt, (only_and_always.2 attempt).mpr (by
    unfold Cancel.Allowed Attempt.Distinct IsRecord
    exact ⟨rfl, by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl,
      by decide +kernel, .head _, by decide +kernel⟩), by decide +kernel⟩

theorem cancel_promises : Cancel.Promises := ⟨only_and_always, request_is_gone, nothing_else, someCallSucceeds⟩

end Percolator.BufferPools.Proofs.CancelPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.CancelPromises."
