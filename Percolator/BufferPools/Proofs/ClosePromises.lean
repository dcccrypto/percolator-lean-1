import LeanSVM.Verify.HandlerMeets
import Percolator.BufferPools.Abi.BufferPools
import Percolator.BufferPools.Audit.BufferPoolsClose
import Percolator.BufferPools.Proofs.CloseRun

/-!
# Percolator.BufferPools.Proofs.ClosePromises

Op 3 `CloseReceipt`: each promise of `Audit/BufferPoolsClose.lean`, on the deployed dispatcher.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ClosePromises

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec Percolator.BufferPools.Abi
open Percolator.BufferPools.Proofs.CloseRun

theorem row : ((3 : UInt8), closeReceiptEntry) ∈ rows :=
  .tail _ (.tail _ (.tail _ (.head _)))

theorem meets_iff (d : Audit.CloseReceipt) : d.Meets (emptyReceipt d.c.slot) ↔
    d.metas.length = 2 ∧ d.Distinct ∧
    (d.receipt.writable ∧ IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧
      d.owner.writable ∧ d.owner.signed) ∧
    d.receipt.before.owner = d.owner.key ∧ d.receipt.before.shares = 0 := by
  have specs : (∀ p ∈ (emptyReceipt d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.receipt.writable ∧ IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧
        d.owner.writable ∧ d.owner.signed := by
    spec_facts [emptyReceipt, Receipt.account, Receipt.accountOf]
    exact and_assoc
  have reads : (emptyReceipt d.c.slot).read.eval d.inputs = .ok () ↔
      d.receipt.before.owner = d.owner.key ∧ d.receipt.before.shares = 0 := read_iff
  constructor
  · rintro ⟨count, distinct, sat, _, _, read, _⟩
    exact ⟨count, distinct, specs.mp sat, reads.mp read⟩
  · rintro ⟨count, distinct, sat, read⟩
    exact ⟨count, distinct, specs.mpr sat, (), (), reads.mpr read, rfl⟩

theorem only_and_always : Audit.CloseReceipt.OnlyAndAlwaysIfAllowed := by
  refine ⟨?_, fun d => ⟨fun ok => ?_, fun allowed => ?_⟩⟩
  · exact Attempt.exactlyOf (inner := Handler.entry closeReceipt LeanSVM.getClockSlot PErr.aliasedAccounts)
      (tooMany := Err.invalidArgument) fun d ok => closeReceiptEntry_eq ▸ d.row dispatch_rows row ok (by decide)
  · obtain ⟨meets, room⟩ := d.met_closes emptyReceipt 0 BufferPoolsModule.CloseReceipt.owner dispatch_rows row
      (close_safe _) (close_bounded _) ⟨_, .head _, rfl, rfl⟩ ⟨_, .tail _ (.head _), rfl, rfl⟩
      (show (0 : Fin 2) ≠ 1 by decide) (fun _ _ _ => rfl) (fun _ => ⟨_, .head _, rfl, rfl⟩) ok
    obtain ⟨count, distinct, ⟨wr, record, wo, signed⟩, owner, empty⟩ := (meets_iff d).mp meets
    exact ⟨count, distinct, wr, wo, record, owner, signed, empty, room⟩
  · obtain ⟨count, distinct, wr, wo, record, owner, signed, empty, room⟩ := allowed
    exact d.meets_closes emptyReceipt 0 BufferPoolsModule.CloseReceipt.owner dispatch_rows row
      (close_safe _) (close_bounded _) ⟨_, .head _, rfl, rfl⟩ ⟨_, .tail _ (.head _), rfl, rfl⟩
      (show (0 : Fin 2) ≠ 1 by decide) (fun _ _ _ => rfl) (fun _ => ⟨_, .head _, rfl, rfl⟩)
      (fun p listed => (List.not_mem_nil listed).elim) d.opcode.1
      ((meets_iff d).mpr ⟨count, distinct, ⟨wr, record, wo, signed⟩, owner, empty⟩) room

theorem receipt_is_gone : Audit.CloseReceipt.ReceiptIsGone := by
  intro d ok
  obtain ⟨_, _, _, _, record, _, _, _, _⟩ := (only_and_always.2 d).mp ok
  have ran := d.row dispatch_rows row ok (by decide)
  rw [closeReceiptEntry_eq] at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨closed, paid, sum, only, room⟩ := Handler.closes_effect emptyReceipt 0 BufferPoolsModule.CloseReceipt.owner
    d (close_safe _) (close_bounded _) ⟨_, .head _, rfl, rfl⟩ ⟨_, .tail _ (.head _), rfl, rfl⟩
    (show (0 : Fin 2) ≠ 1 by decide) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => record.1) ok ran
    (show 2 < 2 ^ 64 by decide)
  have same : (d.after.acctOrEmpty d.owner.key).lamports = d.owner.old.lamports + d.receipt.old.lamports := by
    refine UInt64.toNat_inj.mp (sum.trans ?_)
    rw [UInt64.toNat_add]
    exact (Nat.mod_eq_of_lt room).symm
  have kept : d.committed.acctOrEmpty d.owner.key = d.after.acctOrEmpty d.owner.key := by
    refine (d.after_survivor ok fun empty => record.1 (UInt64.toNat_inj.mp ?_)).symm
    exact Nat.eq_zero_of_add_eq_zero_left (sum.symm.trans (congrArg UInt64.toNat empty))
  obtain ⟨_, _, first, _⟩ := Handler.ran_closes emptyReceipt 0 BufferPoolsModule.CloseReceipt.owner (close_safe _)
    (close_bounded _) ⟨_, .head _, rfl, rfl⟩ ⟨_, .tail _ (.head _), rfl, rfl⟩ (show (0 : Fin 2) ≠ 1 by decide) d.fits
    ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨_, _, _, _, _, _, _, _, silent, _⟩ := Handler.ran_quiet emptyReceipt (close_safe _) (close_bounded _)
    (fun _ _ _ _ => rfl) d.fits first (show 2 < 2 ^ 64 by decide)
  exact ⟨closed _, kept.trans (paid.trans (congrArg (fun l => { d.owner.old with lamports := l }) same)), only, silent⟩

/-! ### An example that works -/

/-- An empty receipt with 1,500,000 lamports. -/
def emptied : Chain := mkPoolsChain 20 closeReceiptAccts

def attempt : Audit.CloseReceipt where
  c := emptied
  pid := poolsPid
  sg := [poolsOwnerKey]
  ix := closeReceiptIx
  metas := closeReceiptMetas poolsReceiptKey poolsOwnerKey
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 2 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (by
      revert m
      decide +kernel : (emptied.acctOrEmpty m.key).data.size ≤ 10_000) (by decide)
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested poolsPid
  unlinked := unlinked_nil

theorem someCallSucceeds : Audit.CloseReceipt.SomeCallSucceeds :=
  ⟨attempt, (only_and_always.2 attempt).mpr (by
    unfold Audit.CloseReceipt.Allowed Attempt.Distinct IsRecord
    refine ⟨rfl, by decide +kernel, rfl, rfl, ⟨by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩, by decide +kernel, .head _, by decide +kernel, by decide +kernel⟩)⟩

theorem close_promises : Audit.CloseReceipt.Promises := ⟨only_and_always, receipt_is_gone, someCallSucceeds⟩

end Percolator.BufferPools.Proofs.ClosePromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.ClosePromises."
