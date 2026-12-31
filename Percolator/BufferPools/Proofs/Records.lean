import LeanSVM.Verify.TypedRecord
import LeanSVM.Verify.TransactionHandler
import Percolator.BufferPools.Impl.Records

/-!
# Percolator.BufferPools.Proofs.Records

The statements about the cross-margin buffer records.
-/
set_option autoImplicit false

namespace Percolator.BufferPoolsModule.Rec

svm_record_theorems Receipt
svm_record_theorems Pool

open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify in
/-- A handler that writes one receipt, which is one of its declared accounts, writes nowhere else. -/
theorem Receipt.one_safe {len : UInt64} {n : Nat} {α β : Type} (h : Handler 1 (Fin n) len α β) {target : Fin n}
    (targets : h.targets = fun _ => target) (listed : (target, Receipt.account { writable := true }) ∈ h.specs)
    (fits : ∀ i a slot b, HandlerContract.Contract.Fits Receipt.size.toNat (h.fields i a slot b).words) :
    h.toUpdateN.Safe := by
  refine h.toVerifiedHandlerN.safe (tSpecs := fun _ => Receipt.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun i => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun _ a slot b _ _ _ _ _ i => fits i a slot b)
  rw [show h.toVerifiedHandlerN.targets i = target from congrFun targets i]
  exact listed

end Percolator.BufferPoolsModule.Rec
