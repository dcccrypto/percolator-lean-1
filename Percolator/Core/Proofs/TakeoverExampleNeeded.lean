import Percolator.Core.Proofs.TakeoverExampleNeededRun

/-!
# Takeover example: everything needed is taken

The loser is long 10 contracts in market A with a lock of 40 where 50 are needed. The taker has 40 of money, and an
unpaid gain in market C that does not count. They take everything that is needed, and the position that is left has a
full lock.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Needed
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut Percolator.Core.Proofs.KernelRecords


def call_ : TakeoverText.Call := callOf chain asked passed fits

theorem happened : call_.Happened := by
  obtain ⟨o, is, checks⟩ := of_any checked
  exact ⟨(shown fits is (of_decide_eq_true checks)).1, sane⟩

/-! What is read before the call. -/

theorem sizes : call_.hit.qty = call_.hit.needed ∧ call_.hit.needed ≤ call_.hit.asks.toNat ∧
    call_.hit.qty ≠ call_.hit.held := by
  decide +kernel

/-- Everything needed is taken: a position is left, and its lock is full. -/
theorem example_ : ∃ r : TakeoverText.Call, r.Happened ∧ r.hit.qty = r.hit.needed ∧ r.hit.x'.side ≠ SIDE_FLAT ∧
    r.hit.x'.lockedMm = r.hit.x'.cachedMm := by
  obtain ⟨all, fits_, some_⟩ := sizes
  have left : call_.hit.x'.side ≠ SIDE_FLAT := fun flat =>
    some_ ((Percolator.Core.Proofs.TakeoverCalls.takesWhatIsNeeded call_ happened).2.2.2.mp flat)
  exact ⟨call_, happened, all, left,
    ((Percolator.Core.Proofs.TakeoverCalls.everyPieceHelps call_ happened).resolve_left left).2 fits_⟩

end Percolator.Core.Proofs.TakeoverExample.Needed

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverExample.Needed."
