import Percolator.Core.Proofs.LockStep
import Percolator.Core.Proofs.SidedRows
import Percolator.Core.Proofs.UntouchedRows

/-!
# `LockStaysWithUnits`, row by row
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lock

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

theorem matcher_lock : LockOpStep IxOp.setPortfolioMatcher := of_sub matcher_sub
theorem withdraw_lock : LockOpStep IxOp.withdrawCollateral := of_sub withdraw_sub
theorem closePortfolio_lock : LockOpStep IxOp.closeAccount := of_sub closePortfolio_sub
theorem closeEmptied_lock : LockOpStep IxOp.closeEmptied := of_sub closeEmptied_sub
theorem claim_lock : LockOpStep IxOp.claimResolved := of_sub claim_sub
theorem clear_lock : LockOpStep IxOp.clearDeadLeg := of_sub clear_sub

/-! ### The refresh and mode 0 -/

theorem portfolio_lock {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (dex p : Pubkey) (sane : Sane r.c r.pid dex) (is : PortfolioOf r.c r.pid dex p) :
    Holds r.c r.committed p := by
  intro l first l' second market side
  rcases portfolio_back r which ok dex p sane is (List.mem_filter.mp second).1 with held | ⟨-, l₀, -, member, n⟩
  · exact of_subset sane is (c' := r.c) (fun _ mem => mem) l first l' (List.mem_filter.mpr
      ⟨held, (List.mem_filter.mp second).2⟩) market side
  have before : l₀ = l := one_per_market sane is (List.mem_filter.mp first).1 member (n.id.2.1.trans market)
  subst before
  rw [show l'.rawBasis = l₀.rawBasis from n.id.2.2.2.symm, show l'.cachedMm.toNat = mm l₀ (r.m l₀) from n.mm,
    show l'.lockedMm.toNat = Proofs.PortfolioThen.lockOf r l₀ from n.lock]
  have kept : r.kept l₀ ≤ Proofs.PortfolioThen.lockOf r l₀ := Nat.le_add_right _ _
  refine Nat.le_trans ?_ kept
  have scaled : (l₀.lockedMm.toNat - (-(booked r.c l₀)).toNat) * l₀.rawBasis.toNat / l₀.rawBasis.toNat ≤
      r.left l₀ := by
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm l₀.rawBasis.toNat]
    exact Nat.le_refl _
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) scaled, Nat.min_le_right _ _⟩

theorem refresh_lock : LockOpStep IxOp.refreshLeg :=
  of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_lock r (.inl rfl) ok dex p sane is

theorem liquidate_lock : LockOpStep IxOp.liquidate :=
  of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_lock r (.inr rfl) ok dex p sane is

end Percolator.Core.Proofs.Lock

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lock."
