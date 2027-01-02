import Percolator.Core.Proofs.LentSteps
import Percolator.Core.Proofs.NeverStep

/-! # Once every portfolio is up to date, no active market owes a gain (4g of the headline page)

Every loss is booked then, so the pool alone holds every gain that is owed (the balance of 4b), and a portfolio that
is up to date keeps no gain that its market can pay. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.KeeperKeepsUp
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- **4g of the headline page.** -/
theorem allUpToDateOwesNoGain : AllUpToDateOwesNoGain := by
  intro dep dex c reached ways fresh p isP l mine active w cut history
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep reached).2 dex
  have market : MarketOf c dep.progId dex l.market := ((sane.2.1 p isP).2.2.2 l mine).1
  obtain ⟨ps, -, are, -, sum⟩ := ((Proofs.Lent.owes_history history).2 active).active market active
  have nothing : Proofs.Lent.dues c ps l.market = 0 := Proofs.Lent.sum_zero _ _ fun q inside =>
    Proofs.Lent.due_settled fun x mem here => by
      obtain ⟨position, side⟩ := List.mem_filter.mp mem
      exact here ▸ ((fresh q (are q inside)).1 x position (of_decide_eq_true side)).1
  rw [nothing] at sum
  have short : ((marketAt c l.market).totalPosPnl.toNat : Rat) ≤
      (marketAt c l.market).realizedPool.toNat + w := by
    have lent : (0 : Rat) ≤ (marketAt c l.market).crossMarginLent.toNat := Rat.natCast_nonneg
    unfold Proofs.Lent.room at sum
    rw [Rat.intCast_sub, Rat.intCast_sub] at sum
    simp only [Rat.intCast_natCast] at sum
    grind
  refine ⟨Rat.le_trans short (Rat.add_le_add_left.mpr (by grind)), fun none_ => ?_⟩
  have full : (marketAt c l.market).totalPosPnl.toNat ≤ funds (marketAt c l.market) := by
    have : (marketAt c l.market).totalPosPnl.toNat ≤ (marketAt c l.market).realizedPool.toNat :=
      Rat.natCast_le_natCast.mp (by grind)
    unfold funds
    omega
  have none := ((fresh p isP).2.1 l mine).1
  unfold payable at none
  rw [ite_eq_right (not_not_intro active), ite_eq_left full] at none
  exact UInt64.toNat_inj.mp none

end Percolator.Core.Proofs.KeeperKeepsUp

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.KeeperKeepsUp."
