/-
  toly-newproofs3-verify U1 witness, re-run at percolator-lean 44dc86c (origin/main 22:37Z, 15 Dec 2026);
  ported from the 581a021 version: svm -> svmOp3, VaultConcInv.2 -> .2.2 (ConcViewsSynced is now .1), `idle` step.
  Every `VaultConcState` in which Alice still has a queued request (the only states where
  `vault_concrete_mustExit` / `vault_concrete_bounded_exit` say anything) is a FLAT vault:
  `VaultConcInv` (AbstractVaultSovereignConcState.lean:100-102) → `ConcOp3Base.fresh : FreshHyp`
  (:76, TypedVaultWithdrawExists.lean:989-997) → `totalIm = 0` and all 8 legs inactive.
  Run: lake env lean checks/W_U1_SovereignExit.lean   (repo definitions only, no sorry)
-/
import Percolator.Verify.AbstractVaultSovereignExit

open LeanSVM Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractVaultSovereignModel
open Percolator.Verify.AbstractVaultSovereignExit Percolator.Verify.AbstractVaultSovereignConcState
open Percolator.Verify.TypedVaultWithdrawExists

namespace TolyNewproofs3.U1

/-- (1) Pending ⇒ the vault portfolio has zero IM and no active leg. -/
theorem u1_pending_forces_flat {K : Nat} (c : VaultConcState K)
    (hP : 0 < (absOfConc c.raw).userPending) :
    c.raw.svmOp3.readU64 (AccountView.dataPtr c.raw.wdAccs.vaultPfl + PflOff.totalIm) = 0 ∧
    ∀ j : UInt64, j.toNat < 8 →
      c.raw.svmOp3.readU8 (AccountView.dataPtr c.raw.wdAccs.vaultPfl + PflOff.headerSize +
        j * PflOff.legStride + LegOff.active) = 0 :=
  ⟨(c.inv.2.2 hP).2.fresh.flat, (c.inv.2.2 hP).2.fresh.inact⟩

/-- (2) Contrapositive: a vault with open AMM inventory (`totalIm > 0`) and a queued request is not a
    state of `VaultConcLts` at all, so `vault_concrete_mustExit` cannot be instantiated there. -/
theorem u1_no_state_with_inventory {K : Nat} (r : VaultConcRaw)
    (hP : 0 < (absOfConc r).userPending)
    (hIm : r.svmOp3.readU64 (AccountView.dataPtr r.wdAccs.vaultPfl + PflOff.totalIm) ≠ 0) :
    ¬ VaultConcInv K r :=
  fun hInv => hIm (hInv.2.2 hP).2.fresh.flat

/-- (3) No abstract step increases the coalition's wealth (deposits debit it; the payout is credited to
    nobody), so `vault_n_step_no_arbitrage`-style bounds hold by construction. -/
theorem u1_coalition_never_gains {u : Nat} {s s' : VaultAbsState} {a : SealevelAction Nat Nat VaultIx}
    (h : VaultAbsStep u s a s') : s'.coalitionWealth ≤ s.coalitionWealth := by
  cases h with
  | adv => exact Int.le_refl _
  | wd => simp only [wdNext]; exact Int.le_refl _
  | dep => simp only [depNext]; omega
  | cancel => exact Int.le_refl _
  | idle _ => exact Int.le_refl _

end TolyNewproofs3.U1

#print axioms TolyNewproofs3.U1.u1_pending_forces_flat
#print axioms TolyNewproofs3.U1.u1_no_state_with_inventory
#print axioms TolyNewproofs3.U1.u1_coalition_never_gains
