import Percolator.Core.Proofs.NeverStep
import Percolator.Core.Proofs.PaymentStep
import Percolator.Core.Proofs.SaneAfter
import Percolator.Core.Proofs.WithdrawExample

/-! # Op 7: what a withdrawal does to the records -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Withdraw
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit.Withdraw Percolator.Core.Proofs.Never

theorem withdraw_kept (d : Call) (ok : d.ok) (funded : FundedTransfer d.vault.old d.dest.old d.amount) :
    Kept d.pid d.dex.key d.sg d.c d.after := by
  intro k
  have p := did ok
  obtain ⟨pays, stays, -⟩ := yourFreeMoneyPays d ok
  obtain ⟨live, owned, size, marker⟩ := p.isPortfolio
  have moved := tokensArrive d ok funded
  by_cases pfl : k = d.pfl.key
  · subst pfl
    refine .portfolio ⟨live, owned, size, marker⟩
      ⟨?_, ?_, stays.2.2.trans size, capital_marker (p.pflAfter ok) p.isPortfolio.2.2.1⟩ p.linked.dexIs ?_
    · change d.pfl.new.lamports ≠ 0
      rw [stays.2.1]
      exact live
    · change d.pfl.new.owner = d.pid
      rw [stays.2.1]
      exact owned
    · change d.pfl.after.dex = d.dex.key
      rw [pays]
      exact p.linked.dexIs
  by_cases vault : k = d.vault.key
  · subst vault
    exact paid_token moved (.inl rfl) fun _ => .inl p.linked.vaultIs.symm
  by_cases dest : k = d.dest.key
  · subst dest
    exact paid_token moved (.inr rfl) fun same => absurd same vault
  exact .same (d.after_of_onlyChanges ok p.only (by simp [pfl, vault, dest]))

theorem withdraw_step (d : Call) (ok : d.ok) : Step d.pid d.c d.committed := by
  have p := did ok
  obtain ⟨pays, stays, -⟩ := yourFreeMoneyPays d ok
  have there : d.committed.acctOrEmpty d.pfl.key = d.after.acctOrEmpty d.pfl.key := by
    refine (d.after_survivor ok ?_).symm
    change d.pfl.new.lamports ≠ 0
    rw [stays.2.1]
    exact stays.1
  refine step_of_payment d.pfl.key (sameRecord_portfolio p.isPortfolio ?_ ?_) p.paid fun k out => p.only k ?_
  · rw [there]
    exact stays.2.2.trans p.isPortfolio.2.2.1
  · unfold Percolator.Core.Audit.portfolioAt
    rw [there]
    change d.pfl.after.dex = d.pfl.before.dex
    rw [pays]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
    exact ⟨out.1, out.2.2, out.2.1⟩

theorem withdraw_sane (d : Call) (ok : d.ok) (dex : Pubkey) (sane : Audit.Positions.Sane d.c d.pid dex) :
    Audit.Positions.Sane d.committed d.pid dex := by
  obtain ⟨-, stays, -⟩ := yourFreeMoneyPays d ok
  refine sane_payment d ok (record := d.pfl.key) (did ok).only (by simp) ?_ (did ok).paid (keepsSane d ok dex sane)
  change d.pfl.new.lamports ≠ 0
  rw [stays.2.1]
  exact stays.1

theorem saneOpStep_withdraw : SaneOpStep IxOp.withdrawCollateral :=
  saneOpStep_of_handler Percolator.Core.itself fun _ run ran _ _ _ sane =>
    let d : Call := { run with enough := atLeast run ran }
    ⟨withdraw_step d ran, fun dex => withdraw_sane d ran dex (sane dex)⟩

end Percolator.Core.Proofs.Withdraw
