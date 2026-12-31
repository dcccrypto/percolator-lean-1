import Percolator.Core.Proofs.PaymentStep
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.SaneAfter

/-! # Ops 9, 25 and 21: a payout from a pot of a market changes only what the market counts, and keeps the DEX sane -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.PotPayout
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.PotPayout Percolator.Core.Audit.Never
open Percolator.Core.Proofs.Never

theorem potPayout_step {pot : Pot} (d : Call pot) (ok : d.ok) : Step d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, isMkt, -⟩ := onlyIf.1 pot d ok
  obtain ⟨pays, stays, is⟩ := onlyThisPotPays pot d ok
  have there : d.committed.acctOrEmpty d.mkt.key = d.after.acctOrEmpty d.mkt.key :=
    (d.after_survivor ok is.1).symm
  refine step_of_payment d.mkt.key (sameRecord_market isMkt ?_ ?_) (tokensArrive pot d ok)
    fun k out => (nothingElseChanges pot d ok).1 k ?_
  · rw [there]
    exact is.2.2.1
  · unfold marketAt
    rw [there]
    change OnlyMarketCounters d.mkt.before d.mkt.after
    unfold OnlyMarketCounters
    rw [pays]
    cases pot <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
    exact ⟨out.1, out.2.2, out.2.1⟩

theorem potPayout_sane {pot : Pot} (d : Call pot) (ok : d.ok) (dex : Pubkey) (sane : Positions.Sane d.c d.pid dex) :
    Positions.Sane d.committed d.pid dex :=
  sane_payment (record := d.mkt.key) d ok (nothingElseChanges pot d ok).1 (by simp) (onlyThisPotPays pot d ok).2.2.1
    (tokensArrive pot d ok) (staysSane pot d dex ok sane)

theorem saneOpStep_withdrawCrossMarginBuffer : SaneOpStep IxOp.withdrawCrossMarginBuffer :=
  saneOpStep_of_handler Percolator.Core.itself fun _ run ran _ _ _ sane =>
    let d : Call .crossMarginBuffer := { run with enough := Nat.le_of_eq (exactCount .crossMarginBuffer run ran).symm }
    ⟨potPayout_step d ran, fun dex => potPayout_sane d ran dex (sane dex)⟩

theorem saneOpStep_withdrawBankruptcyBuffer : SaneOpStep IxOp.withdrawBankruptcyBuffer :=
  saneOpStep_of_handler Percolator.Core.itself fun _ run ran _ _ _ sane =>
    let d : Call .bankruptcyBuffer := { run with enough := Nat.le_of_eq (exactCount .bankruptcyBuffer run ran).symm }
    ⟨potPayout_step d ran, fun dex => potPayout_sane d ran dex (sane dex)⟩

theorem saneOpStep_claimReward : SaneOpStep IxOp.claimReward :=
  saneOpStep_of_handler Percolator.Core.itself fun _ run ran _ _ _ sane =>
    let d : Call .reward := { run with enough := Nat.le_of_eq (exactCount .reward run ran).symm }
    ⟨potPayout_step d ran, fun dex => potPayout_sane d ran dex (sane dex)⟩

end Percolator.Core.Proofs.PotPayout
