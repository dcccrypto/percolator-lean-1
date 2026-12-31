import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PaymentStep
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.SaneAfter

/-! # Ops 6, 8 and 24: a payment changes only its record, and keeps the DEX sane -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never

private theorem payIn_step {kind : Audit.PayIn.Goal} (d : Audit.PayIn.Call kind) (ok : d.ok) :
    Step d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind d ok
  obtain ⟨got, -, after, -⟩ := Audit.PayIn.goalGetsIt kind d ok
  have there : d.committed.acctOrEmpty d.goal.key = d.goal.new :=
    (d.after_survivor ok (show (d.after.acctOrEmpty d.goal.key).lamports ≠ 0 by cases kind <;> exact after.1.1)).symm
  refine step_of_payment d.goal.key ?_ (Audit.PayIn.tokensArrive kind d ok)
    (Audit.PayIn.nothingElseChanges kind d ok).1
  cases kind with
  | portfolio =>
    refine sameRecord_portfolio takes.1 (there ▸ after.1.2.2.1) ?_
    unfold portfolioAt
    rw [there]
    change (Rec.Portfolio.readBytes d.goal.new.data).dex = (Rec.Portfolio.readBytes d.goal.old.data).dex
    rw [show Rec.Portfolio.readBytes d.goal.new.data = _ from got]
  | crossMarginBuffer =>
    refine sameRecord_market takes.1 (there ▸ after.1.2.2.1) ?_
    unfold marketAt
    rw [there]
    change OnlyMarketCounters (Rec.Market.readBytes d.goal.old.data) _
    rw [show Rec.Market.readBytes d.goal.new.data = _ from got]
    rfl
  | bankruptcyBuffer =>
    refine sameRecord_market takes.1 (there ▸ after.1.2.2.1) ?_
    unfold marketAt
    rw [there]
    change OnlyMarketCounters (Rec.Market.readBytes d.goal.old.data) _
    rw [show Rec.Market.readBytes d.goal.new.data = _ from got]
    rfl

private theorem payIn_sane {kind : Audit.PayIn.Goal} (d : Audit.PayIn.Call kind) (ok : d.ok) (dex : Pubkey)
    (sane : Positions.Sane d.c d.pid dex) : Positions.Sane d.committed d.pid dex := by
  obtain ⟨-, -, after, -⟩ := Audit.PayIn.goalGetsIt kind d ok
  exact sane_payment (record := d.goal.key) d ok (Audit.PayIn.nothingElseChanges kind d ok).1 (by simp)
    (show d.goal.new.lamports ≠ 0 by cases kind <;> exact after.1.1)
    (Audit.PayIn.tokensArrive kind d ok) (Audit.PayIn.staysSane kind d dex ok sane)

theorem saneOpStep_depositCollateral : SaneOpStep IxOp.depositCollateral :=
  saneOpStep_of_handler Percolator.Core.itself
    fun _ run ran _ _ _ sane =>
      let d : Audit.PayIn.Call .portfolio :=
        { run with enough := Nat.le_of_eq (Audit.PayIn.onlyIf.2 .portfolio run ran).symm }
      ⟨payIn_step d ran, fun dex => payIn_sane d ran dex (sane dex)⟩

theorem saneOpStep_depositCrossMarginBuffer : SaneOpStep IxOp.depositCrossMarginBuffer :=
  saneOpStep_of_handler Percolator.Core.itself
    fun _ run ran _ _ _ sane =>
      let d : Audit.PayIn.Call .crossMarginBuffer :=
        { run with enough := Nat.le_of_eq (Audit.PayIn.onlyIf.2 .crossMarginBuffer run ran).symm }
      ⟨payIn_step d ran, fun dex => payIn_sane d ran dex (sane dex)⟩

theorem saneOpStep_depositBankruptcyBuffer : SaneOpStep IxOp.depositBankruptcyBuffer :=
  saneOpStep_of_handler Percolator.Core.itself
    fun _ run ran _ _ _ sane =>
      let d : Audit.PayIn.Call .bankruptcyBuffer :=
        { run with enough := Nat.le_of_eq (Audit.PayIn.onlyIf.2 .bankruptcyBuffer run ran).symm }
      ⟨payIn_step d ran, fun dex => payIn_sane d ran dex (sane dex)⟩

end Percolator.Core.Proofs.Never
