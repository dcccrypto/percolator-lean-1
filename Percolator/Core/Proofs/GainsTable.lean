import Percolator.Core.Proofs.SettlesTable
import Percolator.Core.Proofs.GainsRows
import Percolator.Core.Proofs.GainsPortfolio
import Percolator.Core.Proofs.WithdrawMargin
import Percolator.Core.Proofs.BankruptcyBufferHistory

/-!
# `GainsStayBacked`, and the no-rug promise

Every operation keeps the money behind unpaid gains, for the table of operations. With `LockStays` and the margin rule
of withdrawals that is `NoRug`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NoRug

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.NoRugText

/-- A new row of the table makes this fail until it has its own. -/
theorem gainsOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, GainsOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_funds
    | exact createMarket_funds
    | exact price_funds
    | exact newPfl_funds
    | exact deposit_funds .portfolio
    | exact withdraw_funds
    | exact deposit_funds .crossMarginBuffer
    | exact potPayout_funds .crossMarginBuffer
    | exact refresh_gains
    | exact TradeSignedAttempts.laterRows.gains
    | exact liquidate_gains
    | exact clear_funds
    | exact windDown_funds
    | exact TakeoverAttempts.laterRows.gains
    | exact resolve_funds
    | exact claim_funds
    | exact closePortfolio_funds
    | exact closeEmptied_funds
    | exact potPayout_funds .reward
    | exact matcher_funds
    | exact TradeWithMatcherAttempts.laterRows.gains
    | exact deposit_funds .bankruptcyBuffer
    | exact potPayout_funds .bankruptcyBuffer
    | exact closeMarket_funds

theorem gainsCall : GainsCall := by
  intro dep dex k ps c c' metas sg ⟨entry, _, data, calls, step⟩ sane market open_ once are live saneC
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  exact gainsOpSteps _ listed dep dex k ps c c' metas sg data calls entry sane rfl step market open_ once are live saneC

/-- **No rug, 3.** -/
theorem gainsStayBacked_holds : GainsStayBacked := gainsStayBacked Proofs.Never.opsStep gainsCall

/-- **NO RUG.** -/
theorem noRug : Percolator.Core.Audit.NoRugText.NoRug :=
  ⟨lockStays_holds, Proofs.Withdraw.leavesTheInitialMargin, gainsStayBacked_holds,
    Proofs.BankruptcyBufferStays.bankruptcyBufferStays_holds⟩

end Percolator.Core.Proofs.NoRug

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.NoRug.noRug"
