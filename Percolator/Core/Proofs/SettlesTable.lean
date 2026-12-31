import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.SettlesRows

/-!
# Every operation settles what it touches, and `LockStays`

`settlesEach` for the table of operations, and with it the first sentence of the no-rug page.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NoRug

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A new row of the table makes this fail until it has its own. -/
theorem settlesOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, SettlesOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact settles_of_same Untouch.initDex_same
    | exact settles_of_same Untouch.createMarket_same
    | exact settles_of_same Untouch.price_same
    | exact settles_of_same Untouch.newPfl_same
    | exact settles_of_same (Untouch.deposit_same .portfolio)
    | exact withdraw_settles
    | exact settles_of_same (Untouch.deposit_same .crossMarginBuffer)
    | exact settles_of_same (Untouch.potPayout_same .crossMarginBuffer)
    | exact refresh_settles
    | exact TradeSignedAttempts.laterRows.settles
    | exact liquidate_settles
    | exact clear_settles
    | exact settles_of_same Untouch.windDown_same
    | exact TakeoverAttempts.laterRows.settles
    | exact settles_of_same Untouch.resolve_same
    | exact claim_settles
    | exact closePortfolio_settles
    | exact closeEmptied_settles
    | exact settles_of_same (Untouch.potPayout_same .reward)
    | exact matcher_settles
    | exact TradeWithMatcherAttempts.laterRows.settles
    | exact settles_of_same (Untouch.deposit_same .bankruptcyBuffer)
    | exact settles_of_same (Untouch.potPayout_same .bankruptcyBuffer)
    | exact settles_of_same Untouch.closeMarket_same

theorem settlesEach : SettlesEach := by
  intro dep dex p c c' metas sg ⟨entry, sane, data, calls, step⟩ is
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  exact settlesOpSteps _ listed dep dex p c c' metas sg data calls entry sane rfl step is

/-- **No rug, 1.** -/
theorem lockStays_holds : Percolator.Core.Audit.NoRugText.LockStays :=
  lockStays Proofs.Never.opsStep Proofs.Lock.lockStaysWithUnits_holds settlesEach

end Percolator.Core.Proofs.NoRug

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.NoRug.lockStays_holds"
