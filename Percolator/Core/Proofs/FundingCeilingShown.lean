import Percolator.Core.Proofs.FundingCeiling
import Percolator.Core.Proofs.StoryFunding
import Percolator.Core.Proofs.StoryShown

/-!
# The premises of the page `FundingCeiling` hold together, and there is funding

From `fundedPriced`, Ann buys 10 coins from Cleo above the mark, 720 slots pass, and the price comes again. Each coin of
Ann pays 25,000 index units, which are 2.5 of the smallest unit, and each coin of Cleo gets them. The ceiling is 100,000:
one trade moves the premium a quarter of the way to its cap.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline Percolator.Core.Audit.Funding

/-- All premises of `neverAboveTheCap` and `oneSidePaysTheOther` at once: one trade, and one price update. -/
theorem shown_ceiling : ∃ es, Reached Percolator.Core.program dep (chain fundedPriced) ∧
    MarketOf (chain fundedPriced) program dex second ∧
    HistoryPath (StepBelow dep second 1000000) (chain fundedPriced) es (chain fundedPaid) ∧
    (es.filter (UpdatesPrice second)).length = 1 ∧ MarketOf (chain fundedPaid) program dex second ∧
    (marketAt (chain fundedPaid) second).marketId = (marketAt (chain fundedPriced) second).marketId ∧
    (marketAt (chain fundedPaid) second).status ≠ STATUS_RESOLVED := by
  obtain ⟨c1, one⟩ := to_fundedCrossed
  obtain ⟨c2, two⟩ := to_fundedPaid
  have not_price : UpdatesPrice second
      (.ours (tradeMetas .one .three [.one, .two]) [annKey, cleoKey] dearData c1) = false :=
    decide_eq_false fun h => absurd h.1 (by decide +kernel)
  have price : UpdatesPrice second (.ours (priceMetas .two) [priceKey] (priceData 1000000) c2) = true :=
    decide_eq_true ⟨rfl, _, List.mem_cons_self, rfl⟩
  refine ⟨_, reached_from way_fundedPriced, by decide +kernel,
    .entry ⟨one, fun h => absurd (not_price.symm.trans h) (by decide)⟩
      (.time (c' := chain fundedIdle) (by decide) rfl (.entry ⟨two, fun _ => ⟨⟨?_, ?_⟩, ?_⟩⟩ (.nil _))), ?_,
    by decide +kernel, by second_facts, by second_facts⟩
  · second_facts
  · second_facts
  · second_facts
  · rw [List.filter_cons_of_neg (by rw [not_price]; decide), List.filter_cons_of_pos price]
    rfl

/-- What the longs pay in that history, what the shorts get, and the two sides of `neverAboveTheCap`. -/
theorem shown_ceiling_numbers :
    let m := marketAt (chain fundedPriced) second; let m' := marketAt (chain fundedPaid) second
    longsGot m m' = -25000 ∧ shortsGot m m' = 25000 ∧
    1000000 * ((owedAt m (chain fundedPriced).slot.toNat).natAbs +
      top m * ((chain fundedPaid).slot.toNat - (chain fundedPriced).slot.toNat)) * K_SCALE.toNat =
        100000 * (PREM_FULL.toNat * SLOTS_PER_8H.toNat) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals second_facts

/-- All premises of `silenceIsCapped` at once: a trade and a wait. A quarter of the cap is owed. -/
theorem shown_silence : ∃ es, Reached Percolator.Core.program dep (chain fundedPriced) ∧
    MarketOf (chain fundedPriced) program dex second ∧
    HistoryPath (EntryStep dep) (chain fundedPriced) es (chain fundedIdle) ∧ (∀ e ∈ es, ¬ UpdatesPrice second e) ∧
    MarketOf (chain fundedIdle) program dex second ∧
    (marketAt (chain fundedIdle) second).marketId = (marketAt (chain fundedPriced) second).marketId ∧
    (marketAt (chain fundedIdle) second).status ≠ STATUS_RESOLVED ∧
    owedAt (marketAt (chain fundedIdle) second) (chain fundedIdle).slot.toNat * 4 =
      top (marketAt (chain fundedPriced) second) * 720 := by
  obtain ⟨c1, one⟩ := to_fundedCrossed
  refine ⟨_, reached_from way_fundedPriced, by decide +kernel,
    .entry one (.time (c' := chain fundedIdle) (by decide) rfl (.nil _)), ?_, by decide +kernel,
    by second_facts, by second_facts, by second_facts⟩
  intro e mem
  obtain rfl := List.mem_singleton.mp mem
  simp only [UpdatesPrice, decide_eq_true_eq]
  exact fun h => absurd h.1 (by decide +kernel)

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story.shown_ceiling"
