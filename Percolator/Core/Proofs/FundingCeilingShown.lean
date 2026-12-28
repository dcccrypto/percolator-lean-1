import Percolator.Core.Proofs.FundingCeiling
import Percolator.Core.Proofs.StoryNever

/-!
# The premises of the page `FundingCeiling` hold together

From the first price, 1.00, over the trade that opens the interest, a wait and the price of 1.08. No side is cut, and the
mark before the update is 1.00. Everybody trades at the mark in this history, so its premium stays 0; funding that is
not 0 is in `PriceExamples`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline Percolator.Core.Audit.Funding

theorem later_market : marketAt (chain later) market = marketAt (chain traded) market :=
  (market_of later).trans (market_of traded).symm

/-- All premises of `neverAboveTheCap` and `oneSidePaysTheOther` at once: one trade, and one price update. -/
theorem shown_ceiling : ∃ es, Reached Percolator.Core.program dep (chain priced) ∧
    MarketOf (chain priced) program dex market ∧
    HistoryPath (StepBelow dep market 1000000) (chain priced) es (chain moved) ∧
    (es.filter (UpdatesPrice market)).length = 1 ∧ MarketOf (chain moved) program dex market ∧
    (marketAt (chain moved) market).marketId = (marketAt (chain priced) market).marketId ∧
    (marketAt (chain moved) market).status ≠ STATUS_RESOLVED ∧ 0 < top (marketAt (chain priced) market) := by
  obtain ⟨c1, one⟩ := to_traded
  obtain ⟨c2, two⟩ := to_moved
  have not_price : UpdatesPrice market
      (.ours (tradeMetas .one .two [.one]) [annKey, bobKey] (tradeData [1000000000]) c1) = false :=
    decide_eq_false fun h => absurd h.1 (by decide +kernel)
  have price : UpdatesPrice market (.ours (priceMetas .one) [priceKey] (priceData 1080000) c2) = true :=
    decide_eq_true ⟨rfl, _, List.mem_cons_self, rfl⟩
  refine ⟨_, reached_from way_priced, by decide +kernel,
    .entry ⟨one, fun h => absurd (not_price.symm.trans h) (by decide)⟩
      (.time (c' := chain later) (by decide) rfl (.entry ⟨two, fun _ => ?_⟩ (.nil _))), ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [later_market, traded_market]
    exact ⟨⟨rfl, rfl⟩, by decide⟩
  · rw [List.filter_cons_of_neg (by rw [not_price]; decide), List.filter_cons_of_pos price]
    rfl

/-- All premises of `silenceIsCapped` at once: a trade and a wait. -/
theorem shown_silence : ∃ es, Reached Percolator.Core.program dep (chain priced) ∧
    MarketOf (chain priced) program dex market ∧
    HistoryPath (EntryStep dep) (chain priced) es (chain later) ∧ (∀ e ∈ es, ¬ UpdatesPrice market e) ∧ es ≠ [] ∧
    MarketOf (chain later) program dex market ∧
    (marketAt (chain later) market).marketId = (marketAt (chain priced) market).marketId ∧
    (marketAt (chain later) market).status ≠ STATUS_RESOLVED ∧ (chain priced).slot < (chain later).slot := by
  obtain ⟨c1, one⟩ := to_traded
  refine ⟨_, reached_from way_priced, by decide +kernel,
    .entry one (.time (c' := chain later) (by decide) rfl (.nil _)), ?_, List.cons_ne_nil _ _, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro e mem
  obtain rfl := List.mem_singleton.mp mem
  simp only [UpdatesPrice, decide_eq_true_eq]
  exact fun h => absurd h.1 (by decide +kernel)

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story.shown_ceiling"
