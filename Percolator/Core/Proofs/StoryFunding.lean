import Percolator.Core.Proofs.StoryPath

/-!
# One history of Core: a market with funding, for a day

In the other stages funding is off. This is another end of the history: it leaves it where Ann has taken out her 100
(`annOut`). The second market has a cap of 10 basis points for eight hours here. Ann buys 10 coins from Cleo at 1.01,
above the mark of 1.00. A day later the same price comes again, and Ann pays funding to Cleo.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

/-! ### The stages -/

def fundedTerms : Impl.CreateMarket.Terms := { terms with fundingCfg := 42949672960 }

/-- Op 2: the market. -/
def withFunded : World := { annOut with
    dex := dexOf vaultWords 3
    second := marketOf 2 [(272, 42949672960),
      (288, 1010), (296, 4611686018427387904), (304, 4611686018427387904), (312, 4611686018427387904)] }

/-- Time passes. -/
def fundedSoon : World := { withFunded with slot := 1011 }

/-- Op 4: its first price, 1.00. -/
def fundedPriced : World := { fundedSoon with
    second := marketOf 2 [(272, 42949672960), (280, 1000000), (288, 1011), (296, 4611686018427387904),
      (304, 4611686028427387904), (312, 4611686008427387904)] }

/-- One order for the first market, that only looks at it, and one for 10 coins of the second at 1.01. -/
def dearData : ByteArray := ⟨⟨IxOp.trade :: ([0, 0] ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++
  ([0, 0] ++ u64ToLeBytes 10000000 ++ u64ToLeBytes 1010000))⟩⟩

/-- What the trade writes, computed. -/
def dearOut : Option (List (Pubkey × ByteArray)) :=
  outOf Impl.Trade.call () fundedPriced (tradeMetas .one .three [.one, .two]) [annKey, cleoKey] dearData
    (Nat.le_add_left 5 2)

/-! ### The market and its first price -/

theorem small_withFunded : Small withFunded := small_of (by decide +kernel)
theorem small_fundedSoon : Small fundedSoon := small_of (by decide +kernel)
theorem small_fundedPriced : Small fundedPriced := small_of (by decide +kernel)

theorem to_withFunded : Leads annOut (createMetas .two priceKey) [second] (CreateMarket.dataOf fundedTerms)
    withFunded := by
  refine create_step small_annOut .two priceKey fundedTerms withFunded.dex withFunded.second (by decide +kernel) ?_
    ⟨rfl, rfl, by decide⟩
    ⟨rfl, rfl, by decide⟩ ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (fun is => is.trans (by decide +kernel)) (by
      simp only [withFunded, Story.marketOf, marketWith, poolWords, market_read]
      exact of_numbers (by decide +kernel))
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

/-- A fact about a price call in one of these stages, computed. -/
macro "funded_facts" : tactic => `(tactic| (
  price_words [withFunded, fundedSoon, fundedPriced, annOut]
  decide +kernel))

theorem funded_first_record : repriced 1011 1000000 4611686018427387904 4611686028427387904 4611686008427387904
    (Rec.Market.readBytes fundedSoon.second.data) = Rec.Market.readBytes fundedPriced.second.data := by
  simp only [fundedSoon, fundedPriced, withFunded, Story.marketOf, marketWith, poolWords, market_read]
  exact of_numbers (by decide +kernel)

theorem funded_first_allowed : (priceCall small_fundedSoon .two 1000000).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | funded_facts
    | decided

theorem to_fundedPriced : Leads fundedSoon (priceMetas .two) [priceKey] (priceData 1000000) fundedPriced :=
  price_step small_fundedSoon .two fundedPriced.second ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩
    1000000 (by funded_facts) funded_first_allowed
    (price_numbers _ _ _ (by funded_facts) (by funded_facts) (by funded_facts) (by decide +kernel) (by funded_facts)
      (by funded_facts) funded_first_record)

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story.to_fundedPriced"
