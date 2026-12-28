import Percolator.Core.Proofs.StoryPath

/-!
# One history of Core: a market with funding

In the other stages funding is off. This is another end of the history: it leaves it where Ann has taken out her 100
(`annOut`). The second market has a cap of 10 basis points for eight hours here. Ann buys 10 coins from Cleo at 1.01,
above the mark of 1.00, so the premium goes a quarter of the way to its cap: 2.5 basis points. After 720 slots the same
price comes again. For each coin Ann pays 2.5 of the smallest unit to Cleo, and the cap is 10.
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

/-- Op 11: that trade. -/
def fundedCrossed : World := { fundedPriced with
    second := marketOf 2 [(272, 42949672960), (280, 1000000), (288, 1011), (296, 4611686018677387904),
      (304, 4611686028427387904), (312, 4611686008427387904), (320, 10000000), (328, 10000000), (336, 10000000),
      (344, 10000000), (352, 2), (400, 20000), (440, 1011)]
    ann := portfolioOf 21 [
      (104, 438890000), (112, 545000000), (120, 545000000), (128, 654000000), (136, 257), (144, 1), (152, 18),
      (184, 1000000000), (192, 4611686029227387904), (208, 540000000), (216, 648000000), (224, 540000000),
      (232, 257), (240, 2), (248, 19), (280, 10000000), (288, 4611686028427387904), (304, 5000000), (312, 6000000),
      (320, 5000000)]
    cleo := portfolioOf 23 [
      (104, 1984089993), (112, 16111118), (120, 16111118), (128, 19333342), (136, 513), (144, 1), (152, 18),
      (184, 20576144), (192, 4611686007627387904), (208, 11111118), (216, 13333342), (224, 11111118),
      (232, 513), (240, 2), (248, 19), (280, 10000000), (288, 4611686008427387904), (304, 5000000), (312, 6000000),
      (320, 5000000)] }

/-- Time passes. -/
def fundedIdle : World := { fundedCrossed with slot := 1731 }

/-- Op 4: the price is still 1.00, and the funding is charged. -/
def fundedPaid : World := { fundedIdle with
    second := marketOf 2 [(272, 42949672960), (280, 1000000), (288, 1731), (296, 4611686018677387904),
      (304, 4611686028427362904), (312, 4611686008427412904), (320, 10000000), (328, 10000000), (336, 10000000),
      (344, 10000000), (352, 2), (400, 20000), (440, 1011)] }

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
  price_words [withFunded, fundedSoon, fundedPriced, fundedCrossed, fundedIdle, annOut]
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

/-! ### The trade -/

def dearMoves : List Move := [⟨second, fundedPriced.second, fundedCrossed.second⟩,
  ⟨ann, fundedPriced.ann, fundedCrossed.ann⟩, ⟨cleo, fundedPriced.cleo, fundedCrossed.cleo⟩]

theorem dear_computed : dearOut = some (dearMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  unfold dearOut outOf
  simp only [TradeOp11.Example.beforeFast.2, TradeOp11.Example.afterFast.2]
  decide +kernel

theorem to_fundedCrossed : Leads fundedPriced (tradeMetas .one .three [.one, .two]) [annKey, cleoKey] dearData
    fundedCrossed := by
  have p := put_crossed fundedPriced fundedCrossed.ann fundedCrossed.cleo fundedCrossed.second
  exact direct_step small_fundedPriced Impl.Trade.works Impl.Trade.ran Percolator.Core.routes_trade
    (Nat.le_add_left 5 2) ⟨Nat.succ_pos _, rfl⟩ (by decide) (by decide) (by decide +kernel) (Nat.succ_pos _)
    (by decide) dearMoves dear_computed
    (List.forall_mem_cons.mpr ⟨⟨mkt_in (w := fundedPriced) .two, rfl, rfl⟩, List.forall_mem_cons.mpr
      ⟨⟨of_in (w := fundedPriced) .one, rfl, rfl⟩,
        List.forall_mem_singleton.mpr ⟨of_in (w := fundedPriced) .three, rfl, rfl⟩⟩⟩) rfl
    (by decide +kernel) (by decide +kernel) p.1 p.2

/-! ### The next price -/

theorem small_fundedIdle : Small fundedIdle := small_of (by decide +kernel)

theorem funded_next_record : repriced 1731 1000000 4611686018427387904 4611686028427362904 4611686008427412904
    (Rec.Market.readBytes fundedIdle.second.data) = Rec.Market.readBytes fundedPaid.second.data := by
  simp only [fundedIdle, fundedCrossed, fundedPaid, Story.marketOf, marketWith, poolWords, market_read]
  exact of_numbers (by decide +kernel)

theorem funded_next_allowed : (priceCall small_fundedIdle .two 1000000).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | funded_facts
    | decided

theorem to_fundedPaid : Leads fundedIdle (priceMetas .two) [priceKey] (priceData 1000000) fundedPaid :=
  price_step small_fundedIdle .two fundedPaid.second ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩
    1000000 (by funded_facts) funded_next_allowed
    (price_numbers _ _ _ (by funded_facts) (by funded_facts) (by funded_facts) (by decide +kernel) (by funded_facts)
      (by funded_facts) funded_next_record)

/-! ### The way there, and what the market says -/

theorem way_withFunded : Way withMarket withFunded := way_annOut.step fits_annOut to_withFunded
theorem way_fundedSoon : Way withMarket fundedSoon := way_withFunded.wait (by decide) rfl
theorem way_fundedPriced : Way withMarket fundedPriced :=
  way_fundedSoon.step (fits_as_out (by decide +kernel) rfl rfl rfl rfl) to_fundedPriced

theorem second_of (w : World) : marketAt (chain w) second = Rec.Market.readBytes w.second.data :=
  congrArg (fun a : ChainAcct => Rec.Market.readBytes a.data) (holds (mkt_in (w := w) .two))

/-- A fact about the second market in one of these stages, computed. -/
macro "second_facts" : tactic => `(tactic| (
  simp only [second_of, fundedPaid, fundedIdle, fundedCrossed, fundedPriced, Story.marketOf, marketWith, poolWords,
    market_read]
  decide +kernel))

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story.to_funded"
