import Percolator.Core.Proofs.StoryPrices
import Percolator.Core.Proofs.StoryRefresh
import Percolator.Core.Proofs.StoryTakeover
import Percolator.Core.Proofs.StoryTrades
import Percolator.Core.Proofs.StoryViews

/-!
# One history of Core: from the trade to the withdrawal
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.PayIn (Goal)

theorem small_priced : Small priced := small_of (by decide +kernel)
theorem small_moved : Small moved := small_of (by decide +kernel)
theorem small_annFresh : Small annFresh := small_of (by decide +kernel)
theorem small_bobFresh : Small bobFresh := small_of (by decide +kernel)
theorem small_taken : Small taken := small_of (by decide +kernel)
theorem small_helped : Small helped := small_of (by decide +kernel)

/-! ### The trade, the refreshes and the takeover -/

theorem to_traded : Leads priced (tradeMetas .one .two [.one]) [annKey, bobKey] (tradeData [1000000000]) traded := by
  have p := put_trade priced traded.ann traded.bob traded.market
  refine trade_step small_priced .one .two [.one] [1000000000] (by decide +kernel) (by decide) (by decide) tradeMoves
    trade_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩, List.forall_mem_cons.mpr ⟨⟨of_in (w := priced) .one, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := priced) .two, rfl, rfl⟩⟩⟩) rfl p.1 p.2

theorem to_annFresh : Leads moved (refreshMetas .one) [] (settleData .refresh) annFresh := by
  have p := put_annFresh moved annFresh.ann annFresh.market
  refine settle_step .refresh small_moved .one annMoves ann_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := moved) .one, rfl, rfl⟩⟩) rfl p.1 p.2

theorem to_bobFresh : Leads annFresh (refreshMetas .two) [] (settleData .refresh) bobFresh := by
  have p := put_bobFresh annFresh bobFresh.bob bobFresh.market
  refine settle_step .refresh small_annFresh .two bobMoves bob_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := annFresh) .two, rfl, rfl⟩⟩) rfl p.1 p.2

theorem to_taken : Leads bobFresh (takeoverMetas .two .three) [cleoKey] (takeoverData 0xFFFFFFFFFFFFFFFF) taken := by
  have p := put_takeover bobFresh taken.bob taken.cleo taken.market
  have swap {P : ChainAcct → Prop} {a b c : ChainAcct} (h : ∀ x ∈ [a, b, c], P x) : ∀ x ∈ [a, c, b], P x := by
    intro x member
    refine h x ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with h | h | h
    all_goals simp only [h, true_or, or_true]
  refine takeover_step small_bobFresh .two .three 0xFFFFFFFFFFFFFFFF (by decide +kernel) takeoverMoves
    takeover_computed (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩, List.forall_mem_cons.mpr
      ⟨⟨of_in (w := bobFresh) .three, rfl, rfl⟩, List.forall_mem_singleton.mpr ⟨of_in (w := bobFresh) .two, rfl, rfl⟩⟩⟩)
    rfl (fun a member => (p.1 a member).imp_right fun h => ?_) (swap p.2)
  change a ∈ [taken.market.at_ market, taken.cleo.at_ cleo, taken.bob.at_ bob]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h | h
  all_goals simp only [h, true_or, or_true]

/-! ### Cleo pays into the portfolio of Ann, and Ann takes money out -/

theorem to_helped : Leads taken (payMetas ann cleoKey cleoTokens) [cleoKey] (amountData Goal.portfolio.op 5000000)
    helped := by
  have p := put_help taken helped.ann helped.vault 2995000000
  refine pay_step small_taken .portfolio ann cleoKey cleoTokens 5000000 (by decide +kernel) taken.ann
    helped.ann 3000000000 2995000000 5310000000 5315000000
    (of_in (w := taken) .one) cleoTokens_in vault_in (by may_pay) (by has_tokens) ⟨rfl, rfl, by decide⟩
    (paid_portfolio ⟨by decide +kernel, by decide +kernel⟩ (by looked_up) (by looked_up))
    (by decide) rfl (by decide +kernel) (by decide +kernel) p.1 p.2

theorem out_once : ((withdrawMetas .one annTokens).map TxAccMeta.key).Nodup := by decide +kernel

theorem out_basic : (withdrawCall small_helped .one annTokens 100000000 out_once).Basic := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

theorem out_allowed : (withdrawCall small_helped .one annTokens 100000000 out_once).Allowed := by
  have mine : Positions.positions (chain helped) ann = [annSettled] := helped_ann
  have mkt : marketAt (chain helped) market = _ := helped_market.trans taken_market
  refine ⟨out_basic, by decide +kernel, ?_, ?_, ?_⟩
  · intro l member side
    change l ∈ Positions.positions (chain helped) ann at member
    rw [mine] at member
    obtain rfl := List.mem_singleton.mp member
    dsimp only
    change annSettled.entryK = Positions.index (marketAt (chain helped) market) annSettled.side ∧
      annSettled.cachedMm.toNat = Positions.mm annSettled (marketAt (chain helped) market) ∧
      annSettled.cachedIm.toNat = Positions.im annSettled (marketAt (chain helped) market)
    rw [mkt]
    decide +kernel
  · intro l member side
    change l ∈ Positions.positions (chain helped) ann at member
    rw [mine] at member
    obtain rfl := List.mem_singleton.mp member
    intro _ _
    change Positions.Young (chain helped) (marketAt (chain helped) market)
    rw [mkt]
    unfold Positions.Young
    decide +kernel
  · intro l member
    unfold Withdraw.Call.positions at member
    have member := (List.mem_filter.mp member).1
    change l ∈ Positions.positions (chain helped) ann at member
    rw [mine] at member
    obtain rfl := List.mem_singleton.mp member
    refine ⟨?_, by decide +kernel, ?_⟩
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, (withdrawMetas .one annTokens).take 7, ⟨market, false⟩, [], rfl, ?_, rfl, ?_⟩
      all_goals decide +kernel
    · change Withdraw.ValueFits annSettled (marketAt (chain helped) market)
      rw [mkt]
      unfold Withdraw.ValueFits
      decide +kernel

theorem out_ready : (withdrawCall small_helped .one annTokens 100000000 out_once).TokensReady := by
  have key : (withdrawCall small_helped .one annTokens 100000000 out_once).vault.key = vault := rfl
  refine ⟨?_, ?_, ?_⟩
  · constructor
    all_goals decide +kernel
  · rw [key]
    exact onlyItSigns.1.1
  · decide +kernel

theorem to_annOut : Leads helped (withdrawMetas .one annTokens) [annKey]
    (amountData IxOp.withdrawCollateral 100000000) annOut := by
  have p := put_ann helped annOut.ann annOut.vault 4100000000
  refine withdraw_step small_helped .one annTokens annKey 100000000 (by decide) out_once annOut.ann
    4000000000 4100000000 5315000000 5215000000 annTokens_in vault_in out_allowed out_ready ⟨rfl, rfl, by decide⟩
    ⟨by decide +kernel, by decide +kernel⟩ ?_ ?_ (by decide) rfl (by decide +kernel) p.1 p.2
  · simp only [World.of]
    looked_up
  · simp only [World.of]
    looked_up

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
