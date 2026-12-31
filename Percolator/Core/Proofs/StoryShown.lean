import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.StoryPath

/-!
# The premises of the page `Headline` hold together

A sentence says nothing if its premises never hold together. Here is, for each sentence, a place in one history where
all of them hold, and where the sentence has something to say: money moves, a position stands, cross-margin buffer was
lent.

A bankruptcy buffer that pays (4a) is in `StoryBankruptcyBuffer`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline

variable {w w' : World} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

instance (c : Chain) (pid k : Pubkey) : Decidable (DexOf c pid k) := by
  unfold DexOf
  infer_instance

theorem reached_from (way : Way withMarket w) : Reached Percolator.Core.program dep (chain w) :=
  reached (way_withMarket.trans way)

theorem sane_at (way : Way withMarket w) (is : DexOf (chain w) program dex) : Sane (chain w) program dex :=
  (Proofs.Never.staysSane dep _ dex (reached_from way) is).1

theorem call_at (way : Way withMarket w) (is : DexOf (chain w) program dex) (step : Leads w metas sg ix w') :
    Call dep dex (chain w) metas sg (chain w') :=
  ⟨rfl, sane_at way is, ix, step⟩

/-! ### 0: a DEX in a history, whose vault only the program signs for -/

theorem vault_at : (dexAt (chain old) dex).vaultPda = vault ∧ (dexAt (chain old) otherDex).vaultPda = otherVault := by
  decide +kernel

theorem shown0 : Reached Percolator.Core.program dep (chain old) ∧ DexOf (chain old) program dex ∧
    OnlyItSigns dep (dexAt (chain old) dex).vaultPda ∧ 0 < tokens (chain old) vault :=
  ⟨reached_from way_old, by decide +kernel, vault_at.1 ▸ onlyItSigns.1, by decide +kernel⟩

/-! ### 1a: Bob's loss is not booked, Ann is covered, and somebody refreshes her -/

theorem booked_moved : booked (chain moved) annHeld = 80000000 := by
  unfold booked result
  change (annHeld.posPnl.toNat : Int) + PortfolioText.resultOf (marketAt (chain moved) market)
    (marketAt (chain moved) market).totalPosPnl.toNat annHeld = _
  rw [moved_market]
  decide +kernel

theorem shown1a : Call dep dex (chain moved) (refreshMetas .one) [] (chain annFresh) ∧
    PortfolioOf (chain moved) program dex ann ∧ (portfolioAt (chain moved) ann).owner ∉ ([] : List Pubkey) ∧
    (portfolioAt (chain moved) ann).matcherCtx = Pubkey.zero ∧ NoGainWaits (chain moved) ann ∧
    (marginNow (chain moved) ann : Int) ≤ worthNow (chain moved) ann ∧ annHeld ∈ sided (chain moved) ann ∧
    (marketAt (chain moved) annHeld.market).status = STATUS_ACTIVE ∧
    contracts annHeld (marketAt (chain moved) annHeld.market) ≠ 0 := by
  have at_ : marketAt (chain moved) annHeld.market = _ := moved_market
  refine ⟨call_at way_moved (by decide +kernel) to_annFresh, by decide +kernel, List.not_mem_nil, by decide +kernel,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro l member _
    rw [moved_ann] at member
    obtain rfl := List.mem_singleton.mp member
    dsimp only
    rw [booked_moved, at_]
    unfold Positions.CanPay funds
    decide +kernel
  · unfold marginNow worthNow sided
    rw [moved_ann]
    simp only [List.map_cons, List.map_nil, booked_moved]
    rw [show ([annHeld].filter (·.side ≠ SIDE_FLAT)) = [annHeld] by decide +kernel]
    simp only [List.map_cons, List.map_nil, at_]
    decide +kernel
  · unfold sided
    rw [moved_ann]
    decide +kernel
  · rw [at_]
    rfl
  · rw [at_]
    decide +kernel

/-! ### 2a: Cleo pays into Ann's portfolio, and names no market. 2b: a refresh lends money of the market to Ann. -/

theorem shown2a : Call dep dex (chain taken) (payMetas ann cleoKey cleoTokens) [cleoKey] (chain helped) ∧
    PortfolioOf (chain taken) program dex ann ∧ (portfolioAt (chain taken) ann).owner ∉ [cleoKey] ∧
    (portfolioAt (chain taken) ann).matcherCtx = Pubkey.zero ∧ marketKeys (chain taken) ann = [market] ∧
    (∀ k ∈ marketKeys (chain taken) ann, ∀ m ∈ payMetas ann cleoKey cleoTokens, m.key ≠ k) ∧
    money (chain taken) ann < money (chain helped) ann := by
  have keys_ : marketKeys (chain taken) ann = [market] := by
    unfold marketKeys
    rw [taken_ann]
    rfl
  refine ⟨call_at way_taken (by decide +kernel) to_helped, by decide +kernel, by decide +kernel, by decide +kernel,
    keys_, ?_, ?_⟩
  · rw [keys_]
    decide +kernel
  · unfold money
    decide +kernel

theorem shown2b : Call dep dex (chain moved) (refreshMetas .one) [] (chain annFresh) ∧
    MarketOf (chain moved) program dex market ∧
    owedBy (chain annFresh) program dex market < owedBy (chain moved) program dex market :=
  ⟨call_at way_moved (by decide +kernel) to_annFresh, by decide +kernel, by
    unfold owedBy
    decide +kernel⟩

/-! ### 4a and 4e: the same refresh. The bankruptcy buffer stands, and the cross-margin buffer lends 80. -/

theorem shown4a : Call dep dex (chain moved) (refreshMetas .one) [] (chain annFresh) ∧
    MarketOf (chain moved) program dex market ∧
        (marketAt (chain moved) market).bankruptcyBufferAuth ∉ ([] : List Pubkey) ∧
    (marketAt (chain annFresh) market).status ≠ STATUS_RESOLVED ∧
        0 < (marketAt (chain moved) market).bankruptcyBuffer := by
  refine ⟨shown2b.1, shown2b.2.1, List.not_mem_nil, ?_, ?_⟩
  · rw [annFresh_market]
    decide
  · rw [moved_market]
    decide

theorem shown4e : Call dep dex (chain moved) (refreshMetas .one) [] (chain annFresh) ∧
    MarketOf (chain moved) program dex market ∧ (marketAt (chain moved) market).crossMarginBufferAuth ≠ Pubkey.zero ∧
    (marketAt (chain moved) market).crossMarginBufferAuth ∉ ([] : List Pubkey) ∧
    (marketAt (chain annFresh) market).status ≠ STATUS_RESOLVED ∧
    (marketAt (chain annFresh) market).crossMarginBuffer < (marketAt (chain moved) market).crossMarginBuffer := by
  refine ⟨shown2b.1, shown2b.2.1, ?_, List.not_mem_nil, shown4a.2.2.2.1, ?_⟩
  · rw [moved_market]
    decide
  · rw [annFresh_market, moved_market]
    decide

/-! ### 4b: the cross-margin buffer had lent 80. Then both are settled. -/

theorem settled_both : ∀ who : Who, ∀ l ∈ legsOf [annSettled] [bobSettled] [] who, l.entryK =
    index (live 1080000 1010 4611686029227387904 4611686007627387904 2 1600000000 0) l.side := by
  each

theorem shown4b : (marketAt (chain annFresh) market).crossMarginLent = 80000000 ∧
    ReachedWithLossesInFull dep dex market (chain bobFresh) ∧ MarketOf (chain bobFresh) program dex market ∧
    (marketAt (chain bobFresh) market).status = STATUS_ACTIVE ∧ sided (chain bobFresh) ann = [annSettled] ∧
    sided (chain bobFresh) bob = [bobSettled] ∧
    ∀ p, PortfolioOf (chain bobFresh) program dex p → ∀ l ∈ sided (chain bobFresh) p, l.market = market →
      l.entryK = index (marketAt (chain bobFresh) market) l.side := by
  refine ⟨congrArg Rec.Market.crossMarginLent annFresh_market, reached_in_full (way_withMarket.trans way_bobFresh),
    by decide +kernel, congrArg Rec.Market.status bobFresh_market, ?_, ?_, ?_⟩
  · unfold sided
    rw [bobFresh_ann]
    decide +kernel
  · unfold sided
    rw [bobFresh_bob]
    decide +kernel
  · intro p is l member _
    obtain ⟨who, rfl⟩ := who_of (by decide +kernel) is
    have member := (List.mem_filter.mp member).1
    rw [three_are bobFresh_ann bobFresh_bob (no_cleo rfl) who] at member
    rw [bobFresh_market]
    exact settled_both who l member

/-! ### 4g: at the same place every portfolio is up to date, and Ann's gain of 80 has been paid -/

theorem shown4g : Reached Percolator.Core.program dep (chain bobFresh) ∧
    (∀ k, MarketOf (chain bobFresh) program dex k → ReachedWithLossesInFull dep dex k (chain bobFresh)) ∧
    (∀ p, PortfolioOf (chain bobFresh) program dex p → UpToDate (chain bobFresh) p) ∧
    PortfolioOf (chain bobFresh) program dex ann ∧ annSettled ∈ positions (chain bobFresh) ann ∧
    (marketAt (chain bobFresh) market).status = STATUS_ACTIVE ∧ booked (chain moved) annHeld = 80000000 ∧
    annSettled.posPnl = 0 := by
  have only : ∀ a ∈ allAccounts bobFresh, a.owner = program → a.data.size = Rec.Market.size.toNat →
      a.key ∈ [market, second] := by
    decide +kernel
  refine ⟨reached_from way_bobFresh, fun k is => ?_, fun p is => ?_, by decide +kernel, ?_,
    congrArg Rec.Market.status bobFresh_market, booked_moved, rfl⟩
  · have in_ : k ∈ keys := by
      refine Decidable.byContradiction fun no => ?_
      have owner := is.1
      rw [empty no] at owner
      exact absurd owner (show Pubkey.zero ≠ program by decide)
    obtain ⟨a, member, rfl⟩ := exists_of (w := bobFresh) in_
    have at_ := holds member
    have either := only a member (at_ ▸ is.1) (at_ ▸ is.2.1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at either
    rcases either with h | h <;> rw [h]
    · exact reached_in_full (way_withMarket.trans way_bobFresh)
    · exact reached_in_full_second (way_withMarket.trans way_bobFresh)
  · obtain ⟨who, rfl⟩ := who_of (by decide +kernel) is
    have mine := three_are bobFresh_ann bobFresh_bob (no_cleo rfl) who
    unfold UpToDate Settled
    rw [mine]
    have at_ : ∀ l ∈ legsOf [annSettled] [bobSettled] [] who, l.market = market := by
      cases who <;> decide +kernel
    refine ⟨fun l member _ => ?_, fun l member => ?_, ?_⟩
    · rw [at_ l member, bobFresh_market]
      revert l member
      cases who <;> decide +kernel
    · rw [at_ l member, bobFresh_market]
      unfold Positions.payable funds
      revert l member
      cases who <;> decide +kernel
    · cases who <;> decide +kernel
  · rw [bobFresh_ann]
    exact List.mem_singleton_self _

/-! ### 4c: the takeover makes Bob's lock smaller, together with his units -/

theorem shown4c : Call dep dex (chain bobFresh) (takeoverMetas .two .three) [cleoKey] (chain taken) ∧
    PortfolioOf (chain bobFresh) program dex bob ∧ bobSettled ∈ sided (chain bobFresh) bob ∧
    bobLess ∈ sided (chain taken) bob ∧ bobLess.market = bobSettled.market ∧ bobLess.side = bobSettled.side ∧
    bobLess.lockedMm < bobSettled.lockedMm := by
  refine ⟨call_at way_bobFresh (by decide +kernel) to_taken, by decide +kernel, ?_, ?_, rfl, rfl, by decide⟩
  · rw [shown4b.2.2.2.2.2.1]
    exact List.mem_singleton_self _
  · unfold sided
    rw [taken_bob]
    decide +kernel

/-! ### 4d: the market follows the rule for margins -/

theorem shown4d : MarginRule (marketAt (chain withMarket) market) ∧
    0 < (marketAt (chain withMarket) market).maxMoveBps := by
  unfold MarginRule CoversFiveMoves
  decide +kernel

/-! ### 4f: the price changes while Ann's position is not settled again -/

theorem unsettled_nudged : Unsettled (chain nudged) program dex ann annHeld := by
  refine ⟨by decide +kernel, annHeld, ?_, rfl, rfl, rfl, rfl⟩
  unfold sided
  rw [nudged_ann]
  decide +kernel

theorem shown4f : ∃ es, Reached Percolator.Core.program dep (chain traded) ∧
    PortfolioOf (chain traded) program dex ann ∧ annHeld ∈ sided (chain traded) ann ∧
    annHeld.entryK = index (marketAt (chain traded) annHeld.market) annHeld.side ∧
    HistoryPath (fun a e b => EntryStep dep a e b ∧ Unsettled b program dex ann annHeld) (chain traded) es
      (chain nudged) ∧ (es.filter (UpdatesPrice annHeld.market)).length = 1 ∧
    annHeld.entryK ≠ index (marketAt (chain nudged) annHeld.market) annHeld.side := by
  obtain ⟨calls, step⟩ := to_nudged
  have one : ([TxEntry.ours (priceMetas .one) [priceKey] (priceData 1040000) calls].filter
      (UpdatesPrice annHeld.market)).length = 1 := by
    rw [List.filter_cons_of_pos (show UpdatesPrice annHeld.market (.ours (priceMetas .one) [priceKey]
      (priceData 1040000) calls) = true from decide_eq_true ⟨rfl, _, List.mem_cons_self, rfl⟩)]
    rfl
  refine ⟨_, reached_from way_traded, by decide +kernel, ?_, ?_,
    .time (c' := chain between) (by decide) rfl (.entry ⟨step, unsettled_nudged⟩ (.nil _)), one, ?_⟩
  · unfold sided
    rw [traded_ann]
    decide +kernel
  · rw [show marketAt (chain traded) annHeld.market = _ from traded_market]
    decide +kernel
  · rw [show marketAt (chain nudged) annHeld.market = _ from nudged_market]
    decide +kernel

/-! ### The records and the vault: here the vault holds exactly what the records say, and that is not nothing -/

theorem shown_covers : [market, second, ann, bob, cleo].Nodup ∧
    owedByAll (chain old) program dex [market, second, ann, bob, cleo] = tokens (chain old) vault ∧
    tokens (chain old) vault = 5215000000 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  unfold owedByAll owedBy
  decide +kernel

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
