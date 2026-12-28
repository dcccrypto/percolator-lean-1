import Percolator.Core.Audit.Exit
import Percolator.Core.Audit.Program
import Percolator.Core.Proofs.StoryShown

/-!
# The premises of the pages `Never`, `Exit` and `Program` hold together

For each sentence a place in one history where all its premises hold, and where the sentence has something to say.

A market that is closed (2d) is in `StoryClose`. A matcher that trades without the owner (6) is in `StoryMatcher`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never

variable {w w' : World} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

theorem next_at (way : Way nothingYet w) (is : DexOf (chain w) program dex) (step : Leads w metas sg ix w') :
    ∃ calls, Next dep dex (chain w) (.ours metas sg ix calls) (chain w') :=
  let ⟨calls, step⟩ := step
  ⟨calls, reached way, is, step⟩

/-! ### 1 and 3: Ann takes 100 out. She signs, Cleo does not. -/

theorem shown1 : ∃ e, Next dep dex (chain helped) e (chain annOut) ∧ OnlyItSigns dep (vaultOf (chain helped) dex) ∧
    tokens (chain annOut) (vaultOf (chain helped) dex) < tokens (chain helped) (vaultOf (chain helped) dex) := by
  obtain ⟨calls, next⟩ := next_at (way_withMarket.trans way_helped) (by decide +kernel) to_annOut
  have at_ : vaultOf (chain helped) dex = vault := by decide +kernel
  refine ⟨_, next, ?_, ?_⟩
  · rw [at_]
    exact onlyItSigns.1
  · rw [at_]
    decide +kernel

theorem shown3 : ∃ e, Next dep dex (chain helped) e (chain annOut) ∧ PortfolioOf (chain helped) program dex cleo ∧
    (∀ metas sg data calls, e = .ours metas sg data calls → (portfolioAt (chain helped) cleo).owner ∉ sg) ∧
    tokens (chain annOut) (vaultOf (chain helped) dex) < tokens (chain helped) (vaultOf (chain helped) dex) ∧
    0 < owedBy (chain helped) program dex cleo := by
  obtain ⟨calls, next⟩ := next_at (way_withMarket.trans way_helped) (by decide +kernel) to_annOut
  refine ⟨_, next, by decide +kernel, ?_, ?_, ?_⟩
  · intro metas sg data calls same
    cases same
    decide +kernel
  · have at_ : vaultOf (chain helped) dex = vault := by decide +kernel
    rw [at_]
    decide +kernel
  · unfold owedBy
    decide +kernel

/-! ### 2: the market from its creation to the end, and its creation -/

theorem shown2a_never : Reached Percolator.Core.program dep (chain withMarket) ∧
    MarketOf (chain withMarket) program dex market ∧
    (∃ between, HistoryPath (EntryStep dep) (chain withMarket) between (chain old)) ∧
    MarketOf (chain old) program dex market ∧
    (marketAt (chain old) market).marketId = (marketAt (chain withMarket) market).marketId ∧
    (marketAt (chain old) market).activeLegs ≠ (marketAt (chain withMarket) market).activeLegs :=
  let ⟨es, path⟩ := way_old
  ⟨reached way_withMarket, by decide +kernel, ⟨es, path_mono (fun _ _ _ good => good.2) path⟩, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- 2b and 2c: the call that makes the market. -/
theorem shown2c : ∃ e, Next dep dex (chain withBoth) e (chain withMarket) ∧
    ¬ MarketOf (chain withBoth) program dex market ∧ MarketOf (chain withMarket) program dex market ∧
    (dexAt (chain withBoth) dex).nextMarketId < (dexAt (chain withMarket) dex).nextMarketId := by
  obtain ⟨calls, next⟩ := next_at way_withBoth (by decide +kernel) to_withMarket
  exact ⟨_, next, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 2d and 7: the refresh of Ann, for which the market lends. -/
theorem shown7 : ∃ e, Next dep dex (chain moved) e (chain annFresh) ∧ MarketOf (chain moved) program dex market ∧
    MarketOf (chain annFresh) program dex market ∧
    (marketAt (chain moved) market).insFronted.toNat < (marketAt (chain annFresh) market).insFronted.toNat := by
  obtain ⟨calls, next⟩ := next_at (way_withMarket.trans way_moved) (by decide +kernel) to_annFresh
  exact ⟨_, next, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### 4: two DEXes of one program. A deposit changes a record and the vault of one. -/

theorem shown4 : ∃ e, Next dep dex (chain withCleo) e (chain annPaid) ∧ DexOf (chain withCleo) program otherDex ∧
    dex ≠ otherDex ∧ OnlyItSigns dep (vaultOf (chain withCleo) otherDex) ∧ OfDex (chain withCleo) program dex ann ∧
    ((chain annPaid).acctOrEmpty ann).data ≠ ((chain withCleo).acctOrEmpty ann).data ∧
    OfDex (chain withCleo) program otherDex otherDex := by
  obtain ⟨calls, next⟩ := next_at (way_withMarket.trans way_withCleo) (by decide +kernel) to_annPaid
  have at_ : vaultOf (chain withCleo) otherDex = otherVault := by decide +kernel
  refine ⟨_, next, by decide +kernel, by decide +kernel, ?_, .inr (.inr (by decide +kernel)), ?_,
    .inl ⟨rfl, by decide +kernel⟩⟩
  · rw [at_]
    exact onlyItSigns.2
  · intro same
    have := congrArg (fun d => (Rec.Portfolio.readBytes d).capital) same
    revert this
    decide +kernel

/-! ### 5: the same deposit brings tokens -/

theorem shown5 : ∃ e, Next dep dex (chain withCleo) e (chain annPaid) ∧
    OnlyItSigns dep (vaultOf (chain withCleo) dex) ∧
    tokens (chain withCleo) (vaultOf (chain withCleo) dex) < tokens (chain annPaid) (vaultOf (chain withCleo) dex) := by
  obtain ⟨calls, next⟩ := next_at (way_withMarket.trans way_withCleo) (by decide +kernel) to_annPaid
  have at_ : vaultOf (chain withCleo) dex = vault := by decide +kernel
  refine ⟨_, next, ?_, ?_⟩
  · rw [at_]
    exact onlyItSigns.1
  · rw [at_]
    decide +kernel

/-! ### 6: the trade gives Ann a position -/

theorem priced_ann : positions (chain priced) ann = [] :=
  free_all (w := priced) free_annPaid free_bobPaid free_cleoPaid .one

theorem shown6 : ∃ e, Next dep dex (chain priced) e (chain traded) ∧ PortfolioOf (chain traded) program dex ann ∧
    Grew (chain priced) (chain traded) ann := by
  obtain ⟨calls, next⟩ := next_at (way_withMarket.trans way_priced) (by decide +kernel) to_traded
  refine ⟨_, next, by decide +kernel, annHeld, ?_, by decide, ?_⟩
  · rw [traded_ann]
    exact List.mem_singleton_self _
  · rw [priced_ann]
    exact fun ⟨_, no, _⟩ => List.not_mem_nil no

/-! ### 8: the second price -/

theorem shown8 : ∃ e, Next dep dex (chain later) e (chain moved) ∧ MarketOf (chain later) program dex market ∧
    MarketOf (chain moved) program dex market ∧
    (marketAt (chain moved) market).markPrice ≠ (marketAt (chain later) market).markPrice := by
  obtain ⟨calls, next⟩ := next_at (way_withMarket.trans way_later) (by decide +kernel) to_moved
  exact ⟨_, next, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### `Exit`: the first market has an old price and three holders. Two of them also hold the second market. -/

theorem old_positions (who : Who) : positions (chain old) who.place =
    legsOf [annSettled, annSecond] [bobLess] [cleoHeld, cleoSecond] who :=
  last_positions (w := old) (show old.ann = crossed.ann from rfl) (show old.bob = crossed.bob from rfl)
    (show old.cleo = crossed.cleo from rfl) who

theorem in_market : ∀ who : Who, (∃ l ∈ legsOf [annSettled, annSecond] [bobLess] [cleoHeld, cleoSecond] who,
      l.market = market) ∧
    ∀ l ∈ legsOf [annSettled, annSecond] [bobLess] [cleoHeld, cleoSecond] who, l.market ≠ market →
      l.market = second := by each

theorem second_young : (marketAt (chain old) second).status = STATUS_ACTIVE ∧
    Young (chain old) (marketAt (chain old) second) := by
  unfold Young
  decide +kernel

theorem small_accounts (k : Pubkey) : ((chain old).acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
  have small : Small old := small_of (by decide +kernel)
  by_cases in_ : k ∈ keys
  · obtain ⟨a, member, rfl⟩ := exists_of (w := old) in_
    rw [holds member]
    exact Nat.le_trans (small a member) (by decide)
  · rw [empty in_]
    exact Nat.zero_le _

open Percolator.Core.Audit.Exit in
theorem shown_exit : DeadMarket dep (chain old) dex market ∧ Holders (chain old) program dex market [ann, bob, cleo] ∧
    (∀ p ∈ [ann, bob, cleo], OthersAreYoung (chain old) market p) := by
  refine ⟨⟨shown0.1, shown0.2.1, shown0.2.2.1, ?_, small_accounts, by decide +kernel, .inr ⟨by decide +kernel,
    by decide +kernel⟩⟩, ⟨by decide +kernel, by decide +kernel, fun p is _ => ?_⟩, fun p member => ?_⟩
  · rw [vault_at.1]
    decide +kernel
  · obtain ⟨who, rfl⟩ := who_of (by decide +kernel) is
    cases who
    all_goals decide +kernel
  · have named : ∃ who : Who, p = who.place := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h | h
      · exact ⟨.one, h⟩
      · exact ⟨.two, h⟩
      · exact ⟨.three, h⟩
    obtain ⟨who, rfl⟩ := named
    unfold OthersAreYoung
    rw [old_positions who]
    intro l mem other _
    rw [(in_market who).2 l mem other]
    exact second_young.2

/-- Ann and Cleo also hold the second market, which is active. -/
theorem shown_second : (∀ p ∈ [ann, cleo], ∃ l ∈ positions (chain old) p, l.market = second) ∧
    (marketAt (chain old) second).status = STATUS_ACTIVE := by
  refine ⟨List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩, second_young.1⟩
  · exact ⟨annSecond, old_positions .one ▸ List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · exact ⟨cleoSecond, old_positions .three ▸ List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

theorem old_market : marketAt (chain old) market =
    live 1100000 1020 4611686029427387904 4611686007427387904 3 1600000000 0 :=
  (market_of old).trans ((market_of risen).symm.trans risen_market)

open Percolator.Core.Audit.Exit in
/-- The money is not nothing: at the last price Ann has won 20 that nobody has booked, and Bob has lost. -/
theorem shown_gains : NoGainCut (chain old) market [ann, bob, cleo] ∧ NoGainCut (chain old) market [ann] ∧
    gainNow (chain old) market ann = 20000000 ∧ 0 < lossNow (chain old) bob := by
  suffices all : NoGainCut (chain old) market [ann, bob, cleo] ∧ NoGainCut (chain old) market [ann] ∧
      gainNow (chain old) market ann = 20000000 ∧
      0 < ((positions (chain old) bob).map fun l => (-(Headline.booked (chain old) l)).toNat).sum from
    ⟨all.1, all.2.1, all.2.2.1, Nat.lt_of_lt_of_le all.2.2.2 (Nat.le_add_right ..)⟩
  have one := old_positions .one
  have two := old_positions .two
  have three := old_positions .three
  unfold Who.place at one two three
  dsimp only at one two three
  unfold NoGainCut gainNow
  simp only [List.map_cons, List.map_nil, one, two, three, old_market, legsOf]
  decide +kernel

/-! ### `Program`: a call that succeeds -/

theorem shown_program : ∃ c' metas sg ix, AgaveTxBounds (chain later) metas sg ix ∧
    Ran Percolator.Core.program (chain later) metas sg ix program c' := by
  obtain ⟨calls, step⟩ := to_moved
  exact ⟨_, _, _, _, step.ran⟩

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
