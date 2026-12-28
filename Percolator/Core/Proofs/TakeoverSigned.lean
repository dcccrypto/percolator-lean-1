import Percolator.Core.Proofs.TakeoverTable

/-!
# What the call itself says about an accepted takeover

`TakeoverDone.Done` speaks of the records before and after. Who signed and which accounts were passed is here. A
handler shows `Done h` and `Signed h e` for every accepted call.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Audit.Headline (marketKeys)

structure Signed (h : Hit) (e : TxEntry) : Prop where
  /-- The taker's owner signed, and both portfolios and the market are among the accounts. -/
  named : ∃ metas sg data calls, e = .ours metas sg data calls ∧ (portfolioAt h.before h.taker).owner ∈ sg ∧
    ∀ k ∈ [h.loser, h.taker, h.market], ∃ m ∈ metas, m.key = k
  /-- No other position of the two has the number of the market that is taken over in. -/
  ids : ∀ p ∈ [h.loser, h.taker], ∀ l ∈ positions h.before p, l.market ≠ h.market → l.marketId ≠ h.m.marketId

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf TradeDone.termsOf TradeDone.bookOf

theorem consented {h : Hit} {e : TxEntry} (signed : Signed h e) : Never.Consented h.before h.taker e := by
  obtain ⟨metas, sg, data, calls, is, owner, -⟩ := signed.named
  exact ⟨metas, sg, data, calls, is, .inl owner⟩

private theorem same_number : ∀ L : List Rec.Leg, (L.map (·.marketId)).Nodup → ∀ x ∈ L, ∀ y ∈ L,
    x.marketId = y.marketId → x = y
  | [], _, _, hx, _, _, _ => absurd hx List.not_mem_nil
  | z :: L, nodup, x, hx, y, hy, same => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp hx with ex | hx <;> rcases List.mem_cons.mp hy with ey | hy
    · rw [ex, ey]
    · rw [← ex] at nodup
      exact absurd (List.mem_map.mpr ⟨y, hy, same.symm⟩) nodup.1
    · rw [← ey] at nodup
      exact absurd (List.mem_map.mpr ⟨x, hx, same⟩) nodup.1
    · exact same_number L nodup.2 x hx y hy same

/-- Records have different numbers if each market is held once and two markets give two numbers. -/
private theorem nodup_ids : ∀ L : List Rec.Leg, (∀ k, (L.filter (·.market = k)).length ≤ 1) →
    (∀ x ∈ L, ∀ y ∈ L, x.market ≠ y.market → x.marketId ≠ y.marketId) → (L.map (·.marketId)).Nodup
  | [], _, _ => List.nodup_nil
  | x :: L, once, apart => by
    have rest := nodup_ids L (fun k => by
      have := once k
      rw [List.filter_cons] at this
      split at this
      · simp only [List.length_cons] at this
        omega
      · exact this)
      (fun a ha b hb => apart a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun inside => ?_, rest⟩
    obtain ⟨y, hy, same⟩ := List.mem_map.mp inside
    by_cases one : x.market = y.market
    · have := once x.market
      rw [List.filter_cons_of_pos (by simp), List.length_cons] at this
      have there : y ∈ L.filter (·.market = x.market) := List.mem_filter.mpr ⟨hy, decide_eq_true one.symm⟩
      have := List.length_pos_of_mem there
      omega
    · exact apart x List.mem_cons_self y (List.mem_cons_of_mem _ hy) one same.symm

/-- Afterwards neither of the two holds a market number twice. -/
theorem once_after {h : Hit} {e : TxEntry} (done : Done h) (sane : Sane h.before h.pid h.dex) (signed : Signed h e) :
    ∀ p ∈ [h.loser, h.taker], ((positions h.after p).map (·.marketId)).Nodup := by
  intro p mem
  have one : p = h.loser ∨ p = h.taker := (List.mem_cons.mp mem).imp id List.mem_singleton.mp
  obtain ⟨-, -, others, -, -, was⟩ := party done one
  obtain ⟨gains, o, b, f⟩ := filled done sane
  obtain ⟨y, -, stored_, -⟩ := stored done sane f one
  have at_ : legsIn h.after p h.market = [] ∨
      ∃ l, legsIn h.after p h.market = [l] ∧ l.marketId = h.m.marketId := by
    unfold TradeDone.Stored at stored_
    split at stored_
    · exact .inl stored_
    · obtain ⟨l, is, holds⟩ := stored_
      exact .inr ⟨l, is, holds.place.2.2⟩
  -- a record of another market was there before
  have old : ∀ x ∈ positions h.after p, x.market ≠ h.market → x ∈ positions h.before p := fun x inside ne => by
    have : x ∈ legsIn h.after p x.market := List.mem_filter.mpr ⟨inside, decide_eq_true rfl⟩
    rw [others x.market ne] at this
    exact (List.mem_filter.mp this).1
  have new : ∀ x ∈ positions h.after p, x.market = h.market → x.marketId = h.m.marketId := fun x inside is => by
    have : x ∈ legsIn h.after p h.market := List.mem_filter.mpr ⟨inside, decide_eq_true is⟩
    rcases at_ with none_ | ⟨l, is_, id⟩
    · rw [none_] at this
      exact absurd this List.not_mem_nil
    · rw [is_, List.mem_singleton] at this
      rw [this]
      exact id
  refine nodup_ids _ (fun k => ?_) (fun x hx y hy ne => ?_)
  · change (legsIn h.after p k).length ≤ 1
    by_cases traded : k = h.market
    · rw [traded]
      rcases at_ with none_ | ⟨l, is_, -⟩
      · rw [none_]
        exact Nat.zero_le _
      · rw [is_]
        exact Nat.le_refl _
    · rw [others k traded]
      rcases TradeDone.one_record (k := k) sane was with none_ | ⟨l, is_, -, -⟩
      · rw [none_]
        exact Nat.zero_le _
      · rw [is_]
        exact Nat.le_refl _
  · by_cases a : x.market = h.market
    · have b : y.market ≠ h.market := fun e => ne (a.trans e.symm)
      rw [new x hx a]
      exact (signed.ids p mem y (old y hy b) b).symm
    by_cases b : y.market = h.market
    · rw [new y hy b]
      exact signed.ids p mem x (old x hx a) a
    intro same
    have xb := old x hx a
    have yb := old y hy b
    have nodup := ((sane.2.1 p was).2.2.1)
    exact ne (congrArg Rec.Leg.market (same_number _ nodup x xb y yb same))

end Percolator.Core.Proofs.TakeoverDone
