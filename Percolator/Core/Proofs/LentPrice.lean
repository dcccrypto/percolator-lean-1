import Percolator.Core.Proofs.LentRows
import Percolator.Core.Proofs.Price

/-!
# A price step keeps the balance of `LentCrossMarginBufferComesBack`

A price step moves no money. What the positions have not booked changes by what they won in it, and that is what the
ROUNDING WON `w` takes up.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Cranks

/-- `unrounded` of a portfolio is what the portfolio has not booked: a flat place has no size. -/
theorem unrounded_due {c : Chain} {pid dex p : Pubkey} (k : Pubkey) (is : PortfolioOf c pid dex p)
    (empty : ∀ l ∈ positions c p, l.side = SIDE_FLAT → l.qty = 0) : unrounded c pid dex k p = due c p k := by
  have flat : ∀ l ∈ positions c p, l.side = SIDE_FLAT → open_ (marketAt c k) l = 0 := by
    intro l member side
    have none : l.qty = 0 := empty l member side
    unfold open_
    simp [none, Rat.div_def, Rat.zero_mul]
  have same : ∀ L : List Rec.Leg, (∀ l ∈ L, l ∈ positions c p) →
      ((L.filter (·.market = k)).map (open_ (marketAt c k))).sum =
      (((L.filter (·.side ≠ SIDE_FLAT)).filter (·.market = k)).map (open_ (marketAt c k))).sum := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons l L ih =>
      intro inside
      have rest := ih fun x h => inside x (List.mem_cons_of_mem _ h)
      by_cases side : l.side = SIDE_FLAT
      · rw [List.filter_cons_of_neg (p := fun x : Rec.Leg => decide (x.side ≠ SIDE_FLAT)) (by simp [side])]
        by_cases here : l.market = k
        · rw [List.filter_cons_of_pos (by simpa using here), List.map_cons, List.sum_cons,
            flat l (inside l List.mem_cons_self) side, Rat.zero_add, rest]
        · rw [List.filter_cons_of_neg (by simpa using here), rest]
      · rw [List.filter_cons_of_pos (p := fun x : Rec.Leg => decide (x.side ≠ SIDE_FLAT)) (by simpa using side)]
        by_cases here : l.market = k
        · rw [List.filter_cons_of_pos (by simpa using here), List.filter_cons_of_pos (by simpa using here),
            List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, rest]
        · rw [List.filter_cons_of_neg (by simpa using here), List.filter_cons_of_neg (by simpa using here), rest]
  unfold unrounded
  rw [ite_eq_right (not_not_intro is)]
  unfold due held sided
  rw [← same _ fun _ h => h]
  unfold open_
  rfl

/-- What the portfolios of `ps` won in a step from `c` to `c'`, as `Headline.Won` counts it. -/
def gained (c c' : Chain) (pid dex k : Pubkey) (ps : List Pubkey) : Rat :=
  (ps.map (unrounded c' pid dex k)).sum - (ps.map (unrounded c pid dex k)).sum

/-- A price step of another market wins nothing in market `k`. -/
theorem gained_other (d : Price) (ok : d.ok) (dex : Pubkey) {k : Pubkey} (ne : k ≠ d.mkt.key) (ps : List Pubkey) :
    gained d.c d.after d.pid dex k ps = 0 := by
  have old : Audit.MarketAt d.mkt.old d.pid := (price_checks d ok).2.2.2.2.2.1
  obtain ⟨_, -, -, -, is, only⟩ := price_written d ok
  have rest : ∀ a ∉ [d.mkt.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  have values : ∀ p, unrounded d.after d.pid dex k p = unrounded d.c d.pid dex k p := by
    intro p
    have market : marketAt d.after k = marketAt d.c k := by
      unfold marketAt
      rw [rest k (by simpa using ne)]
    have same : p ≠ d.mkt.key → d.after.acctOrEmpty p = d.c.acctOrEmpty p := fun h => rest p (by simpa using h)
    have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
    by_cases mine : p = d.mkt.key
    · subst mine
      have before : ¬ PortfolioOf d.c d.pid dex d.mkt.key := fun h => apart (old.2.2.1.symm.trans h.2.1)
      have later : ¬ PortfolioOf d.after d.pid dex d.mkt.key := fun h => apart (is.2.2.1.symm.trans h.2.1)
      exact (ite_eq_left later).trans (ite_eq_left before).symm
    have eq := same mine
    unfold unrounded PortfolioOf portfolioAt positions
    simp only [eq, market]
    rfl
  unfold gained
  rw [funext values, Rat.sub_self]

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] positions in
theorem price_owes (d : Price) (ok : d.ok) (dex k : Pubkey) {w : Rat} (sane : Sane d.c d.pid dex)
    (ps : List Pubkey) (once : ps.Nodup)
    (covers : ∀ p, PortfolioOf d.c d.pid dex p → (∃ l ∈ positions d.c p, l.market = k) → p ∈ ps)
    (owes : Owes d.c d.pid dex k w) : Owes d.after d.pid dex k (w + gained d.c d.after d.pid dex k ps) := by
  have checks := price_checks d ok
  have old : Audit.MarketAt d.mkt.old d.pid := checks.2.2.2.2.2.1
  have live : d.mkt.before.status = STATUS_ACTIVE := checks.2.2.2.2.2.2.1
  obtain ⟨_, -, written, -, is, only⟩ := price_written d ok
  have rest : ∀ a ∉ [d.mkt.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  have pos : ∀ p, PortfolioOf d.c d.pid dex p → positions d.after p = positions d.c p := fun p is_ => by
    have ne : p ≠ d.mkt.key := fun e => by
      have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
      have size : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Portfolio.accountSize.toNat := by
        rw [← e]
        exact is_.2.1
      exact apart (old.2.2.1.symm.trans size)
    unfold positions
    rw [rest p (by simp [ne])]
  have records : ∀ p, PortfolioOf d.after d.pid dex p → PortfolioOf d.c d.pid dex p := fun p is_ => by
    have ne : p ≠ d.mkt.key := fun e => by
      have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
      have size : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Portfolio.accountSize.toNat := by
        rw [← e]
        exact is_.2.1
      exact apart (is.2.2.1.symm.trans size)
    unfold PortfolioOf portfolioAt at is_ ⊢
    rwa [rest p (by simp [ne])] at is_
  have records' : ∀ p, PortfolioOf d.c d.pid dex p → PortfolioOf d.after d.pid dex p := fun p is_ => by
    have ne : p ≠ d.mkt.key := fun e => by
      have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
      have size : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Portfolio.accountSize.toNat := by
        rw [← e]
        exact is_.2.1
      exact apart (old.2.2.1.symm.trans size)
    unfold PortfolioOf portfolioAt at is_ ⊢
    rwa [rest p (by simp [ne])]
  have unmoved : ∀ p, (PortfolioOf d.c d.pid dex p ↔ PortfolioOf d.after d.pid dex p) :=
    fun p => ⟨records' p, records p⟩
  by_cases here : k = d.mkt.key
  rotate_left
  · rw [gained_other d ok dex here, Rat.add_zero]
    refine of_accounts owes [d.mkt.key] rest (.out (rest k (by simp [here]))) fun _ a m => ?_
    obtain rfl := List.mem_singleton.mp m
    exact .market old.2.2.1 is.2.2.1
  subst here
  intro after _
  have was : MarketOf d.c d.pid dex d.mkt.key := by
    refine ⟨old.2.1, old.2.2.1, old.2.2.2, ?_⟩
    have dex' := after.2.2.2
    rw [show marketAt d.after d.mkt.key = d.mkt.after from rfl, written] at dex'
    exact dex'
  obtain ⟨qs, qsOnce, all, complete, le⟩ := owes.active was live
  have lim := sane.limits _ was
  have now := (price_effect d lim ok).1
  have money : room (marketAt d.after d.mkt.key) = room (marketAt d.c d.mkt.key) := by
    unfold room
    rw [show marketAt d.after d.mkt.key = d.mkt.after from rfl, now, Proofs.NewMoney.rolled_eq]
    rfl
  have theirs : ∀ p ∈ ps.filter (PortfolioOf d.c d.pid dex ·), PortfolioOf d.c d.pid dex p :=
    fun p m => of_decide_eq_true (List.mem_filter.mp m).2
  have some_ : ∀ (c : Chain) p, due c p d.mkt.key ≠ 0 → ∃ l ∈ positions c p, l.market = d.mkt.key := by
    intro c p nonzero
    refine Classical.byContradiction fun none => nonzero (due_none fun l inside at_ => none ⟨l, inside, at_⟩)
  have listed : ∀ p, PortfolioOf d.c d.pid dex p → (∃ l ∈ positions d.c p, l.market = d.mkt.key) →
      p ∈ ps.filter (PortfolioOf d.c d.pid dex ·) :=
    fun p is_ has => List.mem_filter.mpr ⟨covers p is_ has, decide_eq_true is_⟩
  have same : dues d.c qs d.mkt.key = dues d.c (ps.filter (PortfolioOf d.c d.pid dex ·)) d.mkt.key :=
    sums_agree qsOnce (once.sublist List.filter_sublist)
      (fun p m nonzero => listed p (all p m) (some_ _ _ nonzero))
      fun p m nonzero => complete p (theirs p m) nonzero
  have flat : ∀ p, PortfolioOf d.c d.pid dex p → ∀ l ∈ positions d.c p, l.side = SIDE_FLAT → l.qty = 0 :=
    fun p is_ l member => (((sane.2.1 p is_).2.2.2 l member).2.2.2.2.1.1)
  have values : ∀ L : List Pubkey, gained d.c d.after d.pid dex d.mkt.key L =
      dues d.after (L.filter (PortfolioOf d.c d.pid dex ·)) d.mkt.key -
      dues d.c (L.filter (PortfolioOf d.c d.pid dex ·)) d.mkt.key := by
    intro L
    induction L with
    | nil => simp [gained, dues, Rat.sub_self]
    | cons p L ih =>
      unfold gained dues at ih ⊢
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      by_cases is_ : PortfolioOf d.c d.pid dex p
      · rw [List.filter_cons_of_pos (by simpa using is_), List.map_cons, List.map_cons, List.sum_cons,
          List.sum_cons, unrounded_due _ (records' p is_) (pos p is_ ▸ flat p is_), unrounded_due _ is_ (flat p is_)]
        grind
      · rw [List.filter_cons_of_neg (by simpa using is_)]
        have before : unrounded d.c d.pid dex d.mkt.key p = 0 := ite_eq_left is_
        have later : unrounded d.after d.pid dex d.mkt.key p = 0 := ite_eq_left fun h => is_ (records p h)
        rw [before, later]
        grind
  refine ⟨ps.filter (PortfolioOf d.c d.pid dex ·), once.sublist List.filter_sublist,
    fun p m => records' p (theirs p m), fun p is_ nonzero => ?_, ?_⟩
  · have was_ := records p is_
    exact listed p was_ (pos p was_ ▸ some_ _ _ nonzero)
  · rw [money, values]
    rw [same] at le
    grind

end Percolator.Core.Proofs.Lent
