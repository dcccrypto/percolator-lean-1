import Percolator.Core.Audit.Headline
import Percolator.Core.Impl.Takeover
import Percolator.Core.Proofs.PortfolioTotals
import Percolator.Core.Proofs.PortfolioUpToDate

/-! # Cross margin: paid money is shared by all positions

"Covered" means: with all results booked, the free money and all locks together pay all maintenance margins. Then
closing broke positions is refused, a refresh fills every lock, and a takeover is refused.
`covered_up_to_date_is_not_taken` says the last part about the accounts, for the handler proof: the takeover asks both
portfolios to be up to date before, and an up to date portfolio has every result booked. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMargin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Impl.Portfolio
open Percolator.Core.Impl.Settle (most least)
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.Settle

def margins (l : List Position) : Nat := (l.map (·.trader.mm.toNat)).sum

theorem locked_le_margins {l : List Position} (h : ∀ q ∈ l, q.trader.cash.toNat ≤ q.trader.mm.toNat) :
    locked l ≤ margins l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons q l ih =>
    have a := h q List.mem_cons_self
    have b := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [locked, margins, List.map_cons, List.sum_cons] at b ⊢
    omega

theorem full_of_covered {l : List Position} (h : ∀ q ∈ l, q.trader.cash.toNat ≤ q.trader.mm.toNat)
    (c : margins l ≤ locked l) : ∀ q ∈ l, q.trader.cash = q.trader.mm := by
  induction l with
  | nil => exact fun q hq => absurd hq List.not_mem_nil
  | cons q l ih =>
    have a := h q List.mem_cons_self
    have rest := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have b := locked_le_margins rest
    simp only [locked, margins, List.map_cons, List.sum_cons] at b c ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact UInt64.toNat_inj.mp (by omega)
    · exact ih rest (by omega) x hx

/-- **After a refresh of a covered portfolio every lock is full.** -/
theorem covered_fills_every_lock {free free' : UInt64} {l r : List Position}
    (owed : ∀ q ∈ l, q.trader.unpaid.toNat ≤ q.pool.owed.toNat)
    (h : (refreshAll free l).eval = .ok (free', r)) (c : margins r ≤ free'.toNat + locked r) :
    ∀ q ∈ r, q.trader.cash = q.trader.mm := by
  obtain ⟨current, none | full⟩ := refreshAll_upToDate owed h
  · subst none
    exact full_of_covered (fun q hq => (current q hq).lock) (by simpa using c)
  · exact full

/-- **A covered portfolio cannot be taken over**, whatever gains count. The second premise says that no other position
    holds more than its margin, which is so after every refresh, and stays so while margins rise. -/
theorem covered_is_not_taken (p : TradeFill.Purse) (x : TradeFill.Position) (gains : UInt64)
    (c : p.allMm.toNat ≤ p.free.toNat + p.locked.toNat) (one : x.mm.toNat ≤ p.allMm.toNat)
    (part : x.lock.toNat ≤ p.locked.toNat)
    (others : p.locked.toNat - x.lock.toNat ≤ p.allMm.toNat - x.mm.toNat) :
    (Takeover.allowed p x gains).eval ≠ .ok true := by
  intro h
  simp only [Takeover.allowed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨all, sum, reach, sum', limit, share, h⟩ := h
  have a := checkedAdd_exact sum
  have b := checkedAdd_exact sum'
  have fifths := (mulDivFloor_exact share).2.2.1
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, short | low⟩ := h
  all_goals
    simp only [UInt64.lt_iff_toNat_lt] at *
  · have s := add_toNat (a := all) (b := least gains (most - all)) (by
      have := least_toNat gains (most - all)
      have := sub_toNat (a := most) (b := all) (by have := all.toNat_lt; rw [most_toNat]; omega)
      have := most_toNat
      omega)
    omega
  · have s := add_toNat (a := reach) (b := least x.unpaid (most - reach)) (by
      have := least_toNat x.unpaid (most - reach)
      have := sub_toNat (a := most) (b := reach) (by have := reach.toNat_lt; rw [most_toNat]; omega)
      have := most_toNat
      omega)
    have : limit.toNat ≤ x.mm.toNat := by
      rw [fifths]
      simp
      omega
    omega

/-- **Unpaid gains count too:** if paid money and the gains that count cover all margins, a takeover needs a position
    whose own money (lock, its own unpaid gain, free money) is below three fifths of its margin. -/
theorem covered_by_gains_leaves_three_fifths (p : TradeFill.Purse) (x : TradeFill.Position) (gains : UInt64)
    (c : p.allMm.toNat ≤ p.free.toNat + p.locked.toNat + gains.toNat)
    (h : (Takeover.allowed p x gains).eval = .ok true) :
    x.lock.toNat < x.mm.toNat ∧
      (p.free.toNat + x.lock.toNat + x.unpaid.toNat) * 5 < x.mm.toNat * 3 := by
  simp only [Takeover.allowed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨all, sum, reach, sum', limit, share, h⟩ := h
  have a := checkedAdd_exact sum
  have b := checkedAdd_exact sum'
  have fifths := (mulDivFloor_exact share).2.2.1
  have mm := x.mm.toNat_lt
  have big := p.allMm.toNat_lt
  have m := most_toNat
  have g := least_toNat gains (most - all)
  have g' := sub_toNat (a := most) (b := all) (by have := all.toNat_lt; omega)
  have u := least_toNat x.unpaid (most - reach)
  have u' := sub_toNat (a := most) (b := reach) (by have := reach.toNat_lt; omega)
  have s := add_toNat (a := all) (b := least gains (most - all)) (by have := all.toNat_lt; omega)
  have t := add_toNat (a := reach) (b := least x.unpaid (most - reach)) (by have := reach.toNat_lt; omega)
  have l : limit.toNat = x.mm.toNat * 3 / 5 := by rw [fifths]; rfl
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨short, no | low⟩ := h
  all_goals
    simp only [UInt64.lt_iff_toNat_lt] at *
  · omega
  · exact ⟨short, by omega⟩

/-! ### Over the accounts: an up to date portfolio

The handler's purse is `free = capital`, `locked = totalLockedMm`, `allMm = totalMm` of the header, and the position's
`lock` and `mm` are `lockedMm` and `cachedMm` of the leg. -/

open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline (money marginNow sided)

/-- No other leg holds more than its margin, in sums. -/
theorem others_locked (L : List Rec.Leg) (h : ∀ l ∈ L, l.lockedMm.toNat ≤ l.cachedMm.toNat) (l : Rec.Leg) (m : l ∈ L) :
    l.lockedMm.toNat ≤ (L.map (·.lockedMm.toNat)).sum ∧ l.cachedMm.toNat ≤ (L.map (·.cachedMm.toNat)).sum ∧
      (L.map (·.lockedMm.toNat)).sum + l.cachedMm.toNat ≤ (L.map (·.cachedMm.toNat)).sum + l.lockedMm.toNat := by
  have all : ∀ L : List Rec.Leg, (∀ l ∈ L, l.lockedMm.toNat ≤ l.cachedMm.toNat) →
      (L.map (·.lockedMm.toNat)).sum ≤ (L.map (·.cachedMm.toNat)).sum := by
    intro L
    induction L with
    | nil => exact fun _ => Nat.le_refl _
    | cons a L ih =>
      intro h
      have := h a List.mem_cons_self
      have := ih fun l m => h l (List.mem_cons_of_mem _ m)
      simp only [List.map_cons, List.sum_cons]
      omega
  induction L with
  | nil => exact absurd m List.not_mem_nil
  | cons a L ih =>
    have rest := fun l m => h l (List.mem_cons_of_mem _ m)
    have ha := h a List.mem_cons_self
    have sum := all L rest
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := ih rest m
      omega

/-- The header's totals of an up to date portfolio are the paid money and the margins of today. -/
theorem totals_up_to_date {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (up : UpToDate c p) :
    (portfolioAt c p).totalLockedMm.toNat = ((positions c p).map (·.lockedMm.toNat)).sum ∧
    (portfolioAt c p).totalMm.toNat = ((positions c p).map (·.cachedMm.toNat)).sum ∧
    (portfolioAt c p).totalMm.toNat = marginNow c p := by
  obtain ⟨locks, margins, -, flat⟩ := (sane.2.1 p is).1
  rw [PortfolioThen.active_sum] at locks margins
  refine ⟨locks, margins, margins.trans ?_⟩
  have zero : ∀ l ∈ positions c p, l.side = SIDE_FLAT → l.cachedMm.toNat = 0 := by
    intro l m f
    obtain ⟨m, used⟩ := List.mem_filter.mp m
    obtain ⟨j, small, rfl⟩ := List.mem_map.mp m
    rw [(flat j (show j < 8 by simpa using small) (.inr f)).2.1]
    rfl
  have settled := up.1
  unfold marginNow sided
  unfold Positions.Settled at settled
  change ((positions c p).map (·.cachedMm.toNat)).sum = _
  generalize positions c p = L at zero settled ⊢
  induction L with
  | nil => rfl
  | cons l L ih =>
    have rest := ih (fun l m => zero l (List.mem_cons_of_mem _ m)) (fun l m => settled l (List.mem_cons_of_mem _ m))
    rw [List.map_cons, List.sum_cons, rest, List.filter_cons]
    by_cases f : l.side = SIDE_FLAT
    · rw [zero l List.mem_cons_self f, ite_eq_right (by simp [f]), Nat.zero_add]
    · rw [ite_eq_left (by simp [f]), List.map_cons, List.sum_cons,
        (settled l List.mem_cons_self f).2.1]

/-- **Cross margin, for the takeover: whoever is up to date and covers his margins with paid money loses no position,**
    whatever gains count. -/
theorem covered_up_to_date_is_not_taken {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex)
    (is : PortfolioOf c pid dex p) (up : UpToDate c p) (covered : marginNow c p ≤ money c p)
    (l : Rec.Leg) (member : l ∈ positions c p) (pp : TradeFill.Purse) (x : TradeFill.Position)
    (free : pp.free = (portfolioAt c p).capital) (locked : pp.locked = (portfolioAt c p).totalLockedMm)
    (allMm : pp.allMm = (portfolioAt c p).totalMm) (lock : x.lock = l.lockedMm) (mm : x.mm = l.cachedMm)
    (gains : UInt64) : (Takeover.allowed pp x gains).eval ≠ .ok true := by
  obtain ⟨locks, margins, now⟩ := totals_up_to_date sane is up
  obtain ⟨part, one, others⟩ :=
    others_locked _ (fun l m => UInt64.le_iff_toNat_le.mp (up.2.1 l m).2) l member
  unfold money at covered
  apply covered_is_not_taken <;> simp only [free, locked, allMm, lock, mm] <;> omega

/-- **The same with unpaid gains:** if paid money and the gains that count cover the margins, a position is taken only
    while its own money is below three fifths of its margin. -/
theorem covered_by_gains_up_to_date {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex)
    (is : PortfolioOf c pid dex p) (up : UpToDate c p) (pp : TradeFill.Purse) (x : TradeFill.Position)
    (free : pp.free = (portfolioAt c p).capital) (locked : pp.locked = (portfolioAt c p).totalLockedMm)
    (allMm : pp.allMm = (portfolioAt c p).totalMm) (gains : UInt64) (covered : marginNow c p ≤ money c p + gains.toNat)
    (taken : (Takeover.allowed pp x gains).eval = .ok true) :
    x.lock.toNat < x.mm.toNat ∧
      ((portfolioAt c p).capital.toNat + x.lock.toNat + x.unpaid.toNat) * 5 < x.mm.toNat * 3 := by
  obtain ⟨-, -, now⟩ := totals_up_to_date sane is up
  unfold money at covered
  rw [← free]
  exact covered_by_gains_leaves_three_fifths pp x gains (by rw [free, locked, allMm]; omega) taken

end Percolator.Core.Proofs.CrossMargin
