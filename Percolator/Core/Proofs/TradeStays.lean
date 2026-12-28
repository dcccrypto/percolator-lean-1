import Percolator.Core.Proofs.TradeTops
import Percolator.Core.Proofs.TradeSentence11

/-!
# After a trade the locks are filled (5), and a market that was not cut is not cut (7)

Both from `TradeDone.Done`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result batch batch_iff)
open Percolator.Core.Proofs.TradePurse (topAll)
open Percolator.Core.Proofs.TradeFill (fillTaker_eq)

/-- Without free money nothing is filled up. -/
theorem none_left : ∀ {l : List Position} {p : Purse}, p.free = 0 → (topAll p l).1.free = 0
  | [], _, zero => zero
  | x :: l, p, nothing => none_left (l := l) (by
      change p.free - _ = 0
      have least := Settle.least_toNat (x.mm - x.lock) p.free
      have zero : p.free.toNat = 0 := by
        rw [nothing]
        rfl
      have least_zero : Impl.Settle.least (x.mm - x.lock) p.free = 0 := UInt64.toNat_inj.mp (by
        rw [least, zero, Nat.min_zero]
        rfl)
      rw [least_zero, nothing]
      rfl)

/-- Filled up means: each lock is full, or no free money is left. -/
theorem filled_up : ∀ {l : List Position} {p : Purse}, (∀ x ∈ l, x.lock ≤ x.mm) → ∀ y ∈ (topAll p l).2,
    y.lock ≤ y.mm ∧ ((topAll p l).1.free = 0 ∨ y.lock = y.mm)
  | [], _, _, _, mem => absurd mem List.not_mem_nil
  | x :: l, p, short, y, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · have le := UInt64.le_iff_toNat_le.mp (short x List.mem_cons_self)
      have s := Settle.sub_toNat le
      have m := Settle.least_toNat (x.mm - x.lock) p.free
      have b := x.mm.toNat_lt
      have t := Settle.add_toNat (a := x.lock) (b := Impl.Settle.least (x.mm - x.lock) p.free) (by omega)
      refine ⟨UInt64.le_iff_toNat_le.mpr (by
        change (x.lock + _).toNat ≤ x.mm.toNat
        omega), ?_⟩
      by_cases enough : x.mm.toNat - x.lock.toNat ≤ p.free.toNat
      · exact .inr (UInt64.toNat_inj.mp (by
          change (x.lock + _).toNat = x.mm.toNat
          omega))
      · refine .inl (none_left (l := l) ?_)
        change p.free - _ = 0
        have all : Impl.Settle.least (x.mm - x.lock) p.free = p.free := UInt64.toNat_inj.mp (by omega)
        rw [all, UInt64.sub_self]
    · exact filled_up (fun z hz => short z (List.mem_cons_of_mem _ hz)) y mem

/-- **The locks after a trade**: in each traded market the lock is at most the maintenance margin, and it is full, or
no free money is left. So the margin that a trade frees is free money. -/
theorem locks_filled {d : Deal} {matcher : List Pubkey} (done : Done d matcher) : ∀ p ∈ [d.a, d.b],
    ∀ l ∈ positions d.after p, l.market ∈ d.fills.map (·.market) →
      l.lockedMm ≤ l.cachedMm ∧ ((portfolioAt d.after p).capital = 0 ∨ l.lockedMm = l.cachedMm) := by
  obtain ⟨rs, a, b, run, written⟩ := done.calculation
  obtain ⟨offers, each, ⟨p1, p2, -, -, top1, -⟩, q1, q2, -, -, top2, -⟩ := batch_iff.mp run
  have len : rs.length = d.fills.length := by simpa using congrArg List.length offers
  have short : ∀ r ∈ rs, r.2.x.lock ≤ r.2.x.mm ∧ r.2.y.lock ≤ r.2.y.mm := by
    intro r hr
    have ran := each r hr
    unfold Offer.run at ran
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, fillTaker_eq] at ran
    obtain ⟨_, ⟨⟨m, u, v⟩, h, e1⟩, e2⟩ := ran
    obtain ⟨-, -, -, -, -, l1, l2⟩ :=
      (Proofs.TradeEffects.fill_settled h).choose_spec.choose_spec.choose_spec
    subst e1
    rw [← e2]
    dsimp only
    split
    · exact ⟨l1, l2⟩
    · exact ⟨l2, l1⟩
  have of (p : Pubkey) (purse : Purse) (xs : List Position) (w : Purse × List Position)
      (top : topAll purse xs = w) (n : xs.length = d.fills.length) (all : ∀ x ∈ xs, x.lock ≤ x.mm)
      (t : Trader d p w.1 w.2) : ∀ l ∈ positions d.after p, l.market ∈ d.fills.map (·.market) →
      l.lockedMm ≤ l.cachedMm ∧ ((portfolioAt d.after p).capital = 0 ∨ l.lockedMm = l.cachedMm) := by
    intro l mem traded
    obtain ⟨f, hf, at_⟩ := List.mem_map.mp traded
    obtain ⟨i, small, is⟩ := List.mem_iff_getElem.mp hf
    have n' : w.2.length = d.fills.length := by rw [← top, TradeTops.topAll_length, n]
    have pair : (f, w.2[i]'(by omega)) ∈ d.fills.zip w.2 :=
      List.mem_iff_getElem.mpr ⟨i, by
        rw [List.length_zip]
        omega, by rw [List.getElem_zip, is]⟩
    have stored := t.traded _ pair
    have here : l ∈ legsIn d.after p f.market := List.mem_filter.mpr ⟨mem, decide_eq_true at_.symm⟩
    unfold Stored at stored
    split at stored
    · rw [stored] at here
      exact absurd here List.not_mem_nil
    · obtain ⟨l', one, holds⟩ := stored
      rw [one, List.mem_singleton] at here
      subst here
      obtain ⟨-, -, -, mm, -, lock⟩ := holds.numbers
      have full := filled_up (p := purse) all (w.2[i]'(by omega)) (by
        rw [top]
        exact List.getElem_mem _)
      rw [top] at full
      rw [t.header, mm, lock]
      exact full
  intro p mine
  rcases List.mem_cons.mp mine with rfl | mine
  · exact of _ _ _ a top1 (by rw [List.length_map, len]) (fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact (short r hr).1) written.first
  · obtain rfl := List.mem_singleton.mp mine
    exact of _ _ _ b top2 (by rw [List.length_map, len]) (fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact (short r hr).2) written.second

/-- **A trade cuts nobody**: in a market that no liquidation has cut, a unit is still a contract afterwards. -/
theorem stays_uncut {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    ∀ f ∈ d.fills, f.Uncut d.before → f.Uncut d.after := by
  intro f mem whole_
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  obtain ⟨⟨r1, a1, t1, d1, long⟩, r2, a2, t2, d2, short⟩ :=
    Proofs.TradeEffects.sides_moved fd.run (sound done sane mem)
  have after : f.m d.after = marketWith (f.m d.before) m' := fd.market
  unfold Fill.Uncut
  rw [after]
  exact ⟨(long.uncut whole_.1).1, (short.uncut whole_.2).1⟩

/-- Who has no contracts and no unpaid gain in an uncut market has a free place there. -/
theorem place_free {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (real : PortfolioOf c pid dex p)
    (uncut : (marketAt c k).oiLong = (marketAt c k).rawBasisLong ∧
      (marketAt c k).oiShort = (marketAt c k).rawBasisShort)
    (none : position c p k = 0) (paid : unpaid c p k = 0) : legsIn c p k = [] := by
  rcases Proofs.TradeDone.one_record (k := k) sane real with empty | ⟨l, one, mem, at_⟩
  · exact empty
  · exfalso
    obtain ⟨-, -, some, side, flat, -⟩ := (sane.2.1 p real).2.2.2 l mem
    unfold unpaid at paid
    unfold position at none
    rw [one] at paid none
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at paid none
    have all : contracts l (marketAt c k) = l.rawBasis.toNat := by
      unfold contracts sideUnits sideContracts
      rw [uncut.1, uncut.2]
      exact ite_eq_left (UInt64.le_iff_toNat_le.mpr (Nat.le_refl _))
    have zero : l.rawBasis = 0 → False := fun h => by
      rcases some with s | gain
      · exact s (flat.mpr h)
      · have := UInt64.lt_iff_toNat_lt.mp gain
        rw [UInt64.toNat_zero] at this
        omega
    have more : l.rawBasis.toNat ≠ 0 := fun h => zero (UInt64.toNat_inj.mp h)
    rw [all] at none
    have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
    rcases side with h | h | h
    · exact zero (flat.mp h)
    · rw [ite_eq_left h] at none
      omega
    · rw [h, ite_eq_right ne, ite_eq_left rfl] at none
      omega

end Percolator.Core.Proofs.TradeDone
