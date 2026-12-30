import Percolator.LimitBook.Proofs.FillClose
import Percolator.LimitBook.Proofs.FillModel

/-!
# The answers of one request are the promise's `Answers`
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator
open Percolator.LimitBook.Audit

theorem capOf_eq (r : Order) : capOf r = cap r := by
  unfold capOf cap
  by_cases twap : r.kind = TWAP
  · simp only [twap, beq_self_eq_true, ↓reduceIte]
    rfl
  · simp only [twap, beq_eq_false_iff_ne.mpr twap, Bool.false_eq_true, ↓reduceIte]

/-- `filledBy` is the promise's `filled`. -/
theorem filled_eq (s : Orders) (i k : UInt64) (_hi : i < 8) (now price asked : UInt64)
    (kdef : k = if (s i.toNat).link.toUInt64 < 8 then (s i.toNat).link.toUInt64 else i) :
    let f := filledBy now price (s i.toNat) asked (s k.toNat)
      ((s i.toNat).link.toUInt64 < 8 && (s i.toNat).link.toUInt64 != i)
    ∀ n : Nat, (if n = i.toNat then f.self else if f.linked = true ∧ n = k.toNat then f.other else s n) =
      filled now s i.toNat f.qty n := by
  intro f n
  obtain ⟨r, rdef⟩ : ∃ r, s i.toNat = r := ⟨_, rfl⟩
  have fdef : f = filledBy now price r asked (s k.toNat) (decide (r.link.toUInt64 < 8) && r.link.toUInt64 != i) := by
    rw [← rdef]
  clear_value f
  subst fdef
  rw [rdef] at kdef
  generalize fdef : filledBy now price r asked (s k.toNat) (decide (r.link.toUInt64 < 8) && r.link.toUInt64 != i) = f
  have linkNat : r.link.toUInt64.toNat = r.link.toNat := UInt8.toNat_toUInt64 _
  have small : (r.link.toUInt64 < 8) = (r.link.toNat < 8) := by rw [lt_nat, linkNat]; rfl
  have qty : f.qty = if asked ≤ capOf r then asked else capOf r := by rw [← fdef]; rfl
  generalize qdef : (if asked ≤ capOf r then asked else capOf r) = q at qty
  have other_ : r.link.toNat < 8 → r.link.toNat ≠ i.toNat → k = r.link.toUInt64 ∧ k.toNat = r.link.toNat := by
    intro a _
    have : k = r.link.toUInt64 := by rw [kdef, ite_eq_left (small ▸ a)]
    exact ⟨this, this ▸ linkNat⟩
  have sep : (decide (r.link.toUInt64 < 8) && r.link.toUInt64 != i) = true ↔
      r.link.toNat < 8 ∧ r.link.toNat ≠ i.toNat := by
    rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, small, ne_eq, ← UInt64.toNat_inj, linkNat]
  have linked : f.linked = true ↔ r.link.toNat < 8 ∧ r.link.toNat ≠ i.toNat ∧ (s r.link.toNat).active ≠ 0 ∧
      (s r.link.toNat).market = r.market := by
    rw [← fdef]
    change ((decide (r.link.toUInt64 < 8) && r.link.toUInt64 != i) && (s k.toNat).active != 0 &&
      (s k.toNat).market == r.market) = true ↔ _
    rw [Bool.and_eq_true, Bool.and_eq_true, sep, bne_iff_ne, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
      rw [(other_ a b).2] at c d
      exact ⟨a, b, c, d⟩
    · rintro ⟨a, b, c, d⟩
      rw [(other_ a b).2]
      exact ⟨⟨⟨a, b⟩, c⟩, d⟩
  have least : (if q ≤ (s k.toNat).remaining then q else (s k.toNat).remaining) = min q (s k.toNat).remaining := rfl
  have fires : (r.remaining - q != 0 && (r.kind == STOP || r.kind == TAKE || r.kind == TRAILING)) = true ↔
      r.remaining - q ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) := by
    rw [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq,
      or_assoc]
  have flagsSame : (if (r.remaining - q != 0 && (r.kind == STOP || r.kind == TAKE || r.kind == TRAILING)) = true then
        r.flags ||| FIRED else r.flags) =
      (if r.remaining - q ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) then r.flags ||| FIRED
        else r.flags) := by simp only [fires]
  have fillSame : (if (r.kind == TWAP) = true then now else r.lastFill) =
      (if r.kind = TWAP then now else r.lastFill) := by simp only [beq_iff_eq]
  have self_ : f.self = { r with
      active := if r.remaining - q = 0 then 0 else r.active
      flags := if r.remaining - q ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) then
        r.flags ||| FIRED else r.flags
      link := if r.remaining - q = 0 ∨ (f.linked = true ∧
        (s k.toNat).remaining - min q (s k.toNat).remaining = 0) then NONE else r.link
      remaining := r.remaining - q
      lastFill := if r.kind = TWAP then now else r.lastFill } := by
    rw [← flagsSame, ← fillSame]
    subst qdef
    simp only [← fdef, filledBy, ← least, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true]
  have other' : f.other = { s k.toNat with
      active := if (s k.toNat).remaining - min q (s k.toNat).remaining = 0 then 0 else (s k.toNat).active
      link := if (s k.toNat).remaining - min q (s k.toNat).remaining = 0 ∨ r.remaining - q = 0 then NONE
        else (s k.toNat).link
      remaining := (s k.toNat).remaining - min q (s k.toNat).remaining } := by
    subst qdef
    simp only [← fdef, filledBy, ← least, beq_iff_eq, Bool.or_eq_true]
  unfold filled
  dsimp only
  rw [rdef, qty]
  by_cases both : r.link.toNat < 8 ∧ r.link.toNat ≠ i.toNat ∧ (s r.link.toNat).active ≠ 0 ∧
      (s r.link.toNat).market = r.market
  · have yes : f.linked = true := linked.mpr both
    have at_ := (other_ both.1 both.2.1).2
    have kept : ∀ x : Order, Audit.set s i.toNat x r.link.toNat = s r.link.toNat := fun x => ite_eq_right both.2.1
    simp only [kept, both, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    rw [self_, other']
    simp only [yes, true_and, at_]
    by_cases empty : (s r.link.toNat).remaining - min q (s r.link.toNat).remaining = 0
    · simp only [empty, ↓reduceIte, true_or, or_true]
      unfold Audit.set
      by_cases ni : n = i.toNat
      · simp only [ni, ↓reduceIte, ne_eq]
      by_cases nj : n = r.link.toNat
      · simp only [nj, both.2.1, ↓reduceIte, both.2.2.2]
      · simp only [ni, nj, ↓reduceIte]
    · simp only [empty, ↓reduceIte, false_or, or_false]
      unfold Audit.set
      by_cases ni : n = i.toNat
      · simp only [ni, both.2.1.symm, ↓reduceIte, ne_eq]
      by_cases nj : n = r.link.toNat
      · simp only [nj, both.2.1, ↓reduceIte, both.2.2.2]
      · simp only [ni, nj, ↓reduceIte]
  · have no : ¬ f.linked = true := fun c => both (linked.mp c)
    have cond : ¬ (r.link.toNat < 8 ∧ r.link.toNat ≠ i.toNat ∧
        (Audit.set s i.toNat { r with
          remaining := r.remaining - q
          flags := if r.remaining - q ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) then
            r.flags ||| FIRED else r.flags
          active := if r.remaining - q = 0 then 0 else r.active
          link := if r.remaining - q = 0 then NONE else r.link
          lastFill := if r.kind = TWAP then now else r.lastFill } r.link.toNat).active ≠ 0 ∧
        (Audit.set s i.toNat { r with
          remaining := r.remaining - q
          flags := if r.remaining - q ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) then
            r.flags ||| FIRED else r.flags
          active := if r.remaining - q = 0 then 0 else r.active
          link := if r.remaining - q = 0 then NONE else r.link
          lastFill := if r.kind = TWAP then now else r.lastFill } r.link.toNat).market = r.market) := by
      rintro ⟨a, b, c, d⟩
      rw [show ∀ x : Order, Audit.set s i.toNat x r.link.toNat = s r.link.toNat from fun x => ite_eq_right b] at c d
      exact both ⟨a, b, c, d⟩
    rw [ite_eq_right cond, self_]
    simp only [no, Bool.false_eq_true, false_and, or_false, ↓reduceIte]
    unfold Audit.set
    split
    · rfl
    · rfl

/-- Without a live order to give up as much, the filled order does not depend on the other one. -/
theorem self_apart (now price : UInt64) (r t t' : Order) (q : UInt64) (separate : Bool)
    (none : (separate && t.active != 0 && t.market == r.market) = false)
    (none' : (separate && t'.active != 0 && t'.market == r.market) = false) :
    (filledBy now price r q t separate).self = (filledBy now price r q t' separate).self := by
  simp only [filledBy, none, none', Bool.false_and, Bool.or_false]

/-- What the program stores is the promise's `filled` after `shrunk`. -/
theorem filled_shrunk (s : Orders) (i k : UInt64) (hi : i < 8) (now price q held : UInt64)
    (kdef : k = if (s i.toNat).link.toUInt64 < 8 then (s i.toNat).link.toUInt64 else i) :
    let f := filledBy now price (cutTo (s i.toNat) q held) q (cutTo (s k.toNat) q held)
      ((s i.toNat).link.toUInt64 < 8 && (s i.toNat).link.toUInt64 != i)
    ∀ n : Nat, (if n = i.toNat then f.self else if f.linked = true ∧ n = k.toNat then f.other else s n) =
      filled now (shrunk s i.toNat q held) i.toNat f.qty n := by
  intro f n
  have at_i := shrunk_self s i.toNat q held
  obtain ⟨g, gdef⟩ : ∃ g, g = filledBy now price (cutTo (s i.toNat) q held) q (shrunk s i.toNat q held k.toNat)
    ((s i.toNat).link.toUInt64 < 8 && (s i.toNat).link.toUInt64 != i) := ⟨_, rfl⟩
  have eq : (if n = i.toNat then g.self else if g.linked = true ∧ n = k.toNat then g.other
      else shrunk s i.toNat q held n) = filled now (shrunk s i.toNat q held) i.toNat f.qty n := by
    have eq := filled_eq (shrunk s i.toNat q held) i k hi now price q (by rw [at_i]; exact kdef) n
    rw [at_i] at eq
    rw [gdef]
    exact eq
  have linkNat : (s i.toNat).link.toUInt64.toNat = (s i.toNat).link.toNat := UInt8.toNat_toUInt64 _
  have sep : (decide ((s i.toNat).link.toUInt64 < 8) && (s i.toNat).link.toUInt64 != i) = true ↔
      (s i.toNat).link.toNat < 8 ∧ (s i.toNat).link.toNat ≠ i.toNat := by
    rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, lt_nat, linkNat, ne_eq, ← UInt64.toNat_inj, linkNat]
    rfl
  have named : (s i.toNat).link.toNat < 8 → k.toNat = (s i.toNat).link.toNat := fun small => by
    rw [kdef, ite_eq_left (by rw [lt_nat, linkNat]; exact small), linkNat]
  -- slots that `shrunk` leaves alone
  have still : n ≠ i.toNat → ¬(n = (s i.toNat).link.toNat ∧ (s i.toNat).link.toNat < 8 ∧
      (s (s i.toNat).link.toNat).active ≠ 0 ∧ (s (s i.toNat).link.toNat).market = (s i.toNat).market) →
      shrunk s i.toNat q held n = s n := fun ni nj => ite_eq_right (not_or.mpr ⟨ni, nj⟩)
  cases both : ((decide ((s i.toNat).link.toUInt64 < 8) && (s i.toNat).link.toUInt64 != i) &&
      (s k.toNat).active != 0 && (s k.toNat).market == (s i.toNat).market)
  · have apart : (shrunk s i.toNat q held k.toNat).active = (s k.toNat).active ∧
        (shrunk s i.toNat q held k.toNat).market = (s k.toNat).market := by
      rcases shrunk_cases s i.toNat q held k.toNat with is | is <;> rw [is] <;> exact ⟨rfl, rfl⟩
    have none' : ((decide ((s i.toNat).link.toUInt64 < 8) && (s i.toNat).link.toUInt64 != i) &&
        (shrunk s i.toNat q held k.toNat).active != 0 &&
        (shrunk s i.toNat q held k.toNat).market == (s i.toNat).market) = false := by
      rw [apart.1, apart.2]; exact both
    by_cases ni : n = i.toNat
    · rw [ite_eq_left ni] at eq ⊢
      have same : f.self = g.self := by
        rw [gdef]
        exact self_apart now price _ (cutTo (s k.toNat) q held) (shrunk s i.toNat q held k.toNat) q _ both none'
      exact same.trans eq
    · have off : ¬(f.linked = true ∧ n = k.toNat) := fun c => absurd (both.symm.trans c.1) Bool.false_ne_true
      have off' : ¬(g.linked = true ∧ n = k.toNat) := fun c => by
        have yes := c.1
        rw [gdef] at yes
        exact absurd (none'.symm.trans yes) Bool.false_ne_true
      rw [ite_eq_right ni, ite_eq_right off'] at eq
      rw [ite_eq_right ni, ite_eq_right off, ← eq]
      refine (still ni fun ⟨is, small, live, market⟩ => ?_).symm
      have at_ := named small
      rw [← at_] at live market
      rw [sep.mpr ⟨small, is ▸ ni⟩, bne_iff_ne.mpr live, beq_iff_eq.mpr market] at both
      cases both
  · have all := both
    rw [Bool.and_eq_true, Bool.and_eq_true, sep, bne_iff_ne, beq_iff_eq] at all
    obtain ⟨⟨⟨small, ne⟩, live⟩, market⟩ := all
    have at_ := named small
    have at_k : shrunk s i.toNat q held k.toNat = cutTo (s k.toNat) q held :=
      ite_eq_left (.inr ⟨at_, small, at_ ▸ live, at_ ▸ market⟩)
    have same : g = f := by
      rw [gdef]
      exact congrArg (fun t => filledBy now price (cutTo (s i.toNat) q held) q t
        ((s i.toNat).link.toUInt64 < 8 && (s i.toNat).link.toUInt64 != i)) at_k
    rw [same] at eq
    refine Eq.trans ?_ eq
    by_cases ni : n = i.toNat
    · rw [ite_eq_left ni, ite_eq_left ni]
    · rw [ite_eq_right ni, ite_eq_right ni]
      by_cases nk : n = k.toNat
      · have on : f.linked = true ∧ n = k.toNat := ⟨both, nk⟩
        rw [ite_eq_left on, ite_eq_left on]
      · have off : ¬(f.linked = true ∧ n = k.toNat) := fun c => nk c.2
        rw [ite_eq_right off, ite_eq_right off]
        exact (still ni fun c => nk (c.1.trans at_.symm)).symm

end Percolator.LimitBook
