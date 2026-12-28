import Percolator.Core.Proofs.PortfolioClose
import Percolator.Core.Proofs.PortfolioUpToDate

/-! # One position after the other gives the same result

The handler (`Impl/PortfolioWalk.lean`) first adds up the free money and the debts of all positions. Then it does
everything for one position before it goes to the next. `refreshAll` and `closeAll` do one step for all positions before
the next step. Both ways succeed for the same portfolios, with the same result. -/
namespace Percolator.Core.Proofs.Portfolio

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Proofs.Settle

/-- The second walk over the markets. `last` is what is done with a position after its debt was paid. -/
def walk (last : Position → Scalar Position) :
    UInt64 → UInt64 → List Position → Scalar (UInt64 × UInt64 × List Position)
  | free, spare, [] => Scalar.pure (free, spare, [])
  | free, spare, q :: rest => do
    let (free, spare, q) ← settleAndPayOne free spare q
    let q ← last q
    let (free, spare, rest) ← walk last free spare rest
    return (free, spare, q :: rest)

/-- `last`, for one position after the other. -/
def each (last : Position → Scalar Position) : List Position → Scalar (List Position)
  | [] => Scalar.pure []
  | q :: rest => do
    let q ← last q
    let rest ← each last rest
    return q :: rest

/-- What the closing call does with a position after its debt was paid. The refresh does nothing (`Scalar.pure`). -/
def closeIfBroke (q : Position) : Scalar Position := do
  let gone ← mustClose q
  Scalar.ite (gone = true) (closeNow q) (Scalar.pure q)

/-- The two cases of the closing call. -/
theorem last_cases {q q' : Position} (h : (closeIfBroke q).eval = .ok q') :
    (closes q = false ∧ q' = q) ∨ (closes q = true ∧ (closeNow q).eval = .ok q') := by
  simp only [closeIfBroke, Scalar.eval_ok_bind] at h
  obtain ⟨gone, must, h⟩ := h
  rw [closes_of must]
  rw [Scalar.eval_ite] at h
  cases gone
  · exact .inl ⟨rfl, (Except.ok.inj h).symm⟩
  · exact .inr ⟨rfl, h⟩

/-- Which case it is. -/
theorem last_iff {q q' : Position} (hn : q.side.contracts.toNat < 2 ^ 50) (h : (closeIfBroke q).eval = .ok q') :
    closes q = true ↔ q.debt ≠ 0 ∨ Spent q := by
  simp only [closeIfBroke, Scalar.eval_ok_bind] at h
  obtain ⟨_, must, -⟩ := h
  exact closes_iff hn must

theorem closeBroke_each (l : List Position) : closeBroke l = each closeIfBroke l := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [closeBroke, ih]; rfl

theorem each_pure (l : List Position) : (each Scalar.pure l).eval = .ok l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [each, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨q, rfl, l, ih, rfl⟩

/-- The refresh as the handler does it. The first walk keeps only the two sums. -/
def refreshWalk (free : UInt64) (l : List Position) : Scalar (UInt64 × List Position) := do
  let (w, _) ← settleAll ⟨free, 0⟩ l
  Scalar.require (w.debt ≤ w.free ∧ w.debt ≠ most) PErr.insufficientMargin
  let (_, spare, l) ← walk Scalar.pure w.free (excess w.free w.debt) l
  return (spare, l)

/-- Closing the broke and spent positions as the handler does it. -/
def closeWalk (free : UInt64) (l : List Position) : Scalar (UInt64 × List Position) := do
  let (w, _) ← settleAll ⟨free, 0⟩ l
  Scalar.require (w.free ≤ w.debt) PErr.positionHealthy
  let (_, spare, l) ← walk closeIfBroke w.free (excess w.free w.debt) l
  return (spare, l)

/-- What a position becomes does not depend on the sums before it. -/
theorem settleOne_zero {w w' : Purse} {q q' : Position} (h : (settleOne w q).eval = .ok (w', q')) :
    ∃ v, (settleOne ⟨0, 0⟩ q).eval = .ok (v, q') := by
  simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h ⊢
  obtain ⟨⟨p1, x1, d1⟩, h1, x, h2, b, h3, f1, h4, f2, h5, -, rfl⟩ := h
  dsimp only at *
  have e4 := checkedAdd_exact h4
  have e5 := checkedAdd_exact h5
  have z := zero_toNat
  have n4 := add_ok (x := 0) (y := x.cash - least x.cash x.mm) (by have := (x.cash - least x.cash x.mm).toNat_lt; omega)
  have e := (checkedAdd_exact n4).2.2
  exact ⟨_, (p1, x1, d1), h1, x, h2, b, h3, _, n4, _, add_ok (by omega), rfl, rfl⟩

/-- The heart of the matter: walking, against one step for all positions after the other. -/
theorem walk_iff {last : Position → Scalar Position} {l : List Position} :
    ∀ {w w' : Purse} {s u : List Position} {free free' spare spare' : UInt64}, (settleAll w l).eval = .ok (w', s) →
    ((walk last free spare l).eval = .ok (free', spare', u) ↔ ∃ t, (payAll free s).eval = .ok (free', t) ∧
      (fillLocks spare t).1 = spare' ∧ (each last (fillLocks spare t).2).eval = .ok u) := by
  induction l with
  | nil =>
    intro w w' s u free free' spare spare' h
    simp only [settleAll] at h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · intro h
      simp only [walk] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨[], rfl, rfl, rfl⟩
    · rintro ⟨t, h1, h2, h3⟩
      simp only [payAll] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp only [fillLocks, each] at h2 h3
      obtain rfl := Except.ok.inj h3
      subst h2
      rfl
  | cons q l ih =>
    intro w w' s u free free' spare spare' h
    simp only [settleAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨w1, q1⟩, h1, ⟨w2, r1⟩, h2, -, rfl⟩ := h
    obtain ⟨v, h0⟩ := settleOne_zero h1
    dsimp only at h2 ⊢
    simp only [walk, settleAndPayOne, payAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ⟨b, hb, ⟨f, p⟩, hp, rfl⟩, c, hc, ⟨g, m, r⟩, hr, rfl, rfl, rfl⟩
      obtain rfl := Except.ok.inj (h0.symm.trans hb)
      obtain ⟨t, t1, t2, t3⟩ := (ih h2).mp hr
      refine ⟨p :: t, ⟨_, hp, _, t1, rfl, rfl⟩, t2, ?_⟩
      simp only [fillLocks, each, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨_, hc, _, t3, rfl⟩
    · rintro ⟨t, ⟨⟨f, p⟩, hp, ⟨g, r⟩, hr, rfl, rfl⟩, t2, t3⟩
      simp only [fillLocks, each, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at t2 t3
      obtain ⟨c, hc, r', hr', rfl⟩ := t3
      exact ⟨_, ⟨_, h0, _, hp, rfl⟩, c, hc, (g, spare', r'), (ih h2).mpr ⟨r, hr, t2, hr'⟩, rfl, rfl, rfl⟩

theorem fillLocks_zero (l : List Position) : fillLocks 0 l = (0, l) := fillLocks_same (.inl rfl)

/-- **The handler's refresh is the refresh.** -/
theorem refreshWalk_iff {free free' : UInt64} {l r : List Position} :
    (refreshWalk free l).eval = .ok (free', r) ↔ (refreshAll free l).eval = .ok (free', r) := by
  simp only [refreshWalk, refreshAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
  refine exists_congr fun ⟨w, s⟩ => and_congr_right fun h1 => exists_congr fun u => and_congr_right fun h2 => ?_
  have hd := settleAll_debts h1
  have hw := covered h2
  have z := zero_toNat
  dsimp only at *
  have same : ∀ {f t}, (payAll w.free s).eval = .ok (f, t) → excess w.free w.debt = f :=
    fun h => UInt64.toNat_inj.mp (by rw [(payAll_ok h).1, excess_toNat]; omega)
  constructor
  · rintro ⟨⟨f, m, r'⟩, hr, rfl, rfl⟩
    obtain ⟨t, t1, t2, t3⟩ := (walk_iff h1).mp hr
    rw [each_pure] at t3
    refine ⟨(f, t), t1, ?_⟩
    dsimp only at *
    rw [← same t1, ← t2, ← Except.ok.inj t3]
  · rintro ⟨⟨f, t⟩, t1, t2⟩
    dsimp only at t2
    refine ⟨(f, free', r), (walk_iff h1).mpr ⟨t, t1, ?_, ?_⟩, rfl, rfl⟩
    · rw [same t1, t2]
    · rw [each_pure, same t1, t2]

/-- **The handler's closing call is `closeAll`.** -/
theorem closeWalk_iff {free free' : UInt64} {l r : List Position} :
    (closeWalk free l).eval = .ok (free', r) ↔ (closeAll free l).eval = .ok (free', r) := by
  simp only [closeWalk, closeAll, closeBroke_each, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
  refine exists_congr fun ⟨w, s⟩ => and_congr_right fun h1 => exists_congr fun u => and_congr_right fun h2 => ?_
  have hd := settleAll_debts h1
  have hw := UInt64.le_iff_toNat_le.mp (require_ok h2)
  have z := zero_toNat
  dsimp only at *
  have e : excess w.free w.debt = 0 := eq_zero (by rw [excess_toNat]; omega)
  have none : ∀ {f t}, (payAll w.free s).eval = .ok (f, t) → f = 0 :=
    fun h => eq_zero (by rw [(payAll_ok h).1]; omega)
  rw [e]
  constructor
  · rintro ⟨⟨f, m, r'⟩, hr, rfl, rfl⟩
    obtain ⟨t, t1, t2, t3⟩ := (walk_iff h1).mp hr
    rw [fillLocks_zero] at t2 t3
    exact ⟨(f, t), t1, _, t3, (none t1).trans t2, rfl⟩
  · rintro ⟨⟨f, t⟩, t1, r', t3, rfl, rfl⟩
    refine ⟨(f, f, r'), (walk_iff h1).mpr ⟨t, t1, ?_, ?_⟩, rfl, rfl⟩
    · rw [fillLocks_zero]; exact (none t1).symm
    · rw [fillLocks_zero]; exact t3

end Percolator.Core.Proofs.Portfolio
