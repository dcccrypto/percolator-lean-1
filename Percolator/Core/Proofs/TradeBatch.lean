import Percolator.Core.Proofs.TradePurse

/-! # A trade over several markets (Op 23)

`batch` books and trades one fill per market, adds everything to the purses of the taker and the LP, and settles and
checks both once at the end. `batch_iff` takes it apart: each fill works by itself, in its own market, and the purses
get the sums. So the order of the fills does not matter (`order_free`): the same trades work, every market and position
gets the same numbers, and both traders end with the same money and margins. One thing may differ: if the free money is
not enough to fill up all locks, which of them stay short. -/
namespace Percolator.Core.Proofs.TradeBatch

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Proofs.TradePurse
open Percolator.Core.Proofs.TradeFill (Filled fill_ok fillTaker_eq)

/-- A fill before it happens, in its own market. The taker has the position `x` there, the LP `y`. -/
structure Offer where
  (terms : Terms) (order : Order) (slot : UInt64) (book : Book) (buys : Bool) (x y : Position)

/-- The same fill afterwards. -/
structure Result where
  (book : Book) (x y : Position) (taker lp : Tally)

def Offer.run (f : Offer) : Scalar Result := do
  let (m, (x, n), (y, k)) ← fillTaker f.buys f.terms f.order f.slot f.book f.x f.y
  return ⟨m, x, y, n, k⟩

/-- All fills, one after the other. Both purses add them up. -/
def fills (p q : Purse) : List Offer → Scalar (List (Offer × Result) × Purse × Purse)
  | [] => return ([], p, q)
  | f :: l => do
    let r ← f.run
    let p ← p.add f.x r.x r.taker
    let q ← q.add f.y r.y r.lp
    let (rs, p, q) ← fills p q l
    return ((f, r) :: rs, p, q)

/-- The whole trade: the fills, and both purses with the traded positions. -/
def batch (youngTaker youngLp : Bool) (p q : Purse) (l : List Offer) :
    Scalar (List (Offer × Result) × (Purse × List Position) × (Purse × List Position)) := do
  let (rs, p, q) ← fills p q l
  let p ← p.settled
  let q ← q.settled
  let x := topAll p (rs.map (·.2.x))
  let y := topAll q (rs.map (·.2.y))
  x.1.check youngTaker
  y.1.check youngLp
  return (rs, x, y)

/-- What the fills mean for the taker, and for the LP. -/
def takers (rs : List (Offer × Result)) : List Fill := rs.map fun r => ⟨r.1.x, r.2.x, r.2.taker⟩
def lps (rs : List (Offer × Result)) : List Fill := rs.map fun r => ⟨r.1.y, r.2.y, r.2.lp⟩

/-- **Every fill works by itself, and the purses only add up.** -/
theorem fills_iff {l : List Offer} {p q p' q' : Purse} {rs : List (Offer × Result)} :
    (fills p q l).eval = .ok (rs, p', q') ↔ rs.map (·.1) = l ∧ (∀ r ∈ rs, r.1.run.eval = .ok r.2) ∧
      (addAll p (takers rs)).eval = .ok p' ∧ (addAll q (lps rs)).eval = .ok q' := by
  induction l generalizing p q rs with
  | nil =>
    simp only [fills, Scalar.eval_ok_pure, Prod.mk.injEq, List.map_eq_nil_iff]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, fun r h => absurd h List.not_mem_nil, rfl, rfl⟩
    · rintro ⟨rfl, -, h1, h2⟩
      simp only [takers, lps, List.map_nil, addAll, Scalar.eval_ok_pure] at h1 h2
      exact ⟨rfl, h1, h2⟩
  | cons f l ih =>
    simp only [fills, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
    constructor
    · rintro ⟨r, h1, p1, h2, q1, h3, ⟨rs1, p2, q2⟩, h4, rfl, rfl, rfl⟩
      obtain ⟨e, all, h5, h6⟩ := ih.mp h4
      refine ⟨by rw [List.map_cons, e], ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1
        · exact all x hx
      · exact Scalar.eval_ok_bind.mpr ⟨p1, h2, h5⟩
      · exact Scalar.eval_ok_bind.mpr ⟨q1, h3, h6⟩
    · rintro ⟨e, all, h5, h6⟩
      obtain ⟨⟨f, r⟩, rs1, rfl, rfl, e'⟩ := List.map_eq_cons_iff.mp e
      obtain ⟨p1, h2, h5⟩ := Scalar.eval_ok_bind.mp h5
      obtain ⟨q1, h3, h6⟩ := Scalar.eval_ok_bind.mp h6
      exact ⟨r, all _ List.mem_cons_self, p1, h2, q1, h3, (rs1, p', q'),
        ih.mpr ⟨e', fun x hx => all x (List.mem_cons_of_mem _ hx), h5, h6⟩, rfl, rfl, rfl⟩

/-- **The whole trade, taken apart.** -/
theorem batch_iff {yT yL : Bool} {p q : Purse} {l : List Offer} {rs : List (Offer × Result)}
    {x y : Purse × List Position} : (batch yT yL p q l).eval = .ok (rs, x, y) ↔
      rs.map (·.1) = l ∧ (∀ r ∈ rs, r.1.run.eval = .ok r.2) ∧
      (∃ p1 p2, (addAll p (takers rs)).eval = .ok p1 ∧ p1.settled.eval = .ok p2 ∧
        topAll p2 (rs.map (·.2.x)) = x ∧ (x.1.check yT).eval = .ok ()) ∧
      ∃ q1 q2, (addAll q (lps rs)).eval = .ok q1 ∧ q1.settled.eval = .ok q2 ∧
        topAll q2 (rs.map (·.2.y)) = y ∧ (y.1.check yL).eval = .ok () := by
  simp only [batch, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rs, p1, q1⟩, h1, p2, h2, q2, h3, _, h4, _, h5, rfl, rfl, rfl⟩
    obtain ⟨e, all, h6, h7⟩ := fills_iff.mp h1
    exact ⟨e, all, ⟨p1, p2, h6, h2, rfl, h4⟩, q1, q2, h7, h3, rfl, h5⟩
  · rintro ⟨e, all, ⟨p1, p2, h6, h2, rfl, h4⟩, q1, q2, h7, h3, rfl, h5⟩
    exact ⟨(rs, p1, q1), fills_iff.mpr ⟨e, all, h6, h7⟩, p2, h2, q2, h3, (), h4, (), h5, rfl, rfl, rfl⟩

/-- The numbers of a trader fit in 64 bits. It is meant to follow from `Sane`, `VaultCovers` and `Placed`,
    because his money is in one vault. That is not proved yet. -/
structure Fits (p : Purse) (l : List Fill) : Prop where
  within : Within p l
  short : ∀ x ∈ l, x.new.lock ≤ x.new.mm
  money : p.free.toNat + p.locked.toNat + total l (·.tally.freed) + total l (·.tally.gets) + total l (·.new.lock) <
    2 ^ 64 + total l (·.old.lock)

/-- What happens to one purse after the fills does not depend on their order. -/
theorem purse_free {p p1 p2 : Purse} {l l' : List Fill} {young : Bool} (same : l.Perm l') (w : Fits p l)
    (start : p.sum = ⟨0, 0, 0, 0, false⟩) (h1 : (addAll p l).eval = .ok p1) (h2 : p1.settled.eval = .ok p2)
    (h3 : ((topAll p2 (l.map (·.new))).1.check young).eval = .ok ()) :
    (addAll p l').eval = .ok p1 ∧ (topAll p2 (l'.map (·.new))).1 = (topAll p2 (l.map (·.new))).1 ∧
      ((topAll p2 (l'.map (·.new))).1.check young).eval = .ok () := by
  have s := (addAll_iff w.within).mp h1
  obtain ⟨-, -, -, e, money⟩ := settled_iff.mp h2
  have locked : p2.locked = p1.locked := by rw [e]
  have k1 := s.free
  have k2 := s.locked
  have k3 := s.freed
  have k4 := s.gets
  have k5 := w.money
  have k6 := w.within.lock
  rw [start] at k3 k4
  have z : (0 : UInt64).toNat = 0 := rfl
  have fits : p2.free.toNat + p2.locked.toNat < 2 ^ 64 := by
    rw [locked]
    rw [k1] at money
    simp only [z] at k3 k4
    omega
  have a := topAll_ok (p := p2) (l := l.map (·.new)) (by simpa using w.short) fits
  have b := topAll_ok (p := p2) (l := l'.map (·.new)) (by simpa [← same.mem_iff] using w.short) fits
  have lack : missing (l'.map (·.new)) = missing (l.map (·.new)) := (((same.map _).map _).sum_nat).symm
  obtain ⟨a1, a2, a3, -, -⟩ := a
  obtain ⟨b1, b2, b3, -, -⟩ := b
  have eq : (topAll p2 (l'.map (·.new))).1 = (topAll p2 (l.map (·.new))).1 := by
    rw [lack] at b2
    have e1 : (topAll p2 (l'.map (·.new))).1.free = (topAll p2 (l.map (·.new))).1.free :=
      UInt64.toNat_inj.mp (by omega)
    have e2 : (topAll p2 (l'.map (·.new))).1.locked = (topAll p2 (l.map (·.new))).1.locked :=
      UInt64.toNat_inj.mp (by omega)
    rw [a1, b1, e1, e2]
  exact ⟨(TradePurse.order_free same w.within).mp h1, eq, by rw [eq]; exact h3⟩

theorem perm_lift {α β : Type} {f : α → β} {l l' : List β} (h : l.Perm l') :
    ∀ {rs : List α}, rs.map f = l → ∃ rs', rs.Perm rs' ∧ rs'.map f = l' := by
  induction h with
  | nil => exact fun e => ⟨_, .refl _, e⟩
  | cons x _ ih =>
    intro rs e
    obtain ⟨r, rs, rfl, rfl, e1⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨rs', h, e2⟩ := ih e1
    exact ⟨r :: rs', h.cons r, by rw [List.map_cons, e2]⟩
  | swap x y l =>
    intro rs e
    obtain ⟨r, _, rfl, rfl, e1⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨r', rs, rfl, rfl, e2⟩ := List.map_eq_cons_iff.mp e1
    exact ⟨r' :: r :: rs, .swap .., by rw [List.map_cons, List.map_cons, e2]⟩
  | trans _ _ ih1 ih2 =>
    intro rs e
    obtain ⟨rs1, h1, e1⟩ := ih1 e
    obtain ⟨rs2, h2, e2⟩ := ih2 e1
    exact ⟨rs2, h1.trans h2, e2⟩

/-- **The order of the fills does not matter.** If the trade works in one order, it works in every order. Each fill then
    has the same result (`rs'` is a reordering of `rs`), and both traders end with the same free money, locked money and
    margins. -/
theorem order_free {yT yL : Bool} {p q : Purse} {l l' : List Offer} {rs : List (Offer × Result)}
    {x y : Purse × List Position} (same : l.Perm l') (h : (batch yT yL p q l).eval = .ok (rs, x, y))
    (fitT : Fits p (takers rs)) (fitL : Fits q (lps rs))
    (startT : p.sum = ⟨0, 0, 0, 0, false⟩) (startL : q.sum = ⟨0, 0, 0, 0, false⟩) :
    ∃ rs' x' y', (batch yT yL p q l').eval = .ok (rs', x', y') ∧ rs.Perm rs' ∧ x'.1 = x.1 ∧ y'.1 = y.1 := by
  obtain ⟨e, all, ⟨p1, p2, h1, h2, rfl, h3⟩, q1, q2, h4, h5, rfl, h6⟩ := batch_iff.mp h
  obtain ⟨rs', perm, e'⟩ := perm_lift same e
  have mapT (rs : List (Offer × Result)) : rs.map (·.2.x) = (takers rs).map (·.new) := by
    simp only [takers, List.map_map]
    rfl
  have mapL (rs : List (Offer × Result)) : rs.map (·.2.y) = (lps rs).map (·.new) := by
    simp only [lps, List.map_map]
    rfl
  rw [mapT] at h3
  rw [mapL] at h6
  obtain ⟨a1, a2, a3⟩ := purse_free (perm.map _) fitT startT h1 h2 h3
  obtain ⟨b1, b2, b3⟩ := purse_free (perm.map _) fitL startL h4 h5 h6
  refine ⟨rs', _, _, batch_iff.mpr ⟨e', fun r hr => all r (perm.mem_iff.mpr hr), ⟨p1, p2, a1, h2, rfl, ?_⟩, q1, q2,
    b1, h5, rfl, ?_⟩, perm, ?_, ?_⟩
  · rw [mapT]
    exact a3
  · rw [mapL]
    exact b3
  · rw [mapT, mapT]
    exact a2
  · rw [mapL, mapL]
    exact b2

/-- What one fill of the list did: the taker is the buyer or the seller. -/
theorem run_ok {f : Offer} {r : Result} (h : f.run.eval = .ok r) :
    if f.buys then Filled f.terms f.order f.slot f.book r.book f.x f.y r.x r.y r.taker r.lp
    else Filled f.terms f.order f.slot f.book r.book f.y f.x r.y r.x r.lp r.taker := by
  simp only [Offer.run, fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨_, ⟨⟨m, a, b⟩, h, rfl⟩, rfl⟩ := h
  cases e : f.buys <;> simp only [e, ite_true, ite_false, Bool.false_eq_true] at h ⊢ <;> exact fill_ok h

end Percolator.Core.Proofs.TradeBatch
