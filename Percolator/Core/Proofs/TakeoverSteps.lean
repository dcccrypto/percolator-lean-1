import Percolator.Core.Proofs.TakeoverPiece

/-! # An accepted takeover, step by step

`takeOver` succeeded exactly if each of its steps did. The other proofs start from `Steps` and never unfold `takeOver`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverSteps

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (Side plus)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeFill (Book Position Purse Tally fillTaker topUp pick)
open Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.TakeoverPiece (sideAt)

/-- What `takeOver` is called with. `x` and `p` belong to the loser, `y` and `q` to the taker. -/
structure Input where
  (t : Terms) (feeBps asks gains : UInt64) (young : Bool) (other : UInt64) (m : Book) (x y : Position) (p q : Purse)

structure Output where
  (m : Book) (x : Position) (p : Purse) (y : Position) (q : Purse)

/-- The numbers on the way: contracts held, the smallest piece, what is needed, what is taken, the fee. `x`, `y` are the
    positions after the hand-over, before the locks are filled up; `tx`, `ty` what the hand-over does to the money. -/
structure Between where
  (held smallest need qty fee gets credit : UInt64) (x y : Position) (tx ty : Tally) (p1 p2 q1 q2 : Purse)

namespace Input
variable (i : Input)
def run : Scalar (Book × (Position × Purse) × (Position × Purse)) :=
  takeOver i.t i.feeBps i.asks i.gains i.young i.other i.m i.x i.y i.p i.q
/-- The loser's side of the market, as the amounts are computed from it. -/
def side : Side := ⟨0, (sideAt i.m i.x).contracts, (sideAt i.m i.x).units⟩
end Input

structure Steps (i : Input) (o : Output) (b : Between) : Prop where
  young : i.young = true
  allowed : (allowed i.p i.x i.gains).eval = .ok true
  sameSide : (i.x.long = 0 ∨ i.y.short = 0) ∧ (i.x.short = 0 ∨ i.y.long = 0)
  held : (Impl.TradeFill.worth i.side (i.x.long + i.x.short)).eval = .ok b.held ∧ 0 < b.held
  smallest : (smallestPiece i.t i.feeBps i.side).eval = .ok b.smallest
  need : (needed i.t i.feeBps i.side b.held (i.x.mm - i.x.lock) b.smallest).eval = .ok b.need
  qty : (taken i.asks b.need b.smallest).eval = .ok b.qty
  fee : (feeFor i.t i.feeBps i.side (i.x.long + i.x.short) b.held i.x.lock b.qty).eval = .ok b.fee
  /-- The hand-over at the mark, free, after the fee has left the lock. -/
  fill : (fillTaker (i.x.long != 0) { i.t with feeBps := 0 } ⟨b.qty, 0⟩ 0 i.m i.y
    { i.x with lock := i.x.lock - b.fee }).eval = .ok (o.m, (b.y, b.ty), (b.x, b.tx))
  gets : (checkedAdd b.ty.gets b.fee).eval = .ok b.gets
  loser : (i.p.add i.x b.x b.tx).eval = .ok b.p1 ∧ b.p1.settled.eval = .ok b.p2 ∧ (o.p, o.x) = topUp b.p2 b.x
  taker : (i.q.add i.y b.y { b.ty with gets := b.gets }).eval = .ok b.q1 ∧ b.q1.settled.eval = .ok b.q2 ∧
    (o.q, o.y) = topUp b.q2 b.y
  credit : (Impl.Settle.credit i.t.toTerms o.m.pool o.y.unpaid).eval = .ok b.credit
  carries : (canCarry o.q (plus i.other b.credit)).eval = .ok ()

theorem side_eq (m : Book) (x : Position) :
    (⟨0, pick x.long m.long.contracts m.short.contracts, pick x.long m.long.units m.short.units⟩ : Side) =
      ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩ := by
  unfold sideAt
  simp only [Percolator.Core.Proofs.TradeFill.pick_eq]
  by_cases c : x.long = 0 <;> simp [c]

theorem steps_iff {i : Input} {o : Output} :
    i.run.eval = .ok (o.m, (o.x, o.p), (o.y, o.q)) ↔ ∃ b, Steps i o b := by
  constructor
  · intro h
    simp only [Input.run, takeOver, side_eq, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
    obtain ⟨_, young, may, h1, _, isAllowed, _, same, held, h2, _, some, smallest, h3, need, h4, qty, h5, fee, h6,
      ⟨m1, ⟨y1, ty⟩, x1, tx⟩, h7, gets, h8, p1, h9, p2, h10, q1, h11, q2, h12, credit, h13, _, h14, h⟩ := h
    simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨rfl, ⟨ex, ep⟩, ey, eq⟩ := h
    subst isAllowed
    refine ⟨⟨held, smallest, need, qty, fee, gets, credit, x1, y1, tx, ty, p1, p2, q1, q2⟩, young, h1, ?_,
      ⟨h2, of_decide_eq_true some⟩, h3, h4, h5, h6, h7, h8, ⟨h9, h10, Prod.ext ep.symm ex.symm⟩,
      ⟨h11, h12, Prod.ext eq.symm ey.symm⟩, ?_, ?_⟩
    · simpa using same
    · rw [← ey]
      exact h13
    · rw [← eq]
      exact h14
  · rintro ⟨b, s⟩
    obtain ⟨l1, l2, l3⟩ := s.loser
    obtain ⟨t1, t2, t3⟩ := s.taker
    have ep := congrArg Prod.fst l3
    have ex := congrArg Prod.snd l3
    have eq := congrArg Prod.fst t3
    have ey := congrArg Prod.snd t3
    dsimp only at ep ex eq ey
    have c := s.credit
    have k := s.carries
    rw [ey] at c
    rw [eq] at k
    simp only [Input.run, takeOver, side_eq, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
    exact ⟨(), s.young, true, s.allowed, (), rfl, (), by simpa using s.sameSide, b.held, s.held.1, (),
      decide_eq_true s.held.2, b.smallest, s.smallest, b.need, s.need, b.qty, s.qty, b.fee, s.fee, _, s.fill, b.gets,
      s.gets, b.p1, l1, b.p2, l2, b.q1, t1, b.q2, t2, b.credit, c, (), k, by rw [ex, ep, ey, eq]⟩

end Percolator.Core.Proofs.TakeoverSteps
