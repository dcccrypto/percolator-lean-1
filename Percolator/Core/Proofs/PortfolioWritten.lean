import Percolator.Core.Impl.PortfolioWalk
import Percolator.Core.Proofs.PortfolioWalk

/-! # What the two calls write is what the pure steps compute

`payOrClose` hands on single numbers, because the compiler cannot hand on a whole `Position`. Here they are put
together again: one pass of the walk over a position is one turn of `Portfolio.walk`, and `walk` is `refreshAll` and
`closeAll` (`refreshWalk_iff`, `closeWalk_iff`). -/
namespace Percolator.Core.Proofs.PortfolioWritten

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.PassedWalk
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Impl.PortfolioWalk

/-- The position with its market, and whether it may be closed in this slot. -/
def whole (m : Seen) (slot : UInt64) : Position :=
  { m.p with rest := { m.p.rest with
      mayClose := m.status == STATUS_WINDDOWN ||
        (m.status == STATUS_ACTIVE && young m.p.terms.mark slot m.last m.maxAge) } }

/-- The numbers written are those of the position `q` afterwards. `closed` says whether it was closed. -/
structure Writes (s : State) (m : Seen) (l : Place) (free spare : UInt64) (closed : Bool) (q : Position)
    (w : Written) : Prop where
  state : w.free = free ∧ w.spare = spare ∧ w.slot = s.d ∧ w.debt = s.b
  pool : q.pool = ⟨w.cash, w.insurance, w.owed, w.lent⟩
  side : w.ownContracts = q.side.contracts ∧ w.ownUnits = q.side.units ∧ w.side = l.side
  rest : w.otherContracts = q.rest.contracts ∧ w.buffer = q.rest.buffer ∧
    w.openPositions = q.rest.openPositions
  trader : w.entryK = q.trader.entryK ∧ w.unpaid = q.trader.unpaid ∧ w.mm = q.trader.mm ∧ w.im = q.trader.im ∧
    w.lock = q.trader.cash
  /-- The status changes only if the position is closed. -/
  status : w.word0 = if closed then setByte m.word0 4 (if q.terms.active then STATUS_ACTIVE else STATUS_WINDDOWN)
    else m.word0
  /-- The place is free again if the position was closed, or if nothing is left of it. -/
  gone : w.gone = (closed || (l.side == SIDE_FLAT && l.units == 0 && q.trader.unpaid == 0 && q.trader.cash == 0))

/-- Settling and paying does not look at `mayClose`. -/
theorem settle_whole {free spare f p : UInt64} {m : Seen} {slot : UInt64} {q : Position} :
    (settleAndPayOne free spare m.p).eval = .ok (f, p, q) →
    (settleAndPayOne free spare (whole m slot)).eval =
      .ok (f, p, { q with rest := { q.rest with mayClose := (whole m slot).rest.mayClose } }) ∧ q.rest = m.p.rest := by
  simp only [settleAndPayOne, settleOne, payOne, whole, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
  rintro ⟨_, ⟨a, h1, b, h2, c, h3, d, h4, e, h5, rfl⟩, _, ⟨g, h6, rfl⟩, rfl, rfl, rfl⟩
  exact ⟨⟨_, ⟨a, h1, b, h2, c, h3, d, h4, e, h5, rfl⟩, _, ⟨g, h6, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

/-- **First pass**: `add` adds up as `settleAll` does. -/
theorem add_ok {s s' : State} {m : Seen} {l : Place} (h : (Impl.PortfolioWalk.add s m l).eval = .ok s') :
    s'.c = s.c ∧ s'.d = s.d ∧ ∃ q, (settleOne ⟨s.a, s.b⟩ (whole m s.d)).eval = .ok (⟨s'.a, s'.b⟩, q) := by
  simp only [Impl.PortfolioWalk.add, settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨_, ⟨a, h1, b, h2, c, h3, d, h4, e, h5, rfl⟩, rfl⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  simp only [settleOne, whole, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, a, h1, b, h2, c, h3, d, h4, e, h5, rfl⟩

/-- **Second pass of the closing call**: one turn of `Portfolio.walk`. -/
theorem payOrClose_ok {s : State} {m : Seen} {l : Place} {w : Written} (h : (payOrClose s m l).eval = .ok w) :
    ∃ free spare q q', (settleAndPayOne s.a s.c (whole m s.d)).eval = .ok (free, spare, q) ∧
      (Portfolio.closeIfBroke q).eval = .ok q' ∧
      Writes s m l free spare (Portfolio.closes q) q' w := by
  simp only [payOrClose, Scalar.eval_ok_bind] at h
  obtain ⟨⟨free, spare, q⟩, h1, gone, must, h⟩ := h
  obtain ⟨h2, -⟩ := settle_whole (slot := s.d) h1
  dsimp only at must h
  change (mustClose { q with rest := { q.rest with mayClose := (whole m s.d).rest.mayClose } }).eval = .ok gone at must
  refine ⟨free, spare, { q with rest := { q.rest with mayClose := (whole m s.d).rest.mayClose } }, ?_⟩
  rw [Portfolio.closes_of must]
  simp only [Portfolio.closeIfBroke, Scalar.eval_ok_bind]
  cases gone
  · simp only [Scalar.eval_ite, Bool.false_eq_true, decide_false, ↓reduceIte] at h
    obtain rfl := Except.ok.inj h
    refine ⟨_, h2, ⟨false, must, by simp only [Scalar.eval_ite, Bool.false_eq_true, decide_false, ↓reduceIte]; rfl⟩, ?_⟩
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · simp only [Scalar.eval_ite, decide_true, ↓reduceIte, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨g, h3, c, h4, rfl⟩ := h
    refine ⟨c, h2, ⟨true, must, ?_⟩, ?_⟩
    · simp only [Scalar.eval_ite, decide_true, ↓reduceIte, Portfolio.closeNow, Scalar.eval_ok_bind]
      exact ⟨g, h3, h4⟩
    · have empty : c.trader = ⟨0, 0, 0, 0, 0, 0⟩ := by
        simp only [close, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h4
        obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h4
        rfl
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, rfl, rfl⟩
      rw [empty]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Second pass of the refresh**: the same, and nothing is closed. -/
theorem pay_ok {s : State} {m : Seen} {l : Place} {w : Written} (h : (pay s m l).eval = .ok w) :
    ∃ free spare q, (settleAndPayOne s.a s.c (whole m s.d)).eval = .ok (free, spare, q) ∧
      Writes s m l free spare false q w := by
  simp only [pay, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨free, spare, q⟩, h1, rfl⟩ := h
  exact ⟨free, spare, _, (settle_whole h1).1, ⟨rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

end Percolator.Core.Proofs.PortfolioWritten
