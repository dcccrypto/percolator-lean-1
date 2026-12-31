import Percolator.Core.Impl.PortfolioWalk
import Percolator.Core.Proofs.PortfolioWalk

/-! # What the two calls write is what the pure steps compute

`payOrClose` hands on single numbers, because the compiler cannot hand on a whole `Position`. Here they are put
together again: one pass of the walk over a position is one turn of `Portfolio.walk`, and for the refresh `walk` is
`refreshAll` (`refreshWalk_iff`). -/
namespace Percolator.Core.Proofs.PortfolioWritten

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.PassedWalk
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Impl.PortfolioWalk

/-- The position with its market, and whether it may be closed in this slot. -/
def whole (m : Seen) (slot : UInt64) : Position :=
  { m.p with rest := { m.p.rest with
      mayClose := m.status == STATUS_WINDDOWN ||
        (m.status == STATUS_ACTIVE && young m.p.terms.mark slot m.last m.maxAge) } }

/-- The numbers written are those of the position `q` afterwards. `closed` says whether it was closed. -/
structure Writes (s : State) (m : Seen) (l : Place) (free : UInt64) (closed : Bool) (q : Position)
    (w : Written) : Prop where
  state : w.free = free ∧ w.slot = s.d ∧ w.debt = s.b
  pool : q.pool = ⟨w.cash, w.crossMarginBuffer, w.owed, w.lent⟩
  side : w.ownContracts = q.side.contracts ∧ w.ownUnits = q.side.units ∧ w.side = l.side
  rest : w.otherContracts = q.rest.contracts ∧ w.bankruptcyBuffer = q.rest.bankruptcyBuffer ∧
    w.openPositions = q.rest.openPositions
  trader : w.entryK = q.trader.entryK ∧ w.unpaid = q.trader.unpaid ∧ w.mm = q.trader.mm ∧ w.im = q.trader.im ∧
    w.lock = q.trader.cash
  /-- The status changes only if the position is closed. -/
  status : w.word0 = if closed then setByte m.word0 4 (if q.terms.active then STATUS_ACTIVE else STATUS_WINDDOWN)
    else m.word0
  /-- A wind-down that starts here is dated with this slot. -/
  since : w.since = if closed && m.status == STATUS_ACTIVE && !q.terms.active then s.d else m.since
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

/-! ### What a call does with a position after its debt was paid -/

/-- It sees the walk's words, the market, the record and the position. The `Bool` says whether it closed. -/
abbrev Last := State → Seen → Place → Position → Scalar (Position × Bool)

/-- The refresh does nothing more. -/
def lastPay : Last := fun _ _ _ q => Scalar.pure (q, false)

/-- The closing call closes a position with an unpaid debt, and one with a thin lock: what is left of the lock goes to
    the bankruptcy buffer. A position without a debt stays if its market would end. -/
def lastClose : Last := fun s m l q => do
  let thinLock ← spent s.d m l q
  Scalar.ite (q.debt == 0 && !thinLock) (Scalar.pure (q, false)) (do
    let bankruptcyBuffer ← checkedAdd q.rest.bankruptcyBuffer q.trader.cash
    let c ← close { q with rest := { q.rest with bankruptcyBuffer } }
    Scalar.ite (q.debt == 0 && !c.terms.active) (Scalar.pure (q, false)) (Scalar.pure (c, true)))

/-- Nothing is left to hand out when nothing was handed in. -/
theorem spare_zero {free f p : UInt64} {q q' : Position} (h : (settleAndPayOne free 0 q).eval = .ok (f, p, q')) :
    p = 0 := by
  simp only [settleAndPayOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, -, rfl, -⟩ := h
  refine UInt64.toNat_inj.mp ?_
  rw [UInt64.toNat_sub_of_le] <;> simp [least]

theorem spent_rest (now : UInt64) (m : Seen) (l : Place) (q : Position) (r : Rest) :
    spent now m l { q with rest := r } = spent now m l q := rfl

/-- **Second pass of the closing call**: one position. -/
theorem payOrClose_ok {s : State} {m : Seen} {l : Place} {w : Written} (h : (payOrClose s m l).eval = .ok w) :
    ∃ free spare q q' shut, (settleAndPayOne s.a 0 (whole m s.d)).eval = .ok (free, spare, q) ∧
      (lastClose s m l q).eval = .ok (q', shut) ∧ Writes s m l free shut q' w ∧ spare = 0 ∧
      w.spare = (if shut then s.c + 1 else s.c) := by
  simp only [payOrClose, Scalar.eval_ok_bind] at h
  obtain ⟨⟨free, spare, q⟩, h1, thinLock, isThin, h⟩ := h
  obtain ⟨h2, -⟩ := settle_whole (slot := s.d) h1
  dsimp only at h
  refine ⟨free, spare, { q with rest := { q.rest with mayClose := (whole m s.d).rest.mayClose } }, ?_⟩
  unfold lastClose
  simp only [Scalar.eval_ok_bind, spent_rest]
  have zero := spare_zero h1
  -- the position stays
  have stays (w : Written) (is : w = paid s m l free s.c q) : Writes s m l free false
      { q with rest := { q.rest with mayClose := (whole m s.d).rest.mayClose } } w := by
    subst is
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  rw [Scalar.eval_ite] at h
  by_cases keep : (q.debt == 0 && !thinLock) = true
  · rw [ite_eq_left keep] at h
    refine ⟨_, false, h2, ⟨thinLock, isThin, ?_⟩, stays w (Except.ok.inj h).symm, zero,
      (Except.ok.inj h) ▸ rfl⟩
    rw [Scalar.eval_ite, ite_eq_left keep]
    rfl
  · rw [ite_eq_right keep] at h
    simp only [Scalar.eval_ok_bind] at h
    obtain ⟨bankruptcyBuffer, added, c, closes, h⟩ := h
    rw [Scalar.eval_ite] at h
    by_cases ends : (q.debt == 0 && !c.terms.active) = true
    · rw [ite_eq_left ends] at h
      refine ⟨_, false, h2, ⟨thinLock, isThin, ?_⟩, stays w (Except.ok.inj h).symm, zero,
        (Except.ok.inj h) ▸ rfl⟩
      rw [Scalar.eval_ite, ite_eq_right keep]
      simp only [Scalar.eval_ok_bind]
      refine ⟨bankruptcyBuffer, added, c, closes, ?_⟩
      rw [Scalar.eval_ite, ite_eq_left ends]
      rfl
    · rw [ite_eq_right ends] at h
      obtain rfl := Except.ok.inj h
      refine ⟨c, true, h2, ⟨thinLock, isThin, ?_⟩, ?_, zero, rfl⟩
      · rw [Scalar.eval_ite, ite_eq_right keep]
        simp only [Scalar.eval_ok_bind]
        refine ⟨bankruptcyBuffer, added, c, closes, ?_⟩
        rw [Scalar.eval_ite, ite_eq_right ends]
        rfl
      · have empty : c.trader = ⟨0, 0, 0, 0, 0, 0⟩ := by
          have h3 := closes
          simp only [close, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h3
          obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h3
          rfl
        refine ⟨⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, rfl, rfl, rfl⟩
        rw [empty]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Second pass of the refresh**: the same, and nothing is closed. -/
theorem pay_ok {s : State} {m : Seen} {l : Place} {w : Written} (h : (pay s m l).eval = .ok w) :
    ∃ free spare q, (settleAndPayOne s.a s.c (whole m s.d)).eval = .ok (free, spare, q) ∧
      Writes s m l free false q w ∧ w.spare = spare := by
  simp only [pay, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨free, spare, q⟩, h1, rfl⟩ := h
  exact ⟨free, spare, _, (settle_whole h1).1, ⟨⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

end Percolator.Core.Proofs.PortfolioWritten
