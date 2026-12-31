import Percolator.Core.Proofs.CreditSafe
import Percolator.Core.Proofs.TakeoverFill

/-! # Nobody is blocked

For a position that can be taken over, every allowed amount can be taken. -/
namespace Percolator.Core.Proofs.TakeoverRuns

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle (Side)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split split)
open Percolator.Core.Impl.TradeFill (Book Position Purse Tally Order fill fillTaker pick topUp)
open Percolator.Core.Impl.TradeSides Percolator.Core.Impl.TradeBook Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeFill
open Percolator.Core.Proofs.Takeover Percolator.Core.Proofs.TakeoverPiece Percolator.Core.Proofs.TakeoverWorks
open Percolator.Core.Proofs.TakeoverFill
open Percolator.Core.Proofs.TradeReduces (InLimits asTrader Contains bookBoth_works worth_works)

theorem loss_quiet {t : Impl.Settle.Terms} {k : UInt64} {p : Impl.Settle.Pool} {x : Impl.Settle.Trader}
    (q : Quiet t k p x) : lossOf k p x = 0 := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have b1 := p.owed.toNat_lt
  have b2 := x.unpaid.toNat_lt
  unfold lossOf booked accrued
  rcases q.booked with u | e
  · rw [u, z]
    simp only [Int.natCast_zero, Int.zero_mul, Int.zero_ediv]
    omega
  · rw [e]
    simp only [Int.sub_self, Int.mul_zero, Int.zero_ediv]
    omega

/-- Whoever takes nothing off and adds nothing leaves the side as it is. -/
theorem move_nothing {s : Side} (raw : s.units ≤ MAX_RAW) : (move s 0 0 0 0).eval = .ok (s, 0, 0) := by
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
  refine ⟨0, ?_, 0, ?_, s.contracts, ?_, s.units, ?_, (), decide_eq_true raw, rfl⟩
  · rw [Scalar.eval_ite]
    simp only [true_or, decide_true, ↓reduceIte]
    rfl
  · rw [Scalar.eval_ite]
    simp only [decide_true, ↓reduceIte]
    rfl
  · simpa using add_zero_works s.contracts _
  · simpa using add_zero_works s.units _

theorem worth_nothing (s : Side) : (Impl.TradeFill.worth s 0).eval = .ok 0 := by
  obtain ⟨h, e⟩ := worth_works (s := s) (units := 0) (Nat.zero_le _)
  have := worth_ok e
  have z : h = 0 := UInt64.toNat_inj.mp (by
    rw [this, show (0 : UInt64).toNat = 0 from rfl]
    unfold TradeSides.worth
    split
    · rfl
    · rw [Nat.zero_mul, Nat.zero_div])
  rw [e, z]

/-- The initial margin is never below the maintenance margin. -/
theorem margin_order {t : Impl.Settle.Terms} {s : Side} {units a b : UInt64} (h : a ≤ b) :
    marginNat t s units a ≤ marginNat t s units b := by
  rw [UInt64.le_iff_toNat_le] at h
  have mono {x y d : Nat} (hd : 0 < d) (h : x ≤ y) : ceilDiv x d ≤ ceilDiv y d :=
    ceilDiv_le hd hd (Nat.mul_le_mul_right d h)
  have := mono (d := BPS_DEN.toNat) (by decide)
    (Nat.mul_le_mul_left (ceilDiv (contractsNat s units * t.mark.toNat) POS_SCALE.toNat) h)
  unfold marginNat
  dsimp only
  split <;> omega

/-- What the hand-over gives to a taker `y'` who had nothing in this market, and leaves to the other one, `x'`. -/
structure Hands (t : Terms) (s : Side) (x x' y' : Position) (fx fy : UInt64) : Prop where
  small : (y'.mm.toNat ≤ 2 ^ 57 ∧ y'.im.toNat ≤ 2 ^ 57) ∧ x'.mm.toNat ≤ 2 ^ 57 ∧ x'.im.toNat ≤ 2 ^ 57
  im : y'.im.toNat ≤ marginNat t.toTerms s (x.long + x.short) t.imBps
  mm : y'.mm.toNat ≤ y'.im.toNat
  empty : fy.toNat + y'.lock.toNat = 0
  lock : fx.toNat + x'.lock.toNat = x.lock.toNat

theorem hand_over_works {t : Terms} {qty held k : UInt64} {m : Book} {x : Position} (limits : InLimits t m)
    (free : t.feeBps = 0) (one : (x.long = 0) ≠ (x.short = 0)) (part : x.long + x.short ≤ (sideAt m x).units)
    (hx : Quiet t.toTerms (sideAt m x).k m.pool (asTrader x))
    (h1 : (Impl.TradeFill.worth (sideAt m x) (x.long + x.short)).eval = .ok held) (some : 0 < qty) (le : qty ≤ held)
    (money : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + x.lock.toNat < 2 ^ 64)
    (legs : 1 ≤ m.openLegs.toNat ∧ m.openLegs.toNat < 2 ^ 63) :
    ∃ m' y' fy x' fx, (fillTaker (x.long != 0) t ⟨qty, 0⟩ 0 m ⟨0, 0, k, 0, 0, 0, 0⟩
      x).eval = .ok (m', (y', ⟨0, fy, 0, 0, true⟩), (x', ⟨0, fx, 0, 0, false⟩)) ∧
      Hands t (sideAt m x) x x' y' fx fy := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have adds : (qty != 0) = true := bne_iff_ne.mpr fun e => by
    rw [e] at some
    exact absurd some (by decide)
  have quiet (j : UInt64) : Quiet t.toTerms j m.pool (asTrader ⟨0, 0, k, 0, 0, 0, 0⟩) :=
    ⟨.inl rfl, by dsimp only [asTrader]; rw [z]; exact Nat.zero_le _, .inl rfl⟩
  have part' := UInt64.le_iff_toNat_le.mp part
  by_cases l : x.long = 0
  · have sh : x.short ≠ 0 := fun e => one (by rw [l, e])
    have side : sideAt m x = m.short := by unfold sideAt; simp [l]
    have yes : (x.long != 0) = false := by rw [l]; rfl
    rw [side, l, UInt64.zero_add] at h1 part'
    rw [side] at hx ⊢
    have w := worth_ok h1
    have few := move_few limits.short.1 part' w
    have le' := UInt64.le_iff_toNat_le.mp le
    obtain ⟨s', gone, added, h4, hand⟩ := hand_works limits.short.1 limits.short.2.1 part' w some le
    obtain ⟨e1, e2, e3, e4, e5⟩ := split_over some (.inr ⟨rfl, le⟩)
    have no : decide (held = 0) = false := decide_eq_false fun e => by
      rw [e, z] at le'
      have := UInt64.lt_iff_toNat_lt.mp some
      omega
    rw [no] at e1 e2 e3 e4
    simp only [Bool.not_false] at e1 e2 e3 e4
    obtain ⟨p', a, b, dA, dB, h3, -⟩ := bookBoth_works (t := t) (kA := m.short.k) (kB := m.short.k) (p := m.pool)
      (a := asTrader x) (b := asTrader ⟨0, 0, k, 0, 0, 0, 0⟩) limits.bps.2.2
      (by have := hx.owed; dsimp only [asTrader] at this ⊢; rw [z]; omega)
      (by rw [loss_quiet hx, loss_quiet (quiet _)]; dsimp only [asTrader]; rw [z]; omega)
    obtain ⟨-, eb, ea, rfl, rfl⟩ := bookBoth_quiet hx (quiet _) h3
    have gone' := sub_toNat hand.enough
    have units := hand.units
    have fewer := hand.fewer
    have enough := hand.enough
    obtain ⟨m', x', fx, y', fy, m2, m1, ran, px, py, sx, sy⟩ := fill_free (o := ⟨qty, 0⟩) (m := m)
      (a := x) (b := ⟨0, 0, k, 0, 0, 0, 0⟩) free rfl ⟨limits.bps.1, limits.bps.2.1⟩ limits.order limits.minimum
      limits.mark h1 (worth_nothing _) some (by dsimp only; have := limits.short.2.2.1; omega)
      (Nat.le_trans (Nat.mul_le_mul_right _ (by dsimp only; omega)) limits.short.2.2.2)
      e5
      (by rw [pick_eq, pick_eq, ite_eq_left l, ite_eq_left rfl]; exact h3)
      (by rw [e3, e4]; exact move_nothing limits.long.2.1) (by rw [e1, e2]; exact h4) limits.long.2.2
      (by rw [hand.contracts]; exact limits.short.2.2)
      (by simpa [sh, l] using legs.1) legs.2
      (by
        simp only [l, UInt64.zero_add, ne_eq, not_true_eq_false, ↓reduceIte]
        omega)
      (by
        simp only [UInt64.zero_add, UInt64.sub_zero, ne_eq, not_true_eq_false, ↓reduceIte]
        omega)
    rw [e2, e4, adds, bne_self_eq_false] at ran
    have iy := py.im
    have my := py.mm
    rw [margin_side] at iy my
    simp only [UInt64.zero_add, UInt64.sub_zero] at iy my
    have same (bps : UInt64) : marginNat t.toTerms (if (0 : UInt64) ≠ 0 then m'.long else m'.short) added bps =
        marginNat t.toTerms s' added bps := by
      rw [ite_eq_right (by decide), m1]
    rw [same] at iy my
    have ly := py.lock
    have fy' := py.freed
    have fx' := px.freed
    rw [ea] at ly fy'
    rw [eb] at fx'
    dsimp only [asTrader] at ly fy' fx'
    refine ⟨m', y', fy, x', fx, ?_, ⟨sy, sx⟩, ?_, ?_, ?_, fx'⟩
    · simp only [fillTaker_eq, yes, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨_, ran, rfl⟩
    · rw [iy, l, UInt64.zero_add]
      exact taker_margin limits.short.1 part' hand
    · rw [iy, my]
      exact margin_order limits.order
    · rw [z] at fy'
      exact fy'
  · have sh : x.short = 0 := Classical.byContradiction fun e => one (by rw [eq_false l, eq_false e])
    have side : sideAt m x = m.long := by unfold sideAt; simp [l]
    have yes : (x.long != 0) = true := bne_iff_ne.mpr l
    rw [side, sh, UInt64.add_zero] at h1 part'
    rw [side] at hx ⊢
    have w := worth_ok h1
    have few := move_few limits.long.1 part' w
    have le' := UInt64.le_iff_toNat_le.mp le
    obtain ⟨s', gone, added, h4, hand⟩ := hand_works limits.long.1 limits.long.2.1 part' w some le
    obtain ⟨e1, e2, e3, e4, e5⟩ := split_over some (.inl ⟨rfl, le⟩)
    simp only [decide_true, Bool.not_true] at e1 e2 e3 e4
    obtain ⟨p', a, b, dA, dB, h3, -⟩ := bookBoth_works (t := t) (kA := m.short.k) (kB := m.long.k) (p := m.pool)
      (a := asTrader ⟨0, 0, k, 0, 0, 0, 0⟩) (b := asTrader x) limits.bps.2.2
      (by have := hx.owed; dsimp only [asTrader] at this ⊢; rw [z]; omega)
      (by rw [loss_quiet (quiet _), loss_quiet hx]; dsimp only [asTrader]; rw [z]; omega)
    obtain ⟨-, ea, eb, rfl, rfl⟩ := bookBoth_quiet (quiet _) hx h3
    have gone' := sub_toNat hand.enough
    have units := hand.units
    have fewer := hand.fewer
    have enough := hand.enough
    obtain ⟨m', y', fy, x', fx, m1, m2, ran, py, px, sy, sx⟩ := fill_free (o := ⟨qty, 0⟩) (m := m)
      (a := ⟨0, 0, k, 0, 0, 0, 0⟩) (b := x) free rfl ⟨limits.bps.1, limits.bps.2.1⟩ limits.order limits.minimum
      limits.mark (worth_nothing _) h1 some (by dsimp only; have := limits.long.2.2.1; omega)
      (Nat.le_trans (Nat.mul_le_mul_right _ (by dsimp only; omega)) limits.long.2.2.2)
      e5
      (by rw [pick_eq, pick_eq, ite_eq_left rfl, ite_eq_right l]; exact h3)
      (by rw [e1, e2]; exact h4) (by rw [e3, e4]; exact move_nothing limits.short.2.1)
      (by rw [hand.contracts]; exact limits.long.2.2) limits.short.2.2
      (by simpa [sh, l] using legs.1) legs.2
      (by
        simp only [UInt64.zero_add, UInt64.sub_zero, UInt64.add_zero]
        split
        · omega
        · rename_i e
          rw [Classical.not_not.mp e, z]
          exact Nat.zero_le _)
      (by
        simp only [sh, UInt64.add_zero]
        split
        · omega
        · rename_i e
          rw [Classical.not_not.mp e, z]
          exact Nat.zero_le _)
    rw [e2, e4, adds, bne_self_eq_false] at ran
    have iy := py.im
    have my := py.mm
    rw [margin_side] at iy my
    simp only [UInt64.zero_add, UInt64.sub_zero, UInt64.add_zero] at iy my
    have same (bps : UInt64) : marginNat t.toTerms (if added ≠ 0 then m'.long else m'.short) added bps =
        marginNat t.toTerms s' added bps := by
      by_cases c : added = 0
      · simp only [c, marginNat, ↓reduceIte]
      · rw [ite_eq_left c, m1]
    rw [same] at iy my
    have ly := py.lock
    have fy' := py.freed
    have fx' := px.freed
    rw [ea] at ly fy'
    rw [eb] at fx'
    dsimp only [asTrader] at ly fy' fx'
    refine ⟨m', y', fy, x', fx, ?_, ⟨sy, sx⟩, ?_, ?_, ?_, fx'⟩
    · simp only [fillTaker_eq, yes, ↓reduceIte, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨_, ran, rfl⟩
    · rw [iy, sh, UInt64.add_zero]
      exact taker_margin limits.long.1 part' hand
    · rw [iy, my]
      exact margin_order limits.order
    · rw [z] at fy'
      exact fy'

/-! ### The purses -/

/-- A purse after a fill that cost nothing and settled nothing. -/
theorem purse_free {p : Purse} {x y : Position} {freed gets : UInt64} {adds : Bool}
    (fresh : p.sum = ⟨0, 0, 0, 0, false⟩)
    (parts : x.lock.toNat ≤ p.locked.toNat ∧ x.mm.toNat ≤ p.allMm.toNat ∧ x.im.toNat ≤ p.allIm.toNat)
    (sums : p.allMm.toNat ≤ 2 ^ 62 ∧ p.allIm.toNat ≤ 2 ^ 62) (small : y.mm.toNat ≤ 2 ^ 57 ∧ y.im.toNat ≤ 2 ^ 57)
    (money : p.free.toNat + p.locked.toNat + freed.toNat + gets.toNat + y.lock.toNat < 2 ^ 64 + x.lock.toNat) :
    ∃ p1 p2, (p.add x y ⟨0, freed, gets, 0, adds⟩).eval = .ok p1 ∧ p1.settled.eval = .ok p2 ∧
      p2.free.toNat = p.free.toNat + freed.toNat + gets.toNat ∧
      p2.locked.toNat + x.lock.toNat = p.locked.toNat + y.lock.toNat ∧
      p2.allMm.toNat + x.mm.toNat = p.allMm.toNat + y.mm.toNat ∧
      p2.allIm.toNat + x.im.toNat = p.allIm.toNat + y.im.toNat := by
  obtain ⟨c1, c2, c3⟩ := parts
  have z : (0 : UInt64).toNat = 0 := rfl
  have s1 := sub_toNat c1
  have s2 := sub_toNat c2
  have s3 := sub_toNat c3
  have a1 := add_toNat (a := p.locked - x.lock) (b := y.lock) (by omega)
  have a2 := add_toNat (a := p.allMm - x.mm) (b := y.mm) (by omega)
  have a3 := add_toNat (a := p.allIm - x.im) (b := y.im) (by omega)
  have a4 := add_toNat (a := p.free) (b := freed) (by omega)
  have a5 := add_toNat (a := p.free + freed) (b := gets) (by omega)
  have b2 := freed.toNat_lt
  have b3 := gets.toNat_lt
  refine ⟨⟨p.free, p.locked - x.lock + y.lock, p.allMm - x.mm + y.mm, p.allIm - x.im + y.im,
    ⟨0, freed, gets, 0, adds⟩⟩, ⟨p.free + freed + gets, p.locked - x.lock + y.lock, p.allMm - x.mm + y.mm,
    p.allIm - x.im + y.im, ⟨0, freed, gets, 0, adds⟩⟩, ?_, ?_, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega⟩
  · have zero (n : UInt64) (e : UInt64) : (checkedAdd 0 n e).eval = .ok n := by
      have := add_works (a := 0) (b := n) (by have := n.toNat_lt; omega) e
      rwa [UInt64.zero_add] at this
    simp only [Purse.add, fresh, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Bool.false_or]
    exact ⟨_, add_works (by omega) _, _, add_works (by omega) _, _, add_works (by omega) _, _, zero _ _, _, zero _ _,
      _, zero _ _, _, zero _ _, rfl⟩
  · have less (a e : UInt64) : (checkedSub a 0 e).eval = .ok a := by
      have := sub_works (a := a) (b := 0) (by omega) e
      rwa [UInt64.sub_zero] at this
    simp only [Purse.settled, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, less _ _, _, add_works (by omega) _, _, add_works (by omega) _, _, less _ _, rfl⟩

theorem smallest_some {t : Terms} {feeBps smallest : UInt64} {s : Side}
    (h : (smallestPiece t feeBps s).eval = .ok smallest) : 1 ≤ smallest.toNat := by
  simp only [smallestPiece, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨_, -, _, -, _, -, rfl⟩ := h
  split
  · decide
  · rw [greatest_toNat]
    exact Nat.le_max_left _ _

/-- After a fill that books no debt, the credit of any gain can be computed. -/
theorem credit_runs {t : Terms} {o : Order} {slot : UInt64} {buys : Bool} {m m' : Book} {x y x' y' : Position}
    {fx fy gx px gy py : UInt64} {ax ay : Bool}
    (h : (fillTaker buys t o slot m x y).eval = .ok (m', (x', ⟨0, fx, gx, px, ax⟩), (y', ⟨0, fy, gy, py, ay⟩)))
    (money : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + x.lock.toNat + y.lock.toNat < 2 ^ 64) (u : UInt64) :
    ∃ credit, (Impl.Settle.credit t.toTerms m'.pool u).eval = .ok credit := by
  have z : (0 : UInt64).toNat = 0 := rfl
  simp only [fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨m1, a, b⟩, h, rfl, h2, h3⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, book, -⟩ := (fill_ok h).parts
  have none_ : a.2.debt = 0 ∧ b.2.debt = 0 := by
    cases buys <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 h3 <;> subst h2 <;> subst h3 <;> exact ⟨rfl, rfl⟩
  obtain ⟨c, hc, -⟩ := CreditSafe.credit_after book (by
    rw [none_.1, none_.2, z]
    cases buys <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega) u
  exact ⟨c, hc⟩

/-- **Nobody is blocked.** If a position can be taken over (`can`) and is worth at least one contract, then asking for
    an amount that `taken` accepts succeeds, whatever the size of the position. Everything needed is always accepted
    (`taken_all`). The taker `q` has nothing in this market yet, full
    locks elsewhere, and money for the initial margin that the whole position needs now. His credit is not needed. -/
theorem nobody_is_blocked {t : Terms} {feeBps asks gains other k : UInt64} {m : Book} {x : Position} {p q : Purse}
    (limits : InLimits t m) (mark : 0 < t.mark) (rate : feeBps.toNat ≤ 10 ^ 4)
    (one : (x.long = 0) ≠ (x.short = 0)) (part : x.long + x.short ≤ (sideAt m x).units) (hx : UpToDate t m x)
    (px : Contains p x)
    (contract : 0 < TradeSides.worth (sideAt m x).units.toNat (sideAt m x).contracts.toNat (x.long + x.short).toNat)
    (can : (Impl.Takeover.allowed p x gains).eval = .ok true)
    (fair : let s : Side := ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩
      ∀ held smallest need, (Impl.TradeFill.worth s (x.long + x.short)).eval = .ok held →
        (smallestPiece t feeBps s).eval = .ok smallest →
        (needed t feeBps s held (x.mm - x.lock) smallest).eval = .ok need →
        ∃ qty, (taken held asks need smallest).eval = .ok qty)
    (fresh : q.sum = ⟨0, 0, 0, 0, false⟩) (full : q.locked = q.allMm)
    (sums : q.allMm.toNat ≤ q.allIm.toNat ∧ q.allIm.toNat ≤ 2 ^ 62)
    (afford : q.allIm.toNat + x.im.toNat ≤ q.free.toNat + q.locked.toNat)
    (money : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + p.free.toNat + p.locked.toNat + q.free.toNat +
      q.locked.toNat < 2 ^ 64) (legs : 1 ≤ m.openLegs.toNat ∧ m.openLegs.toNat < 2 ^ 63) :
    ∃ r, (takeOver t feeBps asks gains true other m x ⟨0, 0, k, 0, 0, 0, 0⟩ p q).eval = .ok r := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have sides : InLimits t m → (sideAt m x).contracts.toNat ≤ (sideAt m x).units.toNat ∧
      (sideAt m x).units ≤ MAX_RAW ∧ (sideAt m x).contracts.toNat ≤ 10 ^ 13 ∧
      (sideAt m x).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := fun l => by
    unfold sideAt
    split
    · exact l.long
    · exact l.short
  have sides := sides limits
  have side : (⟨0, pick x.long m.long.contracts m.short.contracts, pick x.long m.long.units m.short.units⟩ : Side) =
      ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩ := by
    unfold sideAt
    simp only [pick_eq]
    by_cases c : x.long = 0 <;> simp [c]
  have part' := UInt64.le_iff_toNat_le.mp part
  obtain ⟨held, h2⟩ := worth_works (s := sideAt m x) part'
  have w := worth_ok h2
  have few := move_few sides.1 part' w
  have h2' : (Impl.TradeFill.worth ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩ (x.long + x.short)).eval =
      .ok held := h2
  -- his margin is a small number
  have mmSmall : x.mm.toNat ≤ 2 ^ 57 := by
    obtain ⟨y, g, b, -⟩ := setMargins_works (t := t.toTerms) (s := sideAt m x) (x := ⟨0, x.long + x.short, 0, 0, 0, 0⟩)
      ⟨limits.bps.1, limits.bps.2.1⟩ limits.minimum sides.2.2.1 sides.2.2.2 part'
    rw [hx.mm, ← (setMargins_ok g).2.1]
    exact b
  have short : x.lock.toNat < x.mm.toNat := by
    simp only [Impl.Takeover.allowed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at can
    obtain ⟨_, -, _, -, _, -, can⟩ := can
    rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at can
    exact can.1
  have lack := sub_toNat (Nat.le_of_lt short)
  obtain ⟨smallest, h3⟩ := smallestPiece_works (t := t) (feeBps := feeBps)
    (s := ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩) limits.mark
  obtain ⟨need, h4⟩ := needed_works (t := t) (feeBps := feeBps) (held := held) (short := x.mm - x.lock)
    (smallest := smallest) (s := ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩) limits.mark (by omega)
  obtain ⟨qty, h5⟩ := fair held smallest need h2' h3 h4
  have heldPos : 0 < held := UInt64.lt_iff_toNat_lt.mpr (by rw [z, w]; exact contract)
  have le : need ≤ held := by
    rw [UInt64.le_iff_toNat_le]
    rcases needed_ok h4 with rfl | ⟨_, -, -, -, b⟩ <;> omega
  have needPos : 0 < need := by
    rcases needed_ok h4 with rfl | ⟨_, -, -, b, c⟩
    · exact heldPos
    · have := smallest_some h3
      rw [UInt64.lt_iff_toNat_lt, z]
      omega
  obtain ⟨most, which⟩ := taken_ok h5
  have most : qty.toNat ≤ need.toNat := most ▸ Nat.min_le_right _ _
  have le : qty ≤ held := UInt64.le_iff_toNat_le.mpr (Nat.le_trans most (UInt64.le_iff_toNat_le.mp le))
  have qtyPos : 0 < qty := by
    rcases which with rfl | ⟨b, -⟩
    · exact needPos
    · have := smallest_some h3
      rw [UInt64.lt_iff_toNat_lt, z]
      omega
  -- the fee
  obtain ⟨s', gone, added, h7, hand⟩ := hand_works sides.1 sides.2.1 part' w qtyPos le
  have le' := UInt64.le_iff_toNat_le.mp le
  have hadPos : 0 < (x.long + x.short).toNat := Nat.pos_of_ne_zero fun e => by
    rw [e] at contract
    unfold TradeSides.worth at contract
    split at contract
    · exact absurd contract (by decide)
    · rw [Nat.zero_mul, Nat.zero_div] at contract
      exact absurd contract (by decide)
  obtain ⟨fee, h6⟩ : ∃ fee, (feeFor t feeBps ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩ (x.long + x.short) held
      x.lock qty).eval = .ok fee := by
    have copy := h7
    simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Prod.mk.injEq] at copy
    obtain ⟨_, -, units, g, -, -, -, -, -, -, -, e, -⟩ := copy
    refine feeFor_works rate ?_ hadPos g (by rw [e]; exact hand.enough)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans le' few)) sides.2.2.2
  obtain ⟨-, fits, -⟩ := piece_ok (s := sideAt m x) (UInt64.le_iff_toNat_le.mpr sides.1) part w
    (Nat.le_trans few sides.2.2.1) ⟨UInt64.lt_iff_toNat_lt.mp mark, limits.mark⟩ limits.bps.1 hx.mm short h3 h4 h5 h6 h7
  have paid := sub_toNat fits
  -- the hand-over
  obtain ⟨pl, pm, pi⟩ := px.parts
  obtain ⟨m', y', fy, x', fx, h8, sm, im, mm, empty, lock⟩ := hand_over_works (t := { t with feeBps := 0 }) (k := k)
    (x := { x with lock := x.lock - fee }) ⟨limits.bps, limits.order, limits.minimum, limits.mark, limits.long,
    limits.short⟩ rfl one part ⟨hx.quiet.booked, hx.quiet.owed, hx.quiet.waits⟩ h2 qtyPos le
    (by dsimp only; omega) legs
  dsimp only at lock im
  have im : y'.im.toNat ≤ x.im.toNat := by
    rw [hx.im]
    exact im
  -- both purses
  obtain ⟨p1, p2, a1, a2, -⟩ := purse_free (p := p) (x := x) (y := x') (freed := fx) (gets := 0) (adds := false)
    px.fresh px.parts px.sums sm.2 (by rw [z]; omega)
  obtain ⟨q1, q2, b1, b2, f, l, am, ai⟩ := purse_free (p := q) (x := ⟨0, 0, k, 0, 0, 0, 0⟩) (y := y') (freed := fy)
    (gets := fee) (adds := true) fresh ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ ⟨by omega, sums.2⟩ sm.1
    (by dsimp only; rw [z]; omega)
  dsimp only at l am ai
  rw [z] at l am ai
  have fullNat := congrArg UInt64.toNat full
  have h11 : ∃ credit, (Impl.Settle.credit t.toTerms m'.pool (topUp q2 y').2.unpaid).eval = .ok credit :=
    credit_runs h8 (by dsimp only; rw [z]; omega) _
  obtain ⟨credit, h11⟩ := h11
  have h9 : (canCarry (topUp q2 y').1 (Impl.Settle.plus other credit)).eval = .ok () := by
    have o1 := sub_toNat (a := y'.mm) (b := y'.lock) (by omega)
    have o2 := least_toNat (y'.mm - y'.lock) q2.free
    have o3 := sub_toNat (a := q2.free) (b := Impl.Settle.least (y'.mm - y'.lock) q2.free) (by omega)
    have o4 := add_toNat (a := q2.locked) (b := Impl.Settle.least (y'.mm - y'.lock) q2.free) (by omega)
    refine canCarry_iff.mpr ⟨by dsimp only [topUp]; omega, UInt64.toNat_inj.mp ?_, ?_⟩
    · dsimp only [topUp]
      omega
    · dsimp only [topUp]
      omega
  have h10 := add_works (a := 0) (b := fee) (by rw [z]; have := fee.toNat_lt; omega)
  rw [UInt64.zero_add] at h10
  simp only [takeOver, side, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
  exact ⟨_, (), trivial, true, can, (), rfl, (), by simp, held, h2', (), decide_eq_true heldPos, smallest, h3, need,
    h4, qty,
    h5, fee, h6, _, h8, fee, h10 _, p1, a1, p2, a2, q1, b1, q2, b2, credit, h11, (), h9, rfl⟩

end Percolator.Core.Proofs.TakeoverRuns
