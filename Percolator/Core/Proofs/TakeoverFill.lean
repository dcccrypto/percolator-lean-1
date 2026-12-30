import Percolator.Core.Proofs.TakeoverWorks

/-! # Nobody is blocked: the hand-over at the mark -/
namespace Percolator.Core.Proofs.TakeoverFill

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle (Side shareOfValue greatest excess)
open Percolator.Core.Impl.TradeStep (Terms movePremium)
open Percolator.Core.Impl.TradeMoney (Split split pay)
open Percolator.Core.Impl.TradeFill (Book Position Tally Order fill pick place)
open Percolator.Core.Impl.TradeSides Percolator.Core.Impl.TradeBook
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeFill
open Percolator.Core.Proofs.TradeReduces (place_works InLimits asTrader)

theorem add_zero_works (x e : UInt64) : (checkedAdd x 0 e).eval = .ok x := by
  have := add_works (a := x) (b := 0) (by have := x.toNat_lt; have : (0 : UInt64).toNat = 0 := rfl; omega) e
  rwa [UInt64.add_zero] at this

/-- The fee never refuses. -/
theorem feeFor_works {t : Terms} {feeBps had held lock qty units : UInt64} {s : Side} (rate : feeBps.toNat ≤ 10 ^ 4)
    (value : qty.toNat * t.mark.toNat ≤ 10 ^ 23) (pos : 0 < had.toNat)
    (h : (Scalar.ite (qty = held) (Scalar.pure had) (mulDivCeil qty s.units s.contracts)).eval = .ok units)
    (le : units.toNat ≤ had.toNat) : ∃ fee, (Impl.Takeover.feeFor t feeBps s had held lock qty).eval = .ok fee := by
  have e6 : POS_SCALE.toNat = 10 ^ 6 := rfl
  obtain ⟨v, h1⟩ := floor_works (a := qty) (b := t.mark) (d := POS_SCALE) (by decide) (by rw [e6]; omega)
  have ev := (mulDivFloor_exact h1).2.2.1
  rw [e6] at ev
  have small : v.toNat * feeBps.toNat ≤ 10 ^ 17 * 10 ^ 4 := Nat.mul_le_mul (by omega) rate
  have lt : v.toNat * feeBps.toNat / 10000 < 2 ^ 64 := by omega
  have h2 := (bpsFloor_eval_ok_iff v feeBps _).mpr ⟨lt, rfl, ofNat_toNat lt⟩
  obtain ⟨share, h4⟩ := floor_works (a := lock) (b := units) pos (Nat.lt_of_le_of_lt
    (Nat.div_le_of_le_mul (by rw [Nat.mul_comm had.toNat]; exact Nat.mul_le_mul_left _ le)) lock.toNat_lt)
  simp only [Impl.Takeover.feeFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, v, h1, _, h2, units, h, share, h4, rfl⟩

/-- A share of nothing is nothing. -/
theorem free_share {mark n : UInt64} (value : n.toNat * mark.toNat ≤ 10 ^ 23) :
    (shareOfValue mark n 0).eval = .ok 0 := by
  obtain ⟨w, h1⟩ := ceil_works (a := n) (b := mark) (d := POS_SCALE) (by decide) (by
    rw [show POS_SCALE.toNat = 1000000 from rfl]
    simp only [Proofs.Settle.ceilDiv_eq]
    omega)
  simp only [shareOfValue, Scalar.eval_ok_bind]
  refine ⟨w, h1, (mulDivCeil_eval_ok_iff ..).mpr ⟨by decide, ?_, ?_, ?_⟩⟩ <;>
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero] <;> decide

/-- At the mark and without a fee nobody pays anything, and the premium average stays. -/
theorem pay_free {t : Terms} {s : Split} {qty contracts fees premium : UInt64} (free : t.feeBps = 0)
    (whole : ∀ buyer, (s.charged buyer).toNat * t.mark.toNat ≤ 10 ^ 23) :
    (pay t s qty t.mark contracts fees premium).eval = .ok ⟨0, 0, 0, 0, fees, premium⟩ := by
  have none_ : excess t.mark t.mark + excess t.mark t.mark = 0 := by
    unfold excess
    simp
  have h1 : (mulDivCeil qty 0 POS_SCALE).eval = .ok 0 := by
    refine (mulDivCeil_eval_ok_iff ..).mpr ⟨by decide, ?_, ?_, ?_⟩ <;>
      rw [show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero] <;> decide
  simp only [pay, none_, free, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  refine ⟨0, h1, 0, free_share (whole true), 0, free_share (whole false), 0, ?_, 0, ?_, 0, add_zero_works _ _, fees,
    add_zero_works _ _, ?_⟩
  · simpa using add_zero_works 0 _
  · simpa using add_zero_works 0 _
  · simp [movePremium, free]

/-- A fill at the mark, without a fee, in which nobody opens. Every part works if booking and both sides do. -/
theorem fill_free {t : Terms} {o : Order} {slot : UInt64} {m : Book} {a b : Position} (free : t.feeBps = 0)
    (price : o.price = 0)
    (bps : t.mmBps.toNat ≤ 10000 ∧ t.imBps.toNat ≤ 10000) (order : t.mmBps ≤ t.imBps)
    (minimum : t.minMargin.toNat ≤ 10 ^ 17) (mark : t.mark.toNat ≤ 10 ^ 12)
    {heldShort heldLong : UInt64} (h1 : (Impl.TradeFill.worth m.short a.short).eval = .ok heldShort)
    (h2 : (Impl.TradeFill.worth m.long b.long).eval = .ok heldLong) (some : 0 < o.qty) (few : o.qty.toNat ≤ 10 ^ 13)
    (value : o.qty.toNat * t.mark.toNat ≤ 10 ^ 23)
    (opens : (split o.qty heldShort heldLong).opens = 0)
    {pool : Impl.Settle.Pool} {x y : Impl.Settle.Trader} {dA dB : UInt64}
    (h3 : (bookBoth t.toTerms (pick a.long m.long.k m.short.k) (pick b.long m.long.k m.short.k) m.pool (asTrader a)
      (asTrader b)).eval = .ok (pool, x, y, dA, dB))
    {long short : Side} {sold bought covered shorted : UInt64}
    (h4 : (move m.long b.long heldLong ((split o.qty heldShort heldLong).takenOff false)
      ((split o.qty heldShort heldLong).charged true)).eval = .ok (long, sold, bought))
    (h5 : (move m.short a.short heldShort ((split o.qty heldShort heldLong).takenOff true)
      ((split o.qty heldShort heldLong).charged false)).eval = .ok (short, covered, shorted))
    (sL : long.contracts.toNat ≤ 10 ^ 13 ∧ long.contracts.toNat * t.mark.toNat ≤ 10 ^ 23)
    (sS : short.contracts.toNat ≤ 10 ^ 13 ∧ short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23)
    (legs : ((if a.long + a.short = 0 then (0 : UInt64) else 1) + if b.long + b.short = 0 then 0 else 1).toNat ≤
      m.openLegs.toNat) (room : m.openLegs.toNat < 2 ^ 63)
    (uA : (a.long + bought + (a.short - covered)).toNat ≤
      (if a.long + bought ≠ 0 then long else short).units.toNat)
    (uB : (b.long - sold + (b.short + shorted)).toNat ≤
      (if b.long - sold ≠ 0 then long else short).units.toNat) :
    ∃ m' a' fa b' fb, m'.long = long ∧ m'.short = short ∧ (fill t o slot m a b).eval = .ok (m',
        (a', ⟨dA, fa, 0, 0, (split o.qty heldShort heldLong).charged true != 0⟩),
        (b', ⟨dB, fb, 0, 0, (split o.qty heldShort heldLong).charged false != 0⟩)) ∧
      Placed t m' a.lock x.cash x.unpaid (a.long + bought) (a.short - covered) a' fa ∧
      Placed t m' b.lock y.cash y.unpaid (b.long - sold) (b.short + shorted) b' fb ∧
      (a'.mm.toNat ≤ 2 ^ 57 ∧ a'.im.toNat ≤ 2 ^ 57) ∧ b'.mm.toNat ≤ 2 ^ 57 ∧ b'.im.toNat ≤ 2 ^ 57 := by
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  have z : (0 : UInt64).toNat = 0 := rfl
  have atMark : pick o.price o.price t.mark = t.mark := by rw [pick_eq, ite_eq_left price]
  have small (buyer : Bool) : ((split o.qty heldShort heldLong).charged buyer).toNat * t.mark.toNat ≤ 10 ^ 23 := by
    obtain ⟨-, -, w⟩ := TradeMoney.split_ok o.qty heldShort heldLong
    have : ((split o.qty heldShort heldLong).charged buyer).toNat ≤ o.qty.toNat := by
      unfold Split.charged
      rw [opens, UInt64.zero_add]
      split <;> omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ this) value
  have gC := greatest_toNat long.contracts short.contracts
  obtain ⟨v, h6⟩ := ceil_works (a := greatest long.contracts short.contracts) (b := t.mark) (d := POS_SCALE)
    (by decide) (by
      have : max long.contracts.toNat short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
        rcases Nat.le_total long.contracts.toNat short.contracts.toNat with h | h
        · rw [Nat.max_eq_right h]
          exact sS.2
        · rw [Nat.max_eq_left h]
          exact sL.2
      rw [gC, e6]
      simp only [Proofs.Settle.ceilDiv_eq]
      omega)
  have h7 := pay_free (qty := o.qty) (contracts := greatest long.contracts short.contracts) (fees := m.fees)
    (premium := Proofs.TradeFill.start t slot m (split o.qty heldShort heldLong).opens
      (greatest long.contracts short.contracts)) free small
  have two (u v : UInt64) : ((if u = 0 then (0 : UInt64) else 1) + if v = 0 then 0 else 1).toNat ≤ 2 := by
    split <;> split <;> decide
  have h8 := sub_works legs
  have e8 := sub_toNat legs
  have h9 := add_works (a := m.openLegs - ((if a.long + a.short = 0 then (0 : UInt64) else 1) +
      if b.long + b.short = 0 then 0 else 1)) (b := (if a.long + bought + (a.short - covered) = 0 then 0 else 1) +
      if b.long - sold + (b.short + shorted) = 0 then 0 else 1) (by
    have := two (a.long + bought + (a.short - covered)) (b.long - sold + (b.short + shorted))
    omega)
  generalize hN : m.openLegs - ((if a.long + a.short = 0 then (0 : UInt64) else 1) +
      if b.long + b.short = 0 then 0 else 1) + ((if a.long + bought + (a.short - covered) = 0 then 0 else 1) +
      if b.long - sold + (b.short + shorted) = 0 then 0 else 1) = openCount at h9
  have side (l s : UInt64) :
      let q := sideOf
        ⟨long, short, pool, openCount, m.fees, m.premium, m.premiumSlot, m.fundingOwed⟩ l s
      q.contracts.toNat ≤ 10 ^ 13 ∧ q.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 ∧
      q.units = (if l ≠ 0 then long else short).units := by
    unfold sideOf
    simp only [pick_eq]
    by_cases c : l = 0
    · simp only [c, ne_eq, not_true_eq_false, ↓reduceIte]
      exact ⟨sS.1, sS.2, trivial⟩
    · simp only [c, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨sL.1, sL.2, trivial⟩
  obtain ⟨a', fa, h10, pA, mA, iA⟩ := place_works (t := t) (m :=
      ⟨long, short, pool, openCount, m.fees, m.premium, m.premiumSlot, m.fundingOwed⟩)
    (lock := a.lock) (money := x.cash) (unpaid := x.unpaid) (long := a.long + bought) (short := a.short - covered)
    bps minimum ⟨(side _ _).1, (side _ _).2.1, by rw [(side _ _).2.2]; exact uA⟩
  obtain ⟨b', fb, h11, pB, mB, iB⟩ := place_works (t := t) (m :=
      ⟨long, short, pool, openCount, m.fees, m.premium, m.premiumSlot, m.fundingOwed⟩)
    (lock := b.lock) (money := y.cash) (unpaid := y.unpaid) (long := b.long - sold) (short := b.short + shorted)
    bps minimum ⟨(side _ _).1, (side _ _).2.1, by rw [(side _ _).2.2]; exact uB⟩
  obtain ⟨maxGap, h12⟩ : ∃ g, (bpsFloor t.mark (t.imBps - t.mmBps)).eval = .ok g := by
    refine floor_works (by decide) ?_
    rw [UInt64.le_iff_toNat_le] at order
    have := sub_toNat order
    have := Nat.mul_le_mul mark (show (t.imBps - t.mmBps).toNat ≤ 10000 by omega)
    rw [scale, show BPS_DEN.toNat = 10000 from rfl]
    omega
  have near : (decide ((split o.qty heldShort heldLong).closes = o.qty) ||
      !decide (maxGap < excess t.mark t.mark + excess t.mark t.mark)) = true := by
    rw [Bool.or_eq_true]
    right
    rw [Bool.not_eq_true', decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
    unfold excess
    simp
  -- nobody pays, so nobody needs initial margin for the price
  have unpaid (c : UInt64) (far : Bool) : (c != 0 || (far && decide ((0 : UInt64) < 0))) = (c != 0) := by simp
  refine ⟨⟨long, short, pool, openCount, m.fees, m.premium, m.premiumSlot, m.fundingOwed⟩, a', fa, b', fb, rfl, rfl,
      ?_, pA, pB, ⟨mA, iA⟩, mB, iB⟩
  -- without a fee the premium's three words stay
  have stays : (if (split o.qty heldShort heldLong).over + (split o.qty heldShort heldLong).opens != 0 &&
      t.feeBps != 0 then (1 : UInt64) else 0) = 0 := by
    rw [free, bne_self_eq_false (a := (0 : UInt64)), Bool.and_false]
    rfl
  simp only [fill, near_eq, dear_eq, atMark, Scalar.eval_ok_bind, Scalar.eval_ok_require]
  exact ⟨heldShort, h1, heldLong, h2, (), decide_eq_true some, maxGap, h12, (), near,
    (), by rw [decide_eq_true opens]; rfl, _, h3, _, h4, _, h5, v, h6, (), by rw [decide_eq_true opens]; rfl, _, h7,
    _, h8 _, _, h9 _, _, h10, _, h11, by dsimp only; rw [unpaid, unpaid, stays]; rfl⟩

end Percolator.Core.Proofs.TakeoverFill
