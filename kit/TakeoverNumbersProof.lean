import Percolator.Core.Audit.TakeoverNumbers
import Percolator.Core.Proofs.TakeoverCalls

/-! # What is needed, in numbers: proved -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverInNumbers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TakeoverText
open Percolator.Core.Impl.Settle (Side most excess greatest)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.Takeover (enoughFor smallestPiece contractsFor rounding)
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TakeoverHelps
open Percolator.Core.Proofs.TradeDone (termsOf bookOf positionOf read)
open Percolator.Core.Proofs.TakeoverDone

theorem same_up (a d : Nat) : Percolator.Core.Impl.ceilDiv a d = divUp a d := rfl

theorem enough_is {t : Terms} {feeBps short n : UInt64} {s : Side} (mark : 0 < t.mark.toNat)
    (more : feeBps.toNat < t.mmBps.toNat) (h : (enoughFor t feeBps s short).eval = .ok n) :
    n.toNat = contractsThatBring t.mark.toNat (t.mmBps.toNat - feeBps.toNat)
      (short.toNat + roundingNat t.mark.toNat (decide (s.contracts < s.units))) := by
  simp only [enoughFor, contractsFor, Scalar.eval_ok_bind] at h
  obtain ⟨money, h1, value, h2, h3⟩ := h
  have e := (checkedAdd_exact h1).2.2
  rw [rounding_eq] at e
  have gap := excess_toNat t.mmBps feeBps
  have v := shareUp_ok (by omega) h2
  have w := shareUp_ok mark h3
  rw [gap, e, same_up] at v
  rw [v, same_up] at w
  exact w

theorem smallest_is {t : Terms} {feeBps n : UInt64} {s : Side} (mark : 0 < t.mark.toNat)
    (more : feeBps.toNat < t.mmBps.toNat) (h : (smallestPiece t feeBps s).eval = .ok n) :
    n.toNat = max 1 (max (contractsThatBring t.mark.toNat t.mmBps.toNat t.minMargin.toNat)
      (contractsThatBring t.mark.toNat (t.mmBps.toNat - feeBps.toNat)
        (roundingNat t.mark.toNat (decide (s.contracts < s.units))))) := by
  simp only [smallestPiece, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨value, h1, priced, h2, helps, h3, h⟩ := h
  have v := shareUp_ok (by omega) h1
  have w := shareUp_ok mark (show (Impl.Settle.shareUp value POS_SCALE t.mark).eval = .ok priced from h2)
  rw [v, same_up, same_up] at w
  have x := enough_is mark more h3
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at x
  rw [if_neg (by rw [UInt64.le_iff_toNat_le]; omega)] at h
  rw [← h, greatest_toNat, greatest_toNat, x, w]
  rfl

attribute [local irreducible] TradeDone.read TradeDone.purseOf positionAt marketAt portfolioAt

theorem of_done {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (some_ : h.x.side ≠ SIDE_FLAT)
    (short : h.x.lockedMm < h.x.cachedMm) (more : h.m.liqFeeBps < h.m.mmBps) :
    h.enough = contractsThatBring h.m.markPrice.toNat (h.m.mmBps.toNat - h.m.liqFeeBps.toNat) (lacks h.x + h.spare) ∧
    h.smallest = max 1 (max (contractsThatBring h.m.markPrice.toNat h.m.mmBps.toNat h.m.minMm.toNat)
      (contractsThatBring h.m.markPrice.toNat (h.m.mmBps.toNat - h.m.liqFeeBps.toNat) h.spare)) := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  have t : Tidy h.x := tidy sane done.records.1 h.market
  have e : read h.before h.loser h.market = positionOf h.x := read_is _ _ _
  have s := op.steps
  obtain ⟨sc, su⟩ := side_of t some_ h.m
  have side : (inputOf h gains other).side = h.side := by
    unfold TakeoverSteps.Input.side inputOf Hit.side
    dsimp only
    rw [e, sc, su]
  have need := s.need
  have smallest := s.smallest
  rw [side] at need smallest
  unfold inputOf at need smallest
  dsimp only at need smallest
  rw [e] at need
  have mark : 0 < h.m.markPrice.toNat := by
    have := op.fine.mark
    unfold inputOf at this
    exact UInt64.lt_iff_toNat_lt.mp this
  have more' := UInt64.lt_iff_toNat_lt.mp more
  simp only [Impl.Takeover.needed, Scalar.eval_ok_bind] at need
  obtain ⟨enough, e1, -⟩ := need
  have lack : (h.x.cachedMm - h.x.lockedMm).toNat = lacks h.x :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt short)
  have spare : roundingNat h.m.markPrice.toNat (decide (h.side.contracts < h.side.units)) = h.spare := by
    unfold roundingNat Hit.spare Hit.side
    simp only [decide_eq_true_eq]
  have a : h.enough = enough.toNat := number_ok e1
  have c : h.smallest = b.smallest.toNat := number_ok smallest
  have x := enough_is (t := termsOf h.m) mark more' e1
  have y := smallest_is (t := termsOf h.m) mark more' smallest
  refine ⟨a.trans (x.trans ?_), c.trans (y.trans ?_)⟩
  · change contractsThatBring h.m.markPrice.toNat _ ((h.x.cachedMm - h.x.lockedMm).toNat +
      roundingNat h.m.markPrice.toNat _) = _
    rw [lack, spare]
    rfl
  · change max 1 (max _ (contractsThatBring h.m.markPrice.toNat _ (roundingNat h.m.markPrice.toNat _))) = _
    rw [spare]
    rfl

theorem neededInNumbers : NeededInNumbers := by
  intro r happened
  have allowed := TakeoverCalls.onlyIf r happened
  obtain ⟨-, -, -, -, -, -, -, -, -, -, can, -⟩ := allowed
  exact fun more => of_done (TakeoverCalls.does r happened).done happened.2 can.1 can.2.1 more

theorem noMoreThanNeeded : NoMoreThanNeeded := by
  intro r happened h mark keeps least more
  obtain ⟨a, b⟩ := neededInNumbers r happened more
  have q : h.qty ≤ h.needed := Nat.min_le_right _ _
  have n : h.needed ≤ max h.smallest h.enough + h.smallest := by
    unfold Hit.needed
    dsimp only
    split <;> omega
  have b' : h.smallest = least := b
  have a' : h.enough = contractsThatBring mark keeps (lacks h.x + h.spare) := a
  rw [a', b'] at n
  exact Nat.le_trans q n

end Percolator.Core.Proofs.TakeoverInNumbers

#print axioms Percolator.Core.Proofs.TakeoverInNumbers.neededInNumbers
#print axioms Percolator.Core.Proofs.TakeoverInNumbers.noMoreThanNeeded
-- Alice: 10 coins at $94, 5 % margin, 0.5 % fee, `minMm` $2, and the lock lacks $1
#eval Percolator.Core.Audit.TakeoverText.contractsThatBring 94000000 450 1000006
#eval Percolator.Core.Audit.TakeoverText.contractsThatBring 94000000 500 2000000
