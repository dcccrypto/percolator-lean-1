import Percolator.Core.Audit.Headline
import Percolator.Core.Proofs.FundingOwedAt
import Percolator.Core.Proofs.Price

/-! A price update keeps the ceiling of funding (`Audit.Headline.FundingUnderTheCap`). -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

namespace Percolator.Core.Proofs.FundingPriceStep

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline (Uncut sideSign fundingTaken fundingOwedBy)

/-- On a side that was not cut, the index moves by exactly the step. -/
private theorem exact_uncut (d : Price) (wins : Bool) (raw k rem : UInt64) :
    d.exact wins raw raw k rem / (max 1 raw.toNat : Nat) = k.toNat + (if wins then 1 else -1) * (d.step : Int) := by
  have contracts : (if raw = 0 ∨ (wins ∧ raw < raw) then max 1 raw.toNat else raw.toNat) = max 1 raw.toNat := by
    by_cases zero : raw = 0
    · rw [ite_eq_left (.inl zero)]
    · have pos : raw.toNat ≠ 0 := fun e => zero (UInt64.toNat_inj.mp e)
      rw [ite_eq_right (not_or.mpr ⟨zero, fun h => UInt64.lt_irrefl _ h.2⟩)]
      omega
  unfold Price.exact
  dsimp only
  rw [contracts]
  generalize units : max 1 raw.toNat = u
  have pos : 0 < u := by omega
  generalize left : min rem.toNat (u - 1) = r
  have small : r < u := by omega
  rw [show ((u * k.toNat + r : Nat) : Int) + (if wins then 1 else -1) * ((u * d.step : Nat) : Int) =
      (r : Int) + (u : Int) * ((k.toNat : Int) + (if wins then 1 else -1) * (d.step : Int)) by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.mul_add, Int.mul_left_comm]
    omega,
    Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]

private theorem indexes (d : Price) (uncut : Uncut d.mkt.before) :
    d.kLong = d.mkt.before.kLong.toNat + d.gain ∧ d.kShort = d.mkt.before.kShort.toNat - d.gain := by
  have step : (d.step : Int) = if 0 ≤ d.gain then d.gain else -d.gain := by
    unfold Price.step
    split <;> omega
  constructor
  · unfold Price.kLong Price.long
    dsimp only
    rw [uncut.1, exact_uncut, step]
    by_cases h : 0 ≤ d.gain <;> simp [h] <;> omega
  · unfold Price.kShort Price.short
    dsimp only
    rw [uncut.2, exact_uncut, step]
    by_cases h : d.gain < 0
    · have g : ¬ 0 ≤ d.gain := by omega
      simp [h, g]
      omega
    · have g : 0 ≤ d.gain := by omega
      simp [h, g]
      omega

/-- The bill of one update: what it takes, at the highest price, comes out of what was owed. -/
private theorem billed (σ X : Int) (side : σ = 1 ∨ σ = -1) (mark highest f charged cap unit : Nat)
    (paid : f * unit ≤ mark * charged) (most : charged ≤ X.natAbs) (price : mark ≤ highest) (none : X = 0 → f = 0) :
    σ * (X.sign * f) * unit + highest * max (σ * (X.sign * (min (X.natAbs - charged) cap : Nat))) 0 ≤
      highest * max (σ * X) 0 := by
  have bill : f * unit + highest * min (X.natAbs - charged) cap ≤ highest * X.natAbs := by
    refine Nat.le_trans (Nat.add_le_add (Nat.le_trans paid (Nat.mul_le_mul_right _ price))
      (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))) ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize left : min (X.natAbs - charged) cap = L at bill ⊢
  have bill' : (f : Int) * unit + highest * L ≤ highest * X.natAbs := by exact_mod_cast bill
  have some : 0 ≤ (f : Int) * unit := Int.mul_nonneg (by omega) (by omega)
  have some' : 0 ≤ (highest : Int) * L := Int.mul_nonneg (by omega) (by omega)
  rcases Int.lt_trichotomy X 0 with h | h | h
  · have abs : (X.natAbs : Int) = -X := by omega
    rw [abs] at bill'
    rw [Int.sign_eq_neg_one_of_neg h]
    rcases side with rfl | rfl
    · rw [show max ((1 : Int) * (-1 * (L : Int))) 0 = 0 by omega, show max ((1 : Int) * X) 0 = 0 by omega,
        show (1 : Int) * (-1 * (f : Int)) = -f by omega, Int.neg_mul]
      omega
    · rw [show max ((-1 : Int) * (-1 * (L : Int))) 0 = L by omega, show max ((-1 : Int) * X) 0 = -X by omega,
        show (-1 : Int) * (-1 * (f : Int)) = f by omega]
      exact bill'
  · subst h
    have zero : L = 0 := by
      simp only [Int.natAbs_zero, Nat.zero_sub, Nat.zero_min] at left
      omega
    simp [zero, none rfl]
  · have abs : (X.natAbs : Int) = X := by omega
    rw [abs] at bill'
    rw [Int.sign_eq_one_of_pos h]
    rcases side with rfl | rfl
    · rw [show max ((1 : Int) * (1 * (L : Int))) 0 = L by omega, show max ((1 : Int) * X) 0 = X by omega,
        show (1 : Int) * (1 * (f : Int)) = f by omega]
      exact bill'
    · rw [show max ((-1 : Int) * (1 * (L : Int))) 0 = 0 by omega, show max ((-1 : Int) * X) 0 = 0 by omega,
        show (-1 : Int) * (1 * (f : Int)) = -f by omega, Int.neg_mul]
      omega

/-- What funding takes in an update, plus what is owed afterwards at the highest price, is at most what was owed before
    at that price. -/
theorem price_keeps (d : Price) (lim : Limits d.mkt.before) (ok : d.ok) (uncut : Uncut d.mkt.before)
    (side : UInt8) (highest : Nat) (price : d.mkt.before.markPrice.toNat ≤ highest) :
    fundingTaken d.mkt.after side * (Price.perUnit : Int) + highest * fundingOwedBy d.mkt.after side d.c.slot.toNat ≤
      fundingTaken d.mkt.before side * (Price.perUnit : Int) +
        highest * fundingOwedBy d.mkt.before side d.c.slot.toNat := by
  have after := (Cranks.price_effect d lim ok).1
  have allowed := (Cranks.price_works d lim).mp ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, long0, short0, longFits, shortFits⟩ := allowed
  have top : Funding.top d.mkt.before ≤ 150000000000 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, move, -⟩ := lim
    exact Proofs.FundingArith.top_le _ (UInt64.le_iff_toNat_le.mp move)
  -- what is left, as it is stored
  have leftMost : d.left.natAbs ≤ Funding.top d.mkt.before * (SLOTS_PER_8H.toNat * 10) := by
    unfold Price.left
    split
    · exact Nat.zero_le _
    rw [Int.natAbs_mul]
    have one : d.owed.sign.natAbs ≤ 1 := by
      rcases Int.lt_trichotomy d.owed 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]
        decide
      · rw [h]
        decide
      · rw [Int.sign_eq_one_of_pos h]
        decide
    refine Nat.le_trans (Nat.mul_le_mul_right _ one) ?_
    rw [Nat.one_mul]
    omega
  have eighty : SLOTS_PER_8H.toNat * 10 = 720000 := by decide
  have zero : PREM_ZERO.toNat = 2 ^ 62 := by decide
  have leftSmall : d.left.natAbs ≤ 150000000000 * 720000 := Nat.le_trans leftMost (eighty ▸ Nat.mul_le_mul_right _ top)
  have due : Funding.owedAt d.mkt.after d.c.slot.toNat = d.left := by
    rw [Proofs.FundingOwedAt.priced (by rw [after])]
    unfold Funding.owed
    rw [after]
    change (((UInt64.ofNat (PREM_ZERO.toNat + d.left).toNat).toNat : Int) - PREM_ZERO.toNat) = d.left
    rw [UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)]
    omega
  have newIndexes := indexes d uncut
  have mark : d.mkt.after.markPrice = d.new := by rw [after]
  have newLong : (d.mkt.after.kLong.toNat : Int) = d.mkt.before.kLong.toNat + d.gain := by
    rw [after, ← newIndexes.1]
    change ((UInt64.ofNat d.kLong.toNat).toNat : Int) = d.kLong
    rw [UInt64.toNat_ofNat_of_lt' longFits]
    omega
  have newShort : (d.mkt.after.kShort.toNat : Int) = d.mkt.before.kShort.toNat - d.gain := by
    rw [after, ← newIndexes.2]
    change ((UInt64.ofNat d.kShort.toNat).toNat : Int) = d.kShort
    rw [UInt64.toNat_ofNat_of_lt' shortFits]
    omega
  have sign : sideSign side = 1 ∨ sideSign side = -1 := by
    unfold sideSign
    split
    · exact .inl rfl
    · exact .inr rfl
  have taken : fundingTaken d.mkt.after side =
      fundingTaken d.mkt.before side + sideSign side * (d.owed.sign * d.funding) := by
    have gain : d.gain = ((d.new.toNat : Int) - d.mkt.before.markPrice.toNat) * K_SCALE.toNat -
        d.owed.sign * d.funding := rfl
    have scale : K_SCALE.toNat = 10000 := by decide
    unfold fundingTaken index sideSign
    rw [mark]
    by_cases h : side = SIDE_LONG
    · simp only [ite_eq_left h, Int.one_mul]
      rw [newLong, gain, scale]
      omega
    · simp only [ite_eq_right h]
      rw [newShort, gain, scale]
      omega
  have bill : d.funding * Price.perUnit ≤ d.mkt.before.markPrice.toNat * d.charged ∧ d.charged ≤ d.owed.natAbs ∧
      (d.owed = 0 → d.funding = 0) := by
    have unit : 0 < Price.perUnit := by decide
    have asked : d.funding * Price.perUnit ≤ d.owed.natAbs * d.mkt.before.markPrice.toNat := by
      refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.div_mul_le_self _ Price.perUnit)
      unfold Price.funding
      split
      · exact Nat.zero_le _
      · exact Nat.min_le_left _ _
    refine ⟨?_, ?_, fun none => ?_⟩
    · unfold Price.charged
      dsimp only
      generalize d.funding * Price.perUnit = a at asked ⊢
      by_cases h : d.mkt.before.markPrice.toNat = 0
      · rw [h, Nat.mul_zero] at asked
        omega
      have := Nat.div_add_mod (a + d.mkt.before.markPrice.toNat - 1) d.mkt.before.markPrice.toNat
      have := Nat.mod_lt (a + d.mkt.before.markPrice.toNat - 1) (Nat.pos_of_ne_zero h)
      omega
    · unfold Price.charged
      dsimp only
      generalize d.funding * Price.perUnit = a at asked ⊢
      by_cases h : d.mkt.before.markPrice.toNat = 0
      · rw [h, Nat.div_zero]
        exact Nat.zero_le _
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h)).mpr ?_)
      rw [Nat.succ_mul]
      omega
    · unfold Price.funding
      simp [none]
  have before : d.owed = Funding.owedAt d.mkt.before d.c.slot.toNat := rfl
  unfold fundingOwedBy
  rw [taken, due, ← before, Int.add_mul]
  have zeroMax : max (sideSign side * 0) 0 = 0 := by omega
  by_cases empty : d.empty
  · have nothing : d.funding = 0 := ite_eq_left empty
    have left : d.left = 0 := ite_eq_left empty
    rw [nothing, left, zeroMax]
    simp only [Int.natCast_zero, Int.mul_zero, Int.zero_mul, Int.add_zero]
    have : 0 ≤ (highest : Int) * max (sideSign side * d.owed) 0 := Int.mul_nonneg (by omega) (by omega)
    omega
  have left : d.left = d.owed.sign *
      (min (d.owed.natAbs - d.charged) (Funding.top d.mkt.before * (SLOTS_PER_8H.toNat * 10)) : Nat) := by
    unfold Price.left
    rw [ite_eq_right empty]
  rw [left, Int.add_assoc]
  exact Int.add_le_add_left (billed _ _ sign _ _ _ _ _ _ bill.1 bill.2.1 price bill.2.2) _

end Percolator.Core.Proofs.FundingPriceStep

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.FundingPriceStep."
