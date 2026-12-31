import Percolator.Core.Proofs.FundingArith

/-! What is owed (`Audit/Funding.lean`, `owedAt`) from one slot to another. -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

namespace Percolator.Core.Proofs.FundingOwedAt

open Percolator.Core.Audit.Funding Percolator.Core.Proofs.FundingArith

private theorem nothing_added {m : Rec.Market} {slot : Nat}
    (none : counted m slot - m.premiumSlot.toNat -
      (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat) = 0) :
    owedAt m slot = owed m := by
  rw [owedAt_added]
  unfold added
  dsimp only
  rw [none]
  simp

/-- In the slot of the trade that set the premium, what is owed is what that trade wrote down. -/
theorem stamped {m : Rec.Market} {slot : Nat} (now : m.premiumSlot.toNat = slot) : owedAt m slot = owed m :=
  nothing_added (by unfold counted; omega)

/-- In the slot of a price update, what is owed is what the update left. -/
theorem priced {m : Rec.Market} {slot : Nat} (now : m.lastOracleSlot.toNat = slot) : owedAt m slot = owed m :=
  nothing_added (by unfold counted; omega)

/-- What is owed depends on these words only. -/
theorem same {m m' : Rec.Market} (ewma : m'.premiumEwma = m.premiumEwma) (since : m'.premiumSlot = m.premiumSlot)
    (due : m'.fundingOwed = m.fundingOwed) (last : m'.lastOracleSlot = m.lastOracleSlot)
    (cfg : m'.fundingCfg = m.fundingCfg) (move : m'.maxMoveBps = m.maxMoveBps) (slot : Nat) :
    owedAt m' slot = owedAt m slot := by
  have set_ : premium m' = premium m := by
    unfold premium
    rw [ewma]
  have fade : speed m' = speed m := by
    unfold speed top capBps fadeSlots
    rw [cfg, move]
  have sizes : size m' = size m := by
    funext i
    unfold size
    rw [set_, fade]
  unfold owedAt counted owed
  rw [set_, sizes, since, due, last]

/-- Each slot that passes adds at most the premium. -/
theorem grows (m : Rec.Market) {slot later : Nat} (le : slot ≤ later) :
    (owedAt m later - owedAt m slot).natAbs ≤ (premium m).natAbs * (later - slot) := by
  rw [owedAt_added, owedAt_added]
  let from' := max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat
  let n := counted m slot - m.premiumSlot.toNat - from'
  let n' := counted m later - m.premiumSlot.toNat - from'
  have le' : n ≤ n' := by
    simp only [n, n', counted]
    omega
  have few : n' - n ≤ later - slot := by
    simp only [n, n', counted]
    omega
  have split : added m later = added m slot + ((List.range' (from' + n) (n' - n)).map (size m)).sum := by
    change ((List.range' from' n').map (size m)).sum =
      ((List.range' from' n).map (size m)).sum + ((List.range' (from' + n) (n' - n)).map (size m)).sum
    rw [show List.range' from' n' = List.range' from' n ++ List.range' (from' + n) (n' - n) by
      rw [List.range'_append_1, show n + (n' - n) = n' by omega], List.map_append, List.sum_append]
  have most : ((List.range' (from' + n) (n' - n)).map (size m)).sum ≤ (premium m).natAbs * (later - slot) := by
    refine Nat.le_trans (sum_le _ _ (premium m).natAbs (fun j => by unfold size; omega)) ?_
    rw [List.length_range', Nat.mul_comm (premium m).natAbs]
    exact Nat.mul_le_mul_right _ few
  rw [split, Int.natCast_add, Int.mul_add, show ∀ a b c : Int, a + (b + c) - (a + b) = c by omega,
    Int.natAbs_mul, Int.natAbs_natCast]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (?_ : (premium m).sign.natAbs ≤ 1))
    (by rw [Nat.one_mul]; exact most)
  rcases Int.lt_trichotomy (premium m) 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    decide
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h]
    decide

end Percolator.Core.Proofs.FundingOwedAt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.FundingOwedAt."
