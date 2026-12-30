import Percolator.Core.Impl.TradeStep
import Percolator.Core.Proofs.Settle

/-! # What `movePremium` does, proved for every input that it accepts, and the price difference of a trade -/
namespace Percolator.Core.Proofs.TradeStep

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeStep
open Percolator.Core.Impl.Settle (least greatest excess)
open Percolator.Core.Proofs.Settle

/-! ### Words -/

/-- Price difference to the mark for `qty` contracts, rounded up. -/
def gap (t : Terms) (qty price : UInt64) : Nat :=
  ceilDiv (qty.toNat * ((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat))) POS_SCALE.toNat
def feeOf (t : Terms) (qty : UInt64) : Nat :=
  ceilDiv (ceilDiv (qty.toNat * t.mark.toNat) POS_SCALE.toNat * t.feeBps.toNat) BPS_DEN.toNat
/-- What the buyer pays the seller for the price: positive above the mark, negative below. -/
def priceDiff (t : Terms) (qty price : UInt64) : Int :=
  if t.mark ≤ price then gap t qty price else -gap t qty price
/-- One side pays the difference `d` and the other nothing. -/
theorem direction (d : UInt64) (c : Prop) [Decidable c] :
    (if c then d else 0).toNat + (d - if c then d else 0).toNat = d.toNat ∧
    ((if c then d else 0).toNat : Int) - (d - if c then d else 0).toNat = if c then (d.toNat : Int) else -d.toNat := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  by_cases h : c
  · have := sub_toNat (Nat.le_refl d.toNat)
    simp only [ite_eq_left h]
    omega
  · have := sub_toNat (a := d) (b := 0) (by omega)
    simp only [ite_eq_right h]
    omega

theorem gap_eq (t : Terms) (price : UInt64) : (excess price t.mark + excess t.mark price).toNat =
    (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat) := by
  have x1 := excess_toNat price t.mark
  have x2 := excess_toNat t.mark price
  have := price.toNat_lt
  have := t.mark.toNat_lt
  rw [add_toNat (by omega), x1, x2]

/-! ### The premium -/

/-- The trade's distance from the mark in parts of `PREM_FULL`: in whole millionths, cut at the market's largest
premium. -/
def distance (t : Terms) (price : UInt64) : Nat :=
  Nat.min (((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat)) * 1000000 / t.mark.toNat)
    (t.premTop.toNat / 1000000) * 1000000
/-- The stored premium of a trade at `price`. -/
def target (t : Terms) (price : UInt64) : Nat :=
  if t.mark ≤ price then PREM_ZERO.toNat + distance t price else PREM_ZERO.toNat - distance t price

theorem scaled_toNat {a c : UInt64} (h : a.toNat ≤ 10 ^ 13) :
    (a * POS_SCALE / c).toNat = a.toNat * 1000000 / c.toNat := by
  have ps : POS_SCALE.toNat = 1000000 := by decide
  rw [UInt64.toNat_div, UInt64.toNat_mul, ps, Nat.mod_eq_of_lt (by omega)]

theorem weighted_toNat {n w : UInt64} (hn : n.toNat ≤ 2 * 10 ^ 12) (hw : w.toNat ≤ 250000) :
    (n * w / POS_SCALE).toNat = n.toNat * w.toNat / 1000000 := by
  have ps : POS_SCALE.toNat = 1000000 := by decide
  have : n.toNat * w.toNat ≤ 2 * 10 ^ 12 * 250000 := Nat.mul_le_mul hn hw
  rw [UInt64.toNat_div, UInt64.toNat_mul, ps, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this (by decide))]

/-- The premium that a trade starts from, stored: `old` without what the new contracts take of it. What lies on the way
to 0 and to the trade's own premium `goal` is not confirmed by the trade. -/
def start (opens contracts : UInt64) (old goal : Nat) : Nat :=
  let more := Nat.min (opens.toNat * 1000000 / contracts.toNat - 250000) 750000
  if old ≤ goal then old + (Nat.min goal PREM_ZERO.toNat - old) * more / 750000
  else old - (old - Nat.max goal PREM_ZERO.toNat) * more / 750000

theorem part_toNat {n more : UInt64} (hn : n.toNat ≤ 2 * 10 ^ 12) (hm : more.toNat ≤ 750000) :
    (n * more / (POS_SCALE - MAX_PREM_WEIGHT_E6)).toNat = n.toNat * more.toNat / 750000 ∧
      n.toNat * more.toNat / 750000 ≤ n.toNat := by
  have rest : (POS_SCALE - MAX_PREM_WEIGHT_E6).toNat = 750000 := by decide
  have most : n.toNat * more.toNat ≤ 2 * 10 ^ 12 * 750000 := Nat.mul_le_mul hn hm
  have less : n.toNat * more.toNat ≤ n.toNat * 750000 := Nat.mul_le_mul_left _ hm
  rw [UInt64.toNat_div, UInt64.toNat_mul, rest, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt most (by decide))]
  exact ⟨rfl, by omega⟩

/-- What a trade does to the premium average `old`, in a market with prices and quantities in range. -/
structure Pulled (t : Terms) (opens qty contracts price old new : UInt64) : Prop where
  /-- Without a fee, or in a market that does not keep it, nothing. -/
  free : t.feeBps = 0 ∨ t.premium = false → new = old
  /-- It moves towards the trade's own premium and never past it. -/
  between : min old.toNat (target t price) ≤ new.toNat ∧ new.toNat ≤ max old.toNat (target t price)
  /-- From `start` it goes the trade's share of the open contracts of the way, a quarter at most. -/
  exact_ : t.feeBps ≠ 0 → t.premium = true →
    let old := start opens contracts old.toNat (target t price)
    (new.toNat : Int) = old + (((target t price : Int) - old) *
      (Nat.min (qty.toNat * 1000000 / contracts.toNat) 250000 : Nat)).tdiv 1000000

theorem movePremium_ok {t : Terms} {opens qty contracts price old : UInt64}
    (hTop : t.premTop.toNat ≤ 1000000000000) (hPrice : price.toNat ≤ 10 ^ 12) (hMark : t.mark.toNat ≤ 10 ^ 12)
    (hOpens : opens.toNat ≤ 10 ^ 13) (hQty : qty.toNat ≤ 10 ^ 13)
    (hOld : PREM_ZERO.toNat ≤ old.toNat + PREM_FULL.toNat ∧ old.toNat ≤ PREM_ZERO.toNat + PREM_FULL.toNat) :
    Pulled t opens qty contracts price old (movePremium t opens qty contracts price old) := by
  have z : PREM_ZERO.toNat = 4611686018427387904 := by decide
  have mw : MAX_PREM_WEIGHT_E6.toNat = 250000 := by decide
  have full : PREM_FULL.toNat = 1000000000000 := rfl
  rw [full] at hOld
  have g := gap_eq t price
  have h2 : (t.premTop / POS_SCALE).toNat = t.premTop.toNat / 1000000 := by
    rw [UInt64.toNat_div, show POS_SCALE.toNat = 1000000 from rfl]
  have hd : (least ((excess price t.mark + excess t.mark price) * POS_SCALE / t.mark) (t.premTop / POS_SCALE)
      * POS_SCALE).toNat = distance t price := by
    have cut : (least ((excess price t.mark + excess t.mark price) * POS_SCALE / t.mark)
        (t.premTop / POS_SCALE)).toNat =
        Nat.min (((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat)) * 1000000 / t.mark.toNat)
          (t.premTop.toNat / 1000000) := by
      rw [least_toNat, scaled_toNat (by omega), h2, g]
    have most : Nat.min (((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat)) * 1000000 / t.mark.toNat)
        (t.premTop.toNat / 1000000) ≤ 1000000 := Nat.le_trans (Nat.min_le_right _ _) (by omega)
    rw [UInt64.toNat_mul, cut, show POS_SCALE.toNat = 1000000 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ most) (by decide))]
    rfl
  have hD : distance t price ≤ 1000000000000 :=
    Nat.mul_le_mul_right 1000000 (Nat.le_trans (Nat.min_le_right _ _)
      (show t.premTop.toNat / 1000000 ≤ 1000000 by omega))
  have hw : (least (qty * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6).toNat =
      Nat.min (qty.toNat * 1000000 / contracts.toNat) 250000 := by
    rw [least_toNat, scaled_toNat hQty, mw]
  have hm : (least (excess (opens * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6) (POS_SCALE - MAX_PREM_WEIGHT_E6)).toNat =
      Nat.min (opens.toNat * 1000000 / contracts.toNat - 250000) 750000 := by
    rw [least_toNat, excess_toNat, scaled_toNat hOpens, mw,
      show (POS_SCALE - MAX_PREM_WEIGHT_E6).toNat = 750000 by decide]
  unfold movePremium
  dsimp only
  generalize least ((excess price t.mark + excess t.mark price) * POS_SCALE / t.mark) (t.premTop / POS_SCALE)
    * POS_SCALE = d at *
  generalize least (qty * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6 = w at *
  generalize least (excess (opens * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6)
    (POS_SCALE - MAX_PREM_WEIGHT_E6) = more at *
  have hMore : more.toNat ≤ 750000 := by
    rw [hm]
    exact Nat.min_le_right _ _
  have hQuarter : w.toNat ≤ 250000 := by
    rw [hw]
    exact Nat.min_le_right _ _
  have hT : (if t.mark ≤ price then PREM_ZERO + d else PREM_ZERO - d).toNat = target t price := by
    unfold target
    split
    · rw [add_toNat (by omega), hd]
    · rw [sub_toNat (by omega), hd]
  have hNear : PREM_ZERO.toNat ≤ target t price + 1000000000000 ∧
      target t price ≤ PREM_ZERO.toNat + 1000000000000 := by
    unfold target
    split <;> omega
  generalize (if t.mark ≤ price then PREM_ZERO + d else PREM_ZERO - d) = goal at *
  clear g h2 hd hD hTop hPrice hMark hOpens hQty
  by_cases hf : (t.feeBps = 0 || !t.premium) = true
  · rw [ite_eq_left hf]
    exact ⟨fun _ => rfl, by omega, fun a b => absurd hf (by simp [a, b])⟩
  · rw [ite_eq_right hf]
    have small (n : Nat) : n * w.toNat / 1000000 ≤ n := by
      have : n * w.toNat ≤ n * 250000 := Nat.mul_le_mul_left _ hQuarter
      omega
    by_cases hc : old ≤ goal
    · rw [ite_eq_left hc]
      rw [UInt64.le_iff_toNat_le] at hc
      have far : (excess (least goal PREM_ZERO) old).toNat = Nat.min goal.toNat PREM_ZERO.toNat - old.toNat := by
        rw [excess_toNat, least_toNat]
      have short : Nat.min goal.toNat PREM_ZERO.toNat ≤ goal.toNat := Nat.min_le_left _ _
      obtain ⟨part, less⟩ := part_toNat (n := excess (least goal PREM_ZERO) old) (more := more) (by omega) hMore
      have first := add_toNat (a := old)
        (b := excess (least goal PREM_ZERO) old * more / (POS_SCALE - MAX_PREM_WEIGHT_E6)) (by omega)
      have is : start opens contracts old.toNat (target t price) = (old +
          excess (least goal PREM_ZERO) old * more / (POS_SCALE - MAX_PREM_WEIGHT_E6)).toNat := by
        unfold start
        dsimp only
        rw [← hT, ite_eq_left hc, first, part, far, hm]
      have after : (old + excess (least goal PREM_ZERO) old * more / (POS_SCALE - MAX_PREM_WEIGHT_E6)).toNat ≤
          goal.toNat := by omega
      have before : old.toNat ≤
          (old + excess (least goal PREM_ZERO) old * more / (POS_SCALE - MAX_PREM_WEIGHT_E6)).toNat := by omega
      generalize old + excess (least goal PREM_ZERO) old * more / (POS_SCALE - MAX_PREM_WEIGHT_E6) = old' at *
      have s1 := sub_toNat after
      have e := weighted_toNat (n := goal - old') (w := w) (by omega) hQuarter
      have p := small (goal - old').toNat
      rw [← e] at p
      have a := add_toNat (a := old') (b := (goal - old') * w / POS_SCALE) (by omega)
      refine ⟨fun h => absurd (by rcases h with h | h <;> simp [h]) hf, by omega, fun _ _ => ?_⟩
      dsimp only
      have n : (target t price : Int) - old'.toNat = ((goal - old').toNat : Nat) := by omega
      rw [is, ← hw, a, e, n, ← Int.natCast_mul, Int.natCast_add]
      rfl
    · rw [ite_eq_right hc]
      rw [UInt64.le_iff_toNat_le] at hc
      have far : (excess old (greatest goal PREM_ZERO)).toNat = old.toNat - Nat.max goal.toNat PREM_ZERO.toNat := by
        rw [excess_toNat, greatest_toNat]
      have short : goal.toNat ≤ Nat.max goal.toNat PREM_ZERO.toNat := Nat.le_max_left _ _
      obtain ⟨part, less⟩ := part_toNat (n := excess old (greatest goal PREM_ZERO)) (more := more) (by omega) hMore
      have first := sub_toNat (a := old)
        (b := excess old (greatest goal PREM_ZERO) * more / (POS_SCALE - MAX_PREM_WEIGHT_E6)) (by omega)
      have is : start opens contracts old.toNat (target t price) = (old -
          excess old (greatest goal PREM_ZERO) * more / (POS_SCALE - MAX_PREM_WEIGHT_E6)).toNat := by
        unfold start
        dsimp only
        rw [← hT, ite_eq_right hc, first, part, far, hm]
      have after : goal.toNat ≤
          (old - excess old (greatest goal PREM_ZERO) * more / (POS_SCALE - MAX_PREM_WEIGHT_E6)).toNat := by omega
      have before : (old - excess old (greatest goal PREM_ZERO) * more / (POS_SCALE - MAX_PREM_WEIGHT_E6)).toNat ≤
          old.toNat := by omega
      generalize old - excess old (greatest goal PREM_ZERO) * more / (POS_SCALE - MAX_PREM_WEIGHT_E6) = old' at *
      have s1 := sub_toNat after
      have e := weighted_toNat (n := old' - goal) (w := w) (by omega) hQuarter
      have p := small (old' - goal).toNat
      rw [← e] at p
      have a := sub_toNat (a := old') (b := (old' - goal) * w / POS_SCALE) (by omega)
      refine ⟨fun h => absurd (by rcases h with h | h <;> simp [h]) hf, by omega, fun _ _ => ?_⟩
      dsimp only
      have n : (target t price : Int) - old'.toNat = -((old' - goal).toNat : Nat) := by omega
      rw [is, ← hw, n, Int.neg_mul, Int.neg_tdiv, ← Int.natCast_mul]
      change _ = _ + -(((old' - goal).toNat * w.toNat / 1000000 : Nat) : Int)
      rw [← e]
      omega

end Percolator.Core.Proofs.TradeStep
