set_option autoImplicit false
def POS_SCALE : UInt64 := 1_000_000
def PREM_ZERO : UInt64 := 0x4000000000000000
def PREM_FULL : UInt64 := 1_000_000_000_000
def MAX_PREM_WEIGHT_E6 : UInt64 := 250_000
structure Terms where
  (mark feeBps premTop : UInt64)
  premium : Bool
def least (a b : UInt64) : UInt64 := if a ≤ b then a else b
def greatest (a b : UInt64) : UInt64 := if a ≤ b then b else a
def excess (a b : UInt64) : UInt64 := if b ≤ a then a - b else 0
theorem least_toNat (a b : UInt64) : (least a b).toNat = min a.toNat b.toNat := sorry
theorem greatest_toNat (a b : UInt64) : (greatest a b).toNat = max a.toNat b.toNat := sorry
theorem excess_toNat (a b : UInt64) : (excess a b).toNat = a.toNat - b.toNat := sorry
theorem sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := sorry
theorem add_toNat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := sorry
@[inline] def movePremium (t : Terms) (opens qty contracts price old : UInt64) : UInt64 :=
  let gap := excess price t.mark + excess t.mark price
  let distance := least (gap * POS_SCALE / t.mark) (t.premTop / POS_SCALE) * POS_SCALE
  let target := if t.mark ≤ price then PREM_ZERO + distance else PREM_ZERO - distance
  let weight := least (qty * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6
  let more := least (excess (opens * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6) (POS_SCALE - MAX_PREM_WEIGHT_E6)
  if t.feeBps = 0 || !t.premium then old
  else if old ≤ target then
    let start := old + excess (least target PREM_ZERO) old * more / (POS_SCALE - MAX_PREM_WEIGHT_E6)
    start + (target - start) * weight / POS_SCALE
  else
    let start := old - excess old (greatest target PREM_ZERO) * more / (POS_SCALE - MAX_PREM_WEIGHT_E6)
    start - (start - target) * weight / POS_SCALE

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


namespace Audit
def thinned (p own : Int) (opens all : Nat) : Int :=
  let confirmed := max (min p own) (min 0 (max p own))
  p - ((p - confirmed) * (min (opens * 1000000 / all - 250000) 750000 : Nat)).tdiv 750000

end Audit

namespace Query
def min (a b : UInt64) : IO UInt64 := pure (if a ≤ b then a else b)
def max (a b : UInt64) : IO UInt64 := pure (if a ≤ b then b else a)
end Query
open Query
/-- `start` as the audit page says it. -/
theorem start_int {opens contracts old : UInt64} {goal : Nat} {p own : Int}
    (is : (old.toNat : Int) - PREM_ZERO.toNat = p) (to : (goal : Int) = PREM_ZERO.toNat + own) :
    (start opens contracts old.toNat goal : Int) - PREM_ZERO.toNat =
      Audit.thinned p own opens.toNat contracts.toNat := by
  unfold start Audit.thinned
  dsimp only
  change _ = p - ((p - _) * (Nat.min (opens.toNat * 1000000 / contracts.toNat - 250000) 750000 : Nat)).tdiv 750000
  have most : Nat.min (opens.toNat * 1000000 / contracts.toNat - 250000) 750000 ≤ 750000 := Nat.min_le_right _ _
  generalize Nat.min (opens.toNat * 1000000 / contracts.toNat - 250000) 750000 = more at *
  have part (n : Nat) : n * more / 750000 ≤ n := by
    have := Nat.mul_le_mul_left n most
    omega
  have over (n : Nat) : ((n : Int) * (more : Int)).tdiv 750000 = ((n * more / 750000 : Nat) : Int) := by
    rw [← Int.natCast_mul]
    rfl
  split
  · next up =>
    have far : p - Max.max (Min.min p own) (Min.min 0 (Max.max p own)) =
        -((Nat.min goal PREM_ZERO.toNat - old.toNat : Nat) : Int) := by
      change _ = -((Min.min goal PREM_ZERO.toNat - old.toNat : Nat) : Int)
      omega
    rw [far, Int.neg_mul, Int.neg_tdiv, over]
    omega
  · next down =>
    have far : p - Max.max (Min.min p own) (Min.min 0 (Max.max p own)) =
        ((old.toNat - Nat.max goal PREM_ZERO.toNat : Nat) : Int) := by
      change _ = ((old.toNat - Max.max goal PREM_ZERO.toNat : Nat) : Int)
      omega
    have less := part (old.toNat - Nat.max goal PREM_ZERO.toNat)
    rw [far, over]
    omega

/-- A quarter, taken in millionths. -/
theorem quarter_of (n : Nat) : n * 250000 / 1000000 = n / 4 :=
  Nat.mul_div_mul_right n 4 (show 0 < 250000 by decide)

/-- A fill at the mark takes off the old premium `p` at least the share of the contracts that it opens. `w` is the share
of all that it moves. -/
theorem thins (p : Int) (o c : Nat) {w : Nat} (more : o * 1000000 / c ≤ w) :
    (Audit.thinned p (0 * 1000000) o c + ((0 * 1000000 - Audit.thinned p (0 * 1000000) o c) *
      (Min.min w 250000 : Nat)).tdiv 1000000).natAbs * 1000000 ≤ p.natAbs * (1000000 - o * 1000000 / c) + 2000000 := by
  generalize share : o * 1000000 / c = s at more
  have is : (Audit.thinned p (0 * 1000000) o c).natAbs =
      p.natAbs - p.natAbs * Min.min (s - 250000) 750000 / 750000 := by
    unfold Audit.thinned
    dsimp only
    rw [share, show Max.max (Min.min p (0 * 1000000)) (Min.min 0 (Max.max p (0 * 1000000))) = 0 by omega, Int.sub_zero]
    have most : Min.min (s - 250000) 750000 ≤ 750000 := Nat.min_le_right _ _
    generalize Min.min (s - 250000) 750000 = e at *
    have less : p.natAbs * e / 750000 ≤ p.natAbs := by
      have := Nat.mul_le_mul_left p.natAbs most
      omega
    rcases Int.natAbs_eq p with h | h
    · rw [show (p * (e : Int)).tdiv 750000 = ((p.natAbs * e / 750000 : Nat) : Int) by
        rw [h, ← Int.natCast_mul]
        simp only [Int.natAbs_natCast]
        rfl]
      omega
    · rw [show (p * (e : Int)).tdiv 750000 = -((p.natAbs * e / 750000 : Nat) : Int) by
        rw [h, Int.neg_mul, Int.neg_tdiv, ← Int.natCast_mul]
        simp only [Int.natAbs_neg, Int.natAbs_natCast]
        rfl]
      omega
  generalize Audit.thinned p (0 * 1000000) o c = q at *
  have part : Min.min w 250000 ≤ 250000 := Nat.min_le_right _ _
  have size : (q + ((0 * 1000000 - q) * (Min.min w 250000 : Nat)).tdiv 1000000).natAbs =
      q.natAbs - q.natAbs * Min.min w 250000 / 1000000 := by
    have less : q.natAbs * Min.min w 250000 / 1000000 ≤ q.natAbs := by
      have := Nat.mul_le_mul_left q.natAbs part
      omega
    rw [Int.zero_mul, Int.zero_sub, Int.neg_mul, Int.neg_tdiv]
    rcases Int.natAbs_eq q with h | h
    · rw [show (q * ((Min.min w 250000 : Nat) : Int)).tdiv 1000000 =
          ((q.natAbs * Min.min w 250000 / 1000000 : Nat) : Int) by
        rw [h, ← Int.natCast_mul]
        simp only [Int.natAbs_natCast]
        rfl]
      omega
    · rw [show (q * ((Min.min w 250000 : Nat) : Int)).tdiv 1000000 =
          -((q.natAbs * Min.min w 250000 / 1000000 : Nat) : Int) by
        rw [h, Int.neg_mul, Int.neg_tdiv, ← Int.natCast_mul]
        simp only [Int.natAbs_neg, Int.natAbs_natCast]
        rfl]
      omega
  rw [size]
  by_cases low : s ≤ 250000
  · rw [show s - 250000 = 0 by omega, Nat.zero_min, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at is
    rw [is]
    have a : p.natAbs * s ≤ p.natAbs * Min.min w 250000 := Nat.mul_le_mul_left _ (Nat.le_min.mpr ⟨more, low⟩)
    have b := Nat.mul_sub p.natAbs 1000000 s
    generalize p.natAbs * Min.min w 250000 = x at *
    generalize p.natAbs * s = y at *
    omega
  · rw [Nat.min_eq_right (show 250000 ≤ w by omega), quarter_of]
    have quarter : (q.natAbs - q.natAbs / 4) * 4 ≤ 3 * q.natAbs + 3 := by
      clear is size
      omega
    have rest : 750000 * q.natAbs ≤ p.natAbs * (1000000 - s) + 749999 := by
      clear size quarter part more
      rcases Nat.le_total s 1000000 with high | high
      · rw [Nat.min_eq_left (by omega)] at is
        have whole : p.natAbs * (s - 250000) + p.natAbs * (1000000 - s) = p.natAbs * 750000 := by
          rw [← Nat.mul_add, show s - 250000 + (1000000 - s) = 750000 by omega]
        generalize p.natAbs * (s - 250000) = x at *
        generalize p.natAbs * (1000000 - s) = y at *
        omega
      · rw [Nat.min_eq_right (by omega)] at is
        omega
    clear is size
    generalize q.natAbs - q.natAbs / 4 = z at *
    generalize p.natAbs * (1000000 - s) = y at *
    omega

