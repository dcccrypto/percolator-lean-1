import Percolator.Core.Audit.Funding
import Percolator.Core.Impl.Funding
import Percolator.Core.Proofs.Settle

/-!
# The arithmetic of the premium: the program's functions give the page's numbers (`Core/Audit/Funding.lean`)

First on plain numbers (`sum_fade`), then each function of `Core/Impl/Funding.lean` against the page, on a market whose
premium and owed funding are within the limits of a sane market.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.FundingArith

open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Impl.Settle (least excess)
open Percolator.Core.Proofs.Settle

/-! ### Plain numbers: what a fading premium adds up to -/

/-- While it does not reach 0: twice the sum, and what the fade took. -/
theorem sum_above (q s : Nat) : ∀ n, (∀ j < n, s * j ≤ q) →
    2 * ((List.range n).map (fun j => q - s * j)).sum + s * n * (n - 1) = 2 * (q * n)
  | 0, _ => by simp
  | n + 1, h => by
    have before := sum_above q s n (fun j hj => h j (by omega))
    have last := h n (by omega)
    have step : s * (n + 1) * (n + 1 - 1) = s * n * (n - 1) + 2 * (s * n) := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_add s (k + 1) 1, Nat.add_mul, Nat.mul_one, Nat.mul_add (s * (k + 1)) k 1, Nat.mul_one]
        omega
    have split : ((List.range (n + 1)).map (fun j => q - s * j)).sum =
        ((List.range n).map (fun j => q - s * j)).sum + (q - s * n) := by
      simp [List.range_succ]
    rw [split, step, Nat.mul_add q, Nat.mul_one]
    omega

/-- After it has reached 0 it adds nothing. -/
theorem sum_cut (q s n : Nat) (zero : q ≤ s * n) : ∀ k,
    ((List.range (n + k)).map (fun j => q - s * j)).sum = ((List.range n).map (fun j => q - s * j)).sum
  | 0 => rfl
  | k + 1 => by
    have : s * n ≤ s * (n + k) := Nat.mul_le_mul_left _ (by omega)
    have gone : q - s * (n + k) = 0 := by omega
    rw [show n + (k + 1) = (n + k) + 1 from rfl, List.range_succ, List.map_append, List.sum_append]
    simp [gone, sum_cut q s n zero k]

/-- The number of slots in which something is left. -/
def fadingSlots (q s len : Nat) : Nat := if s = 0 then len else min len ((q + s - 1) / s)

theorem before_zero {q s len j : Nat} (h : j < fadingSlots q s len) : s * j ≤ q := by
  unfold fadingSlots at h
  split at h
  · simp [*]
  · have pos : 0 < s := by omega
    have : j + 1 ≤ (q + s - 1) / s := by omega
    rw [Nat.le_div_iff_mul_le pos, Nat.add_mul, Nat.one_mul, Nat.mul_comm] at this
    omega

theorem sum_fade (q s len : Nat) :
    ((List.range len).map (fun j => q - s * j)).sum =
      q * fadingSlots q s len - s * fadingSlots q s len * (fadingSlots q s len - 1) / 2 := by
  have twice := sum_above q s (fadingSlots q s len) (fun j h => before_zero h)
  have cut : ((List.range len).map (fun j => q - s * j)).sum =
      ((List.range (fadingSlots q s len)).map (fun j => q - s * j)).sum := by
    unfold fadingSlots
    split
    · rfl
    · rename_i h
      have pos : 0 < s := by omega
      by_cases short : len ≤ (q + s - 1) / s
      · rw [Nat.min_eq_left short]
      · rw [Nat.min_eq_right (by omega)]
        have zero : q ≤ s * ((q + s - 1) / s) := by
          have := Nat.div_add_mod (q + s - 1) s
          have := Nat.mod_lt (q + s - 1) pos
          omega
        have := sum_cut q s _ zero (len - (q + s - 1) / s)
        rwa [show (q + s - 1) / s + (len - (q + s - 1) / s) = len by omega] at this
  rw [cut]
  omega

/-! ### The program's functions -/

theorem zero_nat : PREM_ZERO.toNat = 4611686018427387904 := by decide
theorem eighty_nat : (SLOTS_PER_8H * 10).toNat = 720000 := by decide
theorem eighty_page : SLOTS_PER_8H.toNat * 10 = 720000 := by decide

theorem cap_le (cfg : UInt64) : ((cfg >>> 32) &&& 0xFFFF).toNat ≤ 65535 := by
  rw [UInt64.toNat_and]
  exact Nat.and_le_right

theorem top_toNat (m : Rec.Market) : (Impl.Funding.top m.fundingCfg m.maxMoveBps).toNat = Audit.Funding.top m := by
  have cap := cap_le m.fundingCfg
  have scale : PREM_FULL.toNat / 10000 = 100000000 := by decide
  unfold Impl.Funding.top Audit.Funding.top Audit.Funding.capBps
  rw [UInt64.toNat_mul, least_toNat, show (100000000 : UInt64).toNat = 100000000 from rfl, scale, Nat.min_comm,
    Nat.mod_eq_of_lt (by omega)]

/-- A market within the limits keeps its largest premium far below what a word holds. -/
theorem top_le (m : Rec.Market) (move : m.maxMoveBps.toNat ≤ 1500) : Audit.Funding.top m ≤ 150000000000 := by
  have scale : PREM_FULL.toNat / 10000 = 100000000 := by decide
  unfold Audit.Funding.top
  rw [scale]
  omega

theorem speed_toNat (m : Rec.Market) :
    (Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps)).toNat = Audit.Funding.speed m := by
  have low : (m.fundingCfg >>> 48) &&& (0xFFFF : UInt64) = m.fundingCfg >>> (48 : UInt64) := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight]
    change (m.fundingCfg.toNat >>> 48) &&& (2 ^ 16 - 1) = m.fundingCfg.toNat >>> 48
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    have := m.fundingCfg.toNat_lt
    exact Nat.mod_eq_of_lt (by omega)
  have none : (m.fundingCfg >>> 48 = 0) ↔ (m.fundingCfg >>> 48).toNat = 0 := by
    rw [← UInt64.toNat_inj]
    rfl
  unfold Impl.Funding.speed Audit.Funding.speed Audit.Funding.fadeSlots
  dsimp only
  rw [low]
  split <;> rename_i h
  · rw [ite_eq_left (none.mp h)]
    rfl
  · rw [ite_eq_right (mt none.mpr h), UInt64.toNat_div, top_toNat]

theorem sizeOf_toNat (m : Rec.Market) :
    (Impl.Funding.sizeOf m.premiumEwma).toNat = (Audit.Funding.premium m).natAbs := by
  have z := zero_nat
  have a := excess_toNat m.premiumEwma PREM_ZERO
  have b := excess_toNat PREM_ZERO m.premiumEwma
  have := m.premiumEwma.toNat_lt
  unfold Impl.Funding.sizeOf Audit.Funding.premium
  rw [add_toNat (by omega), a, b]
  omega

theorem left_toNat (q speed i : UInt64) : (Impl.Funding.left q speed i).toNat = q.toNat - speed.toNat * i.toNat := by
  unfold Impl.Funding.left
  split <;> rename_i h
  · simp [h]
  have pos : 0 < speed.toNat := by
    have : speed.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
    omega
  split <;> rename_i h'
  · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, Nat.div_lt_iff_lt_mul pos, Nat.mul_comm] at h'
    change 0 = _
    omega
  · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, Nat.not_lt, Nat.le_div_iff_mul_le pos, Nat.mul_comm] at h'
    have := q.toNat_lt
    have mul : (speed * i).toNat = speed.toNat * i.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    rw [sub_toNat (by omega), mul]

/-- The premium as it is at `slot`, stored the program's way. -/
def stored (m : Rec.Market) (slot : UInt64) : UInt64 :=
  Impl.Funding.premiumAt (Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps))
    m.premiumEwma m.premiumSlot slot

theorem stored_int (m : Rec.Market) (slot : UInt64) :
    ((stored m slot).toNat : Int) - PREM_ZERO.toNat = Audit.Funding.premiumAt m slot.toNat := by
  have z := zero_nat
  have q : (Impl.Funding.left (Impl.Funding.sizeOf m.premiumEwma)
      (Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps))
      (excess slot m.premiumSlot)).toNat = Audit.Funding.size m (slot.toNat - m.premiumSlot.toNat) := by
    rw [left_toNat, sizeOf_toNat, speed_toNat, excess_toNat]
    rfl
  have le : Audit.Funding.size m (slot.toNat - m.premiumSlot.toNat) ≤ (Audit.Funding.premium m).natAbs := by
    unfold Audit.Funding.size
    omega
  unfold stored Impl.Funding.premiumAt Impl.Funding.signed Audit.Funding.premiumAt
  generalize Impl.Funding.left _ _ _ = x at q ⊢
  rw [← q] at le ⊢
  unfold Audit.Funding.premium at le ⊢
  have := m.premiumEwma.toNat_lt
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h
  · rw [add_toNat (by omega)]
    by_cases zero : m.premiumEwma.toNat = PREM_ZERO.toNat
    · have : x.toNat = 0 := by omega
      simp [zero, this]
    · rw [Int.sign_eq_one_of_pos (by omega)]
      omega
  · rw [sub_toNat (by omega), Int.sign_eq_neg_one_of_neg (by omega)]
    omega

/-- What the contracts that a fill opens leave of a premium, stored the program's way. -/
theorem thinned_int {w o c : UInt64} {p : Int} (is : (w.toNat : Int) - PREM_ZERO.toNat = p)
    (small : p.natAbs ≤ 10 ^ 12) (few : o.toNat ≤ 10 ^ 13) :
    ((Impl.Funding.thinned w o c).toNat : Int) - PREM_ZERO.toNat = Audit.Funding.thinned p o.toNat c.toNat := by
  have z := zero_nat
  have scale : POS_SCALE.toNat = 1000000 := by decide
  have quarter : MAX_PREM_WEIGHT_E6.toNat = 250000 := by decide
  have rest : (POS_SCALE - MAX_PREM_WEIGHT_E6).toNat = 750000 := by decide
  have share : (o * POS_SCALE / c).toNat = o.toNat * 1000000 / c.toNat := by
    rw [UInt64.toNat_div, UInt64.toNat_mul, scale, Nat.mod_eq_of_lt (by omega)]
  have size : (Impl.Funding.sizeOf w).toNat = p.natAbs := by
    have a := excess_toNat w PREM_ZERO
    have b := excess_toNat PREM_ZERO w
    have := w.toNat_lt
    unfold Impl.Funding.sizeOf
    rw [add_toNat (by omega), a, b]
    omega
  unfold Impl.Funding.thinned Audit.Funding.thinned
  dsimp only
  rw [← share]
  generalize o * POS_SCALE / c = s
  have cond : s ≤ MAX_PREM_WEIGHT_E6 ↔ s.toNat ≤ 250000 := by rw [UInt64.le_iff_toNat_le, quarter]
  by_cases h : s.toNat ≤ 250000
  · rw [ite_eq_left (cond.mpr h), ite_eq_left h]
    exact is
  rw [ite_eq_right (mt cond.mp h), ite_eq_right h]
  have kept := excess_toNat POS_SCALE s
  rw [scale] at kept
  have x : (Impl.Funding.sizeOf w * excess POS_SCALE s / (POS_SCALE - MAX_PREM_WEIGHT_E6)).toNat =
      p.natAbs * (1000000 - s.toNat) / 750000 := by
    have most : p.natAbs * (1000000 - s.toNat) ≤ 10 ^ 12 * 750000 := Nat.mul_le_mul small (by omega)
    rw [UInt64.toNat_div, UInt64.toNat_mul, rest, size, kept, Nat.mod_eq_of_lt (by omega)]
  have le : p.natAbs * (1000000 - s.toNat) / 750000 ≤ p.natAbs := by
    have := Nat.mul_le_mul_left p.natAbs (show 1000000 - s.toNat ≤ 750000 by omega)
    omega
  generalize Impl.Funding.sizeOf w * excess POS_SCALE s / (POS_SCALE - MAX_PREM_WEIGHT_E6) = y at x
  rw [← x] at le ⊢
  unfold Impl.Funding.signed
  split <;> rename_i g <;> rw [UInt64.le_iff_toNat_le] at g
  · rw [add_toNat (by omega)]
    by_cases zero : p = 0
    · have : y.toNat = 0 := by omega
      simp [zero, this]
    · rw [Int.sign_eq_one_of_pos (by omega)]
      omega
  · rw [sub_toNat (by omega), Int.sign_eq_neg_one_of_neg (by omega)]
    omega

theorem thinned_abs (p : Int) (o c : Nat) : (Audit.Funding.thinned p o c).natAbs ≤ p.natAbs := by
  unfold Audit.Funding.thinned
  dsimp only
  generalize o * 1000000 / c = s
  split
  · exact Nat.le_refl _
  have := Nat.mul_le_mul_left p.natAbs (show 1000000 - s ≤ 750000 by omega)
  have le : p.natAbs * (1000000 - s) / 750000 ≤ p.natAbs := by omega
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  rcases Int.lt_trichotomy p 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.natAbs_neg, Int.natAbs_one, Nat.one_mul]
    exact le
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h, Int.natAbs_one, Nat.one_mul]
    exact le

theorem premiumAt_abs (m : Rec.Market) (slot : Nat) :
    (Audit.Funding.premiumAt m slot).natAbs ≤ (Audit.Funding.premium m).natAbs := by
  unfold Audit.Funding.premiumAt Audit.Funding.size
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  rcases Int.lt_trichotomy (Audit.Funding.premium m) 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    simp only [Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, Nat.one_mul]
    omega
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h, Int.natAbs_one, Nat.one_mul]
    omega

theorem area_toNat (q speed len : UInt64) (hq : q.toNat ≤ 10 ^ 12) (hs : speed.toNat ≤ 10 ^ 12)
    (hl : len.toNat ≤ 720000) :
    (Impl.Funding.area q speed len).toNat =
      ((List.range len.toNat).map (fun j => q.toNat - speed.toNat * j)).sum := by
  have count : (if speed = 0 then len else least len ((q + speed - 1) / speed)).toNat =
      fadingSlots q.toNat speed.toNat len.toNat := by
    unfold fadingSlots
    by_cases h : speed = 0
    · simp [h]
    have pos : speed.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
    have one : (1 : UInt64).toNat = 1 := rfl
    have both : (q + speed).toNat = q.toNat + speed.toNat := add_toNat (by omega)
    rw [ite_eq_right h, ite_eq_right pos, least_toNat, UInt64.toNat_div, sub_toNat (by omega), both, one]
  rw [sum_fade]
  unfold Impl.Funding.area
  dsimp only
  generalize (if speed = 0 then len else least len ((q + speed - 1) / speed)) = n at count ⊢
  rw [← count]
  have short : n.toNat ≤ 720000 := by
    rw [count]
    unfold fadingSlots
    split <;> omega
  have most : speed.toNat * n.toNat ≤ 2 * 10 ^ 12 := by
    cases h : n.toNat with
    | zero => simp
    | succ k =>
      have := before_zero (q := q.toNat) (s := speed.toNat) (len := len.toNat) (j := k) (by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega
  have whole : q.toNat * n.toNat ≤ 10 ^ 12 * 720000 := Nat.mul_le_mul hq short
  have faded : speed.toNat * n.toNat * (n.toNat - 1) ≤ 2 * 10 ^ 12 * 720000 := Nat.mul_le_mul most (by omega)
  have half : speed.toNat * n.toNat * (n.toNat - 1) / 2 ≤ q.toNat * n.toNat := by
    have twice := sum_above q.toNat speed.toNat n.toNat (fun j h => before_zero (len := len.toNat) (by omega))
    omega
  have qn : (q * n).toNat = q.toNat * n.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have sn : (speed * n).toNat = speed.toNat * n.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have snn : (speed * n * (n - 1)).toNat = speed.toNat * n.toNat * (n.toNat - 1) := by
    rw [UInt64.toNat_mul, sn]
    by_cases zero : n.toNat = 0
    · simp [zero]
    have one : (1 : UInt64).toNat = 1 := rfl
    rw [sub_toNat (by omega), one, Nat.mod_eq_of_lt (by omega)]
  have halved : (speed * n * (n - 1) / 2).toNat = speed.toNat * n.toNat * (n.toNat - 1) / 2 := by
    rw [UInt64.toNat_div, snn]
    rfl
  rw [sub_toNat (by omega), qn, halved]

/-! ### What is owed -/

/-- What the invariant of a market says of what is owed. -/
def Bounded (m : Rec.Market) : Prop :=
  (Audit.Funding.premium m).natAbs ≤ Audit.Funding.top m ∧
  (Audit.Funding.owed m).natAbs ≤ Audit.Funding.top m * (SLOTS_PER_8H.toNat * 10 +
    min (SLOTS_PER_8H.toNat * 10) (m.premiumSlot.toNat - m.lastOracleSlot.toNat))

/-- The sizes of the slots that have not been charged yet. -/
def added (m : Rec.Market) (slot : Nat) : Nat :=
  let from' := max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat
  ((List.range' from' (Audit.Funding.counted m slot - m.premiumSlot.toNat - from')).map (Audit.Funding.size m)).sum

theorem owedAt_added (m : Rec.Market) (slot : Nat) :
    Audit.Funding.owedAt m slot = Audit.Funding.owed m + (Audit.Funding.premium m).sign * added m slot := rfl

theorem sum_le (l : List Nat) (f : Nat → Nat) (b : Nat) (h : ∀ j, f j ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Every counted slot adds at most the premium. -/
theorem added_le (m : Rec.Market) (slot : Nat) : added m slot ≤
    (Audit.Funding.counted m slot - max m.lastOracleSlot.toNat m.premiumSlot.toNat) *
      (Audit.Funding.premium m).natAbs := by
  refine Nat.le_trans (sum_le _ _ (Audit.Funding.premium m).natAbs (fun j => by unfold Audit.Funding.size; omega)) ?_
  rw [List.length_range']
  exact Nat.mul_le_mul_right _ (by omega)

/-- **A trade keeps the invariant**: what is owed at `slot` is within the bound for a premium set at `slot`. -/
theorem owedAt_bound (m : Rec.Market) (slot : Nat) (within : Bounded m) (past : m.premiumSlot.toNat ≤ slot) :
    (Audit.Funding.owedAt m slot).natAbs ≤ Audit.Funding.top m * (SLOTS_PER_8H.toNat * 10 +
      min (SLOTS_PER_8H.toNat * 10) (slot - m.lastOracleSlot.toNat)) := by
  obtain ⟨premium, owed⟩ := within
  have more := added_le m slot
  have both : added m slot ≤ Audit.Funding.top m *
      (Audit.Funding.counted m slot - max m.lastOracleSlot.toNat m.premiumSlot.toNat) := by
    rw [Nat.mul_comm (Audit.Funding.top m)]
    exact Nat.le_trans more (Nat.mul_le_mul_left _ premium)
  have slots : min (SLOTS_PER_8H.toNat * 10) (m.premiumSlot.toNat - m.lastOracleSlot.toNat) +
      (Audit.Funding.counted m slot - max m.lastOracleSlot.toNat m.premiumSlot.toNat) ≤
      min (SLOTS_PER_8H.toNat * 10) (slot - m.lastOracleSlot.toNat) := by
    unfold Audit.Funding.counted
    rw [eighty_page]
    omega
  have grown := Nat.mul_le_mul_left (Audit.Funding.top m) slots
  rw [Nat.mul_add] at grown
  rw [Nat.mul_add] at owed ⊢
  rw [owedAt_added]
  refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
  have signed : ((Audit.Funding.premium m).sign * (added m slot : Int)).natAbs ≤ added m slot := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_of_eq (Nat.one_mul _))
    rcases Int.lt_trichotomy (Audit.Funding.premium m) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      decide
    · simp [h]
    · rw [Int.sign_eq_one_of_pos h]
      decide
  omega

/-- The program's `owedAt` on a market is the page's. -/
theorem owedAt_int (m : Rec.Market) (slot : UInt64) (move : m.maxMoveBps.toNat ≤ 1500) (within : Bounded m) :
    ((Impl.Funding.owedAt (Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps))
      m.premiumEwma m.premiumSlot m.fundingOwed m.lastOracleSlot slot).toNat : Int) - PREM_ZERO.toNat =
      Audit.Funding.owedAt m slot.toNat := by
  have z := zero_nat
  have largest := top_le m move
  obtain ⟨premium, owed⟩ := within
  have owedMost : (Audit.Funding.owed m).natAbs ≤ 150000000000 * 1440000 :=
    Nat.le_trans owed (Nat.mul_le_mul largest (by rw [eighty_page]; omega))
  have speedMost : Audit.Funding.speed m ≤ 150000000000 := by
    unfold Audit.Funding.speed
    split
    · omega
    · exact Nat.le_trans (Nat.div_le_self _ _) largest
  have since := excess_toNat m.lastOracleSlot m.premiumSlot
  have last := m.lastOracleSlot.toNat_lt
  have now := slot.toNat_lt
  have counted : (m.lastOracleSlot + least (excess slot m.lastOracleSlot) (SLOTS_PER_8H * 10)).toNat =
      Audit.Funding.counted m slot.toNat := by
    have a : (least (excess slot m.lastOracleSlot) (SLOTS_PER_8H * 10)).toNat =
        min (slot.toNat - m.lastOracleSlot.toNat) 720000 := by
      rw [least_toNat, excess_toNat, eighty_nat]
    unfold Audit.Funding.counted
    rw [eighty_page, add_toNat (by omega), a]
  have len : (excess (excess (m.lastOracleSlot + least (excess slot m.lastOracleSlot) (SLOTS_PER_8H * 10))
      m.premiumSlot) (excess m.lastOracleSlot m.premiumSlot)).toNat =
      Audit.Funding.counted m slot.toNat - m.premiumSlot.toNat -
        (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat) := by
    rw [excess_toNat, excess_toNat, counted, since]
    omega
  have short : Audit.Funding.counted m slot.toNat - m.premiumSlot.toNat -
      (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat) ≤ 720000 := by
    unfold Audit.Funding.counted
    rw [eighty_page]
    omega
  have q : (Impl.Funding.left (Impl.Funding.sizeOf m.premiumEwma)
      (Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps))
      (excess m.lastOracleSlot m.premiumSlot)).toNat = Audit.Funding.size m
        (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat) := by
    rw [left_toNat, sizeOf_toNat, speed_toNat, since]
    unfold Audit.Funding.size
    rw [show m.lastOracleSlot.toNat - m.premiumSlot.toNat =
      max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat by omega]
  have qMost : (Impl.Funding.left (Impl.Funding.sizeOf m.premiumEwma)
      (Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps))
      (excess m.lastOracleSlot m.premiumSlot)).toNat ≤ 150000000000 := by
    rw [q]
    unfold Audit.Funding.size
    omega
  have sum : (Impl.Funding.area (Impl.Funding.left (Impl.Funding.sizeOf m.premiumEwma)
      (Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps))
      (excess m.lastOracleSlot m.premiumSlot))
      (Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps))
      (excess (excess (m.lastOracleSlot + least (excess slot m.lastOracleSlot) (SLOTS_PER_8H * 10))
        m.premiumSlot) (excess m.lastOracleSlot m.premiumSlot))).toNat = added m slot.toNat := by
    rw [area_toNat _ _ _ (by omega) (by rw [speed_toNat]; omega) (by omega), len, q, speed_toNat]
    unfold added
    dsimp only
    rw [List.range'_eq_map_range, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    unfold Audit.Funding.size
    simp only [Function.comp_apply, Nat.mul_add]
    omega
  have most : added m slot.toNat ≤ 720000 * 150000000000 := by
    refine Nat.le_trans (added_le m slot.toNat) (Nat.mul_le_mul ?_ (Nat.le_trans premium largest))
    unfold Audit.Funding.counted
    rw [eighty_page]
    omega
  have field : (m.fundingOwed.toNat : Int) = PREM_ZERO.toNat + Audit.Funding.owed m := by
    unfold Audit.Funding.owed
    omega
  rw [owedAt_added]
  unfold Impl.Funding.owedAt
  dsimp only
  generalize Impl.Funding.area _ _ _ = x at sum ⊢
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h
  · rw [add_toNat (by omega), Int.natCast_add, field, sum]
    by_cases zero : Audit.Funding.premium m = 0
    · have : added m slot.toNat = 0 := by
        have := added_le m slot.toNat
        rw [zero] at this
        simpa using this
      simp [zero, this]
      omega
    · have : 0 < Audit.Funding.premium m := by
        unfold Audit.Funding.premium at zero ⊢
        omega
      rw [Int.sign_eq_one_of_pos this]
      omega
  · have : Audit.Funding.premium m < 0 := by
      unfold Audit.Funding.premium
      omega
    rw [Int.sign_eq_neg_one_of_neg this, sub_toNat (by omega)]
    omega

end Percolator.Core.Proofs.FundingArith
