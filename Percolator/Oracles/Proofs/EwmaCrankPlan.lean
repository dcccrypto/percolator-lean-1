import Percolator.Oracles.Proofs.EwmaCrankSteps

/-!
# Percolator.Oracles.Proofs.EwmaCrankPlan

The price that a crank decides (`Facts`), and what follows from the page: how far one crank can move the mark, that the
mark stays in the range of prices, and that a first mark is exactly the price.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankPlan

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.EwmaOracle
open Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Proofs.AdapterCrank (mulDiv_ok)
open Percolator.Oracles.Proofs.EwmaCrankSteps
open Percolator.Oracles.Proofs.EwmaHandler (ite_min)

/-! ### The whole decision -/

section
variable (x : Facts)

def moveOf : UInt64 := if x.slot == x.mkt.lastSlot + 1 then x.mkt.maxMove >>> 1 else x.mkt.maxMove

/-- The premium that counts, and the slots that count. -/
def premiumOf : UInt64 :=
  let m := x.mkt
  let mag := if m.premium == 0 then 0
    else if m.premium > PREM_ZERO then m.premium - PREM_ZERO else PREM_ZERO - m.premium
  if mag < m.maxMove * 100 * POS_SCALE then mag else m.maxMove * 100 * POS_SCALE

def slotsOf : UInt64 :=
  if x.slot - x.mkt.lastSlot < x.cfg.decay then x.slot - x.mkt.lastSlot else x.cfg.decay

def driftOf (a raw band : UInt64) : UInt64 :=
  let m := x.mkt
  let push := if raw < a then raw else a
  let next := if m.premium > PREM_ZERO then (if push <= MAX_PRICE - m.mark then m.mark + push else MAX_PRICE)
    else (if m.mark > push && m.mark - push > BPS_DEN then m.mark - push else BPS_DEN)
  clampToBand m.mark next x.cfg.lastLive band (m.premium > PREM_ZERO)

def goodOf (limit : UInt64) : Bool := x.feed.fresh && x.feed.price > 0 && x.feed.conf <= limit

def targetOf : UInt64 := if x.feed.price < BPS_DEN then BPS_DEN else x.feed.price

def outOf (a limit raw band : UInt64) : CrankOut :=
  let next := if goodOf x limit then stepTowardU64 x.mkt.mark (targetOf x) a x.mkt.empty
    else driftOf x a raw band
  ⟨next, if goodOf x limit then Facts.nearest x.cfg.lastLive next (targetOf x) else x.cfg.lastLive,
    if goodOf x limit then x.slot else x.cfg.liveSlot⟩

/-- What is due of `per`: the program counts up to now and up to the last crank. -/
def Due (per raw : UInt64) : Prop := ∃ stop upTo before,
  (DslArith.checkedAdd (x.mkt.lastSlot % x.cfg.horizon) (slotsOf x)).eval = .ok stop ∧
  (Scalar.mulDiv per stop x.cfg.horizon).eval = .ok upTo ∧
  (Scalar.mulDiv per (x.mkt.lastSlot % x.cfg.horizon) x.cfg.horizon).eval = .ok before ∧ raw = upTo - before

/-- The products of the decision. -/
structure Products (a limit per raw band : UInt64) : Prop where
  isAllowed : (Scalar.mulDiv x.mkt.mark (moveOf x) BPS_DEN).eval = .ok a
  isLimit : (Scalar.mulDiv x.feed.price x.cfg.maxConf BPS_DEN).eval = .ok limit
  isPer : (Scalar.mulDiv x.mkt.mark (premiumOf x) PREM_FULL).eval = .ok per
  isRaw : Due x per raw
  isBand : (Scalar.mulDiv x.cfg.lastLive x.cfg.band.toUInt64 BPS_DEN).eval = .ok band

/-- The five checks of the decision. -/
structure Checks (a limit raw band : UInt64) : Prop where
  market : ((x.mkt.mark == 0 || x.mkt.mark >= BPS_DEN) && x.mkt.mark <= MAX_PRICE &&
    x.mkt.maxMove >= 2 && x.mkt.maxMove <= BPS_DEN) = true
  first  : (x.mkt.mark != 0 || (x.mkt.empty && x.feed.price >= BPS_DEN)) = true
  once   : decide (x.slot > x.mkt.lastSlot) = true
  moves  : (goodOf x limit || (!x.mkt.empty && x.cfg.lastLive != 0 && driftOf x a raw band != x.mkt.mark &&
    decide (x.slot - x.cfg.liveSlot <= x.cfg.maxDrift))) = true
  above  : (!goodOf x limit || x.feed.price >= BPS_DEN || x.mkt.mark != BPS_DEN) = true

theorem plan_iff {o : CrankOut} : x.decides = .ok o ↔
    ∃ a limit per raw band, Products x a limit per raw band ∧ Checks x a limit raw band ∧
      outOf x a limit raw band = o := by
  unfold Facts.decides crankPlan
  constructor
  · intro h
    obtain ⟨_, market, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, first, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, once, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨a, h1, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨limit, h2, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨per, h3, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨stop, h4, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨upTo, h6, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨before, h7, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨band, h5, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, moves, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, above, h⟩ := Scalar.eval_ok_bind.mp h
    exact ⟨a, limit, per, _, band, ⟨h1, h2, h3, ⟨stop, upTo, before, h4, h6, h7, rfl⟩, h5⟩,
      ⟨Scalar.eval_ok_require.mp market, Scalar.eval_ok_require.mp first,
        Scalar.eval_ok_require.mp once, Scalar.eval_ok_require.mp moves, Scalar.eval_ok_require.mp above⟩,
      Scalar.eval_ok_pure.mp h⟩
  · rintro ⟨a, limit, per, _, band, ⟨h1, h2, h3, ⟨stop, upTo, before, h4, h6, h7, rfl⟩, h5⟩,
      ⟨market, first, once, moves, above⟩, is⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr market, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr first, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr once, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨a, h1, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨limit, h2, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨per, h3, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨stop, h4, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨upTo, h6, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨before, h7, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨band, h5, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr moves, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr above, ?_⟩
    exact Scalar.eval_ok_pure.mpr is

variable {x}

theorem allowed_eq {a limit per raw band : UInt64} (p : Products x a limit per raw band) : a.toNat = x.allowed := by
  rw [mulDiv_ok p.isAllowed, bps_nat]
  unfold Facts.allowed moveOf
  simp only [beq_iff_eq]
  split
  · rw [UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  · rfl

theorem good_iff {a limit per raw band : UInt64} (p : Products x a limit per raw band) :
    goodOf x limit = true ↔ x.Good := by
  have limit_ : limit.toNat = x.feed.price.toNat * x.cfg.maxConf.toNat / 10000 := mulDiv_ok p.isLimit
  unfold goodOf Facts.Good
  simp [Bool.and_eq_true, UInt64.le_iff_toNat_le, limit_, and_assoc]

theorem target_eq : targetOf x = max x.feed.price BPS_DEN := by
  unfold targetOf
  change _ = if x.feed.price ≤ BPS_DEN then BPS_DEN else x.feed.price
  by_cases h1 : x.feed.price < BPS_DEN
  · rw [ite_eq_left h1, ite_eq_left (UInt64.le_of_lt h1)]
  · rw [ite_eq_right h1]
    split
    · rename_i h2
      exact UInt64.le_antisymm h2 (UInt64.not_lt.mp h1)
    · rfl

/-- The cap on the premium, in parts of `PREM_FULL`. -/
theorem cap {m : UInt64} (small : m ≤ BPS_DEN) :
    (m * 100 * POS_SCALE).toNat = m.toNat * PREM_FULL.toNat / 10000 := by
  have := UInt64.le_iff_toNat_le.mp small
  rw [bps_nat] at this
  rw [UInt64.toNat_mul, UInt64.toNat_mul, show (100 : UInt64).toNat = 100 from rfl,
    show POS_SCALE.toNat = 1000000 by decide, show PREM_FULL.toNat = 1000000000000 by decide]
  omega

theorem premium_eq (small : x.mkt.maxMove ≤ BPS_DEN) (some_ : x.mkt.premium ≠ 0) : (premiumOf x).toNat =
    min ((x.mkt.premium.toNat - PREM_ZERO.toNat) + (PREM_ZERO.toNat - x.mkt.premium.toNat))
      (x.mkt.maxMove.toNat * PREM_FULL.toNat / 10000) := by
  have most := cap small
  unfold premiumOf
  dsimp only
  rw [ite_min, most, ite_eq_right (by simpa using some_)]
  congr 1
  split
  · rename_i h
    have := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]
    omega
  · rename_i h
    have := mt UInt64.lt_iff_toNat_lt.mpr h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega

theorem slots_eq (later : x.mkt.lastSlot < x.slot) : (slotsOf x).toNat =
    min (x.slot.toNat - x.mkt.lastSlot.toNat) x.cfg.decay.toNat := by
  unfold slotsOf
  rw [ite_min, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt later)]

theorem due_eq {per raw : UInt64} (later : x.mkt.lastSlot < x.slot) (due : Due x per raw) : raw.toNat =
    per.toNat * (x.mkt.lastSlot.toNat % x.cfg.horizon.toNat +
      min (x.slot.toNat - x.mkt.lastSlot.toNat) x.cfg.decay.toNat) / x.cfg.horizon.toNat -
    per.toNat * (x.mkt.lastSlot.toNat % x.cfg.horizon.toNat) / x.cfg.horizon.toNat := by
  obtain ⟨stop, upTo, before, h1, h2, h3, rfl⟩ := due
  have stop_ := (DslArith.checkedAdd_exact h1).2.2
  rw [slots_eq later, UInt64.toNat_mod] at stop_
  have up := mulDiv_ok h2
  have low := mulDiv_ok h3
  rw [stop_] at up
  rw [UInt64.toNat_mod] at low
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ?_), up, low]
  rw [up, low]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

/-- The program's drift is the one of the page. -/
theorem drift_eq {a limit per raw band : UInt64} (p : Products x a limit per raw band)
    (low : BPS_DEN ≤ x.mkt.mark) (high : x.mkt.mark ≤ MAX_PRICE) (small : x.mkt.maxMove ≤ BPS_DEN)
    (later : x.mkt.lastSlot < x.slot) : (driftOf x a raw band).toNat = x.drift := by
  have hB := bps_nat
  have low' := UInt64.le_iff_toNat_le.mp low
  have band_ : band.toNat = x.cfg.lastLive.toNat * x.cfg.band.toNat / 10000 := by
    rw [mulDiv_ok p.isBand, bps_nat, UInt16.toNat_toUInt64]
  have per_ : per.toNat = x.mkt.mark.toNat * (premiumOf x).toNat / PREM_FULL.toNat := mulDiv_ok p.isPer
  have raw_ := due_eq later p.isRaw
  unfold driftOf Facts.drift
  dsimp only
  generalize pushed : (if raw < a then raw else a) = push
  by_cases none_ : x.mkt.premium = 0
  · have zero : push.toNat = 0 := by
      have : (premiumOf x).toNat = 0 := by
        unfold premiumOf
        dsimp only
        rw [none_]
        rw [ite_min]
        simp
      rw [this] at per_
      rw [per_] at raw_
      rw [← pushed, ite_min, raw_]
      simp
    have up : ¬ x.mkt.premium > PREM_ZERO := by
      rw [none_]
      decide
    simp only [up, decide_false, ite_false, ite_eq_left none_]
    have next := downCand_toNat x.mkt.mark push
    rw [clamp_down _ _ _ _ (.inl (by omega)) low, next]
    omega
  · rw [ite_eq_right none_]
    have push_ : push.toNat = x.push := by
      unfold Facts.push Facts.due Facts.perHorizon
      rw [← pushed, ite_min, raw_, per_, premium_eq small none_, allowed_eq p]
      exact Nat.min_comm _ _
    by_cases up : PREM_ZERO < x.mkt.premium
    · simp only [gt_iff_lt, up, decide_true, ite_true]
      have next := upCand_toNat (n := push) high
      have above : x.mkt.mark ≤ MAX_PRICE → x.mkt.mark ≤
          (if push <= MAX_PRICE - x.mkt.mark then x.mkt.mark + push else MAX_PRICE) := fun high =>
        UInt64.le_iff_toNat_le.mpr (by
          have := UInt64.le_iff_toNat_le.mp high
          rw [next]
          omega)
      rw [clamp_up _ _ _ _ above high, next, push_, band_]
      omega
    · simp only [gt_iff_lt, up, decide_false, ite_false]
      have next := downCand_toNat x.mkt.mark push
      rw [clamp_down _ _ _ _ (.inl (Nat.le_trans (Nat.le_of_eq next) (by omega))) low, next, push_, band_]
      omega

theorem checks_iff {a limit per raw band : UInt64} (p : Products x a limit per raw band) :
    Checks x a limit raw band ↔ x.Takes := by
  have good := good_iff p
  have moves (market : x.mkt.mark ≤ MAX_PRICE ∧ x.mkt.maxMove ≤ BPS_DEN ∧ x.mkt.lastSlot < x.slot)
      (mark : x.mkt.empty = false → BPS_DEN ≤ x.mkt.mark) :
      (goodOf x limit || (!x.mkt.empty && x.cfg.lastLive != 0 && driftOf x a raw band != x.mkt.mark &&
        decide (x.slot - x.cfg.liveSlot <= x.cfg.maxDrift))) = true ↔
      x.Good ∨ x.mkt.empty = false ∧ x.cfg.lastLive ≠ 0 ∧ x.Recent ∧ x.drift ≠ x.mkt.mark.toNat := by
    rw [Bool.or_eq_true, good]
    refine or_congr_right ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq, and_assoc]
    refine and_congr_right fun held => and_congr_right fun _ => Iff.trans ?_ and_comm
    refine and_congr_left' (not_congr ?_)
    rw [← drift_eq p (mark held) market.1 market.2.1 market.2.2, UInt64.toNat_inj]
  have floor : (!goodOf x limit || x.feed.price >= BPS_DEN || x.mkt.mark != BPS_DEN) = true ↔
      (x.Good → x.mkt.mark = BPS_DEN → BPS_DEN ≤ x.feed.price) := by
    rw [← good]
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq, ge_iff_le]
    constructor
    · rintro ((no | le) | ne) yes at_
      · exact absurd (no.symm.trans yes) (by decide)
      · exact le
      · exact absurd at_ ne
    · intro h
      by_cases yes : goodOf x limit = true
      · by_cases at_ : x.mkt.mark = BPS_DEN
        · exact .inl (.inr (h yes at_))
        · exact .inr at_
      · exact .inl (.inl (Bool.eq_false_iff.mpr yes))
  constructor
  · rintro ⟨market, first, once, last, above⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, ge_iff_le,
      gt_iff_lt] at market first once
    obtain ⟨⟨⟨known, high⟩, two⟩, small⟩ := market
    have mark : x.mkt.mark = 0 ∧ x.mkt.empty = true ∧ BPS_DEN ≤ x.feed.price ∨
        BPS_DEN ≤ x.mkt.mark := by
      rcases known with zero | big
      · exact .inl ⟨zero, first.resolve_left fun n => n zero⟩
      · exact .inr big
    refine ⟨once, high, two, small, mark, (moves ⟨high, small, once⟩ fun held => ?_).mp last, floor.mp above⟩
    exact mark.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2.1)
  · rintro ⟨once, high, two, small, mark, last, above⟩
    refine ⟨?_, ?_, decide_eq_true once, (moves ⟨high, small, once⟩ fun held => ?_).mpr last,
      floor.mpr above⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le]
      exact ⟨⟨⟨mark.imp And.left id, high⟩, two⟩, small⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, ge_iff_le]
      rcases mark with zero | big
      · exact .inr zero.2
      · refine .inl fun zero => ?_
        rw [zero] at big
        exact absurd big (by decide)
    · exact mark.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2.1)
end

/-! ### The sentences -/

theorem thePrice : ThePrice := by
  intro x o h
  obtain ⟨a, limit, per, raw, band, p, checks, rfl⟩ := (plan_iff x).mp h
  have takes := (checks_iff p).mp checks
  have good := good_iff p
  refine ⟨takes, fun g => ?_, fun g => ?_⟩
  · have yes : goodOf x limit = true := good.mpr g
    unfold outOf
    simp only [yes, ite_true, target_eq, and_true]
    exact goesTo x _ a (allowed_eq p)
  · have no : goodOf x limit = false := Bool.eq_false_iff.mpr fun h => g (good.mp h)
    unfold outOf
    simp only [no, Bool.false_eq_true, ite_false, and_true]
    obtain ⟨once, high, _, small, mark, last, _⟩ := takes
    have held := (last.resolve_left g).1
    exact drift_eq p (mark.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2.1)) high small once

/-- A product that fits. -/
theorem mulDiv_some {a b d : UInt64} (some_ : d ≠ 0) (fits : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ r, (Scalar.mulDiv a b d).eval = .ok r := by
  refine ⟨UInt64.ofNat (a.toNat * b.toNat / d.toNat), ?_⟩
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then
    Except.ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) else .error Err.arithmeticOverflow) = _
  rw [ite_eq_left ⟨some_, fits⟩]

theorem share_le {a b d : Nat} (le : b ≤ d) : a * b / d ≤ a :=
  Nat.div_le_of_le_mul (Nat.mul_comm d a ▸ Nat.mul_le_mul_left a le)

theorem products {x : Facts} (range : x.InRange) (takes : x.Takes) :
    ∃ a limit per raw band, Products x a limit per raw band := by
  obtain ⟨conf, horizon, far, decay, last⟩ := range
  obtain ⟨_, high, _, small, _⟩ := takes
  have conf := UInt64.le_iff_toNat_le.mp conf
  have last := UInt64.le_iff_toNat_le.mp last
  have high := UInt64.le_iff_toNat_le.mp high
  have most := cap small
  have small := UInt64.le_iff_toNat_le.mp small
  rw [show MAX_PRICE.toNat = 1000000000000 by decide] at last high
  have bps := bps_nat
  have move : (moveOf x).toNat ≤ x.mkt.maxMove.toNat := by
    unfold moveOf
    split
    · rw [UInt64.toNat_shiftRight]
      exact Nat.shiftRight_le _ _
    · exact Nat.le_refl _
  have premium : (premiumOf x).toNat ≤ PREM_FULL.toNat := by
    unfold premiumOf
    dsimp only
    rw [ite_min, most, show PREM_FULL.toNat = 1000000000000 by decide]
    omega
  have slots : (slotsOf x).toNat < 65536 := by
    unfold slotsOf
    rw [ite_min]
    omega
  obtain ⟨a, ha⟩ := mulDiv_some (a := x.mkt.mark) (b := moveOf x) (d := BPS_DEN) (by decide)
    (Nat.lt_of_le_of_lt (share_le (by omega)) x.mkt.mark.toNat_lt)
  obtain ⟨limit, hl⟩ := mulDiv_some (a := x.feed.price) (b := x.cfg.maxConf) (d := BPS_DEN) (by decide)
    (Nat.lt_of_le_of_lt (share_le conf) x.feed.price.toNat_lt)
  obtain ⟨per, hp⟩ := mulDiv_some (a := x.mkt.mark) (b := premiumOf x) (d := PREM_FULL) (by decide)
    (Nat.lt_of_le_of_lt (share_le premium) x.mkt.mark.toNat_lt)
  have per_ : per.toNat ≤ 1000000000000 := by
    rw [mulDiv_ok hp]
    exact Nat.le_trans (share_le premium) high
  have far := UInt64.le_iff_toNat_le.mp far
  have start : (x.mkt.lastSlot % x.cfg.horizon).toNat ≤ MAX_MARK_HORIZON_SLOTS.toNat := by
    rw [UInt64.toNat_mod]
    exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero fun z => horizon (UInt64.toNat_inj.mp z)))) far
  have most_ : MAX_MARK_HORIZON_SLOTS.toNat = 10000000 := by decide
  have sum : (x.mkt.lastSlot % x.cfg.horizon).toNat + (slotsOf x).toNat < 2 ^ 64 := by omega
  have added : (DslArith.checkedAdd (x.mkt.lastSlot % x.cfg.horizon) (slotsOf x)).eval =
      .ok (x.mkt.lastSlot % x.cfg.horizon + slotsOf x) := ite_eq_left sum
  have stop := (DslArith.checkedAdd_exact added).2.2
  have fits {b : UInt64} (le : b.toNat ≤ 11000000) : per.toNat * b.toNat / x.cfg.horizon.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt (Nat.mul_le_mul per_ le) (by decide))
  obtain ⟨upTo, h1⟩ := mulDiv_some (a := per) (b := x.mkt.lastSlot % x.cfg.horizon + slotsOf x) horizon
    (fits (by omega))
  obtain ⟨before, h2⟩ := mulDiv_some (a := per) (b := x.mkt.lastSlot % x.cfg.horizon) horizon (fits (by omega))
  obtain ⟨band, hb⟩ := mulDiv_some (a := x.cfg.lastLive) (b := x.cfg.band.toUInt64) (d := BPS_DEN) (by decide)
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by
      rw [UInt16.toNat_toUInt64]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul last (Nat.le_of_lt x.cfg.band.toNat_lt)) (by decide)))
  exact ⟨a, limit, per, _, band, ha, hl, hp, ⟨_, upTo, before, added, h1, h2, rfl⟩, hb⟩

theorem alwaysWhenItCan : AlwaysWhenItCan := fun x range takes => by
  obtain ⟨a, limit, per, raw, band, p⟩ := products range takes
  exact ⟨_, (plan_iff x).mpr ⟨a, limit, per, raw, band, p, (checks_iff p).mpr takes, rfl⟩⟩

section
variable {x : Facts} {o : CrankOut} (decided : x.decides = .ok o)
include decided

theorem mark_of_held (held : x.mkt.empty = false) : BPS_DEN ≤ x.mkt.mark :=
  (thePrice x o decided).1.2.2.2.2.1.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2.1)

theorem allowed_pos (held : x.mkt.empty = false) : 1 ≤ x.allowed := by
  have low := UInt64.le_iff_toNat_le.mp (mark_of_held decided held)
  have two : 2 ≤ x.mkt.maxMove.toNat := UInt64.le_iff_toNat_le.mp (thePrice x o decided).1.2.2.1
  rw [bps_nat] at low
  have some_ : 1 ≤ (if x.slot = x.mkt.lastSlot + 1 then x.mkt.maxMove.toNat / 2 else x.mkt.maxMove.toNat) := by
    split
    all_goals omega
  unfold Facts.allowed
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_trans (by decide) (Nat.mul_le_mul low some_))

/-- **The mark stays between $0.01 and `MAX_PRICE`,** as long as the feed's price does. -/
theorem inRange (feed : x.feed.fresh = true → x.feed.price ≤ MAX_PRICE) : BPS_DEN ≤ o.mark ∧ o.mark ≤ MAX_PRICE := by
  obtain ⟨⟨_, high, _, _, _, moves, _⟩, good, down⟩ := thePrice x o decided
  have held := mark_of_held decided
  have high := UInt64.le_iff_toNat_le.mp high
  have order : BPS_DEN.toNat ≤ MAX_PRICE.toNat := by decide
  suffices BPS_DEN.toNat ≤ o.mark.toNat ∧ o.mark.toNat ≤ MAX_PRICE.toNat from
    ⟨UInt64.le_iff_toNat_le.mpr this.1, UInt64.le_iff_toNat_le.mpr this.2⟩
  have steps : ∀ t : UInt64, x.GoesTo t o.mark → BPS_DEN.toNat ≤ t.toNat → t.toNat ≤ MAX_PRICE.toNat →
      BPS_DEN.toNat ≤ o.mark.toNat ∧ o.mark.toNat ≤ MAX_PRICE.toNat := by
    intro t goes h1 h2
    unfold Facts.GoesTo at goes
    dsimp only at goes
    split at goes
    · omega
    · rename_i some_
      have := UInt64.le_iff_toNat_le.mp (held (Bool.eq_false_iff.mpr some_))
      split at goes
      all_goals omega
  by_cases g : x.Good
  · have top := UInt64.le_iff_toNat_le.mp (feed g.1)
    have larger : (max x.feed.price BPS_DEN).toNat = max x.feed.price.toNat BPS_DEN.toNat := by
      change (if x.feed.price ≤ BPS_DEN then BPS_DEN else x.feed.price).toNat = _
      split
      · rename_i h
        have := UInt64.le_iff_toNat_le.mp h
        omega
      · rename_i h
        have := mt UInt64.le_iff_toNat_le.mpr h
        omega
    exact steps _ (good g).1 (by omega) (by omega)
  · have low := UInt64.le_iff_toNat_le.mp (held (moves.resolve_left g).1)
    rw [(down g).1]
    unfold Facts.drift
    dsimp only
    split
    · omega
    split
    all_goals omega

/-- **A market without a price gets exactly the price of the feed.** -/
theorem firstPrice (none_ : x.mkt.mark = 0) : x.Good ∧ BPS_DEN ≤ x.feed.price ∧ o.mark = x.feed.price := by
  obtain ⟨⟨_, _, _, _, mark, moves, _⟩, good, _⟩ := thePrice x o decided
  obtain ⟨_, empty, low⟩ := mark.resolve_right fun low => by
    rw [none_] at low
    exact absurd low (by decide)
  have g := moves.resolve_right fun d => Bool.noConfusion (empty.symm.trans d.1)
  have at_ := (good g).1
  unfold Facts.GoesTo at at_
  dsimp only at at_
  rw [ite_eq_left empty] at at_
  refine ⟨g, low, (UInt64.toNat_inj.mp at_).trans ?_⟩
  change (if x.feed.price ≤ BPS_DEN then BPS_DEN else x.feed.price) = x.feed.price
  split
  · exact UInt64.le_antisymm low (by assumption)
  · rfl

/-- **One crank moves the mark by at most `allowed`,** in a market with open positions. -/
theorem stepBounded (held : x.mkt.empty = false) :
    o.mark.toNat ≤ x.mkt.mark.toNat + x.allowed ∧ x.mkt.mark.toNat ≤ o.mark.toNat + x.allowed := by
  obtain ⟨_, good, down⟩ := thePrice x o decided
  have steps {t : UInt64} (goes : x.GoesTo t o.mark) :
      o.mark.toNat ≤ x.mkt.mark.toNat + x.allowed ∧ x.mkt.mark.toNat ≤ o.mark.toNat + x.allowed := by
    unfold Facts.GoesTo at goes
    dsimp only at goes
    rw [ite_eq_right (Bool.eq_false_iff.mp held)] at goes
    split at goes
    all_goals omega
  by_cases g : x.Good
  · exact steps (good g).1
  · have near : x.push ≤ x.allowed := Nat.min_le_left _ _
    rw [(down g).1]
    unfold Facts.drift
    dsimp only
    split
    · omega
    split
    all_goals omega
end

theorem nearest_same (p b : UInt64) : Facts.nearest p b p = p := by
  change (if (if b ≤ p then b else p) ≤ (if p ≤ (if b ≤ p then p else b) then p else (if b ≤ p then p else b))
    then (if p ≤ (if b ≤ p then p else b) then p else (if b ≤ p then p else b)) else (if b ≤ p then b else p)) = p
  by_cases h : b ≤ p
  · simp only [ite_eq_left h, ite_eq_left (UInt64.le_refl p)]
  · have up : p ≤ b := UInt64.le_of_lt (UInt64.not_le.mp h)
    simp only [ite_eq_right h, ite_eq_left up, ite_eq_left (UInt64.le_refl p)]

theorem flatFeedStays : FlatFeedStays := by
  intro x o h same
  obtain ⟨a, limit, per, raw, band, _, _, rfl⟩ := (plan_iff x).mp h
  unfold outOf
  dsimp only
  split
  · rw [target_eq, ← same, nearest_same]
  · rfl

theorem neverStuck : NeverStuck := by
  intro x o decided held
  obtain ⟨_, good, _⟩ := thePrice x o decided
  have some_ := allowed_pos decided held
  have low := UInt64.le_iff_toNat_le.mp (mark_of_held decided held)
  have moves {t : UInt64} (goes : x.GoesTo t o.mark) (away : x.mkt.mark ≠ t) : o.mark ≠ x.mkt.mark := by
    intro same
    have : x.mkt.mark.toNat ≠ t.toNat := fun c => away (UInt64.toNat_inj.mp c)
    rw [bps_nat] at low
    unfold Facts.GoesTo at goes
    dsimp only at goes
    rw [ite_eq_right (Bool.eq_false_iff.mp held), same] at goes
    split at goes
    all_goals omega
  exact fun g => moves (good g).1

/-- The second wait starts where the first one ended in its stretch, and whole stretches give whole `p`. -/
theorem phase_add (p h a d1 d2 : Nat) :
    (p * (a + d1) / h - p * a / h) + (p * ((a + d1) % h + d2) / h - p * ((a + d1) % h) / h) =
      p * (a + (d1 + d2)) / h - p * a / h := by
  rcases Nat.eq_zero_or_pos h with z | pos
  · simp [z]
  have shift : ∀ e, p * (a + d1 + e) / h = p * ((a + d1) % h + e) / h + p * ((a + d1) / h) := by
    intro e
    have split : a + d1 + e = ((a + d1) % h + e) + h * ((a + d1) / h) := by
      have := Nat.mod_add_div (a + d1) h
      omega
    rw [split, Nat.mul_add, show p * (h * ((a + d1) / h)) = p * ((a + d1) / h) * h by
      rw [Nat.mul_comm h, Nat.mul_assoc], Nat.add_mul_div_right _ _ pos]
  have first := shift 0
  simp only [Nat.add_zero] at first
  have second := shift d2
  rw [← Nat.add_assoc a, first, second]
  have m1 : p * a / h ≤ p * (a + d1) / h := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  have m2 : p * ((a + d1) % h) / h ≤ p * ((a + d1) % h + d2) / h :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  omega

theorem cranksAddUp : CranksAddUp := by
  intro x s t u hst htu waits
  have st := UInt64.le_iff_toNat_le.mp hst
  have tu := UInt64.le_iff_toNat_le.mp htu
  have d1 : min (t.toNat - s.toNat) x.cfg.decay.toNat = t.toNat - s.toNat := by omega
  have d2 : min (u.toNat - t.toNat) x.cfg.decay.toNat = u.toNat - t.toNat := by omega
  have d3 : min (u.toNat - s.toNat) x.cfg.decay.toNat = (t.toNat - s.toNat) + (u.toNat - t.toNat) := by omega
  have next : t.toNat % x.cfg.horizon.toNat =
      (s.toNat % x.cfg.horizon.toNat + (t.toNat - s.toNat)) % x.cfg.horizon.toNat := by
    rw [Nat.mod_add_mod]
    congr 1
    omega
  unfold Facts.due
  simp only [Facts.between, Facts.perHorizon, d1, d2, d3, next]
  exact phase_add _ _ _ _ _

end Percolator.Oracles.Proofs.EwmaCrankPlan
