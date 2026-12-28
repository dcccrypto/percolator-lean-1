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

/-- The funding owed, without its sign. -/
def magOf : UInt64 :=
  let m := x.mkt
  if m.owed == 0 then 0 else if m.owed > PREM_ZERO then m.owed - PREM_ZERO else PREM_ZERO - m.owed

def driftOf (a raw band : UInt64) : UInt64 :=
  let m := x.mkt
  let push := if raw < a then raw else a
  let next := if m.owed > PREM_ZERO then (if push <= MAX_PRICE - m.mark then m.mark + push else MAX_PRICE)
    else (if m.mark > push && m.mark - push > BPS_DEN then m.mark - push else BPS_DEN)
  clampToBand m.mark next x.cfg.lastLive band (m.owed > PREM_ZERO)

def goodOf (limit : UInt64) : Bool := x.feed.fresh && x.feed.price > 0 && x.feed.conf <= limit

def targetOf : UInt64 := if x.feed.price < BPS_DEN then BPS_DEN else x.feed.price

def outOf (a limit most raw band : UInt64) : CrankOut :=
  let next := if goodOf x limit then stepTowardU64 x.mkt.mark (targetOf x) a x.mkt.empty
    else driftOf x most raw band
  ⟨next, if goodOf x limit then Facts.nearest x.cfg.lastLive next (targetOf x) else x.cfg.lastLive,
    if goodOf x limit then x.slot else x.cfg.liveSlot⟩

/-- The products of the decision. -/
structure Products (a limit units raw most band : UInt64) : Prop where
  isAllowed : (Scalar.mulDiv x.mkt.mark (moveOf x) BPS_DEN).eval = .ok a
  isLimit : (Scalar.mulDiv x.feed.price x.cfg.maxConf BPS_DEN).eval = .ok limit
  isUnits : (Scalar.mulDiv x.mkt.mark (magOf x) (PREM_FULL / K_SCALE * SLOTS_PER_8H)).eval = .ok units
  isRaw : ∃ span, (DslArith.checkedMul K_SCALE x.cfg.horizon).eval = .ok span ∧
    (Scalar.mulDiv units SLOTS_PER_8H span).eval = .ok raw
  isMost : ∃ sum, (DslArith.checkedAdd SLOTS_PER_8H x.cfg.horizon).eval = .ok sum ∧
    (Scalar.mulDiv a SLOTS_PER_8H sum).eval = .ok most
  isBand : (Scalar.mulDiv x.cfg.lastLive x.cfg.band.toUInt64 BPS_DEN).eval = .ok band

/-- The four checks of the decision. -/
structure Checks (limit most raw band : UInt64) : Prop where
  market : ((x.mkt.mark == 0 || x.mkt.mark >= BPS_DEN) && x.mkt.mark <= MAX_PRICE &&
    x.mkt.maxMove >= 2 && x.mkt.maxMove <= BPS_DEN) = true
  first  : (x.mkt.mark != 0 || (x.mkt.empty && x.feed.price >= BPS_DEN)) = true
  once   : decide (x.slot > x.mkt.lastSlot) = true
  moves  : (goodOf x limit || (!x.mkt.empty && x.cfg.lastLive != 0 && driftOf x most raw band != x.mkt.mark &&
    decide (x.slot - x.cfg.liveSlot <= x.cfg.maxDrift))) = true

theorem plan_iff {o : CrankOut} : x.decides = .ok o ↔
    ∃ a limit units raw most band, Products x a limit units raw most band ∧ Checks x limit most raw band ∧
      outOf x a limit most raw band = o := by
  unfold Facts.decides crankPlan
  constructor
  · intro h
    obtain ⟨_, market, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, first, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, once, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨a, h1, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨limit, h2, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨units, h3, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨span, h8, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨raw, h4, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨sum, h6, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨most, h7, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨band, h5, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, moves, h⟩ := Scalar.eval_ok_bind.mp h
    exact ⟨a, limit, units, raw, most, band, ⟨h1, h2, h3, ⟨span, h8, h4⟩, ⟨sum, h6, h7⟩, h5⟩,
      ⟨Scalar.eval_ok_require.mp market, Scalar.eval_ok_require.mp first,
        Scalar.eval_ok_require.mp once, Scalar.eval_ok_require.mp moves⟩,
      Scalar.eval_ok_pure.mp h⟩
  · rintro ⟨a, limit, units, raw, most, band, ⟨h1, h2, h3, ⟨span, h8, h4⟩, ⟨sum, h6, h7⟩, h5⟩,
      ⟨market, first, once, moves⟩, is⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr market, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr first, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr once, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨a, h1, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨limit, h2, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨units, h3, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨span, h8, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨raw, h4, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨sum, h6, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨most, h7, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨band, h5, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr moves, ?_⟩
    exact Scalar.eval_ok_pure.mpr is

variable {x}

theorem allowed_eq {a limit units raw most band : UInt64} (p : Products x a limit units raw most band) :
    a.toNat = x.allowed := by
  rw [mulDiv_ok p.isAllowed, bps_nat]
  unfold Facts.allowed moveOf
  simp only [beq_iff_eq]
  split
  · rw [UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  · rfl

theorem good_iff {a limit units raw most band : UInt64} (p : Products x a limit units raw most band) :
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

theorem mag_eq (some_ : x.mkt.owed ≠ 0) : (magOf x).toNat = x.owedSize := by
  unfold magOf Facts.owedSize
  dsimp only
  rw [ite_eq_right (by simpa using some_)]
  split
  · rename_i h
    have := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]
    omega
  · rename_i h
    have := mt UInt64.lt_iff_toNat_lt.mpr h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega

/-- The program's index unit is Core's. -/
theorem perUnit_nat : (PREM_FULL / K_SCALE * SLOTS_PER_8H).toNat = Percolator.Core.Audit.Cranks.Price.perUnit := by
  decide

theorem raw_eq {a limit units raw most band : UInt64} (p : Products x a limit units raw most band)
    (some_ : x.mkt.owed ≠ 0) : raw.toNat = x.due := by
  obtain ⟨span, h1, h2⟩ := p.isRaw
  have span_ := (DslArith.checkedMul_exact h1).2.2
  unfold Facts.due Facts.chargeable
  rw [mulDiv_ok h2, span_, mulDiv_ok p.isUnits, perUnit_nat, mag_eq some_]

theorem most_eq {a limit units raw most band : UInt64} (p : Products x a limit units raw most band) :
    most.toNat = x.most := by
  obtain ⟨sum, h1, h2⟩ := p.isMost
  have sum_ := (DslArith.checkedAdd_exact h1).2.2
  unfold Facts.most
  rw [mulDiv_ok h2, sum_, allowed_eq p]

/-- The program's drift is the one of the page. -/
theorem drift_eq {a limit units raw most band : UInt64} (p : Products x a limit units raw most band)
    (low : BPS_DEN ≤ x.mkt.mark) (high : x.mkt.mark ≤ MAX_PRICE) : (driftOf x most raw band).toNat = x.drift := by
  have hB := bps_nat
  have low' := UInt64.le_iff_toNat_le.mp low
  have band_ : band.toNat = x.cfg.lastLive.toNat * x.cfg.band.toNat / 10000 := by
    rw [mulDiv_ok p.isBand, bps_nat, UInt16.toNat_toUInt64]
  unfold driftOf Facts.drift
  dsimp only
  generalize pushed : (if raw < most then raw else most) = push
  by_cases none_ : x.mkt.owed = 0
  · have zero : push.toNat = 0 := by
      have nothing : magOf x = 0 := by
        unfold magOf
        dsimp only
        rw [none_]
        rfl
      have units_ : units.toNat = 0 := by
        rw [mulDiv_ok p.isUnits, nothing]
        simp
      have raw_ : raw.toNat = 0 := by
        obtain ⟨span, _, h2⟩ := p.isRaw
        rw [mulDiv_ok h2, units_]
        simp
      rw [← pushed, ite_min, raw_]
      simp
    have up : ¬ x.mkt.owed > PREM_ZERO := by
      rw [none_]
      decide
    simp only [up, decide_false, ite_false, ite_eq_left none_]
    have next := downCand_toNat x.mkt.mark push
    rw [clamp_down _ _ _ _ (.inl (by omega)) low, next]
    omega
  · rw [ite_eq_right none_]
    have push_ : push.toNat = x.push := by
      unfold Facts.push
      rw [← pushed, ite_min, raw_eq p none_, most_eq p]
      exact Nat.min_comm _ _
    by_cases up : PREM_ZERO < x.mkt.owed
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

theorem checks_iff {a limit units raw most band : UInt64} (p : Products x a limit units raw most band) :
    Checks x limit most raw band ↔ x.Takes := by
  have good := good_iff p
  have moves (high : x.mkt.mark ≤ MAX_PRICE)
      (mark : x.mkt.empty = false → BPS_DEN ≤ x.mkt.mark) :
      (goodOf x limit || (!x.mkt.empty && x.cfg.lastLive != 0 && driftOf x most raw band != x.mkt.mark &&
        decide (x.slot - x.cfg.liveSlot <= x.cfg.maxDrift))) = true ↔
      x.Good ∨ x.mkt.empty = false ∧ x.cfg.lastLive ≠ 0 ∧ x.Recent ∧ x.drift ≠ x.mkt.mark.toNat := by
    rw [Bool.or_eq_true, good]
    refine or_congr_right ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq, and_assoc]
    refine and_congr_right fun held => and_congr_right fun _ => Iff.trans ?_ and_comm
    refine and_congr_left' (not_congr ?_)
    rw [← drift_eq p (mark held) high, UInt64.toNat_inj]
  constructor
  · rintro ⟨market, first, once, last⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, ge_iff_le,
      gt_iff_lt] at market first once
    obtain ⟨⟨⟨known, high⟩, two⟩, small⟩ := market
    have mark : x.mkt.mark = 0 ∧ x.mkt.empty = true ∧ BPS_DEN ≤ x.feed.price ∨
        BPS_DEN ≤ x.mkt.mark := by
      rcases known with zero | big
      · exact .inl ⟨zero, first.resolve_left fun n => n zero⟩
      · exact .inr big
    refine ⟨once, high, two, small, mark, (moves high fun held => ?_).mp last⟩
    exact mark.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2.1)
  · rintro ⟨once, high, two, small, mark, last⟩
    refine ⟨?_, ?_, decide_eq_true once, (moves high fun held => ?_).mpr last⟩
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
  obtain ⟨a, limit, units, raw, most, band, p, checks, rfl⟩ := (plan_iff x).mp h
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
    obtain ⟨_, high, _, _, mark, last⟩ := takes
    have held := (last.resolve_left g).1
    exact drift_eq p (mark.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2.1)) high

/-- A product that fits. -/
theorem mulDiv_some {a b d : UInt64} (some_ : d ≠ 0) (fits : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ r, (Scalar.mulDiv a b d).eval = .ok r := by
  refine ⟨UInt64.ofNat (a.toNat * b.toNat / d.toNat), ?_⟩
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then
    Except.ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) else .error Err.arithmeticOverflow) = _
  rw [ite_eq_left ⟨some_, fits⟩]

theorem share_le {a b d : Nat} (le : b ≤ d) : a * b / d ≤ a :=
  Nat.div_le_of_le_mul (Nat.mul_comm d a ▸ Nat.mul_le_mul_left a le)

theorem most_le (x : Facts) : x.most ≤ x.allowed := share_le (Nat.le_add_right _ _)

/-- `u` index units, at a mark of at most `MAX_PRICE` and `g` premium-slots. -/
theorem units_fit {u g : Nat} (h : u * 7200000000000 ≤ 1000000000000 * g) : u * 72000 ≤ 10000 * g := by
  refine Nat.le_of_mul_le_mul_right (c := 100000000) ?_ (by decide)
  rw [Nat.mul_assoc, Nat.mul_right_comm 10000]
  exact h

theorem products {x : Facts} (range : x.InRange) (takes : x.Takes) :
    ∃ a limit units raw most band, Products x a limit units raw most band := by
  obtain ⟨conf, horizon, far, last⟩ := range
  obtain ⟨_, high, _, small, _⟩ := takes
  have conf := UInt64.le_iff_toNat_le.mp conf
  have last := UInt64.le_iff_toNat_le.mp last
  have high := UInt64.le_iff_toNat_le.mp high
  have small := UInt64.le_iff_toNat_le.mp small
  have far := UInt64.le_iff_toNat_le.mp far
  rw [show MAX_PRICE.toNat = 1000000000000 by decide] at last high
  rw [show MAX_MARK_HORIZON_SLOTS.toNat = 10000000 by decide] at far
  have bps := bps_nat
  have move : (moveOf x).toNat ≤ x.mkt.maxMove.toNat := by
    unfold moveOf
    split
    · rw [UInt64.toNat_shiftRight]
      exact Nat.shiftRight_le _ _
    · exact Nat.le_refl _
  obtain ⟨a, ha⟩ := mulDiv_some (a := x.mkt.mark) (b := moveOf x) (d := BPS_DEN) (by decide)
    (Nat.lt_of_le_of_lt (share_le (by omega)) x.mkt.mark.toNat_lt)
  obtain ⟨limit, hl⟩ := mulDiv_some (a := x.feed.price) (b := x.cfg.maxConf) (d := BPS_DEN) (by decide)
    (Nat.lt_of_le_of_lt (share_le conf) x.feed.price.toNat_lt)
  have unit : (PREM_FULL / K_SCALE * SLOTS_PER_8H).toNat = 7200000000000 := by decide
  obtain ⟨units, hp⟩ := mulDiv_some (a := x.mkt.mark) (b := magOf x) (d := PREM_FULL / K_SCALE * SLOTS_PER_8H)
    (by decide) (Nat.lt_of_le_of_lt (by rw [Nat.mul_comm]; exact share_le (by omega)) (magOf x).toNat_lt)
  have slots : SLOTS_PER_8H.toNat = 72000 := by decide
  have scale : K_SCALE.toNat = 10000 := by decide
  have some_h : x.cfg.horizon.toNat ≠ 0 := fun z => horizon (UInt64.toNat_inj.mp z)
  have fits : K_SCALE.toNat * x.cfg.horizon.toNat < 2 ^ 64 := by
    rw [scale]
    omega
  have timed : (DslArith.checkedMul K_SCALE x.cfg.horizon).eval = .ok (K_SCALE * x.cfg.horizon) := ite_eq_left fits
  have span := (DslArith.checkedMul_exact timed).2.2
  have span_some : K_SCALE * x.cfg.horizon ≠ 0 := fun z => by
    rw [z, scale] at span
    change 0 = _ at span
    omega
  have units_le : units.toNat * 72000 ≤ 10000 * (magOf x).toNat := by
    have whole : units.toNat * 7200000000000 ≤ x.mkt.mark.toNat * (magOf x).toNat := by
      rw [mulDiv_ok hp, unit]
      exact Nat.div_mul_le_self _ _
    exact units_fit (Nat.le_trans whole (Nat.mul_le_mul_right _ high))
  have wide : 10000 ≤ (K_SCALE * x.cfg.horizon).toNat := by
    rw [span, scale]
    omega
  obtain ⟨raw, hr⟩ := mulDiv_some (a := units) (b := SLOTS_PER_8H) (d := K_SCALE * x.cfg.horizon) span_some
    (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (by
      rw [slots]
      exact Nat.le_trans units_le (Nat.mul_le_mul_right _ wide))) (magOf x).toNat_lt)
  have room : SLOTS_PER_8H.toNat + x.cfg.horizon.toNat < 2 ^ 64 := by omega
  have added : (DslArith.checkedAdd SLOTS_PER_8H x.cfg.horizon).eval =
      .ok (SLOTS_PER_8H + x.cfg.horizon) := ite_eq_left room
  have sum := (DslArith.checkedAdd_exact added).2.2
  have some_ : SLOTS_PER_8H + x.cfg.horizon ≠ 0 := fun z => by
    rw [z, slots] at sum
    change 0 = _ at sum
    omega
  obtain ⟨most, hm⟩ := mulDiv_some (a := a) (b := SLOTS_PER_8H) (d := SLOTS_PER_8H + x.cfg.horizon) some_
    (Nat.lt_of_le_of_lt (share_le (by omega)) a.toNat_lt)
  obtain ⟨band, hb⟩ := mulDiv_some (a := x.cfg.lastLive) (b := x.cfg.band.toUInt64) (d := BPS_DEN) (by decide)
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by
      rw [UInt16.toNat_toUInt64]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul last (Nat.le_of_lt x.cfg.band.toNat_lt)) (by decide)))
  exact ⟨a, limit, units, raw, most, band, ha, hl, hp, ⟨_, timed, hr⟩, ⟨_, added, hm⟩, hb⟩

theorem alwaysWhenItCan : AlwaysWhenItCan := fun x range takes => by
  obtain ⟨a, limit, units, raw, most, band, p⟩ := products range takes
  exact ⟨_, (plan_iff x).mpr ⟨a, limit, units, raw, most, band, p, (checks_iff p).mpr takes, rfl⟩⟩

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
  obtain ⟨⟨_, high, _, _, _, moves⟩, good, down⟩ := thePrice x o decided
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
  obtain ⟨⟨_, _, _, _, mark, moves⟩, good, _⟩ := thePrice x o decided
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
  · have near : x.push ≤ x.allowed := Nat.le_trans (Nat.min_le_left _ _) (most_le x)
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
  obtain ⟨a, limit, units, raw, most, band, _, _, rfl⟩ := (plan_iff x).mp h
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

theorem drift_near (x : Facts) :
    (x.drift - x.mkt.mark.toNat) + (x.mkt.mark.toNat - x.drift) ≤ x.push := by
  unfold Facts.drift
  dsimp only
  split
  · omega
  split
  all_goals omega

theorem chargedWithIt : ChargedWithIt := by
  intro x o decided down
  obtain ⟨_, _, drifts⟩ := thePrice x o decided
  dsimp only
  rw [(drifts down).1]
  have near := drift_near x
  generalize (x.drift - x.mkt.mark.toNat) + (x.mkt.mark.toNat - x.drift) = moved at near ⊢
  have slots : SLOTS_PER_8H.toNat = 72000 := by decide
  have scale : K_SCALE.toNat = 10000 := by decide
  have owed : moved * x.cfg.horizon.toNat * 10000 ≤ x.chargeable * 72000 := by
    have le : moved ≤ x.due := Nat.le_trans near (Nat.min_le_right _ _)
    have fits : x.due * (10000 * x.cfg.horizon.toNat) ≤ x.chargeable * 72000 := by
      unfold Facts.due
      rw [slots, scale]
      exact Nat.div_mul_le_self _ _
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_right _ le) fits)
    rw [Nat.mul_assoc, Nat.mul_comm x.cfg.horizon.toNat]
  have within : x.push ≤ x.allowed := Nat.le_trans (Nat.min_le_left _ _) (most_le x)
  have room : x.push * x.cfg.horizon.toNat ≤ (x.allowed - x.push) * 72000 := by
    have fits : x.push * (72000 + x.cfg.horizon.toNat) ≤ x.allowed * 72000 := by
      refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) ?_
      unfold Facts.most
      rw [slots]
      exact Nat.div_mul_le_self _ _
    rw [Nat.mul_add] at fits
    rw [Nat.sub_mul]
    omega
  have beside : moved * x.cfg.horizon.toNat ≤ (x.allowed - moved) * 72000 :=
    Nat.le_trans (Nat.mul_le_mul_right _ near)
      (Nat.le_trans room (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left near _)))
  have room_units := Nat.mul_le_mul_right 10000 beside
  rw [Nat.mul_right_comm (x.allowed - moved) 72000] at room_units
  rw [slots, scale]
  rcases Nat.le_total x.chargeable ((x.allowed - moved) * 10000) with less | less
  · rw [Nat.min_eq_left less]
    exact owed
  · rw [Nat.min_eq_right less]
    exact room_units

end Percolator.Oracles.Proofs.EwmaCrankPlan
