import Percolator.Oracles.Audit.AdapterCrank
import Percolator.Oracles.Proofs.AdapterRead
import Percolator.Oracles.Proofs.AdapterRecord

/-!
# Percolator.Oracles.Proofs.AdapterCrank

The price that a crank decides (`Facts`), and two things that follow from the page: before the first publication of a
feed there is no price, and a first mark is exactly the price.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterCrank

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Oracle
open Percolator.Oracles.Audit.AdapterRecord Percolator.Oracles.Audit.AdapterCrank
open Percolator.Oracles.Proofs.AdapterRead (young)
open Percolator.Oracles.Proofs.AdapterRecord (bps maxp)

theorem mulDiv_ok {a b d r : UInt64} (h : (Scalar.mulDiv a b d).eval = .ok r) :
    r.toNat = a.toNat * b.toNat / d.toNat := by
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then
      Except.ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat))
    else .error Err.arithmeticOverflow) = .ok r at h
  split at h
  · rename_i hc
    cases h
    exact UInt64.toNat_ofNat_of_lt' hc.2
  · cases h

theorem pos : POS_SCALE.toNat = 1000000 := by decide

theorem good_of {x : Facts} {quote : Bool}
    (h : liveNow (x.side quote) (x.pyth quote) x.limits x.now = true) : x.Good quote := by
  simp only [liveNow, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨looked, live⟩, fresh⟩, nz⟩, le⟩, conf⟩, narrow⟩ := h
  have le' := UInt64.le_iff_toNat_le.mp le
  have conf' := UInt64.le_iff_toNat_le.mp conf
  have nz' : (x.side quote).price.toNat ≠ 0 := fun e => nz (UInt64.toNat_inj.mp e)
  rw [maxp] at le'
  rw [bps] at conf'
  have prod : (x.side quote).price.toNat * x.limits.maxConf.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul le' conf') (by decide)
  refine ⟨looked, live, (young _ _ _ _).mp fresh, ⟨by omega, le⟩, ?_⟩
  have h := UInt64.le_iff_toNat_le.mp narrow
  rwa [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, bps] at h

theorem base_of {x : Facts} {b : UInt64}
    (h : (basePrice (x.side false) (x.pyth false) x.average x.limits x.now).eval = .ok b) : x.Base b := by
  unfold basePrice at h
  unfold Facts.Base
  dsimp only
  cases hy : x.limits.hybrid
  · rw [hy] at h
    rw [ite_eq_right (by simp)]
    change (Scalar.bind _ _).eval = .ok b at h
    obtain ⟨_, hr, h⟩ := Scalar.eval_ok_bind.mp h
    exact ⟨good_of (Scalar.eval_ok_require.mp hr), (Scalar.eval_ok_pure.mp h).symm⟩
  · rw [hy] at h
    rw [ite_eq_left rfl]
    change (Scalar.bind _ _).eval = .ok b at h
    obtain ⟨_, hr, h⟩ := Scalar.eval_ok_bind.mp h
    have hr := Scalar.eval_ok_require.mp hr
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, ge_iff_le] at hr
    obtain ⟨⟨⟨looked, nz⟩, past⟩, near⟩ := hr
    exact ⟨looked, (Scalar.eval_ok_pure.mp h).symm, nz, past, near⟩

theorem allowed_nat {x : Facts} {al : UInt64} (ha : (Scalar.mulDiv x.market.mark
    (if x.now.slot == x.market.lastSlot + 1 && x.market.maxMove > 1 then x.market.maxMove >>> 1
      else x.market.maxMove) BPS_DEN).eval = .ok al) :
    al.toNat = x.allowed := by
  rw [mulDiv_ok ha, bps]
  unfold Facts.allowed
  congr 2
  by_cases c : x.now.slot = x.market.lastSlot + 1 ∧ 1 < x.market.maxMove
  · rw [ite_eq_left c, ite_eq_left (by simpa using c), UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  · rw [ite_eq_right c, ite_eq_right (by simpa using c)]

theorem gap_nat (mark target : UInt64) : (if target ≥ mark then target - mark else mark - target).toNat =
    target.toNat - mark.toNat + (mark.toNat - target.toNat) := by
  split
  · rename_i up
    have := UInt64.le_iff_toNat_le.mp up
    rw [UInt64.toNat_sub_of_le _ _ up]
    omega
  · rename_i up
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at up
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega

/-- The refusal of a crank that cannot move, on the words. -/
theorem goes {x : Facts} {target al : UInt64} (hal : al.toNat = x.allowed) :
    ((if target ≥ x.market.mark then target - x.market.mark else x.market.mark - target) == 0 || al != 0) = true ↔
      target = x.market.mark ∨ 0 < x.allowed := by
  have g := gap_nat x.market.mark target
  generalize (if target ≥ x.market.mark then target - x.market.mark else x.market.mark - target) = gap at g ⊢
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ← hal]
  refine or_congr ?_ ?_
  · rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, g, UInt64.toNat_zero]
    omega
  · rw [Ne, ← UInt64.toNat_inj, UInt64.toNat_zero]
    omega

theorem step_goes {x : Facts} {target u : UInt64}
    (h : (step x.market target x.now.slot).eval = .ok u) :
    x.market.empty = true ∨ target = x.market.mark ∨ 0 < x.allowed := by
  unfold step at h
  cases e : x.market.empty
  rotate_left
  · exact .inl rfl
  rw [e] at h
  change (Scalar.bind _ _).eval = .ok u at h
  obtain ⟨al, ha, h⟩ := Scalar.eval_ok_bind.mp h
  dsimp only at h
  obtain ⟨_, hr, -⟩ := Scalar.eval_ok_bind.mp h
  exact .inr ((goes (allowed_nat ha)).mp (Scalar.eval_ok_require.mp hr))

/-- What the market gets, from the step that the program computes. -/
theorem steps {x : Facts} {target u : UInt64}
    (h : (step x.market target x.now.slot).eval = .ok u) : x.Gets target u := by
  unfold step at h
  unfold Facts.Gets
  dsimp only
  cases e : x.market.empty
  rotate_left
  · rw [e] at h
    rw [ite_eq_left rfl]
    exact (Except.ok.inj h).symm
  rw [e] at h
  rw [ite_eq_right (by simp)]
  change (Scalar.bind _ _).eval = .ok u at h
  obtain ⟨al, ha, h⟩ := Scalar.eval_ok_bind.mp h
  have al_nat : al.toNat = x.allowed := allowed_nat ha
  dsimp only at h
  obtain ⟨_, -, h⟩ := Scalar.eval_ok_bind.mp h
  have gap := gap_nat x.market.mark target
  generalize (if target ≥ x.market.mark then target - x.market.mark else x.market.mark - target) = g at gap h
  have s_nat : (if g < al then g else al).toNat = x.moved target := by
    unfold Facts.moved
    dsimp only
    rw [← gap, ← al_nat]
    split
    · rename_i lt
      have := UInt64.lt_iff_toNat_lt.mp lt
      omega
    · rename_i ge
      rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at ge
      omega
  generalize (if g < al then g else al) = s at s_nat h
  have sgap : s.toNat ≤ target.toNat - x.market.mark.toNat + (x.market.mark.toNat - target.toNat) := by
    rw [s_nat]
    exact Nat.min_le_left _ _
  have tsmall := target.toNat_lt
  have next : (if target ≥ x.market.mark then x.market.mark + s else x.market.mark - s).toNat =
      if x.market.mark ≤ target then x.market.mark.toNat + x.moved target
      else x.market.mark.toNat - x.moved target := by
    rw [← s_nat]
    by_cases up : x.market.mark ≤ target
    · have := UInt64.le_iff_toNat_le.mp up
      rw [ite_eq_left (show target ≥ x.market.mark from up), ite_eq_left up, UInt64.toNat_add,
        Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right (show ¬ target ≥ x.market.mark from up), ite_eq_right up]
      rw [UInt64.le_iff_toNat_le] at up
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  rw [← Scalar.eval_ok_pure.mp h]
  exact next

/-- The mark stays exactly when the price is the mark. -/
theorem stays_iff {x : Facts} {p u : UInt64} (gets : x.Gets p u)
    (go : x.market.empty = true ∨ p = x.market.mark ∨ 0 < x.allowed) : u = x.market.mark ↔ p = x.market.mark := by
  unfold Facts.Gets at gets
  dsimp only at gets
  cases e : x.market.empty
  rotate_left
  · rw [e, ite_eq_left rfl] at gets
    rw [gets]
  rw [e] at gets go
  rw [ite_eq_right (by simp)] at gets
  have go : p = x.market.mark ∨ 0 < x.allowed := go.resolve_left (by decide)
  have go : p.toNat = x.market.mark.toNat ∨ 0 < x.allowed := go.imp (congrArg UInt64.toNat) id
  unfold Facts.moved at gets
  dsimp only at gets
  rw [← UInt64.toNat_inj, ← UInt64.toNat_inj]
  split at gets
  · rename_i up
    rw [UInt64.le_iff_toNat_le] at up
    omega
  · rename_i up
    rw [UInt64.le_iff_toNat_le] at up
    omega

theorem thePrice : ThePrice := by
  intro x u h
  unfold Facts.decides adapterCrank at h
  obtain ⟨target, ht, hs⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, hf, hs⟩ := Scalar.eval_ok_bind.mp hs
  obtain ⟨next, hs, hr⟩ := Scalar.eval_ok_bind.mp hs
  obtain ⟨_, hr, hu⟩ := Scalar.eval_ok_bind.mp hr
  rw [Scalar.eval_ok_pure.mp hu] at hs hr
  have hr := Scalar.eval_ok_require.mp hr
  have fresh : x.limits.hybrid = true → target = x.market.mark → x.Good false := by
    intro hy same
    rw [(stays_iff (steps hs) (step_goes hs)).mpr same, hy] at hr
    simp only [Bool.not_true, Bool.false_or, bne_self_eq_false, Bool.or_false] at hr
    exact good_of hr
  have floor : x.market.mark = 0 → x.market.empty = true ∧ BPS_DEN ≤ target := fun z => by
    have := Scalar.eval_ok_require.mp hf
    simpa [z] using this
  refine ⟨target, ?_, ⟨floor, step_goes hs, fresh⟩, steps hs⟩
  unfold targetPrice at ht
  obtain ⟨b, hb, ht⟩ := Scalar.eval_ok_bind.mp ht
  obtain ⟨_, hz, ht⟩ := Scalar.eval_ok_bind.mp ht
  have hz := Scalar.eval_ok_require.mp hz
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hz
  obtain ⟨bz, bm⟩ := hz
  have bpos : 0 < b.toNat := Nat.pos_of_ne_zero fun e => bz (UInt64.toNat_inj.mp e)
  refine ⟨b, base_of hb, ⟨bpos, bm⟩, ?_⟩
  cases ratio : x.hasQuote
  · rw [ratio] at ht
    have e : b = target := Scalar.eval_ok_pure.mp ht
    subst e
    exact ⟨⟨bpos, bm⟩, by simp⟩
  · rw [ratio] at ht
    change (Scalar.bind _ _).eval = .ok target at ht
    obtain ⟨_, h1, ht⟩ := Scalar.eval_ok_bind.mp ht
    have h1 := good_of (quote := true) (Scalar.eval_ok_require.mp h1)
    obtain ⟨_, h3, ht⟩ := Scalar.eval_ok_bind.mp ht
    have h3 := Scalar.eval_ok_require.mp h3
    have ht := Scalar.eval_ok_pure.mp ht
    have h2 := UInt64.le_iff_toNat_le.mp bm
    rw [maxp] at h2
    have prod : b.toNat * POS_SCALE.toNat < 2 ^ 64 := by
      rw [pos]
      omega
    have value : (b * POS_SCALE / (x.side true).price).toNat = b.toNat * 1000000 / (x.side true).price.toNat := by
      rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    subst ht
    refine ⟨⟨UInt64.lt_iff_toNat_lt.mp h3.1, h3.2⟩, ?_⟩
    rw [ite_eq_left rfl]
    exact ⟨h1, value⟩

theorem mulDiv_fits {a b d : UInt64} (nz : d ≠ 0) (small : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ r, (Scalar.mulDiv a b d).eval = .ok r ∧ r.toNat = a.toNat * b.toNat / d.toNat := by
  refine ⟨UInt64.ofNat (a.toNat * b.toNat / d.toNat), ?_, UInt64.toNat_ofNat_of_lt' small⟩
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then _ else _) = _
  rw [ite_eq_left ⟨nz, small⟩]

theorem live_of {x : Facts} {quote : Bool} (conf : x.limits.maxConf ≤ BPS_DEN)
    (g : x.Good quote) : liveNow (x.side quote) (x.pyth quote) x.limits x.now = true := by
  obtain ⟨looked, live, fresh, ⟨priced, le⟩, narrow⟩ := g
  have le' := UInt64.le_iff_toNat_le.mp le
  have conf' := UInt64.le_iff_toNat_le.mp conf
  rw [maxp] at le'
  rw [bps] at conf'
  have prod : (x.side quote).price.toNat * x.limits.maxConf.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul le' conf') (by decide)
  have nz : (x.side quote).price ≠ 0 := fun e => absurd (e ▸ priced) (by decide)
  have n : (x.side quote).conf ≤ (x.side quote).price * x.limits.maxConf / BPS_DEN := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, bps]
    exact narrow
  simp only [liveNow, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨looked, live⟩, (young _ _ _ _).mpr fresh⟩, nz⟩, le⟩, conf⟩, n⟩

theorem step_fits (x : Facts) (target : UInt64) (mark : x.market.mark ≤ MAX_PRICE)
    (move : x.market.maxMove.toNat ≤ 10000)
    (go : x.market.empty = true ∨ target = x.market.mark ∨ 0 < x.allowed) :
    ∃ u, (step x.market target x.now.slot).eval = .ok u := by
  have mk := UInt64.le_iff_toNat_le.mp mark
  rw [maxp] at mk
  unfold step
  cases e : x.market.empty
  rotate_left
  · exact ⟨_, rfl⟩
  have go : target = x.market.mark ∨ 0 < x.allowed := go.resolve_left (by
    rw [e]
    decide)
  have eff : (if x.now.slot == x.market.lastSlot + 1 && x.market.maxMove > 1 then x.market.maxMove >>> 1
      else x.market.maxMove).toNat ≤ 10000 := by
    split
    · rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.le_trans (Nat.div_le_self _ _) move
    · exact move
  obtain ⟨al, ha, hav⟩ := mulDiv_fits (a := x.market.mark)
    (b := if x.now.slot == x.market.lastSlot + 1 && x.market.maxMove > 1 then x.market.maxMove >>> 1
      else x.market.maxMove) (d := BPS_DEN)
    (by decide) (by
      rw [bps]
      have := Nat.mul_le_mul mk eff
      omega)
  change ∃ u, (Scalar.bind _ _).eval = .ok u
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr ⟨_, ha, h⟩) ?_
  dsimp only
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr
    ⟨(), Scalar.eval_ok_require.mpr ((goes (allowed_nat ha)).mpr go), h⟩) ?_
  exact ⟨_, rfl⟩

theorem base_ok {x : Facts} {b : UInt64} (conf : x.limits.maxConf ≤ BPS_DEN) (h : x.Base b) :
    (basePrice (x.side false) (x.pyth false) x.average x.limits x.now).eval = .ok b := by
  unfold Facts.Base at h
  dsimp only at h
  unfold basePrice
  cases hy : x.limits.hybrid
  · rw [hy] at h
    rw [ite_eq_right (by simp)] at h
    change (Scalar.bind _ _).eval = .ok b
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr (live_of conf h.1), ?_⟩
    exact Scalar.eval_ok_pure.mpr h.2.symm
  · rw [hy] at h
    rw [ite_eq_left rfl] at h
    obtain ⟨looked, rfl, nz, past, near⟩ := h
    change (Scalar.bind _ _).eval = .ok x.average.value
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, Scalar.eval_ok_pure.mpr rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, ge_iff_le]
    exact ⟨⟨⟨looked, nz⟩, past⟩, near⟩

theorem alwaysWhenThereIsOne : AlwaysWhenThereIsOne := by
  intro x target ⟨conf, mark, move⟩ ⟨b, hb, ⟨b0, bm⟩, ⟨t0, tm⟩, hq⟩ ⟨fl, go, fresh⟩
  obtain ⟨u, hu⟩ := step_fits x target mark move go
  refine ⟨u, ?_⟩
  have keeps : (!x.limits.hybrid || liveNow (x.side false) (x.pyth false) x.limits x.now || u != x.market.mark) =
      true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne]
    cases hy : x.limits.hybrid
    · exact .inl (.inl rfl)
    by_cases same : u = x.market.mark
    · exact .inl (.inr (live_of conf (fresh hy ((stays_iff (steps hu) go).mp same))))
    · exact .inr same
  unfold Facts.decides adapterCrank
  have floor : (x.market.mark != 0 || (x.market.empty && decide (target >= BPS_DEN))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ge_iff_le, decide_eq_true_eq]
    by_cases z : x.market.mark = 0
    · exact .inr (fl z)
    · exact .inl z
  refine Scalar.eval_ok_bind.mpr
    ⟨target, ?_, Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr floor,
      Scalar.eval_ok_bind.mpr ⟨u, hu, Scalar.eval_ok_bind.mpr
        ⟨(), Scalar.eval_ok_require.mpr keeps, Scalar.eval_ok_pure.mpr rfl⟩⟩⟩⟩
  unfold targetPrice
  refine Scalar.eval_ok_bind.mpr ⟨b, base_ok conf hb, ?_⟩
  have bz : b ≠ 0 := fun e => absurd (e ▸ b0) (by decide)
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    exact ⟨bz, bm⟩
  revert hq
  cases x.hasQuote
  · intro hq
    rw [ite_eq_right (by simp)] at hq
    exact Scalar.eval_ok_pure.mpr hq.symm
  · intro hq
    rw [ite_eq_left rfl] at hq
    obtain ⟨good, value⟩ := hq
    change (Scalar.bind _ _).eval = .ok target
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr (live_of conf good), ?_⟩
    have h2 := UInt64.le_iff_toNat_le.mp bm
    rw [maxp] at h2
    have prod : b.toNat * POS_SCALE.toNat < 2 ^ 64 := by
      rw [pos]
      omega
    have v : (b * POS_SCALE / (x.side true).price).toNat = b.toNat * 1000000 / (x.side true).price.toNat := by
      rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, pos]
    have e : b * POS_SCALE / (x.side true).price = target := UInt64.toNat_inj.mp (by rw [v, value])
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, Scalar.eval_ok_pure.mpr e⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, e]
    exact ⟨UInt64.lt_iff_toNat_lt.mpr t0, tm⟩

theorem stoppedFeedMoves : StoppedFeedMoves := by
  intro x u h stale same
  obtain ⟨p, ⟨b, base, _⟩, ⟨_, go, fresh⟩, gets⟩ := thePrice x u h
  cases hy : x.limits.hybrid
  · unfold Facts.Base at base
    dsimp only at base
    rw [hy, ite_eq_right Bool.false_ne_true] at base
    exact stale base.1
  · exact stale (fresh hy ((stays_iff gets go).mp same))

/-! ### What follows from the page -/

/-- **No price before the feed's first publication:** with a smoothed or after-hours adapter there is none while the
average is empty, otherwise none while nothing live has been recorded. -/
theorem notBeforeFirstPublication (x : Facts) (u : UInt64)
    (none_ : if x.limits.hybrid || x.limits.smoothed then x.average.value = 0 else (x.side false).live = false) :
    x.decides ≠ .ok u := by
  intro h
  obtain ⟨_, ⟨b, base, ⟨some_, _⟩, _⟩, _⟩ := thePrice x u h
  unfold Facts.Base at base
  dsimp only at base
  have zero : b ≠ 0 := fun z => absurd (z ▸ some_) (by decide)
  cases hy : x.limits.hybrid
  · rw [hy] at base none_
    rw [ite_eq_right Bool.false_ne_true] at base
    cases sm : x.limits.smoothed
    · rw [sm] at none_
      exact Bool.false_ne_true (none_.symm.trans base.1.2.1)
    · rw [sm] at none_ base
      exact zero (base.2.trans none_)
  · rw [hy] at base none_
    exact base.2.2.1 none_

/-- **The first price of a market is exactly the price of the feed,** without a limit on the move.
Below $0.01 it is refused, and so is a market with open positions and no price. -/
theorem firstPrice (x : Facts) (u : UInt64) (first : x.market.mark = 0) (h : x.decides = .ok u) :
    x.market.empty = true ∧ x.Price u ∧ BPS_DEN ≤ u := by
  obtain ⟨p, price, ⟨takes, _⟩, gets⟩ := thePrice x u h
  obtain ⟨empty, big⟩ := takes first
  unfold Facts.Gets at gets
  dsimp only at gets
  rw [ite_eq_left empty] at gets
  subst gets
  exact ⟨empty, price, big⟩

/-- **A live price is the newest publication that the feed was ever seen to hold.** -/
theorem liveIsNewest (x : Facts) (quote : Bool) (sound : Sound (x.side quote)) (good : x.Good quote) :
    (x.side quote).id = (x.side quote).seen :=
  (sound.2 good.2.1).1

end Percolator.Oracles.Proofs.AdapterCrank
