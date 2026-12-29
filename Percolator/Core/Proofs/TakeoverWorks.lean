import Percolator.Core.Proofs.TakeoverPiece

/-! # Nobody is blocked: the parts of a takeover that must succeed -/
namespace Percolator.Core.Proofs.TakeoverWorks

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle (Side shareUp shareDown shareOfValue most excess greatest least)
open Percolator.Core.Impl.TradeStep (Terms movePremium)
open Percolator.Core.Impl.TradeMoney (Split split pay)
open Percolator.Core.Impl.TradeSides Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeWorks

/-! ### How much, and the fee -/

/-- `shareUp` never refuses, not even for a share of nothing. -/
theorem shareUp_always (a b d : UInt64) : ∃ q, (shareUp a b d).eval = .ok q := by
  by_cases hd : 0 < d.toNat
  · exact shareUp_works a b hd
  · have z : d = 0 := UInt64.toNat_inj.mp (by have : (0 : UInt64).toNat = 0 := rfl; omega)
    simp only [shareUp, shareDown, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    refine ⟨_, most, ?_, rfl⟩
    rw [Scalar.eval_ite, z, decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))]
    rfl

theorem enoughFor_works {t : Terms} {feeBps short : UInt64} {s : Side} (mark : t.mark.toNat ≤ 10 ^ 12)
    (hs : short.toNat ≤ 2 ^ 57) : ∃ n, (enoughFor t feeBps s short).eval = .ok n := by
  have r : (rounding t.mark s).toNat ≤ 2 ^ 57 := by
    rw [TakeoverHelps.rounding_eq]
    unfold TakeoverHelps.roundingNat
    split <;> omega
  obtain ⟨v, h2⟩ := shareUp_always (short + rounding t.mark s) BPS_DEN (excess t.mmBps feeBps)
  obtain ⟨n, h3⟩ := shareUp_always v POS_SCALE t.mark
  simp only [enoughFor, Scalar.eval_ok_bind]
  exact ⟨n, _, add_works (by omega) _, v, h2, h3⟩

theorem smallestPiece_works {t : Terms} {feeBps : UInt64} {s : Side} (mark : t.mark.toNat ≤ 10 ^ 12) :
    ∃ n, (smallestPiece t feeBps s).eval = .ok n := by
  obtain ⟨v, h1⟩ := shareUp_always t.minMargin BPS_DEN t.mmBps
  obtain ⟨n, h2⟩ := shareUp_always v POS_SCALE t.mark
  obtain ⟨k, h3⟩ := enoughFor_works (t := t) (feeBps := feeBps) (short := 0) (s := s) mark (Nat.zero_le _)
  simp only [smallestPiece, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, v, h1, n, h2, k, h3, rfl⟩

theorem needed_works {t : Terms} {feeBps held short smallest : UInt64} {s : Side} (mark : t.mark.toNat ≤ 10 ^ 12)
    (hs : short.toNat ≤ 2 ^ 57) : ∃ n, (needed t feeBps s held short smallest).eval = .ok n := by
  obtain ⟨k, h⟩ := enoughFor_works (t := t) (feeBps := feeBps) (s := s) mark hs
  simp only [needed, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, k, h, rfl⟩

/-- Asking for everything needed is never refused. -/
theorem taken_all {asks need smallest : UInt64} (all : need ≤ asks) :
    (taken asks need smallest).eval = .ok need := by
  have e : least asks need = need := UInt64.toNat_inj.mp (by
    rw [least_toNat]
    exact Nat.min_eq_right (UInt64.le_iff_toNat_le.mp all))
  simp only [taken, e, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
  exact ⟨(), by simp⟩

/-! ### The sides -/

/-- What a hand-over does to a side. The contracts stay, and the units do not grow. -/
structure Handed (s s' : Side) (had gone added : UInt64) : Prop where
  contracts : s'.contracts = s.contracts
  enough : gone.toNat ≤ had.toNat
  fewer : added.toNat ≤ gone.toNat
  units : s'.units.toNat + gone.toNat = s.units.toNat + added.toNat
  less : s'.contracts.toNat ≤ s'.units.toNat

theorem hand_works {s : Side} {had held qty : UInt64} (hC : s.contracts.toNat ≤ s.units.toNat)
    (raw : s.units ≤ MAX_RAW) (hHad : had.toNat ≤ s.units.toNat)
    (hHeld : held.toNat = TradeSides.worth s.units.toNat s.contracts.toNat had.toNat) (some : 0 < qty)
    (hr : qty ≤ held) : ∃ s' gone added, (move s had held qty qty).eval = .ok (s', gone, added) ∧
      Handed s s' had gone added := by
  -- the units that go are the ones of a plain reduction
  obtain ⟨s1, off, h1⟩ := move_works hC raw hHad hHeld hr
  have m1 := TradeSides.move_ok (UInt64.le_iff_toNat_le.mpr hC) (UInt64.le_iff_toNat_le.mpr hHad) hHeld hr h1
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Prod.mk.injEq] at h1
  obtain ⟨_, -, gone, g, -, -, -, -, -, -, -, rfl, -⟩ := h1
  have few := move_few hC hHad hHeld
  have q0 : 0 < qty.toNat := UInt64.lt_iff_toNat_lt.mp some
  have raw := UInt64.le_iff_toNat_le.mp raw
  have hr' := UInt64.le_iff_toNat_le.mp hr
  have cPos : 0 < s.contracts.toNat := by omega
  have uPos : 0 < s.units.toNat := by omega
  have heldLe : held.toNat * s.units.toNat ≤ had.toNat * s.contracts.toNat := by
    rw [hHeld, TradeSides.worth_eq hC uPos]
    exact Nat.div_mul_le_self _ _
  -- they are worth at least the contracts
  have cover : qty.toNat * s.units.toNat ≤ gone.toNat * s.contracts.toNat := by
    rw [Scalar.eval_ite] at g
    split at g
    · rename_i c
      rw [decide_eq_true_eq] at c
      rw [← Except.ok.inj g, c]
      exact heldLe
    · exact (mulDivCeil_exact g).2.2.2.1
  obtain ⟨added, h2, le⟩ : ∃ added, (Scalar.ite (qty = 0 ∨ s.units = s.contracts) (Scalar.pure qty)
      (mulDivFloor qty s.units s.contracts)).eval = .ok added ∧ added.toNat ≤ gone.toNat := by
    have le : qty.toNat * s.units.toNat / s.contracts.toNat ≤ gone.toNat :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm s.contracts.toNat]; exact cover)
    rw [Scalar.eval_ite]
    split
    · refine ⟨qty, rfl, ?_⟩
      have := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.mul_le_mul_left qty.toNat hC) cover) cPos
      exact this
    · obtain ⟨q, h⟩ := floor_works (a := qty) (b := s.units) cPos (Nat.lt_of_le_of_lt le gone.toNat_lt)
      exact ⟨q, h, by rw [(mulDivFloor_exact h).2.2.1]; exact le⟩
  have enough := m1.enough
  have s1' := sub_toNat (a := s.contracts) (b := qty) (by omega)
  have s2 := sub_toNat (a := s.units) (b := gone) (by omega)
  have b1 := s.contracts.toNat_lt
  have b2 := s.units.toNat_lt
  have c' : s.contracts - qty + qty = s.contracts := UInt64.toNat_inj.mp (by
    rw [add_toNat (by omega)]
    omega)
  have u' := add_toNat (a := s.units - gone) (b := added) (by omega)
  refine ⟨{ s with contracts := s.contracts - qty + qty, units := s.units - gone + added }, gone, added, ?_, ?_⟩
  · simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
    refine ⟨added, h2, gone, g, _, add_works (by omega) _, _, add_works (by omega) _, (), ?_, rfl⟩
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, u']
    omega
  · have m := TradeSides.move_ok (s' := ⟨s.k, s.contracts - qty + qty, s.units - gone + added⟩) (added := added)
      (UInt64.le_iff_toNat_le.mpr hC) (UInt64.le_iff_toNat_le.mpr hHad) hHeld hr (by
        simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
        refine ⟨added, h2, gone, g, _, add_works (by omega) _, _, add_works (by omega) _, (), ?_, rfl⟩
        rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, u']
        omega)
    exact ⟨c', enough, le, by dsimp only; omega, UInt64.le_iff_toNat_le.mp m.less⟩

/-- Whoever takes the contracts over needs no larger margin than the position had. -/
theorem taker_margin {t : Impl.Settle.Terms} {s s' : Side} {had gone added bps : UInt64}
    (hC : s.contracts.toNat ≤ s.units.toNat) (hHad : had.toNat ≤ s.units.toNat) (h : Handed s s' had gone added) :
    marginNat t s' added bps ≤ marginNat t s had bps := by
  by_cases none_ : added = 0
  · unfold marginNat
    rw [ite_eq_left none_]
    exact Nat.zero_le _
  have pos : 0 < added.toNat := Nat.pos_of_ne_zero fun e => none_ (UInt64.toNat_inj.mp e)
  obtain ⟨cs, enough, fewer, us, less⟩ := h
  have some' : had ≠ 0 := fun e => by
    have := congrArg UInt64.toNat e
    have z : (0 : UInt64).toNat = 0 := rfl
    omega
  have key : added.toNat * s'.contracts.toNat * s.units.toNat ≤ had.toNat * s.contracts.toNat * s'.units.toNat := by
    rw [cs]
    have h1 := Nat.mul_le_mul_right (s.units.toNat - gone.toNat) (Nat.le_trans fewer enough)
    have h2 := Nat.mul_le_mul_left added.toNat enough
    have e1 : s.units.toNat = s.units.toNat - gone.toNat + gone.toNat := by omega
    have e2 : s'.units.toNat = s.units.toNat - gone.toNat + added.toNat := by omega
    have h3 : added.toNat * s.units.toNat ≤ had.toNat * s'.units.toNat := by
      rw [e2, Nat.mul_add]
      conv => lhs; rw [e1, Nat.mul_add]
      rw [Nat.mul_comm had.toNat added.toNat]
      omega
    have := Nat.mul_le_mul_right s.contracts.toNat h3
    grind
  have rounded {q : Side} {x : UInt64} (hq : q.contracts.toNat ≤ q.units.toNat) (h0 : 0 < q.units.toNat) :
      contractsNat q x = ceilDiv (x.toNat * q.contracts.toNat) q.units.toNat := by
    unfold contractsNat
    split
    · rename_i c
      rw [UInt64.le_iff_toNat_le] at c
      rw [show q.contracts.toNat = q.units.toNat by omega]
      simp only [Proofs.Settle.ceilDiv_eq]
      rw [Nat.add_sub_assoc h0, Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    · rfl
  have contracts : contractsNat s' added ≤ contractsNat s had := by
    rw [rounded less (by omega), rounded hC (by omega)]
    exact ceilDiv_le (by omega) (by omega) key
  have mono {a b d : Nat} (hd : 0 < d) (h : a ≤ b) : ceilDiv a d ≤ ceilDiv b d :=
    ceilDiv_le hd hd (Nat.mul_le_mul_right d h)
  have extra : (if s'.units ≤ s'.contracts then 0 else ceilDiv (contractsNat s' added) 2000000) ≤
      if s.units ≤ s.contracts then 0 else ceilDiv (contractsNat s had) 2000000 := by
    by_cases c : s.units ≤ s.contracts
    · have c' := UInt64.le_iff_toNat_le.mp c
      rw [ite_eq_left c, ite_eq_left (UInt64.le_iff_toNat_le.mpr (by rw [cs]; omega))]
      exact Nat.le_refl _
    · rw [ite_eq_right c]
      split
      · exact Nat.zero_le _
      · exact mono (by decide) contracts
  have value := mono (d := BPS_DEN.toNat) (by decide) (Nat.mul_le_mul_right bps.toNat
    (mono (d := POS_SCALE.toNat) (by decide) (Nat.mul_le_mul_right t.mark.toNat contracts)))
  unfold marginNat
  rw [ite_eq_right none_, ite_eq_right some']
  omega

end Percolator.Core.Proofs.TakeoverWorks
