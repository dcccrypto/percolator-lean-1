import Percolator.Core.Audit.Positions
import Percolator.Core.Impl.TradeSides
import Percolator.Core.Proofs.PortfolioClose

/-! # The share of a unit stays at least a thousandth of a contract

A side has `contracts` open and its traders hold `units`. `Shared` says that there are at most 1000 units for a
contract, or that the side has no contract left. A fill keeps it (`move_keeps_share`), and so does closing a broke
position in a market that stays active (`close_keeps_share`). Where the rest would be less, both
sides have no contract left. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Share
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Impl.Settle (Side)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Impl.Portfolio
open Percolator.Core.Audit.Positions (ShareKept UNITS_PER_CONTRACT CutTooFar)
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.Settle

/-- A side is never larger in contracts than in units, and has at most 1000 units for a contract unless it has no
    contract left at all. -/
def Shared (contracts units : Nat) : Prop := contracts ≤ units ∧ ShareKept contracts units

theorem _root_.Percolator.Core.Audit.Positions.ShareKept.fewer {c u u' : Nat} (h : ShareKept c u) (le : u' ≤ u) :
    ShareKept c u' := Or.imp id (Nat.le_trans le) h

/-- The program's test says so: where it does not end `active`, both sides keep their share. -/
theorem shareKept_of_not_cut {n own other : Nat} (h : ¬ CutTooFar n own other) :
    ShareKept n own ∧ ShareKept n other := by
  have one : ADL_ONE.toNat = 1000000000 := rfl
  have min : ADL_MIN.toNat = 1000000 := rfl
  unfold CutTooFar at h
  rw [one, min] at h
  unfold ShareKept UNITS_PER_CONTRACT
  omega

/-- The ratio of units to contracts does not get worse, so the limit holds again. -/
theorem of_ratio {U C U' C' : Nat} (s : Shared C U) (pos : 0 < C) (le : C' ≤ U') (r : U' * C ≤ U * C') :
    Shared C' U' := by
  refine ⟨le, .inr (Nat.le_of_mul_le_mul_right ?_ pos)⟩
  have h : U ≤ UNITS_PER_CONTRACT * C := s.2.resolve_left (by omega)
  calc U' * C ≤ U * C' := r
    _ ≤ UNITS_PER_CONTRACT * C * C' := Nat.mul_le_mul_right _ h
    _ = UNITS_PER_CONTRACT * C' * C := by rw [Nat.mul_assoc, Nat.mul_comm C, ← Nat.mul_assoc]

/-- `had` of the `U` units stand for `held` of the `C` contracts, rounded down. -/
theorem held_bounds {U C had held : Nat} (le : C ≤ U) (part : had ≤ U) (h : held = had * C / U) (pos : 0 < U) :
    held * U ≤ had * C ∧ had + C ≤ held + U ∧ held ≤ C := by
  have low : held * U ≤ had * C := h ▸ Nat.div_mul_le_self _ _
  have high : had * C < (held + 1) * U := h ▸ (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have most : held ≤ C := by
    rw [h]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ part)
  refine ⟨low, ?_, most⟩
  rcases Nat.lt_or_ge held C with few | all
  · have a : had * (U - C) ≤ U * (U - C) := Nat.mul_le_mul_right _ part
    have b : had * U < (held + 1 + (U - C)) * U := by
      have e : had * U = had * C + had * (U - C) := by rw [← Nat.mul_add]; congr 1; omega
      rw [e, Nat.add_mul (held + 1), Nat.mul_comm (U - C)]
      exact Nat.add_lt_add_of_lt_of_le high a
    have := Nat.lt_of_mul_lt_mul_right b
    omega
  · omega

theorem move_keeps_share {s s' : Side} {had held removes adds taken added : UInt64}
    (h : (move s had held removes adds).eval = .ok (s', taken, added))
    (before : Shared s.contracts.toNat s.units.toNat) (part : had.toNat ≤ s.units.toNat)
    (worth : held.toNat = contractsDown s had) (some : removes.toNat ≤ held.toNat) :
    Shared s'.contracts.toNat s'.units.toNat ∧
      (0 < s.contracts.toNat → s'.contracts.toNat = 0 → s'.units.toNat = 0) := by
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨d, plus, t, minus, c, hc, u, hu, -, -, rfl, -, -⟩ := h
  have le := before.1
  -- what `held` is worth
  have W : held.toNat * s.units.toNat ≤ had.toNat * s.contracts.toNat ∧
      had.toNat + s.contracts.toNat ≤ held.toNat + s.units.toNat ∧ held.toNat ≤ s.contracts.toNat := by
    unfold contractsDown at worth
    split at worth <;> rename_i full <;> rw [UInt64.le_iff_toNat_le] at full
    · have e : s.units.toNat = s.contracts.toNat := by omega
      rw [worth, e]
      omega
    · exact held_bounds le part worth (by omega)
  have keep := sub_toNat (a := s.contracts) (b := removes) (by omega)
  have C' := (checkedAdd_exact hc).2.2
  rw [keep] at C'
  -- the units added
  rw [Scalar.eval_ite] at plus minus
  have D : (s.contracts.toNat = 0 → adds.toNat = 0 ∨ s.units.toNat = 0) ∧ adds.toNat ≤ d.toNat ∧
      d.toNat * s.contracts.toNat ≤ adds.toNat * s.units.toNat ∧ (adds.toNat = 0 → d.toNat = 0) ∧
      (s.units.toNat = s.contracts.toNat → d = adds) := by
    split at plus <;> rename_i case
    · rw [decide_eq_true_eq] at case
      obtain rfl : adds = d := Except.ok.inj plus
      refine ⟨fun z => ?_, Nat.le_refl _, Nat.mul_le_mul_left _ le, id, fun _ => rfl⟩
      rcases case with rfl | e
      · exact .inl rfl
      · rw [e]
        exact .inr z
    · rw [decide_eq_true_eq, not_or] at case
      obtain ⟨pos, -, q, low, -⟩ := mulDivFloor_exact plus
      refine ⟨fun z => by omega, ?_, low, fun z => ?_, fun e => (case.2 (UInt64.toNat_inj.mp e)).elim⟩
      · rw [q]
        exact (Nat.le_div_iff_mul_le pos).mpr (Nat.mul_le_mul_left _ le)
      · rw [q, z]
        simp
  -- the units taken
  have T : t.toNat ≤ s.units.toNat ∧ removes.toNat * s.units.toNat ≤ t.toNat * s.contracts.toNat ∧
      s.contracts.toNat + t.toNat ≤ s.units.toNat + removes.toNat := by
    split at minus <;> rename_i case <;> rw [decide_eq_true_eq] at case
    · obtain rfl : had = t := Except.ok.inj minus
      rw [case]
      exact ⟨part, W.1, by omega⟩
    · obtain ⟨pos, -, -, low, high⟩ := mulDivCeil_exact minus
      have some' : removes.toNat ≤ s.contracts.toNat := by omega
      have most : t.toNat + s.contracts.toNat ≤ removes.toNat + s.units.toNat := by
        have a : removes.toNat * (s.units.toNat - s.contracts.toNat) ≤
            s.contracts.toNat * (s.units.toNat - s.contracts.toNat) := Nat.mul_le_mul_right _ some'
        have e : removes.toNat * s.units.toNat =
            removes.toNat * s.contracts.toNat + removes.toNat * (s.units.toNat - s.contracts.toNat) := by
          rw [← Nat.mul_add]; congr 1; omega
        have b : t.toNat * s.contracts.toNat <
            (removes.toNat + (s.units.toNat - s.contracts.toNat) + 1) * s.contracts.toNat := by
          rw [Nat.add_mul _ 1, Nat.add_mul, Nat.one_mul, Nat.mul_comm (s.units.toNat - s.contracts.toNat)]
          omega
        have := Nat.lt_of_mul_lt_mul_right b
        omega
      exact ⟨by omega, low, by omega⟩
  have left := sub_toNat (a := s.units) (b := t) T.1
  have U' := (checkedAdd_exact hu).2.2
  rw [left] at U'
  dsimp only
  rcases Nat.eq_zero_or_pos s.contracts.toNat with z | pos
  · have r0 : removes.toNat = 0 := by omega
    refine ⟨?_, fun p => absurd z (by omega)⟩
    rcases D.1 z with a0 | u0
    · have := D.2.2.2.1 a0
      exact ⟨by omega, .inl (by omega)⟩
    · have e : d = adds := D.2.2.2.2 (by omega)
      have := congrArg UInt64.toNat e
      refine ⟨by omega, .inr ?_⟩
      simp only [UNITS_PER_CONTRACT]
      omega
  · have ratio : u.toNat * s.contracts.toNat ≤ s.units.toNat * c.toNat := ?_
    · refine ⟨of_ratio before pos (by omega) ratio, fun _ gone => ?_⟩
      rw [gone, Nat.mul_zero] at ratio
      exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp ratio)).resolve_right (by omega)
    have e1 : u.toNat = s.units.toNat - t.toNat + d.toNat := U'
    have e2 : c.toNat = s.contracts.toNat - removes.toNat + adds.toNat := C'
    rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.sub_mul, Nat.mul_sub, Nat.mul_comm s.units.toNat adds.toNat,
      Nat.mul_comm s.units.toNat removes.toNat]
    have := D.2.2.1
    have := T.2.1
    have : t.toNat * s.contracts.toNat ≤ s.units.toNat * s.contracts.toNat := Nat.mul_le_mul_right _ T.1
    omega

/-- **Closing a broke position keeps the share while the market stays active.** The first two premises are true of
    an active market: both sides have the same contracts. -/
theorem close_keeps_share {q q' : Position} (h : (close q).eval = .ok q')
    (small : q.side.contracts.toNat < 2 ^ 50) (same : q.rest.contracts = q.side.contracts)
    (own : Shared q.side.contracts.toNat q.side.units.toNat)
    (other : Shared q.rest.contracts.toNat q.rest.units.toNat)
    (part : q.trader.units.toNat ≤ q.side.units.toNat) (stays : q'.terms.active = true) :
    Shared q'.side.contracts.toNat q'.side.units.toNat ∧
      Shared q'.rest.contracts.toNat q'.rest.units.toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, few, left, units, -, -, others, -, rest⟩ := close_ok small h
  rw [ite_eq_left stays] at rest
  have le := own.1
  have W : contractsDown q.side q.trader.units + q.side.units.toNat ≤
      q.side.contracts.toNat + q.side.units.toNat ∧
      q.trader.units.toNat + q.side.contracts.toNat ≤
        contractsDown q.side q.trader.units + q.side.units.toNat := by
    unfold contractsDown
    split <;> rename_i full <;> rw [UInt64.le_iff_toNat_le] at full
    · omega
    · have := held_bounds le part rfl (by omega)
      omega
  rw [same] at other
  rw [rest, others]
  unfold Shared ShareKept UNITS_PER_CONTRACT at *
  by_cases cut : q.side.contracts.toNat ≠ 0 ∧ TooFar (q.side.contracts.toNat - contractsDown q.side q.trader.units)
      q'.side.units.toNat q.rest.units.toNat
  · rw [ite_eq_left ⟨stays, cut⟩] at left
    rw [left]
    exact ⟨⟨Nat.zero_le _, .inl rfl⟩, ⟨Nat.zero_le _, .inl rfl⟩⟩
  rw [ite_eq_right fun c => cut c.2] at left
  unfold TooFar at cut
  have := other.1
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

end Percolator.Core.Proofs.Share
