/-
  Percolator.Verify.TypedPvPostOracle
  Frame + postcondition lemma for the read-only `pvRequirePostOracleLoop` (deposit-time same-slot guard).
-/
import Percolator.PercolatorVault
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.LoopAuto
import Percolator.Verify.TypedKernelSpecs

namespace Percolator.Verify.TypedPvPostOracle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator Percolator.PercolatorVault
open Percolator.Core.Kernels.Specs (lt8_of_not_ge ge8_of_ge succ_toNat)

/-- Leg `j` of the portfolio at `fData` is open (active and non-flat). -/
def PvLegOpen (s : SvmState) (fData j : UInt64) : Prop :=
  s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.active) ≠ 0 ∧
  s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ≠ SIDE_FLAT

private theorem lt8' {idx : UInt64} (h : idx < MAX_LEGS) : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp h

/-- Success of `pvRequirePostOracleLoop` leaves the state unchanged and means every open leg at index
    `≥ idx` has `postOracle = 1`. -/
theorem pvRequirePostOracleLoop_spec (fData idx : UInt64) (s s' : SvmState)
    (h : pvRequirePostOracleLoop fData idx s = .ok () s') :
    s' = s ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → PvLegOpen s fData j →
      s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.postOracle) = 1 := by
  rw [pvRequirePostOracleLoop] at h
  svm_symexec +split h
  · obtain ⟨rfl, hall⟩ := pvRequirePostOracleLoop_spec fData (idx + 1) s s' h
    refine ⟨rfl, fun j hj hj8 hopen => ?_⟩
    by_cases hje : j = idx
    · subst hje; exact hreq
    · exact hall j (by have := lt8' hc; have := succ_toNat this; have hne : j.toNat ≠ idx.toNat := fun e => hje (UInt64.toNat_inj.mp e); omega) hj8 hopen
  · obtain ⟨rfl, hall⟩ := pvRequirePostOracleLoop_spec fData (idx + 1) s s' h
    refine ⟨rfl, fun j hj hj8 hopen => ?_⟩
    by_cases hje : j = idx
    · subst hje; exact absurd hopen hc_1
    · exact hall j (by have := lt8' hc; have := succ_toNat this; have hne : j.toNat ≠ idx.toNat := fun e => hje (UInt64.toNat_inj.mp e); omega) hj8 hopen
  · exact ⟨hpost, fun j hj hj8 _ => by
      have : ¬ idx.toNat < 8 := fun h8 => hc (UInt64.lt_iff_toNat_lt.mpr h8)
      omega⟩
termination_by 8 - idx.toNat
decreasing_by all_goals (have h8 := lt8' hc; have := succ_toNat h8; omega)

/-- Every open leg of the portfolio at `fData` has `postOracle = 1`. -/
def PvAllOpenPostOracle (s : SvmState) (fData : UInt64) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → PvLegOpen s fData j →
    s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.postOracle) = 1

/-- Frame + all-open-legs-post-oracle form used by the deposit handler proofs. -/
theorem pvRequirePostOracleLoop_zero (fData : UInt64) (s s' : SvmState)
    (h : pvRequirePostOracleLoop fData 0 s = .ok () s') : s' = s ∧ PvAllOpenPostOracle s fData := by
  obtain ⟨hs, hall⟩ := pvRequirePostOracleLoop_spec fData 0 s s' h
  exact ⟨hs, fun j hj => hall j (Nat.zero_le _) hj⟩

end Percolator.Verify.TypedPvPostOracle
