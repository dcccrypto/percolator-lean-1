import Percolator.Core.Proofs.ClearPositionRecords
import Percolator.Core.Proofs.Words
import LeanSVM.Verify.ReadBytesInverse

/-! # Writing the free money and the clean first word of a portfolio (deposit and withdraw) -/
set_option autoImplicit false
namespace Percolator.Core.Proofs.CleanWord
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslSubWordAndSize
open Percolator Percolator.Core.Proofs.Words Percolator.Core.Proofs.ClearPosition

/-- The bankrupt mark is gone, the free money is `v`, and the portfolio is still a portfolio. -/
theorem clean {d : ByteArray} (size : 136 ≤ d.size) (v : UInt64) :
    Rec.Portfolio.readBytes (put d [(104, v), (0, Rec.Portfolio.cleanWord)]) =
      { Rec.Portfolio.readBytes d with capital := v, bankrupt := 0 } ∧
    byteArrayReadU32 (put d [(104, v), (0, Rec.Portfolio.cleanWord)]) 0 = Rec.Portfolio.marker := by
  have offs : ([(104, v), (0, Rec.Portfolio.cleanWord)] : Contract.Words).map (·.1.toNat) = [104, 0] := rfl
  have c (o m : Nat) (h : ∀ a ∈ [104, 0], o + m ≤ a ∨ a + 8 ≤ o) := clear_of offs h
  have w (o : Nat) (h : (∀ a ∈ [104, 0], a = o ∨ o + 8 ≤ a ∨ a + 8 ≤ o) ∧ o + 8 ≤ 136) :=
    u64_put (apart_of offs h.1) (Nat.le_trans h.2 size)
  have word : byteArrayReadU64 (put d [(104, v), (0, Rec.Portfolio.cleanWord)]) 0 = Rec.Portfolio.cleanWord :=
    w 0 (by decide)
  have halves := LeanSVM.Verify.ReadBytesInverse.u64Of_inj (lo' := Rec.Portfolio.marker) (hi' := 0) word
  refine ⟨?_, halves.1⟩
  svm_struct_congr
    [halves.2, key_other (c 8 32 (by decide)) d, key_other (c 40 32 (by decide)) d,
      key_other (c 72 32 (by decide)) d, w 104 (by decide), u64_other (c 112 8 (by decide)) d,
      u64_other (c 120 8 (by decide)) d, u64_other (c 128 8 (by decide)) d]

end Percolator.Core.Proofs.CleanWord
