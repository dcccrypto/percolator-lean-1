/-
  Percolator.Verify.PromiseCoreMatcherFootprints
  Op 23 (`TradeWithMatcher`): slot facts after the prep loop.
  PROVED here: `prep_slots`, the post-prep slot-bundle frame, room bounds and 88-byte header preservation used by
  `PromiseCoreWaveHandlersTradeMatcher.twm_mid`.
  NOT proved here: anything about the matcher CPI, the values the trade writes or the matcher's quotes.
  The CPI frame is `DslTrailAndMatcher.matcherCpi_frame`; the handler-level statement is `tradeWithMatcher_both` in
  `PromiseCoreWaveHandlersTradeMatcher`.
-/
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.TxCpiWallAuto

namespace Percolator.Verify.PromiseCoreMatcherFootprints

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.SymExec Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.TxCpiWallAuto
open Percolator.Verify.AbstractTradeAndLiqSpecs Percolator.Verify.PromiseCoreKernelFootprints

/-! ### Post-prep slot facts -/

variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- **Slot facts after the Op 23 prep loop.** A state that agrees with the serialized input above the stack top
    is a frame of the slot bundle with no dirty slot, and every non-duplicate slot keeps its 88 header bytes and
    has room for its header, data and growth. -/
theorem prep_slots {m : Nat} (b : TxSlotBundle c metas sg ix pid m) {s sP : SvmState} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas sg) ixLen) (bm : ∀ x : Ptr, b.sPre.mem x = s.mem x)
    (agP : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sP.mem x = s.mem x) :
    MemStackOr b.sPre sP (b.inDirtySlots []) ∧
    (∀ {n : Nat} (hn : n < (txAccSpecs c metas sg).length), ((txAccSpecs c metas sg)[n]).isDup = false →
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n).toNat ∧
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n).toNat + 88 +
        (sP.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n + ABI.accDataLenOffset)).toNat + 10240 + 8 <
          2 ^ 64) ∧
    ∀ {n : Nat} (hn : n < (txAccSpecs c metas sg).length), ((txAccSpecs c metas sg)[n]).isDup = false →
      AccMemUnchanged b.sPre sP (b.slotPtr n) 88 := by
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨fun x hx => (agP x (Nat.le_of_not_lt fun lt => hx (.inl lt))).trans (bm x).symm, fun {n} hn nd => ?_,
    fun hn nd x hx => (bm x).trans (agP x (Nat.le_trans (Nat.le_trans top (slot_room hv hn nd).1) hx.1)).symm⟩
  have r := slot_room hv hn nd
  have l80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) n) (b := ABI.accDataLenOffset)
    (by omega)
  rw [readU64_eq_of_memEqRange (s1 := sP) (s2 := s) (by omega) fun x hx => agP x (by
    have := hx.1
    omega)]
  exact r

end Percolator.Verify.PromiseCoreMatcherFootprints
#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Verify.PromiseCoreMatcherFootprints."
