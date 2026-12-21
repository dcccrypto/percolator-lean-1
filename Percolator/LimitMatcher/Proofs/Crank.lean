import Percolator.LimitMatcher.Proofs.Book

/-!
# Percolator.LimitMatcher.Proofs.Crank

Promises 7 and 8 (Op 5 `CrankTrailing`). The handler checks the market (owner, size, magic, DEX,
`ACTIVE`, oracle age) before the clock syscall and the order slot after it; the clock syscall only
writes its stack buffer, so the slot reads after it are the serialized ones.
-/
namespace Percolator.LimitMatcher.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.HandlerContract LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.LimitMatcher Percolator.LimitMatcher.Audit

theorem crankTrailingFreshActiveOnly_proved : CrankTrailingFreshActiveOnly := by
  intro c pid ms sg ix S hIx hTag hOk
  obtain ⟨post, hRun⟩ := step_ok_of_succeeded hOk
  rw [run_eq S, dispatch_handler S hTag hIx, sel5] at hRun
  unfold handleCrankTrailing at hRun
  svm_symexec hRun
  case side => exact (by decide : 41 ≤ STACK_MEM_HI.toNat)
  obtain ⟨-, hA⟩ := getClockSlot_ok (by rw [stack_sp]; decide) (by rw [stack_sp]; exact Nat.le_refl _) hgetClockSlot
  obtain ⟨h2, rfl, rfl, rfl, rfl⟩ := strict2 S hparse
  obtain ⟨h0, h1, hms⟩ := split2 h2
  simp only [sP, TxSlotBundle.sPreCpi_readU8, TxSlotBundle.sPreCpi_readU32, TxSlotBundle.sPreCpi_readU64,
    TxSlotBundle.sPreCpi_readPubkey] at hreq hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10
  have hLen : 2 ≤ ix.size := by
    have := S.ixLen; have := UInt64.le_iff_toNat_le.mp hreq; simp at this; omega
  have sz0 := size_of_len S h0 hreq_3
  have sz1 := size_of_len S h1 hreq_6
  -- the slot index byte, after the clock call, is the instruction's byte 1
  have hIdx : s₁.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = byteArrayRead ix 1 := by
    have := above_u8 hA (ix_addr S 1 1 (by simp; omega)).1
    rw [this, sP, TxSlotBundle.sPreCpi_readU8]
    exact S.ixByte 1 (by simp; omega)
  rw [hIdx] at hreq_11 hreq_12 hreq_13 hreq_14
  have hi8 : (byteArrayRead ix 1).toNat < 8 := by
    have := UInt64.lt_iff_toNat_lt.mp hreq_11
    have h8 : MAX_ORDERS.toNat = 8 := rfl
    simpa [h8] using this
  have hiN : (byteArrayRead ix 1).toUInt64.toNat = (byteArrayRead ix 1).toNat := by simp
  -- order-slot reads after the clock call are serialized reads of the book
  have ordRd8 : ∀ o : UInt64, o.toNat < 80 →
      s₁.readU8 (orderPtrAt (dataPtr (S.slots.slotPtr 0)) (byteArrayRead ix 1).toUInt64 + o) =
        byteArrayRead (S.slots.acct ⟨0, h0⟩).data (256 + (byteArrayRead ix 1).toNat * 80 + o.toNat) := by
    intro o ho
    have hT := ord_toNat (i := (byteArrayRead ix 1).toUInt64) (o := o) (by omega) ho
    rw [ord_addr]
    have fit : (BookOff.ordersBase + (byteArrayRead ix 1).toUInt64 * BookOff.orderStride + o).toNat + 1 ≤ 896 := by
      rw [hT]; omega
    rw [above_u8 hA (data_addr S h0 sz0 _ 1 fit).1, sP, TxSlotBundle.sPreCpi_readU8, rd8 S h0 sz0 _ fit, hT, hiN]
  have ordRd64 : ∀ o : UInt64, o.toNat + 8 ≤ 80 →
      s₁.readU64 (orderPtrAt (dataPtr (S.slots.slotPtr 0)) (byteArrayRead ix 1).toUInt64 + o) =
        byteArrayReadU64 (S.slots.acct ⟨0, h0⟩).data (256 + (byteArrayRead ix 1).toNat * 80 + o.toNat) := by
    intro o ho
    have hT := ord_toNat (i := (byteArrayRead ix 1).toUInt64) (o := o) (by omega) (by omega)
    rw [ord_addr]
    have fit : (BookOff.ordersBase + (byteArrayRead ix 1).toUInt64 * BookOff.orderStride + o).toNat + 8 ≤ 896 := by
      rw [hT]; omega
    rw [above_u64 hA (data_addr S h0 sz0 _ 8 fit).1 (data_addr S h0 sz0 _ 8 fit).2, sP, TxSlotBundle.sPreCpi_readU64,
      rd64 S h0 sz0 _ fit, hT, hiN]
  rw [ordRd8 _ (by decide), ordRd8 _ (by decide)] at hreq_12
  rw [ordRd8 _ (by decide)] at hreq_14
  rw [ordRd64 _ (by decide), above_u64 hA (data_addr S h1 sz1 MktOff.marketId 8 (by decide)).1
    (data_addr S h1 sz1 MktOff.marketId 8 (by decide)).2, sP, TxSlotBundle.sPreCpi_readU64,
    rd64 S h1 sz1 MktOff.marketId (by decide)] at hreq_13
  obtain ⟨hGe, hSub⟩ := hreq_10
  rw [rd64 S h1 sz1 MktOff.lastOracleSlot (by decide)] at hGe hSub
  rw [rd64 S h1 sz1 MktOff.maxStaleness (by decide)] at hSub
  have hSlot : (sP S).slot = c.slot := rfl
  refine ⟨ms[0], ms[1], ms.drop 2, hms, ⟨owner_of_read S h0 hreq_2, sz0, ?_⟩, ?_, sz1, ?_, ?_, ?_, ?_, ?_,
    hLen, hi8, hreq_12.1, hreq_12.2, hreq_14, hreq_13⟩
  · exact (rd32 S h0 sz0 BookOff.magic (by decide)).symm.trans hreq_4
  · exact (S.facts 1 h1).owner.symm.trans (hreq_5.trans (rdKey S h0 sz0 BookOff.percolatorProg (by decide)))
  · exact (rd32 S h1 sz1 MktOff.magic (by decide)).symm.trans hreq_7
  · exact (rdKey S h1 sz1 MktOff.dex (by decide)).symm.trans (hreq_8.trans (rdKey S h0 sz0 BookOff.dex (by decide)))
  · exact (rd8 S h1 sz1 MktOff.status (by decide)).symm.trans hreq_9
  · exact UInt64.le_iff_toNat_le.mp hGe
  · have h1' := UInt64.le_iff_toNat_le.mp hSub
    rw [UInt64.toNat_sub_of_le _ _ hGe] at h1'
    have e1 : (S.slots.sPreCpi defaultCpiHandler).slot = c.slot := rfl
    have e2 : S.slots.acct ⟨1, h1⟩ = c.acctOrEmpty ms[1].key := rfl
    rw [e1, e2] at h1'
    omega

theorem crankTrailingRejectsStale_proved : CrankTrailingRejectsStale := by
  intro c pid ctx mkt rest sg ix
  dsimp only
  intro S hIx hTag hBad
  have hNo : lmOk c pid (ctx :: mkt :: rest) sg ix = false := by
    cases hOk : lmOk c pid (ctx :: mkt :: rest) sg ix with
    | false => rfl
    | true =>
      obtain ⟨m0, m1, rest', hms, _, _, _, _, _, hSt, hGe, hLe, _⟩ :=
        crankTrailingFreshActiveOnly_proved c pid _ sg ix S hIx hTag hOk
      simp only [List.cons.injEq] at hms
      obtain ⟨rfl, rfl, _⟩ := hms
      rcases hBad with h | h | h
      · exact absurd hSt h
      · omega
      · omega
  exact ⟨hNo, accts_of_fail hNo⟩

end Percolator.LimitMatcher.Proofs
