import Percolator.Reward.Proofs.Common

/-!
# Percolator.Reward.Proofs.Settle

Promise 4 (`SettleEpoch`, Op 3). `settle_checks` reads the checks a successful settle passed off the
handler (the last four after the clock syscall); the lift turns them into facts about the chain.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.HandlerContract LeanSVM.Input LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Verify.TypedRewardModuleSpecs

/-- The checks every successful `handleSettleEpoch` passed, before it burns or writes. -/
theorem settle_checks {input : Ptr} {s post : SvmState} (h : handleSettleEpoch input s = .ok () post) :
    ∃ (v : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (p1 p2 p3 p4 p5 : Ptr) (slot : UInt64) (s₂ : SvmState),
      parseIxOnly input s = .ok v s ∧ v.1 ≥ 6 ∧
      nextCursor v.2.1 s = .ok p1 s ∧ nextCursor p1 s = .ok p2 s ∧ nextCursor p2 s = .ok p3 s ∧
      nextCursor p3 s = .ok p4 s ∧ nextCursor p4 s = .ok p5 s ∧
      readPubkey s (ownerPtr v.2.1) = readPubkey s v.2.2.2 ∧
      s.readU64 (v.2.1 + ABI.accDataLenOffset) = RewOff.size ∧
      s.readU32 (dataPtr v.2.1 + RewOff.magic) = MAGIC_REWARD ∧
      readPubkey s (ownerPtr p1) = readPubkey s v.2.2.2 ∧
      s.readU64 (p1 + ABI.accDataLenOffset) = EpochOff.size ∧
      s.readU32 (dataPtr p1 + EpochOff.magic) = MAGIC_EPOCH ∧
      readPubkey s (dataPtr p1 + EpochOff.cfg) = readPubkey s (keyPtr v.2.1) ∧
      s.readU64 (dataPtr v.2.1 + RewOff.activeQuote) > 0 ∧
      readPubkey s (keyPtr p1) = readPubkey s (dataPtr v.2.1 + RewOff.activeEpochAcc) ∧
      s.readU8 (dataPtr p1 + EpochOff.settled) = 0 ∧
      getSlot s = .ok slot s₂ ∧
      slot ≥ s₂.readU64 (dataPtr p1 + EpochOff.endSlot) ∧
      readPubkey s₂ (keyPtr p3) = readPubkey s₂ (dataPtr v.2.1 + RewOff.targetEscrow) ∧
      readPubkey s₂ (keyPtr p4) = readPubkey s₂ (dataPtr v.2.1 + RewOff.targetMint) ∧
      readPubkey s₂ (keyPtr p5) = readPubkey s₂ (dataPtr v.2.1 + RewOff.targetTokProg) := by
  unfold handleSettleEpoch checkRewardCfg checkEpochAcc at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨slot, s₂, hslot, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec h
  exact ⟨v, epochAcc, rewAuthPda, targetEscrow, targetMint, targetTokProg, slot, s₂, hparse, hreq,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hreq_3, hreq_4, hreq_5, hreq_6, hreq_7, hreq_8,
    hreq_9, hreq_10, hreq_11, hreq_12, hslot, hreq_13, hreq_14, hreq_15, hreq_16⟩

theorem settleEpochAfterEndOnly_proved : SettleEpochAfterEndOnly := by
  intro c pid ms sg ix cpiH S hIx hTag hOk
  obtain ⟨post, hRun⟩ := step_ok_of_succeeded hOk
  rw [run_eq S cpiH, dispatch_handler S cpiH hTag hIx, sel3] at hRun
  obtain ⟨v, p1, p2, p3, p4, p5, slot, s₂, hP, hN, c1, c2, c3, c4, c5,
    o0, z0, m0, o1, z1, m1, k1, aq, ka, st1, hSlot, hEnd, kE, kM, kT⟩ := settle_checks hRun
  obtain ⟨hSl, hA⟩ := getSlot_ok (by rw [stack_sp]; decide) (by rw [stack_sp]; exact Nat.le_refl _) hSlot
  have hv := parse_eq S cpiH hP
  subst hv
  have h6 : 6 ≤ ms.length := len_of_ge S hN
  obtain ⟨h0, h1, h2, h3, h4, h5, hms⟩ := split6 h6
  obtain rfl := cursor_eq S cpiH h0 c1
  obtain rfl := cursor_eq S cpiH h1 c2
  obtain rfl := cursor_eq S cpiH h2 c3
  obtain rfl := cursor_eq S cpiH h3 c4
  obtain rfl := cursor_eq S cpiH h4 c5
  simp only [sPreCpi, TxSlotBundle.sPreCpi_readU8, TxSlotBundle.sPreCpi_readU32, TxSlotBundle.sPreCpi_readU64,
    TxSlotBundle.sPreCpi_readPubkey] at o0 z0 m0 o1 z1 m1 k1 aq ka st1
  have sz0 := size_of_len S h0 z0
  have sz1 := size_of_len S h1 z1
  -- the post-clock reads are the pre-state reads
  have hA' : AboveStack s₂ S.slots.sPre := hA
  have kE' := (post_key S hA' h3).symm.trans (kE.trans (post_dkey S hA' h0 sz0 RewOff.targetEscrow (by decide)))
  have kM' := (post_key S hA' h4).symm.trans (kM.trans (post_dkey S hA' h0 sz0 RewOff.targetMint (by decide)))
  have kT' := (post_key S hA' h5).symm.trans (kT.trans (post_dkey S hA' h0 sz0 RewOff.targetTokProg (by decide)))
  have hEnd' : (S.slots.sPre).readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) ≤ c.slot :=
    calc (S.slots.sPre).readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot)
        _ = s₂.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) :=
          (post_d64 S hA' h1 sz1 EpochOff.endSlot (by decide)).symm
        _ ≤ slot := hEnd
        _ = c.slot := hSl
  refine ⟨ms[0], ms[1], ms[2], ms[3], ms[4], ms[5], ms.drop 6, hms, ?_⟩
  refine ⟨⟨owner_of_read S h0 o0, sz0, ?_⟩, ⟨owner_of_read S h1 o1, sz1, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (rd32 S h0 sz0 RewOff.magic (by decide)).symm.trans m0
  · exact (rd32 S h1 sz1 EpochOff.magic (by decide)).symm.trans m1
  · exact (rdKey S h1 sz1 EpochOff.cfg (by decide)).symm.trans (k1.trans (key_of_read S h0))
  · exact (key_of_read S h1).symm.trans (ka.trans (rdKey S h0 sz0 RewOff.activeEpochAcc (by decide)))
  · exact calc (0 : UInt64)
      _ < (S.slots.sPre).readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) := aq
      _ = _ := rd64 S h0 sz0 RewOff.activeQuote (by decide)
  · exact (rd8 S h1 sz1 EpochOff.settled (by decide)).symm.trans st1
  · exact calc _
      _ = (S.slots.sPre).readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) :=
        (rd64 S h1 sz1 EpochOff.endSlot (by decide)).symm
      _ ≤ c.slot := hEnd'
  · exact (key_of_read S h3).symm.trans (kE'.trans (rdKey S h0 sz0 RewOff.targetEscrow (by decide)))
  · exact (key_of_read S h4).symm.trans (kM'.trans (rdKey S h0 sz0 RewOff.targetMint (by decide)))
  · exact (key_of_read S h5).symm.trans (kT'.trans (rdKey S h0 sz0 RewOff.targetTokProg (by decide)))

theorem settleEpochRejectsEarly_proved : SettleEpochRejectsEarly := by
  intro c pid cfg ep rest sg ix
  dsimp only
  intro S hIx hTag hEarly
  have hNo : ∀ cpiH, rewardOk c pid (cfg :: ep :: rest) sg ix cpiH = false := by
    intro cpiH
    cases hOk : rewardOk c pid (cfg :: ep :: rest) sg ix cpiH with
    | false => rfl
    | true =>
      obtain ⟨cfg', ep', _, _, _, _, rest', hms, _, _, _, _, _, hEnd, _⟩ :=
        settleEpochAfterEndOnly_proved c pid _ sg ix cpiH S hIx hTag hOk
      simp only [List.cons.injEq] at hms
      obtain ⟨rfl, rfl, _⟩ := hms
      have := UInt64.lt_iff_toNat_lt.mp hEarly
      have := UInt64.le_iff_toNat_le.mp hEnd
      omega
  exact ⟨hNo, accts_of_fail (hNo defaultCpiHandler)⟩

end Percolator.Reward.Proofs
