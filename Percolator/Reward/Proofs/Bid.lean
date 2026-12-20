import Percolator.Reward.Proofs.Common

/-!
# Percolator.Reward.Proofs.Bid

Promise 3 (`SubmitBid`, Op 2). `bid_checks` reads the checks a successful bid passed off the handler
(everything from the end-slot check on runs after the clock syscall); the lift turns them into facts
about the chain.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.HandlerContract LeanSVM.Input LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Verify.TypedRewardModuleSpecs

/-- The checks every successful `handleSubmitBid` passed, before it writes or moves tokens. -/
theorem bid_checks {input : Ptr} {s post : SvmState} (h : handleSubmitBid input s = .ok () post) :
    ∃ (v : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (p1 p2 p3 p4 p5 p6 p7 : Ptr) (slot : UInt64)
      (s₂ : SvmState),
      parseIxOnly input s = .ok v s ∧ v.1 ≥ 8 ∧
      nextCursor v.2.1 s = .ok p1 s ∧ nextCursor p1 s = .ok p2 s ∧ nextCursor p2 s = .ok p3 s ∧
      nextCursor p3 s = .ok p4 s ∧ nextCursor p4 s = .ok p5 s ∧ nextCursor p5 s = .ok p6 s ∧
      nextCursor p6 s = .ok p7 s ∧
      s.readU8 (p3 + ABI.accIsSignerOffset) ≠ 0 ∧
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
      slot < s₂.readU64 (dataPtr p1 + EpochOff.endSlot) ∧
      readPubkey s₂ (keyPtr p5) = readPubkey s₂ (dataPtr v.2.1 + RewOff.targetEscrow) ∧
      readPubkey s₂ (keyPtr p6) = readPubkey s₂ (dataPtr v.2.1 + RewOff.targetMint) ∧
      readPubkey s₂ (keyPtr p7) = readPubkey s₂ (dataPtr v.2.1 + RewOff.targetTokProg) ∧
      ¬readPubkey s₂ (keyPtr p4) = readPubkey s₂ (keyPtr p5) ∧
      readPubkey s₂ (ownerPtr p2) = readPubkey s₂ v.2.2.2 ∧
      s₂.readU64 (p2 + ABI.accDataLenOffset) = BidOff.size ∧
      (s₂.readU32 (dataPtr p2 + BidOff.magic) = 0 → s₂.readU8 (p2 + ABI.accIsSignerOffset) ≠ 0) ∧
      (s₂.readU32 (dataPtr p2 + BidOff.magic) ≠ 0 →
        s₂.readU32 (dataPtr p2 + BidOff.magic) = MAGIC_BID ∧
        readPubkey s₂ (dataPtr p2 + BidOff.cfg) = readPubkey s₂ (keyPtr v.2.1) ∧
        readPubkey s₂ (dataPtr p2 + BidOff.epochAcc) = readPubkey s₂ (keyPtr p1) ∧
        readPubkey s₂ (dataPtr p2 + BidOff.bidder) = readPubkey s₂ (keyPtr p3) ∧
        s₂.readU64 (dataPtr p2 + BidOff.epochId) = s₂.readU64 (dataPtr p1 + EpochOff.epochId)) := by
  unfold handleSubmitBid checkRewardCfg checkEpochAcc at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨slot, s₂, hslot, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec h
  refine ⟨v, epochAcc, bidReceipt, bidder, bidderTargetTok, targetEscrow, targetMint, targetTokProg, slot, s₂,
    hparse, hreq.1, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hreq_1, hreq_4,
    hreq_5, hreq_6, hreq_7, hreq_8, hreq_9, hreq_10, hreq_11, hreq_12, hreq_13, hslot, hreq_14, hreq_15, hreq_17,
    hreq_18, hreq_19, hreq_21, hreq_22, ?_⟩
  split at h
  · rename_i hz
    obtain ⟨b, s3, hb, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨u, s4, hr, -⟩ := (bind_ok_iff ..).mp h
    have h2 : (AccountView.isSigner bidReceipt >>= fun b => SolanaM.require b Err.missingRequiredSignature) s₂ =
        .ok u s4 := (bind_ok_iff ..).mpr ⟨b, s3, hb, hr⟩
    clear hb hr
    svm_symexec h2
    exact ⟨fun _ => hreq_23, fun hne => absurd (beq_iff_eq.mp hz) hne⟩
  · rename_i hz
    generalize tokenTransferChecked targetTokProg bidderTargetTok targetMint targetEscrow bidder = cpi at h
    svm_symexec h
    exact ⟨fun h0 => absurd (beq_iff_eq.mpr h0) hz, fun _ => ⟨hreq_23, hreq_24, hreq_25, hreq_26, hreq_27⟩⟩

theorem submitBidOpenEpochOnly_proved : SubmitBidOpenEpochOnly := by
  intro c pid ms sg ix cpiH S hIx hTag hOk
  obtain ⟨post, hRun⟩ := step_ok_of_succeeded hOk
  rw [run_eq S cpiH, dispatch_handler S cpiH hTag hIx, sel2] at hRun
  obtain ⟨v, p1, p2, p3, p4, p5, p6, p7, slot, s₂, hP, hN, c1, c2, c3, c4, c5, c6, c7, hSig,
    o0, z0, m0, o1, z1, m1, k1, aq, ka, st1, hSlot, hEnd, kE, kM, kT, nAl, o2, z2, hFresh, hOld⟩ :=
    bid_checks hRun
  obtain ⟨hSl, hA⟩ := getSlot_ok (by rw [stack_sp]; decide) (by rw [stack_sp]; exact Nat.le_refl _) hSlot
  have hv := parse_eq S cpiH hP
  subst hv
  have h8 : 8 ≤ ms.length := len_of_ge S hN
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hms⟩ := split8 h8
  obtain rfl := cursor_eq S cpiH h0 c1
  obtain rfl := cursor_eq S cpiH h1 c2
  obtain rfl := cursor_eq S cpiH h2 c3
  obtain rfl := cursor_eq S cpiH h3 c4
  obtain rfl := cursor_eq S cpiH h4 c5
  obtain rfl := cursor_eq S cpiH h5 c6
  obtain rfl := cursor_eq S cpiH h6 c7
  simp only [sPreCpi, TxSlotBundle.sPreCpi_readU8, TxSlotBundle.sPreCpi_readU32, TxSlotBundle.sPreCpi_readU64,
    TxSlotBundle.sPreCpi_readPubkey] at hSig o0 z0 m0 o1 z1 m1 k1 aq ka st1
  have sz0 := size_of_len S h0 z0
  have sz1 := size_of_len S h1 z1
  -- the post-clock reads are the pre-state reads
  have hA' : AboveStack s₂ S.slots.sPre := hA
  have kE' := (post_key S hA' h5).symm.trans (kE.trans (post_dkey S hA' h0 sz0 RewOff.targetEscrow (by decide)))
  have kM' := (post_key S hA' h6).symm.trans (kM.trans (post_dkey S hA' h0 sz0 RewOff.targetMint (by decide)))
  have kT' := (post_key S hA' h7).symm.trans (kT.trans (post_dkey S hA' h0 sz0 RewOff.targetTokProg (by decide)))
  have o2' := (post_owner S hA' h2).symm.trans (o2.trans (post_pid S hA'))
  have sz2 := size_of_len S h2 ((post_len S hA' h2).symm.trans z2)
  have hEnd' : c.slot < (S.slots.sPre).readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) :=
    calc c.slot
        _ = slot := hSl.symm
        _ < s₂.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) := hEnd
        _ = _ := post_d64 S hA' h1 sz1 EpochOff.endSlot (by decide)
  have rMag : (readBid (c.acctOrEmpty ms[2].key).data).magic = s₂.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) :=
    (rd32 S h2 sz2 BidOff.magic (by decide)).symm.trans (post_d32 S hA' h2 sz2 BidOff.magic (by decide)).symm
  refine ⟨ms[0], ms[1], ms[2], ms[3], ms[4], ms[5], ms[6], ms[7], ms.drop 8, hms, ?_⟩
  refine ⟨signer_of_read S h3 hSig, ⟨owner_of_read S h0 o0, sz0, ?_⟩, ⟨owner_of_read S h1 o1, sz1, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, owner_of_read S h2 o2', ?_, ?_⟩
  · exact (rd32 S h0 sz0 RewOff.magic (by decide)).symm.trans m0
  · exact (rd32 S h1 sz1 EpochOff.magic (by decide)).symm.trans m1
  · exact (rdKey S h1 sz1 EpochOff.cfg (by decide)).symm.trans (k1.trans (key_of_read S h0))
  · exact (key_of_read S h1).symm.trans (ka.trans (rdKey S h0 sz0 RewOff.activeEpochAcc (by decide)))
  · exact calc (0 : UInt64)
      _ < (S.slots.sPre).readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) := aq
      _ = _ := rd64 S h0 sz0 RewOff.activeQuote (by decide)
  · exact (rd8 S h1 sz1 EpochOff.settled (by decide)).symm.trans st1
  · exact calc c.slot
      _ < (S.slots.sPre).readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) := hEnd'
      _ = _ := rd64 S h1 sz1 EpochOff.endSlot (by decide)
  · exact (key_of_read S h5).symm.trans (kE'.trans (rdKey S h0 sz0 RewOff.targetEscrow (by decide)))
  · exact (key_of_read S h6).symm.trans (kM'.trans (rdKey S h0 sz0 RewOff.targetMint (by decide)))
  · exact (key_of_read S h7).symm.trans (kT'.trans (rdKey S h0 sz0 RewOff.targetTokProg (by decide)))
  · intro heq
    exact nAl ((post_key S hA' h4).trans ((key_of_read S h4).trans (heq.trans
      ((key_of_read S h5).symm.trans (post_key S hA' h5).symm))))
  · intro h0m
    exact signer_of_read S h2 ((post_signer S hA' h2) ▸ hFresh (rMag ▸ h0m))
  · intro hnm
    obtain ⟨mB, kc, ke, kb, ki⟩ := hOld (rMag ▸ hnm)
    refine ⟨rMag.trans mB, ?_, ?_, ?_, ?_⟩
    · exact (rdKey S h2 sz2 BidOff.bidder (by decide)).symm.trans ((post_dkey S hA' h2 sz2 BidOff.bidder (by decide)).symm.trans
        (kb.trans ((post_key S hA' h3).trans (key_of_read S h3))))
    · exact (rdKey S h2 sz2 BidOff.cfg (by decide)).symm.trans ((post_dkey S hA' h2 sz2 BidOff.cfg (by decide)).symm.trans
        (kc.trans ((post_key S hA' h0).trans (key_of_read S h0))))
    · exact (rdKey S h2 sz2 BidOff.epochAcc (by decide)).symm.trans ((post_dkey S hA' h2 sz2 BidOff.epochAcc (by decide)).symm.trans
        (ke.trans ((post_key S hA' h1).trans (key_of_read S h1))))
    · exact (rd64 S h2 sz2 BidOff.epochId (by decide)).symm.trans ((post_d64 S hA' h2 sz2 BidOff.epochId (by decide)).symm.trans
        (ki.trans ((post_d64 S hA' h1 sz1 EpochOff.epochId (by decide)).trans (rd64 S h1 sz1 EpochOff.epochId (by decide)))))

theorem submitBidRejectsUnsignedOrClosed_proved : SubmitBidRejectsUnsignedOrClosed := by
  intro c pid cfg ep rec bidder rest sg ix
  dsimp only
  intro S hIx hTag hBad
  have hNo : ∀ cpiH, rewardOk c pid (cfg :: ep :: rec :: bidder :: rest) sg ix cpiH = false := by
    intro cpiH
    cases hOk : rewardOk c pid (cfg :: ep :: rec :: bidder :: rest) sg ix cpiH with
    | false => rfl
    | true =>
      obtain ⟨cfg', ep', rec', bidder', _, _, _, _, rest', hms, hSg, _, _, _, _, hSet, hSlot, _⟩ :=
        submitBidOpenEpochOnly_proved c pid _ sg ix cpiH S hIx hTag hOk
      simp only [List.cons.injEq] at hms
      obtain ⟨rfl, rfl, rfl, rfl, _⟩ := hms
      rcases hBad with h | h | h
      · exact absurd hSg h
      · have := UInt64.lt_iff_toNat_lt.mp hSlot
        have := UInt64.le_iff_toNat_le.mp h
        omega
      · exact absurd hSet h
  exact ⟨hNo, accts_of_fail (hNo defaultCpiHandler)⟩

end Percolator.Reward.Proofs
