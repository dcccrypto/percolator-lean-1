import Percolator.Reward.Proofs.Common

/-!
# Percolator.Reward.Proofs.Claim

Promises 1 and 2 (`ClaimQuote`, Op 4). `claim_checks` reads the checks a successful claim passed off
the handler; the lift turns them into facts about the chain's accounts.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.HandlerContract LeanSVM.Input LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Verify.TypedRewardModuleSpecs

/-- The checks every successful `handleClaimQuote` passed, before it moves anything. -/
theorem claim_checks {input : Ptr} {s post : SvmState} (h : handleClaimQuote input s = .ok () post) :
    ∃ (v : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (p1 p2 p3 p4 p5 p6 p7 p8 : Ptr),
      parseIxOnly input s = .ok v s ∧ v.1 ≥ 9 ∧
      nextCursor v.2.1 s = .ok p1 s ∧ nextCursor p1 s = .ok p2 s ∧ nextCursor p2 s = .ok p3 s ∧
      nextCursor p3 s = .ok p4 s ∧ nextCursor p4 s = .ok p5 s ∧ nextCursor p5 s = .ok p6 s ∧
      nextCursor p6 s = .ok p7 s ∧ nextCursor p7 s = .ok p8 s ∧
      s.readU8 (p3 + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (ownerPtr v.2.1) = readPubkey s v.2.2.2 ∧
      s.readU64 (v.2.1 + ABI.accDataLenOffset) = RewOff.size ∧
      s.readU32 (dataPtr v.2.1 + RewOff.magic) = MAGIC_REWARD ∧
      readPubkey s (ownerPtr p1) = readPubkey s v.2.2.2 ∧
      s.readU64 (p1 + ABI.accDataLenOffset) = EpochOff.size ∧
      s.readU32 (dataPtr p1 + EpochOff.magic) = MAGIC_EPOCH ∧
      readPubkey s (dataPtr p1 + EpochOff.cfg) = readPubkey s (keyPtr v.2.1) ∧
      s.readU8 (dataPtr p1 + EpochOff.settled) = 1 ∧
      readPubkey s (ownerPtr p2) = readPubkey s v.2.2.2 ∧
      s.readU64 (p2 + ABI.accDataLenOffset) = BidOff.size ∧
      s.readU32 (dataPtr p2 + BidOff.magic) = MAGIC_BID ∧
      readPubkey s (dataPtr p2 + BidOff.cfg) = readPubkey s (keyPtr v.2.1) ∧
      readPubkey s (dataPtr p2 + BidOff.epochAcc) = readPubkey s (keyPtr p1) ∧
      readPubkey s (dataPtr p2 + BidOff.bidder) = readPubkey s (keyPtr p3) ∧
      s.readU64 (dataPtr p2 + BidOff.epochId) = s.readU64 (dataPtr p1 + EpochOff.epochId) ∧
      readPubkey s (keyPtr p5) = readPubkey s (dataPtr v.2.1 + RewOff.quoteVault) ∧
      readPubkey s (keyPtr p7) = readPubkey s (dataPtr v.2.1 + RewOff.quoteMint) := by
  unfold handleClaimQuote checkRewardCfg checkEpochAcc at h
  simp only [bind_assoc] at h
  svm_symexec h
  exact ⟨v, epochAcc, bidReceipt, bidder, rewAuthPda, quoteVault, bidderQuoteTok, quoteMint, quoteTokProg,
    hparse, hreq, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7,
    hreq_1, hreq_7, hreq_8, hreq_9, hreq_10, hreq_11, hreq_12, hreq_13, hreq_14, hreq_15, hreq_16, hreq_17,
    hreq_18, hreq_19, hreq_20, hreq_21, hreq_22, hreq_23⟩

theorem claimQuoteOwnerOnly_proved : ClaimQuoteOwnerOnly := by
  intro c pid ms sg ix cpiH S hIx hTag hOk
  obtain ⟨post, hRun⟩ := step_ok_of_succeeded hOk
  rw [run_eq S cpiH, dispatch_handler S cpiH hTag hIx, sel4] at hRun
  obtain ⟨v, p1, p2, p3, p4, p5, p6, p7, p8, hP, hN, c1, c2, c3, c4, c5, c6, c7, c8, hSig,
    o0, z0, m0, o1, z1, m1, k1, st1, o2, z2, m2, k2c, k2e, k2b, id2, kV, kM⟩ := claim_checks hRun
  simp only [sPreCpi, TxSlotBundle.sPreCpi_readU8, TxSlotBundle.sPreCpi_readU32, TxSlotBundle.sPreCpi_readU64,
    TxSlotBundle.sPreCpi_readPubkey] at hSig o0 z0 m0 o1 z1 m1 k1 st1 o2 z2 m2 k2c k2e k2b id2 kV kM
  have hv := parse_eq S cpiH hP
  subst hv
  have h9 : 9 ≤ ms.length := len_of_ge S hN
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hms⟩ := split9 h9
  obtain rfl := cursor_eq S cpiH h0 c1
  obtain rfl := cursor_eq S cpiH h1 c2
  obtain rfl := cursor_eq S cpiH h2 c3
  obtain rfl := cursor_eq S cpiH h3 c4
  obtain rfl := cursor_eq S cpiH h4 c5
  obtain rfl := cursor_eq S cpiH h5 c6
  obtain rfl := cursor_eq S cpiH h6 c7
  obtain rfl := cursor_eq S cpiH h7 c8
  have sz0 := size_of_len S h0 z0
  have sz1 := size_of_len S h1 z1
  have sz2 := size_of_len S h2 z2
  refine ⟨ms[0], ms[1], ms[2], ms[3], ms[4], ms[5], ms[6], ms[7], ms[8], ms.drop 9, hms, ?_⟩
  refine ⟨signer_of_read S h3 hSig, ⟨owner_of_read S h0 o0, sz0, ?_⟩,
    ⟨owner_of_read S h1 o1, sz1, ?_, ?_⟩, ?_, owner_of_read S h2 o2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (rd32 S h0 sz0 RewOff.magic (by decide)).symm.trans m0
  · exact (rd32 S h1 sz1 EpochOff.magic (by decide)).symm.trans m1
  · exact (rdKey S h1 sz1 EpochOff.cfg (by decide)).symm.trans (k1.trans (key_of_read S h0))
  · exact (rd8 S h1 sz1 EpochOff.settled (by decide)).symm.trans st1
  · exact (rd32 S h2 sz2 BidOff.magic (by decide)).symm.trans m2
  · exact (rdKey S h2 sz2 BidOff.bidder (by decide)).symm.trans (k2b.trans (key_of_read S h3))
  · exact (rdKey S h2 sz2 BidOff.cfg (by decide)).symm.trans (k2c.trans (key_of_read S h0))
  · exact (rdKey S h2 sz2 BidOff.epochAcc (by decide)).symm.trans (k2e.trans (key_of_read S h1))
  · exact (rd64 S h2 sz2 BidOff.epochId (by decide)).symm.trans (id2.trans (rd64 S h1 sz1 EpochOff.epochId (by decide)))
  · exact (key_of_read S h5).symm.trans (kV.trans (rdKey S h0 sz0 RewOff.quoteVault (by decide)))
  · exact (key_of_read S h7).symm.trans (kM.trans (rdKey S h0 sz0 RewOff.quoteMint (by decide)))

theorem claimQuoteRejectsUnauthorized_proved : ClaimQuoteRejectsUnauthorized := by
  intro c pid cfg ep rec bidder rest sg ix
  dsimp only
  intro S hIx hTag hBad
  have hNo : ∀ cpiH, rewardOk c pid (cfg :: ep :: rec :: bidder :: rest) sg ix cpiH = false := by
    intro cpiH
    cases hOk : rewardOk c pid (cfg :: ep :: rec :: bidder :: rest) sg ix cpiH with
    | false => rfl
    | true =>
      obtain ⟨cfg', ep', rec', bidder', _, _, _, _, _, rest', hms, hSg, _, _, _, _, hMag, hBid, _⟩ :=
        claimQuoteOwnerOnly_proved c pid _ sg ix cpiH S hIx hTag hOk
      simp only [List.cons.injEq] at hms
      obtain ⟨rfl, rfl, rfl, rfl, _⟩ := hms
      rcases hBad with h | h | h
      · exact absurd hSg h
      · exact absurd hBid h
      · exact absurd hMag h
  exact ⟨hNo, accts_of_fail (hNo defaultCpiHandler)⟩

end Percolator.Reward.Proofs
