import Percolator.Verify.TypedOp23LpGrowWitnessC2
import Percolator.Verify.TypedOp23LpGrowWitnessC1Leaves

/-!
Tx 1 (`mode = 1`, `takerIsLong = 1`, `maxQty = 200_000`) prefix check, REAL compiled
`OracleAmmMatcher.entrypoint` verification, and `dispatch_oracleAmm_twoStep_lpFlip_exists`
wrapper for Issue #157 Witness C.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessC1

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedOp23SettledHyps Percolator.Verify.TypedOp23SettledOracleAmmHyps
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowMatcher
open Percolator.Verify.TypedOp23LpGrowPreHyps Percolator.Verify.TypedOp23LpGrowHyps
open Percolator.Verify.TypedOp23LpGrowDispatch Percolator.Verify.TypedOp23LpGrowTwoTxLink
open Percolator.Verify.TypedOp23LpGrowTwoTxFlip
open Percolator.Verify.TypedOp23LpGrowWitnessFixture Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessStep Percolator.Verify.TypedOp23LpGrowWitnessAmm
open Percolator.Verify.TypedOp23LpGrowWitnessCSteps Percolator.Verify.TypedOp23LpGrowWitnessC2

theorem tail_zero_c1 {f : UInt64 → Leg}
    (h : f 2 = zeroLeg ∧ f 3 = zeroLeg ∧ f 4 = zeroLeg ∧ f 5 = zeroLeg ∧ f 6 = zeroLeg ∧ f 7 = zeroLeg)
    (j : UInt64) (hj : j.toNat < 8) (h0 : j ≠ 0) (h1 : j ≠ 1) : f j = zeroLeg := by
  have hJ : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
      j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
  rcases hJ with a | a | a | a | a | a | a | a
  · exact absurd (UInt64.toNat_inj.mp a) h0
  · exact absurd (UInt64.toNat_inj.mp a) h1
  · exact (show j = 2 from UInt64.toNat_inj.mp a) ▸ h.1
  · exact (show j = 3 from UInt64.toNat_inj.mp a) ▸ h.2.1
  · exact (show j = 4 from UInt64.toNat_inj.mp a) ▸ h.2.2.1
  · exact (show j = 5 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.1
  · exact (show j = 6 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.2.1
  · exact (show j = 7 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.2.2

theorem gC1_mcDisj : ∀ x, inSpan gMcDataV AmmOff.size x →
    ¬ TypedTradeWire3.QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV x := by
  intro x hx hqw
  have h1 := hx.1
  have h2 := hx.2
  rcases hqw with h | h | h | h
  · have := h.2
    have : gDDataV.toNat + Dex.size.toNat ≤ gMcDataV.toNat := by decide
    omega
  · have := h.1
    have : gMcDataV.toNat + AmmOff.size.toNat ≤ gMkt1DataV.toNat := by decide
    omega
  · have := h.2
    have : gTakerDataV.toNat + PflOff.size.toNat ≤ gMcDataV.toNat := by decide
    omega
  · have := h.2
    have : gLpDataV.toNat + PflOff.size.toNat ≤ gMcDataV.toNat := by decide
    omega

theorem gC1_run_twoTx
    {f1 : MatcherFront} {sM1 sC1 : SvmState}
    (hFd1 : f1.dData = gDDataV) (hFt1 : f1.takerData = gTakerDataV)
    (hFl1 : f1.lpData = gLpDataV) (hFm1 : f1.mcData = gMcDataV)
    (front1 : matcherFront ACC_MEM_LO gStateCaseC1 = .ok f1 sM1)
    (hMarshal1 : MatcherCpiInputMarshaled sM1 (gAmmState0Of gStateCaseC1) f1 gAmmCtxV gAmmLpV gAmmReqV)
    (ammEntry1 : OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of gStateCaseC1) =
      (0, gAmmState1Of gStateCaseC1))
    (cpi1 : sysInvokeSignedC f1.wire.1 f1.wire.2.1 f1.wire.2.2 0 0 sM1 = .ok 0 sC1)
    (retAgree1 : sC1.readU32 (f1.mcData + AmmOff.magic) =
        (gAmmState1Of gStateCaseC1).readU32 (gAmmCtxV + AmmOff.magic) ∧
      sC1.readU32 (f1.mcData + AmmOff.status) = (gAmmState1Of gStateCaseC1).readU32 (gAmmCtxV + AmmOff.status) ∧
      sC1.readU64 (f1.mcData + AmmOff.seq) = (gAmmState1Of gStateCaseC1).readU64 (gAmmCtxV + AmmOff.seq) ∧
      sC1.readU64 (f1.mcData + AmmOff.quotesBase) = 999000 ∧
      sC1.readU64 (f1.mcData + (AmmOff.quotesBase + 8)) = 200000)
    (ammHdr1 : (gAmmState1Of gStateCaseC1).readU32 (gAmmCtxV + AmmOff.magic) = MAGIC_MRET ∧
      (gAmmState1Of gStateCaseC1).readU32 (gAmmCtxV + AmmOff.status) = 0 ∧
      (gAmmState1Of gStateCaseC1).readU64 (gAmmCtxV + AmmOff.seq) = f1.reqSeq ∧
      (gAmmState1Of gStateCaseC1).readU64 (gAmmCtxV + AmmOff.quotesBase) = 999000 ∧
      (gAmmState1Of gStateCaseC1).readU64 (gAmmCtxV + (AmmOff.quotesBase + 8)) = 200000)
    (tail1 : SettledMatcherTailReady f1 sC1 999000 200000)
    (hOff1 : tail1.offer = gC1Offer)
    (hCore1 : tail1.sCore = gStateCoreOf gStateCaseC1 gC1Offer 999000 200000)
    (hSpan1 : SpanValid f1.mcData AmmOff.size)
    (H1 : SettledMultiHyps 752 1 gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV
      (gStateCoreOf gStateCaseC1 gC1Offer 999000 200000))
    (hFull : H1.LS.rawBasis = sideRedVal H1.M.oiShort H1.M.rawBasisShort H1.LS.rawBasis H1.qty)
    (hPnl0 : (settleFullL (settleFullM H1.M H1.HL H1.LL) H1.HS H1.LS
      (gStateCoreOf gStateCaseC1 gC1Offer 999000 200000).slot).posPnl = 0)
    (hMId1 : H1.M.marketId = gC1M0.marketId) (hSlL1 : H1.slotL = 0)
    (hSameLink : ∀ sMid, Core.dispatch ACC_MEM_LO gStateCaseC1 = .ok () sMid →
      SameAccounts sMid gStateCaseC2Canon gDDataV gMkt1DataV gTakerDataV gLpDataV gMcDataV)
    {n1 : UInt64} {acc1 : AccountView} {ix1 : LeanSVM.ByteSlice} {pid1 : Ptr}
    (parse1 : parseIxOnly ACC_MEM_LO gStateCaseC1 = .ok (n1, acc1, ix1, pid1) gStateCaseC1)
    (len1 : 1 ≤ ix1.len.toNat) (op1 : gStateCaseC1.readU8 ix1.ptr = 23) :
    ∃ sMid s2 : SvmState,
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of gStateCaseC1) = (0, gAmmState1Of gStateCaseC1) ∧
      Core.dispatch ACC_MEM_LO gStateCaseC1 = .ok () sMid ∧
      Core.entrypoint ACC_MEM_LO gStateCaseC1 = (0, sMid) ∧
      SettledTradeOutcome gDDataV gMkt1DataV gTakerDataV gLpDataV H1.qty H1.execPrice
        (gStateCoreOf gStateCaseC1 gC1Offer 999000 200000).slot
        H1.D H1.M H1.HL H1.HS H1.LL H1.LS H1.slotL H1.slotS sMid ∧
      (Leg.read sMid (legPtrAt gLpDataV H1.slotS)).active = 0 ∧
      SameAccounts sMid gStateCaseC2Canon gDDataV gMkt1DataV gTakerDataV gLpDataV gMcDataV ∧
      Core.dispatch ACC_MEM_LO gStateCaseC2Canon = .ok () s2 ∧
      Core.entrypoint ACC_MEM_LO gStateCaseC2Canon = (0, s2) ∧
      H1.qty = 200000 ∧
      (H1.qty.toNat + (200000 : UInt64).toNat = (400000 : UInt64).toNat) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H1.slotL →
        Leg.read s2 (legPtrAt gTakerDataV j) =
          Leg.read (gStateCoreOf gStateCaseC1 gC1Offer 999000 200000) (legPtrAt gTakerDataV j)) := by
  cases f1
  dsimp only at hFd1 hFt1 hFl1 hFm1
  subst hFd1
  subst hFt1
  subst hFl1
  subst hFm1
  rcases tail1 with ⟨sLoop1, sCore1, offer1, setup1, frame1, read1, count1, modeOk1, context1,
    write1, quad1, stackLe1, room1, align1, slot1, argsBound1, argsBase1, ctxAbove1, ctxHi1⟩
  dsimp only at hOff1 hCore1
  cases hOff1
  cases hCore1
  obtain ⟨tail2, H2, hfD2, hfT2, hfL2, hfM2, hM2Id, _, hSl2, _, _, hCore2Tk, _, hFr2, hMar2, hAmm2,
    hCpi2, hRet2, hHdr2, hSpan2, hSide2, hMkt2, hQ2, hParse2⟩ := gC2_tx2_package
  obtain ⟨sMid, s2, _, hE1, hD1, hEnt1, hOut1, hMidAct, _, hSame, hD2, hEnt2, hQ1, ⟨qty2, hQ2Eq, hRes, _⟩,
    _, hSib⟩ :=
    dispatch_oracleAmm_twoStep_lpFlip_exists (ammCtx1 := gAmmCtxV) (ammLp1 := gAmmLpV)
      (ammReq1 := gAmmReqV) (ammInput2 := ACC_MEM_LO) (ammCtx2 := gAmmCtxV) (ammLp2 := gAmmLpV)
      (ammReq2 := gAmmReqV) (input2 := ACC_MEM_LO)
      front1 hMarshal1 ammEntry1 cpi1 retAgree1 ammHdr1
      ⟨sLoop1, gStateCoreOf gStateCaseC1 gC1Offer 999000 200000, gC1Offer, setup1, frame1, read1,
        count1, modeOk1, context1, write1, quad1, stackLe1, room1, align1, slot1, argsBound1,
        argsBase1, ctxAbove1, ctxHi1⟩
      hSpan1 gC1_mcDisj rfl rfl rfl
      ⟨by decide, by decide, by decide,
        show (200000 : UInt64).toNat ≤ gC1Offer.maxQty.toNat by decide,
        show offerLimitOk 999000 gC1Offer.limitPrice 1 1 by
          unfold offerLimitOk
          decide⟩
      H1 hFull hPnl0 parse1 len1 op1
      (fun _ => gStateCaseC2Canon) hSameLink
      (fun _ _ _ _ _ _ => ⟨gStateMOf gStateCaseC2Canon, gStateCOf gStateCaseC2Canon,
        gAmmState0Of gStateCaseC2Canon, gAmmState1Of gStateCaseC2Canon, gFrontOf gStateCaseC2Canon,
        tail2, H2, hfD2, hfT2, hfL2, hfM2, hM2Id.trans hMId1.symm, hSl2.trans hSlL1.symm,
        hCore2Tk, hFr2, hMar2, hAmm2, hCpi2, hRet2, hHdr2, hSpan2, hSide2, hMkt2, hQ2, hParse2⟩)
  have hTot : H1.qty.toNat + (200000 : UInt64).toNat = (400000 : UInt64).toNat := by
    rw [hQ2Eq] at hRes
    exact hRes.trans (by decide)
  exact ⟨sMid, s2, hE1, hD1, hEnt1, hOut1, hMidAct, hSame, hD2, hEnt2, hQ1, hTot, hSib⟩

end Percolator.Verify.TypedOp23LpGrowWitnessC1

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessC1."
