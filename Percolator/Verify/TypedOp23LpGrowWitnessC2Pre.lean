import Percolator.Verify.TypedOp23LpGrowWitnessC2PreSM
import Percolator.Verify.TypedOp23LpGrowWitnessC2PreCpi
import Percolator.Verify.TypedOp23LpGrowWitnessC2PreAmm

/-!
Pre-Core operational extraction for Issue #157 Witness C Tx 2 (`gStateCaseC2Canon`, propagating
Tx 1's live mutated matcher context `seq: 1 → 2` through REAL compiled `OracleAmmMatcher.entrypoint`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessC2Pre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowWitnessFixture Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessStep Percolator.Verify.TypedOp23LpGrowWitnessAmm
open Percolator.Verify.TypedOp23LpGrowWitnessCSteps

private theorem tail_eq_c2 {α : Type} {v : α} {f : UInt64 → α}
    (h : f 2 = v ∧ f 3 = v ∧ f 4 = v ∧ f 5 = v ∧ f 6 = v ∧ f 7 = v)
    (j : UInt64) (hj : j.toNat < 8) (h0 : j ≠ 0) (h1 : j ≠ 1) : f j = v := by
  have hJ : j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by
    have : j.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have : j.toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp e)
    omega
  rcases hJ with a | a | a | a | a | a
  · exact (show j = 2 from UInt64.toNat_inj.mp a) ▸ h.1
  · exact (show j = 3 from UInt64.toNat_inj.mp a) ▸ h.2.1
  · exact (show j = 4 from UInt64.toNat_inj.mp a) ▸ h.2.2.1
  · exact (show j = 5 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.1
  · exact (show j = 6 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.2.1
  · exact (show j = 7 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.2.2

/-- Extracted pre-Core bundle for Tx 2 (`gStateCaseC2Canon`) ready to build `tail2` and `H2`. -/
structure gC2CoreBundle where
  fEq : (gFrontOf gStateCaseC2Canon).dData = gDDataV ∧ (gFrontOf gStateCaseC2Canon).takerData = gTakerDataV ∧
    (gFrontOf gStateCaseC2Canon).lpData = gLpDataV ∧ (gFrontOf gStateCaseC2Canon).mcData = gMcDataV ∧
    (gFrontOf gStateCaseC2Canon).ctxBuf = gCtxBufV ∧ (gFrontOf gStateCaseC2Canon).mktArr = gMktArrV ∧
    (gFrontOf gStateCaseC2Canon).k = 1
  front : matcherFront ACC_MEM_LO gStateCaseC2Canon = .ok (gFrontOf gStateCaseC2Canon) (gStateMOf gStateCaseC2Canon)
  cpi : sysInvokeSignedC (gFrontOf gStateCaseC2Canon).wire.1 (gFrontOf gStateCaseC2Canon).wire.2.1
    (gFrontOf gStateCaseC2Canon).wire.2.2 0 0 (gStateMOf gStateCaseC2Canon) = .ok 0 (gStateCOf gStateCaseC2Canon)
  spC : (gStateCOf gStateCaseC2Canon).stackSp = 12884901056
  slotC : (gStateCOf gStateCaseC2Canon).slot = 100
  setup : matcherBackSetup (gFrontOf gStateCaseC2Canon) (gStateCOf gStateCaseC2Canon) =
    .ok () (gStateLOf gStateCaseC2Canon)
  spL : (gStateLOf gStateCaseC2Canon).stackSp = gArgsBufV
  slotL : (gStateLOf gStateCaseC2Canon).slot = (gStateCOf gStateCaseC2Canon).slot
  read : matcherOfferRead (gFrontOf gStateCaseC2Canon).ctxBuf 0 (gStateLOf gStateCaseC2Canon) =
    .ok gC2Offer (gStateLOf gStateCaseC2Canon)
  write : matcherOfferWrite gC2Offer 996900 200000 (gStateLOf gStateCaseC2Canon) =
    .ok () (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000)
  spK : (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000).stackSp = gArgsBufV
  slotK : (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000).slot = 100
  args : (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000).readU64 (gArgsBufV + TradeArgs.mktKeyOff) =
      gMkt1KeyV ∧
    (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000).readU64 (gArgsBufV + TradeArgs.qtyOff) = 200000 ∧
    (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000).readU64 (gArgsBufV + TradeArgs.execPriceOff) = 996900 ∧
    (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000).readU64 (gArgsBufV + TradeArgs.freshCtxOff) = gFreshCtxV
  rds : Dex.read (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000) gDDataV = gC2D0 ∧
    Market.read (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000) gMkt1DataV = gC2M0 ∧
    PortfolioHeader.read (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000) gTakerDataV = gC2HT ∧
    PortfolioHeader.read (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000) gLpDataV = gC2HL ∧
    Leg.read (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000) (legPtrAt gTakerDataV 0) = gC2LT ∧
    Leg.read (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000) (legPtrAt gTakerDataV 1) = gSibVal ∧
    Leg.read (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000) (legPtrAt gLpDataV 0) = gC2LL
  env : gStaticEnv (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000)
  zeroTk : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 →
    Leg.read (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000) (legPtrAt gTakerDataV j) = zeroLeg
  inLpAll : ∀ j : UInt64, j.toNat < 8 →
    (Leg.read (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000) (legPtrAt gLpDataV j)).active = 0
  core2Tk : ∀ j : UInt64, j.toNat < 8 →
    Leg.read (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000) (legPtrAt gTakerDataV j) =
      Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV j)
  parse : ∃ n acc ix pid, parseIxOnly ACC_MEM_LO gStateCaseC2Canon = .ok (n, acc, ix, pid) gStateCaseC2Canon ∧
    1 ≤ ix.len.toNat ∧ gStateCaseC2Canon.readU8 ix.ptr = 23

theorem gC2_extract : gC2CoreBundle := by
  obtain ⟨hP, hF, hFEq, hMSp, hInvChk, hIxM, hRdsM, hITM, hILM, hEnvM⟩ := gC2_sM
  have hFront : matcherFront ACC_MEM_LO gStateCaseC2Canon =
      .ok (gFrontOf gStateCaseC2Canon) (gStateMOf gStateCaseC2Canon) := by
    unfold gFrontOf gStateMOf
    cases hm : matcherFront ACC_MEM_LO gStateCaseC2Canon with
    | ok _ _ => rfl
    | err _ _ => exact Bool.noConfusion (hm ▸ hF)
  have hCpi : sysInvokeSignedC (gFrontOf gStateCaseC2Canon).wire.1 (gFrontOf gStateCaseC2Canon).wire.2.1
      (gFrontOf gStateCaseC2Canon).wire.2.2 0 0 (gStateMOf gStateCaseC2Canon) =
      .ok 0 (gStateCOf gStateCaseC2Canon) := by
    have hC := gC2_cpi
    unfold gStateCOf
    dsimp only
    cases hc : sysInvokeSignedC (gFrontOf gStateCaseC2Canon).wire.1 (gFrontOf gStateCaseC2Canon).wire.2.1
        (gFrontOf gStateCaseC2Canon).wire.2.2 0 0 (gStateMOf gStateCaseC2Canon) with
    | ok rc _ =>
      rw [hc] at hC
      have h0 : rc = 0 := beq_iff_eq.mp hC
      subst h0
      rfl
    | err _ _ => exact Bool.noConfusion (hc ▸ hC)
  have hCFr : (gStateCOf gStateCaseC2Canon).stackSp = 12884901056 ∧ (gStateCOf gStateCaseC2Canon).slot = 100 ∧
      (∀ a : Ptr, gMktArrV.toNat ≤ a.toNat →
        ¬ (17179923000 ≤ a.toNat ∧ a.toNat < gMcDataV.toNat + 12096) →
        (gStateCOf gStateCaseC2Canon).mem a = (gStateMOf gStateCaseC2Canon).mem a) := by
    generalize hI : decodeCpiInvocation (gStateMOf gStateCaseC2Canon).mem (gFrontOf gStateCaseC2Canon).wire.1
      (gFrontOf gStateCaseC2Canon).wire.2.1 (gFrontOf gStateCaseC2Canon).wire.2.2 0 0
      (gStateMOf gStateCaseC2Canon).callerProgramId (gStateMOf gStateCaseC2Canon).txDataAllocated
      (gStateMOf gStateCaseC2Canon).callerSlotPrivileges = inv at hInvChk
    rcases hInfos : inv.infos with _ | ⟨c, _ | ⟨fd, _ | ⟨lp, _ | _⟩⟩⟩
    · exact Bool.noConfusion (hInfos ▸ hInvChk)
    · exact Bool.noConfusion (hInfos ▸ hInvChk)
    · exact Bool.noConfusion (hInfos ▸ hInvChk)
    · rw [hInfos] at hInvChk
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hInvChk
      rcases hInvChk with ⟨⟨⟨⟨⟨⟨hR1, hR2⟩, hOw⟩, hLa⟩, hDa⟩, hDl⟩, hIn⟩
      have hF' := TypedOp23LpGrowTwoTxLink.sysInvoke_mcOnly_frame (lo := gMktArrV)
        (hI.symm ▸ hInfos) (hI.symm ▸ hR1) (hI.symm ▸ hR2)
        ⟨hOw.symm ▸ hLa.symm ▸ by decide, hLa.symm ▸ hDa.symm ▸ by decide, hDl, hIn,
          hDa.symm ▸ by decide⟩ hCpi
      rw [hMSp.1, hMSp.2, hOw, hDa] at hF'
      exact hF'
    · exact Bool.noConfusion (hInfos ▸ hInvChk)
  obtain ⟨sL', hSetup', hSpL', hSlotL', c0, c8, c16, c24, c32, f0, f8, f16, f24, f32, hFrL, hMemLC⟩ :=
    gBackSetup_exec ⟨hFEq.2.2.2.2.2.2.2.1, hFEq.2.2.2.2.2.2.2.2.1, hFEq.2.2.2.2.2.1, hFEq.2.2.2.2.2.2.1,
      hFEq.2.2.2.2.2.2.2.2.2.1, hFEq.2.2.2.2.1, hFEq.2.2.2.2.2.2.2.2.2.2, hFEq.2.2.2.1⟩ hCFr.1
  have hsLEq : gStateLOf gStateCaseC2Canon = sL' := by
    unfold gStateLOf
    rw [hSetup']
  have hSetup : matcherBackSetup (gFrontOf gStateCaseC2Canon) (gStateCOf gStateCaseC2Canon) =
      .ok () (gStateLOf gStateCaseC2Canon) := hsLEq.symm ▸ hSetup'
  obtain ⟨sK', hWrite', hSpK', hSlotK', hMkA, _, hQtyA, hPxA, hFrA, hMemKL⟩ :=
    gOfferWrite_exec (o := gC2Offer) (px := 996900) (fq := 200000) (sL := sL') rfl
  let sK2 := gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000
  have hsKEq : sK2 = sK' := by
    unfold sK2 gStateCoreOf
    rw [hsLEq, hWrite']
  have hWrite : matcherOfferWrite gC2Offer 996900 200000 (gStateLOf gStateCaseC2Canon) = .ok () sK2 :=
    hsLEq.symm ▸ hsKEq.symm ▸ hWrite'
  have hMemLM : ∀ a : Ptr, gMktArrV.toNat ≤ a.toNat →
      ¬ (17179923000 ≤ a.toNat ∧ a.toNat < gMcDataV.toNat + 12096) →
      sL'.mem a = (gStateMOf gStateCaseC2Canon).mem a := fun a ha ho => (hMemLC a ha).trans (hCFr.2.2 a ha ho)
  have hMemKM : ∀ a : Ptr, gMktArrV.toNat ≤ a.toNat →
      ¬ (17179923000 ≤ a.toNat ∧ a.toNat < gMcDataV.toNat + 12096) →
      sK2.mem a = (gStateMOf gStateCaseC2Canon).mem a := fun a ha ho =>
    (hsKEq.symm ▸ hMemKL a (Nat.le_trans (by decide) ha)).trans (hMemLM a ha ho)
  have hRd64Out {s1 : SvmState} (hm : ∀ a : Ptr, gMktArrV.toNat ≤ a.toNat →
      ¬ (17179923000 ≤ a.toNat ∧ a.toNat < gMcDataV.toNat + 12096) →
      s1.mem a = (gStateMOf gStateCaseC2Canon).mem a) (p : Ptr)
      (hp : gMktArrV.toNat ≤ p.toNat ∧ p.toNat + 8 < 2 ^ 64 ∧
        (p.toNat + 8 ≤ 17179923000 ∨ gMcDataV.toNat + 12096 ≤ p.toNat)) :
      s1.readU64 p = (gStateMOf gStateCaseC2Canon).readU64 p :=
    gRd64_of_mem_eq p fun k hk => by
      have hA : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
      exact hm (p + k) (by omega) (by omega)
  have hPubKM (p : Ptr) (hp : gMktArrV.toNat ≤ p.toNat ∧ p.toNat + 32 < 2 ^ 64 ∧
      (p.toNat + 32 ≤ 17179923000 ∨ gMcDataV.toNat + 12096 ≤ p.toNat)) :
      readPubkey sK2 p = readPubkey (gStateMOf gStateCaseC2Canon) p :=
    gPub_of_rd64_eq p fun o ho => by
      have hA : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      exact hRd64Out hMemKM (p + o) (by omega)
  have hRead : matcherOfferRead (gFrontOf gStateCaseC2Canon).ctxBuf 0 (gStateLOf gStateCaseC2Canon) =
      .ok gC2Offer (gStateLOf gStateCaseC2Canon) := by
    rw [hsLEq, hFEq.2.2.2.2.1]
    have hma0 : sL'.readU64 (gMktArrV + 0 * 8) = gMkt1AccV := (hRd64Out hMemLM _ (by decide)).trans hIxM.1
    have hix0 : sL'.readU8 (gIxPtrV + (2 + 0 * 18)) = 4 := (hMemLM _ (by decide) (by decide)).trans hIxM.2.1
    have hix1 : sL'.readU8 (gIxPtrV + (2 + 0 * 18 + 1)) = 0 := (hMemLM _ (by decide) (by decide)).trans hIxM.2.2.1
    have hix2 : sL'.readU64 (gIxPtrV + (2 + 0 * 18 + 2)) = 200000 := (hRd64Out hMemLM _ (by decide)).trans hIxM.2.2.2.1
    have hix10 : sL'.readU64 (gIxPtrV + (2 + 0 * 18 + 10)) = 0 := (hRd64Out hMemLM _ (by decide)).trans hIxM.2.2.2.2
    unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 gC2Offer
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, c0, c8, c16, c24, c32,
      hma0, hix0, hix1, hix2, hix10]
  have hParse : ∃ n acc ix pid, parseIxOnly ACC_MEM_LO gStateCaseC2Canon = .ok (n, acc, ix, pid) gStateCaseC2Canon ∧
      1 ≤ ix.len.toNat ∧ gStateCaseC2Canon.readU8 ix.ptr = 23 := by
    cases hp : parseIxOnly ACC_MEM_LO gStateCaseC2Canon with
    | err _ _ => exact Bool.noConfusion (hp ▸ hP)
    | ok v s' =>
      rw [hp] at hP
      have hs' := PureM.parseIxOnly ACC_MEM_LO gStateCaseC2Canon v s' hp
      subst hs'
      rcases v with ⟨n, acc, ix, pid⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
      exact ⟨n, acc, ix, pid, rfl, hP.1, hP.2⟩
  have hMSt : MemStackOr (gStateMOf gStateCaseC2Canon) sK2
      (fun x => 17179923000 ≤ x.toNat ∧ x.toNat < gMcDataV.toNat + 12096) :=
    fun x hx => hMemKM x (Nat.le_trans (by decide) (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)))
      (fun h => hx (Or.inr h))
  have hNotMc (p n : UInt64) (h : p.toNat + n.toNat ≤ 17179923000 ∨ gMcDataV.toNat + 12096 ≤ p.toNat) :
      ∀ x, inSpan p n x → ¬ (17179923000 ≤ x.toNat ∧ x.toNat < gMcDataV.toNat + 12096) := fun x hx hmc => by
    have := hx.1
    have := hx.2
    omega
  have hRds : Dex.read sK2 gDDataV = gC2D0 ∧ Market.read sK2 gMkt1DataV = gC2M0 ∧
      PortfolioHeader.read sK2 gTakerDataV = gC2HT ∧ PortfolioHeader.read sK2 gLpDataV = gC2HL ∧
      Leg.read sK2 (legPtrAt gTakerDataV 0) = gC2LT ∧ Leg.read sK2 (legPtrAt gTakerDataV 1) = gSibVal ∧
      Leg.read sK2 (legPtrAt gLpDataV 0) = gC2LL :=
    ⟨(Dex.read_eq_of_memStackOr (sv_of_lt (by decide)) hMSt (hNotMc _ _ (by decide))).trans hRdsM.1,
     (Market.read_eq_of_memStackOr (sv_of_lt (by decide)) hMSt (hNotMc _ _ (by decide))).trans hRdsM.2.1,
     (PortfolioHeader.read_eq_of_memStackOr (sv_of_lt (by decide)) hMSt (hNotMc _ _ (by decide))).trans hRdsM.2.2.1,
     (PortfolioHeader.read_eq_of_memStackOr (sv_of_lt (by decide)) hMSt (hNotMc _ _ (by decide))).trans hRdsM.2.2.2.1,
     (Leg.read_eq_of_memStackOr (sv_of_lt (by decide)) hMSt (hNotMc _ _ (by decide))).trans hRdsM.2.2.2.2.1,
     (Leg.read_eq_of_memStackOr (sv_of_lt (by decide)) hMSt (hNotMc _ _ (by decide))).trans hRdsM.2.2.2.2.2.1,
     (Leg.read_eq_of_memStackOr (sv_of_lt (by decide)) hMSt (hNotMc _ _ (by decide))).trans hRdsM.2.2.2.2.2.2⟩
  have hLegKM (p j : UInt64) (hj : j.toNat < 8) (hp : p = gTakerDataV ∨ p = gLpDataV) :
      Leg.read sK2 (legPtrAt p j) = Leg.read (gStateMOf gStateCaseC2Canon) (legPtrAt p j) := by
    have hSp0 : STACK_MEM_HI.toNat ≤ (legPtrAt p j).toNat ∧ (legPtrAt p j).toNat + Leg.size.toNat ≤ 17179923000 := by
      have hMul : (j * Leg.size).toNat = j.toNat * 104 := by
        rw [UInt64.toNat_mul, show Leg.size.toNat = 104 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hLo : STACK_MEM_HI.toNat = 12884901888 := by decide
      have hHdr : PortfolioHeader.size.toNat = 144 := rfl
      have hLg : Leg.size.toNat = 104 := rfl
      rcases hp with rfl | rfl
      · have hP : gTakerDataV.toNat = 17179879752 := by decide
        have h1 : (gTakerDataV + PortfolioHeader.size).toNat = gTakerDataV.toNat + 144 :=
          u64_add_toNat_noWrap (by omega)
        have hA : (legPtrAt gTakerDataV j).toNat = gTakerDataV.toNat + 144 + j.toNat * 104 := by
          unfold legPtrAt slotAddr
          rw [u64_add_toNat_noWrap (by omega), h1, hMul]
        omega
      · have hP : gLpDataV.toNat = 17179901400 := by decide
        have h1 : (gLpDataV + PortfolioHeader.size).toNat = gLpDataV.toNat + 144 :=
          u64_add_toNat_noWrap (by omega)
        have hA : (legPtrAt gLpDataV j).toNat = gLpDataV.toNat + 144 + j.toNat * 104 := by
          unfold legPtrAt slotAddr
          rw [u64_add_toNat_noWrap (by omega), h1, hMul]
        omega
    exact Leg.read_eq_of_memStackOr ⟨hSp0.1, by omega⟩ hMSt (hNotMc _ _ (Or.inl hSp0.2))
  have hFrRd (o : UInt64) (ho : o.toNat + 8 ≤ 40) : sK2.readU64 (gFreshCtxV + o) = sL'.readU64 (gFreshCtxV + o) :=
    gRd64_of_mem_eq (gFreshCtxV + o) fun k hk => hsKEq.symm ▸ hMemKL _ (by
      have hF : gFreshCtxV.toNat = 12884901016 := by decide
      have h1 : (gFreshCtxV + o).toNat = gFreshCtxV.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      have h2 : (gFreshCtxV + o + k).toNat = (gFreshCtxV + o).toNat + k.toNat := u64_add_toNat_noWrap (by omega)
      omega)
  have hEnv : gStaticEnv sK2 :=
    ⟨(hFrRd 0 (by decide)).trans f0, (hFrRd 8 (by decide)).trans f8, (hFrRd 16 (by decide)).trans f16,
     (hFrRd 24 (by decide)).trans f24, (hFrRd 32 (by decide)).trans f32,
     (hRd64Out hMemKM _ (by decide)).trans hIxM.1, (hPubKM _ (by decide)).trans hEnvM.1,
     (hPubKM _ (by decide)).trans hEnvM.2.1, (hPubKM _ (by decide)).trans hEnvM.2.2.1,
     (hRd64Out hMemKM _ (by decide)).trans hEnvM.2.2.2.1, (hMemKM _ (by decide) (by decide)).trans hEnvM.2.2.2.2.1,
     (hPubKM _ (by decide)).trans hEnvM.2.2.2.2.2.1, (hRd64Out hMemKM _ (by decide)).trans hEnvM.2.2.2.2.2.2.1,
     (hMemKM _ (by decide) (by decide)).trans hEnvM.2.2.2.2.2.2.2.1,
     (hPubKM _ (by decide)).trans hEnvM.2.2.2.2.2.2.2.2.1,
     (hPubKM _ (by decide)).trans hEnvM.2.2.2.2.2.2.2.2.2.1,
     (hRd64Out hMemKM _ (by decide)).trans hEnvM.2.2.2.2.2.2.2.2.2.2.1,
     (Market.read_eq_of_memStackOr (sv_of_lt (by decide)) hMSt (hNotMc _ _ (by decide))).trans
       hEnvM.2.2.2.2.2.2.2.2.2.2.2⟩
  have hZeroTk : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 → Leg.read sK2 (legPtrAt gTakerDataV j) = zeroLeg :=
    fun j hj h0 h1 => (hLegKM gTakerDataV j hj (Or.inl rfl)).trans
      (tail_eq_c2 (f := fun j => Leg.read (gStateMOf gStateCaseC2Canon) (legPtrAt gTakerDataV j)) hITM j hj h0 h1)
  have hCore2Tk : ∀ j : UInt64, j.toNat < 8 →
      Leg.read sK2 (legPtrAt gTakerDataV j) = Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV j) := by
    intro j hj
    have hAc := gC2Canon_accounts
    by_cases h0 : j = 0
    · exact h0 ▸ hRds.2.2.2.2.1.trans hAc.2.2.2.2.1.symm
    · by_cases h1 : j = 1
      · exact h1 ▸ hRds.2.2.2.2.2.1.trans hAc.2.2.2.2.2.1.symm
      · exact (hZeroTk j hj h0 h1).trans (hAc.2.2.2.2.2.2.2.1 j hj h0 h1).symm
  have hInLpAll : ∀ j : UInt64, j.toNat < 8 → (Leg.read sK2 (legPtrAt gLpDataV j)).active = 0 := fun j hj =>
    if h0 : j = 0 then h0 ▸ (congrArg Leg.active hRds.2.2.2.2.2.2).trans (by decide)
    else (congrArg Leg.active (hLegKM gLpDataV j hj (Or.inr rfl))).trans
      (if h1 : j = 1 then h1 ▸ hILM.1 else
        tail_eq_c2 (f := fun j => (Leg.read (gStateMOf gStateCaseC2Canon) (legPtrAt gLpDataV j)).active) hILM.2 j hj
          h0 h1)
  have hSpK : sK2.stackSp = gArgsBufV := hsKEq.symm ▸ hSpK'.trans hSpL'
  have hSlotK : sK2.slot = 100 := hsKEq.symm ▸ hSlotK'.trans (hSlotL'.trans hCFr.2.1)
  have hArgsK : sK2.readU64 (gArgsBufV + TradeArgs.mktKeyOff) = gMkt1KeyV ∧
      sK2.readU64 (gArgsBufV + TradeArgs.qtyOff) = 200000 ∧
      sK2.readU64 (gArgsBufV + TradeArgs.execPriceOff) = 996900 ∧
      sK2.readU64 (gArgsBufV + TradeArgs.freshCtxOff) = gFreshCtxV :=
    ⟨hsKEq.symm ▸ hMkA, hsKEq.symm ▸ hQtyA, hsKEq.symm ▸ hPxA, hsKEq.symm ▸ hFrA.trans hFrL⟩
  exact ⟨⟨hFEq.1, hFEq.2.1, hFEq.2.2.1, hFEq.2.2.2.1, hFEq.2.2.2.2.1, hFEq.2.2.2.2.2.1, hFEq.2.2.2.2.2.2.1⟩,
    hFront, hCpi, hCFr.1, hCFr.2.1, hSetup, hsLEq.symm ▸ hSpL', hsLEq.symm ▸ hSlotL', hRead, hWrite,
    hSpK, hSlotK, hArgsK, hRds, hEnv, hZeroTk, hInLpAll, hCore2Tk, hParse⟩

end Percolator.Verify.TypedOp23LpGrowWitnessC2Pre

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessC2Pre."
