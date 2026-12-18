import Percolator.Verify.AbstractInsuranceSpecsModel
import Percolator.Verify.AbstractKernelSpecsCtx
import LeanSVM.Verify.CpiInvokeAuto
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.CpiInvokeAuto (signedCall_of_checked resolveMeta)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub stackOnly_preserves_hdr stackOnly_preserves_readPubkey
  stackOnly_preserves_readU64 stackOnly_of_memEqOutside)
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsuranceSpecs
open Kit
open TypedModuleMathAndIns
private theorem depositNavOfRun {β : Type} {kind : UInt8} {mData : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s t : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h : (depositNav kind mData >>= f) s = .ok r t) :
    ∃ nav u, StackStep s u 8 ∧ CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      (kind = 0 →
        let ins := s.readU64 (mData + MktOff.insurance)
        let fronted := s.readU64 (mData + MktOff.insFronted)
        let maxFrontBps := s.readU16 (mData + MktOff.maxFrontBps)
        nav.toNat = ins.toNat + fronted.toNat ∧ ins.toNat + fronted.toNat < 2 ^ 64 ∧
        fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat) ∧
      (kind ≠ 0 → nav = s.readU64 (mData + MktOff.buffer)) ∧
      f nav u = .ok r t := by
  unfold depositNav at h
  svm_symexec +split h
  · have hNav := u64_add_toNat_noWrap hadd
    have e := Nat.mul_le_mul_right 10_000 (UInt64.le_iff_toNat_le.mp hreq)
    rw [hmulDiv_2, hNav] at e
    exact ⟨_, s₁, hstack, cfgEq_of_swap (.mulDiv64 _ _ _) (.mulDiv64 _ _ _) hmulDiv, hframe,
      fun _ => ⟨hNav, hadd, Nat.le_trans e (Nat.div_mul_le_self _ _)⟩, fun hne => absurd hc hne, h⟩
  · exact ⟨_, s, .refl _ _, ⟨rfl, rfl, rfl⟩, .refl _ _, fun h0 => absurd h0 hc, fun _ => rfl, h⟩
set_option hygiene false in
scoped macro "depositGate% " rest:term : term =>
  `(insAccounts% srcTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      cursorChain% srcTok, poolChecks%
      accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      (inAccMem receipt 88 → inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 → AccountView.isSigner receipt s = .ok true s) ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧ $rest)
theorem Kit.depositK_run {k : UInt8} {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h : InsuranceModule.handleDepositK k input s = .ok () s') :
    depositGate%
      (k = 0 →
        let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
        let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
        let maxFrontBps := s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)
        ins.toNat + fronted.toNat < 2 ^ 64 ∧ fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat) ∧
      (inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
        ∃ nav minted newTotSh : UInt64,
          (k = 0 → nav.toNat = (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
            (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat) ∧
          (k ≠ 0 → nav = s.readU64 (AccountView.dataPtr mkt + MktOff.buffer)) ∧
          DepositPricing (s.readU64 (ix.ptr + 1)).toNat
            (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
            nav.toNat minted.toNat newTotSh.toNat ∧
          (17 ≤ ix.len.toNat → (s.readU64 (ix.ptr + 9)).toNat ≤ minted.toNat)) ∧
      (∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7) ∧
      (672 < s.stackSp.toNat →
        InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
        s.linkedCalleeProgs = [] →
        credit.contract (accKey s percProg) s.cpiHandler (poolDepositOp k) (poolCashOff k) →
        ∃ minted newTotSh : UInt64,
          let amount := s.readU64 (ix.ptr + 1)
          let nav := if k = 0 then (s.readU64 (mkt.dataPtr + MktOff.insurance)).toNat +
              (s.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat
            else (s.readU64 (mkt.dataPtr + MktOff.buffer)).toNat
          credit.allowed (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)) amount ∧
          s'.readU64 (AccountView.dataPtr mkt + poolCashOff k) =
            credit.update (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)) amount ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
            s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
          s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
            s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
          (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = newTotSh.toNat ∧
          (s'.readU64 (receipt.dataPtr + InsRecOff.shares)).toNat =
            recInitShares s receipt.dataPtr + minted.toNat ∧
          s'.readU64 (receipt.dataPtr + InsRecOff.startSlot) = s.slot ∧
          (s'.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat =
            (if recInitShares s receipt.dataPtr = 0 then recInitShares s receipt.dataPtr + minted.toNat
             else min (s.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat
               (recInitShares s receipt.dataPtr + minted.toNat)) ∧
          DepositPricing amount.toNat (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat
            nav minted.toNat newTotSh.toNat ∧
          (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ newTotSh.toNat) := by
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [requireMarketId]
  obtain ⟨nav, s1, hSt1, hCp1, hFr1, hNav0, hNavNe, h⟩ := depositNavOfRun hSp h
  svm_symexec h
  generalize mintTail : (fun x : UInt64 × UInt64 => (match x with | (m, n) => _ : SolanaM Unit)) = afterMint at h
  obtain ⟨minted, newTotSh, s2, hst2, hcp2, hFr2, hMRes, hGrow, h⟩ :
      ∃ (minted newTotal : UInt64) (u : SvmState),
        StackStep s1 u 8 ∧ CfgEq s1 u ∧ SymExec.SymFrame (fun _ => False) s1 u ∧
        DepositPricing (s.readU64 (ix.ptr + 1)).toNat
          (s1.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat nav.toNat minted.toNat newTotal.toNat ∧
        (s1.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ newTotal.toNat ∧
        afterMint (minted, newTotal) u = .ok () s' := by
    have room := hSt1.room_after (need := 8) hSp
    svm_symexec +split h
    · have ha := UInt64.lt_iff_toNat_lt.mp hreq_23
      have hm := u64_sub_toNat_noWrap (Nat.le_of_lt ha)
      have hn := u64_add_toNat_noWrap hadd
      exact ⟨_, _, s1, .refl _ _, ⟨rfl, rfl, rfl⟩, .refl _ _, Or.inl ⟨congrArg UInt64.toNat hc, ha, hm, hn, by omega⟩,
        hc ▸ Nat.zero_le _, h⟩
    · exact ⟨_, _, s1₁, hstack, cfgEq_of_swap (.mulDiv64 _ _ _) (.mulDiv64 _ _ _) hmulDiv, hframe,
        Or.inr ⟨Nat.pos_of_ne_zero fun hz => hc (UInt64.toNat_inj.mp hz), hmulDiv_1, UInt64.lt_iff_toNat_lt.mp hreq_24,
          hmulDiv_2, u64_add_toNat_noWrap hadd⟩, (u64_add_toNat_noWrap hadd).symm ▸ Nat.le_add_right _ _, h⟩
  rw [← mintTail] at h
  svm_symexec h
  obtain ⟨sm, hsm, hcpm, hSig, hRec, h⟩ := peel_receipt_init h
  have f1 : memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have f2 : memEqOutside s2.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    UInt64.le_iff_toNat_le.mp hreq.1, by svm_u64_arith, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
    hcursor_6, hcursor_7, hcursor_8, hreq_3, hreq_8, hreq_10, hreq_12, hreq_14, hreq_16, hreq_18, hreq_20,
    fun hRM hRD hR0 => ?_, UInt64.lt_iff_toNat_lt.mp hreq_11, fun hk0 => (hNav0 hk0).2, fun hTot => ?_, ?_, ?_⟩
  · rw [← stack_frame_readU32 (inAccMem_sub hRD (by decide)) f2] at hR0
    change SvmStep.ok (s.mem (receipt + ABI.accIsSignerOffset) != 0) s = _
    rw [← f2 _ (Nat.not_lt.mpr (inAccMem_sub hRM (off := ABI.accIsSignerOffset) (w := 1) (by decide)).1)]
    exact congrArg (SvmStep.ok · s) (bne_iff_ne.mpr (hSig hR0))
  · exact ⟨nav, minted, newTotSh, fun hk0 => (hNav0 hk0).1, hNavNe, stack_frame_readU64 hTot f1 ▸ hMRes,
      by svm_u64_arith⟩
  · svm_symexec h using [InsuranceModule.getClockSlot, takeAllocation]
    obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, rfl⟩ := SvmStep.ok.inj hLog
    exact deposit_cpi_trace (s' := sCpi) hCpi
  · intro hSpLo hL hLink hCore
    have hSpm : StackRoom sm 657 := ((hSt1.trans hst2).trans hsm).room_after ⟨hSpLo, hSp.2⟩
    obtain ⟨vP, vR, marketSpan⟩ := hL.spans
    obtain ⟨hF3, hRsh, hRmin⟩ := hRec vR
    svm_symexec h using [ins_clock, peel_accs7_alloc]
    have d := hL.poolRecDisj
    have hS0 : sm₈.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = newTotSh := by svm_frame_close
    have hR0 : sm₈.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
        sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) + minted := by svm_frame_close
    have hStart0 : sm₈.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = sm.slot := by svm_frame_close
    obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, hs'⟩ := SvmStep.ok.inj hLog
    have hMS8 : MemStackOr s sm₈ (moduleWrites pool receipt) := by
      unfold moduleWrites
      svm_frame_close
    obtain ⟨lo7, hi7⟩ := hstack.room_after (need := 617) hSpm
    have ecp : CfgEq s sm₇ := by
      simp only [hsm₇, hsm₆, hsm₅, hsm₄, hsm₃, hsm₂, CfgEq, writeU64_cpi, writeU32_cpi, writeU64_link,
        writeU32_link, writeU64_priv, writeU32_priv]
      exact hgetClockSlot.trans (hcpm.trans (hcp2.trans hCp1))
    obtain ⟨hL', e1, headers, market, wrt⟩ := hL.toLiquidityLayout.transport hMS8 (hstackAlloc_1.2.2.trans ecp.2.2)
      (fun _ h => h) (fun _ h => Or.inr h) (by simp) (by simp)
    have mh := headers mkt (by simp)
    have hLink8 : sm₈.linkedCalleeProgs = [] := hstackAlloc_1.2.1.trans (ecp.2.1.trans hLink)
    obtain ⟨hNW2, hI, hFr, hSt, hP, hR⟩ := cpiDepositCore_ok (poolCashOff_fit k) (by omega) (by omega) hLink8
      hstackAlloc_3 (mh.owner.trans (hreq_16.trans e1.symm)) (mh.dataLen ▸ hreq_17)
      ⟨hL', wrt.trans hL.mktCallerWritable⟩
      (e1 ▸ hstackAlloc_1.1 ▸ ecp.1 ▸ hCore) hCpi
    have logEq := readsOfMemEq (show s'.mem = sCpi.mem from (congrArg SvmState.mem hs').symm)
    rw [← market.readU64 (off := poolCashOff k) marketSpan (poolCashOff_fit k)] at hNW2 hI
    have hS' := congrArg UInt64.toNat (((logEq _).1).trans (hP.trans hS0))
    have hR' (roff : UInt64) (ho : roff.toNat + 8 ≤ InsRecOff.size.toNat) := ((logEq _).1).trans (hR roff ho)
    rw [stack_frame_readU32 (inAccMem_sub vR (by decide)) f2, stack_frame_readU64 (inAccMem_sub vR (by decide)) f2]
      at hRsh hRmin
    rw [stack_frame_readU64 (inAccMem_sub vP (by decide)) f1] at hMRes hGrow
    refine ⟨minted, newTotSh, hNW2, ((logEq _).1).trans hI,
      ((logEq _).1).trans (hFr.trans (market.readU64 marketSpan (by decide)).symm),
      ((logEq _).2).trans (hSt.trans (market.readU8 marketSpan (by decide)).symm),
      hS', ?_, ?_, ?_, ?_, hGrow⟩
    · rw [hR' InsRecOff.shares (by decide), hR0, u64_add_toNat_noWrap hadd, hRsh]
      split
      all_goals rfl
    · rw [hR' InsRecOff.startSlot (by decide), hStart0, hF3.slotEq, hFr2.slotEq, hFr1.slotEq]
    · rw [hR' InsRecOff.minShares (by decide), stack_frame_readU64 (inAccMem_sub vR (by decide)) hstackAlloc_2, hsm₇,
        SvmState.readU64_writeU64_same, minShares_deposit_nat, u64_add_toNat_noWrap hadd, hRsh, hRmin]
      by_cases hM0 : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0
      all_goals simp [recInitShares, hM0]
    · split
      · exact (hNav0 ‹_›).1 ▸ hMRes
      · rwa [← hNavNe ‹_›]
theorem Kit.exitCapOfRun {β : Type} {rData : Ptr} {delay burn : UInt64} {f : UInt64 → SolanaM β} {r : β}
    {s t : SvmState} (room : StackRoom s 49) (run : (exitCapLimit rData delay burn >>= f) s = .ok r t) :
    ∃ c u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 48 ∧ CfgEq s u ∧ u.cpiTrace = s.cpiTrace ∧
      (delay = 0 → c = 0xFFFFFFFFFFFFFFFF) ∧ (inAccMem rData InsRecOff.size.toNat → 0 < delay.toNat →
        0 < (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        burn.toNat ≤ (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (rData + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat ∧
        c.toNat = MathSpecs.floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
          (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧ f c u = .ok r t := by
  unfold exitCapLimit at run
  svm_symexec +split run using [ins_clock_cpi]
  · refine ⟨_, _, hframe, hstack, (cfgEq_of_swap (.mulDiv64 _ _ _) (.mulDiv64 _ _ _) hmulDiv).trans hgetClockSlot,
      (cpiTrace_mulDiv64 _ _ _ _ _ _ hmulDiv).trans hgetClockSlot_1,
      fun h0 => absurd (h0 ▸ hc) (by decide), fun (hv : SpanValid rData InsRecOff.size) _ =>
      ⟨hmulDiv_1, UInt64.le_iff_toNat_le.mp hreq_1, UInt64.le_iff_toNat_le.mp hreq_2, ?_⟩, run⟩
    rwa [show s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 _ by svm_frame_close] at hmulDiv_2
  · exact ⟨_, _, .refl _ _, .refl _ _, ⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl,
      fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hc, run⟩
local macro "commitExitPost% " u:ident s:ident rData:ident delay:ident burn:ident cap:ident : term =>
  `((SpanValid $rData InsRecOff.size → 0 < ($delay).toNat →
      ($u).readU64 ($rData + InsRecOff.pendingWithdrawShares) =
        ($s).readU64 ($rData + InsRecOff.pendingWithdrawShares) - $burn ∧
      (($s).readU64 ($rData + InsRecOff.pendingWithdrawShares) - $burn = 0 →
        ($u).readU64 ($rData + InsRecOff.withdrawRequestSlot) = 0 ∧
        ($u).readU64 ($rData + InsRecOff.withdrawUnlockSlot) = 0 ∧
        ($u).readU64 ($rData + InsRecOff.exitCapPayout) = 0) ∧
      (($s).readU64 ($rData + InsRecOff.pendingWithdrawShares) - $burn ≠ 0 →
        ($u).readU64 ($rData + InsRecOff.withdrawRequestSlot) =
          ($s).readU64 ($rData + InsRecOff.withdrawRequestSlot) ∧
        ($u).readU64 ($rData + InsRecOff.withdrawUnlockSlot) =
          ($s).readU64 ($rData + InsRecOff.withdrawUnlockSlot) ∧
        ($u).readU64 ($rData + InsRecOff.exitCapPayout) =
          ($s).readU64 ($rData + InsRecOff.exitCapPayout) - $cap)))
private theorem commitExitCore {β : Type} {rData : Ptr} {delay burn cap : UInt64} {f : Unit → SolanaM β} {r : β}
    {s t : SvmState} (run : (commitExitQueue rData delay burn cap >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (SymExec.WSpan (rData + InsRecOff.pendingWithdrawShares) 40) s u ∧
      StackStep s u 0 ∧ CfgEq s u ∧ u.cpiTrace = s.cpiTrace ∧ commitExitPost% u s rData delay burn cap ∧
      f () u = .ok r t := by
  unfold commitExitQueue at run
  svm_symexec +split run
  · have ⟨cg, ct⟩ : CfgEq s s₄ ∧ s₄.cpiTrace = s.cpiTrace := by
      subst hs₄ hs₃ hs₂ hs₁
      exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    exact ⟨_, by svm_frame_close, hstack, cg, ct, fun hv _ => ⟨by svm_frame_close,
      fun _ => ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩, fun h => absurd hc_1 h⟩, run⟩
  · have ⟨cg, ct⟩ : CfgEq s s₂ ∧ s₂.cpiTrace = s.cpiTrace := by
      subst hs₂ hs₁
      exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    exact ⟨_, by svm_frame_close, hstack, cg, ct, fun hv _ => ⟨by svm_frame_close, fun h => absurd h hc_1,
      fun _ => ⟨by svm_frame_close, by svm_frame_close, by rw [hs₂, SvmState.readU64_writeU64_same,
        show s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 _ by svm_frame_close]⟩⟩, run⟩
  · exact ⟨s, .refl _ _, .refl _ _, ⟨rfl, rfl, rfl⟩, rfl,
      fun _ h => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr h) hc, run⟩
theorem Kit.commitExitFrame {β : Type} {rData : Ptr} {delay burn cap : UInt64} {f : Unit → SolanaM β} {r : β}
    {s t : SvmState} (run : (commitExitQueue rData delay burn cap >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (SymExec.WSpan (rData + InsRecOff.pendingWithdrawShares) 40) s u ∧
      StackStep s u 0 ∧ CfgEq s u ∧ commitExitPost% u s rData delay burn cap ∧ f () u = .ok r t :=
  let ⟨u, hf, hs, hc, _, hq, hn⟩ := commitExitCore run
  ⟨u, hf, hs, hc, hq, hn⟩
theorem Kit.withdrawCooldown {β : Type} {s t : SvmState} {rData : Ptr} {cd : UInt64} {f : SolanaM β} {r : β}
    (room : 41 ≤ s.stackSp.toNat) (h : (do
      if cd > 0 then
        let curSlot ← InsuranceModule.getClockSlot
        let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
        let unlockSlot ← checkedAdd64 depSlot cd
        SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
      f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ CfgEq s u ∧ u.cpiTrace = s.cpiTrace ∧
      (0 < cd.toNat → (u.readU64 (rData + InsRecOff.lastDepositSlot)).toNat + cd.toNat ≤ s.slot.toNat) ∧
      f u = .ok r t := by
  svm_symexec +split h using [ins_clock_cpi]
  · exact ⟨s₁, hframe, hstack, hgetClockSlot, hgetClockSlot_1,
      fun _ => u64_add_toNat_noWrap hadd ▸ UInt64.le_iff_toNat_le.mp hreq, h⟩
  · exact ⟨s, .refl _ _, .refl _ _, ⟨rfl, rfl, rfl⟩, rfl,
      fun hp => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hp) hc, h⟩
theorem Kit.withdrawPost {I S b p r I' S' r' : UInt64} {F F' : Nat} {res res' : Bool} {W : Prop} (hS : 0 < S.toNat)
    (hb : b.toNat ≤ r.toNat) (hr : r.toNat ≤ S.toNat) (hp : p.toNat ≤ b.toNat * I.toNat / S.toNat) (hI : I' = I - p)
    (hF : F' = F) (hS' : S' = S - b) (hres : res' = res) (hR : r' = r - b) (hW : W) :
    p.toNat ≤ I.toNat ∧ I'.toNat = I.toNat - p.toNat ∧ F' = F ∧ S'.toNat = S.toNat - b.toNat ∧ res' = res ∧
      r'.toNat = r.toNat - b.toNat ∧ W ∧ (b.toNat < S.toNat →
        (∀ m : Nat, InsPoolStep m (I.toNat, F, S.toNat, res) (I'.toNat, F', S'.toNat, res')) ∧
        I.toNat * S'.toNat ≤ I'.toNat * S.toNat ∧ (I.toNat + F) * S'.toNat ≤ (I'.toNat + F') * S.toNat) := by
  have ⟨hpI, h1, h2⟩ := withdraw_capped_preserves_both I.toNat F S.toNat b.toNat p.toNat hS (Nat.le_trans hb hr) hp
  subst hI hF hS' hres hR
  rw [u64_sub_toNat_noWrap hpI, u64_sub_toNat_noWrap (Nat.le_trans hb hr), u64_sub_toNat_noWrap hb]
  exact ⟨hpI, rfl, rfl, rfl, rfl, rfl, hW, fun hlt => ⟨fun _ => .withdraw _ _ _ _ _ _ hlt hp, h1, h2⟩⟩
theorem Kit.cappedPayout {a b c : UInt64} (h : (if a ≤ b then a else b) = c) :
    c.toNat ≤ a.toNat ∧ c.toNat ≤ b.toNat ∧ (b = 0xFFFFFFFFFFFFFFFF → c = a) := by
  subst c
  split
  all_goals svm_u64_arith
private theorem depositRun {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    (depositGate% (let amount := s.readU64 (ix.ptr + 1)
        let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
        let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
        let maxFrontBps := s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)
        ins.toNat + fronted.toNat < 2 ^ 64 ∧ fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat ∧
        (inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
         let totSh := s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
         let nav := ins.toNat + fronted.toNat
         ∃ minted newTotSh : UInt64,
           ((totSh = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧
             newTotSh.toNat = nav + amount.toNat ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ newTotSh.toNat) ∨
           (0 < totSh.toNat ∧ 0 < nav ∧ 0 < minted.toNat ∧
             minted.toNat = (amount.toNat * totSh.toNat) / nav ∧ newTotSh.toNat = totSh.toNat + minted.toNat)) ∧
           (17 ≤ ix.len.toNat → (s.readU64 (ix.ptr + 9)).toNat ≤ minted.toNat)) ∧
        ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7)) ∧
    (672 < s.stackSp.toNat →
      (insAccounts% srcTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
        cursorChain% srcTok, poolChecks%
        accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
        (InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
          s.linkedCalleeProgs = [] →
          CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler → DepPostBody s s' pool receipt mkt ix)) ∧
      (∃ a : InsLiquidityAccounts, a.Parsed input s ∧
        (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core →
          s.linkedCalleeProgs = [] →
          CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler →
          a.DepositPost s s' ∧
          s'.readU8 (AccountView.dataPtr a.market + MktOff.status) =
            s.readU8 (AccountView.dataPtr a.market + MktOff.status)))) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hSig, hPO, hPM, hPP, hPMkt, hMO, hMM, hMA, hRSig, hAmt, hBnds,
    hPrice, hTr, hTail⟩ := depositK_run hSp (runOfPoolKind (g := handleDepositK) hK h)
  obtain ⟨hNav, hFr⟩ := hBnds rfl
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hSig, hPO, hPM, hPP, hPMkt, hMO, hMM, hMA, hRSig, hAmt,
    hNav, hFr, fun hTot => ?_, hTr⟩, fun hSpLo => ?_⟩
  · obtain ⟨nav, minted, newTotSh, hN, _, hDP, hMin⟩ := hPrice hTot
    exact ⟨minted, newTotSh, hN rfl ▸ hDP.imp (fun ⟨hz, hr⟩ => ⟨UInt64.toNat_inj.mp hz, hr⟩) id, hMin⟩
  · have depFacts : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
        s.linkedCalleeProgs = [] → CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler →
        DepPostBody s s' pool receipt mkt ix ∧
        s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) := by
      intro hL hLk hCore
      obtain ⟨minted, newTotSh, hNW2, hI, hFr, hSt, hS', hR', hStart, hMin, hMRes, _⟩ :=
        hTail hSpLo hL hLk hCore
      have hI' := (congrArg UInt64.toNat hI).trans (u64_add_toNat_noWrap hNW2)
      rw [poolCashOff_zero] at hI'
      refine ⟨⟨minted, newTotSh, hAmt, hI', congrArg UInt64.toNat hFr,
        congrArg (fun x => decide (x = STATUS_RESOLVED)) hSt, hS', hR', hStart, hMin, ?_⟩, hSt⟩
      simp only [ite_true, congrArg UInt64.toNat hFr, hS',
        congrArg (fun x => decide (x = STATUS_RESOLVED)) hSt] at hMRes ⊢
      refine hMRes.imp (fun ⟨z, g, e, t, dd⟩ => ⟨z, g, e, t, dd, by omega⟩) fun ⟨sp, np, mp, e, t⟩ => ?_
      have ⟨hComb, hCash⟩ := deposit_at_combined_nav_preserves_both
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat (s.readU64 (ix.ptr + 1)).toNat
      rw [← e, ← t, Nat.add_right_comm, ← hI'] at hComb
      rw [← e, ← t, ← hI'] at hCash
      exact ⟨sp, np, mp, e, t, fun _ => t ▸ e ▸ hI'.symm ▸ .deposit _ _ _ _ _ np, hComb, hCash⟩
    refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hSig, hPO, hPM, hPP, hPMkt, hMO, hMM,
      fun hL hLk hCore => (depFacts hL hLk hCore).1⟩,
      ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
        ⟨hP, h10, hIx9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩, fun hL hLk hCore => ?_⟩⟩
    obtain ⟨⟨_, _, _, hI', hF', _, _, hR', _, _, hM⟩, hSt'⟩ := depFacts hL hLk hCore
    refine ⟨?_, hSt'⟩
    dsimp only [InsLiquidityAccounts.DepositPost]
    rcases hM with ⟨hz, _, hMEq, hNT, _, _⟩ | ⟨hPos, hNavPos, hMPos, hMEq, hNT, _⟩
    · simp only [insDepositMintNat, hz, ite_true, ← hMEq]
      exact ⟨by omega, hR', hNT, hI', hF'⟩
    · simp only [insDepositMintNat, Nat.ne_of_gt hPos, Nat.ne_of_gt hNavPos, ite_false, ← hMEq]
      exact ⟨hMPos, hR', hNT, hI', hF'⟩
theorem compiled_deposit_pricing_and_cpi {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    type_of% ((depositRun hSp hK h).1) := (depositRun hSp hK h).1
theorem compiled_insDeposit_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    type_of% (((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).1) := ((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).1
theorem depositSpec_of_run {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    type_of% (((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).2) := ((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).2
theorem compiled_deposit_minShares_and_latest_startSlot {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    insAccounts% srcTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% srcTok,
      (InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
      s.linkedCalleeProgs = [] →
      CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler → ∃ minted : UInt64,
        let prior := recInitShares s (AccountView.dataPtr receipt)
        let oldMin := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat
        let newBal := prior + minted.toNat
        s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = newBal ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat =
          (if prior = 0 then newBal else min oldMin newBal) ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat ≤ newBal) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hP, _, _, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, _, _, _, _, _, _, _, hRef⟩ :=
    compiled_insDeposit_refines_insPoolStep hSpLo hSpHi hK h
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP,
    hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, fun hLay hLk hCore => ?_⟩
  obtain ⟨minted, _, _, _, _, _, _, hRec, hStart, hMin, _⟩ := hRef hLay hLk hCore
  refine ⟨minted, hStart, hRec, hMin, hMin ▸ ?_⟩
  split
  all_goals omega
theorem Kit.withdrawLayoutAfterWrites {s t : SvmState}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
    (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (moduleWrites pool receipt)) (hPv : t.callerSlotPrivileges = s.callerSlotPrivileges) :
    InsWithdrawLayoutOk t pool receipt owner dex mkt destTok mint vaultPda tokProg percProg ∧
      accKey t percProg = accKey s percProg ∧ WireAuto.CpiBufAuto.HdrEq s t mkt ∧
      AccMemUnchanged s t mkt.dataPtr MktOff.size ∧
      SplTokenSpecs.accCallerWritable t mkt = SplTokenSpecs.accCallerWritable s mkt :=
  let ⟨layout, key, hdr, market, wrt⟩ := hL.toLiquidityLayout.transport hF hPv
    ((List.Sublist.refl _).cons pool |>.cons_cons mkt |>.cons_cons dex |>.subset) (by simp_all) (by simp) (by simp)
  ⟨⟨layout, fun e => hL.poolNotCoreOwned ((hdr pool (by simp)).owner.symm.trans (e.trans key))⟩,
    key, hdr mkt (by simp), market, wrt⟩
abbrev Kit.PoolWithdrawalInvocation (s : SvmState) (percProg mkt pool : AccountView) (op : UInt8)
    (tag payout : UInt64) : Prop :=
  ∃ (sCpi : SvmState) (inv : CpiInvocation), isProgInv (accKey s percProg) sCpi.mem inv ∧ inv.dataLen = 9 ∧
    sCpi.mem inv.dataPtr = op ∧ memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧ inv.seedsLen = 1 ∧
    decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr) (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
      some (poolSignerBytes tag (accKey s mkt) (s.readU64 (pool.dataPtr + InsPoolOff.cooldownSlots))
        (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)) (s.readU8 (pool.dataPtr + InsPoolOff.bump)))
theorem Kit.signedWithdrawal {s t u : SvmState} {k : UInt8}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView} {accs7 payout : UInt64}
    (hLink : t.linkedCalleeProgs = [])
    (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (moduleWrites pool receipt)) (hSp : 736 < t.stackSp.toNat)
    (hSp' : t.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hCp : t.cpiHandler = s.cpiHandler)
    (hPv : t.callerSlotPrivileges = s.callerSlotPrivileges)
    (hA : CoreAccountTable t accs7 dex mkt pool destTok mint vaultPda tokProg)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k))
    (h : cpiWithdrawInsurance percProg accs7 payout mkt.keyPtr (pool.dataPtr + InsPoolOff.cooldownSlots)
      (pool.dataPtr + InsPoolOff.withdrawDelaySlots) (t.readU8 (pool.dataPtr + InsPoolOff.bump))
      (poolWithdrawOp k) (poolTag k) t = .ok () u) :
    (SplTokenSpecs.accCallerWritable s mkt = true → debit.effects s t u pool receipt mkt (poolCashOff k) payout) ∧
    (∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
      u.readU64 (receipt.dataPtr + roff) = t.readU64 (receipt.dataPtr + roff)) ∧
    PoolWithdrawalInvocation s percProg mkt pool (poolWithdrawOp k) (poolTag k) payout := by
  unfold moduleWrites at hF
  obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
  have hD5 := hL.poolRecDisj
  have e4 : t.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) := by svm_frame_close
  have e5 : t.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) := by svm_frame_close
  have e6 : t.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) =
      s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) := by svm_frame_close
  obtain ⟨hL', hKc, hHm, hU, hWrt⟩ := withdrawLayoutAfterWrites hL hF hPv
  let cooldownPtr := AccountView.dataPtr pool + InsPoolOff.cooldownSlots
  let delayPtr := AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots
  have hCdMem : inAccMem cooldownPtr 8 := inAccMem_sub hvP (by decide)
  have hDelMem : inAccMem delayPtr 8 := inAccMem_sub hvP (by decide)
  unfold cpiWithdrawInsurance at h
  svm_symexec h 8
  rw [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2] at h
  subst ht₁
  replace h : (writeCoreCall buf percProg dex mkt pool destTok mint vaultPda tokProg (poolWithdrawOp k) payout >>=
      fun _ => writeInsPoolPdaSeedsD (buf + 560) mkt.keyPtr cooldownPtr delayPtr
        (t.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)) (poolTag k) >>= fun _ =>
      sysInvokeSignedC buf (buf + 152) 7 (buf + 640) 1 >>= fun rc => SolanaM.require (rc == 0) rc)
      (SymExec.withStackSp t buf) = .ok () u := by
    simpa only [writeCoreCall, coreMetas, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
      UInt64.reduceAdd] using h
  obtain ⟨⟨⟩, prepared, hW, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, callState, hS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨sc, -, -, -, hLkC, sf, sd⟩ := poolSeedGroup (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (by svm_frame_arith) (inAccMem_sub (off := ABI.accKeyOffset) hL'.mktMem (by decide)) hCdMem
    ⟨Nat.le_trans (by svm_frame_arith) hDelMem.1, hDelMem.2⟩ hS
  have hUl := writeCoreCall_linked hW
  obtain ⟨effects, hRe, prog, len, opEq, amount, pre⟩ := marketCpiEffects hL'.toLiquidityLayout
    (fun a ha => by simpa [or_comm, or_left_comm, hL'.poolNotCoreOwned] using ha) (off := poolCashOff k)
    (poolCashOff_fit k) hbuf hSp hSp' (by decide) hW (sc (by svm_frame_arith) (by svm_frame_arith))
    (fun x hx => sf x (by svm_frame_arith))
    (hHm.owner.trans (hMktOwn.trans hKc.symm)) (hHm.dataLen ▸ hMktLen) (hKc ▸ hCp ▸ hCore) hLink
    (hLkC.trans hUl) (signedCall_of_checked h).run
  have hk3 : prepared.readU64 delayPtr = t.readU64 delayPtr := stack_frame_readU64 hDelMem pre
  refine ⟨fun wrt => ?_, hRe, callState, _, hKc ▸ prog, len, opEq, amount, rfl, ?_⟩
  · obtain ⟨hLe, hI, hFr, hSt, hPo, -⟩ := effects (hWrt.trans wrt)
    rw [← hU.readU64 hvM (poolCashOff_fit k)] at hLe hI
    rw [← hU.readU64 hvM (by decide)] at hFr
    rw [← hU.readU8 hvM (by decide)] at hSt
    exact ⟨hLe, hI, hFr, hSt, hPo, hRe⟩
  rw [← hHm.key, ← e4, ← e5, ← e6, ← hk3]
  simpa only [decodeCpiInvocation, memReadU64_eq_readU64, u64_add_assoc, UInt64.reduceAdd, cooldownPtr, delayPtr,
    show accKey t mkt = readPubkey t (mkt + ABI.accKeyOffset) from rfl] using sd pre
/-- The payout `handleWithdraw` asks Core for: the live pro-rata share of the pool cash, capped by the locked exit
    quote when a withdraw delay is configured. The Core CPI runs exactly when it is positive. This is the payout on
    a live market: `mkt` owned by Percolator, full size, market magic, and `marketId` equal to the pool's. For an
    invalid or reused market the handler forces the cash to zero (`InsuranceModule.lean:708-715`), so it pays `0`. -/
abbrev Kit.withdrawPayoutNat (s : SvmState) (pool receipt mkt : AccountView) (ix : LeanSVM.ByteSlice)
    (cashOff : UInt64) : Nat :=
  let burn := (s.readU64 (ix.ptr + 1)).toNat
  let live := mulDivNat burn (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
    (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
  if (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat = 0 then live
  else min live (mulDivNat burn (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
    (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat)
abbrev Kit.WithdrawConsumeBody (s s' : SvmState) (receipt : AccountView) (ix : LeanSVM.ByteSlice) : Prop :=
  let r := AccountView.dataPtr receipt
  let burn := s.readU64 (ix.ptr + 1)
  let pend := s.readU64 (r + InsRecOff.pendingWithdrawShares)
  let xCap := s.readU64 (r + InsRecOff.exitCapPayout)
  burn.toNat ≤ pend.toNat ∧ s'.readU64 (r + InsRecOff.pendingWithdrawShares) = pend - burn ∧
  (pend = burn → s'.readU64 (r + InsRecOff.withdrawRequestSlot) = 0 ∧
    s'.readU64 (r + InsRecOff.withdrawUnlockSlot) = 0 ∧ s'.readU64 (r + InsRecOff.exitCapPayout) = 0) ∧
  (pend ≠ burn → s'.readU64 (r + InsRecOff.withdrawRequestSlot) = s.readU64 (r + InsRecOff.withdrawRequestSlot) ∧
    s'.readU64 (r + InsRecOff.withdrawUnlockSlot) = s.readU64 (r + InsRecOff.withdrawUnlockSlot) ∧
    (s'.readU64 (r + InsRecOff.exitCapPayout)).toNat =
      xCap.toNat - MathSpecs.floorMulDiv burn.toNat xCap.toNat pend.toNat)
theorem compiled_deposit_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ AccountView.nextCursor pool s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧ AccountView.nextCursor owner s = .ok dex s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ accKey s mkt = readPubkey s (pool.dataPtr + InsPoolOff.market) ∧
      s.readU32 (mkt.dataPtr + MktOff.magic) = MAGIC_MARKET ∧
      s.readU64 (pool.dataPtr + InsPoolOff.marketId) = s.readU64 (mkt.dataPtr + MktOff.marketId) := by
  replace h := runOfPoolKind (g := handleDepositK) hK h
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [requireMarketId]
  exact ⟨n, pool, receipt, owner, dex, mkt, ix, progId, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3,
    hreq_14, hreq_18, hreq_19⟩
/-! ### Issue #98 companion fixes (Items 5b, 6) -/
/-- Issue #98 Item 5b: `InsuranceModule.handleDeposit` requires `ix.len = 9 ∨ 17 ≤ ix.len.toNat`. -/
theorem insuranceModule_deposit_enforces_ix_len {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ (ix.len = 9 ∨ 17 ≤ ix.len.toNat) := by
  replace h := runOfPoolKind (g := handleDepositK) hK h
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  exact ⟨n, pool, ix, progId, hparse, hreq.2.elim Or.inl (fun h17 => Or.inr (UInt64.le_iff_toNat_le.mp h17))⟩
/-- Issue #98 Item 5b (rejection): `handleDepositK` rejects truncated `10 ≤ ix.len < 17` payloads. -/
theorem insuranceModule_depositK_rejects_truncated_minShares {kind : UInt8} {input : Ptr} {s : SvmState}
    {n : UInt64} {pool : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (hTrunc : 10 ≤ ix.len.toNat ∧ ix.len.toNat < 17) :
    InsuranceModule.handleDepositK kind input s = .err Err.invalidInstructionData s := by
  have hCond : (n >= 10 && (ix.len == 9 || ix.len >= 17)) = false := by
    simp [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
    omega
  unfold InsuranceModule.handleDepositK
  simp only [Bind.bind, SolanaM.bind, hp, SolanaM.require, hCond, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
/-- Issue #98 Item 6: `InitPool` enforces `2_060_160 ≤ rentLamports` (`(128 + InsPoolOff.size) * 6_960`). -/
theorem insuranceModule_initPool_enforces_rent_floor_168 {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleInitPool input s = .ok () s') :
    ∃ (pool payer mkt dex mint perc sys : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s ∧
      2_060_160 ≤ (s.readU64 (ix.ptr + 10)).toNat ∧
      (128 + InsPoolOff.size.toNat) * 6_960 ≤ (s.readU64 (ix.ptr + 10)).toNat := by
  unfold InsuranceModule.handleInitPool at h
  svm_symexec h
  replace h := peel_optLoadU8 (peel_optLoad h)
  svm_symexec h
  exact ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hparse,
    UInt64.le_iff_toNat_le.mp hreq_8, UInt64.le_iff_toNat_le.mp hreq_8⟩

def CoreBufDepositCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  credit.contract percProgId hCpi IxOp.depositBuffer MktOff.buffer

theorem cpiDepositBuffer_ok
    {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView} {accs7 : Ptr} {amount : UInt64}
    {s s' : SvmState} (hSpLo : 560 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLink : s.linkedCalleeProgs = [])
    (table : CoreAccountTable s accs7 dex mkt owner srcTok mint vaultPda tokProg)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hCore : CoreBufDepositCpiContract (accKey s percProg) s.cpiHandler)
    (h : cpiDepositInsurance percProg accs7 amount IxOp.depositBuffer s = .ok () s') :
    credit.effects s s s' pool receipt mkt MktOff.buffer amount :=
  cpiDepositCore_ok (by decide) hSpLo hSpHi hLink table hMktOwn hMktLen hLayout hCore h
/-- Kind-one deposits derive cash growth and share growth from the compiled handler. -/
theorem compiled_bufferDeposit_growth {input : Ptr} {s s' : SvmState}
    (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 1 s) (run : handleDeposit input s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
      (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
          a.tokenProgram a.core → s.linkedCalleeProgs = [] →
        CoreBufDepositCpiContract (accKey s a.core) s.cpiHandler →
        (s'.readU64 (a.market.dataPtr + MktOff.buffer)).toNat =
          (s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat + (s.readU64 (a.ix.ptr + 1)).toNat ∧
        (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ≤
          (s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, _, _, _, _, _, _, _, _, _, _, _, _, _, hTail⟩ :=
    depositK_run ⟨by omega, hi⟩ (runOfPoolKind (g := handleDepositK) kind run)
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    ⟨hP, h10, hIx9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩, fun hL hLk hCore => ?_⟩
  obtain ⟨_, _, hNW, hI, _, _, hS', _, _, _, _, hGrow⟩ := hTail room hL hLk hCore
  exact ⟨(congrArg UInt64.toNat hI).trans (u64_add_toNat_noWrap hNW), hS'.symm ▸ hGrow⟩
set_option hygiene false in
local macro "withdrawAccs% " rest:term : term =>
  `(insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok, $rest)
set_option hygiene false in
scoped macro "withdrawGate% " rest:term : term =>
  `(insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      cursorChain% destTok, poolChecks%
      accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       s.linkedCalleeProgs = [] → contract (accKey s percProg) s.cpiHandler →
       (0 < withdrawPayoutNat s pool receipt mkt ix cashOff → SplTokenSpecs.accCallerWritable s mkt = true) →
       ∃ payout : UInt64, $rest))
private theorem withdrawalKRun {input : Ptr} {k : UInt8} {s s' : SvmState}
    {cashOff tag : UInt64} {op : UInt8} {contract : Pubkey → VerifyCpiHandler → Prop}
    (offEq : cashOff = poolCashOff k) (opEq : op = poolWithdrawOp k) (tagEq : tag = poolTag k)
    (contractEq : contract = fun pid handler => CoreWithdrawCpiContract pid handler op cashOff)
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleWithdrawK k input s = .ok () s') :
    ((∃ (n : UInt64) (pool receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ AccountView.nextCursor pool s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
        0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
        0 < (s.readU64 (ix.ptr + 1)).toNat ∧ (s.readU64 (ix.ptr + 1)).toNat ≤
          (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat)) ∧
    (withdrawAccs% accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market)) ∧
    (withdrawGate% let burn := (s.readU64 (ix.ptr + 1)).toNat
       let rSh := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
       let cd := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
       let dly := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat
       let xCap := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
       let pend := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat
       let I := (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let F := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I' := (s'.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let F' := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S' := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < burn ∧ burn ≤ rSh ∧ rSh ≤ S ∧ 0 < S ∧
       (0 < cd → (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat + cd ≤ s.slot.toNat) ∧
       (payout.toNat ≤ mulDivNat burn I S ∧ (dly = 0 → payout.toNat = mulDivNat burn I S) ∧
        (0 < dly → payout.toNat ≤ mulDivNat burn xCap pend)) ∧ payout.toNat ≤ I ∧
       I' = I - payout.toNat ∧ F' = F ∧ S' = S - burn ∧ res' = res ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = rSh - burn ∧
       (0 < payout.toNat → PoolWithdrawalInvocation s percProg mkt pool op tag payout) ∧
       (burn < S → (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
         I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S)) ∧
    (withdrawAccs% (accOwner s mkt = accKey s percProg →
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       s.linkedCalleeProgs = [] → contract (accKey s percProg) s.cpiHandler →
       0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
       WithdrawConsumeBody s s' receipt ix)) ∧
    (withdrawGate% let I := (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let I' := (s'.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       payout.toNat = withdrawPayoutNat s pool receipt mkt ix cashOff ∧ payout.toNat ≤ I ∧ I' = I - payout.toNat ∧
       (0 < payout.toNat → PoolWithdrawalInvocation s percProg mkt pool op tag payout))) ∧
    ((withdrawAccs% accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem mkt (88 + MktOff.size.toNat) →
       inAccMem percProg 88 → s'.cpiTrace ≠ s.cpiTrace →
       accOwner s mkt = accKey s percProg ∧
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId))) ∧
    (withdrawAccs% (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
       inAccMem mkt (88 + MktOff.size.toNat) →
       spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr receipt) InsRecOff.size →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ≠
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       s'.cpiTrace = s.cpiTrace ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1)))) := by
  subst cashOff op tag contract
  unfold InsuranceModule.handleWithdrawK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := withdrawMinRead h
  svm_symexec h
  obtain ⟨sA, hFA, hStA, hCpA, hCt, hCdOk, h⟩ := withdrawCooldown (Nat.le_trans (by decide) (Nat.le_of_lt hSpLo)) h
  svm_symexec h using [exitCapOfRun]
  have hM : memEqOutside sA.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  suffices body : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from
    ⟨⟨⟨n, pool, receipt, owner, ix, progId, hparse, hcursor, hcursor_1, hreq_3, fun hPM hRM hD => by
        have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hRM (by decide)
        have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
        simp (disch := decide) only [stackWord hvP hM, stackWord hvR hM] at hexitCapLimit_3
        obtain ⟨-, hLe, hSl, -⟩ := hexitCapLimit_3 hvR hD
        exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_16, hLe, hFA.slotEq ▸ hSl⟩⟩,
      body.1, body.2.1, body.2.2.1, body.2.2.2.1⟩, body.2.2.2.2.1, body.2.2.2.2.2⟩
  replace h := peel_optLoadBool h
  have hM1 : memEqOutside sA₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have pre := stackOnly_of_memEqOutside hM1
  svm_symexec h using [commitExitCore]
  generalize hp : (if livePayout ≤ capLimit then livePayout else capLimit) = payout at h
  obtain ⟨hPL, hPC, hPM⟩ := cappedPayout hp
  have hCfg6 : CfgEq s sA₆ := hcommitExitQueue.trans (by
    rw [hsA₅, hsA₄, hsA₃]
    exact (cfgEq_of_swap (.mulDiv64 _ _ _) (.mulDiv64 _ _ _) hmulDiv).trans (hexitCapLimit.trans hCpA))
  have zeroTrace (h0 : payout = 0) : s'.cpiTrace = s.cpiTrace := by
    have ht := h
    rw [ite_eq_right (h0.symm ▸ (by decide : ¬ ((0 : UInt64) > 0)))] at ht
    rw [hsA₅, hsA₄, hsA₃] at hcommitExitQueue_1
    exact (cpiTrace_log64 _ _ _ _ _ _ _ _ ht).trans
      (hcommitExitQueue_1.trans ((cpiTrace_mulDiv64 _ _ _ _ _ _ hmulDiv).trans (hexitCapLimit_1.trans hCt)))
  have tailAll (hMktOwn : accOwner s mkt = accKey s percProg)
      (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
      (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
      (hLk : s.linkedCalleeProgs = [])
      (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k)) :
      (∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
        s'.readU64 (AccountView.dataPtr receipt + roff) = sA₆.readU64 (AccountView.dataPtr receipt + roff)) ∧
      ((0 < payout.toNat → SplTokenSpecs.accCallerWritable s mkt = true) →
        debit.effects s sA₆ s' pool receipt mkt (poolCashOff k) payout ∧
        (0 < payout.toNat →
          PoolWithdrawalInvocation s percProg mkt pool (poolWithdrawOp k) (poolTag k) payout)) := by
    obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
    have hF : MemStackOr s sA₆ (moduleWrites pool receipt) := by
      unfold moduleWrites
      svm_frame_close
    have ⟨hlo, hhi⟩ : StackRoom sA₆ 793 := (hStA.trans hstack).room_after ⟨hSpLo, hSpHi⟩
    svm_symexec +split h using [peel_accs7_alloc]
    · obtain ⟨⟨⟩, sC, hCpi, h⟩ := (bind_ok_iff ..).mp h
      svm_symexec h
      obtain ⟨effects, receiptEq, signed⟩ := signedWithdrawal
        (hstackAlloc_1.2.1.trans (hCfg6.2.1.trans hLk)) hL
        (fun x hx => (hstackAlloc_2 x (fun h => hx (Or.inl h))).trans (hF x hx)) (by omega) (by omega)
        (hstackAlloc_1.1.trans hCfg6.1) (hstackAlloc_1.2.2.trans hCfg6.2.2) hstackAlloc_3
        hMktOwn hMktLen hCore hCpi
      have logEq := readsOfMemEq hlog_1
      have receiptKept (roff : UInt64) (ho : roff.toNat + 8 ≤ InsRecOff.size.toNat) :=
        ((logEq _).1).trans ((receiptEq roff ho).trans (stack_frame_readU64 (inAccMem_sub hvR ho) hstackAlloc_2))
      refine ⟨receiptKept, fun wrt => ?_⟩
      obtain ⟨allowed, cash, front, status, shares, -⟩ := effects (wrt (UInt64.lt_iff_toNat_lt.mp hc))
      exact ⟨⟨allowed, ((logEq _).1).trans cash, ((logEq _).1).trans front, ((logEq _).2).trans status,
        ((logEq _).1).trans (shares.trans (stack_frame_readU64 (inAccMem_sub hvP (by decide)) hstackAlloc_2)),
        receiptKept⟩, fun _ => signed⟩
    · have zero : payout = 0 := UInt64.le_zero_iff.mp (UInt64.not_lt.mp hc)
      have market := (withdrawLayoutAfterWrites hL hF hCfg6.2.2).2.2.2.1
      have logEq := readsOfMemEq hlog_1
      exact ⟨fun _ _ => (logEq _).1, fun _ => ⟨⟨zero ▸ Nat.zero_le _,
        by rw [zero, show debit.update _ 0 = _ from UInt64.sub_zero _, (logEq _).1,
          ← market.readU64 hvM (poolCashOff_fit k)], ((logEq _).1).trans (market.readU64 hvM (by decide)).symm,
        ((logEq _).2).trans (market.readU8 hvM (by decide)).symm, (logEq _).1, fun _ _ => (logEq _).1⟩,
        by simp [zero]⟩⟩
  have hm2Split (hPM : inAccMem pool (88 + InsPoolOff.size.toNat)) (hMM : inAccMem mkt (88 + MktOff.size.toNat)) :
      (((readPubkey sA₁ (AccountView.ownerPtr mkt) = readPubkey sA₁ (AccountView.keyPtr percProg) ∧
          sA₁.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) ∧
          sA₁.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET) ∧
        s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
          s.readU64 (pool.dataPtr + InsPoolOff.marketId)) ∨ payout = 0 := by
    have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
    have hvM : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hMM (by decide)
    have hm2 := hmulDiv_2
    split at hm2
    · rename_i hc
      rw [stackWord hvM hM1 (by decide), stackWord hvP hM1 (by decide)] at hc
      exact Or.inl hc
    · exact Or.inr
        (UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero (Nat.le_trans hPL (Nat.le_of_eq (hm2.trans (by simp))))))
  refine ⟨?bind, ?live, ?consume, ?exact, ?mktId, ?mismatch⟩
  all_goals refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    ?_⟩
  case' live | exact => refine ⟨UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2, ?_⟩
  all_goals refine ⟨hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8,
    ?_⟩
  case bind => exact hreq_9
  case mktId =>
    exact ⟨hreq_9, fun hPM hMM hCM hNe => (hm2Split hPM hMM).elim (fun hc => by
      have hvM : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hMM (by decide)
      have mh := stackOnly_preserves_hdr pre (WireAuto.CpiBufAuto.inAccMem.mono hMM (by decide))
      exact ⟨mh.owner.symm.trans (hc.1.1.1.trans (stackOnly_preserves_hdr pre hCM).key),
        UInt64.le_iff_toNat_le.mp (mh.dataLen ▸ hc.1.1.2),
        (stack_frame_readU32 (inAccMem_sub hvM (by decide)) hM1).symm.trans hc.1.2, hc.2⟩)
      fun h0 => absurd (zeroTrace h0) hNe⟩
  case mismatch =>
    intro hPM hRM hMM hDisj hIdNe
    refine (hm2Split hPM hMM).elim (fun hc => absurd hc.2 hIdNe) fun h0 => by
      rw [ite_eq_right (h0.symm ▸ (by decide : ¬ ((0 : UInt64) > 0)))] at h
      cases h
      have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
      have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hRM (by decide)
      have _ := spansDisjoint_sub_left (o1 := InsPoolOff.totalShares) (w1 := 8) hvP (by decide) hDisj
      have _ := spansDisjoint_sub_left (o1 := InsRecOff.shares) (w1 := 8) hvR (by decide) (spansDisjoint_symm hDisj)
      exact ⟨zeroTrace h0, show sA₆.readU64 _ = _ by svm_frame_close, show sA₆.readU64 _ = _ by svm_frame_close⟩
  case' live | exact => refine ⟨hreq_3, hreq_4, hreq_6, hreq_7, hreq_9, hreq_11, hreq_13, hreq_14, hreq_15, ?_⟩
  all_goals intro hMktOwn hMktLen hMktMag
  case' live | exact => intro hMktId
  all_goals intro hL hLk hCore
  all_goals obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
  all_goals obtain ⟨receiptEq, tail⟩ := tailAll hMktOwn hMktLen hL hLk hCore
  all_goals simp (disch := decide) only [stackWord hvP hM, stackWord hvR hM] at hexitCapLimit_2 hexitCapLimit_3 hCdOk
  all_goals have hD5 := hL.poolRecDisj
  case' live | exact =>
    have mh := stackOnly_preserves_hdr pre (WireAuto.CpiBufAuto.inAccMem.mono hL.mktMem (by decide))
    have ph := stackOnly_preserves_hdr pre hL.percMem
    rw [ite_eq_left ⟨⟨⟨mh.owner.trans (hMktOwn.trans ph.key.symm), mh.dataLen ▸ UInt64.le_iff_toNat_le.mpr hMktLen⟩,
      (stack_frame_readU32 (inAccMem_sub hvM (by decide)) hM1).trans hMktMag⟩,
      by rw [stackWord hvM hM1 (by decide), stackWord hvP hM1 (by decide), hMktId]⟩,
      stackWord hvM hM1 (poolCashOff_fit k)] at hmulDiv_2
    have hPay : payout.toNat = withdrawPayoutNat s pool receipt mkt ix (poolCashOff k) := by
      simp only [withdrawPayoutNat]
      split
      · rename_i hd
        exact (congrArg UInt64.toNat (hPM (hexitCapLimit_2 (UInt64.toNat_inj.mp hd)))).trans hmulDiv_2
      · rename_i hd
        refine .trans ?_ (congr (congrArg min hmulDiv_2) (hexitCapLimit_3 hvR (Nat.pos_of_ne_zero hd)).2.2.2)
        rw [← hp, apply_ite UInt64.toNat, Nat.min_def]
        simp only [UInt64.le_iff_toNat_le]
    intro wrt
    obtain ⟨⟨hPayLe, cash, front, status, shares, -⟩, signed⟩ := tail fun pos => wrt (hPay ▸ pos)
  case live =>
    have hPI := Nat.le_trans hPL (Nat.le_of_eq hmulDiv_2)
    exact ⟨payout, UInt64.lt_iff_toNat_lt.mp hreq_16, UInt64.le_iff_toNat_le.mp hreq_18,
      UInt64.le_iff_toNat_le.mp hreq_17, hmulDiv_1, hCdOk,
      ⟨hPI, fun h0 => (congrArg UInt64.toNat (hPM (hexitCapLimit_2 (UInt64.toNat_inj.mp h0)))).trans hmulDiv_2,
        fun hd => Nat.le_trans hPC (Nat.le_of_eq (hexitCapLimit_3 hvR hd).2.2.2)⟩,
      withdrawPost hmulDiv_1 (UInt64.le_iff_toNat_le.mp hreq_18) (UInt64.le_iff_toNat_le.mp hreq_17) hPI cash
        (congrArg UInt64.toNat front) (shares.trans (by svm_frame_close)) (by rw [status])
        ((receiptEq _ (by decide)).trans (by svm_frame_close)) signed⟩
  case consume =>
    intro hD
    have k5 (off : UInt64) (h1 : 88 ≤ off.toNat) (h2 : off.toNat + 8 ≤ 128) :
        sA₅.readU64 (AccountView.dataPtr receipt + off) = s.readU64 (AccountView.dataPtr receipt + off) := by
      svm_frame_close
    simp (disch := decide) only [stackWord hvP hM, k5, ← receiptEq] at hexitCapLimit_3 hcommitExitQueue_2
    obtain ⟨_, hLe, -, hCap⟩ := hexitCapLimit_3 hvR hD
    obtain ⟨hP6, hClr, hPart⟩ := hcommitExitQueue_2 hvR hD
    refine ⟨hLe, hP6, fun he => hClr (by simp [he]), fun hne => ?_⟩
    obtain ⟨a, b, c⟩ := hPart fun h0 => hne (by simpa using UInt64.sub_eq_iff_eq_add.mp h0)
    exact ⟨a, b, by rw [c, u64_sub_toNat_noWrap (Nat.le_trans (Nat.le_of_eq hCap) (Nat.div_le_of_le_mul
      (Nat.mul_le_mul_right _ hLe))), hCap]⟩
  case exact =>
    exact ⟨payout, hPay, hPayLe, (congrArg UInt64.toNat cash).trans (u64_sub_toNat_noWrap hPayLe), signed⟩
theorem Kit.withdrawalRun {input : Ptr} {k : UInt8} {s s' : SvmState}
    {cashOff tag : UInt64} {op : UInt8} {contract : Pubkey → VerifyCpiHandler → Prop}
    (offEq : cashOff = poolCashOff k) (opEq : op = poolWithdrawOp k) (tagEq : tag = poolTag k)
    (contractEq : contract = fun pid handler => CoreWithdrawCpiContract pid handler op cashOff)
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% (withdrawalKRun offEq opEq tagEq contractEq hSpLo hSpHi (runOfPoolKind hK h)).1 :=
  (withdrawalKRun offEq opEq tagEq contractEq hSpLo hSpHi (runOfPoolKind hK h)).1
section
variable {input : Ptr} {k : UInt8} {s s' : SvmState} (hSpLo : 888 < s.stackSp.toNat)
  (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hK : peekPoolKind input s = .ok k s)
  (h : InsuranceModule.handleWithdraw input s = .ok () s')
include hSpLo hSpHi hK h
theorem compiled_insWithdraw_refines_gen : type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.1
theorem compiled_withdraw_timer_gate : type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).1
theorem compiled_withdraw_consumes_pending :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.1
theorem compiled_withdraw_exact_payout :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.2) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.2
end
-- Conditional marketId binding for `handleWithdraw` is proven at `compiled_withdraw_live_binds_marketId` (final leaf).
theorem withdraw_exact_payout_nonzero {burn dly xCap pend I S payout : Nat}
    (hEq : payout = if dly = 0 then mulDivNat burn I S else min (mulDivNat burn I S) (mulDivNat burn xCap pend))
    (hS : 0 < S) (hLive : S ≤ burn * I) (hPend : 0 < dly → 0 < pend)
    (hCap : 0 < dly → pend ≤ burn * xCap) : 0 < payout := by
  subst hEq
  split
  · exact Nat.div_pos hLive hS
  · rename_i hd
    exact Nat.lt_min.mpr ⟨Nat.div_pos hLive hS, Nat.div_pos (hCap (Nat.pos_of_ne_zero hd))
      (hPend (Nat.pos_of_ne_zero hd))⟩

theorem compiled_insWithdraw_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% ((withdrawalRun (contract := CoreInsWithdrawCpiContract) poolCashOff_zero.symm
      poolWithdrawOp_zero.symm poolTag_zero.symm rfl hSpLo hSpHi hK h).2.2.1) :=
  (withdrawalRun poolCashOff_zero.symm poolWithdrawOp_zero.symm poolTag_zero.symm rfl hSpLo hSpHi hK h).2.2.1
theorem compiled_buffer_pool_withdraw_cpi_op25 {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 1 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    (type_of% ((withdrawalRun (contract := fun pid cpi => CoreWithdrawCpiContract pid cpi IxOp.withdrawBuffer
      MktOff.buffer) poolCashOff_one.symm poolWithdrawOp_one.symm poolTag_one.symm rfl hSpLo hSpHi hK h).2.2.1)) ∧
      TAG_BUF_POOL ≠ TAG_INS_POOL ∧ (type_of% (compiled_withdraw_timer_gate hSpLo hSpHi hK h)) :=
  ⟨(withdrawalRun poolCashOff_one.symm poolWithdrawOp_one.symm poolTag_one.symm rfl hSpLo hSpHi hK h).2.2.1,
    by decide, compiled_withdraw_timer_gate hSpLo hSpHi hK h⟩
theorem compiled_requestWithdraw_locks_timer {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧ 9 ≤ ix.len.toNat ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧ 0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
      0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 →
       spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size
         (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = s.slot ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat =
         s.slot.toNat + (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
       (∃ nav : UInt64, nav.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
          (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat ∧
         (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat = MathSpecs.floorMulDiv
           (s.readU64 (ix.ptr + 1)).toNat nav.toNat
           (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat) ∧
       s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) := by
  replace h := runOfPoolKind (g := handleRequestWithdrawK) hK h
  unfold InsuranceModule.handleRequestWithdrawK requestNav at h
  svm_symexec +split h using [checkInsPool, ins_clock]
  all_goals
    refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, UInt64.le_iff_toNat_le.mp hreq, hreq_2, hreq_10, hreq_9,
      hreq_13, UInt64.lt_iff_toNat_lt.mp hreq_11, UInt64.le_iff_toNat_le.mp hreq_15, hreq_16,
      UInt64.lt_iff_toNat_lt.mp hreq_12, fun (_ : SpanValid _ InsRecOff.size) (_ : SpanValid _ 8) _ _ => ?_⟩
    rw [hF₁.slotEq] at *
    refine ⟨by svm_frame_close, by svm_frame_close, (congrArg UInt64.toNat (by svm_frame_close)).trans
      (u64_add_toNat_noWrap ‹s.slot.toNat + _ < 2 ^ 64›), ?_, by svm_frame_close, by svm_frame_close⟩
  · exact ⟨_, Nat.le_of_eq (u64_add_toNat_noWrap hadd), (congrArg UInt64.toNat (by svm_frame_close)).trans hmulDiv_2⟩
  · exact ⟨0, Nat.zero_le _, (congrArg UInt64.toNat (by svm_frame_close)).trans hmulDiv_2⟩
theorem compiled_requestWithdraw_requires_delay {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat :=
  let ⟨pool, receipt, owner, mkt, ix, progId, hP4, _, _, _, _, _, _, _, _, hDelay, _⟩ :=
    compiled_requestWithdraw_locks_timer hSpLo hSpHi hK h
  ⟨pool, receipt, owner, mkt, ix, progId, hP4, hDelay⟩
theorem compiled_cancelWithdraw_resets_start_slot {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleCancelWithdraw input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) := by
  unfold InsuranceModule.handleCancelWithdraw at h
  svm_symexec h using [ins_clock]
  exact ⟨receipt, owner, _, progId, hparse, hreq_1, hreq_5, fun (_ : SpanValid _ InsRecOff.size) => by svm_pres_close⟩
/-! ### Reincarnation guard and market transitions -/
theorem compiled_requestWithdraw_live_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) ≠ 0 →
       accOwner s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s.readU64 (mkt.dataPtr + MktOff.marketId) = s.readU64 (pool.dataPtr + InsPoolOff.marketId)) := by
  replace h := runOfPoolKind (g := handleRequestWithdrawK) hK h
  unfold InsuranceModule.handleRequestWithdrawK at h
  svm_symexec +split h using [checkInsPool, ins_clock]
  all_goals
    refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, hreq_13, fun (hvR : SpanValid _ InsRecOff.size) hNz => ?_⟩
  · exact ⟨hc.1.1.1, UInt64.le_iff_toNat_le.mp hc.1.1.2, hc.1.2, hc.2⟩
  · exact absurd ((show s'.readU64 (receipt.dataPtr + InsRecOff.exitCapPayout) = capPayout from by
      svm_frame_close).trans (UInt64.toNat_inj.mp (hmulDiv_2.trans (by simp)))) hNz
theorem insPoolTrace_res_implies_f_zero {maxFrontBps I0 F0 S0 IN FN SN : Nat} {r0 rN : Bool}
    (hTr : InsPoolTrace maxFrontBps (I0, F0, S0, r0) (IN, FN, SN, rN)) (hPre : r0 = true → F0 = 0)
    (hRes : rN = true) : FN = 0 := by
  suffices ∀ st, InsPoolTrace maxFrontBps (I0, F0, S0, r0) st → st.2.2.2 = true → st.2.1 = 0 from this _ hTr hRes
  intro st hT
  induction hT with
  | refl => exact hPre
  | snoc _ hStep ih => cases hStep with
    | fronting => exact nofun
    | repay => exact fun hR => Nat.sub_eq_zero_of_le (Nat.le_trans (Nat.le_of_eq (ih hR)) (by omega))
    | resolveSweep => exact fun _ => rfl
    | _ => exact ih
def acctMagic (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0
def isLiveMktAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET
def acctMktStatus (a : ChainAcct) : UInt8 := byteArrayRead a.data MktOff.status.toNat
def acctMktMaxFrontBps (a : ChainAcct) : UInt16 := byteArrayReadU16 a.data MktOff.maxFrontBps.toNat
def acctMktInsurance (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insurance.toNat
def acctMktInsFronted (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insFronted.toNat
def acctMktInsuranceAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.insuranceAuth.toNat
def MktInsStepLaw (progId : Pubkey) (signers : List Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    let I1 := (acctMktInsurance a1).toNat
    let F1 := (acctMktInsFronted a1).toNat
    let I2 := (acctMktInsurance a2).toNat
    let F2 := (acctMktInsFronted a2).toNat
    (acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED) ∧
    (acctMktStatus a2 = STATUS_RESOLVED → (acctMktStatus a1 ≠ STATUS_RESOLVED ∨ F1 = 0) → F2 = 0) ∧
    ((acctMktInsuranceAuth a1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth a1 ∈ signers ∧ F2 = F1 ∧ I2 ≤ I1) ∨
     ((acctMktStatus a2 ≠ STATUS_RESOLVED → I1 + F1 ≤ I2 + F2 ∧ ((I1 ≤ I2 ∧ F2 ≤ F1) ∨
          (I2 + F2 = I1 + F1 ∧ F2 * BPS_DEN.toNat ≤ (I2 + F2) * (acctMktMaxFrontBps a1).toNat))) ∧
      (acctMktStatus a2 = STATUS_RESOLVED → acctMktInsuranceAuth a1 ≠ Pubkey.zero → I1 ≤ I2)))
def acctMktBuffer (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.buffer.toNat
def acctMktCumBadDebtPaid (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.cumBadDebtPaid.toNat
def acctMktBufferAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.bufferAuth.toNat
/-- Status stays unchanged or flips from `STATUS_ACTIVE` to `STATUS_WINDDOWN`. -/
def BufStatusMono (m1 m2 : ChainAcct) : Prop :=
  acctMktStatus m2 = acctMktStatus m1 ∨
    (acctMktStatus m1 = STATUS_ACTIVE ∧ acctMktStatus m2 = STATUS_WINDDOWN)
/-- Pre-sweep market record for `resolveMarket` and `claimResolved`. -/
def bufPreSweep (m1 m2 : ChainAcct) : Market :=
  Core.Kernels.Specs.bufPreSweepM (Market.readBytes m1.data) (Market.readBytes m2.data)
/-- Exact deterministic resolved-dust routing (`Core.Kernels.Specs.dustSweepSpec`). -/
def BufResolvedRouting (m1 m2 : ChainAcct) : Prop :=
  Core.Kernels.Specs.BufResolvedRoutingM (Market.readBytes m1.data) (Market.readBytes m2.data)
/-- Resolution and subsequent claim-resolved sweep law. -/
def BufResolvedSweep (m1 m2 : ChainAcct) : Prop :=
  (acctMktStatus m1 = STATUS_WINDDOWN ∨ acctMktStatus m1 = STATUS_RESOLVED) ∧
  acctMktStatus m2 = STATUS_RESOLVED ∧
  (acctMktStatus m1 ≠ STATUS_RESOLVED ∨ (acctMktInsFronted m1).toNat = 0 → (acctMktInsFronted m2).toNat = 0) ∧
  (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat ∧ BufResolvedRouting m1 m2
/-- Full buffer step law across all 21 Core opcodes (#200 / #220): signed buffer-authority withdrawal (with
    insurance/fronted/bad-debt frame), buffer top-up / non-buffer-changing step, non-resolution buffer charge
    preserving `I + F`, `BufStatusMono`, and exact `cumBadDebtPaid` increase, or `BufResolvedSweep`. -/
def MktBufStepLaw (progId : Pubkey) (signers : List Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    let B1 := (acctMktBuffer a1).toNat
    let B2 := (acctMktBuffer a2).toNat
    (acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED) ∧
    (acctMktStatus a2 = STATUS_RESOLVED →
      (acctMktStatus a1 ≠ STATUS_RESOLVED ∨ (acctMktInsFronted a1).toNat = 0) →
      (acctMktInsFronted a2).toNat = 0) ∧
    ((acctMktBufferAuth a1 ≠ Pubkey.zero ∧ acctMktBufferAuth a1 ∈ signers ∧
        B2 ≤ B1 ∧ acctMktCumBadDebtPaid a2 = acctMktCumBadDebtPaid a1 ∧
        (acctMktInsurance a2).toNat = (acctMktInsurance a1).toNat ∧
        (acctMktInsFronted a2).toNat = (acctMktInsFronted a1).toNat) ∨
      (B1 ≤ B2 ∧ (acctMktInsFronted a2).toNat ≤ (acctMktInsFronted a1).toNat ∧
        acctMktStatus a2 = acctMktStatus a1 ∧
        acctMktCumBadDebtPaid a2 = acctMktCumBadDebtPaid a1) ∨
      (B2 ≤ B1 ∧
        (B2 < B1 → acctMktCumBadDebtPaid a2 = acctMktCumBadDebtPaid a1 + (acctMktBuffer a1 - acctMktBuffer a2)) ∧
        (acctMktInsurance a1).toNat + (acctMktInsFronted a1).toNat ≤
          (acctMktInsurance a2).toNat + (acctMktInsFronted a2).toNat ∧
        BufStatusMono a1 a2) ∨
      BufResolvedSweep a1 a2)
private theorem singleTo {m : Nat} {a b : Nat × Nat × Nat × Bool} (b' : Nat × Nat × Nat × Bool)
    (h : InsPoolStep m a b) (e : b = b') : InsPoolTrace m a b' := e ▸ .single h
private theorem donateTo {m I F S I' : Nat} {r : Bool} (h : I ≤ I') : InsPoolTrace m (I, F, S, r) (I', F, S, r) :=
  singleTo _ (.donate I F S (I' - I) r) (by rw [Nat.add_sub_cancel' h])
private theorem repayTo {m I F S F' : Nat} {r : Bool} (hF : F' ≤ F) :
    InsPoolTrace m (I, F, S, r) (I + (F - F'), F', S, r) :=
  singleTo _ (.repay I F S (F - F') r (Nat.sub_le F F')) (by rw [Nat.sub_sub_self hF])
private theorem frontTo {m I F S I' F' : Nat} (hI : I' ≤ I) (hSum : I' + F' = I + F)
    (hCap : F' * BPS_DEN.toNat ≤ (I' + F') * m) : InsPoolTrace m (I, F, S, false) (I', F', S, false) :=
  have hF : F + (I - I') = F' := by omega
  singleTo _ (.fronting I F S (I - I') (Nat.sub_le I I') (hF.symm ▸ hSum ▸ hCap)) (by rw [Nat.sub_sub_self hI, hF])
theorem core_mktInsStepLaw_refines_insPoolTrace
    {percProgId : Pubkey} {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
    (hLaw : MktInsStepLaw percProgId signers m1 m2) (hL1 : isLiveMktAcct percProgId m1)
    (hL2 : isLiveMktAcct percProgId m2) (hAuthNZ : acctMktInsuranceAuth m1 ≠ Pubkey.zero)
    (hNoSig : acctMktInsuranceAuth m1 ∉ signers)
    (hPreResF : acctMktStatus m1 = STATUS_RESOLVED → (acctMktInsFronted m1).toNat = 0) :
    InsPoolTrace (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED)) := by
  obtain ⟨hResMono, hB, hC⟩ := hLaw hL1 hL2
  rcases hC with ⟨_, hSig, _, _⟩ | ⟨hNonRes, hRes⟩
  · exact absurd hSig hNoSig
  by_cases hSt2 : acctMktStatus m2 = STATUS_RESOLVED
  · rw [decide_eq_true hSt2, hB hSt2 ((Decidable.em _).symm.imp_right hPreResF)]
    exact .trans (.single (.resolveSweep _ _ _ _)) (donateTo (hRes hSt2 hAuthNZ))
  have hSt1 : acctMktStatus m1 ≠ STATUS_RESOLVED := fun h1 => hSt2 (hResMono h1)
  rw [decide_eq_false hSt1, decide_eq_false hSt2]
  rcases hNonRes hSt2 with ⟨hSumLe, ⟨hILe, hFLe⟩ | ⟨hSumEq, hCap⟩⟩
  · exact .trans (repayTo hFLe) (donateTo (by omega))
  by_cases hI2Le : (acctMktInsurance m2).toNat ≤ (acctMktInsurance m1).toNat
  · exact frontTo hI2Le hSumEq hCap
  · exact .trans (repayTo (by omega)) (donateTo (by omega))
/-! ### Issue #98 companion fixes (Item 4) -/
section
variable {kind : UInt8} {input : Ptr} {s s' : SvmState} (hSpLo : 888 < s.stackSp.toNat)
  (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : InsuranceModule.handleWithdrawK kind input s = .ok () s')
include hSpLo hSpHi h
/-- Issue #98 Item 4 (no cross-marketId payout): if `handleWithdrawK` executes a Core CPI (`s'.cpiTrace ≠ s.cpiTrace`),
    then `mkt` is live (`percProg`-owned, `≥ MktOff.size`, `MAGIC_MARKET`) AND `mkt.marketId = pool.marketId`. -/
theorem insuranceModule_withdrawK_payout_requires_live_matching_marketId :
    type_of% (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi h).2.1 :=
  (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi h).2.1
/-- Issue #98 Item 4 (zero-cash retirement on mismatched `marketId`): if `mkt.marketId ≠ pool.marketId`
    (e.g. a closed market pubkey reused by a new live market), `handleWithdrawK` treats `ins = 0`,
    sets `payout = 0`, emits ZERO Core CPI (`s'.cpiTrace = s.cpiTrace`), and still burns `burnShares` from
    both the receipt and the pool so LPs can close receipts and reclaim rent. -/
theorem insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi :
    type_of% (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi h).2.2 :=
  (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi h).2.2
end
/-- Conditional `marketId` binding for `handleWithdraw`: binds `mkt` to `pool.market` unconditionally, and whenever
    `handleWithdraw` emits a Core CPI (`s'.cpiTrace ≠ s.cpiTrace`), `mkt` is live and `mkt.marketId = pool.marketId`. -/
theorem compiled_withdraw_live_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi (runOfPoolKind hK h)).2.1 :=
  (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi (runOfPoolKind hK h)).2.1
/-- Issue #98 Item 4 (`RequestWithdraw`): a mismatched `marketId` forces `exitCapPayout = 0` so LPs can still
    queue and complete zero-payout exits. -/
theorem insuranceModule_requestWithdraw_mismatched_marketId_zero_cap {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ≠
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = 0) := by
  obtain ⟨pool, receipt, owner, mkt, ix, progId, hP, _, hNz⟩ :=
    compiled_requestWithdraw_live_binds_marketId hSpLo hSpHi hK h
  exact ⟨pool, receipt, owner, mkt, ix, progId, hP, fun hR hNe =>
    Decidable.byContradiction fun hNZ => hNe (hNz hR hNZ).2.2.2⟩
end Percolator.Verify.AbstractInsuranceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsuranceSpecs."
