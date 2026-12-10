import Percolator.PercolatorVault
import Percolator.OracleAmmMatcher
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.LoopAuto
import Percolator.Verify.TypedPvPostOracle
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)

namespace Percolator.Verify.TypedVaultAmmRewards

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator

theorem pv_getClockSlot_eq (r : UInt64) (s s' : SvmState)
    (h : PercolatorVault.getClockSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  simpa only [PercolatorVault.getClockSlot, LeanSVM.getClockSlot, LeanSVM.getClock, bind_ok_iff, require_ok_iff,
    loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using h

private def withNavCtx (nMkts percProg : Ptr) (k : Ptr → SolanaM α) : SolanaM α := do
  let mktStart ← if nMkts > 0 then nextCursor percProg else pure 0
  let ctx ← stackAlloc 24
  storeU64 ctx 0 mktStart
  storeU64 ctx 8 (keyPtr percProg)
  storeU64 ctx 16 nMkts
  k ctx

def pvNavCtx (nMkts : UInt64) (percProg : Ptr) : SolanaM Ptr := withNavCtx nMkts percProg pure

/-- First-deposit receipt initialization arm of `handleDepositVault`. -/
def pvInitDepositReceipt (vault receipt depositor : AccountView) : SolanaM Unit := do
  let rData := dataPtr receipt
  SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
  CPI.zeroWords rData 0 (PercolatorVault.PvRecOff.size >>> 3)
  storeU32 rData PercolatorVault.PvRecOff.magic PercolatorVault.MAGIC_PVREC
  pubkeyCopy (rData + PercolatorVault.PvRecOff.vault) (keyPtr vault)
  pubkeyCopy (rData + PercolatorVault.PvRecOff.owner) (keyPtr depositor)

private theorem navCtx_bind {n perc : Ptr} {k : Ptr → SolanaM Unit} {s t : SvmState}
    (h : withNavCtx n perc k s = .ok () t) : ∃ ctx u, pvNavCtx n perc s = .ok ctx u ∧ k ctx u = .ok () t := by
  apply step_bind (m := pvNavCtx n perc)
  unfold pvNavCtx withNavCtx at *
  split at h <;> simp_all only [↓reduceIte, bind_assoc, pure_bind]

open Percolator.PercolatorVault

theorem compiled_pv_accrue_freezes_queued_shares {rData : Ptr} {curSlot : UInt64} {s s' : SvmState}
    (hv : SpanValid rData PvRecOff.size) (h : accruePvReceipt rData curSlot s = .ok () s')
    (hq : s.readU64 (rData + PvRecOff.shares) = s.readU64 (rData + PvRecOff.pendingWithdrawShares)) :
    s'.readU64 (rData + PvRecOff.cumShareSlots) = s.readU64 (rData + PvRecOff.cumShareSlots) ∧
    s'.readU64 (rData + PvRecOff.lastAccrualSlot) = curSlot := by
  unfold accruePvReceipt at h
  svm_symexec h
  have bound (x : UInt64) : x ≤ 0xFFFFFFFFFFFFFFFF := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt_succ x.toNat_lt)
  simp [hq, satMul64, PercolatorVault.satAdd64, bound] at hs₁
  refine ⟨?_, by svm_frame_close⟩
  exact (by svm_frame_close : s'.readU64 _ = s₁.readU64 (rData + PvRecOff.cumShareSlots)).trans
    (hs₁ ▸ SvmState.readU64_writeU64_same ..)

theorem compiled_pv_cancelWithdraw_resets_start_slot {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCancelWithdrawVault input s = .ok () s') :
    ∃ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (vault, receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (dataPtr receipt + PvRecOff.owner) = readPubkey s (keyPtr owner) ∧
      readPubkey s (dataPtr receipt + PvRecOff.vault) = readPubkey s (keyPtr vault) ∧
      (SpanValid (dataPtr receipt) PvRecOff.size →
        s'.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        s'.readU64 (dataPtr receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        s'.readU64 (dataPtr receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        s'.readU64 (dataPtr receipt + PvRecOff.exitCapPayout) = 0 ∧
        s'.readU64 (dataPtr receipt + PvRecOff.startSlot) = s.slot) := by
  unfold handleCancelWithdrawVault at h
  svm_symexec h using [checkPvVault]
  obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hSlot, _, _, _, _⟩ := DoStep.do_getSlot_ok hSpLo hSpHi (pv_getClockSlot_eq _ _ _ hClk)
  svm_symexec h using [accruePvReceipt]
  exact ⟨vault, receipt, owner, _, progId, hparse, hreq_1, hreq_9, hreq_8, fun hv => ⟨by svm_frame_close,
    by svm_frame_close, by svm_frame_close, by svm_frame_close, (hsC₇ ▸ SvmState.readU64_writeU64_same ..).trans hSlot⟩⟩

def PvRequestConcl (input : Ptr) (s s' : SvmState) : Prop :=
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId receipt owner vaultPfl percProg mCtx : Ptr)
      (sC pre navOut : SvmState) (totCap nav : UInt64),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok receipt s ∧
      nextCursor receipt s = .ok owner s ∧ nextCursor owner s = .ok vaultPfl s ∧
      nextCursor vaultPfl s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧ s.readU64 (ix.ptr + 1) ≤ s.readU64 (dataPtr receipt + PvRecOff.shares) ∧
      s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
      PercolatorVault.getClockSlot s = .ok s.slot sC ∧ pvNavCtx (n - 5) percProg sC = .ok mCtx pre ∧
      loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx s.slot pre = .ok (totCap, nav) navOut ∧
      (SpanValid (dataPtr receipt) PvRecOff.size → SpanValid vault.dataPtr PvOff.size →
        s'.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1) ∧
        s'.readU64 (dataPtr receipt + PvRecOff.withdrawRequestSlot) = s.slot ∧
        (s'.readU64 (dataPtr receipt + PvRecOff.withdrawUnlockSlot)).toNat =
          s.slot.toNat + (s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots)).toNat ∧
        (totCap = 0 → (s'.readU64 (dataPtr receipt + PvRecOff.exitCapPayout)).toNat = 0) ∧
        (totCap ≠ 0 → 8 ≤ navOut.stackSp.toNat →
          (s'.readU64 (dataPtr receipt + PvRecOff.exitCapPayout)).toNat =
            (s.readU64 (ix.ptr + 1)).toNat * totCap.toNat / (s.readU64 (vault.dataPtr + PvOff.totalShares)).toNat))

theorem compiled_pv_requestWithdraw_locks_timer_and_cap {input : Ptr} {s s' : SvmState}
    (hSpLo : 200 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleRequestWithdrawVault input s = .ok () s') : PvRequestConcl input s s' := by
  unfold handleRequestWithdrawVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup]
  obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hSlot, _, hSp, hFr, _⟩ := DoStep.do_getSlot_ok (by omega) hSpHi (pv_getClockSlot_eq _ _ _ hClk)
  subst hSlot
  svm_symexec h
  obtain ⟨mCtx, pre, hCtx, h⟩ := navCtx_bind (n := n - 5) (perc := percProg) h
  obtain ⟨⟨totCap, navDep⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
  refine ⟨n, vault, ix, progId, receipt, owner, vaultPfl, percProg, mCtx, sC, pre, navOut, totCap, navDep, hparse,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hreq_6, UInt64.lt_iff_toNat_lt.mp hreq_17.1.1.1,
    hreq_17.1.1.2, hreq_18, hClk, hCtx, hNav, fun hvR hvV => ?_⟩
  have hMS : MemStackOr s sC (fun _ => False) := fun x hx => hFr x (fun hin => hx (Or.inl hin))
  have hd : sC.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) =
      s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) := by svm_frame_close
  rw [hd] at hadd h
  generalize dataPtr receipt = rData at *
  generalize s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) = delay at *
  by_cases zero : (totCap == 0) = true
  all_goals simp only [zero, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    obtain ⟨capPayout, sM, hCap, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h using [accruePvReceipt]
    have eUnl : s'.readU64 (rData + PvRecOff.withdrawUnlockSlot) = s.slot + delay := by svm_frame_close
    have eCap : s'.readU64 (rData + PvRecOff.exitCapPayout) = capPayout := hsM₆ ▸ SvmState.readU64_writeU64_same ..
    refine ⟨by svm_frame_close, by svm_frame_close, by rw [eUnl, UInt64.toNat_add, Nat.mod_eq_of_lt hadd],
      fun hz => ?_, fun hnz hr => ?_⟩
  · exact eCap ▸ (pure_ok_iff ..).mp hCap |>.1 ▸ rfl
  · exact absurd (beq_iff_eq.mp ‹(totCap == 0) = true›) hnz
  · exact absurd (beq_iff_eq.mpr hz) ‹¬ (totCap == 0) = true›
  · rw [eCap, (Math.mulDiv64_ok_spec _ _ _ _ _ _ hr hCap).2.1]

/-- Effects of `pvApplyDepositReceipt`: latest `startSlot`, smallest `minShares`, exact share growth. -/
def PvDepositEffects (rData vData : Ptr) (curSlot amount mintSh newTotSh : UInt64) (s s' : SvmState) : Prop :=
    (s'.readU64 (rData + PvRecOff.shares)).toNat = (s.readU64 (rData + PvRecOff.shares)).toNat + mintSh.toNat ∧
    s'.readU64 (rData + PvRecOff.startSlot) = curSlot ∧ s'.readU64 (rData + PvRecOff.lastDepositSlot) = curSlot ∧
    s'.readU64 (vData + PvOff.totalShares) = newTotSh ∧ s'.readU64 (rData + PvRecOff.minShares) =
      (if s.readU64 (rData + PvRecOff.shares) == 0 then s.readU64 (rData + PvRecOff.shares) + mintSh
       else if s.readU64 (rData + PvRecOff.minShares) <= s.readU64 (rData + PvRecOff.shares) + mintSh
         then s.readU64 (rData + PvRecOff.minShares) else s.readU64 (rData + PvRecOff.shares) + mintSh) ∧
    s'.readU64 (rData + PvRecOff.minShares) ≤ s'.readU64 (rData + PvRecOff.shares) ∧
    s'.readU64 (vData + PvOff.totalDeposited) =
      PercolatorVault.satAdd64 (s.readU64 (vData + PvOff.totalDeposited)) amount ∧
    s'.readU64 (vData + PvOff.lastDepositSlot) = curSlot

theorem compiled_pv_applyDeposit_effects {rData vData : Ptr} {existing : Bool}
    {curSlot amount mintSh newTotSh : UInt64} {s s' : SvmState} (hr : SpanValid rData PvRecOff.size)
    (hv : SpanValid vData PvOff.size) (hd : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (h : pvApplyDepositReceipt rData vData existing curSlot amount mintSh newTotSh s = .ok () s') :
    PvDepositEffects rData vData curSlot amount mintSh newTotSh s s' := by
  unfold pvApplyDepositReceipt at h
  svm_symexec +split h using [accruePvReceipt]
  all_goals first
    | have a1 : s₂.readU64 (rData + PvRecOff.shares) = s.readU64 (rData + PvRecOff.shares) := by svm_frame_close
      have a2 : s₂.readU64 (rData + PvRecOff.minShares) = s.readU64 (rData + PvRecOff.minShares) := by svm_frame_close
      rw [a1, a2] at hs₉
      rw [a1] at hs₅ hadd
      rw [show s₉.readU64 (vData + PvOff.totalDeposited) = s.readU64 _ by svm_frame_close] at hs₁₀
    | rw [show s₇.readU64 (vData + PvOff.totalDeposited) = s.readU64 _ by svm_frame_close] at hs₈
  all_goals
    let shares := s.readU64 (rData + PvRecOff.shares) + mintSh
    let floor := s.readU64 (rData + PvRecOff.minShares)
    have eSh : s'.readU64 (rData + PvRecOff.shares) = shares := by
      dsimp only [shares]
      svm_frame_close
    have eMin : s'.readU64 (rData + PvRecOff.minShares) =
        (if s.readU64 (rData + PvRecOff.shares) == 0 then shares else min floor shares) := by
      dsimp only [shares, floor, UInt64.min_def]
      svm_frame_close
    refine ⟨eSh ▸ MathAuto.toNat_add_eq hadd, by svm_frame_close, by svm_frame_close,
      by svm_frame_close, eMin, ?_, by svm_frame_close, by svm_frame_close⟩
    rw [eMin, eSh]
    split <;> first | exact UInt64.le_refl _ | exact Std.min_le_right

def PvDepositConcl (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId receipt depositor : Ptr)
    (minOut curSlot : UInt64) (sI sC : SvmState),
    Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok receipt s ∧
    nextCursor receipt s = .ok depositor s ∧
    (s.readU32 (dataPtr receipt + PvRecOff.magic) ≠ 0 → sI = s) ∧
    (s.readU32 (dataPtr receipt + PvRecOff.magic) = 0 →
      pvInitDepositReceipt vault receipt depositor s = .ok () sI) ∧
    OracleAmmMatcher.ammOptIxU64 ix 17 9 sI = .ok minOut sI ∧ PercolatorVault.getClockSlot sI = .ok curSlot sC ∧
    (24 ≤ sC.stackSp.toNat →
      ∃ (vaultPfl percProg : AccountView) (mCtx : Ptr) (pre navOut : SvmState) (totCap : UInt64),
        pvNavCtx (n - 10) percProg sC = .ok mCtx pre ∧
        loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx curSlot pre = .ok (totCap, totCap) navOut ∧
        Percolator.Verify.TypedPvPostOracle.PvAllOpenPostOracle navOut (AccountView.dataPtr vaultPfl) ∧
        (8 ≤ navOut.stackSp.toNat → ∃ (mintSh newTotSh : UInt64) (sPre sPost : SvmState),
          (navOut.readU64 (vault.dataPtr + PvOff.totalShares) = 0 → sPre = navOut) ∧
          (navOut.readU64 (vault.dataPtr + PvOff.totalShares) ≠ 0 → Math.mulDiv64 (s.readU64 (ix.ptr + 1))
            (navOut.readU64 (vault.dataPtr + PvOff.totalShares)) totCap navOut = .ok mintSh sPre) ∧
          minOut ≤ mintSh ∧ pvApplyDepositReceipt (dataPtr receipt) vault.dataPtr
            (s.readU32 (dataPtr receipt + PvRecOff.magic) != 0) curSlot (s.readU64 (ix.ptr + 1))
            mintSh newTotSh sPre = .ok () sPost ∧
          (SpanValid (dataPtr receipt) PvRecOff.size → SpanValid vault.dataPtr PvOff.size →
            spansDisjoint (dataPtr receipt) PvRecOff.size vault.dataPtr PvOff.size →
            PvDepositEffects (dataPtr receipt) vault.dataPtr curSlot (s.readU64 (ix.ptr + 1))
              mintSh newTotSh sPre sPost)))

theorem compiled_pv_deposit_updates_minShares_and_startSlot {input : Ptr} {s s' : SvmState}
    (h : handleDepositVault input s = .ok () s') : PvDepositConcl input s := by
  unfold handleDepositVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  split at h <;> rename_i existing
  all_goals first
    | have fresh := beq_iff_eq.mp existing
      iterate 5 rw [← bind_assoc] at h
      obtain ⟨_, sI, init, h⟩ := step_bind h
      have initialized : pvInitDepositReceipt vault receipt depositor s = .ok () sI := by
        simpa only [pvInitDepositReceipt, bind_assoc] using init
    | svm_symexec h
  all_goals
    obtain ⟨minOut, hOpt, h⟩ := (do_bind_pure_ok_iff (m := OracleAmmMatcher.ammOptIxU64 _ _ _) (by
      unfold OracleAmmMatcher.ammOptIxU64
      exact SvmPeel.PureOp.pureM) ..).mp h
    obtain ⟨curSlot, sC, hClk, h⟩ := step_bind h
    refine ⟨n, vault, ix, progId, receipt, depositor, minOut, curSlot, _, sC, hparse, hcursor, hcursor_1,
      ?_, ?_, hOpt, hClk, fun _ => ?_⟩
    · first | exact fun _ => rfl | exact fun hne => absurd fresh hne
    · first | exact fun _ => initialized | exact fun hz => absurd (beq_iff_eq.mpr hz) existing
    svm_symexec h
    obtain ⟨mCtx, pre, hCtx, h⟩ := navCtx_bind (n := n - 10) (perc := percProg) h
    obtain ⟨⟨totCap, navDep⟩, navOut, hNav, hM⟩ := (bind_ok_iff ..).mp h
    obtain ⟨⟨⟩, navOut', hPost, hL⟩ := (bind_ok_iff ..).mp hM
    obtain ⟨hFrame, hOpen⟩ := Percolator.Verify.TypedPvPostOracle.pvRequirePostOracleLoop_zero _ _ _ hPost
    rw [hFrame] at hL
    clear h hM
    have h := hL
    clear hL
    svm_symexec h
    refine ⟨vaultPfl, percProg, mCtx, _, navOut, totCap, hCtx, ‹navDep = totCap› ▸ hNav, hOpen, fun hroom2 => ?_⟩
    subst ‹navDep = totCap›
    svm_symexec +split h
  all_goals
    obtain ⟨_, sPost, hApp, _⟩ := (bind_ok_iff ..).mp h
    refine ⟨_, _, _, sPost, ?_, ?_, by assumption, hApp,
      fun hr hv hd => compiled_pv_applyDeposit_effects hr hv hd hApp⟩
  all_goals first
    | exact fun h0 => by first | rfl | exact absurd h0 (by assumption)
    | exact fun hne => by first | assumption | exact absurd (by assumption) hne

theorem compiled_pv_exitCap_gate_and_cap {rData : Ptr} {burnSh livePayout curSlot payout : UInt64}
    {s s' : SvmState} (hroom : MathSpecs.StackRoom s 8)
    (h : pvExitCapLimit rData burnSh livePayout curSlot s = .ok payout s') :
    0 < (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat ∧
    burnSh ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
    s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ curSlot ∧ payout ≤ livePayout ∧
    payout.toNat ≤ burnSh.toNat * (s.readU64 (rData + PvRecOff.exitCapPayout)).toNat /
      (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat := by
  unfold pvExitCapLimit at h
  svm_peel_branches h using hroom
  refine ⟨hmulDiv_1, hreq_1, hreq_2, ?_⟩
  rw [hret]
  split <;> svm_u64_arith

theorem compiled_pv_applyWithdraw_shrinks_minShares {receipt owner : AccountView} {remSh burnSh : UInt64}
    {s s' : SvmState} (hr : SpanValid (dataPtr receipt) PvRecOff.size)
    (hroom : MathSpecs.StackRoom s 8) (hrem : remSh ≠ 0)
    (h : pvApplyWithdrawReceipt receipt owner remSh burnSh s = .ok () s') :
    s'.readU64 (dataPtr receipt + PvRecOff.shares) = remSh ∧
    s'.readU64 (dataPtr receipt + PvRecOff.minShares) =
      (if s.readU64 (dataPtr receipt + PvRecOff.minShares) <= remSh
        then s.readU64 (dataPtr receipt + PvRecOff.minShares) else remSh) ∧
    s'.readU64 (dataPtr receipt + PvRecOff.minShares) ≤ remSh := by
  unfold pvApplyWithdrawReceipt at h
  have hrb : (remSh == 0) = false := by simp [hrem]
  svm_symexec +split h using [pvCommitExitQueue]
  all_goals
    let floor := s.readU64 (dataPtr receipt + PvRecOff.minShares)
    have eq : s'.readU64 (dataPtr receipt + PvRecOff.minShares) = min floor remSh := by
      dsimp only [floor, UInt64.min_def]
      svm_frame_close
    exact ⟨by svm_frame_close, eq, eq ▸ Std.min_le_right⟩

/-- Effects of the queued-withdrawal payout gate (`delay = 0` pays live vs `delay > 0` cap). -/
def PvQueuedEffects (rData : Ptr) (delay burnSh livePayout curSlot payout : UInt64) (sA : SvmState) : Prop :=
  (delay = 0 → payout = livePayout) ∧ (0 < delay.toNat → MathSpecs.StackRoom sA 8 →
    0 < (sA.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat ∧
    burnSh ≤ sA.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
    sA.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ curSlot ∧ payout ≤ livePayout ∧
    payout.toNat ≤ burnSh.toNat * (sA.readU64 (rData + PvRecOff.exitCapPayout)).toNat /
      (sA.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat)

theorem compiled_pv_queuedPayout_effects {rData : Ptr} {delay burnSh livePayout curSlot payout : UInt64}
    {sA sB : SvmState} (h : pvQueuedPayout rData delay burnSh livePayout curSlot sA = .ok payout sB) :
    PvQueuedEffects rData delay burnSh livePayout curSlot payout sA := by
  unfold pvQueuedPayout at h
  constructor
  · rintro rfl
    exact ((pure_ok_iff ..).mp h).1
  · intro pos room
    apply compiled_pv_exitCap_gate_and_cap room
    simpa only [show delay > 0 from pos, ↓reduceIte] using h

/-- Effects of `pvApplyWithdrawReceipt` on a partial withdrawal. -/
def PvWithdrawReceiptEffects (receipt : AccountView) (remSh : UInt64) (sPre sPost : SvmState) : Prop :=
  sPost.readU64 (dataPtr receipt + PvRecOff.shares) = remSh ∧
  sPost.readU64 (dataPtr receipt + PvRecOff.minShares) =
    (if sPre.readU64 (dataPtr receipt + PvRecOff.minShares) <= remSh
      then sPre.readU64 (dataPtr receipt + PvRecOff.minShares) else remSh) ∧
  sPost.readU64 (dataPtr receipt + PvRecOff.minShares) ≤ remSh

def PvWithdrawConcl (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId receipt owner : Ptr)
    (curSlot : UInt64) (sC : SvmState),
    Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok receipt s ∧
    nextCursor receipt s = .ok owner s ∧ PercolatorVault.getClockSlot s = .ok curSlot sC ∧
    (24 ≤ sC.stackSp.toNat →
      (sC.readU64 (dataPtr receipt + PvRecOff.lastDepositSlot)).toNat +
        (sC.readU64 (vault.dataPtr + PvOff.lockupSlots)).toNat ≤ curSlot.toNat ∧
      ∃ (vaultPfl percProg : AccountView) (mCtx : Ptr) (pre navOut : SvmState) (cap nav : UInt64),
        loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx curSlot pre = .ok (cap, nav) navOut ∧
        (8 ≤ navOut.stackSp.toNat → ∃ (burnSh curSh totSh livePayout delay payout : UInt64)
          (sA sB sPre sPost : SvmState),
            delay = sA.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) ∧ 0 < burnSh.toNat ∧
            burnSh ≤ curSh ∧ curSh ≤ totSh ∧
            DEAD_PV_SHARES ≤ totSh - burnSh ∧ (cap = 0 → livePayout = 0) ∧
            (cap ≠ 0 → livePayout.toNat = burnSh.toNat * cap.toNat / totSh.toNat) ∧
            pvQueuedPayout (dataPtr receipt) delay burnSh livePayout curSlot sA = .ok payout sB ∧
            PvQueuedEffects (dataPtr receipt) delay burnSh livePayout curSlot payout sA ∧
            pvApplyWithdrawReceipt receipt owner (curSh - burnSh) burnSh sPre = .ok () sPost ∧
            (curSh - burnSh ≠ 0 → SpanValid (dataPtr receipt) PvRecOff.size →
              MathSpecs.StackRoom sPre 8 → PvWithdrawReceiptEffects receipt (curSh - burnSh) sPre sPost)))

theorem compiled_pv_withdraw_caps_reward_at_request {input : Ptr} {s s' : SvmState}
    (h : handleWithdrawVault input s = .ok () s') : PvWithdrawConcl input s := by
  unfold handleWithdrawVault at h
  svm_symexec +split h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  all_goals
    obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
    refine ⟨n, vault, ix, progId, receipt, owner, curSlot, sC, hparse, hcursor, hcursor_1, hClk, fun hroom1 => ?_⟩
    svm_symexec +split h
  all_goals
    obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
    have hlock : (sC.readU64 (dataPtr receipt + PvRecOff.lastDepositSlot)).toNat +
        (sC.readU64 (vault.dataPtr + PvOff.lockupSlots)).toNat ≤ curSlot.toNat := by svm_u64_arith
    refine ⟨hlock, vaultPfl, percProg, mCtx, _, navOut, cap, nav, hNav, fun hroom2 => ?_⟩
    svm_symexec +split h
  all_goals
    obtain ⟨payout, sB, hQ, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h using [accruePvReceipt]
    obtain ⟨_, sPost, hApp, _⟩ := (bind_ok_iff ..).mp h
    obtain ⟨⟨⟨positive, burnLe⟩, sharesLe⟩, reserve⟩ := ‹((_ > 0 ∧ _ ≤ _) ∧ _ ≤ _) ∧ _ - _ ≥ DEAD_PV_SHARES›
    refine ⟨_, _, _, _, _, payout, _, sB, _, sPost, rfl, positive, burnLe, sharesLe, reserve, fun hz => ?_,
      fun hne => ?_, hQ, compiled_pv_queuedPayout_effects hQ, hApp,
      fun hrem hv hroom => compiled_pv_applyWithdraw_shrinks_minShares hv hroom hrem hApp⟩
  all_goals first | rfl | exact absurd hz ‹¬cap = 0› | exact absurd ‹cap = 0› hne | assumption

private instance (d mid i count : UInt64) : SvmPeel.PureOp (checkPvMarketAllowedLoop d mid i count) := by
  induction i using checkPvMarketAllowedLoop.induct count <;> rw [checkPvMarketAllowedLoop]
  all_goals split <;> first | contradiction | infer_instance

private theorem legPure (d mid i : UInt64) : SvmPeel.PureOp (pvLegRawByMid d mid i) := by
  induction i using pvLegRawByMid.induct d <;> rw [pvLegRawByMid]
  all_goals split <;> first | contradiction | infer_instance

theorem pure_checkPvMarketAllowedLoop (vData mid i count : UInt64) :
    PureM (checkPvMarketAllowedLoop vData mid i count) :=
  SvmPeel.PureOp.pureM

theorem pure_pvLegRawByMid (pData mid idx : UInt64) : PureM (pvLegRawByMid pData mid idx) :=
  (legPure ..).pureM

theorem compiled_pvCheckTakeoverFee_spec {feeTok : AccountView} {victimData : Ptr}
    {mid gap preFee preRaw postFee : UInt64} {sCpi sChk : SvmState}
    (h : pvCheckTakeoverFee feeTok victimData mid gap preFee preRaw sCpi = .ok postFee sChk) :
    postFee = sCpi.readU64 (dataPtr feeTok + 64) ∧ preFee ≤ postFee ∧
    ∃ (postRaw need : UInt64) (sM : SvmState),
      pvLegRawByMid victimData mid 0 sCpi = .ok postRaw sCpi ∧ postRaw ≤ preRaw ∧
      Math.mulDiv64Ceil (preRaw - postRaw) gap POS_SCALE sCpi = .ok need sM ∧ need ≤ postFee - preFee := by
  unfold pvCheckTakeoverFee at h
  letI := legPure victimData mid 0
  svm_symexec h
  obtain ⟨_, _, covered, h⟩ := step_bind h
  unfold pvTakeoverFeeCovers at covered
  obtain ⟨need, u, cost, guard⟩ := step_bind covered
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
  exact ⟨rfl, hreq.1, _, need, u, hpvLegRawByMid, hreq.2, cost,
    of_decide_eq_true ((require_ok_iff ..).mp guard).1⟩

def PvTakeoverFeeConcl (input : Ptr) (s : SvmState) : Prop :=
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice)
      (progId ammCtx mkt victimPfl vaultFeeTok percProg feedAcc : Ptr) (gap curSlot : UInt64) (sC s₀ : SvmState),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      readPubkey s (keyPtr percProg) = readPubkey s (vault.dataPtr + PvOff.percProg) ∧
      readPubkey s (keyPtr vaultFeeTok) = readPubkey s (vault.dataPtr + PvOff.vaultFeeTok) ∧
      s.readU8 (dataPtr ammCtx + OracleAmmMatcher.AmmOff.paused) = 1 ∧
      PercolatorVault.getClockSlot s = .ok curSlot sC ∧
      sC.readU64 (vault.dataPtr + PvOff.lastDepositSlot) < curSlot ∧
      pvTakeoverSpotGap (dataPtr ammCtx) (dataPtr mkt) feedAcc
        (s.readU64 (dataPtr mkt + MktOff.marketId)) sC = .ok gap s₀ ∧
      readPubkey s₀ (ownerPtr victimPfl) = readPubkey s₀ (keyPtr percProg) ∧
      s₀.readU64 (victimPfl + ABI.accDataLenOffset) = PflOff.size ∧
      (72 ≤ s₀.stackSp.toNat →
        ∃ (accs9 trailStart preRaw postFee postRaw need : UInt64) (sPre sCpi sM : SvmState),
          pvLegRawByMid (dataPtr victimPfl) (s.readU64 (dataPtr mkt + MktOff.marketId))
            0 s₀ = .ok preRaw s₀ ∧ cpiTakeoverLiquidateSigned percProg accs9 (s₀.readU64 (ix.ptr + 1)) vault.keyPtr
            (s₀.readU8 (vault.dataPtr + PvOff.pdaBump)) trailStart (n - 13) sPre = .ok () sCpi ∧
          postFee = sCpi.readU64 (dataPtr vaultFeeTok + 64) ∧ s₀.readU64 (dataPtr vaultFeeTok + 64) ≤ postFee ∧
          pvLegRawByMid (dataPtr victimPfl) (s.readU64 (dataPtr mkt + MktOff.marketId))
            0 sCpi = .ok postRaw sCpi ∧ postRaw ≤ preRaw ∧
          Math.mulDiv64Ceil (preRaw - postRaw) gap POS_SCALE sCpi = .ok need sM ∧
          need ≤ postFee - s₀.readU64 (dataPtr vaultFeeTok + 64))

theorem compiled_pv_takeover_realized_fee_covers_spot_gap {input : Ptr} {s s' : SvmState}
    (h : handleVaultTakeoverLiquidate input s = .ok () s') : PvTakeoverFeeConcl input s := by
  unfold handleVaultTakeoverLiquidate at h
  svm_symexec +split h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hLock, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨gap, s₀, hGap, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec +split h
  obtain ⟨preRaw, hRaw, h⟩ := (do_bind_pure_ok_iff (legPure _ _ _).pureM ..).mp h
  refine ⟨n, vault, ix, progId, ammCtx, mkt, victimPfl, vaultFeeTok, percProg, feedAcc, gap, curSlot, sC, s₀, hparse,
    hreq_17, hreq_20, hreq_31, hClk, (by simpa using hLock), hGap, hreq_36, hreq_37, fun hroom => ?_⟩
  svm_symexec +split h
  all_goals
    obtain ⟨_, sCpi, hCpi, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨postFee, sChk, hChk, _⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hpf, hle, postRaw, need, sM, hRaw2, hrr, hMul, hnd⟩ := compiled_pvCheckTakeoverFee_spec hChk
    exact ⟨_, _, preRaw, postFee, postRaw, need, _, sCpi, sM, hRaw, hCpi, hpf, hle, hRaw2, hrr, hMul, hnd⟩

theorem compiled_pv_setVaultMatcher_pins_lpPfl {input : Ptr} {s s' : SvmState}
    (h : handleSetVaultMatcher input s = .ok () s') :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice)
      (progId payer vaultPfl vaultAuthPda percProg mc : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok payer s ∧
      nextCursor payer s = .ok vaultPfl s ∧ nextCursor vaultPfl s = .ok vaultAuthPda s ∧
      nextCursor vaultAuthPda s = .ok percProg s ∧ nextCursor percProg s = .ok mc s ∧
      s.readU8 (vault + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (keyPtr vaultPfl) = readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) ∧
      readPubkey s (ownerPtr mc) = readPubkey s (vault.dataPtr + PvOff.allowedMatcherProg) ∧
      readPubkey s (dataPtr mc + OracleAmmMatcher.AmmOff.lpPfl) =
        readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) := by
  unfold handleSetVaultMatcher at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup, pvPubkeyIsZero]
  exact ⟨n, vault, _, progId, payer, vaultPfl, vaultAuthPda, percProg, mc, hparse, hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, hreq_7, hreq_13, hreq_18, hreq_23⟩

theorem compiled_pv_initVault_forbids_feeTok_delegate_and_close_auth {input : Ptr} {s s' : SvmState}
    (h : handleInitVault input s = .ok () s') :
    ∃ (vault payer dex vaultPfl vaultAuthPda vaultFeeTok percProg allowedMatcherProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix, progId) s ∧
      s.readU64 (vaultFeeTok + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dataPtr vaultFeeTok + 64) = 0 ∧
      readPubkey s (dataPtr vaultFeeTok + 32) = readPubkey s (keyPtr vaultAuthPda) ∧
      s.readU32 (dataPtr vaultFeeTok + 72) = 0 ∧ s.readU32 (dataPtr vaultFeeTok + 128) = 0 := by
  unfold handleInitVault at h
  svm_symexec +split h using [checkSplTokenOwnerPtr, OracleAmmMatcher.ammOptIxU64]
  all_goals exact ⟨vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix,
    progId, hparse, hreq_16, hreq_17.2, hreq_19, hreq_20.1, hreq_20.2⟩

open Percolator.OracleAmmMatcher

theorem compiled_amm_reward_counters_spoof_proof_and_capped {d : Ptr}
    {authMag feedP lpEquity curSlot : UInt64} {s s' : SvmState}
    (hv : SpanValid d AmmOff.size) (hroom : MathSpecs.StackRoom s 8)
    (h : updateAmmRewardCounters d authMag feedP lpEquity curSlot s = .ok () s') :
    ((authMag = 0 ∨ s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0) →
      s'.readU64 (d + AmmOff.totalFillCount) = s.readU64 (d + AmmOff.totalFillCount) ∧
      s'.readU64 (d + AmmOff.totalVolumeQty) = s.readU64 (d + AmmOff.totalVolumeQty) ∧
      s'.readU64 (d + AmmOff.totalVolumeNotional) = s.readU64 (d + AmmOff.totalVolumeNotional) ∧
      s'.readU64 (d + AmmOff.cumActiveSlots) = s.readU64 (d + AmmOff.cumActiveSlots)) ∧
    (s.readU64 (d + AmmOff.minEquity) ≠ 0 →
      s'.readU64 (d + AmmOff.minEquity) ≠ 0 ∧ s'.readU64 (d + AmmOff.minEquity) ≤ s.readU64 (d + AmmOff.minEquity)) ∧
    (0 < lpEquity → lpEquity < s.readU64 (d + AmmOff.minEquity) → s'.readU64 (d + AmmOff.minEquity) = lpEquity) ∧
    (0 < lpEquity → s.readU64 (d + AmmOff.minEquity) = 0 → s'.readU64 (d + AmmOff.minEquity) = lpEquity) := by
  unfold updateAmmRewardCounters at h
  svm_symexec +split h
  all_goals refine ⟨fun hcond => ?_, fun hold => ?_, fun hpos hlt => ?_, fun hpos hz => ?_⟩
  all_goals (try subst hpost)
  all_goals first
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> svm_frame_close)
    | (exfalso
       rcases hcond with h0 | h1
       · first | simp [h0] at hc_2 | simp [h0] at hc_1
       · apply h1
         first | assumption | exact Eq.symm (by svm_frame_close : s.readU64 (d + AmmOff.exitRequestSlot) =
             s₁.readU64 (d + AmmOff.exitRequestSlot)) ▸ ‹_›)
    | exact ⟨hold, UInt64.le_refl _⟩
    | (have e : s'.readU64 (d + AmmOff.minEquity) = s.readU64 (d + AmmOff.minEquity) := by svm_frame_close
       rw [e]
       exact ⟨hold, UInt64.le_refl _⟩)
    | (have e : s'.readU64 (d + AmmOff.minEquity) = lpEquity := by svm_frame_close
       rw [e]
       rcases hc_1 with h | h
       · exact absurd h hold
       · exact ⟨fun h0 => by simp [h0] at hc, UInt64.le_of_lt h⟩)
    | svm_frame_close | exact absurd (Or.inr hlt) hc_1 | exact absurd (Or.inl hz) hc_1 | exact absurd hpos hc

theorem compiled_amm_requestExit_locks_cooldown {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleRequestAmmExit input s = .ok () s') :
    ∃ (ctx lpPfl lpOwner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, lpPfl, lpOwner, ix, progId) s ∧
      s.readU8 (lpOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (keyPtr lpOwner) = readPubkey s (dataPtr lpPfl + PflOff.owner) ∧
      s.readU8 (dataPtr ctx + AmmOff.paused) = 0 ∧
      s.readU64 (dataPtr ctx + AmmOff.exitRequestSlot) = 0 ∧
      (SpanValid (dataPtr ctx) AmmOff.size →
        s'.readU64 (dataPtr ctx + AmmOff.exitRequestSlot) = s.slot ∧
        (s'.readU64 (dataPtr ctx + AmmOff.exitUnlockSlot)).toNat =
          s.slot.toNat + (s.readU64 (dataPtr ctx + AmmOff.cooldownSlots)).toNat) := by
  unfold handleRequestAmmExit at h
  svm_symexec h using [checkAmmExitAuth]
  refine ⟨ctx, lpPfl, lpOwner, _, progId, hparse, hreq_8, hreq_9, hreq_10, hreq_11,
    fun hv => ⟨by svm_frame_close, ?_⟩⟩
  rw [show s'.readU64 (dataPtr ctx + AmmOff.exitUnlockSlot) = s.slot +
      s₁.readU64 (dataPtr ctx + AmmOff.cooldownSlots) by svm_frame_close,
    MathAuto.toNat_add_eq hadd]
  congr 2
  svm_frame_close

theorem compiled_amm_cancelExit_resets_start_slot {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (_hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCancelAmmExit input s = .ok () s') :
    ∃ (ctx lpPfl lpOwner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, lpPfl, lpOwner, ix, progId) s ∧
      s.readU8 (lpOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (keyPtr lpOwner) = readPubkey s (dataPtr lpPfl + PflOff.owner) ∧
      s.readU64 (dataPtr ctx + AmmOff.exitRequestSlot) ≠ 0 ∧
      (SpanValid (dataPtr ctx) AmmOff.size →
        s'.readU64 (dataPtr ctx + AmmOff.exitRequestSlot) = 0 ∧
        s'.readU64 (dataPtr ctx + AmmOff.exitUnlockSlot) = 0 ∧
        s'.readU64 (dataPtr ctx + AmmOff.startSlot) = s.slot ∧
        s'.readU64 (dataPtr ctx + AmmOff.lastRewardSlot) = s.slot) := by
  unfold handleCancelAmmExit at h
  svm_symexec h using [checkAmmExitAuth]
  refine ⟨ctx, lpPfl, lpOwner, _, progId, hparse, hreq_8, hreq_9, hreq_10, fun hv =>
    ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, ?_⟩⟩
  subst s'
  exact SvmState.readU64_writeU64_same ..

theorem compiled_amm_persistInvLegacy_tracks_inventory_when_decay_zero {sPtr : Ptr}
    {decaySlots authMag ammInv : UInt64} {ammSide : UInt8} {s s' : SvmState}
    (hv : SpanValid sPtr AmmOff.slotStride)
    (h : persistAmmInvLegacy sPtr decaySlots authMag ammInv ammSide s = .ok () s') :
    (decaySlots = 0 → 0 < authMag.toNat →
      s'.readU64 (sPtr + AmmSlotOff.lastAmmInv) = ammInv ∧ s'.readU8 (sPtr + AmmSlotOff.lastAmmSide) = ammSide) := by
  unfold persistAmmInvLegacy at h
  svm_symexec +split h
  · exact fun _ _ => ⟨by svm_frame_close, by svm_frame_close⟩
  · exact fun hz hp => absurd (by simp_all : False) id

theorem compiled_amm_exitGate_fails_closed_after_unlock {d : Ptr} {curSlot : UInt64} {s s' : SvmState}
    (h : requireAmmExitOpen d curSlot s = .ok () s') :
    s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0 → curSlot < s.readU64 (d + AmmOff.exitUnlockSlot) := by
  unfold requireAmmExitOpen at h
  svm_peel_branches h
  all_goals simp_all

/-- Compiled summary for the vault bounty. -/
theorem vault_bounty_not_claimable :
    (type_of% (fun input s s' => @compiled_pv_requestWithdraw_locks_timer_and_cap input s s')) ∧
    (type_of% (fun rData burnSh livePayout curSlot payout s s' room
      (h : pvExitCapLimit rData burnSh livePayout curSlot s = .ok payout s') =>
      (compiled_pv_exitCap_gate_and_cap room h).2)) ∧
    (type_of% (fun input s s' => @compiled_pv_initVault_forbids_feeTok_delegate_and_close_auth input s s')) ∧
    (type_of% (fun input s s' => @compiled_pv_setVaultMatcher_pins_lpPfl input s s')) ∧
    (type_of% (fun input s s' => @compiled_pv_takeover_realized_fee_covers_spot_gap input s s')) ∧
    (type_of% (fun d curSlot s s' => @compiled_amm_exitGate_fails_closed_after_unlock d curSlot s s')) :=
  ⟨@compiled_pv_requestWithdraw_locks_timer_and_cap,
    fun _ _ _ _ _ _ _ hroom h => (compiled_pv_exitCap_gate_and_cap hroom h).2,
    @compiled_pv_initVault_forbids_feeTok_delegate_and_close_auth, @compiled_pv_setVaultMatcher_pins_lpPfl,
    @compiled_pv_takeover_realized_fee_covers_spot_gap, @compiled_amm_exitGate_fails_closed_after_unlock⟩

end Percolator.Verify.TypedVaultAmmRewards
