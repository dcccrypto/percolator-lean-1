import Percolator.Verify.TypedVaultWithdrawFull
import Percolator.Verify.TypedVaultAmmRewards
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedVaultWithdrawSpotSafety

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.WireAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault Percolator.Verify.TypedVaultAmmRewards

/-!
Issue #113: withdrawal spot authentication, rejection, conservative payout, and exit availability.
Spot equity here means credited collateral with active adverse mark-to-feed adjustments.
Uncredited positive PnL is excluded. Terminal legs retain the recorded wind-down valuation.
-/

private def ActiveSpotCore (ammData : Ptr) (mkt feed : AccountView) (curSlot curTs : UInt64)
    (s : SvmState) (post : UInt64 → SvmState → Prop) : Prop :=
  ∃ (mSlot maxC feedP feedC : UInt64) (s1 s2 s3 : SvmState),
    OracleAmmMatcher.findAmmMarketSlotLoop ammData (s.readU64 (mkt.dataPtr + MktOff.marketId)) 0
      (s.readU8 (ammData + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64 s = .ok mSlot s1 ∧
    mSlot < (s.readU8 (ammData + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64 ∧
    s1.readU8 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedType) ≠ OracleAdapter.FEED_CUSTOM ∧
    OracleAdapter.parseOracleFeed feed (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedAccount)
      (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedOwner)
      (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedId)
      (s1.readU8 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedType))
      (s1.readU8 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.flags) &&& 1 != 0) false
      (s1.readU64 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.maxFeedAge)) curSlot curTs s1 =
      .ok (feedP, feedC) s2 ∧
    Math.mulDiv64 feedP (s1.readU64 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.maxConfBps))
      BPS_DEN s2 = .ok maxC s3 ∧
    feedC ≤ maxC ∧ post feedP s3

def ActiveSpotSpec (ammData : Ptr) (mkt feed : AccountView) (curSlot curTs : UInt64) (s : SvmState) : Prop :=
  ActiveSpotCore ammData mkt feed curSlot curTs s fun feedP s3 => s3.readU64 (mkt.dataPtr + MktOff.markPrice) = feedP

theorem pair_active_spec {vData ammData : Ptr} {percProg mkt feed : AccountView}
    {curSlot curTs : UInt64} {s t : SvmState}
    (active : s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_ACTIVE)
    (h : pvDepositPairAligned vData ammData percProg mkt feed curSlot curTs true s = .ok () t) :
    ActiveSpotSpec ammData mkt feed curSlot curTs s := by
  unfold pvDepositPairAligned at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  svm_symexec h using [PercolatorVault.requireNonDup]
  simp only [active] at h
  simp only [show (STATUS_ACTIVE == STATUS_WINDDOWN || STATUS_ACTIVE == STATUS_RESOLVED) = false
    by decide, Bool.false_eq_true, ↓reduceIte] at h
  svm_symexec h using [PercolatorVault.requireNonDup]
  obtain ⟨mSlot, s1, hLoop, h⟩ := step_bind h
  svm_symexec h 6
  obtain ⟨⟨feedP, feedC⟩, s2, hParse, h⟩ := step_bind h
  obtain ⟨maxC, s3, hMul, h⟩ := step_bind h
  svm_symexec h
  exact ⟨mSlot, maxC, feedP, feedC, s1, s2, s3, hLoop, hreq_8, hreq_9, hParse, hMul, hreq_10, hreq_11⟩


/-- Terminal markets keep their recorded valuation. Active markets authenticate a live, exact spot. -/
def PairSpotSpec (ammData : Ptr) (mkt feed : AccountView) (slot ts : UInt64) (s : SvmState) : Prop :=
  s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_WINDDOWN ∨
  s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_RESOLVED ∨
  s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_ACTIVE ∧ ActiveSpotSpec ammData mkt feed slot ts s

theorem pair_spot_spec {vData ammData : Ptr} {percProg mkt feed : AccountView}
    {slot ts : UInt64} {s t : SvmState}
    (h : pvDepositPairAligned vData ammData percProg mkt feed slot ts true s = .ok () t) :
    PairSpotSpec ammData mkt feed slot ts s := by
  by_cases hw : s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_WINDDOWN
  · exact Or.inl hw
  by_cases hr : s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_RESOLVED
  · exact Or.inr (Or.inl hr)
  have ha : s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_ACTIVE := by
    unfold pvDepositPairAligned at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    svm_symexec h using [PercolatorVault.requireNonDup]
    exact hreq_5
  exact Or.inr (Or.inr ⟨ha, pair_active_spec ha h⟩)

/-- A finite execution trace, including a specification for every pair, indexed by the trailing count. -/
def PairsSpotSpec (vData ammData : Ptr) (percProg : AccountView) (slot ts : UInt64) :
    Nat → UInt64 → UInt64 → SvmState → Prop
  | 0, _, _, _ => True
  | k + 1, mc, fc, s => ∃ mn fn s1 s2 s3,
    PairSpotSpec ammData mc fc slot ts s ∧
    pvDepositPairAligned vData ammData percProg mc fc slot ts true s = .ok () s1 ∧
    nextCursor mc s1 = .ok mn s2 ∧ nextCursor fc s2 = .ok fn s3 ∧
    PairsSpotSpec vData ammData percProg slot ts k mn fn s3

theorem pairs_spot_spec (vData ammData : Ptr) (percProg : AccountView) (slot ts k : UInt64)
    {mc fc : UInt64} {s t : SvmState}
    (h : pvDepositPairsLoop vData ammData percProg mc fc k slot ts true s = .ok () t) :
    PairsSpotSpec vData ammData percProg slot ts k.toNat mc fc s := by
  generalize hn : k.toNat = n at *
  induction n generalizing k mc fc s with
  | zero => trivial
  | succ n ih =>
    have hp : k > 0 := UInt64.lt_iff_toNat_lt.mpr (by simpa only [UInt64.toNat_zero] using (show 0 < k.toNat by omega))
    have hd : (k - 1).toNat = n := by
      rw [u64_sub_toNat_noWrap (by simpa only [UInt64.toNat_one] using (show 1 ≤ k.toNat by omega))]
      change k.toNat - 1 = n
      omega
    rw [pvDepositPairsLoop] at h
    simp only [hp, ↓reduceDIte] at h
    obtain ⟨_, s1, hPair, h⟩ := step_bind h
    obtain ⟨mn, s2, hMn, h⟩ := step_bind h
    obtain ⟨fn, s3, hFn, h⟩ := step_bind h
    exact ⟨mn, fn, s1, s2, s3, pair_spot_spec hPair, hPair, hMn, hFn, ih _ h hd⟩

/-- The guard binds the matcher to this portfolio and validates every trailing market. -/
def OpenSpotTrace (vData : Ptr) (pfl perc : AccountView) (ctx : Ptr) (s : SvmState) : Prop :=
  ∃ amm feed slot ts sA sB,
    pvSkipAccounts (s.readU64 ctx) (s.readU64 (ctx + 16)) s = .ok amm sA ∧
    readPubkey sA (keyPtr amm) = readPubkey sA (pfl.dataPtr + PflOff.matcherCtx) ∧
    readPubkey sA (ownerPtr amm) = readPubkey sA (vData + PvOff.allowedMatcherProg) ∧
    sA.readU64 (amm + ABI.accDataLenOffset) = OracleAmmMatcher.AmmOff.size ∧
    sA.readU32 (dataPtr amm) = MAGIC_MRET ∧
    nextCursor amm sA = .ok feed sA ∧
    OracleAdapter.getClockSlotAndTs sA = .ok (slot, ts) sB ∧
    slot = sA.slot ∧ ts = sA.unixTimestamp ∧
    PairsSpotSpec vData (dataPtr amm) perc slot ts (s.readU64 (ctx + 16)).toNat
      (s.readU64 ctx) feed sB

def OpenSpotSpec (vData : Ptr) (pfl perc : AccountView) (ctx : Ptr) (s : SvmState) : Prop :=
  s.readU64 (pfl.dataPtr + PflOff.totalIm) ≠ 0 → OpenSpotTrace vData pfl perc ctx s

/-- The initial inventory flag selects the authenticated trace reached by the compiled handler. -/
def InputOpenSpotSpec (vData : Ptr) (pfl perc : AccountView) (ctx : Ptr)
    (initial checked : SvmState) : Prop :=
  initial.readU64 (pfl.dataPtr + PflOff.totalIm) ≠ 0 → OpenSpotTrace vData pfl perc ctx checked

theorem check_spot_spec {vData ctx : Ptr} {pfl perc : AccountView} {s t : SvmState}
    (h : pvCheckDepositSpotAligned vData pfl perc ctx true s = .ok () t) :
    OpenSpotSpec vData pfl perc ctx s := by
  intro hopen
  unfold pvCheckDepositSpotAligned at h
  svm_symexec +split h using [PercolatorVault.requireNonDup]
  all_goals first | exact absurd ‹_› (by simpa using hopen) | skip
  obtain ⟨amm, sA, hSkip, h⟩ := step_bind h
  svm_symexec h using [PercolatorVault.requireNonDup]
  obtain ⟨⟨slot, ts⟩, sB, hClk, h⟩ := step_bind h
  simp only [UInt64.add_zero] at hSkip hreq_4 h
  exact ⟨amm, feedStart, slot, ts, sA, sB, hSkip, hreq_1, hreq_2, hreq_3, hreq_4,
    hcursor, hClk, (pv_getClockSlotAndTs_ok hClk).1, (pv_getClockSlotAndTs_ok hClk).2,
    pairs_spot_spec _ _ _ _ _ _ h⟩

private theorem mbind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  change SolanaM.bind m f s = f a t
  unfold SolanaM.bind
  rw [h]

private theorem margin_frame {eff oi raw mark bps floor result : UInt64} {s t : SvmState}
    (room : 16 ≤ s.stackSp.toNat)
    (h : pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok result t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 16 := by
  unfold pvComputeMarginWithAdlFloor at h
  svm_symexec +split h
  all_goals
    refine ⟨by svm_frame_close, ?_⟩
    first
      | exact hstack.mono (by omega)
      | simpa only [hpost] using MathSpecs.StackStep.refl s 16

private theorem verify_leg_frame {m lp key slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (room : 24 ≤ s.stackSp.toNat)
    (h : verifyLegMarketEntryKLoop m lp key slot rem mode s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 24 := by
  generalize hn : rem.toNat = n at *
  induction n using Nat.strongRecOn generalizing rem m s t with
  | ind n ih =>
    rw [verifyLegMarketEntryKLoop] at h
    svm_symexec +split h using [PercolatorVault.requireNonDup, margin_frame]
    all_goals first
      | exact ⟨by svm_frame_close, hstack.mono (by omega)⟩
      | unfold SolanaM.fail at h
        cases h
      | have hp : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp ‹rem > 0›
        have dec : (rem - 1).toNat < n := by
          rw [u64_sub_toNat_noWrap (by simpa only [UInt64.toNat_one] using (show 1 ≤ rem.toNat by omega))]
          change rem.toNat - 1 < n
          omega
        exact ih (rem - 1).toNat dec room h rfl

private theorem scan_frame {fData mCtx slot idx acc result : UInt64} {mode : UInt8} {s t : SvmState}
    (room : 24 * (8 - idx.toNat) ≤ s.stackSp.toNat)
    (h : scanPvPflPosPnlLoop fData mCtx slot idx acc mode s = .ok result t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t (24 * (8 - idx.toNat)) := by
  generalize hn : 8 - idx.toNat = n at *
  induction n using Nat.strongRecOn generalizing idx acc s t with
  | ind n ih =>
    rw [scanPvPflPosPnlLoop] at h
    svm_symexec +split h using [verify_leg_frame]
    all_goals first
      | exact ⟨by svm_frame_close, hstack.mono (by omega)⟩
      | exact ⟨by svm_frame_close, by simpa only [hpost] using MathSpecs.StackStep.refl s _⟩
      | have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp ‹idx < MAX_LEGS›
        have next : (idx + 1).toNat = idx.toNat + 1 :=
          u64_add_toNat_noWrap (by simpa only [UInt64.reduceToNat] using (show idx.toNat + 1 < 2 ^ 64 by omega))
        obtain ⟨hRF, hRS⟩ := ih _ (by omega) h rfl (by
          first
            | have hs := hstack.1
              omega
            | omega)
        refine ⟨by svm_frame_close, ?_⟩
        first
          | exact (hstack.trans hRS).mono (by omega)
          | exact hRS.mono (by omega)

private theorem nav_frame {vData mCtx slot : UInt64} {pfl perc : AccountView}
    {mode : UInt8} {result : UInt64 × UInt64} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat)
    (h : loadFreshPvNav vData pfl perc mCtx slot mode s = .ok result t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 192 := by
  unfold loadFreshPvNav at h
  svm_symexec h using [scan_frame]
  exact ⟨by svm_frame_close, hstack⟩

private theorem context_start_read (s : SvmState) (p mc key k : UInt64)
    (bound : p.toNat + 24 < 2 ^ 64) :
    (((s.writeU64 p mc).writeU64 (p + 8) key).writeU64 (p + 16) k).readU64 p = mc := by
  have p8 : (p + 8).toNat = p.toNat + 8 :=
    u64_add_toNat_noWrap (by simpa only [UInt64.reduceToNat] using (show p.toNat + 8 < 2 ^ 64 by omega))
  have p16 : (p + 16).toNat = p.toNat + 16 :=
    u64_add_toNat_noWrap (by simpa only [UInt64.reduceToNat] using (show p.toNat + 16 < 2 ^ 64 by omega))
  have hle {q : UInt64} (hq : q.toNat ≤ 0xFFFFFFFFFFFFFFF7) : q ≤ 0xFFFFFFFFFFFFFFF7 :=
    UInt64.le_iff_toNat_le.mpr (by simpa only [UInt64.reduceToNat] using hq)
  rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))
        (hle (by omega)) (hle (by omega)),
      SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (UInt64.le_refl _))
        (hle (by omega)) (hle (by omega))]
  exact SvmState.readU64_writeU64_same _ _ _

/-- Necessary condition of the complete compiled handler, including zero payouts and any queue delay. -/
theorem handleWithdrawVault_open_requires_spot_aligned {input : Ptr} {s t : SvmState}
    (h : handleWithdrawVault input s = .ok () t)
    (room : 2000 ≤ s.stackSp.toNat) :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (receipt owner dest dex pfl auth mint dexVault tok perc : AccountView)
      (ctx slot cap nav : UInt64) (pre navOut aligned : SvmState),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      nextCursor vault s = .ok receipt s ∧ nextCursor receipt s = .ok owner s ∧
      nextCursor owner s = .ok dest s ∧ nextCursor dest s = .ok dex s ∧
      nextCursor dex s = .ok pfl s ∧ nextCursor pfl s = .ok auth s ∧
      nextCursor auth s = .ok mint s ∧ nextCursor mint s = .ok dexVault s ∧
      nextCursor dexVault s = .ok tok s ∧ nextCursor tok s = .ok perc s ∧
      loadFreshPvNav vault.dataPtr pfl perc ctx slot 0 pre = .ok (cap, nav) navOut ∧
      pvCheckDepositSpotAligned vault.dataPtr pfl perc ctx true navOut = .ok () aligned ∧
      OpenSpotSpec vault.dataPtr pfl perc ctx navOut ∧
      SymFrame (fun p => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 p) s pre ∧
      SymFrame (fun p => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 p) s navOut ∧
      (∀ p : Ptr, s.stackSp.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
        (∀ q, inSpan p 8 q → ¬ inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 q) →
        navOut.readU64 p = s.readU64 p) ∧
      (192 ≤ pre.stackSp.toNat → ∀ p : Ptr, pre.stackSp.toNat ≤ p.toNat →
        p.toNat + 8 ≤ 2 ^ 64 → navOut.readU64 p = pre.readU64 p) ∧
      (s.stackSp.toNat ≤ (pfl.dataPtr + PflOff.totalIm).toNat →
        (pfl.dataPtr + PflOff.totalIm).toNat + 8 ≤ 2 ^ 64 →
        (∀ q, inSpan (pfl.dataPtr + PflOff.totalIm) 8 q →
          ¬ inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 q) →
        InputOpenSpotSpec vault.dataPtr pfl perc ctx s navOut) ∧
      ∃ countState k mc,
        SymFrame (fun p => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 p) s countState ∧
        pvDepositMktCount vault.dataPtr pfl (n - 1) countState = .ok k countState ∧
        (if n > 11 then nextCursor perc else pure 0) countState = .ok mc countState ∧
        ctx = pre.stackSp ∧ pre.readU64 ctx = mc ∧ pre.readU64 (ctx + 16) = k ∧
        navOut.readU64 ctx = mc ∧ navOut.readU64 (ctx + 16) = k := by
  unfold handleWithdrawVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  svm_symexec h using [PercolatorVault.getClockSlot]
  svm_symexec +split h using [pvDepositMktCount]
  all_goals
    obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := step_bind h
    obtain ⟨_, aligned, hSpot, _⟩ := step_bind h
    have clockAlloc : SymFrame (fun _ => False) s s₁ := by
      rw [hs₁]
      exact ⟨fun _ _ => rfl, by simpa only [withStackSp_stackSp] using (show a.toNat ≤ _ by omega), rfl⟩
    have pendingWrite : SymFrame (WSpan (vault.dataPtr + PvOff.totalPendingShares) 8) s₂ s₃ := by
      rw [hs₃]
      exact SymFrame.of_writeU64 _ _ _
    have hs := hstack.1
    have ctxBound : mCtx.toNat + 24 < 2 ^ 64 := by
      have h := s₃.stackSp.toNat_lt
      omega
    have ctx16 : (mCtx + 16).toNat = mCtx.toNat + 16 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]
      omega
    have ctxSp : s₇.stackSp = mCtx := by
      simp only [hs₇, hs₆, hs₅, hs₄, withStackSp, SvmState.writeU64, SvmState.writeU32,
        SvmState.writeU16, SvmState.writeU8]
    have nf := (nav_frame (by omega) hNav).1
    have sf : SymFrame (fun p => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 p) s navOut := by
      svm_frame_close
    refine ⟨n, vault, ix, progId, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda,
      mint, dexVault, tokProg, percProg, mCtx, _, cap, nav, _, navOut, aligned,
      hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4,
      hcursor_5, hcursor_6, hcursor_7, hcursor_8, hcursor_9, hNav, hSpot, check_spot_spec hSpot,
      by svm_frame_close, sf,
      fun p above finish avoid => sf.readU64_preserved above finish avoid,
      fun room p above finish =>
        (nav_frame room hNav).1.readU64_preserved above finish (fun _ _ h => h), ?_, ?_⟩
    · intro above finish avoid hopen
      apply check_spot_spec hSpot
      rw [sf.readU64_preserved above finish avoid]
      exact hopen
    · first
        | refine ⟨_, nMkts, mktStart, ?_, hpvDepositMktCount, ?_, ?_, ?_, ?_, ?_, ?_⟩
        | refine ⟨_, nMkts, 0, ?_, hpvDepositMktCount, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · svm_frame_close
      · first
          | simpa only [hc, ↓reduceIte] using hcursor_10
          | simp only [hc, ↓reduceIte, pure_ok_iff, and_self]
      · exact ctxSp.symm
      · simp only [hs₇, hs₆, hs₅, UInt64.add_zero]
        exact context_start_read _ _ _ _ _ ctxBound
      · svm_frame_close
      · rw [nf.readU64_preserved (p := mCtx) (by simp only [ctxSp, Nat.le_refl]) (by omega) (fun _ _ h => h)]
        simp only [hs₇, hs₆, hs₅, UInt64.add_zero]
        exact context_start_read _ _ _ _ _ ctxBound
      · rw [nf.readU64_preserved (p := mCtx + 16) (by
          rw [ctxSp, ctx16]
          omega) (by
          rw [ctx16]
          omega) (fun _ _ h => h)]
        svm_frame_close

private theorem dispatch_op3_eq {input : Ptr} {s : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (ho : s.readU8 (ix.ptr + 0) = 3) (hi : ix.len ≥ 1) :
    PercolatorVault.dispatch input s = handleWithdrawVault input s := by
  unfold dispatch
  rw [mbind_ok hp]
  change (SolanaM.require (decide (ix.len ≥ 1)) Err.invalidInstructionData >>= _) s = _
  rw [mbind_ok (require_succeeds _ _ s (decide_eq_true hi))]
  change (loadU8 ix.ptr 0 >>= _) s = _
  rw [mbind_ok (rfl : loadU8 ix.ptr 0 s = .ok (s.readU8 (ix.ptr + 0)) s)]
  simp only [ho, show ((3 : UInt8) == 0) = false by decide,
    show ((3 : UInt8) == 1) = false by decide, show ((3 : UInt8) == 2) = false by decide,
    show ((3 : UInt8) == 3) = true by decide, Bool.false_eq_true, ↓reduceIte]

/-- Dispatcher opcode 3 has the same complete-handler necessary condition. -/
theorem dispatch_op3_is_handleWithdrawVault {input : Ptr} {s t : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (ho : s.readU8 (ix.ptr + 0) = 3)
    (h : PercolatorVault.dispatch input s = .ok () t) : handleWithdrawVault input s = .ok () t := by
  unfold dispatch at h
  svm_symexec h
  cases hp.symm.trans hparse
  simp only [ho, show ((3 : UInt8) == 0) = false by decide,
    show ((3 : UInt8) == 1) = false by decide, show ((3 : UInt8) == 2) = false by decide,
    show ((3 : UInt8) == 3) = true by decide, Bool.false_eq_true, ↓reduceIte] at h
  exact h

/-- Recorded terminal valuation and conservative active adverse exposure, excluding uncredited gains. -/
structure SpotLeg where
  status : UInt8
  mark : Nat
  feed : Nat
  quantity : Nat
  long : Bool

def SpotLeg.adverse (l : SpotLeg) : Nat :=
  if l.status = STATUS_WINDDOWN ∨ l.status = STATUS_RESOLVED then 0
  else (if l.long then l.mark - l.feed else l.feed - l.mark) * l.quantity / POS_SCALE.toNat

def SpotLeg.aligned (l : SpotLeg) : Prop :=
  l.status = STATUS_WINDDOWN ∨ l.status = STATUS_RESOLVED ∨
    l.status = STATUS_ACTIVE ∧ l.mark = l.feed

def spotEquity (credited : Nat) (legs : List SpotLeg) : Nat :=
  credited - (legs.map SpotLeg.adverse).sum

theorem spot_equity_eq_mark_nav (credited : Nat) (legs : List SpotLeg)
    (ha : ∀ l ∈ legs, l.aligned) : spotEquity credited legs = credited := by
  have hz : (legs.map SpotLeg.adverse).sum = 0 := by
    induction legs with
    | nil => rfl
    | cons l ls ih =>
      have hl := ha l (by simp)
      have ht : ∀ x ∈ ls, x.aligned := fun x hx => ha x (by simp [hx])
      have hzero : l.adverse = 0 := by
        rcases hl with hw | hr | ⟨_, he⟩
        · simp [SpotLeg.adverse, hw]
        · simp [SpotLeg.adverse, hr]
        · simp [SpotLeg.adverse, he]
      simp only [List.map_cons, List.sum_cons, hzero, ih ht, Nat.zero_add]
  simp only [spotEquity, hz, Nat.sub_zero]

/-- Floor rounding and the queue ceiling both preserve incumbent share NAV. -/
theorem withdrawal_pool_bounds (burn total equity payout : Nat)
    (ht : 0 < total) (hb : burn ≤ total) (hp : payout ≤ burn * equity / total) :
    payout * total ≤ burn * equity ∧
    (total - burn) * equity ≤ total * (equity - payout) := by
  have hm : payout * total ≤ burn * equity :=
    Nat.le_trans (Nat.mul_le_mul_right total hp) (Nat.div_mul_le_self _ _)
  have he : payout ≤ equity := by
    have hd : burn * equity / total ≤ equity := by
      apply (Nat.div_le_iff_le_mul ht).mpr
      have hmul := Nat.mul_le_mul_right equity hb
      rw [Nat.mul_comm equity total]
      omega
    exact Nat.le_trans hp hd
  refine ⟨hm, ?_⟩
  rw [Nat.mul_sub_left_distrib, Nat.sub_mul]
  have hm' : total * payout ≤ burn * equity := by simpa only [Nat.mul_comm] using hm
  exact Nat.sub_le_sub_left hm' _

/-- No over-withdrawal at the credited spot equity. Queued withdrawals may only lower the floor payout. -/
theorem payoutOfFull_le_spot_equity
    (a : Percolator.Verify.TypedVaultWithdrawExists.Accs) (ix : LeanSVM.ByteSlice) (s : SvmState)
    (h : Percolator.Verify.TypedVaultWithdrawFull.B1HypFull a ix s)
    (legs : List SpotLeg) (ha : ∀ l ∈ legs, l.aligned)
    (ht : 0 < (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat) :
    let total := (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat
    let burn := (s.readU64 (ix.ptr + 1)).toNat
    let equity := spotEquity (Percolator.Verify.TypedVaultWithdrawExists.capOf a s).toNat legs
    let payout := (Percolator.Verify.TypedVaultWithdrawFull.payoutOfFull a ix s).toNat
    equity = (Percolator.Verify.TypedVaultWithdrawExists.capOf a s).toNat ∧
    payout * total ≤ burn * equity ∧ (total - burn) * equity ≤ total * (equity - payout) := by
  dsimp only
  rw [spot_equity_eq_mark_nav _ _ ha]
  refine ⟨rfl, withdrawal_pool_bounds _ _ _ _ ht ?_ ?_⟩
  · have hb := h.hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans hb.1.1.2 hb.1.2)
  · have hp := Percolator.Verify.TypedVaultWithdrawFull.payoutOfFull_le_live a ix s
    rw [Percolator.Verify.TypedVaultWithdrawFull.payoutOf_toNat_full a ix s h] at hp
    exact hp

/-- The compiled pair validation prefix, stopping before the final mark comparison. -/
def pairQuote (vData ammData : Ptr) (percProg mkt feed : AccountView)
    (curSlot curTs : UInt64) (isWithdraw : Bool := false) : SolanaM (Option UInt64) := do
  PercolatorVault.requireNonDup mkt
  if !isWithdraw then PercolatorVault.requireNonDup feed
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (mData + MktOff.dex) (vData + PvOff.dex)) PErr.dexMismatch
  if isWithdraw then
    let status ← loadU8 mData MktOff.status
    if status == STATUS_WINDDOWN || status == STATUS_RESOLVED then return none
    SolanaM.require (status == STATUS_ACTIVE) PErr.invalidStatus
    PercolatorVault.requireNonDup feed
  else
    SolanaM.require ((← loadU64 mData MktOff.lastOracleSlot) == curSlot) PErr.oracleStale
  let mid ← loadU64 mData MktOff.marketId
  let nAllowed := (← loadU8 ammData OracleAmmMatcher.AmmOff.allowedCount).toUInt64
  SolanaM.require (nAllowed >= 1 && nAllowed <= MAX_LEGS) VErr.marketNotAllowed
  let mSlot ← OracleAmmMatcher.findAmmMarketSlotLoop ammData mid 0 nAllowed
  SolanaM.require (mSlot < nAllowed) VErr.marketNotAllowed
  let sPtr := ammData + OracleAmmMatcher.AmmOff.slotsBase + mSlot * OracleAmmMatcher.AmmOff.slotStride
  let feedType   ← loadU8  sPtr OracleAmmMatcher.AmmSlotOff.feedType
  let flags      ← loadU8  sPtr OracleAmmMatcher.AmmSlotOff.flags
  let maxFeedAge ← loadU64 sPtr OracleAmmMatcher.AmmSlotOff.maxFeedAge
  let maxConfBps ← loadU64 sPtr OracleAmmMatcher.AmmSlotOff.maxConfBps
  SolanaM.require (feedType != OracleAdapter.FEED_CUSTOM) VErr.matcherNotAllowed
  let (feedP, feedC) ← OracleAdapter.parseOracleFeed feed
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedAccount)
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedOwner)
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedId)
    feedType ((flags &&& 1) != 0) false maxFeedAge curSlot curTs
  let maxC ← Math.mulDiv64 feedP maxConfBps BPS_DEN
  SolanaM.require (feedC <= maxC) OracleAdapter.OErr.feedWideConf
  return some feedP


private theorem bind_congr {α β : Type} {m : SolanaM α} {f g : α → SolanaM β}
    (h : ∀ x, f x = g x) : (m >>= f) = (m >>= g) := by
  congr 1
  exact funext h

private theorem pair_quote_factor (vData ammData : Ptr) (perc mkt feed : AccountView) (slot ts : UInt64) :
    pvDepositPairAligned vData ammData perc mkt feed slot ts true = (do
      let q ← pairQuote vData ammData perc mkt feed slot ts true
      match q with
      | none => pure ()
      | some p => SolanaM.require ((← loadU64 mkt.dataPtr MktOff.markPrice) == p) VErr.spotDiverged) := by
  unfold pvDepositPairAligned pairQuote
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  iterate 10
    apply bind_congr
    intro _
  split
  · simp only [pure_bind]
  · simp only [bind_assoc, pure_bind]

/-- A valid active feed with a diverged mark fails with 509 at the comparison, at every queue delay. -/
theorem pvDepositPairAligned_diverged_active_leg_rejects
    {vData ammData : Ptr} {perc mkt feed : AccountView} {slot ts price : UInt64} {s u : SvmState}
    (ready : pairQuote vData ammData perc mkt feed slot ts true s = .ok (some price) u)
    (diverged : u.readU64 (mkt.dataPtr + MktOff.markPrice) ≠ price) :
    pvDepositPairAligned vData ammData perc mkt feed slot ts true s = .err VErr.spotDiverged u := by
  rw [pair_quote_factor, mbind_ok ready]
  change SolanaM.require (u.readU64 (mkt.dataPtr + MktOff.markPrice) == price) VErr.spotDiverged u = _
  simp [SolanaM.require, diverged, SolanaM.fail]

/-- A terminal market authenticates its market account and never reads the supplied feed. -/
theorem terminal_pair_without_live_feed
    {vData ammData : Ptr} {perc mkt : AccountView} {slot ts : UInt64} {s : SvmState}
    (nd : s.readU8 mkt = ABI.nonDupMarker)
    (owner : readPubkey s mkt.ownerPtr = readPubkey s perc.keyPtr)
    (size : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (magic : s.readU32 (mkt.dataPtr + MktOff.magic) = MAGIC_MARKET)
    (dex : readPubkey s (mkt.dataPtr + MktOff.dex) = readPubkey s (vData + PvOff.dex))
    (status : s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_WINDDOWN ∨
      s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_RESOLVED) :
    ∀ feed, pvDepositPairAligned vData ammData perc mkt feed slot ts true s = .ok () s := by
  intro feed
  unfold pvDepositPairAligned
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [bind_ok_iff, require_ok_iff, loadU8_ok_iff, loadU32_ok_iff, rawLoadU8_ok_iff,
    pubkeyEq_ok_iff, AccountView.dataLen, rawLoadU64_ok_iff, PercolatorVault.requireNonDup]
  simp only [UInt64.add_zero] at magic
  simp [and_assoc, nd, owner, size, magic, dex, status, pure_ok_iff]

/-- Flat vaults do not inspect a matcher or any live feed. -/
theorem flat_spot_check {vData ctx : Ptr} {pfl perc : AccountView} {s : SvmState}
    (flat : s.readU64 (pfl.dataPtr + PflOff.totalIm) = 0) :
    pvCheckDepositSpotAligned vData pfl perc ctx true s = .ok () s := by
  unfold pvCheckDepositSpotAligned
  apply (bind_ok_iff ..).mpr
  refine ⟨0, s, (loadU64_ok_iff ..).mpr ⟨flat.symm, rfl⟩, ?_⟩
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_ok_iff, and_self]

/-- Full constructive flat execution, including payment and share accounting. -/
theorem handleWithdrawVault_flat_legacy_exists :
    type_of% @Percolator.Verify.TypedVaultWithdrawFinal.handleWithdrawVault_flat_exists :=
  @Percolator.Verify.TypedVaultWithdrawFinal.handleWithdrawVault_flat_exists

/-- Full constructive open execution with the framed spot contract and exact floor/queue payout. -/
theorem handleWithdrawVault_aligned_open_exists :
    type_of% @Percolator.Verify.TypedVaultWithdrawFull.handleWithdrawVault_open_lp_exists :=
  @Percolator.Verify.TypedVaultWithdrawFull.handleWithdrawVault_open_lp_exists

/-- A pinned, aligned active feed provides the framed open-vault safety contract constructively. -/
theorem aligned_open_one_market_witness :
    type_of% Percolator.Verify.TypedVaultWithdrawFull.withdrawSafety_open_one_market_witness :=
  Percolator.Verify.TypedVaultWithdrawFull.withdrawSafety_open_one_market_witness

private inductive KVTree (α : Type) where
  | e
  | l (k : UInt64) (v : α)
  | n (k : UInt64) (v : α) (lo hi : KVTree α)

private def KVTree.get {α : Type} (d : α) (p : UInt64) : KVTree α → α
  | .e => d
  | .l k v => if p == k then v else d
  | .n k v lo hi => if p < k then lo.get d p else if p == k then v else hi.get d p

private def wfTree : KVTree UInt8 :=
  (.n 17179963660 215 (.n 17179910992 255 (.n 17179879834 1 (.n 17179869282 76 (.n 17179869272 48 (.n 17179869194 1
  (.n 17179869192 255 (.l 17179869184 14) .e) (.l 17179869200 1)) (.n 17179869280 80 (.l 17179869273 1) (.l
  17179869281 86))) (.n 17179869352 6 (.n 17179869288 11 (.l 17179869283 84) (.l 17179869320 5)) (.n 17179869433 3
  (.l 17179869432 233) (.l 17179879832 255)))) (.n 17179879960 3 (.n 17179879921 86 (.n 17179879912 152 (.l
  17179879840 2) (.l 17179879920 80)) (.n 17179879923 82 (.l 17179879922 76) (.l 17179879928 1))) (.n 17179890322 1
  (.n 17179890320 255 (.l 17179879992 2) (.l 17179890321 1)) (.n 17179900656 255 (.l 17179890328 3) (.l 17179900664
  4))))) (.n 17179921561 2 (.n 17179921418 76 (.n 17179921408 208 (.n 17179921336 6 (.n 17179921328 255 (.l
  17179911000 5) .e) (.l 17179921368 11)) (.n 17179921416 80 (.l 17179921409 3) (.l 17179921417 70))) (.n
  17179921505 3 (.n 17179921420 1 (.l 17179921419 79) (.l 17179921504 233)) (.n 17179921528 13 (.l 17179921520 1)
  (.l 17179921560 1)))) (.n 17179942984 8 (.n 17179921648 1 (.n 17179921608 1 (.l 17179921576 12) (.l 17179921640
  1)) (.n 17179932648 7 (.l 17179932640 255) (.l 17179942976 255))) (.n 17179963656 6 (.n 17179953320 9 (.l
  17179953312 255) (.l 17179963648 255)) (.n 17179963658 246 (.l 17179963657 221) (.l 17179963659 225)))))) (.n
  17179984401 1 (.n 17179963677 91 (.n 17179963669 235 (.n 17179963665 203 (.n 17179963663 147 (.n 17179963662 161
  (.l 17179963661 101) .e) (.l 17179963664 217)) (.n 17179963667 70 (.l 17179963666 225) (.l 17179963668 206))) (.n
  17179963673 180 (.n 17179963671 172 (.l 17179963670 121) (.l 17179963672 28)) (.n 17179963675 237 (.l 17179963674
  133) (.l 17179963676 95)))) (.n 17179963685 255 (.n 17179963681 140 (.n 17179963679 145 (.l 17179963678 55) (.l
  17179963680 58)) (.n 17179963683 133 (.l 17179963682 245) (.l 17179963684 126))) (.n 17179984320 255 (.n
  17179973984 255 (.l 17179963687 169) (.l 17179973992 11)) (.n 17179984360 11 (.l 17179984328 12) (.l 17179984400
  208))))) (.n 17180007312 255 (.n 17179995201 7 (.n 17179984424 5 (.n 17179984410 84 (.n 17179984409 75 (.l
  17179984408 77) .e) (.l 17179984411 80)) (.n 17179995128 13 (.l 17179995120 255) (.l 17179995200 64))) (.n
  17179995211 84 (.n 17179995209 82 (.l 17179995208 77) (.l 17179995210 69)) (.n 17179995592 1 (.l 17179995377 1)
  (.l 17179995632 14)))) (.n 17180007405 126 (.n 17180007401 241 (.n 17180007392 133 (.l 17180007320 14) (.l
  17180007400 34)) (.n 17180007403 99 (.l 17180007402 35) (.l 17180007404 157))) (.n 17180007473 1 (.n 17180007407
  205 (.l 17180007406 244) (.l 17180007440 1)) (.n 17180017792 3 (.l 17180017784 9) (.l 17180017793 1)))))))

/-- Serialized 14-account withdrawal: one refreshed open short, slot 1, feed price 1,000,000. -/
private def withdrawalFixtureMem (status : UInt8) (mark : UInt64) (dead : Bool) (p : Ptr) : UInt8 :=
  if p == 17179984412 then status else
  if p >= 17179984488 && p < 17179984496 then
    (mark >>> ((p - 17179984488) * 8)).toUInt8 else
  if dead && p >= 17180007400 && p < 17180007533 then 0 else
  wfTree.get 0 p

private def withdrawalFixture (status : UInt8) (mark : UInt64) (dead : Bool) : SvmState :=
  { mem := withdrawalFixtureMem status mark dead, stackSp := 4096, slot := 1 }

private def fixtureFeedPrice (s : SvmState) : Option (UInt64 × UInt64) :=
  match OracleAdapter.parseOracleFeed 17180007312 17179995632 17179995664 17179995696
      OracleAdapter.FEED_PYTH_V2 false false 0 1 0 s with
  | .ok prices _ => some prices
  | .err _ _ => none

/-- Mid-ramp stale mark: the complete open-vault withdrawal rejects with error 509. -/
theorem mid_ramp_withdrawal_rejection_witness :
    (withdrawalFixture STATUS_ACTIVE 900000 false).readU64 (17179921416 + PflOff.totalIm) = 1 ∧
    (withdrawalFixture STATUS_ACTIVE 900000 false).readU64 (17179921416 + PflOff.capital) = 1001 ∧
    (withdrawalFixture STATUS_ACTIVE 900000 false).readU8 (17179921560 + LegOff.side) = SIDE_SHORT ∧
    (withdrawalFixture STATUS_ACTIVE 900000 false).readU8 (17179984408 + MktOff.status) = STATUS_ACTIVE ∧
    (withdrawalFixture STATUS_ACTIVE 900000 false).readU64 (17179984408 + MktOff.markPrice) = 900000 ∧
    fixtureFeedPrice (withdrawalFixture STATUS_ACTIVE 900000 false) = some (1000000, 0) ∧
    (SolanaM.runEntry (handleWithdrawVault 17179869184)
      (withdrawalFixture STATUS_ACTIVE 900000 false)).1 = VErr.spotDiverged := by
  decide +kernel

private def taTree : KVTree UInt64 :=
  (.n 17179932816 7 (.n 17179900664 4 (.n 17179879832 65791 (.n 17179869280 1414288976 (.n 17179869200 1 (.n
  17179869192 65791 (.l 17179869184 14) .e) (.l 17179869272 304)) (.n 17179869352 6 (.n 17179869320 5 (.l
  17179869288 11) .e) (.l 17179869432 1001))) (.n 17179879960 3 (.n 17179879920 1380734544 (.n 17179879912 152 (.l
  17179879840 2) .e) (.l 17179879928 1)) (.n 17179890328 3 (.n 17179890320 66047 (.l 17179879992 2) .e) (.l
  17179900656 255)))) (.n 17179921584 5625366096 (.n 17179911168 5 (.n 17179911000 5 (.n 17179910992 255 (.l
  17179900736 165) .e) (.l 17179911160 255)) (.n 17179921536 11 (.n 17179921504 6 (.l 17179921496 255) .e) (.l
  17179921576 976))) (.n 17179921744 12 (.n 17179921696 13 (.n 17179921688 1 (.l 17179921672 1001) .e) (.l
  17179921728 513)) (.n 17179921816 1 (.n 17179921808 1 (.l 17179921776 1) .e) (.l 17179932808 255))))) (.n
  17179974408 255 (.n 17179963904 255 (.n 17179953488 9 (.n 17179943224 82 (.n 17179943152 8 (.l 17179943144 255)
  .e) (.l 17179953480 255)) (.n 17179953648 165 (.n 17179953576 9 (.l 17179953568 255) .e) (.l 17179953720 1000)))
  (.n 17179964072 255 (.n 17179963928 10463932726783620124 (.n 17179963920 12428223917890587609 (.l 17179963912
  10637895772709248262) .e) (.l 17179963936 12178014311288245306)) (.n 17179964096 10463932726783620124 (.n
  17179964088 12428223917890587609 (.l 17179964080 10637895772709248262) .e) (.l 17179964104
  12178014311288245306)))) (.n 17179995624 1856 (.n 17179984824 464 (.n 17179984752 12 (.n 17179984744 255 (.l
  17179974416 11) .e) (.l 17179984784 11)) (.n 17179995544 255 (.n 17179984912 900000 (.l 17179984848 5) .e) (.l
  17179995552 13))) (.n 17180007736 255 (.n 17179996016 1 (.n 17179995800 256 (.l 17179995632 1413829197) .e) (.l
  17179996056 14)) (.n 17180018208 9 (.n 17180007816 133 (.l 17180007744 14) .e) (.l 17180018216 259))))))

/-- Serialized terminal fixture with allocated SPL token accounts and a zeroed oracle payload. -/
private def terminalAccountWord (status : UInt8) (p : Ptr) : UInt64 :=
  if p == 17179984832 then ((1347701581 : UInt64) ||| (status.toUInt64 <<< 32))
  else taTree.get 0 p

private def terminalAccountMem (status : UInt8) (p : Ptr) : UInt8 :=
  (terminalAccountWord status (p &&& 18446744073709551608) >>> ((p &&& 7) * 8)).toUInt8

/-- Core payment semantics with committed nested SPL writeback and explicit caller privileges. -/
private def terminalWithdrawalFixture (status : UInt8) : SvmState :=
  { mem := terminalAccountMem status, stackSp := 4096, slot := 1
    linkedCalleeProgs := [memReadBytes (terminalAccountMem status) (keyPtr 17179974408) 32]
    callerSlotPrivileges := fun _ => some (true, true)
    cpiHandler := fun mem inv =>
      let amount := memReadU64 mem (inv.dataPtr + 1)
      let dest := 17179900656 + 152
      let source := 17179953568 + 152
      (0, memWriteU64 (memWriteU64 mem dest (memReadU64 mem dest + amount))
        source (memReadU64 mem source - amount)) }

private def terminalWithdrawalAccs : Percolator.Verify.TypedVaultWithdrawExists.Accs :=
  ⟨17179869192, 17179879832, 17179890320, 17179900656, 17179911160, 17179921496,
    17179932808, 17179943144, 17179953568, 17179964072, 17179974408⟩

private def terminalWithdrawalPost (status : UInt8) : SvmState :=
  match PercolatorVault.dispatch 17179869184 (terminalWithdrawalFixture status) with
  | .ok () t => t
  | .err _ t => t

private abbrev terminalInitial := terminalWithdrawalFixture STATUS_WINDDOWN

private abbrev TerminalPtr (p : Ptr) (sz : Nat) : Prop :=
  17179869192 ≤ p.toNat ∧ p.toNat + sz ≤ 0x500000000 ∧
    (p.toNat + sz ≤ 17179869576 ∨ 17179869584 ≤ p.toNat)

private abbrev TermFrame (w : SvmState) :=
  MemStackOr terminalInitial w (fun x => inSpan 17179869576 8 x)

private theorem terminal_outside_frame {p : Ptr} {sz : Nat} (hp : TerminalPtr p sz) :
    (STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + sz < 2 ^ 64) ∧
    (∀ x : Ptr, inSpanNat p sz x → ¬ inSpan 17179869576 8 x) := by
  have hl : STACK_MEM_HI.toNat ≤ 17179869192 := by decide
  refine ⟨⟨by omega, by omega⟩, fun x hx hw => ?_⟩
  obtain ⟨_, _, h | h⟩ := hp
  all_goals
    simp only [inSpanNat, inSpan] at hx hw
    change 17179869576 ≤ x.toNat ∧ x.toNat < 17179869576 + 8 at hw
    omega

private theorem t64 {w : SvmState} (f : TermFrame w) (p v : UInt64)
    (hp : TerminalPtr p 8 := by decide) (hv : terminalInitial.readU64 p = v := by decide +kernel) :
    w.readU64 p = v :=
  (CpiBufAuto.readU64_outside_writes f (terminal_outside_frame hp).1 (terminal_outside_frame hp).2).trans hv

private theorem t32 {w : SvmState} (f : TermFrame w) (p : Ptr) (v : UInt32)
    (hp : TerminalPtr p 4 := by decide) (hv : terminalInitial.readU32 p = v := by decide +kernel) :
    w.readU32 p = v :=
  (CpiBufAuto.readU32_outside_writes f (terminal_outside_frame hp).1 (terminal_outside_frame hp).2).trans hv

private theorem t8 {w : SvmState} (f : TermFrame w) (p : Ptr) (v : UInt8)
    (hp : TerminalPtr p 1 := by decide) (hv : terminalInitial.readU8 p = v := by decide +kernel) :
    w.readU8 p = v :=
  (CpiBufAuto.readU8_outside_writes f (terminal_outside_frame hp).1 (terminal_outside_frame hp).2).trans hv

private theorem tPk {w : SvmState} (f : TermFrame w) (p q : Ptr)
    (hp : TerminalPtr p 32 := by decide) (hq : TerminalPtr q 32 := by decide)
    (he : readPubkey terminalInitial p = readPubkey terminalInitial q := by decide +kernel) :
    readPubkey w p = readPubkey w q := by
  rw [CpiBufAuto.readPubkey_outside_writes f (terminal_outside_frame hp).1 (terminal_outside_frame hp).2,
    CpiBufAuto.readPubkey_outside_writes f (terminal_outside_frame hq).1 (terminal_outside_frame hq).2, he]

private theorem tPkEq {w : SvmState} (f : TermFrame w) (p q : Ptr)
    (hp : TerminalPtr p 32 := by decide) (hq : TerminalPtr q 32 := by decide)
    (he : readPubkey terminalInitial p = readPubkey terminalInitial q := by decide +kernel) :
    pubkeyEq p q w = .ok true w := by
  rw [(pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩, tPk f p q hp hq he, decide_eq_true rfl]

private theorem term_cursor {w : SvmState} (f : TermFrame w) (a len nxt : UInt64)
    (hp : TerminalPtr a 1 := by decide) (hl : TerminalPtr (a + ABI.accDataLenOffset) 8 := by decide)
    (hnd : terminalInitial.readU8 a = 255 := by decide +kernel)
    (hlen : terminalInitial.readU64 (a + ABI.accDataLenOffset) = len := by decide +kernel)
    (hnxt : a + ((len + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = nxt := by decide) :
    nextCursor a w = .ok nxt w := by
  have h1 := t8 f a 255 hp hnd
  have h2 := t64 f (a + ABI.accDataLenOffset) len hl hlen
  simp [AccountView.nextCursor, rawLoadU8, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind,
    SolanaM.pure, ABI.nonDupMarker, h1, h2, hnxt]

private theorem terminal_count {w : SvmState} (f : TermFrame w) :
    pvDepositMktCount 17179869280 17179921496 13 w = .ok 1 w := by
  have hk := tPkEq f 17179921504 17179869352
  have hd := t64 f 17179921576 976
  have hi := t64 f 17179921688 1
  simp [pvDepositMktCount, AccountView.keyPtr, AccountView.dataPtr, ABI.accKeyOffset,
    PvOff.vaultPortfolio, ABI.accDataOffset, ABI.accDataLenOffset, hk, hd, hi,
    PflOff.totalIm, PortfolioHeader.totalImOff, PflOff.size, AccountView.dataLen, loadU64, rawLoadU64,
    Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure]

private theorem terminal_clock_above {s t : SvmState} {r : UInt64 × UInt64}
    (room : MathSpecs.StackRoom s 41) (run : OracleAdapter.getClockSlotAndTs s = .ok r t) :
    t.stackSp = s.stackSp - 40 ∧
      ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x := by
  unfold OracleAdapter.getClockSlotAndTs at run
  svm_symexec run
  refine ⟨?_, fun x hx => hframe.mem x (by
    have hb := buf.toNat_lt
    have hxlt := x.toNat_lt
    unfold SymExec.WSpan
    omega)⟩
  subst hs₁
  unfold sysGetClock at hclock
  split at hclock
  · cases hclock
    exact hbuf
  · split at hclock
    · cases hclock
    · cases hclock
      exact hbuf

private theorem terminal_prefix {w : SvmState} (f : TermFrame w)
    (ctx : Ptr) (hc0 : w.readU64 (ctx + 0) = 17179984744) (hc16 : w.readU64 (ctx + 16) = 1) :
    pvCheckDepositSpotAligned 17179869280 17179921496 17179974408 ctx true w =
      (OracleAdapter.getClockSlotAndTs >>= fun r =>
        pvDepositPairsLoop 17179869280 17179995632 17179974408
          17179984744 17180007736 1 r.1 r.2 true) w := by
  have h0 := t64 f 17179921688 1
  have h3 := t8 f 17179995544 255
  have h4 := t64 f 17179995624 1856
  have h5 := t32 f 17179995632 1413829197
  have hk0 := tPkEq f 17179995552 17179921696
  have hk1 := tPkEq f 17179995584 17179869448
  have hn := term_cursor f 17179984744 464 17179995544
  have hs : pvSkipAccounts 17179984744 1 w = .ok 17179995544 w := by
    rw [pvSkipAccounts]
    simp only [show (1 : UInt64) > 0 by decide, ↓reduceDIte]
    rw [mbind_ok hn, pvSkipAccounts]
    rfl
  simp only [UInt64.add_zero] at hc0
  rw [pvCheckDepositSpotAligned]
  simp [hs, AccountView.nextCursor,
    PercolatorVault.requireNonDup, AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr,
    AccountView.dataLen, ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accDataOffset,
    ABI.accDataLenOffset, ABI.accStrideRoundAdd, ABI.align8Mask, ABI.nonDupMarker,
    PflOff.totalIm, PortfolioHeader.totalImOff, PflOff.matcherCtx, PortfolioHeader.matcherCtxOff,
    PvOff.allowedMatcherProg, OracleAmmMatcher.AmmOff.size, MAGIC_MRET,
    loadU64, rawLoadU64, loadU32, rawLoadU32, rawLoadU8,
    Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
    hc0, hc16, hk0, hk1, h0, h3, h4, h5]

private theorem terminal_pair {w : SvmState} (f : TermFrame w) (slot ts : UInt64) :
    pvDepositPairsLoop 17179869280 17179995632 17179974408
      17179984744 17180007736 1 slot ts true w = .ok () w := by
  have pair := terminal_pair_without_live_feed (vData := 17179869280) (ammData := 17179995632)
    (perc := 17179974408) (mkt := 17179984744) (slot := slot) (ts := ts)
    (t8 f 17179984744 255) (tPk f 17179984784 17179974416) (t64 f 17179984824 464)
    (t32 f 17179984832 MAGIC_MARKET) (tPk f 17179984848 17179869320)
    (Or.inl (t8 f 17179984836 STATUS_WINDDOWN)) 17180007736
  have market := term_cursor f 17179984744 464 17179995544
  have feed := term_cursor f 17180007736 133 17180018208
  rw [pvDepositPairsLoop]
  simp only [show (1 : UInt64) > 0 by decide, ↓reduceDIte]
  rw [mbind_ok pair, mbind_ok market, mbind_ok feed, pvDepositPairsLoop]
  rfl

/-- Concrete terminal account bytes construct the framed safety contract, with no feed parser premise. -/
theorem withdrawSafety_winddown_dead_feed :
    Percolator.Verify.TypedVaultWithdrawFull.WithdrawSafety terminalWithdrawalAccs [17179984744] 14
      terminalInitial := by
  refine ⟨fun _ f => terminal_count f, by decide, by decide, fun w f => ?_, ?_⟩
  · have hi := t64 f 17179921688 1
    change (if w.readU64 17179921688 == 0 then 3 else 1) = 1
    rw [hi]
    rfl
  · intro w ctx f _ hc0 _ hc16 room align
    change w.readU64 ctx = 17179984744 at hc0
    obtain ⟨t, run, step, frame⟩ :=
      Percolator.Verify.TypedReduceOnlyForwardPrefix.getClockSlotAndTs_exists w (room.mono (by decide)) align
    obtain ⟨sp, above⟩ := terminal_clock_above (room.mono (by decide)) run
    have room40 : 40 ≤ w.stackSp.toNat := by
      have hr := room.1
      omega
    have ps := (Percolator.Verify.TypedVaultWithdrawExists.clk_pl w _ t room40 run).1
    have ls : Percolator.Verify.TypedVaultWithdrawFull.LocalStackRun 40 w t := by
      refine ⟨frame, ps, step, above, fun ha => ?_⟩
      rw [sp, u64_sub_toNat_noWrap (a := w.stackSp) (b := 40) room40]
      change (w.stackSp.toNat - 40) % 8 = 0
      omega
    have ft := f.trans_same (frame.weaken fun _ h => False.elim h)
    refine ⟨t, ?_, ls.mono (by decide)⟩
    change pvCheckDepositSpotAligned 17179869280 17179921496 17179974408 ctx true w = .ok () t
    rw [terminal_prefix f ctx (by simpa only [UInt64.add_zero] using hc0) hc16, mbind_ok run]
    exact terminal_pair ft _ _

private def terminalLedgerCheck (t : SvmState) : Bool :=
  t.readU64 17179869432 == 1000 && t.readU64 17179869576 == 0 &&
  t.readU64 17179879992 == 1 && t.readU64 17179900808 == 1 &&
  t.readU64 17179953720 == 999 && t.readU64 17179921688 == 1 &&
  t.readU64 17179921672 == 1001 && t.readU64 17179921600 == 0

private def terminalExecutionCheck (status : UInt8) : Bool :=
  WitnessAuto.stepOkPred (PercolatorVault.dispatch 17179869184 (terminalWithdrawalFixture status))
    fun _ t => terminalLedgerCheck t

private theorem terminal_winddown_ok : terminalExecutionCheck STATUS_WINDDOWN = true := by
  decide +kernel

private theorem terminal_resolved_ok : terminalExecutionCheck STATUS_RESOLVED = true := by
  decide +kernel

private theorem terminal_checked (status : UInt8)
    (terminal : status = STATUS_WINDDOWN ∨ status = STATUS_RESOLVED) :
    PercolatorVault.dispatch 17179869184 (terminalWithdrawalFixture status) =
      .ok () (terminalWithdrawalPost status) ∧ terminalLedgerCheck (terminalWithdrawalPost status) = true := by
  have h : terminalExecutionCheck status = true := by
    rcases terminal with rfl | rfl
    · exact terminal_winddown_ok
    · exact terminal_resolved_ok
  obtain ⟨_, u, hd, hl⟩ := WitnessAuto.of_stepOkPred h
  have eq : terminalWithdrawalPost status = u := by
    unfold terminalWithdrawalPost
    rw [hd]
  exact ⟨eq ▸ hd, eq ▸ hl⟩

private theorem terminal_ledger (status : UInt8)
    (terminal : status = STATUS_WINDDOWN ∨ status = STATUS_RESOLVED) :
    let t := terminalWithdrawalPost status
    t.readU64 17179869432 = 1000 ∧ t.readU64 17179869576 = 0 ∧
    t.readU64 17179879992 = 1 ∧ t.readU64 17179900808 = 1 ∧
    t.readU64 17179953720 = 999 ∧ t.readU64 17179921688 = 1 ∧
    t.readU64 17179921672 = 1001 ∧ t.readU64 17179921600 = 0 := by
  simpa only [terminalLedgerCheck, Bool.and_eq_true, beq_iff_eq, and_assoc] using
    (terminal_checked status terminal).2

private theorem parse_result_eq {input : Ptr} {s : SvmState} {n vault ixPtr ixLen prog : UInt64}
    (good : WitnessAuto.stepOkPred (Input.parseIxOnly input s) (fun v _ =>
      decide (v.1 = n ∧ v.2.1 = vault ∧ v.2.2.1.ptr = ixPtr ∧ v.2.2.1.len = ixLen ∧ v.2.2.2 = prog)) = true) :
    Input.parseIxOnly input s = .ok (n, vault, ⟨ixPtr, ixLen⟩, prog) s := by
  obtain ⟨⟨n', vault', ⟨ptr, len⟩, prog'⟩, t, hp, he⟩ := WitnessAuto.of_stepOkPred good
  have kept := (parseIxOnly_ok_elim input s t _ hp).1
  subst t
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := of_decide_eq_true he
  exact hp

private theorem terminal_handler_run (status : UInt8)
    (terminal : status = STATUS_WINDDOWN ∨ status = STATUS_RESOLVED) :
    handleWithdrawVault 17179869184 (terminalWithdrawalFixture status) =
      .ok () (terminalWithdrawalPost status) := by
  apply dispatch_op3_is_handleWithdrawVault (n := 14) (vault := 17179869192)
    (ix := ⟨17180018216, 9⟩) (progId := 17180018225)
  · apply parse_result_eq
    rcases terminal with rfl | rfl
    all_goals decide +kernel
  · rcases terminal with rfl | rfl
    all_goals decide +kernel
  · exact (terminal_checked status terminal).1

/-- Post-state accounting of the wind-down withdrawal for arbitrary pre/post states `s`, `t`.
Stating it over variables keeps the kernel from re-reducing the closed fixture and dispatch
terms while checking the arithmetic. -/
private theorem winddown_post_full (s t : SvmState)
    (hts : t.readU64 17179869432 = 1000) (htp : t.readU64 17179869576 = 0)
    (htr : t.readU64 17179879992 = 1) (htd : t.readU64 17179900808 = 1)
    (htv : t.readU64 17179953720 = 999) (hti : t.readU64 17179921688 = 1)
    (htc : t.readU64 17179921672 = 1001) (htl : t.readU64 17179921600 = 0)
    (hpay : Percolator.Verify.TypedVaultWithdrawFull.payoutOfFull terminalWithdrawalAccs
      ⟨17180018216, 9⟩ s = 1)
    (hb : s.readU64 17180018217 = 1) (hs : s.readU64 17179869432 = 1001)
    (hp : s.readU64 17179869576 = 0) (hr : s.readU64 17179879992 = 2)
    (hq : s.readU64 17179880008 = 0) (hd : s.readU64 17179900808 = 0)
    (hv : s.readU64 17179953720 = 1000) :
    Percolator.Verify.TypedVaultWithdrawFull.WithdrawPostFull terminalWithdrawalAccs ⟨17180018216, 9⟩
      s t (fun _ => True) := by
  refine ⟨fun _ hp => False.elim (hp (Or.inr trivial)), ?_⟩
  unfold Percolator.Verify.TypedVaultWithdrawFull.RecQueueFacts
    Percolator.Verify.TypedVaultWithdrawExists.RecFactsV
    Percolator.Verify.TypedVaultWithdrawCpi.GateWords
    Percolator.Verify.TypedVaultWithdrawFull.FiveImGateWords
  rw [hpay]
  simp only [terminalWithdrawalAccs, AccountView.dataPtr, splBalance, SPL_TOKEN_AMOUNT_OFF,
    PvOff.totalShares, PvOff.totalPendingShares, PvRecOff.shares, PvRecOff.pendingWithdrawShares,
    PvRecOff.magic, PvRecOff.withdrawRequestSlot, PvRecOff.withdrawUnlockSlot, PvRecOff.exitCapPayout,
    PflOff.totalIm, PflOff.capital, PflOff.totalLockedMm,
    PortfolioHeader.totalImOff, PortfolioHeader.capitalOff, PortfolioHeader.totalLockedMmOff,
    ABI.accLamportsOffset, ABI.accDataOffset, UInt64.reduceAdd]
  simp [hb, hs, hp, hr, hq, hd, hv, hts, htp, htr, htd, htv, hti, htc, htl]

/-- Concrete open wind-down execution includes framed safety and exact positive settlement accounting. -/
theorem handleWithdrawVault_winddown_without_live_feed_exists :
    ∃ t, Percolator.Verify.TypedVaultWithdrawFull.WithdrawSafety terminalWithdrawalAccs [17179984744] 14
        (terminalWithdrawalFixture STATUS_WINDDOWN) ∧
      handleWithdrawVault 17179869184 (terminalWithdrawalFixture STATUS_WINDDOWN) = .ok () t ∧
      Percolator.Verify.TypedVaultWithdrawFull.WithdrawPostFull terminalWithdrawalAccs ⟨17180018216, 9⟩
        (terminalWithdrawalFixture STATUS_WINDDOWN) t (fun _ => True) ∧
      (Percolator.Verify.TypedVaultWithdrawFull.payoutOfFull terminalWithdrawalAccs ⟨17180018216, 9⟩
        (terminalWithdrawalFixture STATUS_WINDDOWN)).toNat = 1 := by
  obtain ⟨hts, htp, htr, htd, htv, hti, htc, htl⟩ := terminal_ledger STATUS_WINDDOWN (Or.inl rfl)
  have hpay : Percolator.Verify.TypedVaultWithdrawFull.payoutOfFull terminalWithdrawalAccs
      ⟨17180018216, 9⟩ (terminalWithdrawalFixture STATUS_WINDDOWN) = 1 := by decide +kernel
  have hi : (let s := terminalWithdrawalFixture STATUS_WINDDOWN
      s.readU64 17180018217 = 1 ∧ s.readU64 17179869432 = 1001 ∧ s.readU64 17179869576 = 0 ∧
      s.readU64 17179879992 = 2 ∧ s.readU64 17179880008 = 0 ∧
      s.readU64 17179900808 = 0 ∧ s.readU64 17179953720 = 1000) := by decide +kernel
  obtain ⟨hb, hs, hp, hr, hq, hd, hv⟩ := hi
  exact ⟨terminalWithdrawalPost STATUS_WINDDOWN, withdrawSafety_winddown_dead_feed,
    terminal_handler_run _ (Or.inl rfl),
    winddown_post_full _ _ hts htp htr htd htv hti htc htl hpay hb hs hp hr hq hd hv,
    congrArg UInt64.toNat hpay⟩

private theorem terminal_spl_deltas {status : UInt8}
    (ht : status = STATUS_WINDDOWN ∨ status = STATUS_RESOLVED) :
    let s := terminalWithdrawalFixture status
    let t := terminalWithdrawalPost status
    t.readU64 17179900808 = s.readU64 17179900808 + 1 ∧
    t.readU64 17179953720 + 1 = s.readU64 17179953720 := by
  obtain ⟨_, _, _, htd, htv, _, _, _⟩ := terminal_ledger status ht
  have hs : (terminalWithdrawalFixture status).readU64 17179900808 = 0 ∧
      (terminalWithdrawalFixture status).readU64 17179953720 = 1000 := by
    rcases ht with rfl | rfl
    all_goals decide +kernel
  refine ⟨?_, ?_⟩
  · rw [htd, hs.1]
    decide
  · rw [htv, hs.2]
    decide

/-- A dead oracle does not prevent a positive payment through the complete opcode-3 dispatcher. -/
theorem winddown_zero_feed_withdrawal_witness :
    let s := terminalWithdrawalFixture STATUS_WINDDOWN
    let t := terminalWithdrawalPost STATUS_WINDDOWN
    s.readU64 (17179921584 + PflOff.totalIm) = 1 ∧
    s.readU8 17180007824 = 0 ∧ s.readU64 17180007824 = 0 ∧
    handleWithdrawVault 17179869184 s = .ok () t ∧
    PercolatorVault.dispatch 17179869184 s = .ok () t ∧
    t.readU64 (17179869280 + PvOff.totalShares) = 1000 ∧
    t.readU64 17179900808 = s.readU64 17179900808 + 1 ∧
    t.readU64 17179953720 + 1 = s.readU64 17179953720 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    terminal_handler_run _ (Or.inl rfl), (terminal_checked _ (Or.inl rfl)).1,
    (terminal_ledger STATUS_WINDDOWN (Or.inl rfl)).1,
    (terminal_spl_deltas (Or.inl rfl)).1, (terminal_spl_deltas (Or.inl rfl)).2⟩

/-- The same complete withdrawal path also works after resolution, with zeroed oracle data. -/
theorem resolved_zero_feed_withdrawal_witness :
    let s := terminalWithdrawalFixture STATUS_RESOLVED
    let t := terminalWithdrawalPost STATUS_RESOLVED
    handleWithdrawVault 17179869184 s = .ok () t ∧
    PercolatorVault.dispatch 17179869184 s = .ok () t ∧
    t.readU64 17179900808 = s.readU64 17179900808 + 1 ∧
    t.readU64 17179953720 + 1 = s.readU64 17179953720 :=
  ⟨terminal_handler_run _ (Or.inr rfl), (terminal_checked _ (Or.inr rfl)).1,
    (terminal_spl_deltas (Or.inr rfl)).1, (terminal_spl_deltas (Or.inr rfl)).2⟩

/-- End-to-end exit availability with open inventory, a dead oracle, and a positive SPL payment. -/
theorem vault_stalled_oracle_winddown_exit_exists :
    ∃ s t : SvmState,
      s.readU64 (17179921584 + PflOff.totalIm) > 0 ∧
      s.readU8 (17179984832 + MktOff.status) = STATUS_WINDDOWN ∧
      s.readU64 17180007824 = 0 ∧
      PercolatorVault.dispatch 17179869184 s = .ok () t ∧
      (t.readU64 17179900808).toNat = (s.readU64 17179900808).toNat + 1 ∧
      (t.readU64 17179953720).toNat + 1 = (s.readU64 17179953720).toNat :=
  ⟨terminalWithdrawalFixture STATUS_WINDDOWN, terminalWithdrawalPost STATUS_WINDDOWN,
    by decide +kernel, by decide +kernel, by decide +kernel, (terminal_checked _ (Or.inl rfl)).1,
    by
      rw [(terminal_ledger _ (Or.inl rfl)).2.2.2.1]
      decide +kernel,
    by
      rw [(terminal_ledger _ (Or.inl rfl)).2.2.2.2.1]
      decide +kernel⟩

/-- NAV cannot change the open flag or the context's market start/count when they lie above its scratch. -/
theorem nav_preserves_open_inventory_and_market_list
    {vData ctx slot : Ptr} {pfl perc : AccountView} {s t : SvmState} {cap nav : UInt64}
    (room : 192 ≤ s.stackSp.toNat)
    (hp : s.stackSp.toNat ≤ (pfl.dataPtr + PflOff.totalIm).toNat)
    (hpEnd : (pfl.dataPtr + PflOff.totalIm).toNat + 8 ≤ 2 ^ 64)
    (hc : ∀ off ∈ [0, 8, 16], s.stackSp.toNat ≤ (ctx + off).toNat ∧ (ctx + off).toNat + 8 ≤ 2 ^ 64)
    (h : loadFreshPvNav vData pfl perc ctx slot 0 s = .ok (cap, nav) t) :
    t.readU64 (pfl.dataPtr + PflOff.totalIm) = s.readU64 (pfl.dataPtr + PflOff.totalIm) ∧
    ∀ off ∈ [0, 8, 16], t.readU64 (ctx + off) = s.readU64 (ctx + off) := by
  have hf := (nav_frame room h).1
  refine ⟨hf.readU64_preserved hp hpEnd (fun _ _ h => h), ?_⟩
  intro off ho
  exact hf.readU64_preserved (hc off ho).1 (hc off ho).2 (fun _ _ h => h)

/-- Any successful opcode-3 dispatch passes the same status-aware, authenticated spot guard. -/
theorem dispatch_open_requires_spot_aligned {input : Ptr} {s t : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (ho : s.readU8 (ix.ptr + 0) = 3)
    (h : PercolatorVault.dispatch input s = .ok () t)
    (room : 2000 ≤ s.stackSp.toNat) :
    type_of% (handleWithdrawVault_open_requires_spot_aligned
      (dispatch_op3_is_handleWithdrawVault hp ho h) room) :=
  handleWithdrawVault_open_requires_spot_aligned (dispatch_op3_is_handleWithdrawVault hp ho h) room

/-- Error 509 propagates unchanged through any remainder of the compiled execution. -/
theorem spot_diverged_propagates {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {s t : SvmState}
    (h : m s = .err VErr.spotDiverged t) : (m >>= k) s = .err VErr.spotDiverged t := by
  change SolanaM.bind m k s = _
  unfold SolanaM.bind
  rw [h]

/-- A divergent head pair rejects the entire market walk, including any later terminal markets. -/
theorem diverged_pair_rejects_market_walk
    {vData ammData : Ptr} {perc mkt feed : AccountView} {slot ts rem price : UInt64} {s u : SvmState}
    (positive : rem > 0)
    (ready : pairQuote vData ammData perc mkt feed slot ts true s = .ok (some price) u)
    (diverged : u.readU64 (mkt.dataPtr + MktOff.markPrice) ≠ price) :
    pvDepositPairsLoop vData ammData perc mkt feed rem slot ts true s = .err VErr.spotDiverged u := by
  rw [pvDepositPairsLoop]
  simp only [positive, ↓reduceDIte]
  exact spot_diverged_propagates (pvDepositPairAligned_diverged_active_leg_rejects ready diverged)

/-- Executable withdrawal prefix through NAV, carrying the unchanged payout continuation. -/
def withdrawSpotFront (input : Ptr) : SolanaM (Ptr × AccountView × AccountView × Ptr × SolanaM Unit) := do
  let (n, vault, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 9) Err.invalidInstructionData
  let receipt      ← AccountView.nextCursor vault
  let owner        ← AccountView.nextCursor receipt
  let destTok      ← AccountView.nextCursor owner
  let dex          ← AccountView.nextCursor destTok
  let vaultPfl     ← AccountView.nextCursor dex
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let mint         ← AccountView.nextCursor vaultAuthPda
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let percProg     ← AccountView.nextCursor tokProg

  PercolatorVault.requireNonDup vault
  PercolatorVault.requireNonDup receipt
  PercolatorVault.requireNonDup owner
  PercolatorVault.requireNonDup destTok
  PercolatorVault.requireNonDup dex
  PercolatorVault.requireNonDup vaultPfl
  PercolatorVault.requireNonDup vaultAuthPda
  PercolatorVault.requireNonDup mint
  PercolatorVault.requireNonDup dexVault
  PercolatorVault.requireNonDup tokProg
  PercolatorVault.requireNonDup percProg
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr receipt) (AccountView.keyPtr owner))) PErr.aliasedAccounts
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (vData + PvOff.dex))      PErr.dexMismatch
  checkSplTokenProg tokProg

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
  SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

  let curSlot ← PercolatorVault.getClockSlot
  let unlockSlot ← checkedAdd64 (← loadU64 rData PvRecOff.lastDepositSlot) (← loadU64 vData PvOff.lockupSlots)
  SolanaM.require (curSlot >= unlockSlot) VErr.lockupActive
  -- Issue #52 #1 (F12a): with an open position (`totalIm > 0`), forbid same-slot deposit -> withdraw NAV arbitrage.
  let preIm ← loadU64 (AccountView.dataPtr vaultPfl) PflOff.totalIm
  SolanaM.require (preIm == 0 || curSlot > (← loadU64 rData PvRecOff.lastDepositSlot)) VErr.lockupActive

  let earlyBurn ← loadU64 ix.ptr 1
  let earlyPend ← loadU64 rData PvRecOff.pendingWithdrawShares
  let pendDec := if earlyBurn >= earlyPend then earlyPend else earlyBurn
  let curPend ← loadU64 vData PvOff.totalPendingShares
  let newPend ← checkedSub64 curPend pendDec
  storeU64 vData PvOff.totalPendingShares newPend

  let nMkts ← pvDepositMktCount vData vaultPfl (n - 1)
  let mktStart ← if n > 11 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let loadedCount ← loadU64 mCtx 16
  SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
  let nMkts := if preIm == 0 then n - 11 else loadedCount
  SolanaM.require (n >= 11 + nMkts) Err.notEnoughAccountKeys
  let (cap, _) ← loadFreshPvNav vData vaultPfl percProg mCtx curSlot
  return (vData, vaultPfl, percProg, mCtx, do
    let burnSh ← loadU64 ix.ptr 1
    let curSh  ← loadU64 rData PvRecOff.shares
    let totSh  ← loadU64 vData PvOff.totalShares
    SolanaM.require (burnSh > 0 && burnSh <= curSh && curSh <= totSh &&
                     totSh - burnSh >= DEAD_PV_SHARES) PErr.insufficientFunds

    let livePayout ← if cap == 0 then pure 0 else Math.mulDiv64 burnSh cap totSh
    -- Pre-set queued-withdrawal cooldown (`withdrawDelaySlots > 0`):
    -- requires a matured `RequestWithdrawVault`, caps payout at snapshot.
    let delay ← loadU64 vData PvOff.withdrawDelaySlots
    let payout ← pvQueuedPayout rData delay burnSh livePayout curSlot
    accruePvReceipt rData curSlot

    -- Checks-Effects-Interactions: burn shares & auto-close empty receipt BEFORE CPI!
    storeU64 vData PvOff.totalShares (totSh - burnSh)
    pvApplyWithdrawReceipt receipt owner (curSh - burnSh) burnSh

    if payout > 0 then
      let accs7 ← stackAlloc 56
      storeU64 accs7 0  dex
      storeU64 accs7 8  vaultPfl
      storeU64 accs7 16 vaultAuthPda
      storeU64 accs7 24 destTok
      storeU64 accs7 32 mint
      storeU64 accs7 40 dexVault
      storeU64 accs7 48 tokProg
      let bump ← loadU8 vData PvOff.pdaBump
      cpiVaultTransfer7 percProg accs7 IxOp.withdrawCollateral payout (AccountView.keyPtr vault) bump 1 mktStart nMkts

    pvRequireExitGate (AccountView.dataPtr vaultPfl) payout
)

private theorem bind_if {α β : Type} (c : Prop) [Decidable c]
    (m n : SolanaM α) (k : α → SolanaM β) :
    ((if c then m else n) >>= k) = (if c then m >>= k else n >>= k) := by
  split
  all_goals rfl

private theorem withdraw_front_factor (input : Ptr) : handleWithdrawVault input = (do
    let (vData, pfl, perc, ctx, tail) ← withdrawSpotFront input
    pvCheckDepositSpotAligned vData pfl perc ctx true
    tail) := by
  unfold handleWithdrawVault withdrawSpotFront
  simp only [bind_assoc, pure_bind, bind_if]

/-- Guard authentication and clock prefix, returning the market walk to be executed. -/
def spotCheckFront (vData : Ptr) (pfl perc : AccountView) (ctx : Ptr) : SolanaM (SolanaM Unit) := do
  if (← loadU64 (AccountView.dataPtr pfl) PflOff.totalIm) != 0 then
    let fData := AccountView.dataPtr pfl
    let mktStart ← loadU64 ctx 0
    let nMkts ← loadU64 ctx 16
    let amctx ← pvSkipAccounts mktStart nMkts
    PercolatorVault.requireNonDup amctx
    SolanaM.require (← pubkeyEq (AccountView.keyPtr amctx) (fData + PflOff.matcherCtx)) VErr.matcherNotAllowed
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr amctx) (vData + PvOff.allowedMatcherProg))
      VErr.matcherNotAllowed
    SolanaM.require ((← AccountView.dataLen amctx) == OracleAmmMatcher.AmmOff.size) VErr.matcherNotAllowed
    let ammData := AccountView.dataPtr amctx
    SolanaM.require ((← loadU32 ammData 0) == MAGIC_MRET) VErr.matcherNotAllowed
    let feedStart ← AccountView.nextCursor amctx
    let (curSlot, curTs) ← OracleAdapter.getClockSlotAndTs
    return pvDepositPairsLoop vData ammData perc mktStart feedStart nMkts curSlot curTs true
  else
    return pure ()

private theorem check_front_factor (vData : Ptr) (pfl perc : AccountView) (ctx : Ptr) :
    pvCheckDepositSpotAligned vData pfl perc ctx true = (do
      let walk ← spotCheckFront vData pfl perc ctx
      walk) := by
  unfold pvCheckDepositSpotAligned spotCheckFront
  simp only [bind_assoc, pure_bind, bind_if]

/-- A reached guard error is an error of the entire compiled withdrawal, before any payout continuation. -/
theorem withdraw_guard_error {input vData ctx : Ptr} {pfl perc : AccountView}
    {tail : SolanaM Unit} {s navOut t : SvmState}
    (front : withdrawSpotFront input s = .ok (vData, pfl, perc, ctx, tail) navOut)
    (bad : pvCheckDepositSpotAligned vData pfl perc ctx true navOut = .err VErr.spotDiverged t) :
    handleWithdrawVault input s = .err VErr.spotDiverged t := by
  rw [withdraw_front_factor, mbind_ok front]
  exact spot_diverged_propagates bad

/-- Authenticated divergent market anywhere after the guard prefix rejects the guard with 509. -/
theorem check_guard_error {vData ctx : Ptr} {pfl perc : AccountView} {walk : SolanaM Unit}
    {s u t : SvmState}
    (front : spotCheckFront vData pfl perc ctx s = .ok walk u)
    (bad : walk u = .err VErr.spotDiverged t) :
    pvCheckDepositSpotAligned vData pfl perc ctx true s = .err VErr.spotDiverged t := by
  rw [check_front_factor, mbind_ok front]
  exact bad

/-- A valid execution prefix ending at any divergent active pair in the finite market walk. -/
inductive DivergentWalk (vData ammData : Ptr) (perc : AccountView) (slot ts : UInt64) :
    Ptr → Ptr → UInt64 → SvmState → SvmState → Prop
  | here {mc fc rem : UInt64} {s u : SvmState} {price : UInt64}
      (positive : rem > 0)
      (ready : pairQuote vData ammData perc mc fc slot ts true s = .ok (some price) u)
      (diverged : u.readU64 (dataPtr mc + MktOff.markPrice) ≠ price) :
      DivergentWalk vData ammData perc slot ts mc fc rem s u
  | next {mc fc mn fn rem : UInt64} {s s1 s2 s3 u : SvmState}
      (positive : rem > 0)
      (pair : pvDepositPairAligned vData ammData perc mc fc slot ts true s = .ok () s1)
      (market : nextCursor mc s1 = .ok mn s2)
      (feed : nextCursor fc s2 = .ok fn s3)
      (rest : DivergentWalk vData ammData perc slot ts mn fn (rem - 1) s3 u) :
      DivergentWalk vData ammData perc slot ts mc fc rem s u

theorem divergent_walk_error {vData ammData : Ptr} {perc : AccountView} {slot ts mc fc rem : UInt64}
    {s u : SvmState} (bad : DivergentWalk vData ammData perc slot ts mc fc rem s u) :
    pvDepositPairsLoop vData ammData perc mc fc rem slot ts true s = .err VErr.spotDiverged u := by
  induction bad with
  | here hp ready hd => exact diverged_pair_rejects_market_walk hp ready hd
  | next hp pair hm hf _ ih =>
    rw [pvDepositPairsLoop]
    simp only [hp, ↓reduceDIte]
    rw [mbind_ok pair, mbind_ok hm, mbind_ok hf]
    exact ih

/-- Full-handler rejection, at every delay and at every trailing market index.
    The executable prefixes record the account parsing, NAV, matcher authentication and clock checks.
    The divergence certificate records valid feed authentication/confidence up to the failing comparison. -/
theorem handleWithdrawVault_diverged_active_leg_rejects
    {input vData ctx ammData mc fc rem slot ts : UInt64} {pfl perc : AccountView}
    {tail : SolanaM Unit} {s navOut pairStart failed : SvmState}
    (front : withdrawSpotFront input s = .ok (vData, pfl, perc, ctx, tail) navOut)
    (guardFront : spotCheckFront vData pfl perc ctx navOut =
      .ok (pvDepositPairsLoop vData ammData perc mc fc rem slot ts true) pairStart)
    (bad : DivergentWalk vData ammData perc slot ts mc fc rem pairStart failed) :
    handleWithdrawVault input s = .err VErr.spotDiverged failed :=
  withdraw_guard_error front (check_guard_error guardFront (divergent_walk_error bad))

/-- Opcode 3 propagates this complete-handler rejection unchanged. -/
theorem dispatch_diverged_active_leg_rejects {input : Ptr} {s failed : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (ho : s.readU8 (ix.ptr + 0) = 3)
    (hi : ix.len ≥ 1)
    (bad : handleWithdrawVault input s = .err VErr.spotDiverged failed) :
    PercolatorVault.dispatch input s = .err VErr.spotDiverged failed := by
  rw [dispatch_op3_eq hp ho hi]
  exact bad

/-- The queue can only reduce the live floor payout. No timer or snapshot assumption is needed. -/
theorem queued_payout_le_live {rData delay burn live slot payout : UInt64} {s t : SvmState}
    (h : pvQueuedPayout rData delay burn live slot s = .ok payout t) : payout ≤ live := by
  unfold pvQueuedPayout at h
  split at h
  · unfold pvExitCapLimit at h
    svm_symexec h 6
    obtain ⟨limit, u, hLimit, h⟩ := step_bind h
    obtain ⟨he, _⟩ := (pure_ok_iff ..).mp h
    split at he
    · exact he ▸ UInt64.le_refl _
    · exact he ▸ UInt64.le_of_lt (UInt64.not_le.mp ‹_›)
  · obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
    exact UInt64.le_refl _

/-- Bound for an actual compiled live-price/queue execution, including zero capital and dust burns. -/
theorem compiled_pricing_le_spot_equity
    {cap burn total live delay payout rData slot : UInt64} {sA sB : SvmState}
    (ht : 0 < total.toNat) (hb : burn.toNat ≤ total.toNat)
    (hzero : cap = 0 → live = 0)
    (hprice : cap ≠ 0 → live.toNat = burn.toNat * cap.toNat / total.toNat)
    (queue : pvQueuedPayout rData delay burn live slot sA = .ok payout sB)
    (legs : List SpotLeg) (ha : ∀ l ∈ legs, l.aligned) :
    let equity := spotEquity cap.toNat legs
    equity = cap.toNat ∧ payout.toNat * total.toNat ≤ burn.toNat * equity ∧
    (total.toNat - burn.toNat) * equity ≤ total.toNat * (equity - payout.toNat) := by
  dsimp only
  rw [spot_equity_eq_mark_nav _ _ ha]
  have hq := UInt64.le_iff_toNat_le.mp (queued_payout_le_live queue)
  have hl : payout.toNat ≤ burn.toNat * cap.toNat / total.toNat := by
    by_cases hz : cap = 0
    · have hzLive : live.toNat = 0 := by rw [hzero hz, UInt64.toNat_zero]
      rw [hzLive] at hq
      exact Nat.le_trans hq (Nat.zero_le _)
    · rw [hprice hz] at hq
      exact hq
  exact ⟨rfl, withdrawal_pool_bounds _ _ _ _ ht hb hl⟩


/-- Every trailing index is covered by the walk, with the exact visited account cursors and states. -/
def PairAt (vData ammData : Ptr) (perc : AccountView) (slot ts : UInt64) :
    Nat → Ptr → Ptr → SvmState → Ptr → Ptr → SvmState → Prop
  | 0, mc, fc, s, m, f, u => m = mc ∧ f = fc ∧ u = s
  | j + 1, mc, fc, s, m, f, u => ∃ mn fn s1 s2 s3,
    pvDepositPairAligned vData ammData perc mc fc slot ts true s = .ok () s1 ∧
    nextCursor mc s1 = .ok mn s2 ∧ nextCursor fc s2 = .ok fn s3 ∧
    PairAt vData ammData perc slot ts j mn fn s3 m f u

theorem every_trailing_market_spot_aligned
    {vData ammData : Ptr} {perc : AccountView} {slot ts mc fc : UInt64} {s : SvmState} {k : Nat}
    (hs : PairsSpotSpec vData ammData perc slot ts k mc fc s) :
    ∀ j, j < k → ∃ m f u post, PairAt vData ammData perc slot ts j mc fc s m f u ∧
      pvDepositPairAligned vData ammData perc m f slot ts true u = .ok () post ∧
      PairSpotSpec ammData m f slot ts u := by
  induction k generalizing mc fc s with
  | zero => intro j hj
            omega
  | succ k ih =>
    intro j hj
    obtain ⟨mn, fn, s1, s2, s3, hp, pair, hm, hf, rest⟩ := hs
    cases j with
    | zero => exact ⟨mc, fc, s, s1, ⟨rfl, rfl, rfl⟩, pair, hp⟩
    | succ j =>
      obtain ⟨m, f, u, post, path, pairRun, good⟩ := ih rest j (by omega)
      exact ⟨m, f, u, post, ⟨mn, fn, s1, s2, s3, pair, hm, hf, path⟩, pairRun, good⟩

/-- The authenticated feed equality from the compiled check makes every adverse spot adjustment zero.
    Quantity and side are arbitrary, including partially ADL-adjusted exposure. -/
theorem active_pair_spot_equity_eq_nav {ammData : Ptr} {mkt feed : AccountView}
    {slot ts : UInt64} {s : SvmState}
    (hs : ActiveSpotSpec ammData mkt feed slot ts s) (credited quantity : Nat) (long : Bool) :
    ∃ (mSlot maxC price conf : UInt64) (s1 s2 s3 : SvmState),
      OracleAdapter.parseOracleFeed feed (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedAccount)
        (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedOwner)
        (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedId)
        (s1.readU8 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedType))
        (s1.readU8 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.flags) &&& 1 != 0) false
        (s1.readU64 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.maxFeedAge)) slot ts s1 =
          .ok (price, conf) s2 ∧
      Math.mulDiv64 price (s1.readU64 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.maxConfBps))
        BPS_DEN s2 = .ok maxC s3 ∧ conf ≤ maxC ∧
      s3.readU64 (mkt.dataPtr + MktOff.markPrice) = price ∧
      spotEquity credited [⟨STATUS_ACTIVE, (s3.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat,
        price.toNat, quantity, long⟩] = credited := by
  obtain ⟨mSlot, maxC, price, conf, s1, s2, s3, _, _, _, parse, mul, hc, he⟩ := hs
  refine ⟨mSlot, maxC, price, conf, s1, s2, s3, parse, mul, hc, he, ?_⟩
  apply spot_equity_eq_mark_nav
  intro l hl
  simp only [List.mem_singleton] at hl
  subst l
  exact Or.inr (Or.inr ⟨rfl, congrArg UInt64.toNat he⟩)

/-- Flat-vault account geometry yields the complete framed safety contract without any feed premise. -/
theorem flat_withdraw_safety
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {mkts : List AccountView}
    {n : UInt64} {s : SvmState}
    (count : ∀ w, MemStackOr s w (fun x => inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8 x) →
      pvDepositMktCount a.vault.dataPtr a.vaultPfl (n - 1) w = .ok (UInt64.ofNat mkts.length) w)
    (flat : ∀ w, MemStackOr s w (fun x => inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8 x) →
      w.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) = 0)
    (shape : (n > 11) = (UInt64.ofNat mkts.length > 0))
    (bounds : n >= 11 + UInt64.ofNat mkts.length)
    (legacy : n - 11 = UInt64.ofNat mkts.length) :
    Percolator.Verify.TypedVaultWithdrawFull.WithdrawSafety a mkts n s := by
  refine ⟨count, shape, bounds, ?_, ?_⟩
  · intro w hw
    simp only [flat w hw, beq_self_eq_true, ↓reduceIte, legacy]
  · intro w ctx hw _ _ _ _ _ _
    exact ⟨w, flat_spot_check (flat w hw), Percolator.Verify.TypedVaultWithdrawFull.LocalStackRun.refl w 256⟩

/-- The full constructor also covers flat `11+k` layouts with `flat_withdraw_safety` and no feed accounts. -/
theorem handleWithdrawVault_flat_trailing_exists :
    type_of% @Percolator.Verify.TypedVaultWithdrawFull.handleWithdrawVault_full_exists :=
  @Percolator.Verify.TypedVaultWithdrawFull.handleWithdrawVault_full_exists

/-- Terminal-market liveness includes a null feed and an aliased market-as-feed account. -/
theorem terminal_null_and_aliased_feed_witness :
    (SolanaM.runEntry (pvDepositPairAligned 17179869280 17179995208
      17179973984 17179984320 0 1 0 true)
      (withdrawalFixture STATUS_WINDDOWN 900000 true)).1 = 0 ∧
    (SolanaM.runEntry (pvDepositPairAligned 17179869280 17179995208
      17179973984 17179984320 17179984320 1 0 true)
      (withdrawalFixture STATUS_RESOLVED 900000 true)).1 = 0 := by
  decide +kernel

/-- With account memory above scratch, the equality holds in the input account snapshot itself. -/
def ActiveSpotInputSpec (ammData : Ptr) (mkt feed : AccountView) (curSlot curTs : UInt64) (s : SvmState) : Prop :=
  ActiveSpotCore ammData mkt feed curSlot curTs s fun feedP _ => s.readU64 (mkt.dataPtr + MktOff.markPrice) = feedP

theorem active_pair_input_mark_equals_live_feed
    {ammData : Ptr} {mkt feed : AccountView} {slot ts : UInt64} {s : SvmState}
    (room : 8 ≤ s.stackSp.toNat)
    (above : s.stackSp.toNat ≤ (mkt.dataPtr + MktOff.markPrice).toNat)
    (finish : (mkt.dataPtr + MktOff.markPrice).toNat + 8 ≤ 2 ^ 64)
    (hs : ActiveSpotSpec ammData mkt feed slot ts s) :
    ActiveSpotInputSpec ammData mkt feed slot ts s := by
  obtain ⟨mSlot, maxC, price, conf, s1, s2, s3, find, allowed, kind, parse, mul, hc, he⟩ := hs
  have e1 : s1 = s :=
    Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop _ _ _ _ _ _ _ find
  subst s1
  have e2 : s2 = s := SvmPeel.PureOp.pureM (m := _) _ _ _ parse
  subst s2
  have kept : s3.readU64 (mkt.dataPtr + MktOff.markPrice) =
      s.readU64 (mkt.dataPtr + MktOff.markPrice) :=
    (SymFrame.of_mulDiv64 room mul).readU64_preserved above finish (fun _ _ h => h)
  exact ⟨mSlot, maxC, price, conf, s, s, s3, find, allowed, kind, parse, mul, hc, kept.symm.trans he⟩

/-- Valuation records the parsed feed and actual comparison-state mark, without assuming their equality. -/
def ActiveLegValuation (ammData : Ptr) (mkt feed : AccountView) (curSlot curTs : UInt64)
    (s : SvmState) (l : SpotLeg) : Prop :=
  ActiveSpotCore ammData mkt feed curSlot curTs s fun feedP s3 =>
    l.mark = (s3.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat ∧ l.feed = feedP.toNat

def PairValuation (ammData : Ptr) (mkt feed : AccountView) (slot ts : UInt64)
    (s : SvmState) (l : SpotLeg) : Prop :=
  l.status = s.readU8 (mkt.dataPtr + MktOff.status) ∧
  ((l.status = STATUS_WINDDOWN ∨ l.status = STATUS_RESOLVED) ∧
    l.mark = (s.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat ∧ l.feed = 0 ∨
   l.status = STATUS_ACTIVE ∧ ActiveLegValuation ammData mkt feed slot ts s l)

theorem pair_has_live_valuation {ammData : Ptr} {mkt feed : AccountView} {slot ts : UInt64} {s : SvmState}
    (hs : PairSpotSpec ammData mkt feed slot ts s) (quantity : Nat) (long : Bool) :
    ∃ l : SpotLeg, PairValuation ammData mkt feed slot ts s l ∧
      l.quantity = quantity ∧ l.long = long ∧ l.aligned := by
  rcases hs with hw | hr | ⟨ha, active⟩
  · refine ⟨⟨STATUS_WINDDOWN, (s.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat, 0, quantity, long⟩,
      ⟨hw.symm, Or.inl ⟨Or.inl rfl, rfl, rfl⟩⟩, rfl, rfl, Or.inl rfl⟩
  · refine ⟨⟨STATUS_RESOLVED, (s.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat, 0, quantity, long⟩,
      ⟨hr.symm, Or.inl ⟨Or.inr rfl, rfl, rfl⟩⟩, rfl, rfl, Or.inr (Or.inl rfl)⟩
  · obtain ⟨mSlot, maxC, price, conf, s1, s2, s3, find, allowed, kind, parse, mul, hc, he⟩ := active
    refine ⟨⟨STATUS_ACTIVE, (s3.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat,
      price.toNat, quantity, long⟩, ⟨ha.symm, Or.inr ⟨rfl, ?_⟩⟩, rfl, rfl, ?_⟩
    · exact ⟨mSlot, maxC, price, conf, s1, s2, s3, find, allowed, kind, parse, mul, hc, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, congrArg UInt64.toNat he⟩)

/-- A valuation of every market in the exact cursor/state trace checked by the compiled guard. -/
def SpotValuationTrace (vData ammData : Ptr) (perc : AccountView) (slot ts : UInt64) :
    Nat → Ptr → Ptr → SvmState → List SpotLeg → Prop
  | 0, _, _, _, legs => legs = []
  | k + 1, mc, fc, s, legs => ∃ l rest mn fn s1 s2 s3,
    legs = l :: rest ∧ PairValuation ammData mc fc slot ts s l ∧
    pvDepositPairAligned vData ammData perc mc fc slot ts true s = .ok () s1 ∧
    nextCursor mc s1 = .ok mn s2 ∧ nextCursor fc s2 = .ok fn s3 ∧
    SpotValuationTrace vData ammData perc slot ts k mn fn s3 rest

theorem checked_pairs_have_live_valuation
    {vData ammData : Ptr} {perc : AccountView} {slot ts mc fc : UInt64} {s : SvmState} {k : Nat}
    (hs : PairsSpotSpec vData ammData perc slot ts k mc fc s)
    (quantity : AccountView → Nat) (long : AccountView → Bool) :
    ∃ legs, SpotValuationTrace vData ammData perc slot ts k mc fc s legs ∧
      legs.length = k ∧ ∀ l ∈ legs, l.aligned := by
  induction k generalizing mc fc s with
  | zero => exact ⟨[], rfl, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨mn, fn, s1, s2, s3, spec, pair, hm, hf, rest⟩ := hs
    obtain ⟨l, valued, _, _, aligned⟩ := pair_has_live_valuation spec (quantity mc) (long mc)
    obtain ⟨legs, trace, length, allAligned⟩ := ih rest
    refine ⟨l :: legs, ⟨l, legs, mn, fn, s1, s2, s3, rfl, valued, pair, hm, hf, trace⟩,
      by simp only [List.length_cons, length], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with head | tail
    · exact head ▸ aligned
    · exact allAligned x tail

/-- Spot equity is computed from the authenticated feeds in the actual successful guard trace.
    This constructs alignment from the guard, rather than requiring it as an economic premise. -/
theorem checked_live_spot_equity_equals_nav
    {vData ctx : Ptr} {pfl perc : AccountView} {s t : SvmState}
    (guard : pvCheckDepositSpotAligned vData pfl perc ctx true s = .ok () t)
    (openInventory : s.readU64 (pfl.dataPtr + PflOff.totalIm) ≠ 0)
    (credited : Nat) (quantity : AccountView → Nat) (long : AccountView → Bool) :
    ∃ amm feed slot ts sA sB legs,
      pvSkipAccounts (s.readU64 ctx) (s.readU64 (ctx + 16)) s = .ok amm sA ∧
      readPubkey sA (keyPtr amm) = readPubkey sA (pfl.dataPtr + PflOff.matcherCtx) ∧
      OracleAdapter.getClockSlotAndTs sA = .ok (slot, ts) sB ∧
      nextCursor amm sA = .ok feed sA ∧
      SpotValuationTrace vData (dataPtr amm) perc slot ts (s.readU64 (ctx + 16)).toNat
        (s.readU64 ctx) feed sB legs ∧
      legs.length = (s.readU64 (ctx + 16)).toNat ∧
      (∀ l ∈ legs, l.aligned) ∧ spotEquity credited legs = credited := by
  obtain ⟨amm, feed, slot, ts, sA, sB, skip, key, _, _, _, cursor, clock, _, _, pairs⟩ :=
    check_spot_spec guard openInventory
  obtain ⟨legs, trace, length, ha⟩ := checked_pairs_have_live_valuation pairs quantity long
  exact ⟨amm, feed, slot, ts, sA, sB, legs, skip, key, clock, cursor, trace, length, ha,
    spot_equity_eq_mark_nav credited legs ha⟩

/-- Effective exposure in the input portfolio, selected by the leg's market key and side. -/
def portfolioSideQuantity (s : SvmState) (pfl mkt : AccountView) (side : UInt8) : Nat :=
  ((List.range 8).map fun j =>
    let lp := pfl.dataPtr + PflOff.headerSize + UInt64.ofNat j * PflOff.legStride
    if s.readU8 (lp + LegOff.active) != 0 ∧ s.readU8 (lp + LegOff.side) = side ∧
        readPubkey s (lp + LegOff.market) = readPubkey s mkt.keyPtr then
      (Percolator.Verify.TypedVaultWithdrawFull.expectedEffRaw (s.readU64 (lp + LegOff.rawBasis))
        (s.readU64 (mkt.dataPtr + (if side = SIDE_LONG then MktOff.oiLong else MktOff.oiShort)))
        (s.readU64 (mkt.dataPtr +
          (if side = SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)))).toNat
    else 0).sum

/-- Each checked market carries both sides of the actual input portfolio's effective exposure. -/
def PortfolioSpotTrace (initial : SvmState) (pfl : AccountView) (vData ammData : Ptr)
    (perc : AccountView) (slot ts : UInt64) : Nat → Ptr → Ptr → SvmState → List SpotLeg → Prop
  | 0, _, _, _, legs => legs = []
  | k + 1, mc, fc, s, legs => ∃ l r rest mn fn s1 s2 s3,
    legs = l :: r :: rest ∧
    PairValuation ammData mc fc slot ts s l ∧ PairValuation ammData mc fc slot ts s r ∧
    l.quantity = portfolioSideQuantity initial pfl mc SIDE_LONG ∧ l.long = true ∧
    r.quantity = portfolioSideQuantity initial pfl mc SIDE_SHORT ∧ r.long = false ∧
    pvDepositPairAligned vData ammData perc mc fc slot ts true s = .ok () s1 ∧
    nextCursor mc s1 = .ok mn s2 ∧ nextCursor fc s2 = .ok fn s3 ∧
    PortfolioSpotTrace initial pfl vData ammData perc slot ts k mn fn s3 rest

private theorem checked_portfolio_valuation
    {vData ammData : Ptr} {perc : AccountView} {slot ts mc fc : UInt64} {s : SvmState} {k : Nat}
    (initial : SvmState) (pfl : AccountView)
    (hs : PairsSpotSpec vData ammData perc slot ts k mc fc s) :
    ∃ legs, PortfolioSpotTrace initial pfl vData ammData perc slot ts k mc fc s legs ∧
      ∀ l ∈ legs, l.aligned := by
  induction k generalizing mc fc s with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ k ih =>
    obtain ⟨mn, fn, s1, s2, s3, spec, pair, hm, hf, rest⟩ := hs
    obtain ⟨l, vl, ql, sl, al⟩ :=
      pair_has_live_valuation spec (portfolioSideQuantity initial pfl mc SIDE_LONG) true
    obtain ⟨r, vr, qr, sr, ar⟩ :=
      pair_has_live_valuation spec (portfolioSideQuantity initial pfl mc SIDE_SHORT) false
    obtain ⟨legs, trace, ha⟩ := ih rest
    refine ⟨l :: r :: legs,
      ⟨l, r, legs, mn, fn, s1, s2, s3, rfl, vl, vr, ql, sl, qr, sr, pair, hm, hf, trace⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with he | ht
    · exact he ▸ al
    rcases List.mem_cons.mp ht with he | ht
    · exact he ▸ ar
    · exact ha x ht

open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawFull
  Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawCpi MathSpecs in
/-- Actual settlement safety under the full account-layout and Core payment contracts.
    The payout is the non-wrapping SPL delta in the given execution's final state.
    Exposure comes from all eight input portfolio entries, including ADL-adjusted raw basis. -/
theorem handleWithdrawVault_payout_le_spot_equity {n : UInt64} {input : Ptr} {s t : SvmState}
    (a : Accs) (mkts : List AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (run : handleWithdrawVault input s = .ok () t)
    (safe : WithdrawSafety a mkts n s) (hdr : HdrN n input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (lay : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (b1 : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (bh : BalHyps a)
    (ph : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (payment : 0 < (payoutOfFull a ix s).toNat → PayContractTrail a mkts (payoutOfFull a ix s) s) :
    WithdrawPostFull a ix s t (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) ∧
    let total := (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat
    let burn := total - (t.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat
    let nav := (capOf a s).toNat
    let live := burn * nav / total
    let delay := s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots)
    let payout := (splBalance t a.destTok).toNat - (splBalance s a.destTok).toNat
    burn = (s.readU64 (ix.ptr + 1)).toNat ∧
    payout = (payoutOfFull a ix s).toNat ∧
    payout = (expectedPayoutOf a ix (UInt64.ofNat live) s).toNat ∧
    (delay = 0 → payout = live) ∧ payout ≤ live ∧
    ∃ ctx slot cap freshNav pre navOut aligned countState k mc,
      loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 pre = .ok (cap, freshNav) navOut ∧
      pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx true navOut = .ok () aligned ∧
      SymFrame (fun p => inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8 p) s pre ∧
      SymFrame (fun p => inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8 p) s navOut ∧
      navOut.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) = s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) ∧
      pvDepositMktCount a.vault.dataPtr a.vaultPfl (n - 1) countState = .ok k countState ∧
      (if n > 11 then nextCursor a.percProg else pure 0) countState = .ok mc countState ∧
      navOut.readU64 ctx = mc ∧ navOut.readU64 (ctx + 16) = k ∧
      (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) ≠ 0 →
        ∃ amm feed clockSlot ts sM sF legs,
          pvSkipAccounts (navOut.readU64 ctx) (navOut.readU64 (ctx + 16)) navOut = .ok amm sM ∧
          nextCursor amm sM = .ok feed sM ∧
          OracleAdapter.getClockSlotAndTs sM = .ok (clockSlot, ts) sF ∧
          PortfolioSpotTrace s a.vaultPfl a.vault.dataPtr (dataPtr amm) a.percProg clockSlot ts
            (navOut.readU64 (ctx + 16)).toNat (navOut.readU64 ctx) feed sF legs ∧
          spotEquity nav legs = nav ∧ payout * total ≤ burn * spotEquity nav legs ∧
          (total - burn) * spotEquity nav legs ≤ total * (spotEquity nav legs - payout)) := by
  obtain ⟨v, hv, post⟩ := handleWithdrawVault_full_exists input a mkts ix progId s safe hdr room align
    lay nh fh b1 qh bh ph payment
  have eq : t = v := SvmStep.ok.inj (run.symm.trans hv) |>.2
  subst v
  have hb := b1.hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have le := UInt64.le_trans hb.1.1.2 hb.1.2
  have leN := UInt64.le_iff_toNat_le.mp le
  have positive := UInt64.lt_iff_toNat_lt.mp hb.1.1.1
  have totalPos : 0 < (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat := by
    simpa only [UInt64.toNat_zero] using (show 0 < _ by omega)
  have burnEq : (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat -
      (t.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat = (s.readU64 (ix.ptr + 1)).toNat := by
    rw [post.2.1, UInt64.toNat_sub_of_le _ _ le]
    omega
  have delta : (splBalance t a.destTok).toNat - (splBalance s a.destTok).toNat =
      (payoutOfFull a ix s).toNat := by
    have he := post.2.2.2.2.2.2.1
    omega
  have liveEq := payoutOf_toNat_full a ix s b1
  change (payoutOf a ix s).toNat = (s.readU64 (ix.ptr + 1)).toNat * (capOf a s).toNat /
    (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat at liveEq
  have bound := payoutOfFull_le_live a ix s
  obtain ⟨n', vault, ix', progId', receipt, owner, dest, dex, pfl, auth, mint, dv, tok, perc,
    ctx, slot, cap, nav, pre, navOut, aligned, hp, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10,
    hNav, hSpot, spec, hFramePre, hFrameNav, hRead, _, hInputOpen,
    countState, k, mc, _, hCount, hCursor, _, _, _, hMc, hK⟩ :=
      handleWithdrawVault_open_requires_spot_aligned run room.1
  cases hdr.hp.symm.trans hp
  cases hdr.c1.symm.trans hc1
  cases hdr.c2.symm.trans hc2
  cases hdr.c3.symm.trans hc3
  cases hdr.c4.symm.trans hc4
  cases hdr.c5.symm.trans hc5
  cases hdr.c6.symm.trans hc6
  cases hdr.c7.symm.trans hc7
  cases hdr.c8.symm.trans hc8
  cases hdr.c9.symm.trans hc9
  cases hdr.c10.symm.trans hc10
  have mIm := SlotFrameAuto.inAccMem_sub lay.toLay.mP (off := PflOff.totalIm) (len := 8) (by decide)
  have hIm : navOut.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) =
      s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) :=
    hRead _ (Nat.le_trans room.2 mIm.1) (Nat.le_of_lt mIm.2)
      (lay.toLay.dVP.elim
        (fun hd => SlotFrameAuto.av_disj_sub_symm lay.toLay.mV lay.toLay.mP hd (by decide) (by decide))
        (fun hd => SlotFrameAuto.av_disj_sub lay.toLay.mP lay.toLay.mV hd (by decide) (by decide)))
  refine ⟨post, ?_⟩
  dsimp only
  rw [burnEq, delta]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ctx, slot, cap, nav, pre, navOut, aligned, countState, k, mc,
    hNav, hSpot, hFramePre, hFrameNav, hIm, hCount, hCursor, hMc, hK, ?_⟩
  · rw [← liveEq]
    simp only [payoutOfFull, livePayoutOf_eq_payoutOf, UInt64.ofNat_toNat]
  · intro hz
    rw [payoutOfFull_flat_eq a ix s hz, liveEq]
  · simpa only [liveEq] using bound
  · intro hopen
    obtain ⟨amm, feed, clk, ts, sM, sF, skip, _, _, _, _, cursor, clock, _, _, pairs⟩ := spec (by rwa [hIm])
    obtain ⟨legs, trace, ha⟩ := checked_portfolio_valuation s a.vaultPfl pairs
    have eq := spot_equity_eq_mark_nav (capOf a s).toNat legs ha
    refine ⟨amm, feed, clk, ts, sM, sF, legs, skip, cursor, clock, trace, eq, ?_⟩
    rw [eq]
    apply withdrawal_pool_bounds _ _ _ _ totalPos leN
    simpa only [liveEq] using bound

end Percolator.Verify.TypedVaultWithdrawSpotSafety

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultWithdrawSpotSafety."
