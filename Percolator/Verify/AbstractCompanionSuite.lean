import Percolator.LimitMatcher
import Percolator.OracleAmmMatcher
import Percolator.PercolatorVault
import Percolator.Core.Dispatch
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedEwmaAndOcoSpecs
import LeanSVM.CPI
import LeanSVM.Input
import LeanSVM.Math
import LeanSVM.Runtime
import LeanSVM.Types
import LeanSVM.Verify.DoStep
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.Memory
import LeanSVM.Verify.Pure
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.TypedTrail
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.Hygiene
/-!
# Compiled companion handler specifications
-/
namespace Percolator.Verify.AbstractCompanionSuite
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Verify.SvmPeel LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.MathAuto LeanSVM.Math LeanSVM.Verify.MathSpecs
local macro "pure_auto" : tactic => `(tactic| repeat (first
  | exact PureM.pure _ | exact PureM.require _ _ | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _
  | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _ | exact PureM.pubkeyEq _ _ | exact PureM.dataLen _
  | exact PureM.isWritable _ | exact PureM.numAccounts _ | exact PureM.skipAccounts _ _
  | exact PureM.parseStrict7 _ _ | exact PureM.nextCursor _ | exact PureM.isExecutable _
  | exact PureM.requireNonDup _ _ | exact PureM.requireKeyEq _ _ _ | refine PureM.bind ?_ fun _ => ?_))
instance (i e : Ptr) : PureOp (parseStrict7Trail i e) := ⟨by pure_auto⟩
instance (a : AccountView) : PureOp (PercolatorVault.requireNonDup a) := ⟨by pure_auto⟩
instance (v : AccountView) (p : Ptr) : PureOp (PercolatorVault.checkPvVault v p) := ⟨by pure_auto⟩
instance (t : AccountView) : PureOp (PercolatorVault.checkSplTokenProg t) := ⟨by pure_auto⟩
instance (p : Ptr) : PureOp (PercolatorVault.checkSplTokenOwnerPtr p) := ⟨by pure_auto⟩
instance (t : AccountView) : PureOp (Core.Kernels.checkTokenProg t) := ⟨by pure_auto⟩
instance (p : Ptr) : PureOp (Core.Kernels.pubkeyIsZero p) := ⟨by pure_auto⟩
instance (i : Ptr) : PureOp (Core.VaultOps.VaultTransferAccs.unpack i) := ⟨by pure_auto⟩
instance (i : Ptr) : PureOp (Core.VaultOps.RewardTransferAccs.unpack i) := ⟨by pure_auto⟩
local macro "step " h:ident " with " v:rcasesPat st:rcasesPat hr:rcasesPat : tactic =>
  `(tactic| obtain ⟨$v, $st, $hr, $h⟩ := (bind_ok_iff ..).mp $h)
local macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)

section Limit
open Percolator.LimitMatcher
theorem limitMatcher_place_requires_owner_signer {input : Ptr} {s t : SvmState}
    (h : handlePlaceOrder input s = .ok () t) :
    ∃ (book owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (book, owner, ix, prog) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s owner = readPubkey s (book.dataPtr + BookOff.owner) ∧
      s.readU32 (book.dataPtr + BookOff.magic) = MAGIC_MRET ∧
      (s.readU8 (ix.ptr + 1)).toUInt64 < MAX_ORDERS := by
  unfold handlePlaceOrder at h
  obtain ⟨⟨book, owner, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel_ext_all h
  exact ⟨book, owner, ix, prog, hp, ‹_›, ‹_›, ‹_›, ‹_›⟩
private def sysvarInstructionsId : Pubkey :=
  { w0 := SYSVAR_IX_W0, w1 := SYSVAR_IX_W1, w2 := SYSVAR_IX_W2, w3 := SYSVAR_IX_W3 }
theorem limitMatcher_match_checks_lpPfl_and_caller {input : Ptr} {s s' : SvmState}
    (h : LimitMatcher.handleFillOrders input s = .ok () s') :
    ∃ (ctx sysvarIx lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, sysvarIx, lpPfl, ix, progId) s ∧
      accOwner s ctx = readPubkey s progId ∧
      s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
      s.readU32 (AccountView.dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
      s.readU8 (AccountView.dataPtr ctx + BookOff.paused) = 0 ∧
      accOwner s lpPfl = readPubkey s (AccountView.dataPtr ctx + BookOff.percolatorProg) ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.dex) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.dex) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.owner) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.owner) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) = accKey s ctx ∧
      (let sysLen   := s.readU64 (sysvarIx + ABI.accDataLenOffset)
       let sysData  := AccountView.dataPtr sysvarIx
       let curIdx   := (s.readU16 (sysData + (sysLen - 2))).toUInt64
       let ixStart  := (s.readU16 (sysData + (2 + curIdx * 2))).toUInt64
       let p        := sysData + ixStart
       let numAccs  := (s.readU16 (p + 0)).toUInt64
       let accBytes := numAccs * 33
       accKey s sysvarIx = sysvarInstructionsId ∧
       readPubkey s (p + 3) = readPubkey s (AccountView.dataPtr ctx + BookOff.dex) ∧
       readPubkey s (p + 102) = accKey s lpPfl ∧ readPubkey s (p + 168) = accKey s ctx ∧
       readPubkey s (p + 2 + accBytes) = readPubkey s (AccountView.dataPtr ctx + BookOff.percolatorProg) ∧
       s.readU8 (p + (36 + accBytes)) = IxOp.tradeWithMatcher) := by
  unfold LimitMatcher.handleFillOrders at h
  obtain ⟨⟨ctx, sysvarIx, lpPfl, ix, progId⟩, hP, k⟩ := bind_pureM_ok h
  dsimp only at k
  svm_peel_ext_all k
  rename_i _ hOwn hDL hMag hPau hLpOwn hLpLen hLpMag hLpDex hLpOwner
  have hCtxKey := hg
  step k with _ _ hCaller
  unfold LimitMatcher.checkCallerIsPercolatorTradeWithMatcher at hCaller
  svm_peel_ext_all hCaller
  rename_i hSysKeyB _ _ _ _ _ hDex hLp hCtx hProg
  rcases hSysKeyB with ⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩
  rw [u64_add_0] at hw0
  have hSysKey : accKey s sysvarIx = sysvarInstructionsId := by
    unfold accKey readPubkey sysvarInstructionsId
    rw [hw0, hw1, hw2, hw3]
  exact ⟨ctx, sysvarIx, lpPfl, ix, progId, hP, hOwn, hDL, hMag, hPau, hLpOwn, hLpLen, hLpMag, hLpDex, hLpOwner,
    hCtxKey, hSysKey, hDex, hLp, hCtx, hProg, beq_iff_eq.mp ((do_require_ok_iff ..).mp hCaller).1⟩
theorem u64_min_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  grind
theorem limitMatcher_trigger_price_sound
    {buy : Bool} {mark maxDelta limit bps price : UInt64} {s t : SvmState}
    (room : bps ≠ 0 → 8 ≤ s.stackSp.toNat)
    (h : computeTriggerExecPrice buy mark maxDelta limit bps s = .ok price t) :
    let slip := min (mark.toNat * bps.toNat / BPS_DEN.toNat) maxDelta.toNat
    let raw := if buy then mark.toNat + slip else max 1 (mark.toNat - slip)
    let expected :=
      if limit = 0 then raw
      else if buy then if raw ≤ limit.toNat then raw else if mark.toNat ≤ limit.toNat then limit.toNat else 0
      else if limit.toNat ≤ raw then raw else if limit.toNat ≤ mark.toNat then limit.toNat else 0
    price.toNat = expected ∧ (bps = 0 → t = s) ∧ (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, x < s.stackSp - 8 ∨ s.stackSp ≤ x → t.mem x = s.mem x) := by
  unfold computeTriggerExecPrice at h
  obtain ⟨rawSlip, st, hSlip, hZero, hSp, hMem, hTail⟩ :
      ∃ (rawSlip : UInt64) (st : SvmState), rawSlip.toNat = mark.toNat * bps.toNat / BPS_DEN.toNat ∧
        (bps = 0 → st = s) ∧ (st.stackSp = s.stackSp ∨ st.stackSp = s.stackSp - 8) ∧
        (∀ x : UInt64, x < s.stackSp - 8 ∨ s.stackSp ≤ x → st.mem x = s.mem x) ∧ _ := by
    by_cases hb : 0 < bps
    all_goals simp only [hb, ↓reduceIte] at h
    · step h with rawSlip st hSlip
      have hn : bps ≠ 0 := fun e => (by decide : ¬ (0 : UInt64) > 0) (e ▸ hb)
      have ⟨_, he, hs, hm⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (room hn) hSlip
      exact ⟨rawSlip, st, he, fun hz => (hn hz).elim, hs, hm, h⟩
    · step h with _ _ hp
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      exact ⟨0, _, by simp [show bps = 0 by simpa using hb], fun _ => rfl, Or.inl rfl, fun _ _ => rfl, h⟩
  let slip := if rawSlip < maxDelta then rawSlip else maxDelta
  have hSlipNat : slip.toNat = min (mark.toNat * bps.toNat / BPS_DEN.toNat) maxDelta.toNat :=
    hSlip ▸ u64_min_toNat _ _
  obtain ⟨raw, he, hTail'⟩ : ∃ raw : UInt64,
      raw.toNat = (if buy then mark.toNat + slip.toNat else max 1 (mark.toNat - slip.toNat)) ∧
      ((if (limit == 0) = true then pure raw
        else if buy = true then if raw ≤ limit then pure raw else if mark ≤ limit then pure limit else pure 0
        else if raw ≥ limit then pure raw else if mark ≥ limit then pure limit else pure 0) :
          SolanaM UInt64) st = .ok price t := by
    cases hb : buy
    all_goals simp only [hb, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
    · step hTail with _ _ hp
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      refine ⟨_, ?_, hTail⟩
      by_cases hc : slip < mark
      · have hn := lt_iff_toNat.mp hc
        rw [ite_eq_left hc, toNat_sub_eq (Nat.le_of_lt hn), Nat.max_eq_right (by omega)]
      · rw [ite_eq_right hc, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt fun x => hc (lt_iff_toNat.mpr x))]
        rfl
    · obtain ⟨raw0, st0, hAdd, hT0⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨he, _, rfl⟩ := checkedAdd64_lift hAdd
      exact ⟨raw0, he, hT0⟩
  simp only [← apply_ite (pure : UInt64 → SolanaM UInt64)] at hTail'
  obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp hTail'
  refine ⟨?_, hZero, hSp, hMem⟩
  rw [← hSlipNat, ← he, hPrice]
  simp only [beq_iff_eq, ge_iff_le, le_iff_toNat]
  repeat (first | split | rfl)

end Limit

section Amm
open OracleAmmMatcher OracleAdapter
def AmmFeedAccepted (slot : Ptr) (feed : AccountView) (afterConfidence : SvmState) : Prop :=
  ∃ (beforeClock beforeParse afterParse : SvmState)
    (clockSlot clockTs feedPrice confidence maxConfidence : UInt64),
    getClockSlotAndTs beforeClock = .ok (clockSlot, clockTs) beforeParse ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (beforeParse.readU8 (slot + AmmSlotOff.feedType))
      ((beforeParse.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (beforeParse.readU64 (slot + AmmSlotOff.maxFeedAge)) clockSlot clockTs beforeParse =
        .ok (feedPrice, confidence) afterParse ∧
    mulDiv64 feedPrice (beforeParse.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN afterParse =
      .ok maxConfidence afterConfidence ∧ confidence ≤ maxConfidence
private theorem findPflLegSlotLoop_pure (fData mid i : UInt64) :
    PureM (OracleAmmMatcher.findPflLegSlotLoop fData mid i) := by
  intro s r s' h
  unfold OracleAmmMatcher.findPflLegSlotLoop at h
  by_cases hi : i < MAX_LEGS
  all_goals simp only [hi, ↓reduceDIte] at h
  · svm_peel_ext_all h
    by_cases hm : ((s.readU8 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.active) != 0 &&
        s.readU64 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.marketId) == mid) = true)
    · simp only [hm, ↓reduceIte] at h
      exact ((pure_ok_iff ..).mp h).2
    · simp only [hm] at h
      exact findPflLegSlotLoop_pure fData mid (i + 1) _ r s' h
  · exact ((pure_ok_iff ..).mp h).2
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by
  have hMax : MAX_LEGS.toNat = 8 := rfl
  svm_u64_arith
instance (fData mid i : UInt64) : PureOp (OracleAmmMatcher.findPflLegSlotLoop fData mid i) :=
  ⟨findPflLegSlotLoop_pure fData mid i⟩
def AmmQuoteBounds (d slot portfolio : Ptr) (mid maxQty mark maxMove : UInt64)
    (mode takerLong : UInt8) (s t maxFillState : SvmState) : Prop :=
    ∃ (invSlot : UInt64) (deltaState afterDelta : SvmState) (delta : UInt64),
      findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
      mulDiv64 mark maxMove BPS_DEN deltaState = .ok delta afterDelta ∧
      let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
      let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
      let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
      let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
      let reducing := (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)
      let cap := (maxFillState.readU64 (slot + AmmSlotOff.maxFillQty)).toNat
      let raw := min maxQty.toNat cap
      let qty := (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      let price := (t.readU64 (d + AmmOff.quotesBase)).toNat
      let lo := if delta.toNat < mark.toNat then mark.toNat - delta.toNat else 1
      0 < price ∧ price ≤ MAX_PRICE.toNat ∧
      (8 ≤ deltaState.stackSp.toNat → delta.toNat = mark.toNat * maxMove.toNat / BPS_DEN.toNat) ∧
      (reducing = true → qty = min raw inv.toNat ∧ 0 < qty) ∧
      (reducing = false → qty = raw ∧
        (buying = true → mark.toNat ≤ price) ∧ (buying = false → price ≤ mark.toNat) ∧
        (mode ≠ 1 → lo ≤ price ∧ price ≤ mark.toNat + delta.toNat))
/-- `AmmFeedAccepted` with the clock read run from the quote's own entry state `s`. -/
def AmmFeedAcceptedFrom (s : SvmState) (slot : Ptr) (feed : AccountView) (afterConfidence : SvmState) : Prop :=
  ∃ (beforeParse afterParse : SvmState) (clockSlot clockTs feedPrice confidence maxConfidence : UInt64),
    getClockSlotAndTs s = .ok (clockSlot, clockTs) beforeParse ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (beforeParse.readU8 (slot + AmmSlotOff.feedType))
      ((beforeParse.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (beforeParse.readU64 (slot + AmmSlotOff.maxFeedAge)) clockSlot clockTs beforeParse =
        .ok (feedPrice, confidence) afterParse ∧
    mulDiv64 feedPrice (beforeParse.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN afterParse =
      .ok maxConfidence afterConfidence ∧ confidence ≤ maxConfidence

end Amm

/-!
# Oracle AMM companion: exact quote clamp
-/
theorem joinUnit {α β : Type} (c : Prop) [Decidable c] (m : SolanaM α) (k : α → SolanaM β) (a : α) :
    (if c then m >>= k else k a) = (if c then m else pure a) >>= k := by
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte, pure_bind]
theorem readIf {α β : Type} {c : Prop} [Decidable c] {a : SolanaM α} {x y : α} {next : α → SolanaM β}
    {s t : SvmState} {v : β} (read : a s = .ok x s)
    (h : (if c then a >>= next else pure y >>= next) s = .ok v t) :
    next (if c then x else y) s = .ok v t := by
  by_cases hc : c
  · obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using h)
    cases read.symm.trans h1
    simpa only [hc, ↓reduceIte] using h2
  · simpa only [hc, ↓reduceIte, pure_bind] using h

section Amm
open OracleAmmMatcher OracleAdapter
private theorem u64_floor_toNat (a b : UInt64) :
    (if a > b then a - b else 1).toNat = if b.toNat < a.toNat then a.toNat - b.toNat else 1 := by
  grind
theorem ammTail {d execPrice fillQty reqSeq : UInt64} {cond : SolanaM Unit} {s0 t : SvmState}
    (hSpan : d.toNat + 32 ≤ 2 ^ 64)
    (h : (cond >>= fun _ => do
        storeU64 d AmmOff.quotesBase execPrice
        storeU64 d (AmmOff.quotesBase + 8) fillQty
        storeU32 d AmmOff.magic MAGIC_MRET
        storeU32 d AmmOff.status 0
        storeU64 d AmmOff.seq reqSeq) s0 = .ok () t) :
    t.readU64 (d + AmmOff.quotesBase) = execPrice ∧ t.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
    t.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ t.readU32 (d + AmmOff.status) = 0 ∧
    t.readU64 (d + AmmOff.seq) = reqSeq := by
  skipStep h
  svm_symexec h
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩
variable {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
  {mode takerLong ramp : UInt8} {s t : SvmState} (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
  (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
    mode takerLong ramp s = .ok () t)
include hSpan hMark h
omit hMark in
/-- Whole-quote core: feed chain anchored at `s` plus every `AmmQuoteBounds` clause. -/
private theorem quoteCore : ∃ afterConfidence, AmmFeedAcceptedFrom s slot feed afterConfidence ∧
    AmmQuoteBounds d slot portfolio mid maxQty mark maxMove mode takerLong s t afterConfidence := by
  obtain ⟨invSlot, hSlot, h⟩ := (do_bind_pure_ok_iff SvmPeel.PureOp.pureM ..).mp h
  have h := readIf (a := loadU8 _ _) rfl h
  have h := readIf (a := loadU64 _ _) rfl h
  svm_symexec h 5
  obtain ⟨_, _, h⟩ := bind_pureM_ok h
  obtain ⟨⟨clockSlot, clockTs⟩, beforeParse, hClock, h⟩ := SymExec.step_bind h
  svm_symexec h 4
  obtain ⟨⟨feedPrice, confidence⟩, afterParse, hFeed, h⟩ := SymExec.step_bind h
  obtain ⟨maxConfidence, maxFillState, hMaxConf, h⟩ := SymExec.step_bind h
  obtain ⟨hConf, h⟩ := SymExec.step_require h
  refine ⟨maxFillState, ⟨beforeParse, afterParse, clockSlot, clockTs,
    feedPrice, confidence, maxConfidence, hClock, hFeed, hMaxConf, of_decide_eq_true hConf⟩, ?_⟩
  svm_symexec h 4
  rw [← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨confPad, deltaState, _, h⟩ := SymExec.step_bind h
  obtain ⟨delta, afterDelta, hDelta, h⟩ := SymExec.step_bind h
  obtain ⟨hi, bandState, hHi, h⟩ := SymExec.step_bind h
  have hHiNat := (checkedAdd64_lift hHi).1
  have hDeltaNat (hr : 8 ≤ deltaState.stackSp.toNat) := (Math.mulDiv64_ok_spec _ _ _ _ _ _ hr hDelta).2.1
  refine ⟨invSlot, deltaState, afterDelta, delta, hSlot, hDelta, ?_⟩
  dsimp only
  iterate 2 obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
  extract_lets -underBinder +onlyGivenNames next at h
  simp only [← bind_assoc, joinUnit] at h
  obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
  iterate 5 obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
  extract_lets -underBinder +onlyGivenNames mag buying dt flow at h
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
  dsimp (config := { zeta := false }) only [flow] at h
  extract_lets -underBinder +onlyGivenNames price at h
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
  let buy : Bool := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
  let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
  let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
  let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
  let red : Bool := (buy && side == SIDE_LONG && inv > 0) || (!buy && side == SIDE_SHORT && inv > 0)
  let maxFill := maxFillState.readU64 (slot + AmmSlotOff.maxFillQty)
  let raw := if maxQty < maxFill then maxQty else maxFill
  have hRaw : raw.toNat = min maxQty.toNat maxFill.toNat := u64_min_toNat _ _
  have hLo := u64_floor_toNat mark delta
  change _ ∧ _ ∧ _ ∧ (red = true → _) ∧ (red = false → _)
  dsimp (config := { zeta := false }) only [price] at h
  extract_lets -underBinder +onlyGivenNames rawFill fillQty commit at h
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨execP, sCommit, h, hCommit⟩ := SymExec.step_bind h
  simp only [bind_assoc] at h
  dsimp (config := { zeta := false }) only [commit] at hCommit
  obtain ⟨_, _, _, hCommit⟩ := SymExec.step_bind hCommit
  obtain ⟨hPB, hCommit⟩ := SymExec.step_require hCommit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPB
  obtain ⟨_, _, _, hCommit⟩ := SymExec.step_bind hCommit
  extract_lets -underBinder +onlyGivenNames writeHeader at hCommit
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana, joinUnit] at hCommit
  obtain ⟨hp, hq, _, _, _⟩ := ammTail hSpan hCommit
  obtain ⟨hpos, hmax⟩ := hPB
  by_cases hRed : red = true
  · have ht := hRed
    simp only [red, side, inv, leg, buy] at ht
    simp only [ht, ↓reduceIte] at h
    (iterate 2 skipStep h)
    obtain ⟨hqPos, _⟩ := SvmPeel.bind_require_ok h
    svm_norm_guard hqPos
    refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, fun _ => ?_, fun hF => nomatch hRed.symm.trans hF⟩
    refine ⟨?_, hq ▸ lt_iff_toNat.mp hqPos⟩
    rw [hq, ← hRaw]
    dsimp only [fillQty, rawFill]
    simp only [ht, Bool.true_and, decide_eq_true_eq, Nat.min_comm]
    simpa [raw, inv, maxFill, leg] using u64_min_toNat inv raw
  · have hFalse : red = false := Bool.eq_false_iff.mpr hRed
    have hz := hFalse
    simp only [red, side, inv, leg, buy] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    have hqFalse : fillQty = raw := by
      dsimp only [fillQty, rawFill]
      simp only [hz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rfl
    repeat skipStep h
    cases hb : buy
    all_goals have hb' := hb
    all_goals simp only [buy] at hb'
    · simp only [hb', Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hConfPad, h⟩ := SvmPeel.bind_require_ok h
      svm_norm_guard hConfPad
      step h with edge _ _
      obtain ⟨hPositive, h⟩ := SvmPeel.bind_require_ok h
      svm_norm_guard hPositive
      obtain ⟨hFloor, h⟩ := ite_jp_require_ok h
      obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp h
      have hPN : execP.toNat = (((if mark < feedPrice then mark else feedPrice) - confPad) - edge).toNat :=
        congrArg UInt64.toNat hPrice
      have hBidLe : execP.toNat ≤ mark.toNat := by
        have h1 : (if mark < feedPrice then mark else feedPrice).toNat ≤ mark.toNat :=
          u64_min_toNat mark feedPrice ▸ Nat.min_le_left _ _
        rw [hPN, toNat_sub_eq (Nat.le_of_lt (lt_iff_toNat.mp hPositive)),
          toNat_sub_eq (Nat.le_of_lt (lt_iff_toNat.mp hConfPad))]
        omega
      refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, (fun hT => nomatch hFalse.symm.trans hT), fun _ => ?_⟩
      rw [hp, hq, hqFalse, hRaw]
      exact ⟨rfl, (fun hT => nomatch hb.symm.trans hT), fun _ => hBidLe, fun hm =>
        ⟨hPN ▸ hLo ▸ le_iff_toNat.mp (of_decide_eq_true (hFloor (bne_iff_ne.mpr hm))),
          Nat.le_trans hBidLe (Nat.le_add_right ..)⟩⟩
    · simp only [hb', ↓reduceIte] at h
      step h with ref _ hRef
      skipStep h
      step h with ask _ hAsk
      obtain ⟨hCeil, h⟩ := ite_jp_require_ok h
      obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp h
      have hPN : execP.toNat = ask.toNat := congrArg UInt64.toNat hPrice
      have hr := (checkedAdd64_lift hRef).1
      have ha := (checkedAdd64_lift hAsk).1
      have hRefLe : mark.toNat ≤ (if mark > feedPrice then mark else feedPrice).toNat := by
        by_cases hc : feedPrice < mark
        all_goals simp only [hc, ↓reduceIte]
        · exact Nat.le_refl _
        · exact Nat.le_of_not_lt fun h => hc (lt_iff_toNat.mpr h)
      refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, (fun hT => nomatch hFalse.symm.trans hT), fun _ => ?_⟩
      rw [hp, hq, hqFalse, hRaw]
      refine ⟨rfl, fun _ => by omega, (fun hF => nomatch hb.symm.trans hF),
        fun hm => ⟨?_, hPN ▸ hHiNat ▸ le_iff_toNat.mp (of_decide_eq_true (hCeil (bne_iff_ne.mpr hm)))⟩⟩
      rw [← hLo, hPN]
      by_cases hc : delta < mark
      · rw [ite_eq_left hc, toNat_sub_eq (Nat.le_of_lt (lt_iff_toNat.mp hc))]
        omega
      · rw [ite_eq_right hc]
        exact hPN ▸ hpos
theorem oracleAmm_nonReducing_clamp_exact : ∃ afterConfidence, AmmFeedAccepted slot feed afterConfidence ∧
    AmmQuoteBounds d slot portfolio mid maxQty mark maxMove mode takerLong s t afterConfidence := by
  -- `hMark` is a frozen premise: price positivity now comes from the quote's own `execPrice > 0` gate.
  have _ := hMark
  obtain ⟨st, hf, hB⟩ := quoteCore hSpan h
  exact ⟨st, ⟨s, hf⟩, hB⟩
omit hMark in
/-- Reducing-fill sizing of `oracleAmm_nonReducing_clamp_exact`, with the feed chain anchored at `s`. -/
theorem oracleAmm_reducing_clamp_exact_from : ∃ afterConfidence invSlot,
    AmmFeedAcceptedFrom s slot feed afterConfidence ∧ findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
      let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
      let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
      let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
      let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
      let reducing := (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)
      let cap := (afterConfidence.readU64 (slot + AmmSlotOff.maxFillQty)).toNat
      let qty := (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      reducing = true → qty = min (min maxQty.toNat cap) inv.toNat ∧ 0 < qty :=
  let ⟨st, hf, inv, _, _, _, hSlot, _, _, _, _, hR, _⟩ := quoteCore hSpan h
  ⟨st, inv, hf, hSlot, hR⟩

end Amm

/-!
# Percolator vault companion: init, deposit and withdraw checks
-/

section Vault
open PercolatorVault LeanSVM.CPI
/-- A `let x ← if c then a else b` whose continuation `next` was copied into both arms. -/
theorem iteJoin {α β : Type} {c : Prop} [Decidable c] {x y : SolanaM α} {next : α → SolanaM β}
    {s t : SvmState} {v : β} (h : (if c then x >>= next else y >>= next) s = .ok v t) :
    ((if c then x else y) >>= next) s = .ok v t := by
  by_cases hc : c
  all_goals simpa only [hc, ↓reduceIte] using h
private theorem pvOptIxPure (ix : LeanSVM.ByteSlice) (minLen off : UInt64) :
    PureM (OracleAmmMatcher.ammOptIxU64 ix minLen off) := by
  unfold OracleAmmMatcher.ammOptIxU64
  exact PureM.ite _ (fun _ => PureM.loadU64 _ _) (fun _ => PureM.pure _)
theorem percolatorVault_init_pins_authorities {input : Ptr} {s t : SvmState}
    (h : handleInitVault input s = .ok () t) :
    ∃ (vault payer dex pfl auth fee perc matcher : AccountView) (ix : LeanSVM.ByteSlice)
      (prog : Ptr) (delay : UInt64) (zeroed written beforeCpi : SvmState),
      parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog) s ∧
      let d := vault.dataPtr
      let bump := s.readU8 (ix.ptr + 1)
      let count := s.readU8 (ix.ptr + 2)
      OracleAmmMatcher.ammOptIxU64 ix (28 + count.toUInt64 * 8 + 8) (28 + count.toUInt64 * 8) s = .ok delay s ∧
      zeroWords d 0 (PvOff.size >>> 3) s = .ok () zeroed ∧
      (d.toNat + PvOff.size.toNat < 2 ^ 64 →
        ∀ x : UInt64, d.toNat + PvOff.totalShares.toNat ≤ x.toNat →
          x.toNat < d.toNat + PvOff.totalShares.toNat + 8 → zeroed.mem x = 0) ∧
      (do
        storeU32 d PvOff.magic MAGIC_PVAULT
        storeU8 d PvOff.pdaBump bump
        storeU8 d PvOff.allowedCount count
        pubkeyCopy (d + PvOff.percProg) perc.keyPtr
        pubkeyCopy (d + PvOff.dex) dex.keyPtr
        pubkeyCopy (d + PvOff.vaultPortfolio) pfl.keyPtr
        pubkeyCopy (d + PvOff.vaultFeeTok) fee.keyPtr
        pubkeyCopy (d + PvOff.allowedMatcherProg) matcher.keyPtr
        storeU64 d PvOff.lockupSlots (s.readU64 (ix.ptr + 4))
        storeU64 d PvOff.depositCap (s.readU64 (ix.ptr + 12))
        storeU64 d PvOff.minDeposit (s.readU64 (ix.ptr + 20))
        storeU64 d PvOff.withdrawDelaySlots delay) zeroed = .ok () written ∧
      copyPvMarketsLoop (d + PvOff.allowedMarkets) (ix.ptr + 28) 0 count.toUInt64 written = .ok () beforeCpi ∧
      cpiInitPvPortfolio perc dex pfl auth vault.keyPtr bump beforeCpi = .ok () t := by
  unfold handleInitVault at h
  obtain ⟨⟨vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel_ext_all h
  obtain ⟨delay, hDelay, h⟩ := (do_bind_pure_ok_iff (pvOptIxPure _ _ _) ..).mp h
  svm_peel_ext_all h
  step h with checked zeroed hZero
  cases checked
  simp only [← bind_assoc] at h
  obtain ⟨⟨⟩, beforeCpi, hW, hCpi⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, written, hWr, hMarkets⟩ := (bind_ok_iff ..).mp hW
  refine ⟨vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog, delay, zeroed, written, beforeCpi,
    hp, hDelay, hZero, fun span x hl hh => ?_, ?_, hMarkets, hCpi⟩
  · have hn : (PvOff.size >>> 3).toNat = 38 := rfl
    have hzero : (0 : UInt64).toNat = 0 := rfl
    simp only [PvOff.size, PvOff.totalShares, UInt64.reduceToNat] at span hl hh ⊢
    exact (zeroWords_exact _ _ _ _ _ (by omega) hZero).2.1 x (by omega) (by omega)
  · simpa only [← bind_assoc] using hWr
/-- `loadFreshPvNav` returns `cap = capital + totalLockedMm` of its final state, and `nav = cap` only when the
    position-PnL scan summed to `0`. -/
theorem freshNav {d mCtx : Ptr} {pfl perc : AccountView} {slot cap nav : UInt64} {mode : UInt8} {s t : SvmState}
    (h : loadFreshPvNav d pfl perc mCtx slot mode s = .ok (cap, nav) t) :
    cap.toNat = (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat ∧
    (nav = cap → ∃ st, scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 mode s = .ok 0 st) := by
  unfold loadFreshPvNav at h
  svm_peel_ext_all h
  step h with pnl _ hPnl
  svm_peel_ext_all h
  obtain ⟨he, rfl⟩ := (pure_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨MathAuto.toNat_add_eq ‹_›, fun hEq => ⟨_, (by simpa using hEq : pnl = 0) ▸ hPnl⟩⟩
def DepositChecks (input : Ptr) (s : SvmState) : Prop :=
    ∃ (n : UInt64) (vault receipt : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧ AccountView.nextCursor vault s = .ok receipt s ∧
      (s.readU32 (receipt.dataPtr + PvRecOff.magic) = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      ∃ (pfl percProg : AccountView) (mCtx : Ptr) (slot cap : UInt64) (navIn navOut : SvmState),
        loadFreshPvNav vault.dataPtr pfl percProg mCtx slot 1 navIn = .ok (cap, cap) navOut ∧
        ∃ scanOut, scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 1 navIn = .ok 0 scanOut
private theorem freshReceiptJoin {α : Type} {magic : UInt32} {receipt : AccountView}
    {a b c d : SolanaM Unit} {existing : SolanaM α} {next : Unit → SolanaM α} {s t : SvmState} {v : α}
    (h : (if (magic == 0) = true then
      AccountView.isSigner receipt >>= fun signed =>
        SolanaM.require signed Err.missingRequiredSignature >>= fun _ =>
          a >>= fun _ => b >>= fun _ => c >>= fun _ => d >>= next
      else existing) s = .ok v t) (other : existing s = .ok v t → ∃ x st, next x st = .ok v t) :
    (magic = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧ ∃ x st, next x st = .ok v t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨hn, h⟩
  · obtain ⟨hSig, h⟩ := SvmPeel.bind_require_ok (bind_isSigner_ok h)
    (iterate 4 skipStep h)
    exact ⟨fun _ => bne_iff_ne.mp hSig, (), _, h⟩
  · exact ⟨fun hz => (hn (beq_iff_eq.mpr hz)).elim, other h⟩
private theorem depositChecks {input : Ptr} {s t : SvmState}
    (h : handleDepositVault input s = .ok () t) : DepositChecks input s := by
  unfold handleDepositVault at h
  obtain ⟨⟨n, vault, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel_step_ext h
  obtain ⟨receipt, hReceipt, h⟩ := bind_pureM_ok h
  svm_peel_ext_all h
  obtain ⟨hSig, _, st0, h⟩ := freshReceiptJoin h fun h => by
    (iterate 5 svm_peel_step_ext h)
    exact ⟨(), _, h⟩
  obtain ⟨_, _, h⟩ := (do_bind_pure_ok_iff (pvOptIxPure _ _ _) ..).mp h
  step h with slot _ _
  step h with _ _ _
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp (iteJoin h)
  step h with mCtx _ _
  (iterate 3 skipStep h)
  obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
  step h with _ _ _
  svm_peel_step_ext h
  rw [show nav = cap from hg] at hNav
  exact ⟨n, vault, receipt, ix, prog, hp, hReceipt, hSig, _, _, mCtx, slot, cap, _, navOut, hNav, (freshNav hNav).2 rfl⟩
/-- The live withdraw payout is the floor `burn * cap / shares`, given the `8` bytes its division may use. -/
theorem liveFloor {burn cap shares live : UInt64} {s t : SvmState} (room : 8 ≤ s.stackSp.toNat)
    (h : (if cap == 0 then pure 0 else mulDiv64 burn cap shares) s = .ok live t) :
    live.toNat = burn.toNat * cap.toNat / shares.toNat := by
  rcases (do_ite_ok_iff ..).mp h with ⟨hc, h⟩ | ⟨-, h⟩
  · obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp h
    simp [beq_iff_eq.mp hc]
  · exact (Math.mulDiv64_ok_spec _ _ _ _ _ _ room h).2.1
/-- `WithdrawVault`'s `20%` exit gate on a state: no open IM, or `totalIm ≤ (capital + totalLockedMm) / 5`. -/
def PvExitGate (f : Ptr) (t : SvmState) : Prop := t.readU64 (f + PflOff.totalIm) = 0 ∨ (t.readU64 (f +
    PflOff.totalIm)).toNat ≤ ((t.readU64 (f + PflOff.capital)).toNat + (t.readU64 (f + PflOff.totalLockedMm)).toNat) / 5
/-- **`pv_dust_burn_exit_gate_passes`** (Issue #59): with a zero payout the exit gate succeeds and leaves the state
    unchanged for EVERY `totalIm`. Only the `capital + totalLockedMm` sum must fit in a `u64`. -/
theorem pv_dust_burn_exit_gate_passes (f : Ptr) (s : SvmState) (hFit : (s.readU64 (f + PflOff.capital)).toNat +
    (s.readU64 (f + PflOff.totalLockedMm)).toNat < 2 ^ 64) : pvRequireExitGate f 0 s = .ok () s := by
  unfold pvRequireExitGate
  (iterate 3 refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩)
  exact (bind_ok_iff ..).mpr ⟨_, s, (checkedAdd64_ok_iff ..).mpr ⟨hFit, rfl, MathAuto.toNat_add_eq hFit, rfl⟩, rfl⟩
private theorem exitGate {f : Ptr} {out : UInt64} {s t : SvmState} (h : pvRequireExitGate f out s = .ok () t) :
    t = s ∧ (out ≠ 0 → PvExitGate f t) := by
  unfold pvRequireExitGate at h
  svm_symexec h
  subst hpost
  refine ⟨rfl, fun hn => ?_⟩
  rcases hreq with (hz | hz) | hle
  · exact absurd hz hn
  · exact .inl hz
  · exact .inr (by simpa [MathAuto.toNat_add_eq hadd] using UInt64.le_iff_toNat_le.mp hle)
/-- `handleWithdrawVault` share/NAV bounds plus the Issue #59 exit gate, as one chain of the handler's own steps.
    `receipt`, `owner` and `pfl` are the handler's accounts (cursor chain from `vault` at entry state `s`). `out` is
    the queue-capped payout computed from the live `payout`, and `mid` is the state right after the receipt
    bookkeeping. A zero `out` (dust burn) ends in `mid` itself: no Core CPI ran and the gate changed nothing
    (`pv_dust_burn_exit_gate_passes`: it passes for every `totalIm`), so `vaultPfl` equity and `totalIm` are those of
    `mid`. A positive `out` must leave the final state inside `PvExitGate`. -/
def WithdrawChecks (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧
      ∃ (receipt owner destTok dex pfl percProg : AccountView) (mCtx : Ptr) (slot cap nav out payout : UInt64)
          (navIn freshOut navOut queueIn queueOut afterPre afterBurn mid : SvmState),
        vault.nextCursor s = .ok receipt s ∧ receipt.nextCursor s = .ok owner s ∧ owner.nextCursor s = .ok destTok s ∧
        destTok.nextCursor s = .ok dex s ∧ dex.nextCursor s = .ok pfl s ∧
        loadFreshPvNav vault.dataPtr pfl percProg mCtx slot 0 navIn = .ok (cap, nav) freshOut ∧
        pvCheckDepositSpotAligned vault.dataPtr pfl percProg mCtx true freshOut = .ok () navOut ∧
        let burn := navOut.readU64 (ix.ptr + 1)
        let shares := navOut.readU64 (vault.dataPtr + PvOff.totalShares)
        0 < burn ∧ burn ≤ shares ∧ DEAD_PV_SHARES ≤ shares - burn ∧
        ((cap = 0 ∧ payout = 0 ∧ queueIn = navOut) ∨
          (cap ≠ 0 ∧ mulDiv64 burn cap shares navOut = .ok payout queueIn)) ∧
        (8 ≤ navOut.stackSp.toNat →
          payout.toNat = pvWithdrawPayoutNat burn.toNat shares.toNat cap.toNat ∧ payout.toNat ≤ cap.toNat) ∧
        pvQueuedPayout receipt.dataPtr (queueIn.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots)) burn payout slot
          queueIn = .ok out queueOut ∧
        accruePvReceipt receipt.dataPtr slot queueOut = .ok () afterPre ∧
        storeU64 vault.dataPtr PvOff.totalShares (shares - burn) afterPre = .ok () afterBurn ∧
        pvApplyWithdrawReceipt receipt owner (navOut.readU64 (receipt.dataPtr + PvRecOff.shares) - burn) burn
          afterBurn = .ok () mid ∧
        (out = 0 → t = mid) ∧ (out ≠ 0 → PvExitGate pfl.dataPtr t)
private theorem withdrawChecks {input : Ptr} {s t : SvmState}
    (h : handleWithdrawVault input s = .ok () t) : WithdrawChecks input s t := by
  unfold handleWithdrawVault at h
  obtain ⟨⟨n, vault, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨receipt, hReceipt, h⟩ := bind_pureM_ok h
  obtain ⟨owner, hOwner, h⟩ := bind_pureM_ok h
  obtain ⟨destTok, hDest, h⟩ := bind_pureM_ok h
  obtain ⟨dex, hDex, h⟩ := bind_pureM_ok h
  obtain ⟨pfl, hPfl, h⟩ := bind_pureM_ok h
  (iterate 42 skipStep h)
  step h with slot _ _
  (iterate 13 skipStep h)
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp (iteJoin h)
  step h with mCtx _ _
  (iterate 6 skipStep h)
  obtain ⟨⟨cap, nav⟩, freshOut, hNav, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, navOut, hSpot, h⟩ := (bind_ok_iff ..).mp h
  (iterate 3 replace h := SvmPeel.bind_loadU64_ok h)
  obtain ⟨hb, h⟩ := SvmPeel.bind_require_ok h
  svm_norm_guard hb
  obtain ⟨payout, queueIn, hLive, h⟩ := (bind_ok_iff ..).mp (iteJoin h)
  have hPayout : (cap = 0 ∧ payout = 0 ∧ queueIn = navOut) ∨ (cap ≠ 0 ∧ mulDiv64 (navOut.readU64 (ix.ptr + 1)) cap
      (navOut.readU64 (vault.dataPtr + PvOff.totalShares)) navOut = .ok payout queueIn) := by
    rcases (do_ite_ok_iff ..).mp hLive with ⟨hc, hZero⟩ | ⟨hc, hDiv⟩
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hZero
      exact .inl ⟨beq_iff_eq.mp hc, rfl, rfl⟩
    · exact .inr ⟨fun hz => hc (beq_iff_eq.mpr hz), hDiv⟩
  replace h := SvmPeel.bind_loadU64_ok h
  step h with out queueOut hQueue
  obtain ⟨⟨⟩, afterPre, hAccrue, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, afterBurn, hBurn, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, mid, hApply, h⟩ := (bind_ok_iff ..).mp h
  have hBurnTotal :
      (navOut.readU64 (ix.ptr + 1)).toNat ≤ (navOut.readU64 (vault.dataPtr + PvOff.totalShares)).toNat :=
    Nat.le_trans (le_iff_toNat.mp hb.1.1.2) (le_iff_toNat.mp hb.1.2)
  refine ⟨n, vault, ix, prog, hp, receipt, owner, destTok, dex, pfl, _, mCtx, slot, cap, nav, out, payout, _, freshOut,
    navOut, queueIn, queueOut, afterPre, afterBurn, mid, hReceipt, hOwner, hDest, hDex, hPfl, hNav, hSpot, hb.1.1.1,
    le_iff_toNat.mpr hBurnTotal, hb.2, hPayout, fun room => ?_, hQueue, hAccrue, hBurn, hApply, ?_⟩
  · have htPos : (navOut.readU64 (vault.dataPtr + PvOff.totalShares)).toNat ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt_iff_toNat.mp hb.1.1.1) hBurnTotal)
    have he : payout.toNat = pvWithdrawPayoutNat (navOut.readU64 (ix.ptr + 1)).toNat
        (navOut.readU64 (vault.dataPtr + PvOff.totalShares)).toNat cap.toNat := by
      simpa [pvWithdrawPayoutNat, htPos] using liveFloor room hLive
    exact ⟨he, he ▸ pv_withdraw_le_capital _ _ _ hBurnTotal⟩
  · rcases (do_ite_ok_iff ..).mp h with ⟨hc, h⟩ | ⟨hc, h⟩
    · (iterate 10 skipStep h)
      exact ⟨fun hz => absurd (hz ▸ hc) (by decide), fun hn => (exitGate h).2 hn⟩
    · exact ⟨fun _ => (exitGate h).1, fun hn => absurd (UInt64.pos_iff_ne_zero.mpr hn) hc⟩
theorem percolatorVault_deposit_withdraw_nav_bounds {input : Ptr} {s t : SvmState} :
    (handleDepositVault input s = .ok () t → DepositChecks input s) ∧
    (handleWithdrawVault input s = .ok () t → WithdrawChecks input s t) :=
  ⟨depositChecks, withdrawChecks⟩

end Vault

/-!
# Limit matcher fill gates and Core outflow companion
-/

section Limit
open Percolator.LimitMatcher
theorem continueOnFill {c : Prop} [Decidable c] {next : SolanaM Bool} {s t : SvmState}
    (h : (if c then pure false else next) s = .ok true t) : ¬ c ∧ next s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, bad⟩ | good
  · exact absurd ((pure_ok_iff ..).mp bad).1 (by decide)
  · exact good
theorem optionalFillChecks {p q r u : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable u]
    {next : SolanaM Bool} {s t : SvmState}
    (h : (if p then if q then pure false else if r then pure false else if u then pure false else next
      else next) s = .ok true t) : next s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · exact (continueOnFill (continueOnFill (continueOnFill h).2).2).2
  · exact h
private theorem stopDir {x : UInt8} {trig : Bool} {p q : Prop} [Decidable p] [Decidable q]
    {next : SolanaM Bool} {s t : SvmState} (ht : trig = false)
    (h : (if (!trig && !decide (if (x != 0) = true then p else q)) = true then pure false else next) s = .ok true t) :
    (x ≠ 0 → p) ∧ (¬ x ≠ 0 → q) := by
  obtain ⟨hf, _⟩ := continueOnFill h
  exact ⟨fun hb => Classical.not_not.mp fun hn => hf (by simp [hb, hn, ht]),
         fun hb => Classical.not_not.mp fun hn => hf (by simp [hb, hn, ht])⟩
open Lean Elab Tactic Meta in
local elab "cont_if " h:ident : tactic => withMainContext do
  let some (_, lhs, _) := (← instantiateMVars (← getLocalDeclFromUserName h.getId).type).eq? | throwError "ci"
  if (← whnfCore lhs.appFn!).isAppOf ``ite then
    evalTactic (← `(tactic| (obtain ⟨_, $h:ident⟩ := continueOnFill $h)))
  else throwError "ci: not ite"
theorem limitMatcher_stop_trigger_direction {book offer qOff idx now : UInt64} {s t : SvmState}
    (h : tryFillOrderSlot book offer qOff idx now s = .ok true t)
    (hu : s.readU8 (orderPtrAt book idx + OrdOff.flags) &&& OrdFlag.triggered = 0) :
    let order := orderPtrAt book idx
    let buy := s.readU8 (order + OrdOff.makerIsBuy) ≠ 0
    let mark := s.readU64 (offer + 32)
    let trigger := s.readU64 (order + OrdOff.triggerPrice)
    let kind := s.readU8 (order + OrdOff.orderType)
    (kind = OrdType.stopLoss → (buy → trigger ≤ mark) ∧ (¬ buy → mark ≤ trigger)) ∧
    (kind = OrdType.takeProfit → (buy → mark ≤ trigger) ∧ (¬ buy → trigger ≤ mark)) := by
  unfold tryFillOrderSlot at h
  repeat (first | svm_peel_step_ext h | cont_if h)
  skipStep h
  have h := optionalFillChecks h
  dsimp only
  constructor
  all_goals
    intro hT
    simp +decide only [hT, beq_self_eq_true, ↓reduceIte] at h
    exact stopDir (by simp [hu]) h
theorem limitMatcher_trailing_trigger_direction {book offer qOff idx now : UInt64} {s t : SvmState}
    (hSp : 16 ≤ s.stackSp.toNat)
    (h : tryFillOrderSlot book offer qOff idx now s = .ok true t)
    (hu : s.readU8 (orderPtrAt book idx + OrdOff.flags) &&& OrdFlag.triggered = 0) :
    let order := orderPtrAt book idx
    let buy := s.readU8 (order + OrdOff.makerIsBuy) ≠ 0
    let mark := s.readU64 (offer + 32)
    let trigger := s.readU64 (order + OrdOff.triggerPrice)
    let trailBps := s.readU64 (order + OrdOff.paramA)
    s.readU8 (order + OrdOff.orderType) = OrdType.trailingStop →
      ∃ delta : UInt64,
        delta.toNat = (trigger.toNat * trailBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ∧
        (buy → trigger + delta ≤ mark) ∧ (¬ buy → delta < trigger ∧ mark ≤ trigger - delta) := by
  unfold tryFillOrderSlot at h
  repeat (first | svm_peel_step_ext h | cont_if h)
  step h with _ s1 hMax
  have hSp1 : 8 ≤ s1.stackSp.toNat := by
    have ⟨_, _, hsp, _⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hMax
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hsp with hsp | hsp
    · rw [hsp]
      omega
    · rw [hsp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
      omega
  have h := optionalFillChecks h
  dsimp only
  intro hT
  simp +decide only [hT, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, h⟩ := continueOnFill h
  step h with delta s2 hDelta
  have ⟨h1, h2⟩ := stopDir (by simp [hu]) h
  exact ⟨delta, (Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hSp1 hDelta).2.1, h1, fun hb => by simpa using h2 hb⟩
/-- Untriggered stop/take-profit/trailing orders can only fill when their exact trigger condition holds
    (with trailing-stop `delta` equal to `⌈trigger * trailBps / BPS_DEN⌉`). -/
theorem tryFillOrderSlot_untriggered_stop_requires_trigger
    {book offer qOff idx now : UInt64} {s t : SvmState}
    (hSp : 16 ≤ s.stackSp.toNat)
    (h : tryFillOrderSlot book offer qOff idx now s = .ok true t)
    (hu : s.readU8 (orderPtrAt book idx + OrdOff.flags) &&& OrdFlag.triggered = 0) :
    let order := orderPtrAt book idx
    let buy := s.readU8 (order + OrdOff.makerIsBuy) ≠ 0
    let mark := s.readU64 (offer + 32)
    let trigger := s.readU64 (order + OrdOff.triggerPrice)
    let trailBps := s.readU64 (order + OrdOff.paramA)
    let kind := s.readU8 (order + OrdOff.orderType)
    (kind = OrdType.stopLoss → (buy → trigger ≤ mark) ∧ (¬ buy → mark ≤ trigger)) ∧
    (kind = OrdType.takeProfit → (buy → mark ≤ trigger) ∧ (¬ buy → trigger ≤ mark)) ∧
    (kind = OrdType.trailingStop →
      ∃ delta : UInt64,
        delta.toNat = (trigger.toNat * trailBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ∧
        (buy → trigger + delta ≤ mark) ∧ (¬ buy → delta < trigger ∧ mark ≤ trigger - delta)) :=
  ⟨(limitMatcher_stop_trigger_direction h hu).1, (limitMatcher_stop_trigger_direction h hu).2,
    limitMatcher_trailing_trigger_direction hSp h hu⟩

end Limit

section Core
open Percolator.Core Percolator.Core.VaultOps Percolator.Core.Kernels Percolator.Verify.TypedChainComposition
private instance (d : Ptr) (m v t : AccountView) : PureOp (checkDexVaultAndMint d m v t) := ⟨by pure_auto⟩
private theorem vaultKeys {d : Ptr} {mint vault tok : AccountView} {u : Unit} {s t : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok u t) : accKey s vault = readPubkey s (Dex.ptr_vaultPda d) := by
  unfold checkDexVaultAndMint at h
  svm_peel_ext_all h
  assumption
private theorem signedTail {rd gb : SolanaM UInt8} {f : UInt8 → UInt8 → SolanaM Unit} {s t : SvmState}
    (h : (rd >>= fun dec => gb >>= f dec) s = .ok () t) : ∃ dec bump st, f dec bump st = .ok () t :=
  let ⟨dec, _, _, h⟩ := (bind_ok_iff ..).mp h
  let ⟨bump, st, _, h⟩ := (bind_ok_iff ..).mp h
  ⟨dec, bump, st, h⟩
def SignedVaultTransfer (dex vault mint dest tok : AccountView) (amount : UInt64) (t : SvmState) : Prop :=
  ∃ (dec bump : UInt8) (beforeCpi : SvmState),
    LeanSVM.CPI.tokenTransferCheckedSigned tok vault mint dest vault amount dec
      TAG_DEX_VAULT dex.keyPtr bump beforeCpi = .ok () t
def CollateralSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (trail : Ptr)
        (count : UInt64) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict7Trail input PErr.aliasedAccounts s =
        .ok (dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (PortfolioHeader.ptr_owner subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let amount := s.readU64 (ix.ptr + 1)
      0 < amount ∧ SignedVaultTransfer dex vault mint dest tok amount t
def MarketVaultSigner (authPtr : Ptr → Ptr) (cashOff : Ptr) (input : Ptr) (s t : SvmState) : Prop :=
  ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
    VaultTransferAccs.unpack input s = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) s ∧
    s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    accKey s auth = readPubkey s (authPtr subject.dataPtr) ∧
    accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
    let amount := s.readU64 (ix.ptr + 1)
    0 < amount ∧ amount ≤ s.readU64 (subject.dataPtr + cashOff) ∧ SignedVaultTransfer dex vault mint dest tok amount t
abbrev InsuranceSigner := MarketVaultSigner Market.ptr_insuranceAuth Market.insuranceOff
def RewardSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      RewardTransferAccs.unpack input s = .ok (dex, subject, auth, mint, vault, dest, tok, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (Market.ptr_rewardRecipient subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let requested := s.readU64 (ix.ptr + 1)
      let available := s.readU64 (subject.dataPtr + Market.rewardAccruedOff)
      let amount := if (requested == 0) = true then available else requested
      0 < amount ∧ amount ≤ available ∧ SignedVaultTransfer dex vault mint dest tok amount t
abbrev BufferSigner := MarketVaultSigner Market.ptr_bufferAuth Market.bufferOff
local macro "peel_core" n:num pat:rcasesPat hp:ident h:ident : tactic => `(tactic| (
  obtain ⟨$pat, $hp, $h⟩ := bind_pureM_ok $h
  dsimp only at *
  svm_peel_ext_all $h
  (iterate $n skipStep $h)))
theorem core_outflow_ops_exhaustive {input : Ptr} {s t : SvmState} :
    (∀ {w : TypedWorld} (_handlers : WaveHandlers w) {log : List StepRec} {c c' : AccountDb},
      TypedChainTrace w log c c' → w.Inv c →
      ∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
        ∃ o : LiveOp, r.kind = .live o ∧
          (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25)) ∧
    (Core.dispatch input s = .ok () t →
      ∃ (o : LiveOp) (n : UInt64) (firstAcc : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
        parseIxOnly input s = .ok (n, firstAcc, ix, prog) s ∧
        s.readU8 ix.ptr = o.code ∧ o.handler input s = .ok () t ∧
        (o = .withdrawCollateral → CollateralSigner input s t) ∧ (o = .withdrawInsurance → InsuranceSigner input s t) ∧
        (o = .claimReward → RewardSigner input s t) ∧ (o = .withdrawBuffer → BufferSigner input s t)) := by
  refine ⟨fun {_} H {_ _ _} tr hi => typedChainTrace_no_unauthorized_outflow H tr hi, fun h => ?_⟩
  obtain ⟨o, n, firstAcc, ix, prog, st, hp, _, hop, hRun⟩ := dispatch_ok_exists_op h
  have hs := PureM.parseIxOnly input s _ st hp
  subst st
  have run (o' : LiveOp) (e : o = o') : o'.handler input s = .ok () t := e ▸ hRun
  refine ⟨o, n, firstAcc, ix, prog, hp, hop, hRun, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have h : handleWithdrawCollateral input s = .ok () t := run _ e
    unfold handleWithdrawCollateral at h
    peel_core 17 ⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog⟩ hp h
    exact ⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog, hp, ‹_›, ‹_›, vaultKeys ‹_›, ‹_›,
      signedTail h⟩
  · have h : handleWithdrawInsurance input s = .ok () t := run _ e
    unfold handleWithdrawInsurance Market.get_insurance at h
    peel_core 3 ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩ hp h
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, ‹_›, ‹_›, vaultKeys ‹_›, ‹_›, ‹_›, signedTail h⟩
  · have h : handleClaimReward input s = .ok () t := run _ e
    unfold handleClaimReward Market.get_rewardAccrued at h
    peel_core 3 ⟨dex, subject, auth, mint, vault, dest, tok, ix, prog⟩ hp h
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, ‹_›, ‹_›, vaultKeys ‹_›,
      by simpa [beq_iff_eq] using hg.1, by simpa [beq_iff_eq] using hg.2, signedTail h⟩
  · have h : handleWithdrawBuffer input s = .ok () t := run _ e
    unfold handleWithdrawBuffer Market.get_buffer at h
    peel_core 3 ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩ hp h
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, ‹_›, ‹_›, vaultKeys ‹_›, ‹_›, ‹_›, signedTail h⟩

end Core

end Percolator.Verify.AbstractCompanionSuite
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionSuite."
