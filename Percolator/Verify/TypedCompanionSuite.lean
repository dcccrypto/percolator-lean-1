import Percolator.LimitMatcher
import Percolator.OracleAmmMatcher
import Percolator.PercolatorVault
import Percolator.Core.Dispatch
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedPvPostOracle
import LeanSVM.Verify
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.Hygiene

/-!
# Compiled companion handler specifications
-/

namespace Percolator.Verify.TypedCompanionSuite

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Verify.SvmPeel LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.MathAuto
open LeanSVM.Math LeanSVM.Verify.MathSpecs

local macro "pure_auto" : tactic => `(tactic| repeat (first
  | exact PureM.pure _ | exact PureM.require _ _ | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _
  | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _ | exact PureM.pubkeyEq _ _ | exact PureM.dataLen _
  | exact PureM.isWritable _ | exact PureM.numAccounts _ | exact PureM.skipAccounts _ _
  | exact PureM.parseStrict7 _ _ | exact PureM.nextCursor _ | exact PureM.isExecutable _
  | exact PureM.requireNonDup _ _ | refine PureM.bind ?_ fun _ => ?_))

instance (a : AccountView) : PureOp (AccountView.nextCursor a) := ⟨PureM.nextCursor a⟩
instance (a : AccountView) : PureOp (AccountView.isExecutable a) := ⟨PureM.isExecutable a⟩
instance (i e : Ptr) : PureOp (parseStrict7Trail i e) :=
  ⟨by unfold parseStrict7Trail
      refine PureM.bind (PureM.numAccounts i) fun _ => PureM.bind (PureM.require _ _) fun _ =>
        PureM.bind (PureM.nextCursor _) fun _ => PureM.bind (PureM.nextCursor _) fun _ =>
        PureM.bind (PureM.nextCursor _) fun _ => PureM.bind (PureM.nextCursor _) fun _ =>
        PureM.bind (PureM.nextCursor _) fun _ => PureM.bind (PureM.nextCursor _) fun _ =>
        PureM.bind (PureM.nextCursor _) fun _ => PureM.bind (PureM.skipAccounts _ _) fun _ =>
        PureM.bind (PureM.rawLoadU64 _) fun _ =>
        PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.requireNonDup _ _) fun _ =>
        PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.requireNonDup _ _) fun _ =>
        PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.requireNonDup _ _) fun _ =>
        PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.pure _⟩
instance (a : AccountView) : PureOp (PercolatorVault.requireNonDup a) :=
  ⟨by unfold PercolatorVault.requireNonDup; pure_auto⟩
instance (v : AccountView) (p : Ptr) : PureOp (PercolatorVault.checkPvVault v p) :=
  ⟨by unfold PercolatorVault.checkPvVault; pure_auto⟩
instance (t : AccountView) : PureOp (PercolatorVault.checkSplTokenProg t) :=
  ⟨by unfold PercolatorVault.checkSplTokenProg; pure_auto⟩
instance (p : Ptr) : PureOp (PercolatorVault.checkSplTokenOwnerPtr p) :=
  ⟨by unfold PercolatorVault.checkSplTokenOwnerPtr; pure_auto⟩
instance (t : AccountView) : PureOp (Core.Kernels.checkTokenProg t) :=
  ⟨by unfold Core.Kernels.checkTokenProg; pure_auto⟩
instance (p : Ptr) : PureOp (Core.Kernels.pubkeyIsZero p) := ⟨by unfold Core.Kernels.pubkeyIsZero; pure_auto⟩
instance (i : Ptr) : PureOp (Core.VaultOps.VaultTransferAccs.unpack i) :=
  ⟨by unfold Core.VaultOps.VaultTransferAccs.unpack
      exact PureM.bind (PureM.parseStrict7 _ _) fun x => PureM.pure x⟩
instance (i : Ptr) : PureOp (Core.VaultOps.RewardTransferAccs.unpack i) :=
  ⟨by unfold Core.VaultOps.RewardTransferAccs.unpack
      exact PureM.bind (PureM.parseStrict7 _ _) fun x => PureM.pure x⟩

private theorem bind_reqSigner_ok {β : Type} {a : AccountView} {f : Unit → SolanaM β} {r : β} {s t : SvmState}
    (h : (AccountView.requireSigner a >>= f) s = .ok r t) :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r t := by
  obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSig, rfl⟩ := (requireSigner_ok_iff ..).mp h1; exact ⟨hSig, h2⟩

private theorem bind_reqWritable_ok {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β}
    {r : β} {s t : SvmState} (h : (AccountView.requireWritable a err >>= f) s = .ok r t) :
    s.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ f () s = .ok r t := by
  obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hW, rfl⟩ := (requireWritable_ok_iff ..).mp h1; exact ⟨hW, h2⟩

open Lean Elab Tactic Meta in
private def betaHypRoot (h : TSyntax `ident) : TacticM Unit := withMainContext do
  let fvar ← getFVarId h
  let ty ← instantiateMVars (← inferType (mkFVar fvar))
  let some (_, lhs, rhs) := ty.eq? | return ()
  let newLhs := mkApp (← whnfCore lhs.appFn!) lhs.appArg!
  replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq fvar (← mkEq newLhs rhs)]

open Lean Elab Tactic Meta in
local elab "pk " h:ident : tactic => withMainContext do
  let some (_, lhs0, _) := (← instantiateMVars (← getLocalDeclFromUserName h.getId).type).eq? | throwError "pk"
  let mut a ← whnfCore lhs0.appFn!
  if a.getAppFn.constName?.any (fun n => ((toString n).splitOn "match_").length > 1) then
    a := (← unfoldDefinition? a).getD a
    a ← whnfCore a
  let gLemmas : List (Name × Bool × Name) := [
    (``LeanSVM.SolanaM.require, true, ``SvmPeel.bind_require_ok),
    (``LeanSVM.checkedAdd64, false, ``SvmPeel.bind_checkedAdd64_ok),
    (``LeanSVM.checkedSub64, false, ``SvmPeel.bind_checkedSub64_ok),
    (``LeanSVM.AccountView.requireSigner, false, ``bind_reqSigner_ok),
    (``LeanSVM.AccountView.requireWritable, false, ``bind_reqWritable_ok),
    (``LeanSVM.requireKeyEq, false, ``PeelFrameAuto.bind_requireKeyEq_ok),
    (``LeanSVM.requireKeyNe, false, ``PeelFrameAuto.bind_requireKeyNe_ok),
    (``LeanSVM.Verify.checkSigner, false, ``PeelFrameAuto.bind_checkSigner_ok),
    (``LeanSVM.Verify.checkWritable, false, ``PeelFrameAuto.bind_checkWritable_ok),
    (``LeanSVM.Verify.checkOwned, false, ``PeelFrameAuto.bind_checkOwned_ok),
    (``LeanSVM.Verify.checkOwnedMagic, false, ``PeelFrameAuto.bind_checkOwnedMagic_ok),
    (``LeanSVM.Verify.checkMagic, false, ``PeelFrameAuto.bind_checkMagic_ok),
    (``LeanSVM.Verify.checkUninit, false, ``PeelFrameAuto.bind_checkUninit_ok),
    (``LeanSVM.Verify.checkUninitErr, false, ``PeelFrameAuto.bind_checkUninitErr_ok),
    (``LeanSVM.Verify.readIxTag, false, ``PeelFrameAuto.bind_readIxTag_ok),
    (``LeanSVM.Verify.readIxU8, false, ``PeelFrameAuto.bind_readIxU8_ok),
    (``LeanSVM.Verify.readIxU64, false, ``PeelFrameAuto.bind_readIxU64_ok),
    (``LeanSVM.CPI.checkSystemProg, false, ``PeelFrameAuto.bind_checkSystemProg_ok),
    (``LeanSVM.CPI.checkTokenProg, false, ``PeelFrameAuto.bind_checkTokenProg_ok),
    (``LeanSVM.CPI.checkTokenOr2022Prog, false, ``PeelFrameAuto.bind_checkTokenOr2022Prog_ok)]
  let vLemmas : List (Name × Name) := [
    (``LeanSVM.loadU8, ``SvmPeel.bind_loadU8_ok), (``LeanSVM.loadU16, ``SvmPeel.bind_loadU16_ok),
    (``LeanSVM.loadU32, ``SvmPeel.bind_loadU32_ok), (``LeanSVM.loadU64, ``SvmPeel.bind_loadU64_ok),
    (``LeanSVM.rawLoadU8, ``SvmPeel.bind_rawLoadU8_ok), (``LeanSVM.rawLoadU16, ``SvmPeel.bind_rawLoadU16_ok),
    (``LeanSVM.rawLoadU32, ``SvmPeel.bind_rawLoadU32_ok), (``LeanSVM.rawLoadU64, ``SvmPeel.bind_rawLoadU64_ok),
    (``LeanSVM.storeU8, ``SvmPeel.bind_storeU8_ok), (``LeanSVM.storeU16, ``SvmPeel.bind_storeU16_ok),
    (``LeanSVM.storeU32, ``SvmPeel.bind_storeU32_ok), (``LeanSVM.storeU64, ``SvmPeel.bind_storeU64_ok),
    (``LeanSVM.rawStoreU8, ``SvmPeel.bind_rawStoreU8_ok), (``LeanSVM.rawStoreU16, ``SvmPeel.bind_rawStoreU16_ok),
    (``LeanSVM.rawStoreU32, ``SvmPeel.bind_rawStoreU32_ok), (``LeanSVM.rawStoreU64, ``SvmPeel.bind_rawStoreU64_ok),
    (``LeanSVM.AccountView.dataLen, ``SvmPeel.bind_dataLen_ok),
    (``LeanSVM.AccountView.isSigner, ``SvmPeel.bind_isSigner_ok),
    (``LeanSVM.AccountView.isWritable, ``SvmPeel.bind_isWritable_ok),
    (``LeanSVM.pubkeyEq, ``SvmPeel.bind_pubkeyEq_ok),
    (``LeanSVM.Verify.PeelFrameAuto.pubkeyIsZero, ``PeelFrameAuto.bind_pubkeyIsZero_ok),
    (``LeanSVM.Verify.loadPubkeyAt, ``PeelFrameAuto.bind_loadPubkeyAt_ok),
    (``LeanSVM.AccountView.readDataU8, ``PeelFrameAuto.bind_readDataU8_ok),
    (``LeanSVM.AccountView.readDataU32, ``PeelFrameAuto.bind_readDataU32_ok),
    (``LeanSVM.AccountView.readDataU64, ``PeelFrameAuto.bind_readDataU64_ok)]
  let pureHeads : List Name := [
    ``LeanSVM.AccountView.nextCursor, ``LeanSVM.AccountView.isExecutable, ``LeanSVM.AccountView.requireNonDup,
    ``LeanSVM.Verify.parseStrict7Trail, ``LeanSVM.Verify.checkExecutable,
    ``LeanSVM.Input.parseIxOnly, ``LeanSVM.Input.parseStrict1, ``LeanSVM.Input.parseStrict2,
    ``LeanSVM.Input.parseStrict3, ``LeanSVM.Input.parseStrict7, ``LeanSVM.Input.parseStrict8,
    ``Percolator.PercolatorVault.requireNonDup, ``Percolator.PercolatorVault.checkPvVault,
    ``Percolator.PercolatorVault.checkSplTokenProg, ``Percolator.PercolatorVault.checkSplTokenOwnerPtr,
    ``Percolator.Core.Kernels.checkTokenProg, ``Percolator.Core.Kernels.pubkeyIsZero,
    ``Percolator.Core.VaultOps.VaultTransferAccs.unpack, ``Percolator.Core.VaultOps.RewardTransferAccs.unpack]
  if a.isAppOf ``Bind.bind && a.getAppArgs.size ≥ 5 then
    let m := a.getAppArgs[4]!
    let head := m.getAppFn.constName?.getD .anonymous
    if let some (_, isReq, n) := gLemmas.find? (·.1 == head) then
      let l := mkIdent n; let hg := mkIdent `hg
      evalTactic (← `(tactic| (replace $h:ident := $l $h; obtain ⟨$hg:ident, $h:ident⟩ := $h)))
      if isReq then evalTactic (← `(tactic| svm_norm_guard $hg))
    else if let some (_, n) := vLemmas.find? (·.1 == head) then
      let l := mkIdent n; evalTactic (← `(tactic| replace $h:ident := $l $h))
    else if head ∈ pureHeads then
      evalTactic (← `(tactic| (replace $h:ident := SvmPeel.bind_pureM_ok $h; obtain ⟨_, _, $h:ident⟩ := $h)))
    else if m.isAppOf ``ite && m.getAppArgs.size ≥ 5 &&
        m.getAppArgs[3]!.getAppFn.constName? == some ``LeanSVM.SolanaM.require then
      let hg := mkIdent `hg
      evalTactic (← `(tactic| (replace $h:ident := SvmPeel.bind_ite_require_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h)))
    else throwError "pk: {head}"
    betaHypRoot h
  else if a.isAppOf ``ite && a.getAppArgs.size ≥ 5 then
    let tArm := a.getAppArgs[3]!
    if tArm.isAppOf ``Bind.bind && tArm.getAppArgs.size ≥ 5 &&
        tArm.getAppArgs[4]!.getAppFn.constName? == some ``LeanSVM.SolanaM.require then
      let hg := mkIdent `hg
      evalTactic (← `(tactic| (replace $h:ident := SvmPeel.ite_jp_require_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h)))
      evalTactic (← `(tactic| svm_norm_guard $hg))
      betaHypRoot h
    else throwError "pk: ite"
  else throwError "pk: not bind/ite"

local macro "pks " h:ident : tactic => `(tactic| repeat pk $h)
local macro "step " h:ident " with " v:rcasesPat st:rcasesPat hr:rcasesPat : tactic =>
  `(tactic| obtain ⟨$v, $st, $hr, $h⟩ := (bind_ok_iff ..).mp $h)
local macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)

private theorem readIf {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {x y : α}
    {next : α → SolanaM β} {s t : SvmState} {v : β}
    (ha : ∀ a' st, a s = .ok a' st → a' = x ∧ st = s) (hb : ∀ b' st, b s = .ok b' st → b' = y ∧ st = s)
    (h : (if c then a >>= next else b >>= next) s = .ok v t) : next (if c then x else y) s = .ok v t := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h ⊢ <;>
    (obtain ⟨_, _, r, t⟩ := (bind_ok_iff ..).mp h; obtain ⟨e1, e2⟩ := (by first | exact ha _ _ r | exact hb _ _ r);
     exact e1 ▸ e2 ▸ t)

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
  unfold handlePlaceOrder at h; obtain ⟨⟨book, owner, ix, prog⟩, hp, h⟩ := bind_pureM_ok h; pks h
  exact ⟨book, owner, ix, prog, hp, ‹_›, ‹_›, ‹_›, ‹_›⟩

private def sysvarInstructionsId : Pubkey :=
  { w0 := SYSVAR_IX_W0, w1 := SYSVAR_IX_W1, w2 := SYSVAR_IX_W2, w3 := SYSVAR_IX_W3 }

private theorem checkCallerIsPercolatorTradeWithMatcher_ok
    {ctx sysvarAcc lpPfl : AccountView} {percolatorProgPtr dexPtr : Ptr} {s s' : SvmState}
    (h : LimitMatcher.checkCallerIsPercolatorTradeWithMatcher
      ctx sysvarAcc lpPfl percolatorProgPtr dexPtr s = .ok () s') :
    let sysLen   := s.readU64 (sysvarAcc + ABI.accDataLenOffset)
    let sysData  := AccountView.dataPtr sysvarAcc
    let curIdx   := (s.readU16 (sysData + (sysLen - 2))).toUInt64
    let ixStart  := (s.readU16 (sysData + (2 + curIdx * 2))).toUInt64
    let p        := sysData + ixStart
    let numAccs  := (s.readU16 (p + 0)).toUInt64
    let accBytes := numAccs * 33
    s' = s ∧ accKey s sysvarAcc = sysvarInstructionsId ∧ 8 ≤ numAccs.toNat ∧ numAccs.toNat ≤ 64 ∧
    readPubkey s (p + 3) = readPubkey s dexPtr ∧ readPubkey s (p + 102) = accKey s lpPfl ∧
    readPubkey s (p + 168) = accKey s ctx ∧
    readPubkey s (p + 2 + accBytes) = readPubkey s percolatorProgPtr ∧
    20 ≤ (s.readU16 (p + (34 + accBytes))).toUInt64.toNat ∧
    s.readU8 (p + (36 + accBytes)) = IxOp.tradeWithMatcher := by
  unfold LimitMatcher.checkCallerIsPercolatorTradeWithMatcher at h
  pks h; rename_i hSysKeyB _ _ _ hNumAccsB _ hDex hLp hCtx hProg
  obtain ⟨hTopOpB, hEqS⟩ := (do_require_ok_iff ..).mp h
  rcases hSysKeyB with ⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩; rw [u64_add_0] at hw0
  have hSysKey : accKey s sysvarAcc = sysvarInstructionsId := by
    unfold accKey readPubkey sysvarInstructionsId; rw [hw0, hw1, hw2, hw3]
  exact ⟨hEqS, hSysKey, le_iff_toNat.mp hNumAccsB.1, le_iff_toNat.mp hNumAccsB.2,
    hDex, hLp, hCtx, hProg, le_iff_toNat.mp hg, beq_iff_eq.mp hTopOpB⟩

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
  obtain ⟨⟨ctx, sysvarIx, lpPfl, ix, progId⟩, hP, k⟩ := bind_pureM_ok h; pks k
  rename_i _ hOwn hDL hMag hPau hLpOwn hLpLen hLpMag hLpDex hLpOwner
  have hLpCtx := hg
  step k with _ _ hCaller
  have ⟨_, hSysKey, _, _, hTopDex, hTopLp, hTopCtx, hTopProg, _, hTopOp⟩ :=
    checkCallerIsPercolatorTradeWithMatcher_ok hCaller
  clear h k hCaller
  exact ⟨ctx, sysvarIx, lpPfl, ix, progId, hP, hOwn, hDL, hMag, hPau, hLpOwn, hLpLen, hLpMag,
    hLpDex, hLpOwner, hLpCtx, hSysKey, hTopDex, hTopLp, hTopCtx, hTopProg, hTopOp⟩

private theorem u64_min_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  by_cases h : a < b <;> simp only [h, ↓reduceIte] <;> u64_arith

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
    by_cases hb : 0 < bps <;> simp only [hb, ↓reduceIte] at h
    · step h with rawSlip st hSlip
      have hn : bps ≠ 0 := by intro e; subst e; exact (by decide : ¬ (0 : UInt64) > 0) hb
      have ⟨_, he, hs, hm⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (room hn) hSlip
      exact ⟨rawSlip, st, he, fun hz => (hn hz).elim, hs, hm, h⟩
    · step h with _ _ hp; obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hn : bps = 0 := eq_iff_toNat.mpr (by
        have := Nat.le_of_not_lt fun x => hb (lt_iff_toNat.mpr (h0 ▸ x)); rw [h0]; omega)
      exact ⟨0, _, by simp [hn], fun _ => rfl, Or.inl rfl, fun _ _ => rfl, h⟩
  let slip := if rawSlip < maxDelta then rawSlip else maxDelta
  have hSlipNat : slip.toNat = min (mark.toNat * bps.toNat / BPS_DEN.toNat) maxDelta.toNat :=
    hSlip ▸ u64_min_toNat _ _
  have if_pure (c : Prop) [Decidable c] (a b : UInt64) :
      (if c then (pure a : SolanaM UInt64) else pure b) = pure (if c then a else b) := by split <;> rfl
  obtain ⟨raw, he, hTail'⟩ : ∃ raw : UInt64,
      raw.toNat = (if buy then mark.toNat + slip.toNat else max 1 (mark.toNat - slip.toNat)) ∧
      ((if (limit == 0) = true then pure raw
        else if buy = true then if raw ≤ limit then pure raw else if mark ≤ limit then pure limit else pure 0
        else if raw ≥ limit then pure raw else if mark ≥ limit then pure limit else pure 0) :
          SolanaM UInt64) st = .ok price t := by
    cases hb : buy <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
    · obtain ⟨_, _, hp, hT0⟩ := (bind_ok_iff ..).mp hTail; obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      refine ⟨_, ?_, hT0⟩; by_cases hc : slip < mark
      · have hn := lt_iff_toNat.mp hc
        rw [ite_eq_left hc, toNat_sub_eq (Nat.le_of_lt hn), Nat.max_eq_right (by omega)]
      · have hn := Nat.le_of_not_lt fun x => hc (lt_iff_toNat.mpr x)
        rw [ite_eq_right hc, Nat.sub_eq_zero_of_le hn]; rfl
    · obtain ⟨raw0, st0, hAdd, hT0⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨he, _, rfl⟩ := checkedAdd64_lift hAdd; exact ⟨raw0, he, hT0⟩
  simp only [if_pure] at hTail'; obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp hTail'
  refine ⟨?_, hZero, hSp, hMem⟩; rw [← hSlipNat, ← he, hPrice]
  simp only [beq_iff_eq, ge_iff_le, le_iff_toNat]; repeat (first | split | rfl)

private theorem continueOnFill {c : Prop} [Decidable c] {next : SolanaM Bool} {s t : SvmState}
    (h : (if c then pure false else next) s = .ok true t) : ¬ c ∧ next s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, bad⟩ | good
  · exact absurd ((pure_ok_iff ..).mp bad).1 (by decide)
  · exact good

private theorem optionalFillChecks {p q r u : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable u]
    {next : SolanaM Bool} {s t : SvmState}
    (h : (if p then if q then pure false else if r then pure false else if u then pure false else next
      else next) s = .ok true t) : next s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · exact (continueOnFill (continueOnFill (continueOnFill h).2).2).2
  · exact h

private theorem stopDir {b : Bool} {p q : Prop} [Decidable p] [Decidable q]
    {next : SolanaM Bool} {s t : SvmState}
    (h : (if (!decide (if b = true then p else q)) = true then pure false else next) s = .ok true t) :
    (b ≠ false → p) ∧ (b = false → q) := by
  obtain ⟨hf, _⟩ := continueOnFill h
  exact ⟨fun hb => Classical.not_not.mp fun hn => hf (by simp [hb, hn]),
         fun hb => Classical.not_not.mp fun hn => hf (by simp [hb, hn])⟩

open Lean Elab Tactic Meta in
local elab "cont_if " h:ident : tactic => withMainContext do
  let some (_, lhs, _) := (← instantiateMVars (← getLocalDeclFromUserName h.getId).type).eq? | throwError "ci"
  if (← whnfCore lhs.appFn!).isAppOf ``ite then
    evalTactic (← `(tactic| (obtain ⟨_, $h:ident⟩ := continueOnFill $h)))
  else throwError "ci: not ite"

local macro "stop_peel " h:ident : tactic => `(tactic| repeat (first | pk $h | cont_if $h))

theorem limitMatcher_stop_trigger_direction {book offer qOff idx now : UInt64} {s t : SvmState}
    (h : tryFillOrderSlot book offer qOff idx now s = .ok true t) :
    let order := orderPtrAt book idx; let buy := s.readU8 (order + OrdOff.makerIsBuy) ≠ 0
    let mark := s.readU64 (offer + 32); let trigger := s.readU64 (order + OrdOff.triggerPrice)
    let kind := s.readU8 (order + OrdOff.orderType)
    (kind = OrdType.stopLoss → (buy → trigger ≤ mark) ∧ (¬ buy → mark ≤ trigger)) ∧
    (kind = OrdType.takeProfit → (buy → mark ≤ trigger) ∧ (¬ buy → trigger ≤ mark)) := by
  unfold tryFillOrderSlot at h; stop_peel h; skipStep h; have h := optionalFillChecks h; dsimp only
  have hL1 : (OrdType.stopLoss == OrdType.limit) = false := by decide
  have hL2 : (OrdType.takeProfit == OrdType.limit) = false := by decide
  have hL3 : (OrdType.takeProfit == OrdType.stopLoss) = false := by decide
  constructor <;> intro hT <;>
    (simp only [hT, hL1, hL2, hL3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h;
     have ⟨h1, h2⟩ := stopDir h;
     exact ⟨fun hb => h1 (by simpa [bne_iff_ne] using hb),
            fun hb => h2 (Bool.eq_false_iff.mpr fun hc => hb (bne_iff_ne.mp hc))⟩)

end Limit

section Amm
open OracleAmmMatcher OracleAdapter

private theorem amm_trailing_stores_readback (d execPrice fillQty reqSeq : UInt64) (s0 s' : SvmState)
    (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (hTail : (do storeU64 d AmmOff.quotesBase execPrice; storeU64 d (AmmOff.quotesBase + 8) fillQty
                 storeU32 d AmmOff.magic MAGIC_MRET; storeU32 d AmmOff.status 0
                 storeU64 d AmmOff.seq reqSeq) s0 = .ok () s') :
    s'.readU64 (d + AmmOff.quotesBase) = execPrice ∧ s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty := by
  simp only [bind_ok_iff, storeU64_ok_iff, storeU32_ok_iff] at hTail
  rcases hTail with ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl⟩
  have hOff (o : UInt64) (n : Nat) (hn : o.toNat = n) (hle : n + 8 ≤ 32) :
      (d + o).toNat = d.toNat + n := hn ▸ toNat_add_eq (by omega)
  have h0 : (d + AmmOff.magic).toNat = d.toNat := by change (d + 0).toNat = d.toNat; rw [u64_add_0]
  have h4 := hOff AmmOff.status 4 rfl (by omega); have h8 := hOff AmmOff.seq 8 rfl (by omega)
  have h16 := hOff AmmOff.quotesBase 16 rfl (by omega); have h24 := hOff (AmmOff.quotesBase + 8) 24 rfl (by omega)
  have h8k : (8 : UInt64).toNat = 8 := rfl
  have hdisj (s : SvmState) (a b : UInt64) (v : UInt32) (ha : a.toNat + 4 ≤ 2 ^ 64)
      (hb : b.toNat + 8 ≤ 2 ^ 64) (hd : a.toNat + 4 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
      (s.writeU32 a v).readU64 b = s.readU64 b :=
    readU64_eq_of_memEqRange hb (memEqRange_of_memEqOutside_span (fun x hx => mem_writeU32_outside s a x v ha hx) hd)
  constructor <;> rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
    hdisj _ _ _ _ (by omega) (by omega) (by omega), hdisj _ _ _ _ (by omega) (by omega) (by omega)]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      SvmState.readU64_writeU64_same]
  · exact SvmState.readU64_writeU64_same ..

private theorem amm_jp_readback {c c2 c3 : Prop} [Decidable c] [Decidable c2] [Decidable c3]
    {P A B C D E F G H I2 J2 K2 : SolanaM Unit}
    (d execPrice fillQty reqSeq : UInt64) (s0 s' : SvmState) (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (h : (let tail : SolanaM Unit := do
            storeU64 d AmmOff.quotesBase execPrice; storeU64 d (AmmOff.quotesBase + 8) fillQty
            storeU32 d AmmOff.magic MAGIC_MRET; storeU32 d AmmOff.status 0; storeU64 d AmmOff.seq reqSeq
          SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams >>= fun _ =>
          P >>= fun _ =>
          if c then (A >>= fun _ => B >>= fun _ => C >>= fun _ => D >>= fun _ => E >>= fun _ => F >>= fun _ => tail)
          else if c2 then (G >>= fun _ => tail)
          else if c3 then (H >>= fun _ => I2 >>= fun _ => J2 >>= fun _ => K2 >>= fun _ => tail)
          else tail) s0 = .ok () s') :
    s'.readU64 (d + AmmOff.quotesBase) = execPrice ∧ s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
    0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat := by
  obtain ⟨hPB, h⟩ := SvmPeel.bind_require_ok h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hPB
  skipStep h
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · iterate 6 skipStep h
    have ⟨h1, h2⟩ := amm_trailing_stores_readback d execPrice fillQty reqSeq _ s' hdNW h; exact ⟨h1, h2, hPB.1, hPB.2⟩
  · by_cases hc2 : c2 <;> simp only [hc2, ↓reduceIte] at h
    · skipStep h; have ⟨h1, h2⟩ := amm_trailing_stores_readback d execPrice fillQty reqSeq _ s' hdNW h
      exact ⟨h1, h2, hPB.1, hPB.2⟩
    · by_cases hc3 : c3 <;> simp only [hc3, ↓reduceIte] at h
      · iterate 4 skipStep h
        have ⟨h1, h2⟩ := amm_trailing_stores_readback d execPrice fillQty reqSeq _ s' hdNW h
        exact ⟨h1, h2, hPB.1, hPB.2⟩
      · have ⟨h1, h2⟩ := amm_trailing_stores_readback d execPrice fillQty reqSeq _ s' hdNW h
        exact ⟨h1, h2, hPB.1, hPB.2⟩

private theorem peel_if_req_jp {β : Type} {c p : Bool} {e : UInt64} {f : Unit → SolanaM β}
    {s s' : SvmState} {r : β} (h : (if c = true then SolanaM.require p e >>= f else f ()) s = .ok r s') :
    (c = true → p = true) ∧ f () s = .ok r s' := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨fun hc => (by cases hc), h⟩
  · obtain ⟨hp, h'⟩ := SvmPeel.bind_require_ok h; exact ⟨fun _ => hp, h'⟩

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

private theorem rH {α β : Type} {next : α → SolanaM β} {x : α} {v : β} {s t : SvmState}
    (h : next x s = .ok v t) : ∃ y st, next y st = .ok v t := ⟨x, s, h⟩
private theorem rS {α β : Type} {m : SolanaM α} {next : α → SolanaM β} {s t : SvmState} {v : β}
    (h : (m >>= next) s = .ok v t) : ∃ x st, next x st = .ok v t := by step h with x st _; exact ⟨x, st, h⟩
private theorem rB {α β γ : Type} {m : SolanaM α} {f : α → SolanaM β} {next : γ → SolanaM β}
    {s t : SvmState} {v : β} (cont : ∀ x st, f x st = .ok v t → ∃ y st', next y st' = .ok v t)
    (h : (m >>= f) s = .ok v t) : ∃ y st, next y st = .ok v t := by step h with x st _; exact cont x st h
private theorem rI {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM β} {next : α → SolanaM β}
    {s t : SvmState} {v : β} (yes : a s = .ok v t → ∃ x st, next x st = .ok v t)
    (no : b s = .ok v t → ∃ x st, next x st = .ok v t)
    (h : (if c then a else b) s = .ok v t) : ∃ x st, next x st = .ok v t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩; exact yes h; exact no h
private theorem rT {α β γ : Type} {join : α → SolanaM β} {next : γ → SolanaM β} {t : SvmState} {v : β}
    (h : ∃ x st, join x st = .ok v t) (cont : ∀ x st, join x st = .ok v t → ∃ y st', next y st' = .ok v t) :
    ∃ y st, next y st = .ok v t := let ⟨x, st, run⟩ := h; cont x st run
private theorem rCI {c : Prop} [Decidable c] {a next : SolanaM Unit} {s t : SvmState}
    (yes : a s = .ok () t → ∃ st, next st = .ok () t) (h : (if c then a else next) s = .ok () t) :
    ∃ st, next st = .ok () t := by rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩; exact yes h; exact ⟨s, h⟩

private theorem skipVolume {c stale prior : Prop} [Decidable c] [Decidable stale] [Decidable prior]
    {decay sample : SolanaM UInt64} {cap : UInt64 → UInt64} {combine : UInt64 → UInt64 → UInt64}
    {next : UInt64 → SolanaM Unit} {s t : SvmState}
    (h : (if c then
      let stepSample := fun dec =>
        let finish := fun inst => pure (combine dec inst) >>= next
        if prior then sample >>= (fun x => pure (cap x) >>= finish) else pure 0 >>= finish
      if stale then pure 0 >>= stepSample else decay >>= stepSample
      else pure 0 >>= next) s = .ok () t) : ∃ x st, next x st = .ok () t :=
  rI (fun h => rT (rI rS rS h) fun _ _ h => rT (rI (rB fun _ _ => rS) rS h) fun _ _ => rS) rS h

private theorem findPflLegSlotLoop_pure (fData mid i : UInt64) :
    PureM (OracleAmmMatcher.findPflLegSlotLoop fData mid i) := by
  intro s r s' h; unfold OracleAmmMatcher.findPflLegSlotLoop at h
  by_cases hi : i < MAX_LEGS <;> simp only [hi, ↓reduceDIte] at h
  · pks h
    by_cases hm : ((s.readU8 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.active) != 0 &&
        s.readU64 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.marketId) == mid) = true)
    · simp only [hm, ↓reduceIte] at h; exact ((pure_ok_iff ..).mp h).2
    · simp only [hm] at h; exact findPflLegSlotLoop_pure fData mid (i + 1) _ r s' h
  · exact ((pure_ok_iff ..).mp h).2
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by
  have hMax : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have hLt : i.toNat < 8 := hMax ▸ lt_iff_toNat.mp hi
  have := toNat_add_eq (a := i) (b := 1) (by omega); omega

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

private theorem ammQuoteFacts
    {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
    {mode takerLong ramp : UInt8} {s t : SvmState} (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
    (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
      mode takerLong ramp s = .ok () t) :
    ∃ afterConfidence, AmmFeedAccepted slot feed afterConfidence ∧
      AmmQuoteBounds d slot portfolio mid maxQty mark maxMove mode takerLong s t afterConfidence := by
  unfold oracleAmmQuoteBody at h
  obtain ⟨invSlot, hSlot, h⟩ := bind_pureM_ok h
  have h := readIf (fun _ _ h => do_readU8_ok h) (fun _ _ h => (pure_ok_iff ..).mp h) h
  have h := readIf (fun _ _ h => do_readU64_ok h) (fun _ _ h => (pure_ok_iff ..).mp h) h
  pks h; obtain ⟨⟨clockSlot, clockTs⟩, beforeParse, hClock, h⟩ := (bind_ok_iff ..).mp h
  pks h; obtain ⟨⟨feedPrice, confidence⟩, afterParse, hFeed, h⟩ := (bind_ok_iff ..).mp h
  step h with maxConfidence maxFillState hMaxConf; pk h
  refine ⟨maxFillState, ⟨s, beforeParse, afterParse, clockSlot, clockTs,
    feedPrice, confidence, maxConfidence, hClock, hFeed, hMaxConf, hg⟩, ?_⟩
  as_aux_lemma =>
  (iterate 4 pk h); obtain ⟨confPad, deltaState, h⟩ := rI rS rS h
  step h with delta afterDelta hDelta; step h with hi bandState hHi
  have hHiNat := (checkedAdd64_lift hHi).1
  have hDeltaNat (hr : 8 ≤ deltaState.stackSp.toNat) := (Math.mulDiv64_ok_spec _ _ _ _ _ _ hr hDelta).2.1
  refine ⟨invSlot, deltaState, afterDelta, delta, hSlot, hDelta, ?_⟩; dsimp only
  (iterate 2 pk h)
  as_aux_lemma =>
  obtain ⟨_, h⟩ := rCI (fun h => by obtain ⟨_, _, _, h⟩ := (bind_ok_iff (m := loadU64 _ _) ..).mp h
                                    (iterate 4 skipStep h); exact ⟨_, h⟩) h
  (iterate 5 pk h)
  as_aux_lemma =>
  obtain ⟨_, _, h⟩ := skipVolume (cap := fun x => if x < BPS_DEN * VOL_SUB_SCALE then x else BPS_DEN * VOL_SUB_SCALE)
    (combine := fun dec inst => if dec + inst < BPS_DEN * VOL_SUB_SCALE then dec + inst
      else BPS_DEN * VOL_SUB_SCALE) h
  as_aux_lemma =>
  obtain ⟨_, _, h⟩ := rI (fun h => rT (rI rS (rI (rB fun _ _ => rS) (rB fun _ _ => rS)) h)
    fun _ _ => rI (rB fun _ _ => rI rS rS) rS) rS h
  as_aux_lemma =>
  let buying : Bool := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
  let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
  let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
  let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
  let reducing : Bool :=
    (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)
  let maxFill := maxFillState.readU64 (slot + AmmSlotOff.maxFillQty)
  let raw := if maxQty < maxFill then maxQty else maxFill
  have hRaw : raw.toNat = min maxQty.toNat maxFill.toNat := u64_min_toNat _ _
  have hLo : (if mark > delta then mark - delta else 1).toNat =
      if delta.toNat < mark.toNat then mark.toNat - delta.toNat else 1 := by
    by_cases hc : delta < mark <;> simp only [hc, ↓reduceIte]
    · have hn := lt_iff_toNat.mp hc; simp only [hn, ↓reduceIte]; exact toNat_sub_eq (Nat.le_of_lt hn)
    · have hn := Nat.le_of_not_lt fun x => hc (lt_iff_toNat.mpr x); simp [show ¬ delta.toNat < mark.toNat by omega]
  change _ ∧ _ ∧ _ ∧ (reducing = true → _) ∧ (reducing = false → _)
  by_cases hRed : reducing = true
  · as_aux_lemma =>
    have ht := hRed; simp only [reducing, side, inv, leg, buying] at ht; simp only [ht, ↓reduceIte, Bool.true_and] at h
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h; obtain ⟨hqPos, h⟩ := SvmPeel.bind_require_ok h
    svm_norm_guard hqPos; (iterate 2 skipStep h)
    obtain ⟨price, _, h⟩ := rI (rB fun _ _ h => rT (rI (rB fun _ _ => rS) (rB fun _ _ => rS) h)
      fun _ _ => rI rS (rB fun _ _ => rS))
      (fun h => rT (rI (rB fun _ _ => rS) (rB fun _ _ => rS) h) fun _ _ => rI rS (rB fun _ _ => rS)) h
    skipStep h
    have ⟨hp, hq, hpos, hmax⟩ := amm_jp_readback d price _ seq _ _ hSpan h
    refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, fun _ => ?_, fun hF => by rw [hRed] at hF; cases hF⟩
    rw [hq, ← hRaw]; refine ⟨?_, by simpa [raw, inv, maxFill, leg] using lt_iff_toNat.mp hqPos⟩
    change (if decide (raw > inv) = true then inv else raw).toNat = min raw.toNat inv.toNat
    by_cases hc : inv < raw
    · simp [hc, Nat.min_eq_right (Nat.le_of_lt (lt_iff_toNat.mp hc))]
    · have hn := Nat.le_of_not_lt fun x => hc (lt_iff_toNat.mpr x); simp [hc, Nat.min_eq_left hn]
  · as_aux_lemma =>
    have hFalse : reducing = false := Bool.eq_false_iff.mpr hRed
    have hz := hFalse; simp only [reducing, side, inv, leg, buying] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h
    skipStep h
    replace h := SvmPeel.bind_loadU8_ok h; obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    skipStep h; obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h; replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rB fun _ _ => rS) (rH (x := ())) h; (iterate 5 skipStep h)
    obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rB fun _ _ => rS) rS h; (iterate 2 skipStep h)
    obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rB fun _ _ => rI (rB fun _ _ => rI rS rS) rS) rS h
    (iterate 2 skipStep h)
    obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rS) rS h; obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rS) rS h
    skipStep h; obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rB fun _ _ => rS) rS h; (iterate 8 skipStep h)
    cases hb : buying <;> (have hb' := hb; simp only [buying] at hb')
    · as_aux_lemma =>
      simp only [hb', Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hConfPad, h⟩ := SvmPeel.bind_require_ok h; svm_norm_guard hConfPad
      step h with edge _ _; obtain ⟨hPositive, h⟩ := SvmPeel.bind_require_ok h; svm_norm_guard hPositive
      obtain ⟨hFloor, h⟩ := peel_if_req_jp h; obtain ⟨price, _, hP, h'⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp hP; skipStep h'
      have ⟨hp, hq, hpos, hmax⟩ := amm_jp_readback d price _ seq _ _ hSpan h'
      have hPN : price.toNat = (((if mark < feedPrice then mark else feedPrice) - confPad) - edge).toNat :=
        congrArg UInt64.toNat hPrice
      refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, (fun hT => by rw [hFalse] at hT; cases hT), fun _ => ?_⟩
      have hBidLe : price.toNat ≤ mark.toNat := by
        have h1 : (if mark < feedPrice then mark else feedPrice).toNat ≤ mark.toNat :=
          u64_min_toNat mark feedPrice ▸ Nat.min_le_left _ _
        have h2 := Nat.le_of_lt (lt_iff_toNat.mp hConfPad); have h3 := Nat.le_of_lt (lt_iff_toNat.mp hPositive)
        rw [hPN, toNat_sub_eq h3, toNat_sub_eq h2]; omega
      rw [hp, hq, hRaw]
      refine ⟨rfl, (fun hT => by change buying = true at hT; rw [hb] at hT; cases hT), fun _ => hBidLe, fun hm =>
        ⟨hPN ▸ hLo ▸ le_iff_toNat.mp (of_decide_eq_true (hFloor (bne_iff_ne.mpr hm))),
          Nat.le_trans hBidLe (Nat.le_add_right ..)⟩⟩
    · as_aux_lemma =>
      simp only [hb', ↓reduceIte] at h
      step h with ref _ hRef; skipStep h; step h with ask _ hAsk; obtain ⟨hCeil, h⟩ := peel_if_req_jp h
      obtain ⟨price, _, hP, h'⟩ := (bind_ok_iff ..).mp h; obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp hP; skipStep h'
      have ⟨hp, hq, hpos, hmax⟩ := amm_jp_readback d price _ seq _ _ hSpan h'
      have hPN : price.toNat = ask.toNat := congrArg UInt64.toNat hPrice
      refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, (fun hT => by rw [hFalse] at hT; cases hT), fun _ => ?_⟩
      have hr := (checkedAdd64_lift hRef).1; have ha := (checkedAdd64_lift hAsk).1
      have hRefLe : mark.toNat ≤ (if mark > feedPrice then mark else feedPrice).toNat := by
        by_cases hc : feedPrice < mark <;> simp only [hc, ↓reduceIte]
        · exact Nat.le_refl _
        · exact Nat.le_of_not_lt fun h => hc (lt_iff_toNat.mpr h)
      rw [hp, hq, hRaw]
      refine ⟨rfl, fun _ => by omega, (fun hF => by change buying = false at hF; rw [hb] at hF; cases hF),
        fun hm => ⟨?_, hPN ▸ hHiNat ▸ le_iff_toNat.mp (of_decide_eq_true (hCeil (bne_iff_ne.mpr hm)))⟩⟩
      rw [← hLo, hPN]; by_cases hc : delta < mark
      · rw [ite_eq_left hc, toNat_sub_eq (Nat.le_of_lt (lt_iff_toNat.mp hc))]; omega
      · have := lt_iff_toNat.mp hMark; have : (0 : UInt64).toNat = 0 := rfl
        rw [ite_eq_right hc]; change 1 ≤ ask.toNat; omega

theorem oracleAmm_blackout_fail_closed
    {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
    {mode takerLong ramp : UInt8} {s t : SvmState} (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
    (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
      mode takerLong ramp s = .ok () t) :
    ∃ afterConfidence, AmmFeedAccepted slot feed afterConfidence :=
  let ⟨st, hf, _⟩ := ammQuoteFacts hSpan hMark h; ⟨st, hf⟩

theorem oracleAmm_nonReducing_clamp_exact
    {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
    {mode takerLong ramp : UInt8} {s t : SvmState} (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
    (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
      mode takerLong ramp s = .ok () t) :
    ∃ afterConfidence, AmmFeedAccepted slot feed afterConfidence ∧
      AmmQuoteBounds d slot portfolio mid maxQty mark maxMove mode takerLong s t afterConfidence :=
  ammQuoteFacts hSpan hMark h

theorem oracleAmm_spread_edge_nonneg
    {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
    {mode takerLong ramp : UInt8} {s t : SvmState} (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
    (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
      mode takerLong ramp s = .ok () t) :
    ∃ invSlot, findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
      let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
      let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
      let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
      let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
      let reducing := (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)
      let price := (t.readU64 (d + AmmOff.quotesBase)).toNat
      reducing = false → (buying = false → price ≤ mark.toNat) ∧ (buying = true → mark.toNat ≤ price) :=
  let ⟨_, _, idx, _, _, _, hSlot, _, _, _, _, _, hNR⟩ := ammQuoteFacts hSpan hMark h
  ⟨idx, hSlot, fun hr => ⟨(hNR hr).2.2.1, (hNR hr).2.1⟩⟩

end Amm

section Vault
open PercolatorVault LeanSVM.CPI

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
      let d := vault.dataPtr; let bump := s.readU8 (ix.ptr + 1); let count := s.readU8 (ix.ptr + 2)
      OracleAmmMatcher.ammOptIxU64 ix (28 + count.toUInt64 * 8 + 8) (28 + count.toUInt64 * 8) s = .ok delay s ∧
      zeroWords d 0 (PvOff.size >>> 3) s = .ok () zeroed ∧
      (d.toNat + PvOff.size.toNat < 2 ^ 64 →
        ∀ x : UInt64, d.toNat + PvOff.totalShares.toNat ≤ x.toNat →
          x.toNat < d.toNat + PvOff.totalShares.toNat + 8 → zeroed.mem x = 0) ∧
      (do
        storeU32 d PvOff.magic MAGIC_PVAULT; storeU8 d PvOff.pdaBump bump; storeU8 d PvOff.allowedCount count
        pubkeyCopy (d + PvOff.percProg) perc.keyPtr; pubkeyCopy (d + PvOff.dex) dex.keyPtr
        pubkeyCopy (d + PvOff.vaultPortfolio) pfl.keyPtr; pubkeyCopy (d + PvOff.vaultFeeTok) fee.keyPtr
        pubkeyCopy (d + PvOff.allowedMatcherProg) matcher.keyPtr
        storeU64 d PvOff.lockupSlots (s.readU64 (ix.ptr + 4))
        storeU64 d PvOff.depositCap (s.readU64 (ix.ptr + 12))
        storeU64 d PvOff.minDeposit (s.readU64 (ix.ptr + 20))
        storeU64 d PvOff.withdrawDelaySlots delay) zeroed = .ok () written ∧
      copyPvMarketsLoop (d + PvOff.allowedMarkets) (ix.ptr + 28) 0 count.toUInt64 written = .ok () beforeCpi ∧
      cpiInitPvPortfolio perc dex pfl auth vault.keyPtr bump beforeCpi = .ok () t := by
  unfold handleInitVault at h
  obtain ⟨⟨vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog⟩, hp, h⟩ := bind_pureM_ok h; pks h
  obtain ⟨delay, hDelay, h⟩ := (do_bind_pure_ok_iff (pvOptIxPure _ _ _) ..).mp h; pks h
  step h with checked zeroed hZero; cases checked
  step h with a z₁ h₁; step h with b z₂ h₂; step h with c z₃ h₃; step h with e z₄ h₄
  step h with f z₅ h₅; step h with g z₆ h₆; step h with j z₇ h₇; step h with k z₈ h₈
  step h with l z₉ h₉; step h with m z₁₀ h₁₀; step h with m' z₁₁ h₁₁'
  step h with n written h₁₁; step h with u beforeCpi hMarkets
  refine ⟨vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog, delay, zeroed, written, beforeCpi,
    hp, hDelay, hZero, ?_,
    by cases n; simp only [bind_ok_iff]; exact ⟨a, z₁, h₁, b, z₂, h₂, c, z₃, h₃, e, z₄, h₄, f, z₅, h₅,
      g, z₆, h₆, j, z₇, h₇, k, z₈, h₈, l, z₉, h₉, m, z₁₀, h₁₀, m', z₁₁, h₁₁', h₁₁⟩,
    by cases u; exact hMarkets, h⟩
  intro span x hl hh
  have hsize : PvOff.size.toNat = 304 := rfl; have hsh : PvOff.totalShares.toNat = 152 := rfl
  have hn : (PvOff.size >>> 3).toNat = 38 := rfl; have hzero : (0 : UInt64).toNat = 0 := rfl
  exact (zeroWords_exact _ _ _ _ _ (by omega) hZero).2.1 x (by omega) (by omega)

private theorem freshReceiptJoin {α : Type} {magic : UInt32} {receipt : AccountView}
    {a b c d : SolanaM Unit} {existing : SolanaM α} {next : Unit → SolanaM α} {s t : SvmState} {v : α}
    (h : (if (magic == 0) = true then
      AccountView.isSigner receipt >>= fun signed =>
        SolanaM.require signed Err.missingRequiredSignature >>= fun _ =>
          a >>= fun _ => b >>= fun _ => c >>= fun _ => d >>= next
      else existing) s = .ok v t) (other : existing s = .ok v t → ∃ x st, next x st = .ok v t) :
    (magic = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧ ∃ x st, next x st = .ok v t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨hn, h⟩
  · replace h := bind_isSigner_ok h; obtain ⟨hSig, h⟩ := SvmPeel.bind_require_ok h
    (iterate 3 skipStep h); obtain ⟨x, st, _, hNext⟩ := (bind_ok_iff ..).mp h
    exact ⟨fun _ => bne_iff_ne.mp hSig, x, st, hNext⟩
  · exact ⟨fun hz => (hn (beq_iff_eq.mpr hz)).elim, other h⟩

private theorem symmetricNav {d mCtx : Ptr} {pfl perc : AccountView} {slot cap : UInt64} {s t : SvmState}
    (h : loadFreshPvNav d pfl perc mCtx slot s = .ok (cap, cap) t) :
    ∃ st, scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 s = .ok 0 st := by
  unfold loadFreshPvNav at h; pks h; step h with pnl st hPnl; pks h
  have he := ((pure_ok_iff ..).mp h).1; have hEq := (Prod.mk.inj he).2; rw [(Prod.mk.inj he).1] at hEq
  exact ⟨st, (by have := congrArg (· - cap) hEq; simpa using this : pnl = 0) ▸ hPnl⟩

def DepositChecks (input : Ptr) (s : SvmState) : Prop :=
    ∃ (n : UInt64) (vault receipt : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧ AccountView.nextCursor vault s = .ok receipt s ∧
      (s.readU32 (receipt.dataPtr + PvRecOff.magic) = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      ∃ (pfl percProg : AccountView) (mCtx : Ptr) (slot cap : UInt64) (navIn navOut : SvmState),
        loadFreshPvNav vault.dataPtr pfl percProg mCtx slot navIn = .ok (cap, cap) navOut ∧
        (∃ scanOut, scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 navIn = .ok 0 scanOut) ∧
        Percolator.Verify.TypedPvPostOracle.PvAllOpenPostOracle navOut pfl.dataPtr

private theorem depositChecks {input : Ptr} {s t : SvmState}
    (h : handleDepositVault input s = .ok () t) : DepositChecks input s := by
  unfold handleDepositVault at h
  obtain ⟨⟨n, vault, ix, prog⟩, hp, h⟩ := bind_pureM_ok h; pk h
  obtain ⟨receipt, hReceipt, h⟩ := bind_pureM_ok h; pks h
  obtain ⟨hSig, _, _, h⟩ := freshReceiptJoin h (fun h => by (iterate 5 pk h); exact ⟨(), _, h⟩)
  obtain ⟨_, _, h⟩ := (do_bind_pure_ok_iff (pvOptIxPure _ _ _) ..).mp h
  step h with slot _ _; obtain ⟨_, _, h⟩ := rI rS rS h; step h with mCtx _ _; (iterate 3 skipStep h)
  obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, navOut', hPost, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hFrame, hOpen⟩ := Percolator.Verify.TypedPvPostOracle.pvRequirePostOracleLoop_zero _ _ _ hPost
  pk h
  have hCapEq : nav = cap := hg; rw [hCapEq] at hNav
  exact ⟨n, vault, receipt, ix, prog, hp, hReceipt, hSig, _, _, mCtx, slot, cap, _, navOut, hNav,
    symmetricNav hNav, hOpen⟩

private theorem payoutJoin {α : Type} {cap burn shares : UInt64} {next : UInt64 → SolanaM α} {s t : SvmState} {v : α}
    (h : (if (cap == 0) = true then pure 0 >>= next else mulDiv64 burn cap shares >>= next) s = .ok v t) :
    ∃ payout st, ((cap = 0 ∧ payout = 0) ∨ (cap ≠ 0 ∧ mulDiv64 burn cap shares s = .ok payout st)) ∧
      next payout st = .ok v t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨hc, h⟩ | ⟨hc, h⟩
  · step h with _ _ hZero; obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hZero
    exact ⟨0, _, Or.inl ⟨beq_iff_eq.mp hc, rfl⟩, h⟩
  · step h with payout st hPay; exact ⟨payout, st, Or.inr ⟨fun hz => hc (beq_iff_eq.mpr hz), hPay⟩, h⟩

def WithdrawChecks (input : Ptr) (s : SvmState) : Prop :=
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧
      ∃ (pfl percProg : AccountView) (mCtx : Ptr) (slot cap nav : UInt64)
          (navIn navOut afterBurn : SvmState) (payout : UInt64),
        loadFreshPvNav vault.dataPtr pfl percProg mCtx slot navIn = .ok (cap, nav) navOut ∧
        let burn := navOut.readU64 (ix.ptr + 1); let shares := navOut.readU64 (vault.dataPtr + PvOff.totalShares)
        0 < burn ∧ burn ≤ shares ∧ DEAD_PV_SHARES ≤ shares - burn ∧
        ((cap = 0 ∧ payout = 0) ∨
          (cap ≠ 0 ∧ ∃ afterPayout, mulDiv64 burn cap shares navOut = .ok payout afterPayout)) ∧
        (∃ afterPre, storeU64 vault.dataPtr PvOff.totalShares (shares - burn) afterPre = .ok () afterBurn) ∧
        (8 ≤ navOut.stackSp.toNat →
          payout.toNat = pvWithdrawPayoutNat burn.toNat shares.toNat cap.toNat ∧ payout.toNat ≤ cap.toNat)

private theorem withdrawChecks {input : Ptr} {s t : SvmState}
    (h : handleWithdrawVault input s = .ok () t) : WithdrawChecks input s := by
  unfold handleWithdrawVault at h; obtain ⟨⟨n, vault, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  (iterate 48 skipStep h); step h with slot _ _; (iterate 7 skipStep h); obtain ⟨_, _, h⟩ := rI rS rS h
  step h with mCtx _ _; (iterate 3 skipStep h); obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
  (iterate 3 replace h := SvmPeel.bind_loadU64_ok h)
  obtain ⟨hb, h⟩ := SvmPeel.bind_require_ok h; svm_norm_guard hb
  obtain ⟨payout, afterPayout, hPayout, h⟩ := payoutJoin h
  (iterate 3 skipStep h)
  obtain ⟨⟨⟩, afterBurn, hBurn, _⟩ := (bind_ok_iff ..).mp h
  have hBurnTotal :
      (navOut.readU64 (ix.ptr + 1)).toNat ≤ (navOut.readU64 (vault.dataPtr + PvOff.totalShares)).toNat :=
    Nat.le_trans (le_iff_toNat.mp hb.1.1.2) (le_iff_toNat.mp hb.1.2)
  refine ⟨n, vault, ix, prog, hp, _, _, mCtx, slot, cap, nav, _, navOut, afterBurn, payout, hNav,
    hb.1.1.1, le_iff_toNat.mpr hBurnTotal, hb.2,
    hPayout.imp id (fun ⟨hc, hd⟩ => ⟨hc, _, hd⟩), ⟨_, hBurn⟩, fun room => ?_⟩
  have he : payout.toNat = pvWithdrawPayoutNat (navOut.readU64 (ix.ptr + 1)).toNat
      (navOut.readU64 (vault.dataPtr + PvOff.totalShares)).toNat cap.toNat := by
    rcases hPayout with ⟨hc, hp0⟩ | ⟨_, hDiv⟩
    · simp [hc, hp0, pvWithdrawPayoutNat]
    · have htPos : (navOut.readU64 (vault.dataPtr + PvOff.totalShares)).toNat ≠ 0 := by
        have := lt_iff_toNat.mp hb.1.1.1; omega
      simpa [pvWithdrawPayoutNat, htPos] using (Math.mulDiv64_ok_spec _ _ _ _ _ _ room hDiv).2.1
  exact ⟨he, he ▸ pv_withdraw_le_capital _ _ _ hBurnTotal⟩

theorem percolatorVault_deposit_withdraw_nav_bounds {input : Ptr} {s t : SvmState} :
    (handleDepositVault input s = .ok () t → DepositChecks input s) ∧
    (handleWithdrawVault input s = .ok () t → WithdrawChecks input s) :=
  ⟨depositChecks, withdrawChecks⟩

end Vault

section Core
open Percolator.Core Percolator.Core.VaultOps Percolator.Core.Kernels Percolator.Verify.TypedChainComposition

private theorem vaultKeys (d : Ptr) (mint vault tok : AccountView) {s t : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok () t) :
    accKey s vault = readPubkey s (Dex.ptr_vaultPda d) ∧ t = s := by
  unfold checkDexVaultAndMint at h; pks h; exact (requireKeyEq_ok_iff ..).mp h

local macro "peel_vault " h:ident hKey:ident : tactic =>
  `(tactic| (step $h with _ _ hv; obtain ⟨$hKey, hvs⟩ := vaultKeys _ _ _ _ hv; replace $h := hvs ▸ $h))
local macro "vault_tail " h:ident dec:ident bump:ident beforeCpi:ident : tactic =>
  `(tactic| ((iterate 3 skipStep $h); step $h with $dec _ _; step $h with $bump $beforeCpi _))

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

def InsuranceSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      VaultTransferAccs.unpack input s = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (Market.ptr_insuranceAuth subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let amount := s.readU64 (ix.ptr + 1)
      0 < amount ∧ amount ≤ s.readU64 (subject.dataPtr + Market.insuranceOff) ∧
      SignedVaultTransfer dex vault mint dest tok amount t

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

def BufferSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      VaultTransferAccs.unpack input s = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (Market.ptr_bufferAuth subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let amount := s.readU64 (ix.ptr + 1)
      0 < amount ∧ amount ≤ s.readU64 (subject.dataPtr + Market.bufferOff) ∧
      SignedVaultTransfer dex vault mint dest tok amount t

private theorem collateralSigner {input : Ptr} {s t : SvmState}
    (h : handleWithdrawCollateral input s = .ok () t) : CollateralSigner input s t := by
  unfold handleWithdrawCollateral at h
  obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  pks h; peel_vault h hVaultKey; pks h; (iterate 14 skipStep h); vault_tail h dec bump beforeCpi
  exact ⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog, hp, ‹_›, ‹_›,
    hVaultKey, ‹_›, dec, bump, beforeCpi, h⟩

private theorem insuranceSigner {input : Ptr} {s t : SvmState}
    (h : handleWithdrawInsurance input s = .ok () t) : InsuranceSigner input s t := by
  unfold handleWithdrawInsurance at h
  obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  pks h; peel_vault h hVaultKey; unfold Market.get_insurance at h; pks h; vault_tail h dec bump beforeCpi
  exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, ‹_›, ‹_›,
    hVaultKey, ‹_›, ‹_›, dec, bump, beforeCpi, h⟩

private theorem rewardSigner {input : Ptr} {s t : SvmState}
    (h : handleClaimReward input s = .ok () t) : RewardSigner input s t := by
  unfold handleClaimReward at h
  obtain ⟨⟨dex, subject, auth, mint, vault, dest, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  pks h; peel_vault h hVaultKey; unfold Market.get_rewardAccrued at h; pks h
  have hAmt : 0 < (if (s.readU64 (ix.ptr + 1) == 0) = true then s.readU64 (subject.dataPtr + Market.rewardAccruedOff)
      else s.readU64 (ix.ptr + 1)) ∧
      (if (s.readU64 (ix.ptr + 1) == 0) = true then s.readU64 (subject.dataPtr + Market.rewardAccruedOff)
      else s.readU64 (ix.ptr + 1)) ≤ s.readU64 (subject.dataPtr + Market.rewardAccruedOff) := by
    simpa [beq_iff_eq] using hg
  vault_tail h dec bump beforeCpi
  exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, ‹_›, ‹_›,
    hVaultKey, hAmt.1, hAmt.2, dec, bump, beforeCpi, h⟩

private theorem bufferSigner {input : Ptr} {s t : SvmState}
    (h : handleWithdrawBuffer input s = .ok () t) : BufferSigner input s t := by
  unfold handleWithdrawBuffer at h
  obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  pks h; peel_vault h hVaultKey; unfold Market.get_buffer at h; pks h; vault_tail h dec bump beforeCpi
  exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, ‹_›, ‹_›,
    hVaultKey, ‹_›, ‹_›, dec, bump, beforeCpi, h⟩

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
  have hs := PureM.parseIxOnly input s _ st hp; subst st
  exact ⟨o, n, firstAcc, ix, prog, hp, hop, hRun,
    by rintro rfl; exact collateralSigner hRun, by rintro rfl; exact insuranceSigner hRun,
    by rintro rfl; exact rewardSigner hRun, by rintro rfl; exact bufferSigner hRun⟩

end Core

end Percolator.Verify.TypedCompanionSuite
