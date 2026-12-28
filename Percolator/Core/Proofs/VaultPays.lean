import LeanSVM.Verify.DslSplSelfAuthCall
import LeanSVM.Verify.CpiPolicyNested

/-! A vault that owns itself pays out SPL tokens: the signed call succeeds after the program wrote other accounts, for
every behaviour of the called programs that agrees with SPL Token on SPL Token's own instructions. The library has this
for the token program alone (`tokenTransferCheckedSigned_selfAuth_fwd_core`). -/
namespace Percolator.Core.Proofs.VaultPays
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiInvokeAuto.CpiMarshalForward LeanSVM.Verify.DslSplForward
open LeanSVM.Verify.DslSplSelfAuth LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.Token2022Cpi

/-- The token program accepts the call, also when `s0` runs with another handler that agrees on such calls. -/
theorem accepts {s0 : SvmState} {token src mint dst : AccountView} {amount : UInt64} {decimals : UInt8}
    (agrees : ∀ mem inv, IsModelledCall mem inv → s0.cpiHandler mem inv = defaultCpiHandler mem inv)
    (geom : TransferViewsGeomSelfAuth s0 token src mint dst)
    (pre : SplV1SelfAuthPre s0 token src mint dst amount decimals) :
    TransferCalleeAdmits s0 token src mint dst src amount decimals := by
  let s1 : SvmState := { s0 with cpiHandler := defaultCpiHandler }
  have geom1 : TransferViewsGeomSelfAuth s1 token src mint dst :=
    ⟨geom.tokOk, geom.srcOk, geom.mintOk, geom.dstOk, geom.caller, geom.nodup3, geom.srcConW, geom.srcConR,
      geom.mintCon, geom.dstCon, geom.mintRec, geom.srcWr, geom.dstWr, geom.srcSpan, geom.dstSpan, geom.lensMax,
      geom.disjHdr, geom.txOk, geom.baseNone, geom.unlinked⟩
  have pre1 : SplV1SelfAuthPre s1 token src mint dst amount decimals :=
    ⟨pre.tokKey, pre.srcOwn, pre.dstOwn, pre.mintOwn, pre.srcLen, pre.dstLen, pre.mintLen, pre.mintSpan, pre.mintInit,
      pre.mintDec, pre.srcState, pre.dstState, pre.srcNotNative, pre.dstNotNative, pre.srcMint, pre.dstMint,
      pre.srcSelfAuth, pre.srcNotDelAuth, pre.balLe, pre.noOv, pre.disjBal⟩
  intro u buf signers entries views count L inv high low above caller privileges slots program metas metasLen data
    dataLen infos decoded op amt dec valid allowed signed
  obtain ⟨after, run, balances⟩ := splV1_selfAuth_callee_admits (.inl rfl) geom1 pre1 u buf signers high low above
    caller privileges slots program metas metasLen data dataLen infos decoded op amt dec valid allowed signed
  refine ⟨after, (agrees _ _ (.inr ⟨isProgInv_of_above geom.tokOk program pre.tokKey above, ?_⟩)).trans run, balances⟩
  rw [show u.mem inv.dataPtr = 12 from data ▸ op]
  decide

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem pays (b : TxSlotBundle c ms sg ix pid ms.length) {dirty : List (Fin ms.length)} {s : SvmState}
    {token src mint dst seed : Fin ms.length} {amount : UInt64} {decimals bump : UInt8} {tag : UInt32}
    (agrees : ∀ mem inv, IsModelledCall mem inv → s.cpiHandler mem inv = defaultCpiHandler mem inv)
    (memory : MemStackOr b.sPre s (b.inDirtyDataSlots (dirty.map Fin.val)))
    (caller : s.callerProgramId = pubkeyToBytes pid)
    (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (allocated : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (baseline : s.cpiBaselineMem = none)
    (unlinked : pubkeyToBytes splTokenProgId ∉ s.linkedCalleeProgs)
    (low : 449 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (full : ∀ i ∈ [token, src, mint, dst, seed], b.nonDup i = true) (three : [src, mint, dst].Nodup)
    (clean : ∀ i ∈ [src, mint, dst], i ∉ dirty) (srcWritable : metaIsWritable ms (b.key src) = true)
    (dstWritable : metaIsWritable ms (b.key dst) = true) (tokenIs : b.key token = splTokenProgId)
    (facts : SplTransferFacts (b.acct src) (b.acct mint) (b.acct dst) (b.key mint) (b.key src) amount decimals)
    (address : pdaDerive (pda3SeedsBytes tag (b.key seed) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key src))
    (offCurve : ConcreteIsOffCurvePda (b.key src)) :
    ∃ post, CPI.tokenTransferCheckedSigned (b.slotPtr token) (b.slotPtr src) (b.slotPtr mint) (b.slotPtr dst)
      (b.slotPtr src) amount decimals tag (AccountView.keyPtr (b.slotPtr seed)) bump s = .ok () post := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at full clean
  obtain ⟨nT, nS, nM, nD, nK⟩ := full
  obtain ⟨cS, cM, cD⟩ := clean
  have srcSize := facts.srcSize
  have dstSize := facts.dstSize
  have mintSize := facts.mintSize
  have small : ∀ j ∈ [src, mint, dst], (b.acct j).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
    have most : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by omega, by omega, by omega⟩
  have geom := TxSlotBundle.transferViewsGeomSelfAuth_of_mid b memory privileges lens nT nS nM nD three srcWritable
    dstWritable facts.srcNonExec facts.dstNonExec small allocated baseline (tokenIs.symm ▸ unlinked)
  have ne : src ≠ dst := (nodup3_ne three).2.1
  have apart_ : apart (AccountView.dataPtr (b.slotPtr src) + 64) 8 (AccountView.dataPtr (b.slotPtr dst) + 64) 8 := by
    have hS := b.slot_info nS
    have hD := b.slot_info nD
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hSD := dataPtr_toNat_of_lt (a := b.slotPtr src) (by omega)
    have hDD := dataPtr_toNat_of_lt (a := b.slotPtr dst) (by omega)
    have hS64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr src)) (c := 64) (k := 64) rfl (by omega)
    have hD64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr dst)) (c := 64) (k := 64) rfl (by omega)
    have disjoint := TxCommitFrame.slotDisjoint ne nS nD
    unfold TxCommitFrame.SlotDisjoint at disjoint
    unfold apart
    omega
  have keyS := slot_key_mid b nS memory
  have keyM := slot_key_mid b nM memory
  have srcBal : splBalance s (b.slotPtr src) = (b.acct src).splAmount :=
    clean_slot_u64 b nS cS memory (off := 64) (by omega)
  have dstBal : splBalance s (b.slotPtr dst) = (b.acct dst).splAmount :=
    clean_slot_u64 b nD cD memory (off := 64) (by omega)
  have mintAt {i : Fin ms.length} (n : b.nonDup i = true) (cl : i ∉ dirty) (z : (b.acct i).data.size = 165) :
      readPubkey s (AccountView.dataPtr (b.slotPtr i)) = byteArrayReadPubkey (b.acct i).data 0 := by
    have h := clean_slot_pubkey b n cl memory (off := 0) (by omega)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
    exact h
  have pre : SplV1SelfAuthPre s (b.slotPtr token) (b.slotPtr src) (b.slotPtr mint) (b.slotPtr dst) amount decimals := {
    tokKey := (slot_key_mid b nT memory).trans tokenIs
    srcOwn := (slot_owner_mid b nS memory).trans facts.srcOwner
    dstOwn := (slot_owner_mid b nD memory).trans facts.dstOwner
    mintOwn := (slot_owner_mid b nM memory).trans facts.mintOwner
    srcLen := (slot_dataLen_mid b nS memory).trans (congrArg UInt64.ofNat srcSize)
    dstLen := (slot_dataLen_mid b nD memory).trans (congrArg UInt64.ofNat dstSize)
    mintLen := (slot_dataLen_mid b nM memory).trans (congrArg UInt64.ofNat mintSize)
    mintSpan := by
      have h := slot_span_mid b nM memory
      rw [slot_dataLen_mid b nM memory, mintSize] at h
      have : (UInt64.ofNat 82).toNat = 82 := rfl
      omega
    mintInit := (clean_slot_mem_eq b nM cM memory 45 (by omega)).trans facts.mintInit
    mintDec := (clean_slot_mem_eq b nM cM memory 44 (by omega)).trans facts.mintDecimals
    srcState := (clean_slot_mem_eq b nS cS memory 108 (by omega)).trans facts.srcInit
    dstState := (clean_slot_mem_eq b nD cD memory 108 (by omega)).trans facts.dstInit
    srcNotNative := (clean_slot_u32 b nS cS memory (off := 109) (by omega)).trans facts.srcNative
    dstNotNative := (clean_slot_u32 b nD cD memory (off := 109) (by omega)).trans facts.dstNative
    srcMint := (mintAt nS cS srcSize).trans (facts.srcMint.trans keyM.symm)
    dstMint := (mintAt nD cD dstSize).trans (facts.dstMint.trans keyM.symm)
    srcSelfAuth := (clean_slot_pubkey b nS cS memory (off := 32) (by omega)).trans
      (facts.srcAuthority.trans keyS.symm)
    srcNotDelAuth := fun one same => by
      have hasDelegate := (clean_slot_u32 b nS cS memory (off := 72) (by omega)).symm.trans one
      have theDelegate := (clean_slot_pubkey b nS cS memory (off := 76) (by omega)).symm.trans (same.trans keyS)
      exact facts.noMatchingDelegate.elim (fun none => none hasDelegate) (fun other => other theDelegate)
    balLe := srcBal ▸ facts.debit
    noOv := dstBal ▸ facts.credit
    disjBal := apart_ }
  have seedSpan := accPtr_key_bounds (slot_accPtrOk b nK)
  obtain ⟨post, run, -⟩ := tokenTransferCheckedSigned_selfAuth_fwd_core geom low high seedSpan.1 seedSpan.2
    (caller ▸ (rfl : (pubkeyToBytes pid).length = 32)) (pre.srcOwn.trans pre.tokKey.symm)
    (pre.dstOwn.trans pre.tokKey.symm) (by
      rw [pre.srcLen]
      decide) (by
      rw [pre.dstLen]
      decide) (by
      rw [caller, keyS]
      exact (congrArg (fun k => pdaDerive (pda3SeedsBytes tag k bump) (pubkeyToBytes pid))
        (slot_key_mid b nK memory)).trans address) (keyS.symm ▸ offCurve) (accepts agrees geom pre)
  exact ⟨post, run⟩

end Percolator.Core.Proofs.VaultPays
