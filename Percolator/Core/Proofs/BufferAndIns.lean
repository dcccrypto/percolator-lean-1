import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Abi.BufferAndIns
import Percolator.Core.Proofs.Cash
import Percolator.Core.Proofs.BufferAndInsSafety
import Percolator.Core.Proofs.VaultPayoutsNV
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseCoreDebitFwd

/-!
# Percolator.Core.Proofs.BufferAndIns

Kernel-pure proofs directly over REAL compiled `Percolator.Core.dispatch` for the
`Percolator.Core.VaultOps` opcode — with ZERO shadow `VerifiedCpiHandler2` handlers:
- Op 21 (`IxOp.claimReward`, `VaultOps.handleClaimReward`)

Reuses `AbstractVaultSpecsCollateral` (`handleClaimReward_complete`),
`PromiseCoreDebitFwd` (`reaches_transfer`), `PromiseCoreFlatWithdrawFwd`,
`SplTokenSpecs.mirrorExecTransferChecked_base`, and `Core.Abi.BufferAndIns`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.DslSplForward (SplModelPred)
open LeanSVM.Verify.DslSplSelfAuth (SplChainPreV1SelfAuth SplChainPre2022SelfAuth)
open LeanSVM.Verify.VerifiedCpiHandler (commitStep)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl (dexSolvent amountIx VaultSlot payoutSplCall
  payoutHandler withdrawInsuranceHandler withdrawBufferHandler claimRewardHandler PayoutRead)
open Percolator.Core.Kernels Percolator.Core.VaultOps Percolator.Core.Abi
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition

/-! ### 4. Shared Concrete Fixture & Constructive Forward Witnesses (Ops 9 and 21) -/

private def bufInsChain : Chain := WitnessAuto.mkChain 1 bufInsAccts

private abbrev wInsMetas : List TxAccMeta :=
  withdrawInsuranceMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey

private abbrev cRewMetas : List TxAccMeta :=
  claimRewardMetas abiDexKey abiWMktKey abiWOwnerKey abiWMintKey abiVaultKey abiWDestKey

private theorem bufIns_lookups :
    bufInsChain.accts abiDexKey = some bufInsDexAcct ∧
    bufInsChain.accts abiWMktKey = some bufInsMktAcct ∧
    bufInsChain.accts abiVaultKey = some openVaultAcct ∧
    bufInsChain.accts abiWDestKey = some openUserTokAcct ∧
    bufInsChain.accts abiWMintKey = some abiMintAcct :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private structure BufInsProps : Prop where
  dexSz     : bufInsDexAcct.data.size = Dex.size.toNat
  mktSz     : bufInsMktAcct.data.size = Market.size.toNat
  vaultSz   : openVaultAcct.data.size = 165
  tokSz     : openUserTokAcct.data.size = 165
  dexMagic  : (Dex.readBytes bufInsDexAcct.data).magic = MAGIC_DEX
  quoteMint : (Dex.readBytes bufInsDexAcct.data).quoteMint = abiWMintKey
  vaultPda  : (Dex.readBytes bufInsDexAcct.data).vaultPda = abiVaultKey
  vaultBal  : (Dex.readBytes bufInsDexAcct.data).vaultBalance = 1_000_000
  totIns    : (Dex.readBytes bufInsDexAcct.data).totalInsurance = 200_000
  totRew    : (Dex.readBytes bufInsDexAcct.data).totalRewards = 200_000
  totBuf    : (Dex.readBytes bufInsDexAcct.data).totalBuffer = 200_000
  decimals  : (Dex.readBytes bufInsDexAcct.data).decimals = 6
  vaultBump : (Dex.readBytes bufInsDexAcct.data).vaultBump = 255
  mktMagic  : (Market.readBytes bufInsMktAcct.data).magic = MAGIC_MARKET
  status    : (Market.readBytes bufInsMktAcct.data).status = STATUS_ACTIVE
  mktDex    : (Market.readBytes bufInsMktAcct.data).dex = abiDexKey
  ins       : (Market.readBytes bufInsMktAcct.data).insurance = 200_000
  insAuth   : (Market.readBytes bufInsMktAcct.data).insuranceAuth = abiWOwnerKey
  rewAcc    : (Market.readBytes bufInsMktAcct.data).rewardAccrued = 200_000
  rewRec    : (Market.readBytes bufInsMktAcct.data).rewardRecipient = abiWOwnerKey
  buf       : (Market.readBytes bufInsMktAcct.data).buffer = 200_000
  bufAuth   : (Market.readBytes bufInsMktAcct.data).bufferAuth = abiWOwnerKey
  solvent   : dexSolvent (Dex.readBytes bufInsDexAcct.data)

private theorem bufIns_data_props : BufInsProps :=
  { dexSz     := by decide +kernel
    mktSz     := by decide +kernel
    vaultSz   := by decide +kernel
    tokSz     := by decide +kernel
    dexMagic  := by decide +kernel
    quoteMint := by decide +kernel
    vaultPda  := by decide +kernel
    vaultBal  := by decide +kernel
    totIns    := by decide +kernel
    totRew    := by decide +kernel
    totBuf    := by decide +kernel
    decimals  := by decide +kernel
    vaultBump := by decide +kernel
    mktMagic  := by decide +kernel
    status    := by decide +kernel
    mktDex    := by decide +kernel
    ins       := by decide +kernel
    insAuth   := by decide +kernel
    rewAcc    := by decide +kernel
    rewRec    := by decide +kernel
    buf       := by decide +kernel
    bufAuth   := by decide +kernel
    solvent   := by
      unfold dexSolvent
      decide +kernel }

private theorem bufIns_vaultLive (ms : List TxAccMeta) : VaultLive bufInsChain ms := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : openVaultAcct.splIsNative = 0) hNat
    · exact absurd (by decide +kernel : openUserTokAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)

private theorem bufIns_withdraw_splFacts :
    SplTransferFacts openVaultAcct abiMintAcct openUserTokAcct abiWMintKey abiVaultKey 40_000 6 := by
  constructor
  all_goals decide +kernel

private theorem writeU64_3_eq_mk (s : SvmState) (p1 v1 p2 v2 p3 v3 : UInt64) :
    let t := ((s.writeU64 p1 v1).writeU64 p2 v2).writeU64 p3 v3
    t = { s with mem := t.mem, stackSp := s.stackSp } := by
  cases s
  rfl

private theorem stackRoom_of_same_sp {s t : SvmState} {n : Nat}
    (h : t = { s with mem := t.mem, stackSp := s.stackSp }) (hr : MathSpecs.StackRoom s n) :
    MathSpecs.StackRoom t n := by
  rw [h]
  exact hr

private theorem payout_performs {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 7 ≤ ms.length)
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    {r : PayoutRead} {res : UInt64 × UInt64 × UInt64} {fs₁ fs₂ : Contract.Words}
    (hEv : (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).eval
      (Query.inputs c ms sg ix pid (if isReward then rewardIndex hLen else vaultIndex hLen)) 0 =
      .ok (r, res, fs₁, fs₂)) :
    let idx := if isReward then rewardIndex hLen else vaultIndex hLen
    let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
    (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).run (pure 0) cur S.slots.sPre =
      wordStores (cur.slot .state).dataPtr fs₁
        (wordStores (cur.slot .dex).dataPtr fs₂
          ((payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).after r 0 res cur))
        S.slots.sPre := by
  intro idx cur
  let x := Query.inputs c ms sg ix pid idx
  have hIxFit : ix.size < 2 ^ 64 := by
    have := S.bounds.2.2
    omega
  have hPacket : cur.ix.len.toNat = x.ix.size := by
    change (UInt64.ofNat ix.size).toNat = ix.size
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit]
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur S.slots.sPre := fun h9 =>
    Query.decodeSlots S.slots idx (fun i => S.nonDup (idx i)) (fun _ _ => rfl) h9
  have hBound := payoutHandler_bounded authOff stateBucketOff dexBucketOff allowZeroAll
    hAuthFit hStFit hDexBFit
  have hP := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).performs
    hBound hPacket hReads (rfl : (pure (0 : UInt64) : SolanaM UInt64) S.slots.sPre = .ok 0 S.slots.sPre)
  dsimp only [x] at hP
  rw [hEv] at hP
  exact hP

/-- Unified constructive forward execution for Op 9 (`k = 0`) and Op 25 (`k = 1`) via DSL `payoutHandler`. -/
private theorem draw_dispatch_ok (k : UInt8) {ms : List TxAccMeta} {ix : ByteArray}
    (hMs : ms = wInsMetas) (hIx : ix = amountIx (Percolator.InsuranceModule.poolWithdrawOp k) 40_000)
    (S : LocalTxSetup bufInsChain ms [abiWOwnerKey] ix abiVaultPid)
    (hTag : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) =
      Percolator.InsuranceModule.poolWithdrawOp k) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx bufInsChain ms [abiWOwnerKey] ix abiVaultPid) =
      .ok () t := by
  subst hMs hIx
  have hL := bufIns_lookups
  have hP := bufIns_data_props
  have hA0 : S.slots.acct ⟨0, by decide⟩ = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
  have hA1 : S.slots.acct ⟨1, by decide⟩ = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have hA3 : S.slots.acct ⟨3, by decide⟩ = openUserTokAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1
  have hA4 : S.slots.acct ⟨4, by decide⟩ = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
  have hA5 : S.slots.acct ⟨5, by decide⟩ = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
  have f0 := S.facts 0 (by decide)
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := hA0 ▸ hP.dexSz
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = Market.size.toNat := hA1 ▸ hP.mktSz
  have hValid9 : ValidSerializedInput S.slots.sPre ACC_MEM_LO S.slots.specs 9 := S.slots.validInput
  let bk := Percolator.Verify.PromiseCoreDebitFwd.bucket k
  have hDisp := Percolator.Verify.PromiseCoreDebitFwd.dispatch_draw hValid9 hTag
  have hAuthFit : bk.authority.toNat + 32 ≤ Market.size.toNat := by
    dsimp only [bk, Percolator.Verify.PromiseCoreDebitFwd.bucket]
    split
    · decide
    · decide
  let s1 := S.slots.sPre.writeU64 (S.slots.dataPtr 1 + bk.cash) (200_000 - 40_000)
  let s2 := s1.writeU64 (S.slots.dataPtr 0 + bk.total) (200_000 - 40_000)
  let stg := s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) (1_000_000 - 40_000)
  have own (j : Nat) (hj : j < wInsMetas.length)
      (hd : (⟨j, hj⟩ : Fin wInsMetas.length) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩])
      (off : UInt64) (fit : off.toNat + 8 ≤ (S.slots.acct ⟨j, hj⟩).data.size) (v : UInt64) {u : SvmState}
      (hu : MemStackOr S.slots.sPre u (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩])) :
      MemStackOr S.slots.sPre (u.writeU64 (AccountView.dataPtr (S.slots.slotPtr j) + off) v)
        (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    hu.trans_same ((memStackOr_writeU64 v ((S.facts j hj).field fit).2.1).weaken
      (fun _ hx => WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨j, hj⟩) hd rfl (off := off) (w := 8)
        (Nat.le_trans fit (Nat.le_add_right _ _)) hx))
  have hStagedFrame : MemStackOr S.slots.sPre stg (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    own 0 (by decide) (by simp) Dex.vaultBalanceOff (by
        rw [hSz0]
        decide) _
      (own 0 (by decide) (by simp) bk.total (by
          rw [hSz0]
          exact bk.totalFits) _
        (own 1 (by decide) (by simp) bk.cash (by
            rw [hSz1]
            exact bk.cashFits) _ (fun _ _ => rfl)))
  have hStagedEq : stg = { S.slots.sPre with mem := stg.mem, stackSp := S.slots.sPre.stackSp } :=
    writeU64_3_eq_mk S.slots.sPre _ _ _ _ _ _
  have hTI := pdaTransferInputs S (tok := ⟨6, by decide⟩) (src := ⟨5, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨3, by decide⟩) (auth := ⟨5, by decide⟩)
    (by simp) (S.metaWritable ⟨5, by decide⟩ rfl) (S.metaWritable ⟨3, by decide⟩ rfl)
    (by
      rw [hA5, hA4, hA3]
      exact bufIns_withdraw_splFacts)
  have hJ := transferInputs_after S hTI
    (by
      rw [hA5]
      rfl)
    (by
      rw [hA3]
      rfl) hStagedEq hStagedFrame (by simp)
  have hSeed : readPubkey stg (AccountView.keyPtr (S.slots.slotPtr 0)) = abiDexKey :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots hStagedFrame (S.nonDup ⟨0, by decide⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, by decide⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans f0.key
  have hAuth : accKey stg (S.slots.slotPtr 5) = abiVaultKey :=
    key_after S hStagedFrame (i := ⟨5, by decide⟩) (by simp)
  have hCaller : stg.callerProgramId = pubkeyToBytes abiVaultPid :=
    (congrArg SvmState.callerProgramId hStagedEq).trans
      (serializeTx_resets_runtime bufInsChain wInsMetas [abiWOwnerKey]
        (amountIx (Percolator.InsuranceModule.poolWithdrawOp k) 40_000) abiVaultPid).2.2.2.2
  obtain ⟨⟨⟩, u, hCpiRun, _, _⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := 255) hJ (stackRoom_of_same_sp hStagedEq (S.room (by decide)))
    (inAccMem_iff_spanValid.mpr f0.keySpan) (hCaller ▸ (rfl : (pubkeyToBytes abiVaultPid).length = 32))
    (by
      rw [hSeed, hCaller, hAuth]
      exact concreteTypedWorld.hVaultDerived)
    (hAuth.symm ▸ concreteTypedWorld.hVaultOff)
  let idx : VaultSlot → Fin wInsMetas.length := vaultIndex (Nat.le_refl 7)
  let x := Query.inputs bufInsChain wInsMetas [abiWOwnerKey]
    (amountIx (Percolator.InsuranceModule.poolWithdrawOp k) 40_000) abiVaultPid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
  have hEv : (payoutHandler bk.authority bk.cash bk.total false).eval x 0 =
      .ok (⟨40_000, 200_000, 200_000, 1_000_000, 6, 255⟩, (160_000, 160_000, 960_000),
        [(bk.cash, 160_000)],
        [(bk.total, 160_000), (Dex.vaultBalanceOff, 960_000)]) := by
    rw [payoutHandler_eval_ok_iff]
    have hADex : x.acct .dex = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
    have hASt : x.acct .state = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
    have hAVault : x.acct .vault = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
    have hAMint : x.acct .mint = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
    rw [hADex, hASt, hAVault, hAMint]
    have hAmtIx : byteArrayReadU64 (amountIx (Percolator.InsuranceModule.poolWithdrawOp k) 40_000) 1 = 40_000 := by
      dsimp only [Percolator.InsuranceModule.poolWithdrawOp]
      split
      · decide +kernel
      · decide +kernel
    have hAuthW : byteArrayReadPubkey bufInsMktAcct.data bk.authority.toNat = abiWOwnerKey := by
      dsimp only [bk, Percolator.Verify.PromiseCoreDebitFwd.bucket]
      split
      · exact hP.insAuth
      · exact hP.bufAuth
    have hCashW : byteArrayReadU64 bufInsMktAcct.data bk.cash.toNat = 200_000 := by
      dsimp only [bk, Percolator.Verify.PromiseCoreDebitFwd.bucket]
      split
      · exact hP.ins
      · exact hP.buf
    have hTotW : byteArrayReadU64 bufInsDexAcct.data bk.total.toNat = 200_000 := by
      dsimp only [bk, Percolator.Verify.PromiseCoreDebitFwd.bucket]
      split
      · exact hP.totIns
      · exact hP.totBuf
    have hVbW : byteArrayReadU64 bufInsDexAcct.data Dex.vaultBalanceOff.toNat = 1_000_000 := hP.vaultBal
    have hDecB : byteArrayRead bufInsDexAcct.data Dex.decimalsOff.toNat = 6 := by decide +kernel
    have hBumpB : byteArrayRead bufInsDexAcct.data Dex.vaultBumpOff.toNat = 255 := by decide +kernel
    dsimp only [x, Query.inputs, idx, vaultIndex, vaultSlotFin]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hAmtIx, hAuthW, hCashW, hTotW, hVbW, hDecB, hBumpB]
    exact ⟨by simp [amountIx, ByteArray.size], by decide, rfl, rfl, rfl, rfl, rfl, hP.dexSz ▸ rfl, hP.dexMagic,
      rfl, hP.mktSz ▸ rfl, hP.mktMagic, hP.mktDex, by decide, rfl, Or.inl rfl,
      hP.quoteMint, hP.vaultPda, rfl, rfl, by decide, by decide, by decide, trivial,
      by decide, by decide, rfl, trivial, trivial⟩
  have hPerf := payout_performs S (Nat.le_refl 7) bk.authority bk.cash bk.total false false
    hAuthFit bk.cashFits bk.totalFits hEv
  simp only [Bool.false_eq_true, ↓reduceIte] at hPerf
  refine ⟨u, ?_⟩
  change Percolator.Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () u
  rw [hDisp]
  unfold Percolator.Verify.PromiseCoreDebitFwd.draw runVault7
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (Nat.le_refl 7) fun j _ => S.nonDup j).run).trans ?_
  dsimp only
  have hFun :
      (fun i : VaultSlot => match i with
          | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
          | .tok => S.slots.slotPtr 3 | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
          | .tokProg => S.slots.slotPtr 6) = cur.slot := by
    funext i
    cases i
    all_goals rfl
  have hRunEq :
      (payoutHandler bk.authority bk.cash bk.total false).run (pure 0)
        (Query.Cursor.fixed (fun i : VaultSlot => match i with
            | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
            | .tok => S.slots.slotPtr 3 | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
            | .tokProg => S.slots.slotPtr 6) (TxBuilderAuto.ixSlice S.slots) S.slots.progIdPtr) S.slots.sPre =
      (payoutHandler bk.authority bk.cash bk.total false).run (pure 0) cur S.slots.sPre := by
    rw [hFun]
    rfl
  refine hRunEq.trans ?_
  rw [hPerf]
  dsimp only [payoutHandler, LeanSVM.Verify.VerifiedCpiHandler.splAfter,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after, Percolator.Core.Impl.payoutSplCall,
    cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
  rw [wordStores_cons, wordStores_nil, wordStores_cons, wordStores_cons, wordStores_nil]
  refine Eq.trans (LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run_token _ ?_) ?_
  · exact hJ.tokenKey
  dsimp only [LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.send]
  exact hCpiRun.run

private theorem op9_localSetup (sg : List Pubkey) :
    LocalTxSetup bufInsChain wInsMetas sg (withdrawInsuranceIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op21_localSetup (sg : List Pubkey) :
    LocalTxSetup bufInsChain cRewMetas sg (claimRewardIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op9_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain wInsMetas [abiWOwnerKey] (withdrawInsuranceIx 40_000) abiVaultPid) = .ok () t := by
  have S := op9_localSetup [abiWOwnerKey]
  have hTag : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) =
      Percolator.InsuranceModule.poolWithdrawOp 0 := by
    have h0 := S.ixByte 0 (by decide)
    rw [u64_add_0] at h0
    exact h0.trans (by decide)
  exact draw_dispatch_ok 0 rfl rfl S hTag

private theorem op21_dispatch_ok_of
    (S : LocalTxSetup bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid) = .ok () t := by
  have hDisp := dispatch_op21_eq S (by decide) (by decide)
  have hL := bufIns_lookups
  have hP := bufIns_data_props
  have hA0 : S.slots.acct ⟨0, by decide⟩ = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
  have hA1 : S.slots.acct ⟨1, by decide⟩ = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have hA3 : S.slots.acct ⟨3, by decide⟩ = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
  have hA4 : S.slots.acct ⟨4, by decide⟩ = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
  have hA5 : S.slots.acct ⟨5, by decide⟩ = openUserTokAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1
  have f0 := S.facts 0 (by decide)
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := hA0 ▸ hP.dexSz
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = Market.size.toNat := hA1 ▸ hP.mktSz
  let s1 := S.slots.sPre.writeU64 (S.slots.dataPtr 1 + Market.rewardAccruedOff) (200_000 - 40_000)
  let s2 := s1.writeU64 (S.slots.dataPtr 0 + Dex.totalRewardsOff) (200_000 - 40_000)
  let stg := s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) (1_000_000 - 40_000)
  have own (j : Nat) (hj : j < cRewMetas.length)
      (hd : (⟨j, hj⟩ : Fin cRewMetas.length) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩])
      (off : UInt64) (fit : off.toNat + 8 ≤ (S.slots.acct ⟨j, hj⟩).data.size) (v : UInt64) {u : SvmState}
      (hu : MemStackOr S.slots.sPre u (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩])) :
      MemStackOr S.slots.sPre (u.writeU64 (AccountView.dataPtr (S.slots.slotPtr j) + off) v)
        (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    hu.trans_same ((memStackOr_writeU64 v ((S.facts j hj).field fit).2.1).weaken
      (fun _ hx => WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨j, hj⟩) hd rfl (off := off) (w := 8)
        (Nat.le_trans fit (Nat.le_add_right _ _)) hx))
  have hStagedFrame : MemStackOr S.slots.sPre stg (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    own 0 (by decide) (by simp) Dex.vaultBalanceOff (by
        rw [hSz0]
        decide) _
      (own 0 (by decide) (by simp) Dex.totalRewardsOff (by
          rw [hSz0]
          decide) _
        (own 1 (by decide) (by simp) Market.rewardAccruedOff (by
            rw [hSz1]
            decide) _ (fun _ _ => rfl)))
  have hStagedEq : stg = { S.slots.sPre with mem := stg.mem, stackSp := S.slots.sPre.stackSp } :=
    writeU64_3_eq_mk S.slots.sPre _ _ _ _ _ _
  have hTI := pdaTransferInputs S (tok := ⟨6, by decide⟩) (src := ⟨4, by decide⟩)
    (mint := ⟨3, by decide⟩) (dst := ⟨5, by decide⟩) (auth := ⟨4, by decide⟩)
    (by simp) (S.metaWritable ⟨4, by decide⟩ rfl) (S.metaWritable ⟨5, by decide⟩ rfl)
    (by
      rw [hA4, hA3, hA5]
      exact bufIns_withdraw_splFacts)
  have hJ := transferInputs_after S hTI
    (by
      rw [hA4]
      rfl)
    (by
      rw [hA5]
      rfl) hStagedEq hStagedFrame (by simp)
  have hSeed : readPubkey stg (AccountView.keyPtr (S.slots.slotPtr 0)) = abiDexKey :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots hStagedFrame (S.nonDup ⟨0, by decide⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, by decide⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans f0.key
  have hAuth : accKey stg (S.slots.slotPtr 4) = abiVaultKey :=
    key_after S hStagedFrame (i := ⟨4, by decide⟩) (by simp)
  have hCaller : stg.callerProgramId = pubkeyToBytes abiVaultPid :=
    (congrArg SvmState.callerProgramId hStagedEq).trans
      (serializeTx_resets_runtime bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid).2.2.2.2
  obtain ⟨⟨⟩, u, hCpiRun, _, _⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := 255) hJ (stackRoom_of_same_sp hStagedEq (S.room (by decide)))
    (inAccMem_iff_spanValid.mpr f0.keySpan) (hCaller ▸ (rfl : (pubkeyToBytes abiVaultPid).length = 32))
    (by
      rw [hSeed, hCaller, hAuth]
      exact concreteTypedWorld.hVaultDerived)
    (hAuth.symm ▸ concreteTypedWorld.hVaultOff)
  let idx : VaultSlot → Fin cRewMetas.length := rewardIndex (Nat.le_refl 7)
  let x := Query.inputs bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
  have hEv : claimRewardHandler.eval x 0 =
      .ok (⟨40_000, 200_000, 200_000, 1_000_000, 6, 255⟩, (160_000, 160_000, 960_000),
        [(Market.rewardAccruedOff, 160_000)],
        [(Dex.totalRewardsOff, 160_000), (Dex.vaultBalanceOff, 960_000)]) := by
    unfold claimRewardHandler
    rw [payoutHandler_eval_ok_iff]
    have hADex : x.acct .dex = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
    have hASt : x.acct .state = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
    have hAVault : x.acct .vault = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
    have hAMint : x.acct .mint = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
    rw [hADex, hASt, hAVault, hAMint]
    have hAmtIx : byteArrayReadU64 (claimRewardIx 40_000) 1 = 40_000 := by decide +kernel
    have hDecB : byteArrayRead bufInsDexAcct.data Dex.decimalsOff.toNat = 6 := by decide +kernel
    have hBumpB : byteArrayRead bufInsDexAcct.data Dex.vaultBumpOff.toNat = 255 := by decide +kernel
    have hRewW : byteArrayReadU64 bufInsMktAcct.data Market.rewardAccruedOff.toNat = 200_000 := hP.rewAcc
    have hTotRewW : byteArrayReadU64 bufInsDexAcct.data Dex.totalRewardsOff.toNat = 200_000 := hP.totRew
    have hVbW : byteArrayReadU64 bufInsDexAcct.data Dex.vaultBalanceOff.toNat = 1_000_000 := hP.vaultBal
    dsimp only [x, Query.inputs, idx, rewardIndex, rewardSlotFin]
    simp only [Bool.true_and, hAmtIx, hRewW, hTotRewW, hVbW, hDecB, hBumpB]
    exact ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, hP.dexSz ▸ rfl, hP.dexMagic,
      rfl, hP.mktSz ▸ rfl, hP.mktMagic, hP.mktDex, by decide, hP.rewRec, Or.inl rfl,
      hP.quoteMint, hP.vaultPda, rfl, rfl, by decide, by decide, by decide, rfl,
      by decide, by decide, rfl, trivial, trivial⟩
  have hPerf := payout_performs S (Nat.le_refl 7) Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true true (by decide) (by decide) (by decide) hEv
  simp only [↓reduceIte] at hPerf
  refine ⟨u, ?_⟩
  rw [hDisp]
  unfold handleClaimReward runReward7 claimRewardHandler
  simp only [RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (Nat.le_refl 7) fun j _ => S.nonDup j).run).trans ?_
  dsimp only
  have hFun :
      (fun i : VaultSlot => match i with
          | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
          | .mint => S.slots.slotPtr 3 | .vault => S.slots.slotPtr 4 | .tok => S.slots.slotPtr 5
          | .tokProg => S.slots.slotPtr 6) = cur.slot := by
    funext i
    cases i
    all_goals rfl
  have hRunEq :
      (payoutHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true).run (pure 0)
        (Query.Cursor.fixed (fun i : VaultSlot => match i with
            | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
            | .mint => S.slots.slotPtr 3 | .vault => S.slots.slotPtr 4 | .tok => S.slots.slotPtr 5
            | .tokProg => S.slots.slotPtr 6) (TxBuilderAuto.ixSlice S.slots) S.slots.progIdPtr) S.slots.sPre =
      (payoutHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true).run
        (pure 0) cur S.slots.sPre := by
    rw [hFun]
    rfl
  refine hRunEq.trans ?_
  rw [hPerf]
  dsimp only [payoutHandler, LeanSVM.Verify.VerifiedCpiHandler.splAfter,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after, Percolator.Core.Impl.payoutSplCall,
    cur, Query.slotCursor, idx, rewardIndex, rewardSlotFin]
  rw [wordStores_cons, wordStores_nil, wordStores_cons, wordStores_cons, wordStores_nil]
  refine Eq.trans (LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run_token _ ?_) ?_
  · exact hJ.tokenKey
  dsimp only [LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.send]
  exact hCpiRun.run

private theorem op21_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid) = .ok () t :=
  op21_dispatch_ok_of (op21_localSetup [abiWOwnerKey])

private theorem dex_with_vb_tr (d : Dex) (v t : UInt64) :
    ({ d with vaultBalance := v, totalRewards := t }).vaultBalance = v ∧
    ({ d with vaultBalance := v, totalRewards := t }).totalRewards = t := ⟨rfl, rfl⟩

private theorem mkt_with_rew (m : Market) (v : UInt64) : ({ m with rewardAccrued := v }).rewardAccrued = v := rfl

/-! ### 5. The 2 Non-Vacuity Witnesses & Master Theorem `bufferAndIns_complete` -/

theorem op9_2022_dispatch_ok :
    Contract.succeeded (Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi bufIns2022Chain wIns2022Metas [abiWOwnerKey]
        (withdrawInsuranceIx 40_000) abiVaultPid token2022CpiHandler)) = true :=
  (op9_iff_and_t22_nv (op9_localSetup [abiWOwnerKey])
    (coreOk_of_dispatch_ok op9_dispatch_ok.choose_spec)).2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem mk_cRew_nv {c c0 c22 : Chain} {pid dex mkt auth dst mint vault : Pubkey}
    {d0 m0 v0 dst0 v22 dst22 : ChainAcct} {amt : UInt64}
    {ms22 : List TxAccMeta} {hLen22 : 7 ≤ ms22.length}
    (hc : c = c0)
    (hms22 : ms22 = claimRewardMetas dex mkt auth mint vault dst splToken2022ProgId)
    (hS : LocalTxSetup c0 (claimRewardMetas dex mkt auth mint vault dst) [auth]
      (claimRewardIx amt) pid)
    (hLive : VaultLive c0 (claimRewardMetas dex mkt auth mint vault dst))
    (hNe22 : pid ≠ splToken2022ProgId) (hPos : 0 < (claimRewardIx amt).size)
    (hOp : byteArrayRead (claimRewardIx amt) 0 = IxOp.claimReward) (hAmtPos : 0 < amt)
    (hAmtNe0 : (amt == 0) = false)
    (hAmtRead : byteArrayReadU64 (claimRewardIx amt) 1 = amt)
    (hLd : c0.accts dex = some d0) (hLm : c0.accts mkt = some m0)
    (hLv : c0.accts vault = some v0) (hLdst : c0.accts dst = some dst0)
    (hSol0 : dexSolvent (Dex.readBytes d0.data))
    (hOk : coreOk c0 pid (claimRewardMetas dex mkt auth mint vault dst) [auth]
      (claimRewardIx amt) = true)
    (hTail :
      let ms1 := claimRewardMetas dex mkt auth mint vault dst splTokenProgId
      let ix1 := claimRewardIx amt
      let x1 := Query.inputs c ms1 [auth] ix1 pid (payoutSlotIdx true (Nat.le_refl 7))
      let h1 := payoutV1Handler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true
      let s1 : Scope := ⟨pid, ms1, [auth]⟩
      let ix22 := claimRewardIx amt
      let x22 := Query.inputs c22 ms22 [auth] ix22 pid (payoutSlotIdx true hLen22)
      let h22 := payoutEffHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true false
      let s22 : Scope := ⟨pid, ms22, [auth]⟩
      let r22 := Percolator.Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c22 ms22 [auth] ix22 pid token2022CpiHandler)
      (∀ v res fs₁ fs₂, h1.eval x1 0 = .ok (v, res, fs₁, fs₂) → SplChainPreV1SelfAuth payoutSplCall x1 v pid) ∧
      SplModelPred h1 payoutSplCall x1 0 s1 (payoutVaultPda dex) ∧
      (runCore c pid ms1 [auth] ix1).accts =
        (h1.splModel payoutSplCall x1 0 c.acctOrEmpty).commit s1 c ∧
      LocalTxSetup c22 ms22 [auth] ix22 pid ∧
      0 < ix22.size ∧ byteArrayRead ix22 0 = IxOp.claimReward ∧ (0 : UInt64) < amt ∧
      c22.accts vault = some v22 ∧
      c22.accts dst = some dst22 ∧
      dst22.owner = splToken2022ProgId ∧ dst22.data.size = 170 ∧
      (∀ v res fs₁ fs₂, h22.eval x22 0 = .ok (v, res, fs₁, fs₂) →
        SplChainPre2022SelfAuth payoutSplCall false x22 v pid) ∧
      SplModelPred h22.toCpiHandler payoutSplCall x22 0 s22 (payoutVaultPda dex) ∧
      Contract.succeeded r22 = true ∧
      (commitStep c22 s22 r22).accts =
        (h22.model x22 0 c22.acctOrEmpty).commit s22 c22) :
    ClaimRewardBooksAndAuthNV := by
  subst hc
  subst hms22
  let ms := claimRewardMetas dex mkt auth mint vault dst
  obtain ⟨dex', mkt', auth', dst', mint', vault', tok', rest', d', m', hMs,
    _, _, _, _, _, _, hdFound, hdRead, hSolKeep, hmFound, hmRead, _, hSpl⟩ :=
    claimRewardBooksAndAuth_proved.1 c pid ms [auth] (claimRewardIx amt)
      hS hLive hNe22 hPos hOp hOk
  unfold ms claimRewardMetas at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨_, ⟨⟨v', hvFound, _, hvAmt⟩, ⟨dst'', hdstFound, _, hdstAmt⟩⟩, _⟩ := hSpl rfl
  have hDexEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLd
  have hMktEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLm
  have hVaultEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLv
  have hDestEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLdst
  have hClaimEq : (if byteArrayReadU64 (claimRewardIx amt) 1 == 0 then
      (Market.readBytes (c.acctOrEmpty mkt).data).rewardAccrued
      else byteArrayReadU64 (claimRewardIx amt) 1) = amt := by
    rw [hAmtRead, hAmtNe0]
    rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at hdRead hmRead hvAmt hdstAmt
  exact ⟨c, pid, dex, mkt, auth, dst, mint, vault, d0, m0, v0, dst0, d', m', v', dst'', amt,
    c22, pid, dex, mkt, auth, dst, mint, vault, v22, dst22, amt, Nat.le_refl 7, hLen22,
    ⟨hS, hLive, hNe22, hPos, hOp, hAmtPos, hLd, hLm, hLv, hLdst, hSol0, hOk,
    hdFound, hmFound, hvFound, hdstFound,
    by simp only [Bool.false_eq_true, ↓reduceIte]
       rw [congrArg Dex.vaultBalance hdRead, (dex_with_vb_tr ..).1, hClaimEq, hDexEq],
    by simp only [Bool.false_eq_true, ↓reduceIte]
       rw [congrArg Dex.totalRewards hdRead, (dex_with_vb_tr ..).2, hClaimEq, hDexEq],
    by simp only [Bool.false_eq_true, ↓reduceIte]
       rw [congrArg Market.rewardAccrued hmRead, mkt_with_rew, hClaimEq, hMktEq],
    by rw [hvAmt, hClaimEq, hVaultEq],
    by rw [hdstAmt, hClaimEq, hDestEq],
    hSolKeep (hDexEq.symm ▸ hSol0)⟩,
    hTail⟩

theorem claimRewardBooksAndAuthNV_proved : ClaimRewardBooksAndAuthNV := by
  have hS := op21_localSetup [abiWOwnerKey]
  have hOk := coreOk_of_dispatch_ok op21_dispatch_ok.choose_spec
  exact mk_cRew_nv (c := WitnessAuto.mkChain 1 bufInsAccts) (c0 := bufInsChain) (c22 := bufIns2022Chain)
    (ms22 := cRew2022Metas) (hLen22 := Nat.le_refl 7)
    rfl rfl hS (bufIns_vaultLive cRewMetas) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) bufIns_lookups.1 bufIns_lookups.2.1 bufIns_lookups.2.2.1
    bufIns_lookups.2.2.2.1 bufIns_data_props.solvent hOk (op21_iff_and_t22_nv hS hOk)

theorem claimRewardRejectsUnauthorizedNV_proved : ClaimRewardRejectsUnauthorizedNV := by
  have S := op21_localSetup []
  have hPos : 0 < (claimRewardIx 40_000).size := by decide
  have hOp : byteArrayRead (claimRewardIx 40_000) 0 = IxOp.claimReward := by decide
  obtain ⟨hFail, hKeep⟩ := claimRewardRejectsUnauthorized_proved bufInsChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (claimRewardIx 40_000)
    S hPos hOp (Or.inl (by simp))
  have hSignedOk := coreOk_of_dispatch_ok op21_dispatch_ok.choose_spec
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, bufInsMktAcct, 40_000, S, hPos, hOp, bufIns_lookups.2.1,
    bufIns_data_props.rewRec, hFail, hKeep, hSignedOk⟩

/-- Master completeness proof for Op 21 (2 promises + 2 NVs). -/
theorem bufferAndIns_complete : BufferAndInsPromises :=
  ⟨claimRewardBooksAndAuth_proved, claimRewardRejectsUnauthorized_proved,
   claimRewardBooksAndAuthNV_proved, claimRewardRejectsUnauthorizedNV_proved⟩

end Percolator.Core.Proofs
