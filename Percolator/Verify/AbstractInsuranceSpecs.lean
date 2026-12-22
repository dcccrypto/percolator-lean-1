import Percolator.Insurance.Proofs.InsuranceDslEq
import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.AbstractInsuranceSpecsModel
import Percolator.Verify.AbstractKernelSpecsCtx
import Percolator.Verify.InsuranceContract
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.CpiInvokeAuto (signedCall_of_checked resolveMeta)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub stackOnly_preserves_hdr stackOnly_preserves_readPubkey
  stackOnly_preserves_readU64 stackOnly_of_memEqOutside)
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsuranceSpecs
open Kit
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.TxCpiFrameAuto (CfgEq)
open TypedModuleMathAndIns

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
    invalid or reused market the handler forces the cash to zero (`InsuranceDsl.lean:110-116`), so it pays `0`. -/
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
/-! ### Issue #98 companion fixes (Item 6) -/
/-- Issue #98 Item 6: `InitPool` enforces `2_060_160 ≤ rentLamports` (`(128 + InsPoolOff.size) * 6_960`). -/
theorem insuranceModule_initPool_enforces_rent_floor_168 {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleInitPool input s = .ok () s') :
    ∃ (pool payer mkt dex mint perc sys : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s ∧
      2_060_160 ≤ (s.readU64 (ix.ptr + 10)).toNat ∧
      (128 + InsPoolOff.size.toNat) * 6_960 ≤ (s.readU64 (ix.ptr + 10)).toNat := by
  unfold InsuranceModule.handleInitPool at h
  svm_symexec h
  obtain ⟨g, sG, h, _⟩ := (bind_ok_iff ..).mp h
  rw [InsuranceModule.initPoolPrefix_eq] at h
  dsimp only at h
  svm_symexec h
  replace h := peel_optLoadU8 (peel_optLoad h)
  svm_symexec h
  exact ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hparse,
    UInt64.le_iff_toNat_le.mp hreq_8, UInt64.le_iff_toNat_le.mp hreq_8⟩

def CoreBufDepositCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  credit.contract percProgId hCpi IxOp.depositBuffer MktOff.buffer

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
/-- Raw byte array snapshot of `len` bytes starting at `base` in an arbitrary `SvmState`. -/
private def rawMem (s : SvmState) (base : Ptr) (len : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin len => s.mem (base + UInt64.ofNat i.1))

private theorem rawMem_size (s : SvmState) (base : Ptr) (len : Nat) : (rawMem s base len).size = len :=
  Array.size_ofFn

private theorem rawMem_byte (s : SvmState) (base : Ptr) (len k : Nat) (hk : k < len) :
    byteArrayRead (rawMem s base len) k = s.mem (base + UInt64.ofNat k) := by
  have hk' : k < (rawMem s base len).size := (rawMem_size s base len).symm ▸ hk
  simp only [byteArrayRead, hk', ↓reduceDIte]
  exact Array.getElem_ofFn (h := hk')

private theorem rawMem_u32 (s : SvmState) (base : Ptr) (len k : Nat) (h : k + 4 ≤ len) :
    byteArrayReadU32 (rawMem s base len) k = s.readU32 (base + UInt64.ofNat k) := by
  have b (j : Nat) (hj : j < 4) :
      byteArrayRead (rawMem s base len) (k + j) = s.mem (base + UInt64.ofNat k + UInt64.ofNat j) := by
    rw [rawMem_byte _ _ _ _ (by omega), UInt64.add_assoc, ← UInt64.ofNat_add]
  unfold byteArrayReadU32 SvmState.readU32
  have b0 : byteArrayRead (rawMem s base len) k = s.mem (base + UInt64.ofNat k) := by
    simpa [UInt64.add_zero] using b 0 (by decide)
  rw [b0, b 1 (by decide), b 2 (by decide), b 3 (by decide)]
  rfl

private theorem rawMem_u64 (s : SvmState) (base : Ptr) (len k : Nat) (h : k + 8 ≤ len) :
    byteArrayReadU64 (rawMem s base len) k = s.readU64 (base + UInt64.ofNat k) := by
  unfold byteArrayReadU64 SvmState.readU64
  rw [rawMem_u32 s base len k (by omega), rawMem_u32 s base len (k + 4) (by omega),
    UInt64.ofNat_add, ← UInt64.add_assoc]
  rfl

private theorem rawU8 (s : SvmState) (b : Ptr) (n : Nat) (o : UInt64) (h : o.toNat < n) :
    byteArrayRead (rawMem s b n) o.toNat = s.readU8 (b + o) := by
  have e := rawMem_byte s b n o.toNat h
  rw [UInt64.ofNat_toNat] at e
  exact e

private theorem rawU32 (s : SvmState) (b : Ptr) (n : Nat) (o : UInt64) (h : o.toNat + 4 ≤ n) :
    byteArrayReadU32 (rawMem s b n) o.toNat = s.readU32 (b + o) := by
  simpa [UInt64.ofNat_toNat] using rawMem_u32 s b n o.toNat h

private theorem rawU64 (s : SvmState) (b : Ptr) (n : Nat) (o : UInt64) (h : o.toNat + 8 ≤ n) :
    byteArrayReadU64 (rawMem s b n) o.toNat = s.readU64 (b + o) := by
  simpa [UInt64.ofNat_toNat] using rawMem_u64 s b n o.toNat h

private theorem rawPk (s : SvmState) (b : Ptr) (n : Nat) (o : UInt64) (h : o.toNat + 32 ≤ n) :
    byteArrayReadPubkey (rawMem s b n) o.toNat = readPubkey s (b + o) := by
  unfold byteArrayReadPubkey readPubkey
  rw [rawMem_u64 s b n o.toNat (by omega), rawMem_u64 s b n (o.toNat + 8) (by omega),
    rawMem_u64 s b n (o.toNat + 16) (by omega), rawMem_u64 s b n (o.toNat + 24) (by omega)]
  simp only [UInt64.ofNat_add, UInt64.ofNat_toNat, ← UInt64.add_assoc]
  rfl

private def rawInputs {ι : Type} (p : Query.Cursor ι) (s : SvmState) : Query.Inputs ι where
  key i := accKey s (p.slot i)
  acct i := ⟨accKey s (p.slot i), accOwner s (p.slot i), s.readU64 (p.slot i + ABI.accLamportsOffset),
    rawMem s (AccountView.dataPtr (p.slot i)) (s.readU64 (p.slot i + ABI.accDataLenOffset)).toNat, false⟩
  writable i := s.readU8 (p.slot i + ABI.accIsWritableOffset) != 0
  signer i := s.readU8 (p.slot i + ABI.accIsSignerOffset) != 0
  ix := rawMem s p.ix.ptr p.ix.len.toNat
  pid := readPubkey s p.pid

private theorem rawDecodes {ι : Type} {l : Nat} (p : Query.Cursor ι) (s : SvmState)
    (hLen : l ≤ p.ix.len.toNat) (hRest : p.rest.count = 0) : Query.Decodes l (rawInputs p s) p s := by
  have hFits (i : ι) (o : UInt64) (w : Nat) (hf : Query.Fits (rawInputs p s) i o w) :
      o.toNat + w ≤ (s.readU64 (p.slot i + ABI.accDataLenOffset)).toNat := by
    unfold Query.Fits AccountRegion.fits at hf
    rwa [show ((rawInputs p s).acct i).data.size = _ from rawMem_size .., UInt64.ofNat_toNat] at hf
  refine ⟨?_, fun _ => rfl, fun _ => rfl,
    fun i => by
      change SvmStep.ok (s.readU64 (p.slot i + ABI.accDataLenOffset)) s = _
      rw [show ((rawInputs p s).acct i).data.size = _ from rawMem_size .., UInt64.ofNat_toNat],
    fun i o hf => congrArg (SvmStep.ok · s)
      (rawU8 s _ _ o (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hFits i o 1 hf))).symm,
    fun i o hf => congrArg (SvmStep.ok · s) (rawU32 s _ _ o (hFits i o 4 hf)).symm,
    fun i o hf => congrArg (SvmStep.ok · s) (rawU64 s _ _ o (hFits i o 8 hf)).symm,
    fun o ho => congrArg (SvmStep.ok · s) (rawU64 s _ _ o (Nat.le_trans ho hLen)).symm,
    by rw [show (rawInputs p s).ix.size = _ from rawMem_size .., UInt64.ofNat_toNat],
    fun o ho => congrArg (SvmStep.ok · s) (rawU8 s _ _ o (by
      dsimp only [rawInputs] at ho
      rw [rawMem_size] at ho
      omega)).symm,
    fun o ho => congrArg (SvmStep.ok · s) (rawU64 s _ _ o (by
      dsimp only [rawInputs] at ho
      rwa [rawMem_size] at ho)).symm,
    fun _ => rfl, hRest ▸ rfl, trivial⟩
  intro k hk
  cases k with
  | program => rfl
  | account i => rfl
  | owner i => rfl
  | field i o => exact (rawPk s _ _ o (hFits i o 32 hk)).symm

/-- Exact account checks and field values read by `(withdrawQuery k).run` at entry state `s`. -/
structure Kit.WithdrawReadFacts (k : UInt8)
    (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) (a : WithdrawRead) : Prop where
  ne : accKey s pool ≠ accKey s receipt
  wPool : s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0
  wRec : s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0
  auth : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0
  poolOwn : accOwner s pool = readPubkey s progId
  poolLen : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset)
  poolMag : s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL
  coreEq : accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg)
  dexEq : accKey s dex = readPubkey s (AccountView.dataPtr pool + InsPoolOff.dex)
  mktEq : accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market)
  mintEq : accKey s mint = readPubkey s (AccountView.dataPtr pool + InsPoolOff.quoteMint)
  recOwn : accOwner s receipt = readPubkey s progId
  recLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size
  recMag : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT
  recPool : readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool
  recOwner : readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner
  burnPos : 0 < a.burn
  curLe : a.curSh ≤ a.totSh
  burnLe : a.burn ≤ a.curSh
  totPos : 0 < a.totSh
  burnEq : a.burn = s.readU64 (ix.ptr + 1)
  minEq : a.minPayout = if ix.len >= 17 then s.readU64 (ix.ptr + 9) else 0
  curEq : a.curSh = s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)
  totEq : a.totSh = s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
  cdEq : a.cd = s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)
  depEq : a.depSlot = s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)
  delayEq : a.delay = s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)
  pendEq : a.pendingSh = s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)
  reqSlotEq : a.oldReqSlot = s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot)
  unlockEq : a.unlockSlot = s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)
  capEq : a.exitCap = s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)
  oldMinEq : a.oldMin = s.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)
  bumpEq : a.bump = s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)
  insEq : a.ins =
    if (decide (accOwner s mkt = accKey s percProg) &&
        decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) then
      (if (s.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
          s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
            s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId))
        then s.readU64 (AccountView.dataPtr mkt + poolCashOff k) else 0)
    else 0
  wDexEq : a.wDex = (s.readU8 (dex + ABI.accIsWritableOffset) != 0)
  wMktEq : a.wMkt = (s.readU8 (mkt + ABI.accIsWritableOffset) != 0)
  wDestEq : a.wDest = (s.readU8 (destTok + ABI.accIsWritableOffset) != 0)
  wVaultEq : a.wVault = (s.readU8 (vaultPda + ABI.accIsWritableOffset) != 0)
  tokOkEq : a.tokOk = decide (accKey s tokProg = splTokenProgId ∨ accKey s tokProg = splToken2022ProgId)

/-- Exact post-clock plan properties extracted from `(withdrawCompute a slot).eval`. -/
structure Kit.WithdrawPlanFacts (a : WithdrawRead) (slot capLimit livePayout : UInt64)
    (plan : WithdrawPlan) : Prop where
  cdOk : 0 < a.cd.toNat → a.depSlot.toNat + a.cd.toNat < 2 ^ 64 ∧ a.depSlot.toNat + a.cd.toNat ≤ slot.toNat
  capZero : a.delay = 0 → capLimit = 0xFFFFFFFFFFFFFFFF
  capPos : 0 < a.delay.toNat →
    0 < a.pendingSh.toNat ∧ a.burn.toNat ≤ a.pendingSh.toNat ∧ a.unlockSlot.toNat ≤ slot.toNat ∧
    capLimit.toNat = MathSpecs.floorMulDiv a.burn.toNat a.exitCap.toNat a.pendingSh.toNat
  totPos : 0 < a.totSh.toNat
  liveEq : livePayout.toNat = MathSpecs.floorMulDiv a.burn.toNat a.ins.toNat a.totSh.toNat
  planEq : plan = mkWithdrawPlan a capLimit livePayout
  minOk : a.minPayout ≤ plan.payout
  gatesOk : 0 < plan.payout →
    a.wDex = true ∧ a.wMkt = true ∧ a.wDest = true ∧ a.wVault = true ∧ a.tokOk = true

/-- Pure extraction of cooldown, queue cap, live pro-rata payout, `minPayout`, and CPI gates. -/
theorem Kit.withdrawComputeEval_ok {a : WithdrawRead} {slot : UInt64} {plan : WithdrawPlan}
    (h : (withdrawCompute a slot).eval = .ok plan) :
    ∃ capLimit livePayout : UInt64, WithdrawPlanFacts a slot capLimit livePayout plan := by
  unfold withdrawCompute withdrawComputeSpec at h
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_when, Query.Scalar.eval_ok_ite,
    Query.Scalar.eval_ok_require, Query.Scalar.eval_ok_pure, Query.exists_unit,
    decide_eq_true_eq, decide_eq_false_iff_not, gt_iff_lt] at h
  obtain ⟨hCd, capLimit, hCap, livePayout, hLive, hMin, hPos, hPlan⟩ := h
  have md {x y d r : UInt64} (hm : (Query.Scalar.mulDiv x y d).eval = .ok r) :
      0 < d.toNat ∧ r.toNat = MathSpecs.floorMulDiv x.toNat y.toNat d.toNat := by
    dsimp only [Query.Scalar.mulDiv] at hm
    split at hm
    · rename_i hmd
      rw [← Except.ok.inj hm, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmd.2]
      exact ⟨Nat.pos_of_ne_zero fun hz => hmd.1 (UInt64.toNat_inj.mp hz), rfl⟩
    · cases hm
  have hLiveOk := md hLive
  refine ⟨capLimit, livePayout, ⟨fun hpos => ?_, fun h0 => ?_, fun hd => ?_,
    hLiveOk.1, hLiveOk.2, hPlan.symm, hPlan.symm ▸ hMin, hPlan.symm ▸ hPos⟩⟩
  · obtain ⟨u, hAdd, hGe⟩ := hCd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hpos)
    dsimp only [Query.Scalar.add] at hAdd
    split at hAdd
    · rename_i hnw
      cases hAdd
      exact ⟨hnw, u64_add_toNat_noWrap hnw ▸ UInt64.le_iff_toNat_le.mp hGe⟩
    · cases hAdd
  · rcases hCap with ⟨hd, _⟩ | ⟨_, heq⟩
    · exact absurd (h0 ▸ hd) (by decide)
    · exact heq.symm
  · rcases hCap with ⟨_, hp, hb, hu, hMd⟩ | ⟨hnd, _⟩
    · exact ⟨UInt64.lt_iff_toNat_lt.mp hp, UInt64.le_iff_toNat_le.mp hb,
        UInt64.le_iff_toNat_le.mp hu, (md hMd).2⟩
    · exact absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hd) hnd

/-- Intermediate state after the 1 pool write and 6 receipt writes of `handleWithdrawK`. -/
abbrev Kit.withdrawMidState (s1 : SvmState) (pool receipt : AccountView) (plan : WithdrawPlan) : SvmState :=
  let t0 := s1.writeU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) plan.newTotSh
  let t1 := t0.writeU64 (AccountView.dataPtr receipt + InsRecOff.shares) plan.newRecSh
  let t2 := t1.writeU64 (AccountView.dataPtr receipt + InsRecOff.minShares) plan.newMin
  let t3 := t2.writeU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) plan.newPending
  let t4 := t3.writeU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) plan.newReqSlot
  let t5 := t4.writeU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) plan.newUnlock
  t5.writeU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) plan.newCap

/-- Unified fast peel of `handleWithdrawK k input s = .ok () s'` down to `s1` (single clock read),
    `withdrawMidState` (1 pool + 6 receipt writes), and `withdrawAfter`. Needs no stack hypothesis. -/
theorem Kit.withdrawKPeel {k : UInt8} {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleWithdrawK k input s = .ok () s') :
    insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧ cursorChain% destTok,
      AccountView.requireNonDup mkt PErr.aliasedAccounts s = .ok () s ∧
      ∃ (a : WithdrawRead) (curSlot capLimit livePayout : UInt64) (s1 : SvmState) (plan : WithdrawPlan),
        WithdrawReadFacts k pool receipt owner dex mkt destTok mint vaultPda tokProg percProg ix progId s a ∧
        InsuranceModule.getClockSlot s = .ok curSlot s1 ∧
        WithdrawPlanFacts a curSlot capLimit livePayout plan ∧
        withdrawAfter k a curSlot plan (Query.Cursor.fixed (fun i => match i with
          | .pool => pool | .receipt => receipt | .owner => owner | .dex => dex | .mkt => mkt
          | .dest => destTok | .mint => mint | .vault => vaultPda | .token => tokProg | .core => percProg)
            ix progId) (withdrawMidState s1 pool receipt plan) = .ok () s' := by
  rw [InsuranceModule.handleWithdrawK_eq] at h
  svm_symexec h using [InsuranceModule.requireNonDup]
  let cur : Query.Cursor WithdrawPos := (Query.Cursor.fixed (fun i => match i with
    | .pool => pool | .receipt => receipt | .owner => owner | .dex => dex | .mkt => mkt
    | .dest => destTok | .mint => mint | .vault => vaultPda | .token => tokProg | .core => percProg) ix progId)
  let x := rawInputs cur s
  have hPkt : cur.ix.len.toNat = x.ix.size := (rawMem_size ..).symm
  have hRun : (withdrawAction k).run getClockSlot cur s = .ok () s' := h
  have hRunUnf := hRun
  dsimp only [withdrawAction, Query.CpiUpdate2.run] at hRunUnf
  obtain ⟨hIx9b, h1⟩ := SvmPeel.bind_require_ok hRunUnf
  have hIx9 : 9 ≤ ix.len.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx9b)
  obtain ⟨a0, s0, hQ0, h2⟩ := (bind_ok_iff ..).mp h1
  rw [(withdrawQuery k).valid (rawDecodes cur s hIx9 rfl)
    (PromiseInsBufDelayedExitFwd.withdraw_bounded k x (hPkt ▸ hIx9))] at hQ0
  change Query.result s ((withdrawQuery k).eval x) = _ at hQ0
  cases hQEv : (withdrawQuery k).eval x with
  | error => simp [hQEv, Query.result] at hQ0
  | ok a =>
    rw [hQEv] at hQ0
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hQ0
    obtain ⟨curSlot, s1, hClk, -⟩ := (bind_ok_iff ..).mp h2
    have hPerf := (withdrawAction k).performs (PromiseInsBufDelayedExitFwd.withdraw_bounded k) hPkt
      (fun h => rawDecodes cur s (hPkt.symm ▸ h) rfl) hClk
    rw [hRun] at hPerf
    cases hEv : (withdrawAction k).eval x curSlot with
    | error =>
      rw [hEv] at hPerf
      obtain ⟨_, hc⟩ := hPerf
      cases hc
    | ok r =>
      obtain ⟨a', plan, fs1, fs2⟩ := r
      rw [hEv] at hPerf
      obtain ⟨_, hQEv', hCEv, rfl, rfl⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
      cases Except.ok.inj (hQEv'.symm.trans hQEv)
      obtain ⟨capLimit, livePayout, hPlan⟩ := withdrawComputeEval_ok hCEv
      dsimp only [Query.CpiUpdate2.Performs, withdrawAction, withdrawPoolWrites, withdrawReceiptWrites,
        Writes.words, wordStores] at hPerf
      have hRead : WithdrawReadFacts k pool receipt owner dex mkt destTok mint vaultPda tokProg percProg
          ix progId s a := by
        svm_query_ok [withdrawQuery, queryIsTokenProg] at hQEv
        obtain ⟨hNe, hWP, hWR, hAuth, ⟨hPOwn, hPLen, hPMag⟩, hCore, hDex, hMkt, hMint,
          hROwn, hRLen, hRMag, hRPool, hROwn', _, mp, hMp, hBPos, hCLe, hBLe, hTPos, cash, hCash, hEq⟩ := hQEv
        dsimp only [x, rawInputs, cur, Query.Key.get] at *
        have hPLen' : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset) := by
          simpa [rawMem_size, UInt64.ofNat_toNat] using hPLen
        have hRLen' : s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size := by
          simpa [rawMem_size, UInt64.ofNat_toNat] using hRLen
        have hPLenNat := UInt64.le_iff_toNat_le.mp hPLen'
        have hRLenNat := congrArg UInt64.toNat hRLen'
        have p32 (o : UInt64) (hf : o.toNat + 32 ≤ InsPoolOff.size.toNat) :=
          rawPk s (AccountView.dataPtr pool) (s.readU64 (pool + ABI.accDataLenOffset)).toNat o (by omega)
        have r32 (o : UInt64) (hf : o.toNat + 32 ≤ InsRecOff.size.toNat) :=
          rawPk s (AccountView.dataPtr receipt) (s.readU64 (receipt + ABI.accDataLenOffset)).toNat o (by omega)
        have p64 (o : UInt64) (hf : o.toNat + 8 ≤ InsPoolOff.size.toNat) :=
          rawU64 s (AccountView.dataPtr pool) (s.readU64 (pool + ABI.accDataLenOffset)).toNat o (by omega)
        have r64 (o : UInt64) (hf : o.toNat + 8 ≤ InsRecOff.size.toNat) :=
          rawU64 s (AccountView.dataPtr receipt) (s.readU64 (receipt + ABI.accDataLenOffset)).toNat o (by omega)
        have ix64 (o : UInt64) (hf : o.toNat + 8 ≤ 9) := rawU64 s ix.ptr ix.len.toNat o (by omega)
        replace hCore := (of_decide_eq_true hCore).trans (p32 InsPoolOff.percolatorProg (by decide))
        replace hDex := (of_decide_eq_true hDex).trans (p32 InsPoolOff.dex (by decide))
        replace hMkt := (of_decide_eq_true hMkt).trans (p32 InsPoolOff.market (by decide))
        replace hMint := (of_decide_eq_true hMint).trans (p32 InsPoolOff.quoteMint (by decide))
        replace hRPool := (r32 InsRecOff.pool (by decide)).symm.trans (of_decide_eq_true hRPool)
        replace hROwn' := (r32 InsRecOff.owner (by decide)).symm.trans (of_decide_eq_true hROwn')
        rw [rawU32 s (AccountView.dataPtr pool) (s.readU64 (pool + ABI.accDataLenOffset)).toNat InsPoolOff.magic (by
          have : InsPoolOff.magic.toNat + 4 ≤ InsPoolOff.size.toNat := by decide
          omega)] at hPMag
        rw [rawU32 s (AccountView.dataPtr receipt) (s.readU64 (receipt + ABI.accDataLenOffset)).toNat
          InsRecOff.magic (by
          have : InsRecOff.magic.toNat + 4 ≤ InsRecOff.size.toNat := by decide
          omega)] at hRMag
        simp only [ix64 1 (by decide), r64 InsRecOff.shares (by decide),
          p64 InsPoolOff.totalShares (by decide)] at hBPos hCLe hBLe hTPos hEq
        have hMpEq : mp = if ix.len >= 17 then s.readU64 (ix.ptr + 9) else 0 := by
          dsimp only [Query.branch] at hMp
          simp only [rawMem_size, UInt64.ofNat_toNat] at hMp
          by_cases h17 : ix.len >= 17
          · simp only [h17, decide_true, ↓reduceIte] at hMp ⊢
            have h17' : 17 ≤ ix.len.toNat := UInt64.le_iff_toNat_le.mp h17
            have h9 : (9 : UInt64).toNat = 9 := rfl
            exact (Except.ok.inj hMp).symm.trans (rawU64 s ix.ptr ix.len.toNat 9 (by omega))
          · simp only [h17, decide_false, Bool.false_eq_true, ↓reduceIte] at hMp ⊢
            exact (Except.ok.inj hMp).symm
        have hCashEq : cash =
            if (decide (accOwner s mkt = accKey s percProg) &&
                decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) then
              (if (s.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
                  s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
                    s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId))
                then s.readU64 (AccountView.dataPtr mkt + poolCashOff k) else 0)
            else 0 := by
          simp only [Query.branch, Query.bind, Query.pure, Pure.pure, Bind.bind, Except.bind,
            rawMem_size, UInt64.ofNat_toNat] at hCash
          split at hCash
          · rename_i hc1
            rw [ite_eq_left (by exact hc1)]
            have hMLen := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc1).2)
            rw [rawU32 s (AccountView.dataPtr mkt) (s.readU64 (mkt + ABI.accDataLenOffset)).toNat MktOff.magic (by
                have : MktOff.magic.toNat + 4 ≤ MktOff.size.toNat := by decide
                omega),
              rawU64 s (AccountView.dataPtr mkt) (s.readU64 (mkt + ABI.accDataLenOffset)).toNat MktOff.marketId (by
                have : MktOff.marketId.toNat + 8 ≤ MktOff.size.toNat := by decide
                omega),
              p64 InsPoolOff.marketId (by decide)] at hCash
            split at hCash
            · rename_i hc2
              rw [ite_eq_left (by exact hc2)]
              exact (Except.ok.inj hCash).symm.trans
                (rawU64 s (AccountView.dataPtr mkt) (s.readU64 (mkt + ABI.accDataLenOffset)).toNat
                  (poolCashOff k) (Nat.le_trans (poolCashOff_fit k) hMLen))
            · rename_i hc2
              rw [ite_eq_right (by exact hc2)]
              exact (Except.ok.inj hCash).symm
          · rename_i hc1
            rw [ite_eq_right (by exact hc1)]
            exact (Except.ok.inj hCash).symm
        subst hEq
        refine ⟨fun heq => Bool.noConfusion ((congrArg (!·) (decide_eq_true heq)).symm.trans hNe),
          bne_iff_ne.mp hWP, bne_iff_ne.mp hWR, bne_iff_ne.mp hAuth,
          of_decide_eq_true hPOwn, hPLen', hPMag, hCore, hDex, hMkt, hMint,
          of_decide_eq_true hROwn, hRLen', hRMag, hRPool, hROwn',
          hBPos, hCLe, hBLe, hTPos, rfl, hMpEq, rfl, rfl,
          p64 InsPoolOff.cooldownSlots (by decide), r64 InsRecOff.lastDepositSlot (by decide),
          p64 InsPoolOff.withdrawDelaySlots (by decide), r64 InsRecOff.pendingWithdrawShares (by decide),
          r64 InsRecOff.withdrawRequestSlot (by decide), r64 InsRecOff.withdrawUnlockSlot (by decide),
          r64 InsRecOff.exitCapPayout (by decide), r64 InsRecOff.minShares (by decide),
          rawU8 s (AccountView.dataPtr pool) (s.readU64 (pool + ABI.accDataLenOffset)).toNat InsPoolOff.bump (by
            have : InsPoolOff.bump.toNat < InsPoolOff.size.toNat := by decide
            omega),
          hCashEq, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
        hparse, UInt64.le_iff_toNat_le.mp hreq, hIx9,
        hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8,
        hrequireNonDup_4, a, curSlot, capLimit, livePayout, s1, plan, hRead, hClk, hPlan, hPerf.symm⟩

private theorem mem_recWrites (t : SvmState) (r : AccountView) (p : WithdrawPlan) (x : Ptr)
    (h : ¬ SymExec.WSpan r.dataPtr InsRecOff.size.toNat x) :
    (let t1 := t.writeU64 (r.dataPtr + InsRecOff.shares) p.newRecSh
     let t2 := t1.writeU64 (r.dataPtr + InsRecOff.minShares) p.newMin
     let t3 := t2.writeU64 (r.dataPtr + InsRecOff.pendingWithdrawShares) p.newPending
     let t4 := t3.writeU64 (r.dataPtr + InsRecOff.withdrawRequestSlot) p.newReqSlot
     let t5 := t4.writeU64 (r.dataPtr + InsRecOff.withdrawUnlockSlot) p.newUnlock
     t5.writeU64 (r.dataPtr + InsRecOff.exitCapPayout) p.newCap).mem x = t.mem x := by
  have notR (off : UInt64) (fit : off.toNat + 8 ≤ InsRecOff.size.toNat) :=
    SymExec.WSpan.not_of_shift fun hx => h (SymExec.WSpan.mono hx fit)
  rw [SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.exitCapPayout (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.withdrawUnlockSlot (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.withdrawRequestSlot (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.pendingWithdrawShares (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.minShares (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.shares (by decide))]

private theorem withdrawMid_frame {s s1 : SvmState} {pool receipt : AccountView} {plan : WithdrawPlan}
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size)
    (hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size)
    (hF1 : SymExec.SymFrame (fun _ => False) s s1) :
    MemStackOr s (withdrawMidState s1 pool receipt plan) (moduleWrites pool receipt) := by
  intro x hx
  have hPSub : (pool.dataPtr + InsPoolOff.totalShares).toNat + (8 : UInt64).toNat ≤ 2 ^ 64 :=
    Nat.le_of_lt (inAccMem_sub (off := InsPoolOff.totalShares) (w := 8) hvP (by decide)).2
  rw [withdrawMidState, mem_recWrites _ _ _ _ fun hm =>
      hx (Or.inr (Or.inl ((SymExec.WSpan.iff_inSpan (Nat.le_of_lt hvR.2)).mp hm))),
    SymExec.mem_writeU64_of_not_wspan _ _ fun hm =>
      hx (Or.inr (Or.inr ((SymExec.WSpan.iff_inSpan hPSub).mp hm)))]
  exact hF1.mem x fun hm => hx (Or.inl (hm.elim (fun h => Nat.lt_of_lt_of_le h hSpHi) False.elim))

private theorem withdrawMid_recReads {s1 : SvmState} {pool receipt : AccountView} {plan : WithdrawPlan}
    (hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size) :
    let mid := withdrawMidState s1 pool receipt plan
    mid.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = plan.newRecSh ∧
    mid.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = plan.newPending ∧
    mid.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = plan.newReqSlot ∧
    mid.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) = plan.newUnlock ∧
    mid.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = plan.newCap := by
  dsimp only [withdrawMidState]
  svm_pres_close

private theorem withdrawMid_poolShares {s1 : SvmState} {pool receipt : AccountView} {plan : WithdrawPlan}
    (hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size)
    (hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size)
    (hDisj : spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr receipt) InsRecOff.size) :
    (withdrawMidState s1 pool receipt plan).readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      plan.newTotSh := by
  have hd := spansDisjoint_sub_left (o1 := InsPoolOff.totalShares) (w1 := 8) hvP (by decide) hDisj
  have hSub := inAccMem_sub (off := InsPoolOff.totalShares) (w := 8) hvP (by decide)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine (readU64_eq_of_mem_agree (Nat.le_of_lt hSub.2) fun x ⟨hx1, hx2⟩ =>
    mem_recWrites _ _ _ _ fun hm => ?_).trans (SvmState.readU64_writeU64_same ..)
  have hi := (SymExec.WSpan.iff_inSpan (Nat.le_of_lt hvR.2)).mp hm
  dsimp only [inSpan, spansDisjoint] at hi hd
  omega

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
  obtain ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hparse, h10, hIx9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, _, a, curSlot, capLimit, livePayout, s1, plan,
    hR, hClk, hP, hAfter⟩ := withdrawKPeel h
  obtain ⟨s1', hCfg1, hF1, hSt1, hCt1, hEq1⟩ :=
    ins_clock_cpi (f := fun v => Pure.pure v) (r := curSlot) (s := s) (t := s1) (by omega)
      (CheckedDispatch.bind_ok hClk)
  obtain ⟨hSlotEq, hS1Eq⟩ := SvmStep.ok.inj hEq1
  subst hSlotEq
  cases hS1Eq
  let mid := withdrawMidState s1 pool receipt plan
  have hMidSp : mid.stackSp = s1.stackSp := rfl
  have hMidCfg : CfgEq s mid := hCfg1
  have hStMid : StackStep s mid 40 := hSt1
  have hp : (if livePayout ≤ capLimit then livePayout else capLimit) = plan.payout := by
    rw [hP.planEq]
    rfl
  obtain ⟨hPL, hPC, hPM⟩ := cappedPayout hp
  have zeroTrace (h0 : plan.payout = 0) : s'.cpiTrace = s.cpiTrace := by
    have ht := hAfter
    dsimp only [withdrawAfter] at ht
    rw [ite_eq_right (h0.symm ▸ (by decide : ¬ ((0 : UInt64) > 0)))] at ht
    exact (cpiTrace_log64 _ _ _ _ _ _ _ _ ht).trans hCt1
  have tailAll (hMktOwn : accOwner s mkt = accKey s percProg)
      (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
      (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
      (hLk : s.linkedCalleeProgs = [])
      (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k)) :
      (∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
        s'.readU64 (AccountView.dataPtr receipt + roff) = mid.readU64 (AccountView.dataPtr receipt + roff)) ∧
      ((0 < plan.payout.toNat → SplTokenSpecs.accCallerWritable s mkt = true) →
        debit.effects s mid s' pool receipt mkt (poolCashOff k) plan.payout ∧
        (0 < plan.payout.toNat →
          PoolWithdrawalInvocation s percProg mkt pool (poolWithdrawOp k) (poolTag k) plan.payout)) := by
    obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
    have hF : MemStackOr s mid (moduleWrites pool receipt) := withdrawMid_frame hSpHi hvP hvR hF1
    have ⟨hlo, hhi⟩ : StackRoom mid 793 := hStMid.room_after ⟨by omega, hSpHi⟩
    have hAfter' : withdrawAfter k a s.slot plan (Query.Cursor.fixed (fun i => match i with
        | .pool => pool | .receipt => receipt | .owner => owner | .dex => dex | .mkt => mkt
        | .dest => destTok | .mint => mint | .vault => vaultPda | .token => tokProg | .core => percProg)
          ix progId) mid = .ok () s' := hAfter
    dsimp only [withdrawAfter] at hAfter'
    by_cases hc : plan.payout > 0
    · rw [ite_eq_left hc] at hAfter'
      obtain ⟨accs7, sA, hSpA, hCfgA, hMemA, hTabA, hCpiTail⟩ :=
        peel_accs7_alloc (by omega) hhi hAfter'
      obtain ⟨⟨⟩, sC, hCpi, hLog⟩ := (bind_ok_iff ..).mp hCpiTail
      obtain ⟨-, hs'⟩ := SvmStep.ok.inj hLog
      have hFrameAlloc : MemStackOr s sA (moduleWrites pool receipt) :=
        fun x hx => (hMemA x (fun hm => hx (Or.inl hm))).trans (hF x hx)
      have hBumpEq : a.bump = sA.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) := by
        have hD5 := hL.poolRecDisj
        have hF := hFrameAlloc
        unfold moduleWrites at hF
        exact hR.bumpEq.trans (by svm_frame_close : sA.readU8 (pool.dataPtr + InsPoolOff.bump) = _).symm
      rw [hBumpEq] at hCpi
      obtain ⟨effects, receiptEq, signed⟩ := signedWithdrawal
        (hCfgA.linked.trans (hMidCfg.linked.trans hLk)) hL hFrameAlloc (by omega) (by omega)
        (hCfgA.handler.trans hMidCfg.handler) (hCfgA.privileges.trans hMidCfg.privileges) hTabA
        hMktOwn hMktLen hCore hCpi
      have logEq := readsOfMemEq (show s'.mem = sC.mem from (congrArg SvmState.mem hs').symm)
      have receiptKept (roff : UInt64) (ho : roff.toNat + 8 ≤ InsRecOff.size.toNat) :=
        ((logEq _).1).trans ((receiptEq roff ho).trans (stack_frame_readU64 (inAccMem_sub hvR ho) hMemA))
      refine ⟨receiptKept, fun wrt => ?_⟩
      obtain ⟨allowed, cash, front, status, shares, -⟩ := effects (wrt (UInt64.lt_iff_toNat_lt.mp hc))
      exact ⟨⟨allowed, ((logEq _).1).trans cash, ((logEq _).1).trans front, ((logEq _).2).trans status,
        ((logEq _).1).trans (shares.trans (stack_frame_readU64 (inAccMem_sub hvP (by decide)) hMemA)),
        receiptKept⟩, fun _ => signed⟩
    · rw [ite_eq_right hc] at hAfter'
      obtain ⟨-, hs'⟩ := SvmStep.ok.inj hAfter'
      have zero : plan.payout = 0 := UInt64.le_zero_iff.mp (UInt64.not_lt.mp hc)
      have market := (withdrawLayoutAfterWrites hL hF hMidCfg.privileges).2.2.2.1
      have logEq := readsOfMemEq (show s'.mem = mid.mem from (congrArg SvmState.mem hs').symm)
      exact ⟨fun _ _ => (logEq _).1, fun _ => ⟨⟨zero ▸ Nat.zero_le _,
        by rw [zero, show debit.update _ 0 = _ from UInt64.sub_zero _, (logEq _).1,
          ← market.readU64 hvM (poolCashOff_fit k)], ((logEq _).1).trans (market.readU64 hvM (by decide)).symm,
        ((logEq _).2).trans (market.readU8 hvM (by decide)).symm, (logEq _).1, fun _ _ => (logEq _).1⟩,
        by simp [zero]⟩⟩
  have hm2Split :
      (accOwner s mkt = accKey s percProg ∧ MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
        s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
        s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
          s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)) ∨ plan.payout = 0 := by
    have zeroOf (h0 : a.ins = 0) : plan.payout = 0 :=
      UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero (Nat.le_trans hPL (by simp [hP.liveEq, h0, MathSpecs.floorMulDiv])))
    by_cases h1 : (decide (accOwner s mkt = accKey s percProg) &&
        decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) = true
    · by_cases h2 : (s.readU32 (mkt.dataPtr + MktOff.magic) == MAGIC_MARKET &&
          s.readU64 (mkt.dataPtr + MktOff.marketId) == s.readU64 (pool.dataPtr + InsPoolOff.marketId)) = true
      · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h2
        exact Or.inl ⟨h1.1, UInt64.le_iff_toNat_le.mp h1.2, h2.1, h2.2⟩
      · exact Or.inr (zeroOf (by rw [hR.insEq, ite_eq_left h1, ite_eq_right h2]))
    · exact Or.inr (zeroOf (by rw [hR.insEq, ite_eq_right h1]))
  suffices body : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from
    ⟨⟨⟨n, pool, receipt, owner, ix, progId, hparse, hc0, hc1, hR.auth, fun _ _ hD => by
        obtain ⟨-, hLe, hSl, -⟩ := hP.capPos (hR.delayEq ▸ hD)
        exact ⟨(UInt64.lt_iff_toNat_lt (a := 0)).mp (hR.burnEq ▸ hR.burnPos),
          hR.burnEq ▸ hR.pendEq ▸ hLe, hR.unlockEq ▸ hSl⟩⟩,
      body.1, body.2.1, body.2.2.1, body.2.2.2.1⟩, body.2.2.2.2.1, body.2.2.2.2.2⟩
  refine ⟨?bind, ?live, ?consume, ?exact, ?mktId, ?mismatch⟩
  all_goals refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    ?_⟩
  case' live | exact => refine ⟨h10, hIx9, ?_⟩
  all_goals refine ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, ?_⟩
  case bind => exact hR.mktEq
  case mktId =>
    exact ⟨hR.mktEq, fun _ _ _ hNe => hm2Split.elim id fun h0 => absurd (zeroTrace h0) hNe⟩
  case mismatch =>
    intro hPM hRM _ hDisj hIdNe
    refine hm2Split.elim (fun hc => absurd hc.2.2.2 hIdNe) fun h0 => by
      have ht := hAfter
      dsimp only [withdrawAfter] at ht
      rw [ite_eq_right (h0.symm ▸ (by decide : ¬ ((0 : UInt64) > 0)))] at ht
      have logEq := readsOfMemEq (show s'.mem = mid.mem from (congrArg SvmState.mem (SvmStep.ok.inj ht).2).symm)
      have hvP : SpanValid pool.dataPtr InsPoolOff.size := inAccMem_sub hPM (by decide)
      have hvR : SpanValid receipt.dataPtr InsRecOff.size := inAccMem_sub hRM (by decide)
      exact ⟨zeroTrace h0,
        by rw [(logEq _).1, (withdrawMid_recReads hvR).1, hP.planEq, mkWithdrawPlan, hR.curEq, hR.burnEq],
        by rw [(logEq _).1, withdrawMid_poolShares hvP hvR hDisj, hP.planEq, mkWithdrawPlan, hR.totEq, hR.burnEq]⟩
  case' live | exact =>
    refine ⟨hR.auth, hR.poolOwn, hR.poolMag, hR.coreEq, hR.mktEq, hR.recOwn, hR.recMag, hR.recPool, hR.recOwner, ?_⟩
  all_goals intro hMktOwn hMktLen hMktMag
  case' live | exact => intro hMktId
  all_goals intro hL hLk hCore
  all_goals obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
  all_goals obtain ⟨receiptEq, tail⟩ := tailAll hMktOwn hMktLen hL hLk hCore
  all_goals obtain ⟨hMidRec, hMidPend, hMidReq, hMidUnl, hMidCap⟩ :=
    withdrawMid_recReads (s1 := s1) (pool := pool) (plan := plan) hvR
  all_goals have hMidPool :=
    withdrawMid_poolShares (s1 := s1) (plan := plan) hvP hvR (spansDisjoint_symm hL.poolRecDisj)
  case' live | exact =>
    have hInsLive : a.ins = s.readU64 (mkt.dataPtr + poolCashOff k) := by
      simp only [hR.insEq, hMktOwn, UInt64.le_iff_toNat_le.mpr hMktLen, hMktMag, hMktId,
        decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have hLiveEq : livePayout.toNat =
        MathSpecs.floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
          (s.readU64 (mkt.dataPtr + poolCashOff k)).toNat
          (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat := by
      rw [hP.liveEq, hR.burnEq, hInsLive, hR.totEq]
    have hPay : plan.payout.toNat = withdrawPayoutNat s pool receipt mkt ix (poolCashOff k) := by
      simp only [withdrawPayoutNat]
      split
      · rename_i hd
        exact (congrArg UInt64.toNat (hPM (hP.capZero (hR.delayEq.trans (UInt64.toNat_inj.mp hd))))).trans hLiveEq
      · rename_i hd
        have hCapEq := (hP.capPos (hR.delayEq.symm ▸ Nat.pos_of_ne_zero hd)).2.2.2
        rw [hR.burnEq, hR.capEq, hR.pendEq] at hCapEq
        refine .trans ?_ (congr (congrArg min hLiveEq) hCapEq)
        rw [← hp, apply_ite UInt64.toNat, Nat.min_def]
        simp only [UInt64.le_iff_toNat_le]
    intro wrt
    obtain ⟨⟨hPayLe, cash, front, status, shares, -⟩, signed⟩ := tail fun pos => wrt (hPay ▸ pos)
  case live =>
    have hPI := Nat.le_trans hPL (Nat.le_of_eq hLiveEq)
    have hTotPos : 0 < (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat := hR.totEq ▸ hP.totPos
    have hBurnLe := UInt64.le_iff_toNat_le.mp (hR.burnEq ▸ hR.curEq ▸ hR.burnLe)
    have hCurLe := UInt64.le_iff_toNat_le.mp (hR.curEq ▸ hR.totEq ▸ hR.curLe)
    refine ⟨plan.payout, (UInt64.lt_iff_toNat_lt (a := 0)).mp (hR.burnEq ▸ hR.burnPos), hBurnLe, hCurLe, hTotPos,
      fun hcd => hR.depEq ▸ hR.cdEq ▸ (hP.cdOk (hR.cdEq.symm ▸ hcd)).2,
      ⟨hPI, fun h0 => (congrArg UInt64.toNat
          (hPM (hP.capZero (hR.delayEq.trans (UInt64.toNat_inj.mp h0))))).trans hLiveEq,
        fun hd => Nat.le_trans hPC (Nat.le_of_eq (by
          have := (hP.capPos (hR.delayEq.symm ▸ hd)).2.2.2
          rwa [hR.burnEq, hR.capEq, hR.pendEq] at this))⟩,
      withdrawPost hTotPos hBurnLe hCurLe hPI cash (congrArg UInt64.toNat front)
        (shares.trans (hMidPool.trans (by rw [hP.planEq, mkWithdrawPlan, hR.totEq, hR.burnEq])))
        (by rw [status])
        ((receiptEq _ (by decide)).trans (hMidRec.trans (by rw [hP.planEq, mkWithdrawPlan, hR.curEq, hR.burnEq])))
        signed⟩
  case consume =>
    intro hD
    have hD' : 0 < a.delay.toNat := hR.delayEq.symm ▸ hD
    have hDgt : a.delay > 0 := (UInt64.lt_iff_toNat_lt (a := 0)).mpr hD'
    obtain ⟨_, hLe, -, hCap⟩ := hP.capPos hD'
    rw [hR.burnEq, hR.pendEq] at hLe
    rw [hR.burnEq, hR.pendEq, hR.capEq] at hCap
    refine ⟨hLe, by
        rw [receiptEq _ (by decide), hMidPend, hP.planEq]
        simp only [mkWithdrawPlan, hDgt, ↓reduceIte, hR.pendEq, hR.burnEq],
      fun he => by
        have hSub0 : a.pendingSh - a.burn = 0 := by rw [hR.pendEq, hR.burnEq, he, UInt64.sub_self]
        refine ⟨?_, ?_, ?_⟩
        all_goals
          rw [receiptEq _ (by decide)]
          first | rw [hMidReq] | rw [hMidUnl] | rw [hMidCap]
          simp only [hP.planEq, mkWithdrawPlan, hDgt, hSub0, decide_true, Bool.true_and, beq_self_eq_true, ↓reduceIte],
      fun hne => by
        have hBeqF : (a.pendingSh - a.burn == 0) = false := beq_false_of_ne fun h0 =>
          hne (by simpa [hR.pendEq, hR.burnEq] using UInt64.sub_eq_iff_eq_add.mp h0)
        refine ⟨?_, ?_, ?_⟩
        · rw [receiptEq _ (by decide), hMidReq]
          simp only [hP.planEq, mkWithdrawPlan, hDgt, hBeqF, decide_true, Bool.true_and, Bool.false_eq_true,
            ↓reduceIte, hR.reqSlotEq]
        · rw [receiptEq _ (by decide), hMidUnl]
          simp only [hP.planEq, mkWithdrawPlan, hDgt, hBeqF, decide_true, Bool.true_and, Bool.false_eq_true,
            ↓reduceIte, hR.unlockEq]
        · rw [receiptEq _ (by decide), hMidCap]
          simp only [hP.planEq, mkWithdrawPlan, hDgt, hBeqF, Bool.false_eq_true, ↓reduceIte, hR.capEq]
          rw [u64_sub_toNat_noWrap
              (Nat.le_trans (Nat.le_of_eq hCap) (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hLe))),
            hCap]⟩
  case exact =>
    exact ⟨plan.payout, hPay, hPayLe, (congrArg UInt64.toNat cash).trans (u64_sub_toNat_noWrap hPayLe), signed⟩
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
/-! ### Reincarnation guard and market transitions -/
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
      (B2 ≤ B1 ∧ acctMktStatus a2 ≠ STATUS_RESOLVED ∧
        acctMktCumBadDebtPaid a2 = acctMktCumBadDebtPaid a1 + (acctMktBuffer a1 - acctMktBuffer a2) ∧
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
end Percolator.Verify.AbstractInsuranceSpecs
#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Verify.AbstractInsuranceSpecs."
