import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Layout
import LeanSVM.Verify
import Percolator.Core.VaultOps
namespace Percolator.Verify.TypedVaultSpecs
open LeanSVM.Math (mulDiv64Ceil)
open LeanSVM.Verify.MathAuto (checkedAdd64_lift)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open TypedArrayAuto
open WireAuto.CpiBufAuto
open Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
/-- The sum is in `Nat`, so conservation cannot hold by wrapping a bucket total. -/
def Conserves (d : Dex) : Prop := d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat
private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7
/-- Wire slots for the counterparty token account, quote mint, and vault. -/
structure TransferSlots where
  counterparty : Fin 7
  mint : Fin 7
  vault : Fin 7
def vaultSlots : TransferSlots := ⟨3, 4, 5⟩
def rewardSlots : TransferSlots := ⟨5, 3, 4⟩
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
theorem kernel_checkToken_iff (tok : AccountView) (s s' : SvmState) :
    checkTokenProg tok s = .ok () s' ↔ accKey s tok = splTokenProgId ∧ s' = s := by
  simp [checkTokenProg, accKey, readPubkey, splTokenProgId, bind_ok_iff, loadU64_ok_iff,
    require_ok_iff, SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3, and_assoc]
/-- `Kernels.getClockSlot` and `LeanSVM.getClockSlot` agree on every successful read.
    The error code differs, and that code is irrelevant once `sysGetClock` returns 0. -/
private theorem kernel_getClock_iff (slot : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok slot s' ↔
      LeanSVM.getClockSlot s = .ok slot s' :=
  by
    unfold Percolator.Core.Kernels.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64
    simp only [bind_ok_iff, require_ok_iff, u64_add_0]
private theorem checkVault_ok {d mint vault tok : Ptr} {s s' : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok () s') :
    accKey s tok = splTokenProgId ∧ accKey s mint = (Dex.read s d).quoteMint ∧
      accKey s vault = (Dex.read s d).vaultPda ∧ s' = s := by
  unfold checkDexVaultAndMint at h
  iterate 3 svm_peel h
  obtain ⟨⟨⟩, mid, token, tail⟩ := (bind_ok_iff ..).mp h
  obtain ⟨ht, state⟩ := (kernel_checkToken_iff ..).mp token
  subst mid
  obtain ⟨hm, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok tail
  obtain ⟨hv, rfl⟩ := (requireKeyEq_ok_iff ..).mp h
  exact ⟨ht, hm, hv, rfl⟩
private theorem vaultFlags (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {α : Type} {rest : SolanaM α} {r : α} {s : SvmState}
    (run : (do
      AccountView.requireSigner (b.slotPtr 2)
      AccountView.requireWritable (b.slotPtr 0)
      AccountView.requireWritable (b.slotPtr 1)
      rest) (b.sPreCpi hCpi) = .ok r s) :
    b.key 2 ∈ signers ∧ metaIsWritable metas (b.key 0) = true ∧
      metaIsWritable metas (b.key 1) = true ∧ rest (b.sPreCpi hCpi) = .ok r s := by
  obtain ⟨sig, run⟩ := PeelFrameAuto.bind_checkSigner_ok run
  obtain ⟨dex, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨state, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  have facts (i : Fin 7) := ConstructiveChainAuto.slotFacts b i.isLt (nd i)
  exact ⟨(facts 2).signer.mp sig, (facts 0).writable.mp dex, (facts 1).writable.mp state, run⟩

private theorem amount_read (b : Slots c metas signers ix pid) (h : 9 ≤ UInt64.ofNat ix.size) :
    (b.sPreCpi hCpi).readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 := by
  refine (b.sPreCpi_readU64 hCpi _).trans ?_
  exact (readIxU64_pre b (off := 1) (err := Err.invalidInstructionData) (by decide)
    ((bind_ok_iff ..).mpr ⟨(), b.sPre, require_succeeds _ _ _ (decide_eq_true h), rfl⟩)).2.2
private theorem acct_eq {b : Slots c metas signers ix pid} {i : Fin 7} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
private theorem widen_data (b : Slots c metas signers ix pid)
    {s t : SvmState} {xs ys : List Nat} (h : MemStackOr s t (b.inDirtyDataSlots xs))
    (hs : ∀ n ∈ xs, n ∈ ys) : MemStackOr s t (b.inDirtyDataSlots ys) :=
  h.weaken fun _ ⟨i, hi, hn, hx⟩ => ⟨i, hs _ hi, hn, hx⟩
/-- Scope of LeanSVM's balance readback for SPL Token v1 transfers. -/
structure StandardTransfer (b : Slots c metas signers ix pid) (src dst mint : Fin 7) : Prop where
  source : (b.acct src).isInitSplTokenV1
  destination : (b.acct dst).isInitSplTokenV1
  noDelegate : (b.acct src).splDelegateOpt = 0
  nonNative : (b.acct src).splIsNative = 0
  mintSize : 82 ≤ (b.acct mint).data.size
private theorem peel_vault_prefix {α : Type}
    {f : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView ×
      LeanSVM.ByteSlice × Ptr → SolanaM α} {r : α} {t : SvmState}
    (hB : AgaveTxBounds c metas signers ix) {err : UInt64}
    (run : (Input.parseStrict7 ACC_MEM_LO err >>= f)
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok r t) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      f (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩, b.progIdPtr) (b.sPreCpi hCpi) = .ok r t := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := hB.valid_input_withCpi pid hCpi
  svm_peel_prefix run with valid
  have count : 7 ≤ metas.length := by simpa only [txAccSpecs_length] using h_count
  have nd (i : Fin 7) :
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ Nat.lt_of_lt_of_le i.isLt count)).isDup =
        false := by
    apply nonDup_of_marker_on_validInput valid
    obtain ⟨(_ | _ | _ | _ | _ | _ | _ | j), hj⟩ := i
    all_goals first | assumption | omega
  exact ⟨mkStrictBundle hB count nd, fun _ => rfl, run⟩

private abbrev dirtyCanon (indices : List Nat) : List (Fin 7) :=
  (List.finRange 7).filter fun i => i.val ∈ indices

private theorem canonFrame {b : Slots c metas signers ix pid} {s t : SvmState} {indices : List Nat}
    (h : MemStackOr s t (b.inDirtyDataSlots indices)) :
    MemStackOr s t (TxCommitFrame.dirtyData b (dirtyCanon indices)) :=
  h.weaken fun _ ⟨i, hi, hn, hx⟩ =>
    ⟨i, List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hi⟩), hn, hx⟩

private theorem slotPrefix {b : Slots c metas signers ix pid} {i : Fin 7} {w : UInt64}
    (fits : w.toNat ≤ 88 + ABI.maxPermittedDataIncrease.toNat := by decide) :
    FrameAuto.WithinSlot b i (b.slotPtr i.val) w :=
  FrameAuto.slot_base_span (by
    unfold FrameAuto.slotSize
    omega)

private theorem cleanSpan {b : Slots c metas signers ix pid} {s t : SvmState} {indices : List Nat}
    (frame : MemStackOr s t (b.inDirtyDataSlots indices)) {i : Fin 7} (nd : b.nonDup i = true) (clean : i.val ∉ indices)
    {p w : Ptr} (inside : FrameAuto.WithinSlot b i p w) : AccMemUnchanged s t p w :=
  AgaveAuto.cleanSlot_unchanged (canonFrame frame) inside nd fun member =>
    clean (of_decide_eq_true (List.mem_filter.mp member).2)

private theorem account_untouched {s t : SvmState} {W : Ptr → Prop} (frame : MemStackOr s t W)
    (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) (clean : ¬ W x) : t.mem x = s.mem x :=
  frame x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx), clean⟩)
/-- Common authority and account bindings recovered from a successful handler. -/
structure Authorization (b : Slots c metas signers ix pid) (slots : TransferSlots) : Prop where
  signer : b.key 2 ∈ signers
  tokenProgram : b.key 6 = splTokenProgId
  quoteMint : b.key slots.mint = (Dex.read b.sPre (b.dataPtr 0)).quoteMint
  vault : b.key slots.vault = (Dex.read b.sPre (b.dataPtr 0)).vaultPda
  distinctTokenAccounts : b.key slots.counterparty ≠ b.key slots.vault
/-- Record updates and token balances, read back from the successful transaction. -/
structure VaultPost {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (post : SvmState) : Prop where
  dex : Dex.read post (b.dataPtr 0) = dexUpdate (Dex.read b.sPre (b.dataPtr 0))
  state : codec.read post (b.dataPtr 1) = stateUpdate (codec.read b.sPre (b.dataPtr 1))
  conservation : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0))
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  debit : ∃ a, (commitTx c metas signers post).accts (b.key src) = some a ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a.splAmount = (b.acct src).splAmount - amount
  credit : ∃ a, (commitTx c metas signers post).accts (b.key dst) = some a ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a.splAmount = (b.acct dst).splAmount + amount
  untouched : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst →
    c.accts k = some a → (commitTx c metas signers post).accts k = some a
private structure StateSlot (b : Slots c metas signers ix pid) (i : Fin 7) (sz : UInt64) : Prop where
  present : c.accts (b.key i) = some (b.acct i)
  fits : sz.toNat ≤ (b.acct i).data.size
  span : SpanValid (b.dataPtr i.val) sz
  writable : metaIsWritable metas (b.key i) = true

private theorem portfolioHeaderSlot {b : Slots c metas signers ix pid}
    (slot : StateSlot b 1 portfolioLayout.totalSize) :
    StateSlot b 1 PortfolioHeader.size :=
  ⟨slot.present, Nat.le_trans (by decide) slot.fits, (portfolioLayout.frame_of_spanValid slot.span).hdr_spanValid,
    slot.writable⟩

private theorem StateSlot.readPre {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i : Fin 7} (slot : StateSlot b i codec.size) (nd : b.nonDup i = true) :
    codec.readBytes (b.acct i).data = codec.read b.sPre (b.dataPtr i.val) :=
  codec.readBytes_eq slot.span fun j hj =>
    ((ConstructiveChainAuto.slotFacts b i.isLt nd).data j (Nat.lt_of_lt_of_le hj slot.fits)).symm

private theorem StateSlot.keep {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i j : Fin 7} (slot : StateSlot b i codec.size) (nd : b.nonDup i = true)
    {s t : SvmState} (hf : MemStackOr s t (b.inDirtyDataSlots [j.val])) (hne : i ≠ j := by decide) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  codec.read_local slot.span (AgaveAuto.cleanSlot_unchanged (dirty := [j]) hf
    (FrameAuto.slot_data_span nd (Nat.le_trans slot.fits (Nat.le_add_right _ _))) nd (by simpa using hne))

private theorem readCpi {α : Type} (read : SvmState → Ptr → α) (b : Slots c metas signers ix pid) (p : Ptr)
    (same : ∀ (s : SvmState) h p, read {s with cpiHandler := h} p = read s p := by
      intros
      rfl) :
    read (b.sPreCpi hCpi) p = read b.sPre p := same b.sPre hCpi p
private theorem keyAt {b : Slots c metas signers ix pid} {i : Fin 7} (nd : b.nonDup i = true) :
    accKey (b.sPreCpi hCpi) (b.slotPtr i.val) = b.key i :=
  (b.sPreCpi_readPubkey hCpi _).trans (b.lift_read_keyPtr nd)
private theorem key_of_pre_field {α : Type} {b : Slots c metas signers ix pid} {i : Fin 7}
    {before after : α} (field : α → Pubkey) (nd : b.nonDup i = true) (same : before = after)
    (h : accKey (b.sPreCpi hCpi) (b.slotPtr i.val) = field before) : field after = b.key i :=
  (congrArg field same).symm.trans (h.symm.trans (keyAt nd))
private theorem field_frame {b : Slots c metas signers ix pid} {i : Fin 7} {sz off : UInt64}
    (d : StateSlot b i sz) (nd : b.nonDup i = true) {s t : SvmState} (fit : off.toNat + 8 ≤ sz.toNat)
    (h : StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t) : MemStackOr s t (b.inDirtyDataSlots [i.val]) :=
  b.dirty_of_fieldWrite nd (by simp) d.span d.fits fit h
private theorem writes_join {b : Slots c metas signers ix pid} {s t u : SvmState}
    {xs ys : List Nat} (h : MemStackOr s t (b.inDirtyDataSlots xs)) (g : MemStackOr t u (b.inDirtyDataSlots ys)) :
    MemStackOr s u (b.inDirtyDataSlots (xs ++ ys)) :=
  (widen_data b h fun _ => List.mem_append_left _).trans_same
    (widen_data b g fun _ => List.mem_append_right _)
private theorem checkedTransfer {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    (sl : TransferSlots) (signer : b.key 2 ∈ signers) (distinct : sl.counterparty ≠ sl.vault)
    {left right err : Ptr} {tail : SolanaM Unit} {t : SvmState}
    (run : (do
      checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr sl.mint.val) (b.slotPtr sl.vault.val) (b.slotPtr 6)
      requireKeyNe left right err
      tail) (b.sPreCpi hCpi) = .ok () t) :
    Authorization b sl ∧ tail (b.sPreCpi hCpi) = .ok () t := by
  obtain ⟨⟨⟩, mid, checked, next⟩ := (bind_ok_iff ..).mp run
  obtain ⟨ht, hm, hv, same⟩ := checkVault_ok checked
  subst mid
  have rd := readCpi (hCpi := hCpi) Dex.read b (b.dataPtr 0)
  exact ⟨⟨signer, (keyAt (nd 6)).symm.trans ht, (keyAt (nd sl.mint)).symm.trans (hm.trans (congrArg Dex.quoteMint rd)),
    (keyAt (nd sl.vault)).symm.trans (hv.trans (congrArg Dex.vaultPda rd)),
    b.key_ne distinct (nd sl.counterparty) (nd sl.vault)⟩, (PeelFrameAuto.bind_requireKeyNe_ok next).2⟩
/-- A checked field write supplies a record equation, arithmetic bound, and canonical slot frame. -/
private theorem fieldStep {b : Slots c metas signers ix pid} {i : Fin 7} {sz off : UInt64}
    (nd : b.nonDup i = true) (slot : StateSlot b i sz) {s post : SvmState}
    {act : SolanaM UInt64} {tail : UInt64 → SolanaM Unit} {read : SvmState → Prop}
    {word exactNat : UInt64 → Prop} {bound : Prop} (run : (act >>= tail) s = .ok () post)
    (spec : ∀ v t, act s = .ok v t → read t ∧ word v ∧ exactNat v ∧ bound ∧
      StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t) (fit : off.toNat + 8 ≤ sz.toNat := by decide) :
    ∃ v t, read t ∧ bound ∧ MemStackOr s t (b.inDirtyDataSlots [i.val]) ∧
      StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t ∧ act s = .ok v t ∧ tail v t = .ok () post := by
  obtain ⟨v, t, write, next⟩ := (bind_ok_iff ..).mp run
  obtain ⟨after, _, _, checked, raw⟩ := spec v t write
  exact ⟨v, t, after, checked, field_frame slot nd fit raw, raw, write, next⟩
/-- Account bytes of `serializeTx` and `serializeTxWithCpi` are the same state. -/
private theorem preCpi_frame (b : Slots c metas signers ix pid) :
    MemStackOr b.sPre (b.sPreCpi hCpi) (b.inDirtyDataSlots []) :=
  fun _ _ => rfl
private theorem checkedAuthority {field signer : Ptr} {tail : SolanaM Unit} {s t : SvmState}
    (run : (do
      SolanaM.require (!(← pubkeyIsZero field)) PErr.unauthorized
      requireKeyEq signer field PErr.unauthorized
      tail) s = .ok () t) :
    readPubkey s field ≠ Pubkey.zero ∧ readPubkey s signer = readPubkey s field ∧ tail s = .ok () t := by
  replace run := PeelFrameAuto.bind_pubkeyIsZero_ok run
  obtain ⟨nonzero, next⟩ := SvmPeel.bind_require_ok run
  exact ⟨of_decide_eq_false ((Bool.not_eq_true' _).mp nonzero), PeelFrameAuto.bind_requireKeyEq_ok next⟩
private structure FreshFrame (n : Nat) (s t : SvmState) : Prop where
  stack : StackStep s t n
  cpi : t.cpiHandler = s.cpiHandler
  caller : t.callerProgramId = s.callerProgramId
  above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x
private theorem FreshFrame.refl (s : SvmState) (n : Nat) : FreshFrame n s s :=
  ⟨StackStep.refl s n, rfl, rfl, fun _ _ => rfl⟩
private theorem FreshFrame.trans {n m : Nat} {s t u : SvmState}
    (h : FreshFrame n s t) (g : FreshFrame m t u) : FreshFrame (n + m) s u :=
  ⟨h.stack.trans g.stack, g.cpi.trans h.cpi, g.caller.trans h.caller,
    fun x hx => (g.above x (Nat.le_trans h.stack.2 hx)).trans (h.above x hx)⟩
private theorem FreshFrame.mono {n m : Nat} {s t : SvmState} (h : FreshFrame n s t) (hle : n ≤ m) :
    FreshFrame m s t :=
  ⟨⟨by have := h.stack.1; omega, h.stack.2⟩, h.cpi, h.caller, h.above⟩
private theorem ceilFrame {a b d r : UInt64} {s t : SvmState} (lo : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64Ceil a b d s = .ok r t) : FreshFrame 8 s t := by
  have runtime := SvmMetaPres.mdc a b d
  have run : (mulDiv64Ceil a b d >>= pure) s = .ok r t :=
    (bind_ok_iff ..).mpr ⟨r, t, h, rfl⟩
  obtain ⟨_, _, _, _, _, frame, stack, tail⟩ := SymExec.step_mulDiv64Ceil lo run
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp tail
  exact ⟨stack, SvmMetaPres.cpiHandler runtime h, SvmMetaPres.callerProgramId runtime h,
    fun x hx => frame.mem x (not_or.mpr ⟨Nat.not_lt.mpr hx, id⟩)⟩
private theorem marginAdl_frame {eff oi raw price bps floor result : UInt64} {s t : SvmState}
    (lo : 16 ≤ s.stackSp.toNat)
    (h : computeMarginWithAdlFloor eff oi raw price bps floor s = .ok result t) : FreshFrame 16 s t := by
  unfold computeMarginWithAdlFloor computeMarginReq at h
  by_cases hz : (eff == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h
    obtain ⟨_, rfl⟩ := h
    exact FreshFrame.refl _ _
  · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, compute, tail⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, first, second⟩ := (bind_ok_iff ..).mp compute
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp (bind_checkedAdd64_ok tail).2
    have frame := ceilFrame (by omega) first
    have := frame.stack.1
    exact frame.trans (ceilFrame (by omega) second)
private theorem marginNotional_fresh {eff mark result : UInt64} {s t : SvmState}
    (lo : 8 ≤ s.stackSp.toNat) (h : marginNotional eff mark s = .ok result t) : FreshFrame 8 s t := by
  unfold marginNotional at h
  by_cases hz : (eff == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h
    obtain ⟨_, rfl⟩ := h
    exact FreshFrame.refl _ _
  · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte] at h
    exact ceilFrame lo h
private theorem marginFromNotional_fresh {eff nt oi raw bps floor result : UInt64} {s t : SvmState}
    (lo : 8 ≤ s.stackSp.toNat) (h : marginFromNotional eff nt oi raw bps floor s = .ok result t) :
    FreshFrame 8 s t := by
  unfold marginFromNotional at h
  by_cases hz : (eff == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h
    obtain ⟨_, rfl⟩ := h
    exact FreshFrame.refl _ _
  · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, first, tail⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp (bind_checkedAdd64_ok tail).2
    exact ceilFrame lo first
private theorem effQtyCeil_frame {rawB oi raw eff : UInt64} {s t : SvmState}
    (lo : 8 ≤ s.stackSp.toNat) (h : effQtyCeil rawB oi raw s = .ok eff t) : FreshFrame 8 s t := by
  unfold effQtyCeil at h
  repeat' split at h
  all_goals first
    | exact ceilFrame lo h
    | exact (pure_ok_iff ..).mp h |>.2 ▸ FreshFrame.refl _ _
/-- A checked open leg agrees with the live market's funding index and oracle slot. -/
def LiveLeg (l : Leg) (m : Market) (slot : UInt64) : Prop := m.magic = MAGIC_MARKET ∧ l.bankruptMark = 0 ∧
  l.entryK = (if l.side == SIDE_LONG then m.kLong else m.kShort) ∧ (m.lastOracleSlot ≠ slot ∨ l.postOracle = 1)
private theorem live_leg {f lp m pidPtr cur : Ptr} {s t : SvmState} (hlo : 40 ≤ s.stackSp.toNat)
    (h : verifyLegFreshAgainstMkt f lp m pidPtr cur true s = .ok () t) :
    FreshFrame 40 s t ∧ accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur := by
  have guards := Percolator.Core.Kernels.Specs.verifyLegFreshAgainstMkt_spec f lp m pidPtr cur true s t h
  obtain ⟨bank, funding, oracle, _⟩ := guards.resolve_right fun bad => Bool.noConfusion bad.2.1
  unfold verifyLegFreshAgainstMkt at h
  svm_symexec h
  obtain ⟨_, s1, quantity, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, nt, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, mm, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec h
  obtain ⟨_, _, im, tail⟩ := (bind_ok_iff ..).mp h
  replace tail := SvmPeel.bind_loadU64_ok tail
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp tail
  have first := effQtyCeil_frame (by omega) quantity
  have stack := first.stack.1
  have f1 := first.trans (marginNotional_fresh (by omega) nt)
  have stack := f1.stack.1
  have both := f1.trans (marginFromNotional_fresh (by omega) mm)
  have stack := both.stack.1
  exact ⟨(both.trans (marginFromNotional_fresh (by omega) im)).mono (by omega), hkey, hreq, hreq_1, bank, funding, oracle⟩
private structure TrailContext (s : SvmState) (ctx pidPtr start count : Ptr) : Prop where
  owner : s.readU64 (ctx + 0) = pidPtr
  noArray : s.readU64 (ctx + 16) = 0
  start : s.readU64 (ctx + 24) = start
  count : s.readU64 (ctx + 32) = count
private theorem read_above {s t : SvmState} {n : Nat} (f : FreshFrame n s t)
    {p : Ptr} (lo : s.stackSp.toNat ≤ p.toNat) (hi : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hi fun x hx => f.above x (Nat.le_trans lo hx.1)
private theorem TrailContext.keep {s t : SvmState} {ctx p start count : Ptr} {n : Nat}
    (h : TrailContext s ctx p start count) (f : FreshFrame n s t)
    (lo : s.stackSp.toNat ≤ ctx.toNat) (hi : ctx.toNat + 40 < 2 ^ 64) : TrailContext t ctx p start count := by
  have read (o : Ptr) (ho : o.toNat + 8 ≤ 40) : t.readU64 (ctx + o) = s.readU64 (ctx + o) := by
    have ha := u64_add_toNat_noWrap (a := ctx) (b := o) (by omega)
    apply read_above f
    all_goals
      rw [ha]
      omega
  exact ⟨(read 0 (by decide)).trans h.owner, (read 16 (by decide)).trans h.noArray,
    (read 24 (by decide)).trans h.start, (read 32 (by decide)).trans h.count⟩
/-- Evidence that the checked market was obtained by searching the serialized trailing accounts. -/
def TrailLeg (s : SvmState) (lp pidPtr start count cur : Ptr) : Prop :=
  ∃ m, m ≠ 0 ∧ findMktInTrailLoop start (lp + LegOff.market) count s = .ok m s ∧
    accKey s m = (Leg.read s lp).market ∧ s.mem m = ABI.nonDupMarker ∧
    accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur
private theorem trail_leg {f lp ctx pidPtr start count cur : Ptr} {s t : SvmState}
    (hc : TrailContext s ctx pidPtr start count) (lo : 40 ≤ s.stackSp.toNat)
    (h : verifyLegMktFresh f lp ctx cur true s = .ok () t) :
    FreshFrame 40 s t ∧ TrailLeg s lp pidPtr start count cur := by
  unfold verifyLegMktFresh at h
  unfold FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr
    FreshCtx.get_trailStart FreshCtx.get_trailCnt at h
  svm_peel_all h
  rw [hc.noArray, hc.start, hc.count, hc.owner] at h
  simp only [show ¬ (0 : UInt64) > 0 by decide, ↓reduceIte] at h
  replace h := LeanSVM.Verify.bind_pure_ok h
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hn : 0 < count
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨m, sm, hfind, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hnon, tail⟩ := SvmPeel.bind_require_ok h
    have hne := bne_iff_ne.mp hnon
    obtain ⟨rfl, found⟩ := TypedTradeAndLiqSpecs.findMktInTrailLoop_readback hfind
    obtain ⟨hk, hnd⟩ := found hne
    obtain ⟨hf, ho, hs, hl⟩ := live_leg lo tail
    exact ⟨hf, m, hne, hfind, hk, hnd, ho, hs, hl⟩
  · simp only [hn, ↓reduceIte] at h
    replace h := LeanSVM.Verify.bind_pure_ok h
    obtain ⟨hfalse, h⟩ := SvmPeel.bind_require_ok h
    cases hfalse
private abbrev legLayout := ArrayLayout.ofTypedStructArray portfolioLayout (by decide)
private theorem legLens : StructArrayLens legLayout Leg.read :=
  StructArrayLens.ofStruct legLayout Leg.size (by decide) (by decide) Leg.read_congr

private theorem leg_kept {f : Ptr} {j : UInt64} {s t : SvmState} {n : Nat}
    (hf : SpanValid f portfolioLayout.totalSize) (hj : j.toNat < MAX_LEGS.toNat)
    (sp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : FreshFrame n s t) :
    Leg.read t (legPtrAt f j) = Leg.read s (legPtrAt f j) := by
  have frame : MemStackOr s t (fun _ => False) :=
    fun x hx => h.above x (Nat.le_trans sp (Nat.le_of_not_gt fun small => hx (Or.inl small)))
  have ptr : legLayout.elemPtr f j.toNat = legPtrAt f j := by
    rw [legLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat]
    rfl
  simpa only [ptr] using
    legLens.readElem_eq_of_memStackOr_empty (base := f) (j := j.toNat) hf hj frame
/-- Every active, nonflat slot supplies its own same-slot refresh and live market witness. -/
def SiblingsFresh (s : SvmState) (f pidPtr start count cur first : Ptr) : Prop :=
  ∀ j : UInt64, first ≤ j → j < MAX_LEGS →
    let lp := legPtrAt f j
    let leg := Leg.read s lp
    leg.active ≠ 0 → leg.side ≠ SIDE_FLAT →
      leg.lastRefreshSlot = cur ∧ leg.bankruptMark = 0 ∧ leg.cachedMm ≤ leg.lockedMm ∧
      ∃ checked : SvmState, Leg.read checked lp = leg ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → checked.mem x = s.mem x) ∧
        TrailLeg checked lp pidPtr start count cur
private theorem SiblingsFresh.of_agree {s t : SvmState} {f pidPtr start count cur i : Ptr}
    (fresh : SiblingsFresh t f pidPtr start count cur i)
    (legs : ∀ j, j < MAX_LEGS → Leg.read t (legPtrAt f j) = Leg.read s (legPtrAt f j))
    (above : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) :
    SiblingsFresh s f pidPtr start count cur i := by
  intro j hij hj
  dsimp only
  rw [← legs j hj]
  intro active side
  obtain ⟨slot, bank, lock, checked, read, mem, trail⟩ := fresh j hij hj active side
  exact ⟨slot, bank, lock, checked, read, fun x hx => (mem x hx).trans (above x hx), trail⟩
private theorem all_fresh {f ctx pidPtr start count cur i : Ptr} {s t : SvmState}
    (hf : SpanValid f portfolioLayout.totalSize) (hc : TrailContext s ctx pidPtr start count)
    (hc0 : ctx ≠ 0) (hi : ctx.toNat + 40 < 2 ^ 64) (lo : (MAX_LEGS.toNat - i.toNat) * 40 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (ctxTop : s.stackSp.toNat ≤ ctx.toNat)
    (h : checkAllLegsFreshLoop f ctx cur i true s = .ok () t) :
    FreshFrame ((MAX_LEGS.toNat - i.toNat) * 40) s t ∧ SiblingsFresh s f pidPtr start count cur i := by
  by_cases stop : i ≥ MAX_LEGS
  · rw [checkAllLegsFreshLoop, dite_eq_left stop] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨.refl _ _, fun j hj hjl => (by u64_arith : False).elim⟩
  have lt := UInt64.not_le.mp stop
  have hin := UInt64.lt_iff_toNat_lt.mp lt
  have hn := LoopAuto.idx_succ_toNat lt
  rw [checkAllLegsFreshLoop, dite_eq_right stop] at h
  let l := Leg.read s (legPtrAt f i)
  have step : ∃ mid, FreshFrame 40 s mid ∧
      (l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = cur ∧ l.bankruptMark = 0 ∧
        l.cachedMm ≤ l.lockedMm ∧ TrailLeg s (legPtrAt f i) pidPtr start count cur) ∧
      checkAllLegsFreshLoop f ctx cur (i + 1) true mid = .ok () t := by
    svm_peel_body h
    by_cases active : (Leg.read s (legPtrAt f i)).active = 0
    · simp only [active, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨s, .refl _ _, fun ha => (ha active).elim, h⟩
    simp only [bne_iff_ne.mpr active, ↓reduceIte] at h
    svm_peel_body h
    by_cases flat : (Leg.read s (legPtrAt f i)).side = SIDE_FLAT
    · simp only [flat, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨s, .refl _ _, fun _ hs => (hs flat).elim, h⟩
    simp only [bne_iff_ne.mpr flat, bne_iff_ne.mpr hc0, ↓reduceIte] at h
    svm_peel_body h
    obtain ⟨⟨⟩, mid, check, next⟩ := (bind_ok_iff ..).mp h
    obtain ⟨frame, trail⟩ := trail_leg hc (by omega) check
    obtain ⟨bank, locked⟩ := Bool.and_eq_true_iff.mp hreq_1
    exact ⟨mid, frame, fun _ _ => ⟨hreq, beq_iff_eq.mp bank, of_decide_eq_true locked, trail⟩, next⟩
  obtain ⟨mid, frame, here, next⟩ := step
  have budget : 40 + (MAX_LEGS.toNat - (i + 1).toNat) * 40 = (MAX_LEGS.toNat - i.toNat) * 40 := by omega
  have remaining := frame.stack.1
  obtain ⟨tailFrame, tail⟩ := all_fresh hf (hc.keep frame ctxTop hi) hc0 hi (by omega)
    (Nat.le_trans frame.stack.2 top) (Nat.le_trans frame.stack.2 ctxTop) next
  refine ⟨budget ▸ frame.trans tailFrame, ?_⟩
  intro j hji hj
  dsimp only
  intro ha hs
  by_cases eq : j = i
  · subst j
    obtain ⟨slot, bank, locked, trail⟩ := here ha hs
    exact ⟨slot, bank, locked, s, rfl, fun _ _ => rfl, trail⟩
  have high : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := Nat.le_trans top (by decide)
  exact (tail.of_agree (fun _ hj => leg_kept hf (UInt64.lt_iff_toNat_lt.mp hj) top frame)
    fun _ hx => frame.above _ (Nat.le_trans high hx)) j (by u64_arith) hj ha hs
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by omega
private abbrev contextPtr : Ptr := STACK_MEM_HI - 80
private def contextState (s : SvmState) (pidPtr start count : Ptr) : SvmState :=
  ((((({ s with stackSp := contextPtr }).writeU64 (contextPtr + 0) pidPtr).writeU64
    (contextPtr + 8) 0).writeU64 (contextPtr + 16) 0).writeU64
      (contextPtr + 24) start).writeU64 (contextPtr + 32) count
private theorem contextWords (s : SvmState) (pidPtr start count : Ptr) :
    TrailContext (contextState s pidPtr start count) contextPtr pidPtr start count := by
  constructor
  all_goals
    dsimp only [contextState]
    simp (disch := first | decide | svm_disj) only [readU64_writeU64_same', readU64_writeU64_disjoint_span]
private theorem contextMemory (s : SvmState) (pidPtr start count : Ptr) (x : Ptr)
    (hx : STACK_MEM_HI.toNat ≤ x.toNat) : (contextState s pidPtr start count).mem x = s.mem x := by
  have keep {st : SvmState} (o v : Ptr) (h : (contextPtr + o).toNat + 8 ≤ STACK_MEM_HI.toNat) :
      (st.writeU64 (contextPtr + o) v).mem x = st.mem x :=
    stackOnly_preserves_accMem (stackOnly_writeU64 v h) hx
  simp (disch := decide) only [contextState, keep]
private theorem clock_context_frame {s0 s : SvmState} {slot : UInt64} (hSp : s0.stackSp = STACK_MEM_HI)
    (hClk : Percolator.Core.Kernels.getClockSlot s0 = .ok slot s) (p start count : Ptr) :
    FreshFrame 80 s0 (contextState s p start count) := by
  have h := (kernel_getClock_iff ..).mp hClk
  have room : 40 ≤ s0.stackSp.toNat ∧ s0.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s0.stackSp - 40 ≠ 0 := by
    rw [hSp]
    decide
  have sp : StackStep s0 (contextState s p start count) 80 := by
    change s0.stackSp.toNat - 80 ≤ contextPtr.toNat ∧ contextPtr.toNat ≤ s0.stackSp.toNat
    rw [hSp]
    decide
  have caller : s.callerProgramId = s0.callerProgramId := SvmMetaPres.getClockSlot.callerProgramId h
  refine ⟨sp, SvmCpiPres.getClockSlot _ _ s h, caller, ?_⟩
  intro x hx
  have above := hSp ▸ hx
  exact (contextMemory s p start count x above).trans
    (WritesWithin.getClockSlot_stack_frame _ _ _ room.1 room.2.1 room.2.2 h x (Nat.not_lt.mpr above))
private theorem empty_frame_read {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i : Fin 7} {s t : SvmState}
    (h : MemStackOr s t (b.inDirtyDataSlots [])) (hv : SpanValid (b.dataPtr i.val) codec.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  stackOnly_preserves_readStruct codec (h.weaken fun _ ⟨_, hi, _, _⟩ => List.not_mem_nil hi) hv
/-! ## General (native / delegated / any-state) SPL transfer layer -/
private theorem slot_data_base (b : Slots c metas signers ix pid) {i : Fin 7}
    (nd : b.nonDup i = true) : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
  exact dataPtr_toNat_of_lt (FrameAuto.header_end_lt nd)
svm_struct VaultTokenFields where
  | mint : pubkey @ 0
  | wallet : pubkey @ 32
  | amount : u64 @ 64
  | delegateOpt : u32 @ 72
  | state : u8 @ 108

private theorem token_byte_in_slot (b : Slots c metas signers ix pid) {i : Fin 7} (nd : b.nonDup i = true)
    {off : Nat} (h : off < 165) : inSpanNat (b.slotPtr i.val) 253 (b.dataPtr i.val + UInt64.ofNat off) := by
  have hBase := slot_data_base b nd
  have hEnd := (b.slot_info nd).2.1
  have hpad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSpanNat
  rw [u64_add_ofNat_toNat_noWrap (by omega), hBase]
  omega

open LeanSVM.Verify.SplTransferAuto

/-- The SPL receipt together with its interpretation at the serialized account keys. -/
private structure TokenEffectGen (b : Slots c metas signers ix pid)
    (src dst mint auth : Fin 7) (amount : UInt64) (s t : SvmState) : Prop where
  spl : SplTransferPostGen s t (b.slotPtr src.val) (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val) amount
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcWritable : metaIsWritable metas (b.key src) = true
  dstWritable : metaIsWritable metas (b.key dst) = true
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  mintKey : accKey s (b.slotPtr mint.val) = b.key mint
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  srcRead : VaultTokenFields.read s (b.dataPtr src.val) = VaultTokenFields.readBytes (b.acct src).data
  dstRead : VaultTokenFields.read s (b.dataPtr dst.val) = VaultTokenFields.readBytes (b.acct dst).data
  distinct : accKey s (b.slotPtr src.val) ≠ accKey s (b.slotPtr dst.val)
  auth : (b.acct src).splOwner = b.key auth ∨ (b.acct src).splDelegateOpt = 1

private theorem xfer_pre (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty)) :
    AgaveAuto.TransferContext s (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) := by
  let slots : TxCommitFrame.TransferSlots b :=
    ⟨6, src, mint, dst, auth, nd 6, nd src, nd mint, nd dst, nd auth, hne, htok⟩
  exact AgaveAuto.TransferContext.of_bundle slots (canonFrame pre)

private theorem slotFlags {b : Slots c metas signers ix pid} {i : Fin 7} (nd : b.nonDup i = true)
    {s : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty)) :
    (s.readU8 (b.slotPtr i.val + ABI.accIsSignerOffset) ≠ 0 ↔ b.key i ∈ signers) ∧
    (s.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0 ↔ metaIsWritable metas (b.key i) = true) := by
  have span := FrameAuto.slot_spanValid (slotPrefix (w := 88)) nd
  have same := HdrEq.of_unchanged span (b.hdr_unchanged_of_inDirtyDataSlots pre nd)
  rw [same.isSigner, same.isWritable]
  have facts := ConstructiveChainAuto.slotFacts b i.isLt nd
  exact ⟨facts.signer, facts.writable⟩

/-- Core: the state-level transfer facts become `TokenEffectGen` over the pre-state `ChainAcct`s. -/
private theorem xfer_core (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7}
    {s t : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hsrc : src.val ∉ dirty) (hdst : dst.val ∉ dirty) {amount : UInt64}
    (distinct : accKey s (b.slotPtr src.val) ≠ accKey s (b.slotPtr dst.val))
    (post : SplTransferPostGen s t (b.slotPtr src.val) (b.slotPtr mint.val) (b.slotPtr dst.val)
      (b.slotPtr auth.val) amount) : TokenEffectGen b src dst mint auth amount s t := by
  obtain ⟨hSW, hDW, hSO, hDO, hSL, hDL, _, _, ms, md⟩ := post.pre
  have slotHdr := fun i => b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  have sizeOf (i : Fin 7) (len : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
      (b.acct i).data.size = 165 := by
    have size := AgaveAuto.readAccDataLen_of_dataFrame (canonFrame pre) (nd i)
    change (s.readU64 _).toNat = _ at size
    exact size.symm.trans (congrArg UInt64.toNat len)
  have szS := sizeOf src hSL
  have szD := sizeOf dst hDL
  have reads (i : Fin 7) (clean : i.val ∉ dirty) (sz : (b.acct i).data.size = 165) :
      VaultTokenFields.read s (b.dataPtr i.val) = VaultTokenFields.readBytes (b.acct i).data := by
    have fit : VaultTokenFields.size.toNat ≤ (b.acct i).data.size := sz ▸ by decide
    rw [VaultTokenFields.readBytes_eq_read_pre b (nd i) fit]
    have inside := FrameAuto.slot_data_span (nd i) (Nat.le_trans fit (Nat.le_add_right _ _))
    exact VaultTokenFields.read_eq_of_mem_agree (FrameAuto.slot_spanValid inside (nd i))
      (cleanSpan pre (nd i) clean inside)
  have rS := reads src hsrc szS
  have rD := reads dst hdst szD
  have key (i : Fin 7) := (slotHdr i).1
  refine ⟨post, szS, szD, (slotFlags (nd src) pre).2.mp hSW, (slotFlags (nd dst) pre).2.mp hDW,
    (slotHdr src).2.1.symm.trans hSO, (slotHdr dst).2.1.symm.trans hDO, key mint, ?_, ?_, rS, rD, distinct, ?_⟩
  · have h : splMint s (b.slotPtr src.val) = (b.acct src).splMint := congrArg VaultTokenFields.mint rS
    simp only [splMint, SPL_TOKEN_MINT_OFF, u64_add_0] at h
    exact h.symm.trans (ms.trans (key mint))
  · have h : splMint s (b.slotPtr dst.val) = (b.acct dst).splMint := congrArg VaultTokenFields.mint rD
    simp only [splMint, SPL_TOKEN_MINT_OFF, u64_add_0] at h
    exact h.symm.trans (md.trans (key mint))
  · exact (post.distinct distinct).1.imp
      (fun h => (congrArg VaultTokenFields.wallet rS).symm.trans (h.trans (key auth)))
      ((congrArg VaultTokenFields.delegateOpt rS).symm.trans ·)
private theorem TokenEffectGen.of_mem {b : Slots c metas signers ix pid} {s u t : SvmState}
    {src dst mint auth : Fin 7} {amt : UInt64} (receipt : TokenEffectGen b src dst mint auth amt s t)
    (same : s.mem = u.mem) : TokenEffectGen b src dst mint auth amt u t := by
  cases s
  cases u
  cases same
  exact { receipt with spl := { receipt.spl with effect := receipt.spl.effect } }

/-- User-signed `TransferChecked` between two clean slots: model-free effect and signer fact. -/
private theorem transfer_effect_user (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (htok : b.key 6 = splTokenProgId) (policy : CpiPolicyAgave pid hCpi) {amount : UInt64} {dec : UInt8}
    {t : SvmState} (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount dec (b.sPreCpi hCpi) = .ok () t) :
    TokenEffectGen b 3 5 4 2 amount b.sPre t := by
  have pre := preCpi_frame (hCpi := hCpi) b
  have ctx := xfer_pre b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide) htok pre
  have caller : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid := rfl
  have pol : CpiPolicyAgave (bytesToPubkey (b.sPreCpi hCpi).callerProgramId) (b.sPreCpi hCpi).cpiHandler := by
    rwa [caller, bytesToPubkey_pubkeyToBytes]
  have post := spl_transfer_checked_postgen_spec pol
    ⟨show 376 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
    (TransferGeometry.of_context ctx).1 (fun _ => ctx.disjoint) run
  have eff := xfer_core b nd pre (by decide) (by decide) ctx.distinct post.1
  exact eff.of_mem (b.sPreCpi_mem hCpi)
/-- Preconditions for invoking the vault's PDA signer at the current handler state. -/
private def VaultSigner (pid : Pubkey) (s : SvmState) : Prop :=
  CpiPolicyAgave pid s.cpiHandler ∧ s.callerProgramId = pubkeyToBytes pid ∧ StackRoom s 449

private theorem VaultSigner.sub {s t : SvmState} (signer : VaultSigner pid s) {ptr off amount err value : UInt64}
    (run : subU64At ptr off amount err s = .ok value t) : VaultSigner pid t := by
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp run
  exact signer

/-- PDA-signed `TransferChecked` between two clean slots: model-free effect and PDA derivation fact. -/
private theorem transfer_effect_signed (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7} (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s t : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hsrc : src.val ∉ dirty) (hdst : dst.val ∉ dirty)
    (signer : VaultSigner pid s)
    {amount : UInt64} {dec : UInt8} {bump : UInt8}
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val)
             (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val)
             amount dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump s = .ok () t) :
    TokenEffectGen b src dst mint auth amount s t ∧ (b.key auth ∉ signers →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s (AccountView.keyPtr (b.slotPtr 0))) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key auth)) := by
  obtain ⟨hPol, hCaller, room⟩ := signer
  have ctx := xfer_pre b nd (mint := mint) (auth := auth) hne htok pre
  have pol : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler := by
    rwa [hCaller, bytesToPubkey_pubkeyToBytes]
  have seed := b.keyPtr_spanValid (nd 0)
  have info := b.slot_info (nd 0)
  have key := keyPtr_toNat_of_lt (a := b.slotPtr (0 : Fin 7).val) (by omega)
  have low := Nat.le_trans info.1 (Nat.le_add_right _ 8)
  obtain ⟨post, _, priv, _⟩ := spl_transfer_checked_signed_postgen_spec pol room
    (TransferGeometry.of_context ctx).1 (key ▸ low) seed.2 (fun _ => ctx.disjoint) run
  refine ⟨xfer_core b nd pre hsrc hdst ctx.distinct post, fun hn => ?_⟩
  have hz := Classical.not_not.mp (mt (slotFlags (nd auth) pre).1.mp hn)
  have pda := (priv.2.2 hz).1
  rwa [hCaller, (b.slot_hdr_info_of_unchanged (nd auth) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd auth))).1] at pda
/-- A write footprint made of dirty data slots and the transfer footprint. -/
private abbrev FrameGen (b : Slots c metas signers ix pid) (src dst : Fin 7) (dirty : List Nat)
    (s t : SvmState) : Prop :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots dirty x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    t.mem x = s.mem x
private structure TransferCommitFrame (b : Slots c metas signers ix pid) (src dst : Fin 7)
    (t post : SvmState) : Prop where
  writes : FrameGen b src dst [0, 1] b.sPre post
  source : ∀ x, inSpanNat (b.slotPtr src.val) 253 x → post.mem x = t.mem x
  destination : ∀ x, inSpanNat (b.slotPtr dst.val) 253 x → post.mem x = t.mem x

private theorem TokenEffectGen.deposit {b : Slots c metas signers ix pid} {t post : SvmState} {amount : UInt64}
    (eff : TokenEffectGen b 3 5 4 2 amount b.sPre t) (nd : ∀ i, b.nonDup i = true)
    {dirty : List Nat} (tail : MemStackOr t post (b.inDirtyDataSlots dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : TransferCommitFrame b 3 5 t post := by
  have writes := widen_data b tail sub
  refine ⟨fun x hx h => (account_untouched writes x hx (not_or.mp h).1).trans
    (eff.spl.frame x hx (not_or.mp h).2), ?_, ?_⟩
  · exact fun x hx => (cleanSpan writes (nd 3) (by decide) (slotPrefix (w := 253)) x hx).symm
  · exact fun x hx => (cleanSpan writes (nd 5) (by decide) (slotPrefix (w := 253)) x hx).symm

private theorem TokenEffectGen.withdraw {b : Slots c metas signers ix pid} {src dst mint auth : Fin 7}
    {s post : SvmState} {amount : UInt64} (eff : TokenEffectGen b src dst mint auth amount s post)
    {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : TransferCommitFrame b src dst post post :=
  ⟨fun x hx h => (eff.spl.frame x hx (not_or.mp h).2).trans
    (account_untouched (widen_data b pre sub) x hx (not_or.mp h).1), fun _ _ => rfl, fun _ _ => rfl⟩

private theorem tokenWritesWithin (b : Slots c metas signers ix pid) {j : Fin 7} (nd : b.nonDup j = true)
    (k : UInt64) (fit : 64 + k.toNat ≤ 10240) :
    FrameAuto.WithinSlot b j (b.dataPtr j.val + 64) k ∧
      FrameAuto.WithinSlot b j (b.slotPtr j.val + ABI.accLamportsOffset) 8 :=
  ⟨FrameAuto.slot_data_subspan nd (by
    change 64 + k.toNat ≤ (b.acct j).data.size + 10240
    omega), FrameAuto.slot_subspan nd (by
    change 80 ≤ 88 + _ + _
    omega)⟩

private theorem avoids_transfer_slot (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst i : Fin 7} {p w : Ptr}
    (within : FrameAuto.WithinSlot b i p w) (hs : i ≠ src) (ht : i ≠ dst) :
    Avoids p w (SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val)) := by
  obtain ⟨sd, sl⟩ := tokenWritesWithin b (nd src) 65 (by decide)
  obtain ⟨dd, dl⟩ := tokenWritesWithin b (nd dst) 8 (by decide)
  exact Avoids.spans₄ (FrameAuto.slots_disjoint within sd hs (nd i) (nd src))
    (FrameAuto.slots_disjoint within dd ht (nd i) (nd dst))
    (FrameAuto.slots_disjoint within sl hs (nd i) (nd src))
    (FrameAuto.slots_disjoint within dl ht (nd i) (nd dst))

private theorem core_readback (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7}
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    (hSrc : i ≠ src) (hDst : i ≠ dst) (hw : metaIsWritable metas (b.key i) = true) :
    TxCommitFrame.SlotReadback b post i := by
  refine (TxCommitFrame.readback_of_header ⟨nd i, hw⟩ ?_).1
  intro x hx
  have header := slotPrefix (b := b) (i := i) (w := 88)
  apply (frame x (Nat.le_trans (b.slot_info (nd i)).1 hx.1) ?_).symm
  refine not_or.mpr ⟨?_, avoids_transfer_slot b nd header hSrc hDst x hx⟩
  rintro ⟨j, _, hj, inside⟩
  have base := slot_data_base b hj
  unfold inSpanNat at inside
  change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 at hx
  by_cases eq : i = j
  · subst j
    omega
  · rcases TxCommitFrame.slotDisjoint eq (nd i) hj with h | h <;> omega

private theorem mintMagic (a : ChainAcct) : a.splMint.w0.toUInt32 = byteArrayReadU32 a.data 0 := by
  change ((byteArrayReadU32 a.data 0).toUInt64 ||| ((byteArrayReadU32 a.data 4).toUInt64 <<< 32)).toUInt32 = _
  rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64]
  suffices ∀ (v : UInt64), (v <<< 32).toUInt32 = 0 by rw [this, UInt32.or_zero]
  intro v
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp [UInt64.toBitVec_toUInt32]

/-- Chain-level readback of a transferred token slot, expressed through the transfer's post state `t`. -/
private theorem tok_commit (b : Slots c metas signers ix pid) {i : Fin 7} (nd : b.nonDup i = true)
    {post t : SvmState} (hz : (b.acct i).data.size = 165) (hw : metaIsWritable metas (b.key i) = true)
    (length : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (owner : accOwner t (b.slotPtr i.val) = (b.acct i).owner)
    (mint : splMint t (b.slotPtr i.val) = (b.acct i).splMint)
    (hSame : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → post.mem x = t.mem x) :
    ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧ a'.owner = (b.acct i).owner ∧ a'.data.size = 165 ∧
      a'.splMint = splMint t (b.slotPtr i.val) ∧ a'.splOwner = splOwner t (b.slotPtr i.val) ∧
      a'.splAmount = splBalance t (b.slotPtr i.val) ∧ a'.splDelegateOpt = t.readU32 (b.dataPtr i.val + 72) ∧
      a'.splState = splState t (b.slotPtr i.val) ∧ byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct i).data 0 := by
  have header : AccMemUnchanged post t (b.slotPtr i.val) 253 := hSame
  have valid := FrameAuto.slot_spanValid (slotPrefix (w := 253)) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans length
  have own := (header.readPubkey (off := ABI.accOwnerOffset) valid (by decide)).trans owner
  let a := readChainAcctFromSlot post (b.key i) (b.slotPtr i.val) (b.acct i).executable
  have size : a.data.size = 165 := (readChainAcctFromSlot_size ..).trans (congrArg UInt64.toNat len)
  have fields : VaultTokenFields.readBytes a.data = VaultTokenFields.read t (b.dataPtr i.val) := by
    apply (svm_codec VaultTokenFields : TypedStructCodec VaultTokenFields).readBytes_eq
    · exact (b.slot_spanValid nd).1.mono (by
        rw [hz]
        decide)
    · intro off small
      have fit := Nat.lt_of_lt_of_le small (by decide : VaultTokenFields.size.toNat ≤ 165)
      exact (readChainAcctFromSlot_byte post _ _ _ off (len ▸ fit)).trans (hSame _ (token_byte_in_slot b nd fit))
  have postMint : a.splMint = splMint t (b.slotPtr i.val) := congrArg VaultTokenFields.mint fields
  have kept := postMint.trans mint
  exact ⟨a, commitTx_writable_at_slot c metas signers post hw (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i nd),
    own, size, postMint, congrArg VaultTokenFields.wallet fields,
    congrArg VaultTokenFields.amount fields, congrArg VaultTokenFields.delegateOpt fields,
    congrArg VaultTokenFields.state fields,
    (mintMagic a).symm.trans ((congrArg (fun k : Pubkey => k.w0.toUInt32) kept).trans (mintMagic _))⟩

/-- A positive data length rules out the empty-account fallback at this key. -/
theorem present_of_data_size_pos {c : Chain} {k : Pubkey} (pos : 0 < (c.acctOrEmpty k).data.size) :
    c.accts k = some (c.acctOrEmpty k) := by
  cases old : c.accts k with
  | none => simp [Chain.acctOrEmpty, old] at pos
  | some a => simp [Chain.acctOrEmpty, old]

theorem token_slot_present {b : Slots c metas signers ix pid} {i : Fin 7}
    (h : (b.acct i).data.size = 165) : c.accts (b.key i) = some (b.acct i) :=
  present_of_data_size_pos (show 0 < (b.acct i).data.size from h ▸ by decide)
/-- Decode a checked state slot and continue execution in the same serialized state. -/
private theorem checkedStateSlot {b : Slots c metas signers ix pid} {i : Fin 7}
    {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState} {tail : Unit → SolanaM Unit}
    (nd : b.nonDup i = true) (writable : metaIsWritable metas (b.key i) = true) (hsz : 4 ≤ sz.toNat)
    (run : (checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err >>= tail) (b.sPreCpi hCpi) = .ok () s) :
    StateSlot b i sz ∧ ((b.acct i).data.size = sz.toNat ∧ (b.acct i).owner = pid ∧
      byteArrayReadU32 (b.acct i).data 0 = magic) ∧ tail () (b.sPreCpi hCpi) = .ok () s := by
  obtain ⟨⟨owner, len, magic⟩, next⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok run
  obtain ⟨a, ha, ho, hs, hm, hv⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) nd hsz (fun _ _ => rfl)
    (owner.trans ((b.sPreCpi_readPubkey hCpi _).trans b.lift_progId)) len magic
  obtain rfl := (acct_eq ha).symm
  exact ⟨⟨ha, Nat.le_of_eq hs.symm, hv, writable⟩, ⟨hs, ho, hm⟩, next⟩
/-- Pre-state facts about the two state slots, common to all vault handlers. -/
structure PreGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (stSz : UInt64) (stMagic : UInt32) : Prop where
  dexOwner : (b.acct 0).owner = pid
  dexSize : (b.acct 0).data.size = Dex.size.toNat
  dexMagic : byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX
  dexRead : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0)
  stOwner : (b.acct 1).owner = pid
  stSize : (b.acct 1).data.size = stSz.toNat
  stMagic : byteArrayReadU32 (b.acct 1).data 0 = stMagic
  stRead : codec.readBytes (b.acct 1).data = codec.read b.sPre (b.dataPtr 1)
  dexPresent : c.accts (b.key 0) = some (b.acct 0)
  stPresent : c.accts (b.key 1) = some (b.acct 1)
/-- Post-state facts of a vault handler with an arbitrary (native / delegated / any) SPL transfer. -/
structure PostGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (post : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
      a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    a.owner = (b.acct 1).owner ∧ a.data.size = (b.acct 1).data.size ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  srcCommit : ∃ a', (commitTx c metas signers post).accts (b.key src) = some a' ∧
    a'.owner = (b.acct src).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct src).splOwner ∧ a'.splState = 1 ∧ ((b.acct src).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a'.splAmount = (b.acct src).splAmount - amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct src).data 0
  dstCommit : ∃ a', (commitTx c metas signers post).accts (b.key dst) = some a' ∧
    a'.owner = (b.acct dst).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct dst).splOwner ∧ a'.splState = 1 ∧ a'.splDelegateOpt = (b.acct dst).splDelegateOpt ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a'.splAmount = (b.acct dst).splAmount + amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct dst).data 0
  others : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = some a →
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  othersNone : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = none →
    ∀ a', (commitTx c metas signers post).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0
private abbrev VaultResult {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (post : SvmState) : Prop :=
  PostGen codec b src dst mint amount dexUpdate stateUpdate post ∧
    VaultPost codec b src dst amount dexUpdate stateUpdate post
private theorem transfer_in_slots (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) (src dst : Fin 7) {x : Ptr}
    (hx : SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) :
    b.inDirtySlots [src.val, dst.val] x := by
  have inside (i : Fin 7) (hi : i.val ∈ [src.val, dst.val]) {p w} (fit : FrameAuto.WithinSlot b i p w)
      (atByte : inSpan p w x) : b.inDirtySlots [src.val, dst.val] x := by
    refine ⟨i, hi, nd i, ?_⟩
    unfold FrameAuto.WithinSlot FrameAuto.slotSize at fit
    exact ⟨Nat.le_trans fit.1 atByte.1, Nat.lt_of_lt_of_le atByte.2 fit.2⟩
  obtain ⟨sd, sl⟩ := tokenWritesWithin b (nd src) 65 (by decide)
  obtain ⟨dd, dl⟩ := tokenWritesWithin b (nd dst) 8 (by decide)
  rcases hx with hs | hd | hs | hd
  · exact inside src (by simp) sd hs
  · exact inside dst (by simp) dd hd
  · exact inside src (by simp) sl hs
  · exact inside dst (by simp) dl hd

private theorem FrameGen.fullSlots {b : Slots c metas signers ix pid} {src dst : Fin 7}
    {post : SvmState} (nd : ∀ i, b.nonDup i = true) (frame : FrameGen b src dst [0, 1] b.sPre post) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [0, 1, src.val, dst.val] x →
      post.mem x = b.sPre.mem x := by
  intro x hlo hx
  apply frame x hlo
  intro h
  apply hx
  rcases h with h | h
  · obtain ⟨i, hi, hn, hm⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
    exact ⟨i, List.mem_append_left [src.val, dst.val] hi, hn, hm⟩
  · obtain ⟨i, hi, hn, hm⟩ := transfer_in_slots b nd src dst h
    exact ⟨i, List.mem_append_right [0, 1] hi, hn, hm⟩

private theorem commit_other {b : Slots c metas signers ix pid} (dirty : List (Fin 7)) {post : SvmState}
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots (dirty.map Fin.val) x → post.mem x = b.sPre.mem x)
    {key : Pubkey} (clean : key ∉ dirty.map b.key) :
    (∀ a, c.accts key = some a → (commitTx c metas signers post).accts key = some a) ∧
    (c.accts key = none → ∀ a, (commitTx c metas signers post).accts key = some a →
      a.owner = Pubkey.zero ∧ a.data.size = 0) := by
  have avoid := AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (slots := dirty.map Fin.val)
    (dirty := fun k => k ∈ dirty.map b.key) fun i hi => by
      obtain ⟨j, hj, eq⟩ := List.mem_map.mp hi
      exact (Fin.ext eq : j = i) ▸ List.mem_map_of_mem hj
  refine ⟨fun a ha => ?_, fun absent a ha => ?_⟩
  · apply Eq.trans _ ha
    apply commitTx_untouched_of_not_in_dirtySlots_full c metas signers ix pid post (dirty.map Fin.val) b.hB
    · exact fun x hlo h => frame x hlo fun ⟨i, hi, hn, hx⟩ =>
        h _ (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hn) hi hx
    · intro j _ _ hk hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      exact clean ((show b.key i = key from hk) ▸ List.mem_map_of_mem hi)
    · intro missing
      cases ha.symm.trans missing
  · exact commitTx_preserves_universal_acct_pred
      (fun k a => c.accts k = none → k ∉ dirty.map b.key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      c metas signers ix pid defaultCpiHandler post _ b.hB (fun _ _ h e => nomatch h.symm.trans e)
      frame (fun _ j hj hk nd _ ⟨x, hx, hw⟩ _ hc => (avoid j hj nd (hk ▸ hc) x (hk ▸ hx) hw).elim)
      key a ha absent clean

private theorem finalizeGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint auth : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {post s t : SvmState}
    (eff : TokenEffectGen b src dst mint auth amount s t) (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (frame : TransferCommitFrame b src dst t post)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (preserve : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    VaultResult codec b src dst mint amount du au post := by
  have hc : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0)) := hd ▸ preserve
  have dp : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) :=
    Dex.readBytes_eq_read_pre b (nd 0) d.fits
  have ap := a.readPre codec (nd 1)
  have different {i j : Fin 7} (hi : i.val ∈ [0, 1]) (hj : j.val ∉ [0, 1]) : i ≠ j := fun h => hj (h ▸ hi)
  have rbD := core_readback b nd frame.writes
    (different (i := 0) (by decide) hsrcN) (different (i := 0) (by decide) hdstN) d.writable
  have rbA := core_readback b nd frame.writes
    (different (i := 1) (by decide) hsrcN) (different (i := 1) (by decide) hdstN) a.writable
  let d' := (commitTx c metas signers post).acctOrEmpty (b.key 0)
  let a' := (commitTx c metas signers post).acctOrEmpty (b.key 1)
  have hdr : Dex.readBytes d'.data = Dex.read post (b.dataPtr 0) := rbD.readStruct (svm_codec Dex) d.fits
  have har : codec.readBytes a'.data = codec.read post (b.dataPtr 1) := rbA.readStruct codec a.fits
  have srcMint := eff.spl.srcMint.trans eff.mintKey
  have dstMint := eff.spl.dstMint.trans eff.mintKey
  obtain ⟨s', hsc, hso, hssz, hsm, hsw, hsa, hsd, hss, hsmg⟩ :=
    tok_commit b (nd src) eff.srcSize eff.srcWritable eff.spl.srcLen (eff.spl.srcOwner.trans eff.srcOwner.symm)
      (srcMint.trans eff.srcMintPre.symm) frame.source
  obtain ⟨d2, hdc2, hdo2, hdsz2, hdm', hdw', hda', hdd', hds', hdmg⟩ :=
    tok_commit b (nd dst) eff.dstSize eff.dstWritable eff.spl.dstLen (eff.spl.dstOwner.trans eff.dstOwner.symm)
      (dstMint.trans eff.dstMintPre.symm) frame.destination
  obtain ⟨_, funded, noOverflow, debit, credit⟩ := eff.spl.effect.2.resolve_left (eff.distinct ∘ And.left)
  have srcBal : splBalance s (b.slotPtr src.val) = (b.acct src).splAmount :=
    congrArg VaultTokenFields.amount eff.srcRead
  have dstBal : splBalance s (b.slotPtr dst.val) = (b.acct dst).splAmount :=
    congrArg VaultTokenFields.amount eff.dstRead
  rw [srcBal] at funded debit
  rw [dstBal] at noOverflow credit
  have dexRead := hdr.trans (hd.trans (congrArg du dp.symm))
  have stRead := har.trans (ha.trans (congrArg au ap.symm))
  have conRead (hOld : Conserves (Dex.readBytes (b.acct 0).data)) : Conserves (Dex.readBytes d'.data) :=
    hdr ▸ hc (dp ▸ hOld)
  have other k (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hs : k ≠ b.key src) (ht : k ≠ b.key dst) :=
    commit_other [0, 1, src, dst] (frame.writes.fullSlots nd) (key := k) (by simp [h0, h1, hs, ht])
  have untouched := fun k a h0 h1 hs ht => (other k h0 h1 hs ht).1 a
  refine ⟨?_, hd, ha, hc, ⟨d', rbD.lookup, dexRead⟩, fun h => ⟨d', rbD.lookup, conRead h⟩, ⟨a', rbA.lookup, stRead⟩,
    ⟨s', hsc, funded, hsa.trans debit⟩, ⟨d2, hdc2, noOverflow, hda'.trans credit⟩, untouched⟩
  refine ⟨frame.writes, eff.srcSize, eff.dstSize, eff.srcOwner, eff.dstOwner,
    eff.srcMintPre, eff.dstMintPre,
    ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, dexRead⟩,
    fun h => ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, conRead h⟩,
    ⟨a', rbA.lookup, rbA.owner_eq, rbA.data_size_eq, stRead⟩,
    ⟨s', hsc, hso, hssz, hsm.trans srcMint, hsw.trans (eff.spl.srcOwnerKept.trans
        (congrArg VaultTokenFields.wallet eff.srcRead)), hss.trans eff.spl.srcState,
      fun h0 => hsd.trans (eff.spl.srcNoDelegate ((congrArg VaultTokenFields.delegateOpt eff.srcRead).trans h0)),
      funded, hsa.trans debit, hsmg⟩,
    ⟨d2, hdc2, hdo2, hdsz2, hdm'.trans dstMint, hdw'.trans (eff.spl.dstOwnerKept.trans
        (congrArg VaultTokenFields.wallet eff.dstRead)), hds'.trans eff.spl.dstState,
      hdd'.trans (eff.spl.dstDelegate.trans (congrArg VaultTokenFields.delegateOpt eff.dstRead)),
      noOverflow, hda'.trans credit, hdmg⟩,
    fun k old h0 h1 hs hd hk => ⟨old, untouched k old h0 h1 hs hd hk, rfl, rfl⟩,
    fun k h0 h1 hs ht => (other k h0 h1 hs ht).2⟩
private theorem xfer_keeps_state {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth i : Fin 7} {s t : SvmState} {amount : UInt64}
    (eff : TokenEffectGen b src dst mint auth amount s t) (d : StateSlot b i codec.size)
    (hs : i ≠ src) (ht : i ≠ dst) : codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) := by
  have within := FrameAuto.slot_data_span (w := codec.size) (nd i) (Nat.le_trans d.fits (Nat.le_add_right _ _))
  have avoid := avoids_transfer_slot b nd within hs ht
  exact codec.read_local d.span fun x hx =>
    (eff.spl.frame x (Nat.le_trans (b.slot_info (nd i)).1 (Nat.le_trans within.1 hx.1)) (avoid x hx)).symm
private theorem pda_from_dex_key {b : Slots c metas signers ix pid} {s : SvmState} {dirty : List Nat}
    (nd : b.nonDup 0 = true) (frame : MemStackOr b.sPre s (b.inDirtyDataSlots dirty)) {src : Fin 7} {bump : UInt8}
    (hpda : b.key src ∉ signers → pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s (b.slotPtr 0)) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key src)) : b.key src ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key src) := by
  intro hn
  have hKey := (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1
  exact ⟨bump, hKey ▸ hpda hn⟩
private theorem checkedAmount (b : Slots c metas signers ix pid) (len : 9 ≤ UInt64.ofNat ix.size)
    {tail : UInt64 → SolanaM Unit} {t : SvmState}
    (run : (do
      let amount ← loadU64 (afterAccsPtr ACC_MEM_LO b.specs + 8) 1
      SolanaM.require (amount > 0) PErr.invalidParams
      tail amount) (b.sPreCpi hCpi) = .ok () t) :
    0 < byteArrayReadU64 ix 1 ∧ tail (byteArrayReadU64 ix 1) (b.sPreCpi hCpi) = .ok () t := by
  svm_peel_body run
  rw [amount_read b len] at hreq run
  exact ⟨hreq, run⟩
private theorem pre_gen {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {sz : UInt64} {magic : UInt32} (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hDex : (b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = pid ∧
      byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX)
    (hState : (b.acct 1).data.size = sz.toNat ∧ (b.acct 1).owner = pid ∧
      byteArrayReadU32 (b.acct 1).data 0 = magic) : PreGen codec b sz magic :=
  ⟨hDex.2.1, hDex.1, hDex.2.2, Dex.readBytes_eq_read_pre b (nd 0) d.fits,
    hState.2.1, hState.1, hState.2.2, a.readPre codec (nd 1), d.present, a.present⟩
private abbrev MarketDepositFacts (b : Slots c metas signers ix pid) (post : UInt64 → Prop) : Prop :=
  let amount := byteArrayReadU64 ix 1
  let m := Market.read b.sPre (b.dataPtr 1)
  Authorization b vaultSlots ∧ 0 < amount ∧ m.dex = b.key 0 ∧
    (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧ post amount
private abbrev MarketDepositGeneral (b : Slots c metas signers ix pid) (post : Prop) : Prop :=
  ((b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
    PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧ post
private abbrev MarketDebitFacts (b : Slots c metas signers ix pid) (slots : TransferSlots)
    (auth : Market → Pubkey) (bucket amount : Market → UInt64) (post : UInt64 → Prop) : Prop :=
  let m := Market.read b.sPre (b.dataPtr 1)
  Authorization b slots ∧ m.dex = b.key 0 ∧ auth m ≠ Pubkey.zero ∧ auth m = b.key 2 ∧
    0 < amount m ∧ amount m ≤ bucket m ∧ post (amount m)
private abbrev MarketDebitGeneral (b : Slots c metas signers ix pid) (vault : Fin 7)
    (amount : UInt64) (post : Prop) : Prop :=
  (b.key vault ∉ signers → ∃ bump : UInt8,
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key vault)) ∧
  amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
  PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧ post
/-- Successful transfers from the same seven-slot account parser. -/
private structure MarketTransferSpecs (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (post : SvmState) : Prop where
  creditInsurance :
    handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
        MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
          (fun m => {m with insurance := m.insurance + amount}) post ∧
          (Market.readBytes (b.acct 1).data).insurance.toNat + amount.toNat < 2 ^ 64)
  creditBuffer :
    handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
        MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
          (fun m => {m with buffer := m.buffer + amount}) post)
  insurance :
    handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid,
        MarketDebitFacts b vaultSlots Market.insuranceAuth Market.insurance
          (fun _ => byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
          (fun m => {m with insurance := m.insurance - amount}) post)
  buffer :
    handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid,
        MarketDebitFacts b vaultSlots Market.bufferAuth Market.buffer (fun _ => byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
          (fun m => {m with buffer := m.buffer - amount}) post)
  reward :
    handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDebitFacts b rewardSlots Market.rewardRecipient Market.rewardAccrued
          (fun m => if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 4 amount (VaultResult (svm_codec Market) b 4 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
          (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) post)

/-- The five market transfers share a canonical seven-slot prefix, checked field updates, and commit readback. -/
private theorem marketTransfers (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState} :
    MarketTransferSpecs c metas signers ix pid hCpi post := by
  refine ⟨?creditInsurance, ?creditBuffer, ?insurance, ?buffer, ?reward⟩
  all_goals intro run
  case' creditInsurance => unfold handleDepositInsurance at run
  case' creditBuffer => unfold handleDepositBuffer at run
  case' insurance => unfold handleWithdrawInsurance at run
  case' buffer => unfold handleWithdrawBuffer at run
  case' reward => unfold handleClaimReward at run
  all_goals
    simp only [VaultTransferAccs.unpack, RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
    obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
    dsimp only at run
    obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
    obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
    obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  case' creditInsurance | creditBuffer =>
    obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
    svm_step_one run
    obtain ⟨hstatus, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
    svm_step_one run
    obtain ⟨⟨⟩, t, hXfer, run⟩ := (bind_ok_iff ..).mp run
    have eff := transfer_effect_user b nd auth.tokenProgram hPol hXfer
  case' creditInsurance =>
    obtain ⟨_, _, ma, ovM, fm, _writes, _, run⟩ := fieldStep (nd 1) a run
      (fun v t => Market.read_after_add_insurance (b.dataPtr 1) _ v _ t a.span)
    obtain ⟨_, _, da, ovD, fd', _writes, _, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_add_totalInsurance (b.dataPtr 0) _ v _ t d.span)
  case' creditBuffer =>
    obtain ⟨_, _, ma, ovM, fm, _writes, _, run⟩ := fieldStep (nd 1) a run
      (fun v t => Market.read_after_add_buffer (b.dataPtr 1) _ v _ t a.span)
    obtain ⟨_, _, da, ovD, fd', _writes, _, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_add_totalBuffer (b.dataPtr 0) _ v _ t d.span)
  case' creditInsurance | creditBuffer =>
    obtain ⟨_, _, va, ovV, fv, _writes, _, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    have fdv := fd'.trans_same fv
    have frame := writes_join fm fdv
    have preD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have preM := xfer_keeps_state (svm_codec Market) nd eff a (by decide) (by decide)
    dsimp only [Fin.val_zero, Fin.val_one] at preD preM
    have midD := d.keep (svm_codec Dex) (nd 0) fm
    have postM := a.keep (svm_codec Market) (nd 1) fdv
    dsimp only [Fin.val_zero, Fin.val_one] at midD postM
    have frameAll := eff.deposit nd frame (by simp [or_comm])
    have hlink' := key_of_pre_field Market.dex (nd 0) (readCpi Market.read b _) hlink
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have status := ((Bool.or_eq_true _ _).mp hstatus).imp beq_iff_eq.mp beq_iff_eq.mp
    have hStRead : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
    refine ⟨b, auth, hpos, hlink', status, eff.auth, hPre, ?_⟩
  case' creditInsurance => refine ⟨?_, by rwa [hStRead, ← preM]⟩
  case' creditInsurance | creditBuffer =>
    refine (finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_).1
    · rw [va, da, midD, preD]
    · change Market.read post (b.dataPtr 1) = _
      rw [postM, ma, preM]
    · intro hCon
      rw [da, midD, preD] at ovV
      rw [midD, preD] at ovD
      unfold Conserves at hCon ⊢
      dsimp only
      simp only [MathAuto.toNat_add_eq ovD, MathAuto.toNat_add_eq ovV]
      omega
  case' insurance | buffer =>
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [b.sPreCpi_readPubkey] at hnon
    obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
    obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
    let sl := vaultSlots
  case' reward =>
    obtain ⟨auth, run⟩ := checkedTransfer nd rewardSlots sig (by decide) run
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [b.sPreCpi_readPubkey] at hnon
    replace run := SvmPeel.bind_loadU64_ok run
    rw [amount_read b (of_decide_eq_true len)] at run
    svm_step_one run
    obtain ⟨hb, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨hpos, hfund⟩ := (Bool.and_eq_true_iff).mp hb
    replace hpos := of_decide_eq_true hpos
    rw [readCpi Market.read b] at hpos hfund run
    let sl := rewardSlots
  case' insurance | buffer =>
    svm_step_one run
    obtain ⟨hfund, run⟩ := SvmPeel.bind_require_ok run
    rw [readCpi Market.read b] at hfund
  case' insurance | buffer | reward =>
    have signer : VaultSigner pid (b.sPreCpi hCpi) :=
      ⟨hPol, rfl, show 449 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  case' insurance =>
    let authority := Market.insuranceAuth
    have marketWrite := Market.read_after_sub_insurance (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalInsurance (b.dataPtr 0)
  case' buffer =>
    let authority := Market.bufferAuth
    have marketWrite := Market.read_after_sub_buffer (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalBuffer (b.dataPtr 0)
  case' reward =>
    let authority := Market.rewardRecipient
    have marketWrite := Market.read_after_sub_rewardAccrued (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalRewards (b.dataPtr 0)
  all_goals
    obtain ⟨_, _, ma, _, fm, _, write, run⟩ := fieldStep (nd 1) a run
      (fun v t => marketWrite _ _ v _ t a.span)
    have signer := signer.sub write
    obtain ⟨_, _, da, leD, fd', _, write, run⟩ := fieldStep (nd 0) d run
      (fun v t => dexWrite _ _ v _ t d.span)
    have signer := signer.sub write
    obtain ⟨_, _, va, leV, fv, _, write, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
    have signer := signer.sub write
    svm_peel_body run
    have fdv := fd'.trans_same fv
    have fw := writes_join (preCpi_frame b) (writes_join fm fdv)
    obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := sl.vault) (dst := sl.counterparty)
      (mint := sl.mint) (auth := sl.vault) (by decide) auth.tokenProgram fw (by decide) (by decide) signer run
    have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have postM := xfer_keeps_state (svm_codec Market) nd eff a (by decide) (by decide)
    have midD := d.keep (svm_codec Dex) (nd 0) fm
    have midM := a.keep (svm_codec Market) (nd 1) fdv
    replace midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) := midD.trans (readCpi Dex.read b _)
    dsimp only [Fin.val_zero, Fin.val_one] at midM postD postM
    have frameAll := eff.withdraw fw (by simp [or_comm])
    have hlink' := key_of_pre_field Market.dex (nd 0) (readCpi Market.read b _) hlink
    have hauth' := key_of_pre_field authority (nd 2) (readCpi Market.read b _) hauth
    have hpda' := pda_from_dex_key (nd 0) fw hpda
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have hleV' := leV
    rw [da, midD, ← hPre.dexRead] at hleV'
    refine ⟨b, auth, hlink', hnon, hauth', hpos, of_decide_eq_true hfund, hpda', hleV', hPre, ?_⟩
    first
      | refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
      | refine (finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_).1
    · rw [postD, va, da, midD]
      all_goals rfl
    · change Market.read post (b.dataPtr 1) = _
      rw [postM, midM, ma, readCpi Market.read b]
      all_goals rfl
    · intro hCon
      rw [da, midD] at leV
      rw [midD] at leD
      simp only [TxSlotBundle.dataPtr] at leD leV hCon ⊢
      unfold Conserves at hCon ⊢
      dsimp only
      rw [u64_sub_toNat_noWrap leD, u64_sub_toNat_noWrap leV]
      omega
/-- Op 8 (general SPL) with Core's checked `Market.add_insurance`: the pre-state market `insurance` plus the
    deposit does not wrap, so the committed bucket is exactly `I + amount` in `Nat` (used by the Core
    `MktInsStepLaw` instance in `TypedModuleMathAndIns`). -/
theorem handleDepositInsurance_gen_noWrap (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol).creditInsurance h) := (marketTransfers hB hPol).creditInsurance h
/-- Op 9 (general SPL): signed market insurance withdrawal, native / delegated / any token states. -/
theorem handleWithdrawInsurance_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol).insurance h) := (marketTransfers hB hPol).insurance h
/-- Op 24 (general SPL): market buffer deposit, native / delegated / any token states. -/
theorem handleDepositBuffer_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol).creditBuffer h) := (marketTransfers hB hPol).creditBuffer h
/-- Op 25 (general SPL): signed market buffer withdrawal, native / delegated / any token states. -/
theorem handleWithdrawBuffer_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol).buffer h) := (marketTransfers hB hPol).buffer h
theorem handleClaimReward_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol).reward h) := (marketTransfers hB hPol).reward h
/-- Equal leg records at each occupied layout position, including inactive and flat legs. -/
private abbrev SameLegs (b : Slots c metas signers ix pid) (s t : SvmState) :=
  ∀ j, j < legLayout.cap →
    Leg.read t (legLayout.elemPtr (b.dataPtr 1) j) = Leg.read s (legLayout.elemPtr (b.dataPtr 1) j)

private theorem legs_of_clean {b : Slots c metas signers ix pid} {s t : SvmState} {dirty : List Nat}
    (nd : b.nonDup 1 = true) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (frame : MemStackOr s t (b.inDirtyDataSlots dirty)) (clean : 1 ∉ dirty := by decide) : SameLegs b s t := by
  have span := FrameAuto.slot_data_span (w := legLayout.totalSizeU64) nd (by
    rw [legLayout.totalSizeU64_toNat]
    omega)
  have valid := FrameAuto.slot_spanValid span nd
  exact fun j hj => legLens.readElem_eq_of_accMemUnchanged valid hj
    (fun x hx => cleanSpan frame nd clean span x (legLayout.elemSpan_sub_totalSpan valid hj hx))

private theorem legs_of_transfer {b : Slots c metas signers ix pid} {s t : SvmState} {src dst mint auth : Fin 7}
    (nd : ∀ i, b.nonDup i = true) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (eff : TokenEffectGen b src dst mint auth amount s t)
    (hs : (1 : Fin 7) ≠ src := by decide) (hd : (1 : Fin 7) ≠ dst := by decide) : SameLegs b s t := by
  have span := FrameAuto.slot_data_span (w := legLayout.totalSizeU64) (nd 1) (by
    rw [legLayout.totalSizeU64_toNat]
    omega)
  have valid := FrameAuto.slot_spanValid span (nd 1)
  intro j hj
  apply legLens.readElem_eq_of_accMemUnchanged valid hj
  intro x hx
  have inside := legLayout.elemSpan_sub_totalSpan valid hj hx
  exact (eff.spl.frame x (Nat.le_trans (b.slot_info (nd 1)).1 (Nat.le_trans span.1 inside.1))
    (avoids_transfer_slot b nd span hs hd x inside)).symm

private abbrev CommittedLegs (b : Slots c metas signers ix pid) (t : SvmState) :=
  ∃ a, (commitTx c metas signers t).accts (b.key 1) = some a ∧
    ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j

private theorem commit_legs {b : Slots c metas signers ix pid} {post : SvmState}
    (rd : TxCommitFrame.SlotReadback b post 1) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (same : SameLegs b b.sPre post) : CommittedLegs b post := by
  refine ⟨_, rd.lookup, fun j hj => ?_⟩
  have pre := StructArrayLens.readElem_serializeTx_codec (L := legLayout) (svm_codec Leg) b
    rd.writable.1 fit (by decide) hj
  have final := (rd.readArray portfolioLayout fit).2 j hj
  exact final.trans ((same j hj).trans pre)
theorem handleDepositCollateral_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      ((b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) post ∧ CommittedLegs b post := by
  unfold handleDepositCollateral at h
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at h
  obtain ⟨b, nd, h⟩ := peel_vault_prefix hB h
  dsimp only at h
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a := portfolioHeaderSlot aFull
  obtain ⟨hlink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  svm_step_one h
  obtain ⟨⟨⟩, t, hXfer, h⟩ := (bind_ok_iff ..).mp h
  have eff := transfer_effect_user b nd auth.tokenProgram hPol hXfer
  obtain ⟨_, _, vd, ovV, fv, _hwv, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, cd, ovC, fc, _hwc, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_totalCapital (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, pd, _ovP, fp, hwp, _, h⟩ := fieldStep (nd 1) a h
    (fun v t => PortfolioHeader.read_after_add_capital _ _ v _ t a.span)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat := fa.1
  have fdc := fv.trans_same fc
  have frame := writes_join fdc fp
  have preD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
  have preP := xfer_keeps_state (svm_codec PortfolioHeader) nd eff a (by decide) (by decide)
  dsimp only [Fin.val_zero, Fin.val_one] at preD preP
  have postD := d.keep (svm_codec Dex) (nd 0) fp
  have midP := a.keep (svm_codec PortfolioHeader) (nd 1) fdc
  dsimp only [Fin.val_zero, Fin.val_one] at postD midP
  simp only [Fin.val_one] at vd cd pd ovV ovC
  have frameAll := eff.deposit nd frame (by simp [or_comm])
  have hlink' := key_of_pre_field PortfolioHeader.dex (nd 0) (readCpi PortfolioHeader.read b _) hlink
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  refine ⟨b, auth, hpos, hlink', eff.auth, hPre, ?_, ?_⟩
  · refine finalizeGen (svm_codec PortfolioHeader) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
    · rw [postD, cd, vd, preD]
    · change PortfolioHeader.read post (b.dataPtr 1) = _
      rw [pd, midP, preP]
    · intro hCon
      rw [vd, preD] at ovC
      rw [preD] at ovV
      unfold Conserves at hCon ⊢
      dsimp only
      simp only [MathAuto.toNat_add_eq ovC, MathAuto.toNat_add_eq ovV]
      omega
  · apply commit_legs (core_readback b nd frameAll.writes (by decide) (by decide) wa) (Nat.le_of_eq hsz1.symm)
    intro j hj
    have head := legLens.readElem_eq_of_hdr_structWrites aFull.span hj
      (by simp only [List.mem_singleton, forall_eq]
          exact Nat.le_of_lt (by decide)) hwp
    exact head.trans ((legs_of_clean (nd 1) (Nat.le_of_eq hsz1.symm) fdc (by decide) j hj).trans
      (legs_of_transfer nd (Nat.le_of_eq hsz1.symm) eff (by decide) (by decide) j hj))
/-- Op 6 credits the depositing portfolio, the capital bucket, and the vault. -/
theorem handleDepositCollateral_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (StandardTransfer b 3 5 4 → VaultPost (svm_codec PortfolioHeader) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
          (fun p => {p with capital := p.capital + amount}) post) := by
  obtain ⟨b, auth, pos, link, _, _, facts, _⟩ := handleDepositCollateral_complete hB hPol h
  exact ⟨b, auth, pos, link, fun _ => facts.2⟩
theorem handleWithdrawCollateral_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ 0 < amount ∧ amount ≤ p.capital ∧ (b.key 5 ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
        (fun p => {p with capital := p.capital - amount}) post ∧
      (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 := by
  unfold handleWithdrawCollateral at h
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨a0, a1, a2, a3, a4, a5, a6, tr, cnt, ixS, ip⟩, sp, hp, h⟩
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := serializeTxWithCpi c metas signers ix pid hCpi) (progId := pid) hB rfl hp
  dsimp only at h
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a := portfolioHeaderSlot aFull
  obtain ⟨hLink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨hOwner, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  obtain ⟨cur, clk, hClk, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hSlot, hClkSp, hClkCpi, _, _⟩ := getClockSlot_full rfl
    ((kernel_getClock_iff ..).mp hClk)
  subst cur
  obtain ⟨fc, sa, hAlloc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hfc, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  have hfcp : fc = contextPtr := by
    rw [hfc, hClkSp]
    rfl
  clear hfc
  subst fc
  let count := UInt64.ofNat (b.specs.length - 7)
  let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
  iterate 5 svm_peel h
  obtain ⟨ignored, fresh, hFresh, h⟩ := (bind_ok_iff ..).mp h
  have ⟨ff, hfresh⟩ := all_fresh (f := b.dataPtr 1) (ctx := contextPtr) (i := 0)
    (cur := c.slot) (s := contextState clk b.progIdPtr start count)
    (show SpanValid (b.dataPtr 1) portfolioLayout.totalSize from aFull.span)
    (contextWords clk b.progIdPtr start count) (by decide) (by decide)
    (show 320 ≤ contextPtr.toNat by decide)
    (show contextPtr.toNat ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hFresh
  have setupFrame := clock_context_frame rfl hClk b.progIdPtr start count
  have prep : MemStackOr b.sPre fresh (b.inDirtyDataSlots []) :=
    fun x hx => ((setupFrame.trans ff).above x (Nat.le_of_not_gt fun hs => hx (Or.inl hs))).trans
      (congrFun (b.sPreCpi_mem _) x)
  have hLo := ff.stack.1
  have room : StackRoom fresh 449 :=
    ⟨Nat.le_trans (show 449 ≤ contextPtr.toNat - 320 by decide) hLo,
      Nat.le_trans ff.stack.2 (show contextPtr.toNat ≤ STACK_MEM_HI.toNat by decide)⟩
  have hCaller0 : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid :=
    (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
  have hCallerF : fresh.callerProgramId = pubkeyToBytes pid := ff.caller.trans (setupFrame.caller.trans hCaller0)
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  let amount := byteArrayReadU64 ix 1
  have signer : VaultSigner pid fresh := ⟨ff.cpi.trans hClkCpi ▸ hPol, hCallerF, room⟩
  have hsz := hPre.stSize
  have preP := empty_frame_read (svm_codec PortfolioHeader) prep a.span
  have preD := empty_frame_read (svm_codec Dex) prep d.span
  dsimp only [Fin.val_zero, Fin.val_one] at preP preD
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff (b.dataPtr 1)) h
  obtain ⟨hsub, subNat, h⟩ := HandlerStepAuto.step_sub h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalLockedMm_ok_iff (b.dataPtr 1)) h
  obtain ⟨_, addNat, h⟩ := HandlerStepAuto.step_add h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalIm_ok_iff (b.dataPtr 1)) h
  obtain ⟨hreq, h⟩ := SvmPeel.bind_require_ok h
  have hcap := UInt64.le_iff_toNat_le.mpr hsub
  rw [preP] at hcap
  have hmargin := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hreq)
  rw [addNat, subNat, preP] at hmargin
  obtain ⟨ignored, sp, hset, h⟩ := (bind_ok_iff ..).mp h
  have hpRun := PortfolioHeader.read_after_set_capital _ _ _ sp a.span hset
  have signer : VaultSigner pid sp := (storeU64_ok_iff ..).mp hset ▸ signer
  have fp := field_frame a (nd 1) (by decide) hpRun.2
  obtain ⟨_, _, ca, leD, fd, _, write, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_totalCapital (b.dataPtr 0) _ _ v _ t d.span)
  have signer := signer.sub write
  obtain ⟨_, _, va, leV, fv, _, write, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  have signer := signer.sub write
  svm_peel_body h
  have fdv := fd.trans_same fv
  have mid := writes_join fp fdv
  have fw := writes_join prep mid
  obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
    auth.tokenProgram fw (by decide) (by decide) signer h
  have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
  have postP := xfer_keeps_state (svm_codec PortfolioHeader) nd eff a (by decide) (by decide)
  have midD := d.keep (svm_codec Dex) (nd 0) fp
  have midP := a.keep (svm_codec PortfolioHeader) (nd 1) fdv
  dsimp only [Fin.val_zero, Fin.val_one] at midD midP postD postP
  have hpPost := hpRun.1
  simp only [Fin.val_one] at hpPost
  have frameAll := eff.withdraw fw (by simp [or_comm])
  have hpda' := pda_from_dex_key (nd 0) fw hpda
  have dp0 := hPre.dexRead
  have hleV' : amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat := by
    simpa only [dp0, ca, midD, preD] using leV
  refine ⟨b, auth, hpos, hcap, hpda', hleV', hPre, ?_, ?_, ?_, ?_, hmargin, ?_⟩
  · refine finalizeGen (svm_codec PortfolioHeader) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
    · rw [postD, va, ca, midD, preD]
    · change PortfolioHeader.read post (b.dataPtr 1) = _
      rw [postP, midP, hpPost, preP]
    · intro hCon
      rw [ca, midD, preD] at leV
      rw [midD, preD] at leD
      unfold Conserves at hCon ⊢
      dsimp only
      rw [u64_sub_toNat_noWrap leD, u64_sub_toNat_noWrap leV]
      dsimp only
      omega
  · have fit := Nat.le_of_eq hsz.symm
    apply commit_legs (core_readback b nd frameAll.writes (by decide) (by decide) a.writable) fit
    intro j hj
    have head := legLens.readElem_eq_of_hdr_structWrites aFull.span hj
      (by simp only [List.mem_singleton, forall_eq]
          exact Nat.le_of_lt (by decide)) hpRun.2
    have dexOnly := legs_of_clean (nd 1) fit fdv (by decide) j hj
    exact (legs_of_transfer nd fit eff (by decide) (by decide) j hj).trans
      (dexOnly.trans (head.trans (legs_of_clean (nd 1) fit prep (by decide) j hj)))
  · exact key_of_pre_field PortfolioHeader.dex (nd 0) (readCpi PortfolioHeader.read b _) hLink
  · exact key_of_pre_field PortfolioHeader.owner (nd 2) (readCpi PortfolioHeader.read b _) hOwner
  · apply hfresh.of_agree
    · exact fun j hj => (leg_kept aFull.span (UInt64.lt_iff_toNat_lt.mp hj) (Nat.le_refl _) setupFrame).trans
        (readCpi Leg.read b (legPtrAt (b.dataPtr 1) j))
    · exact fun x hx => (setupFrame.above x (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx)).trans
        (congrFun (b.sPreCpi_mem _) x)
/-- Op 7 checks all open legs with the entire parsed trailing account list before debiting capital. -/
theorem handleWithdrawCollateral_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ 0 < amount ∧ amount ≤ p.capital ∧
      p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧ (StandardTransfer b 5 3 4 →
        VaultPost (svm_codec PortfolioHeader) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
          (fun p => {p with capital := p.capital - amount}) post) := by
  obtain ⟨b, auth, pos, funded, _, _, _, facts, _, link, owner, margin, fresh⟩ :=
    handleWithdrawCollateral_complete hB hPol h
  exact ⟨b, auth, link, owner, pos, funded, margin, fresh, fun _ => facts.2⟩
end Percolator.Verify.TypedVaultSpecs
