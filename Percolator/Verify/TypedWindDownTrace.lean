import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedWindDownAndLiveness
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.SymExec
namespace Percolator.Verify.TypedWindDownTrace
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness
open LeanSVM.Input
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.StructFrameAuto
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.TypedAccounts
private theorem readbackAbove {s t : SvmState} {lo : UInt64} (h : ∀ x, lo.toNat ≤ x.toNat → t.mem x = s.mem x) :
    MemBelowBoundOr lo.toNat s t (fun _ => False) :=
  fun x hx => h x (Nat.le_of_not_gt (not_or.mp hx).1)
theorem op7_readU64_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 8 ≤ 2 ^ 64) : s2.readU64 p = s1.readU64 p :=
  (readbackAbove hEq).readU64_eq_of_disj hpLo hpNW (fun _ _ h => h)
theorem op7_readPubkey_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s2 p = readPubkey s1 p :=
  (readbackAbove hEq).readPubkey_eq_of_disj hpLo hpNW (fun _ _ h => h)
/-! SPL Token v1 PDA-signed transfer liveness. -/
private theorem offsetNat (base off : UInt64) (n : Nat) (val : off.toNat = n)
    (fit : base.toNat + n < 2 ^ 64) : (base + off).toNat = base.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), val]
private def pda3Buffer {α : Type} (src mint dst auth : AccountView) (tag : UInt32)
    (key : Ptr) (bump : UInt8) (k : Ptr → Ptr → SolanaM α) : SolanaM α := do
  let p ← stackAlloc 104
  storeU64 p 0 src
  storeU64 p 8 mint
  storeU64 p 16 dst
  storeU64 p 24 auth
  let _ ← CPI.writePdaSigner3 (p + 32) tag key bump
  k p (p + 88)
/-- The 104-byte `accs4` + PDA-3 signer-seed stack buffer of `CPI.tokenTransferCheckedSigned`. -/
private theorem pda3Buffer_spec (s : SvmState) (src mint dst auth : AccountView) (tag : UInt32) (key : Ptr)
    (bump : UInt8) (hSpLo : 104 ≤ s.stackSp.toNat) :
    let b := s.stackSp - 104
    ∃ t : SvmState, (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (u : SvmState),
        k b (b + 88) t = .ok r u → pda3Buffer src mint dst auth tag key bump k s = .ok r u) ∧
      t.stackSp = b ∧ t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
      t.txDataAllocated = s.txDataAllocated ∧ t.readU64 (b + 0) = src ∧ t.readU64 (b + 8) = mint ∧
      t.readU64 (b + 16) = dst ∧ t.readU64 (b + 24) = auth ∧ t.readU32 (b + 32) = tag ∧ t.readU8 (b + 36) = bump ∧
      t.readU64 (b + 40) = b + 32 ∧ t.readU64 (b + 48) = 4 ∧ t.readU64 (b + 56) = key ∧ t.readU64 (b + 64) = 32 ∧
      t.readU64 (b + 72) = b + 36 ∧ t.readU64 (b + 80) = 1 ∧ t.readU64 (b + 88) = b + 40 ∧ t.readU64 (b + 96) = 3 ∧
      SymExec.MemBelowSpOr s t (fun _ => False) := by
  intro b
  obtain ⟨t, run⟩ : ∃ t, pda3Buffer src mint dst auth tag key bump (fun _ _ => pure ()) s = .ok () t := ⟨_, rfl⟩
  have extend {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (u : SvmState) (hk : k b (b + 88) t = .ok r u) :
      pda3Buffer src mint dst auth tag key bump k s = .ok r u := by
    unfold pda3Buffer CPI.writePdaSigner3 at run ⊢
    cases run
    exact hk
  obtain ⟨sp, cpi, cid, alloc⟩ : t.stackSp = b ∧ t.cpiHandler = s.cpiHandler ∧
      t.callerProgramId = s.callerProgramId ∧ t.txDataAllocated = s.txDataAllocated := by
    unfold pda3Buffer CPI.writePdaSigner3 at run
    cases run
    exact ⟨rfl, rfl, rfl, rfl⟩
  unfold pda3Buffer CPI.writePdaSigner3 at run
  have hSpLt := s.stackSp.toNat_lt
  svm_symexec run
  have baseEq : b = p := hp.symm
  have allocMem : s₁.mem = s.mem := by
    rw [hs₁]
    rfl
  simp only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] at *
  refine ⟨t, extend, sp, cpi, cid, alloc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [baseEq]
    svm_frame_close
private theorem writeInfosBelowStack (accounts : List AccountView) (p : Ptr) (s0 s t : SvmState)
    (fit : p.toNat + 56 * accounts.length ≤ STACK_MEM_HI.toNat)
    (above : ∀ a ∈ accounts, STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64)
    (same : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s0.mem x) (run : writeInfosList p accounts s = .ok () t) :
    t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧ t.txDataAllocated = s.txDataAllocated ∧
      decodeCpiInfos t.mem p accounts.length = expectedCpiInfosList s0 p accounts ∧
      memEqOutside t.mem s.mem (inSpanNat p (56 * accounts.length)) := by
  induction accounts generalizing p s t with
  | nil =>
    cases (show SvmStep.ok () s = .ok () t from run)
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨_, u, headRun, tailRun⟩ := (bind_ok_iff ..).mp run
    simp only [List.length_cons, Nat.mul_succ] at fit ⊢
    have limit := STACK_MEM_HI.toNat_lt
    have next : (p + 56).toNat = p.toNat + 56 := offsetNat _ _ 56 rfl (by omega)
    obtain ⟨_, hc, hp, ha, k, l, len, d, o, sg, wr, frame⟩ := writeAccountInfo_ok_spec p a s u (by omega) headRun
    change memEqOutside u.mem s.mem _ at frame
    have ⟨lo, hi⟩ := above a (by simp)
    have hu (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = s0.mem x :=
      (frame x fun h => by
        have := h.2
        omega).trans (same x hx)
    obtain ⟨tc, tp, ta, decoded, tailFrame⟩ := ih (p + 56) u t (by omega)
      (fun b hb => above b (List.mem_cons_of_mem _ hb)) hu tailRun
    have h80 := offsetNat a ABI.accDataLenOffset 80 rfl (by omega)
    have h1 := offsetNat a ABI.accIsSignerOffset 1 rfl (by omega)
    have h2 := offsetNat a ABI.accIsWritableOffset 2 rfl (by omega)
    refine ⟨tc.trans hc, tp.trans hp, ta.trans ha, ?_, by svm_frame_close⟩
    have rd (off : UInt64) (hfit : off.toNat + 8 ≤ 56) : memReadU64 t.mem (p + off) = u.readU64 (p + off) :=
      (show t.readU64 (p + off) = u.readU64 (p + off) by svm_frame_close)
    have byte (off : UInt64) (hfit : off.toNat < 56) : t.mem (p + off) = u.mem (p + off) :=
      (show t.readU8 (p + off) = u.readU8 (p + off) by svm_frame_close)
    have firstWord := rd 0 (by decide)
    rw [u64_add_0] at firstWord
    rw [decodeCpiInfos, expectedCpiInfosList, decoded]
    simp only [expectedCpiInfo, firstWord, rd 8 (by decide), rd 16 (by decide), rd 24 (by decide), rd 32 (by decide),
      byte 48 (by decide), byte 49 (by decide), k, l, len, d, o, sg, wr,
      op7_readU64_of_eqHi (p := a + ABI.accDataLenOffset) same (by omega) (by omega),
      same (a + ABI.accIsSignerOffset) (by omega), same (a + ABI.accIsWritableOffset) (by omega)]
private def tcBuffer {α : Type} (tokProg src mint dst auth : AccountView) (amount : UInt64) (dec : UInt8)
    (k : Ptr → Ptr → SolanaM α) : SolanaM α := do
  let buf ← stackAlloc 344
  storeU8 (buf + 328) 0 12
  storeU64 (buf + 328) 1 amount
  storeU8 (buf + 328) 9 dec
  writeMetasList (buf + 40) [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
  writeInfosList (buf + 104) [src, mint, dst, auth]
  CPI.writeInstruction buf tokProg.keyPtr (buf + 40) 4 (buf + 328) 10
  k buf (buf + 104)
/-- The 344-byte `TransferChecked` CPI stack frame, decoded. -/
private theorem tcBuffer_spec (st s0 : SvmState) (tokProg src mint dst auth : AccountView) (amount : UInt64)
    (dec : UInt8) (sg sl : UInt64) (lo : 344 ≤ st.stackSp.toNat) (hi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (accs : ∀ a ∈ [src, mint, dst, auth], STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64)
    (same : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s0.mem x) :
    let buf := st.stackSp - 344
    ∃ t : SvmState, (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (u : SvmState),
        k buf (buf + 104) t = .ok r u → tcBuffer tokProg src mint dst auth amount dec k st = .ok r u) ∧
      t.cpiHandler = st.cpiHandler ∧ t.callerProgramId = st.callerProgramId ∧
      t.txDataAllocated = st.txDataAllocated ∧
      decodeCpiInvocation t.mem buf (buf + 104) 4 sg sl t.callerProgramId t.txDataAllocated =
        ⟨AccountView.keyPtr tokProg, buf + 40, 4, buf + 328, 10,
          expectedCpiInfosList s0 (buf + 104) [src, mint, dst, auth], sg, sl, t.callerProgramId, t.txDataAllocated⟩ ∧
      decodeCpiMetas t.mem (buf + 40) 4 = expectedCpiMetasList [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)] ∧
      t.mem (buf + 328) = 12 ∧ memReadU64 t.mem (buf + 328 + 1) = amount ∧ t.mem (buf + 328 + 9) = dec ∧
      memEqOutside t.mem st.mem (inSpanNat buf 344) := by
  intro buf
  have hS : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hb : buf.toNat = st.stackSp.toNat - 344 := u64_sub_toNat_noWrap lo
  have m40 := offsetNat buf 40 40 rfl (by omega)
  have i104 := offsetNat buf 104 104 rfl (by omega)
  obtain ⟨sb, hb0⟩ : ∃ u, u = ({ st with stackSp := buf } : SvmState) := ⟨_, rfl⟩
  obtain ⟨s1, h1⟩ : ∃ u, u = sb.writeU8 (buf + 328 + 0) 12 := ⟨_, rfl⟩
  obtain ⟨s2, h2⟩ : ∃ u, u = s1.writeU64 (buf + 328 + 1) amount := ⟨_, rfl⟩
  obtain ⟨sd, h3⟩ : ∃ u, u = s2.writeU8 (buf + 328 + 9) dec := ⟨_, rfl⟩
  have dMeta : sd.cpiHandler = st.cpiHandler ∧ sd.callerProgramId = st.callerProgramId ∧
      sd.txDataAllocated = st.txDataAllocated := by
    subst h3 h2 h1 hb0
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨sm, ms⟩ : ∃ sm, writeMetasList (buf + 40) [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)] sd =
    .ok () sm := ⟨_, rfl⟩
  obtain ⟨_, mc, mi, ma, _, metaRead, metaOut⟩ := writeMetasList_ok_spec _ _ sd sm (by
    simp only [List.length_cons, List.length_nil]
    omega) ms
  change memEqOutside sm.mem sd.mem _ at metaOut
  simp only [List.length_cons, List.length_nil] at metaRead metaOut
  have fr : MemStackOr st sm (fun _ => False) := by svm_frame_close
  obtain ⟨si, is⟩ : ∃ si, writeInfosList (buf + 104) [src, mint, dst, auth] sm = .ok () si := ⟨_, rfl⟩
  obtain ⟨ic, ii, ia, infoRead, infoOut⟩ := writeInfosBelowStack _ _ s0 sm si (by
    simp only [List.length_cons, List.length_nil]
    omega) accs (fun x hx => (fr x fun h => Or.elim h (by omega) id).trans (same x hx)) is
  obtain ⟨t, instr⟩ : ∃ t, CPI.writeInstruction buf tokProg.keyPtr (buf + 40) 4 (buf + 328) 10 si = .ok () t :=
    ⟨_, rfl⟩
  obtain ⟨_, tc, ti, ta, pk, mp, nm, dp, dl, iOut⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) instr
  change memEqOutside t.mem si.mem _ at iOut
  simp only [List.length_cons, List.length_nil] at infoOut
  refine ⟨t, fun k r u hk => ?_, tc.trans (ic.trans (mc.trans dMeta.1)), ti.trans (ii.trans (mi.trans dMeta.2.1)),
    ta.trans (ia.trans (ma.trans dMeta.2.2)), ?_, ?_, ?_, (show t.readU64 (buf + 328 + 1) = amount by svm_frame_close),
    (show t.readU8 (buf + 328 + 9) = dec by svm_frame_close), by svm_frame_close⟩
  · subst h3 h2 h1 hb0
    exact bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl (bind_step ms (bind_step is
      (bind_step instr hk))))))
  · have infos : decodeCpiInfos t.mem (buf + 104) 4 = expectedCpiInfosList s0 (buf + 104) [src, mint, dst, auth] :=
      (decodeCpiInfos_congr _ 4 (by omega) fun x hx => (show AccMemUnchanged si t (buf + 104) 224 by
        svm_frame_close).symm x hx).trans infoRead
    simp only [decodeCpiInvocation, memReadU64_eq_readU64, pk, mp, nm, dp, dl, show (4 : UInt64).toNat = 4 from rfl,
      infos]
  · exact (decodeCpiMetas_congr _ 4 (by omega) fun x hx => (show AccMemUnchanged sm t (buf + 40) 64 by
      svm_frame_close).symm x hx).trans metaRead
  · rw [← u64_add_0 (buf + 328)]
    exact (show t.readU8 (buf + 328 + 0) = 12 by svm_frame_close)
/-- `cpiSignedBySeeds` for the PDA-3 signer-seed buffer at `b + 32`. -/
private theorem pda3_signed {sPre t : SvmState} {B b keyD keyV : Ptr} {tag : UInt32} {bump : UInt8}
    {cid : List UInt8} {kd kv : Pubkey} (lo : 64 ≤ b.toNat) (hi : b.toNat + 104 ≤ STACK_MEM_HI.toNat)
    (fr : memEqOutside sPre.mem t.mem (inSpanNat B 344)) (hB : B.toNat + 344 ≤ b.toNat)
    (tagH : t.readU32 (b + 32) = tag) (bumpH : t.readU8 (b + 36) = bump) (s40 : t.readU64 (b + 40) = b + 32)
    (s48 : t.readU64 (b + 48) = 4) (s56 : t.readU64 (b + 56) = keyD) (s64 : t.readU64 (b + 64) = 32)
    (s72 : t.readU64 (b + 72) = b + 36) (s80 : t.readU64 (b + 80) = 1) (s88 : t.readU64 (b + 88) = b + 40)
    (s96 : t.readU64 (b + 96) = 3)
    (hkd : keyD ≠ 0) (kdR : memReadBytes sPre.mem keyD 32 = pubkeyToBytes kd)
    (kvR : memReadBytes sPre.mem keyV 32 = pubkeyToBytes kv) (hcid : cid.length = 32)
    (hPda : pdaDerive (pda3SeedsBytes tag kd bump) cid = pubkeyToBytes kv) (hOff : ConcreteIsOffCurvePda kv) :
    cpiSignedBySeeds sPre.mem cid keyV (b + 88) 1 = true := by
  have hS : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have rd (c : UInt64) (hc : c.toNat + 8 ≤ 104) : memReadU64 sPre.mem (b + c) = t.readU64 (b + c) := by
    have := offsetNat b c c.toNat rfl (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => fr x fun h => by
      unfold inSpan at hx
      unfold inSpanNat at h
      have : (8 : UInt64).toNat = 8 := rfl
      omega
  have ne (c : UInt64) (hc : c.toNat ≤ 96) : (b + c == 0) = false := beq_false_of_ne fun h => by
    have := offsetNat b c c.toNat rfl (by omega)
    rw [h] at this
    exact absurd this (by
      change ¬ 0 = _
      omega)
  have tag' : memReadBytes sPre.mem (b + 32) 4 = u32ToLeBytes tag := by
    rw [memReadBytes_4_eq_u32ToLeBytes, ← tagH]
    exact congrArg u32ToLeBytes (show sPre.readU32 (b + 32) = t.readU32 (b + 32) by svm_frame_close)
  have bump' : memReadBytes sPre.mem (b + 36) 1 = [bump] := by
    simp only [memReadBytes, ← bumpH, show sPre.mem (b + 36) = t.mem (b + 36) from
      (show sPre.readU8 (b + 36) = t.readU8 (b + 36) by svm_frame_close)]
    rfl
  unfold cpiSignedBySeeds
  simp only [show ((1 : UInt64) == 0 || (1 : UInt64) > MAX_CPI_SIGNERS) = false by decide, Bool.false_or, ne 88 (by
    decide), Bool.false_eq_true, ↓reduceIte, show (1 : UInt64).toNat = 0 + 1 from rfl]
  unfold cpiSignedBySeedsLoop
  simp only [show decide ((3 : UInt64) > MAX_PDA_SEEDS) = false by decide, bne_self_eq_false, Bool.or_self,
    show (3 : UInt64).toNat = 3 from rfl, decodeSignerSeedGroup, u64_add_assoc, Bool.and_false,
    show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show (4 : UInt64).toNat = 4 from rfl,
    show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show (32 : UInt64).toNat = 32 from rfl,
    show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show (1 : UInt64).toNat = 1 from rfl,
    List.append_nil, Bool.false_eq_true, ↓reduceIte, UInt64.reduceAdd, rd 88 (by decide),
    rd 96 (by decide), s88, s96, rd 40 (by decide), rd 48 (by decide), rd 56 (by decide), rd 64 (by decide),
    rd 72 (by decide), rd 80 (by decide), s40, s48, s56, s64, s72, s80, ne 40 (by decide),
    ne 32 (by decide), ne 36 (by decide), beq_false_of_ne hkd, hcid, tag', bump', kdR, kvR]
  rw [show u32ToLeBytes tag ++ (pubkeyToBytes kd ++ [bump]) = pda3SeedsBytes tag kd bump from
    (List.append_assoc ..).symm, ← pdaDerive, hPda]
  simp [(concreteIsOffCurvePda_iff_isOffCurveBytes kv).mp hOff]
private def cpiExecBody (tokProg : AccountView) (accs : Ptr) (amount : UInt64) (dec : UInt8) (sg : Ptr) :
    SolanaM Unit := do
  let source ← loadU64 accs 0
  let mint ← loadU64 accs 8
  let dest ← loadU64 accs 16
  let auth ← loadU64 accs 24
  tcBuffer tokProg source mint dest auth amount dec fun buf infos => do
    let rc ← sysInvokeSignedC buf infos 4 sg (if sg == 0 then 0 else 1)
    SolanaM.require (rc == 0) rc
open Lean Elab Tactic in
local elab "unfoldTransferChecked" : tactic => do
  let name := mkPrivateNameCore `LeanSVM.CPI `LeanSVM.CPI.cpiExecTransferChecked
  evalTactic (← `(tactic| unfold $(mkIdent name):ident))
private theorem tokenTransferCheckedSigned_eq (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tag : UInt32) (key : Ptr) (bump : UInt8) : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tag key
      bump = pda3Buffer src mint dst pda tag key bump (fun sbuf sg => cpiExecBody tokProg sbuf amt dec sg) := by
  unfold CPI.tokenTransferCheckedSigned
  unfoldTransferChecked
  simp only [pda3Buffer, CPI.writePdaSigner3, cpiExecBody, tcBuffer, writeMetasList, writeInfosList, bind_assoc,
    pure_bind, u64_add_assoc, UInt64.reduceAdd]
private theorem decodedDataLen (mem : UInt64 → UInt8) (p : Ptr) (n : Nat)
    {info : CpiAccountInfo} (member : info ∈ decodeCpiInfos mem p n) :
    memReadU64 mem (info.infoPtr + 16) = info.dataLen := by
  induction n generalizing p with
  | zero => cases member
  | succ n ih =>
    rw [decodeCpiInfos, List.mem_cons] at member
    exact member.elim (fun h => h ▸ rfl) (ih (p + 56))
private theorem cpiNoGrowth (mem next : UInt64 → UInt8) (inv : CpiInvocation) (infos : List CpiAccountInfo)
    (sizes : ∀ info ∈ infos, memReadU64 next (info.infoPtr + 16) = info.dataLen) :
    cpiTotalDataIncrease mem next inv infos = 0 := by
  induction infos with
  | nil => rfl
  | cons info rest ih =>
    simp [cpiTotalDataIncrease, sizes info List.mem_cons_self, ih (fun i hi => sizes i (List.mem_cons_of_mem _ hi)),
      UInt64.lt_irrefl]
/-- Account-window reads of `t` agreeing with a reference `s0` on the five transfer accounts. -/
private theorem acctReads {t s0 : SvmState} {vaultPda mint destTok tokProg dex : AccountView}
    (aV : AccMemUnchanged s0 t vaultPda 253) (aM : AccMemUnchanged s0 t mint 170)
    (aD : AccMemUnchanged s0 t destTok 253) (aT : AccMemUnchanged s0 t tokProg 88) (aX : AccMemUnchanged s0 t dex 88)
    (hDexNW : dex.toNat + 88 < 2 ^ 64) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64) :
    accKey t vaultPda = accKey s0 vaultPda ∧ accKey t mint = accKey s0 mint ∧ accKey t destTok = accKey s0 destTok ∧
      accKey t tokProg = accKey s0 tokProg ∧ accKey t dex = accKey s0 dex ∧
      accOwner t vaultPda = accOwner s0 vaultPda ∧ accOwner t mint = accOwner s0 mint ∧
      accOwner t destTok = accOwner s0 destTok ∧ t.mem (mint.dataPtr + 45) = s0.mem (mint.dataPtr + 45) ∧
      t.mem (mint.dataPtr + 44) = s0.mem (mint.dataPtr + 44) ∧
      t.mem (vaultPda.dataPtr + 108) = s0.mem (vaultPda.dataPtr + 108) ∧
      t.mem (destTok.dataPtr + 108) = s0.mem (destTok.dataPtr + 108) ∧
      readPubkey t vaultPda.dataPtr = readPubkey s0 vaultPda.dataPtr ∧
      readPubkey t destTok.dataPtr = readPubkey s0 destTok.dataPtr ∧
      readPubkey t (vaultPda.dataPtr + 32) = readPubkey s0 (vaultPda.dataPtr + 32) ∧
      t.readU32 (vaultPda.dataPtr + 109) = s0.readU32 (vaultPda.dataPtr + 109) ∧
      t.readU32 (destTok.dataPtr + 109) = s0.readU32 (destTok.dataPtr + 109) ∧
      splBalance t vaultPda = splBalance s0 vaultPda ∧ splBalance t destTok = splBalance s0 destTok ∧
      t.mem (vaultPda + ABI.accIsWritableOffset) = s0.mem (vaultPda + ABI.accIsWritableOffset) ∧
      t.mem (destTok + ABI.accIsWritableOffset) = s0.mem (destTok + ABI.accIsWritableOffset) ∧
      t.readU64 (vaultPda + ABI.accDataLenOffset) = s0.readU64 (vaultPda + ABI.accDataLenOffset) ∧
      t.readU64 (mint + ABI.accDataLenOffset) = s0.readU64 (mint + ABI.accDataLenOffset) ∧
      t.readU64 (destTok + ABI.accDataLenOffset) = s0.readU64 (destTok + ABI.accDataLenOffset) := by
  have agree {a sz p w : UInt64} (A : AccMemUnchanged s0 t a sz) (lo : a.toNat ≤ p.toNat)
      (hi : p.toNat + w.toNat ≤ a.toNat + sz.toNat) : memEqRange t.mem s0.mem p w :=
    fun x hx => (A x ⟨by
      unfold inSpan at hx
      omega, by
      unfold inSpan at hx
      omega⟩).symm
  have c : (253 : UInt64).toNat = 253 ∧ (170 : UInt64).toNat = 170 ∧ (88 : UInt64).toNat = 88 ∧
    (32 : UInt64).toNat = 32 ∧ (8 : UInt64).toNat = 8 ∧ (4 : UInt64).toNat = 4 ∧ (1 : UInt64).toNat = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have vD := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
  have mD := dataPtr_toNat_of_lt (a := mint) (by omega)
  have dD := dataPtr_toNat_of_lt (a := destTok) (by omega)
  have v32 := offsetNat vaultPda.dataPtr 32 32 rfl (by omega)
  have v64 := offsetNat vaultPda.dataPtr SPL_TOKEN_AMOUNT_OFF 64 rfl (by omega)
  have v108 := offsetNat vaultPda.dataPtr 108 108 rfl (by omega)
  have v109 := offsetNat vaultPda.dataPtr 109 109 rfl (by omega)
  have m44 := offsetNat mint.dataPtr 44 44 rfl (by omega)
  have m45 := offsetNat mint.dataPtr 45 45 rfl (by omega)
  have d64 := offsetNat destTok.dataPtr SPL_TOKEN_AMOUNT_OFF 64 rfl (by omega)
  have d108 := offsetNat destTok.dataPtr 108 108 rfl (by omega)
  have d109 := offsetNat destTok.dataPtr 109 109 rfl (by omega)
  have vW := offsetNat vaultPda ABI.accIsWritableOffset 2 rfl (by omega)
  have dW := offsetNat destTok ABI.accIsWritableOffset 2 rfl (by omega)
  have vL := offsetNat vaultPda ABI.accDataLenOffset 80 rfl (by omega)
  have mL := offsetNat mint ABI.accDataLenOffset 80 rfl (by omega)
  have dL := offsetNat destTok ABI.accDataLenOffset 80 rfl (by omega)
  have := keyPtr_toNat_of_lt (a := vaultPda) (by omega)
  have := keyPtr_toNat_of_lt (a := mint) (by omega)
  have := keyPtr_toNat_of_lt (a := destTok) (by omega)
  have := keyPtr_toNat_of_lt (a := tokProg) (by omega)
  have := keyPtr_toNat_of_lt (a := dex) (by omega)
  have := ownerPtr_toNat_of_lt (a := vaultPda) (by omega)
  have := ownerPtr_toNat_of_lt (a := mint) (by omega)
  have := ownerPtr_toNat_of_lt (a := destTok) (by omega)
  exact ⟨readPubkey_eq_of_memEqRange (by omega) (agree aV (by omega) (by omega)),
    readPubkey_eq_of_memEqRange (by omega) (agree aM (by omega) (by omega)),
    readPubkey_eq_of_memEqRange (by omega) (agree aD (by omega) (by omega)),
    readPubkey_eq_of_memEqRange (by omega) (agree aT (by omega) (by omega)),
    readPubkey_eq_of_memEqRange (by omega) (agree aX (by omega) (by omega)),
    readPubkey_eq_of_memEqRange (by omega) (agree aV (by omega) (by omega)),
    readPubkey_eq_of_memEqRange (by omega) (agree aM (by omega) (by omega)),
    readPubkey_eq_of_memEqRange (by omega) (agree aD (by omega) (by omega)),
    readU8_eq_of_memEqRange (agree (w := 1) aM (by omega) (by omega)),
    readU8_eq_of_memEqRange (agree (w := 1) aM (by omega) (by omega)),
    readU8_eq_of_memEqRange (agree (w := 1) aV (by omega) (by omega)),
    readU8_eq_of_memEqRange (agree (w := 1) aD (by omega) (by omega)),
    readPubkey_eq_of_memEqRange (by omega) (agree aV (by omega) (by omega)),
    readPubkey_eq_of_memEqRange (by omega) (agree aD (by omega) (by omega)),
    readPubkey_eq_of_memEqRange (by omega) (agree aV (by omega) (by omega)),
    readU32_eq_of_memEqRange (by omega) (agree aV (by omega) (by omega)),
    readU32_eq_of_memEqRange (by omega) (agree aD (by omega) (by omega)),
    readU64_eq_of_memEqRange (by omega) (agree aV (by omega) (by omega)),
    readU64_eq_of_memEqRange (by omega) (agree aD (by omega) (by omega)),
    readU8_eq_of_memEqRange (agree (w := 1) aV (by omega) (by omega)),
    readU8_eq_of_memEqRange (agree (w := 1) aD (by omega) (by omega)),
    readU64_eq_of_memEqRange (by omega) (agree aV (by omega) (by omega)),
    readU64_eq_of_memEqRange (by omega) (agree aM (by omega) (by omega)),
    readU64_eq_of_memEqRange (by omega) (agree aD (by omega) (by omega))⟩
/-- **Constructive SPL Token v1 PDA-Signed `TransferChecked` Liveness (`tokenTransferCheckedSigned_succeeds`)**:
    Directly executes compiled `LeanSVM.CPI.tokenTransferCheckedSigned` under `defaultCpiHandler`
    via `LeanSVM.Verify.defaultCpiHandler_splTransferChecked_succeeds` (ZERO assumed `SplTokenV1LivenessLaw`!). -/
theorem tokenTransferCheckedSigned_succeeds_agave {tokProg vaultPda mint destTok dex : AccountView} {amount : UInt64}
    {dec bump : UInt8} {tagU32 : UInt32} {s : SvmState} (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 < 2 ^ 64)
    (hTokHi : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hVaultW : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0) (hDestW : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0)
    (hTokId : accKey s tokProg = splTokenProgId) (hVaultOwn : accOwner s vaultPda = splTokenProgId)
    (hMintOwn : accOwner s mint = splTokenProgId) (hDestOwn : accOwner s destTok = splTokenProgId)
    (hVaultSz : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165)
    (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165) (hMintInit : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec : s.mem (AccountView.dataPtr mint + 44) = dec) (hVaultSt : s.mem (AccountView.dataPtr vaultPda + 108) = 1)
    (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint)
    (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0)
    (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultAuth : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hKeyNe : accKey s vaultPda ≠ accKey s destTok) (hMintNeDest : accKey s mint ≠ accKey s destTok)
    (hDisjBal : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hBal : amount.toNat ≤ (splBalance s vaultPda).toNat) (hNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda : pdaDerive (pda3SeedsBytes tagU32 (accKey s dex) bump) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s', CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec tagU32
        (AccountView.keyPtr dex) bump s = .ok () s' ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧ splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hS : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have c104 : (104 : UInt64).toNat = 104 := rfl
  have c344 : (344 : UInt64).toNat = 344 := rfl
  obtain ⟨stS, runS, spS, cpiS, cidS, alS, a0, a8, a16, a24, tagS, bumpS, s40, s48, s56, s64, s72, s80, s88, s96,
    frS⟩ := pda3Buffer_spec s vaultPda mint destTok vaultPda tagU32 (AccountView.keyPtr dex) bump (by omega)
  have hSb : (s.stackSp - 104).toNat = s.stackSp.toNat - 104 := u64_sub_toNat_noWrap (by omega)
  have hSt : stS.stackSp.toNat = s.stackSp.toNat - 104 := by rw [spS, hSb]
  have aS (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : stS.mem x = s.mem x := frS x fun h => h.elim (by omega) id
  obtain ⟨sPre, runB, cpiB, cidB, alB, invEq, metasEq, d0, d1, d9, frB⟩ :=
    tcBuffer_spec stS s tokProg vaultPda mint destTok vaultPda amount dec (s.stackSp - 104 + 88) 1 (by omega)
      (by omega) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro a (rfl | rfl | rfl | rfl) <;> exact ⟨by assumption, by omega⟩) aS
  have hB : (stS.stackSp - 344).toNat = s.stackSp.toNat - 448 := by
    rw [u64_sub_toNat_noWrap (by omega), hSt]
    omega
  have pre (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sPre.mem x = s.mem x :=
    (frB x fun h => by
      unfold inSpanNat at h
      omega).trans (aS x hx)
  have up {a sz : UInt64} (lo : STACK_MEM_HI.toNat ≤ a.toNat) : AccMemUnchanged s sPre a sz := fun x hx =>
    (pre x (by
      unfold inSpan at hx
      omega)).symm
  obtain ⟨kV, kM, kD, kT, kX, oV, oM, oD, mI, mDec, vS, dS, vM, dM, vA, vN, dN, vB, dB, -⟩ :=
    acctReads (up hVaultHi) (up hMintHi) (up hDestHi) (up hTokHi) (up hDexHi) hDexNW hTokNW hVaultNW hMintNW hDestNW
  have xK := keyPtr_toNat_of_lt (a := dex) (by omega)
  have vD := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
  have dD := dataPtr_toNat_of_lt (a := destTok) (by omega)
  have v64 := offsetNat vaultPda.dataPtr 64 64 rfl (by omega)
  have d64 := offsetNat destTok.dataPtr 64 64 rfl (by omega)
  have meq {p q : UInt64} {k : Pubkey} (hp : readPubkey sPre p = k) (hq : readPubkey sPre q = k) :
      memEq32 sPre.mem p q = true := (memEq32_iff_readPubkey ..).mpr (hp.trans hq.symm)
  have c0 : (0 : UInt64).toNat = 0 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have hcpi : sPre.callerProgramId = s.callerProgramId := cidB.trans cidS
  have signed := pda3_signed (sPre := sPre) (cid := sPre.callerProgramId) (kd := accKey s dex)
    (kv := accKey s vaultPda) (by omega) (by omega) frB (by omega) tagS bumpS s40 s48 s56 s64 s72 s80 s88 s96
    (fun h => by
      rw [h] at xK
      omega) (by rw [memReadBytes_32_eq_pubkeyToBytes, ← accKey, kX])
    (by rw [memReadBytes_32_eq_pubkeyToBytes, ← accKey, kV])
    (hcpi ▸ hCallerL) (hcpi ▸ hPda) hPdaOffCurve
  generalize hBg : stS.stackSp - 344 = B at *
  have ne (c : UInt64) (hc : c.toNat ≤ 344) : B + c ≠ 0 := fun h => by
    have := offsetNat B c c.toNat rfl (by omega)
    rw [h] at this
    omega
  let inv : CpiInvocation := ⟨tokProg.keyPtr, B + 40, 4, B + 328, 10,
    expectedCpiInfosList s (B + 104) [vaultPda, mint, destTok, vaultPda], s.stackSp - 104 + 88, 1,
    sPre.callerProgramId, sPre.txDataAllocated⟩
  have mAt (i : Nat) (m : CpiAccountMeta) (h : (expectedCpiMetasList [(vaultPda, 1, 0), (mint, 0, 0),
      (destTok, 1, 0), (vaultPda, 0, 1)])[i]? = some m) :
      (decodeCpiMetas sPre.mem inv.metasPtr inv.metasLen.toNat)[i]? = some m := metasEq ▸ h
  have hW0 := cpiCalleeIsWritable_of_expected (inv := inv) (infoPtr := B + 104) (idx := 0)
    (by decide : (4 : UInt64) ≠ 0) (ne 40 (by decide)) hVaultW (mAt 0 _ rfl) (by decide)
  have hW2 := cpiCalleeIsWritable_of_expected (inv := inv) (infoPtr := B + 104 + 56 + 56) (idx := 2)
    (by decide : (4 : UInt64) ≠ 0) (ne 40 (by decide)) hDestW (mAt 2 _ rfl) (by decide)
  have hS3 := cpiCalleeIsSigner_of_expected (inv := inv) (s0 := s) (infoPtr := B + 104 + 56 + 56 + 56) (idx := 3)
    (by decide : (4 : UInt64) ≠ 0) (ne 40 (by decide)) (Or.inr signed) (mAt 3 _ rfl) (by decide)
  have tokK : readPubkey sPre inv.progKeyPtr = splTokenProgId := kT.trans hTokId
  have nVD : memEq32 sPre.mem vaultPda.keyPtr destTok.keyPtr = false :=
    Bool.eq_false_iff.mpr fun h => hKeyNe (kV.symm.trans (((memEq32_iff_readPubkey ..).mp h).trans kD))
  have nMD : memEq32 sPre.mem mint.keyPtr destTok.keyPtr = false :=
    Bool.eq_false_iff.mpr fun h => hMintNeDest (kM.symm.trans (((memEq32_iff_readPubkey ..).mp h).trans kD))
  have hCpiOk := defaultCpiHandler_splTransferChecked_succeeds sPre.mem inv (expectedCpiInfo s (B + 104) vaultPda)
    (expectedCpiInfo s (B + 104 + 56) mint) (expectedCpiInfo s (B + 104 + 56 + 56) destTok)
    (expectedCpiInfo s (B + 104 + 56 + 56 + 56) vaultPda) [] ((isSplTokenV1Inv_iff_readPubkey sPre inv).mpr tokK)
    (by decide : (10 : UInt64) ≥ 10) d0 rfl hW0.1 hW2.1 hS3.1 (meq (oV.trans hVaultOwn) tokK)
    (meq (oM.trans hMintOwn) tokK) (meq (oD.trans hDestOwn) tokK) hVaultSz hDestSz hMintSz (mI.trans hMintInit)
    (mDec.trans (hMintDec.trans d9.symm)) (vS.trans hVaultSt) (dS.trans hDestSt) (meq (vM.trans hVaultMint) kM)
    (meq (vM.trans hVaultMint) (dM.trans hDestMint)) (vN.trans hVaultNN) (dN.trans hDestNN)
    (meq (vA.trans hVaultAuth) kV) nVD hDisjBal (show (vaultPda.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 by omega)
    (show (destTok.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 by omega) (by
      change (memReadU64 sPre.mem (B + 328 + 1)).toNat ≤ (splBalance sPre vaultPda).toNat
      rw [d1, vB]
      exact hBal) (by
      change (splBalance sPre destTok).toNat + (memReadU64 sPre.mem (B + 328 + 1)).toNat < 2 ^ 64
      rw [d1, dB]
      exact hNoOv)
  have hPriv : cpiPrivilegesValid sPre.mem inv = true := by
    unfold cpiPrivilegesValid
    simp only [inv, show (decide ((1 : UInt64) > MAX_CPI_SIGNERS)) = false by decide,
      beq_false_of_ne (ne 40 (by decide)),
      show (s.stackSp - 104 + 88 == 0) = false from beq_false_of_ne (fun h => by
        have := offsetNat (s.stackSp - 104) 88 88 rfl (by omega)
        rw [h] at this
        omega), show (decide ((4 : UInt64) > 255)) = false by decide, show ((4 : UInt64) == 0) = false by decide,
      Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, show (4 : UInt64).toNat = 4 from rfl]
    rw [metasEq]
    simp only [expectedCpiMetasList, expectedCpiMeta, expectedCpiInfosList, expectedCpiInfo, List.all_cons,
      List.all_nil, List.find?_cons, memEq32_self, nVD, nMD]
    cases memEq32 sPre.mem vaultPda.keyPtr mint.keyPtr <;> simp [hVaultW, hDestW, signed]
  obtain ⟨hHand, hSrcB, hDstB⟩ := hCpiOk
  generalize hPm : memWriteU64 _ _ _ = pm at hHand hSrcB hDstB
  simp only [expectedCpiInfo] at hPm hSrcB hDstB
  have pmOut (x : UInt64) (hv : ¬ inSpan (vaultPda.dataPtr + 64) 8 x) (hd : ¬ inSpan (destTok.dataPtr + 64) 8 x) :
      pm x = sPre.mem x := by
    rw [← hPm, memWriteU64_outside _ _ x _ (by omega) hd, memWriteU64_outside _ _ x _ (by omega) hv]
  have lowB (c : UInt64) (hc : c.toNat + 8 ≤ 344) : memReadU64 pm (B + c) = memReadU64 sPre.mem (B + c) := by
    have := offsetNat B c c.toNat rfl (by omega)
    exact readU64_eq_of_memEqRange (s1 := { sPre with mem := pm }) (s2 := sPre) (by omega) fun x hx => pmOut x
      (fun h => by
        unfold inSpan at h hx
        omega) fun h => by
        unfold inSpan at h hx
        omega
  have hG : cpiTotalDataIncrease sPre.mem pm inv inv.infos = 0 := by
    apply cpiNoGrowth
    intro info hi
    rw [← decodedDataLen sPre.mem _ 4 ((congrArg CpiInvocation.infos invEq).symm ▸ hi)]
    simp only [inv, expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp only [expectedCpiInfo, u64_add_assoc, UInt64.reduceAdd] <;>
      exact lowB _ (by decide)
  have hCpiPre : sPre.cpiHandler = defaultCpiHandler := cpiB.trans (cpiS.trans hCpi)
  obtain ⟨sPost, hSys⟩ : ∃ t, sysInvokeSignedC B (B + 104) 4 (s.stackSp - 104 + 88) 1 sPre = .ok 0 t := by
    unfold sysInvokeSignedC
    rw [show decodeCpiInvocation sPre.mem B (B + 104) 4 (s.stackSp - 104 + 88) 1 sPre.callerProgramId
      sPre.txDataAllocated = inv from invEq]
    simp only [show (B == 0) = false from beq_false_of_ne (by simpa only [u64_add_0] using ne 0 (by decide)),
      beq_false_of_ne (ne 104 (by decide)), show decide ((4 : UInt64) > 255) = false by decide, Bool.and_false,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, hPriv, Bool.not_true, hCpiPre, hHand, bne_self_eq_false, hG,
      u64_add_0, UInt64.lt_irrefl, decide_false, show decide (sPre.txDataAllocated > MAX_TX_DATA_ALLOC)
        = false from decide_eq_false (UInt64.not_lt.mpr (alB.trans alS ▸ hTxAlloc))]
    exact ⟨_, rfl⟩
  obtain ⟨-, -, -, pm', hCall, -, -, -, -, hMem⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hSys
  rw [show decodeCpiInvocation sPre.mem B (B + 104) 4 (s.stackSp - 104 + 88) 1 sPre.callerProgramId
    sPre.txDataAllocated = inv from invEq] at hCall hMem
  rw [hCpiPre, hHand] at hCall
  cases hCall
  have wr (e : CpiAccountInfo) (he : e ∈ inv.infos) (hw : cpiMetaAllowsWrite sPre.mem inv e = true)
      (ho : readPubkey sPre e.ownerPtr = splTokenProgId) (h165 : e.dataLen = 165)
      (hi : e.dataPtr.toNat + 165 < 2 ^ 64) (a : UInt64) (ha : inSpan (e.dataPtr + 64) 8 a) : sPost.mem a = pm a := by
    have := offsetNat e.dataPtr 64 64 rfl (by omega)
    unfold inSpan at ha
    rw [hMem, cpiAddrWritable_of_owned_data _ _ _ e a he hw (meq ho tokK) (by
      rw [h165]
      decide) (by
      rw [h165]
      apply UInt64.lt_iff_toNat_lt.mpr
      rw [u64_sub_toNat_noWrap (by omega)]
      have : (165 : UInt64).toNat = 165 := rfl
      omega)]
    rfl
  have post (a : UInt64) : sPost.mem a = pm a := by
    by_cases hv : inSpan (vaultPda.dataPtr + 64) 8 a
    · exact wr _ List.mem_cons_self hW0.2 (oV.trans hVaultOwn) hVaultSz
        (by omega : vaultPda.dataPtr.toNat + 165 < 2 ^ 64) a hv
    by_cases hd : inSpan (destTok.dataPtr + 64) 8 a
    · exact wr _ (by simp [inv, expectedCpiInfosList]) hW2.2 (oD.trans hDestOwn) hDestSz
        (by omega : destTok.dataPtr.toNat + 165 < 2 ^ 64) a hd
    rw [hMem, pmOut a hv hd]
    exact ite_self _
  have amt : memReadU64 sPre.mem (inv.dataPtr + 1) = amount := d1
  have rdPost (p : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) : sPost.readU64 p = memReadU64 pm p :=
    readU64_eq_of_memEqRange (s2 := { sPre with mem := pm }) hp fun x _ => post x
  refine ⟨sPost, ?_, ?_, ?_, fun x hx hv hd => ?_⟩
  · rw [tokenTransferCheckedSigned_eq]
    refine runS _ () sPost ?_
    unfold cpiExecBody
    refine bind_step ((loadU64_ok_iff ..).mpr ⟨a0.symm, rfl⟩) (bind_step ((loadU64_ok_iff ..).mpr ⟨a8.symm, rfl⟩)
      (bind_step ((loadU64_ok_iff ..).mpr ⟨a16.symm, rfl⟩) (bind_step ((loadU64_ok_iff ..).mpr ⟨a24.symm, rfl⟩)
      (runB _ () sPost ?_))))
    rw [show (s.stackSp - 104 + 88 == 0) = false from beq_false_of_ne fun h => by
      have := offsetNat (s.stackSp - 104) 88 88 rfl (by omega)
      rw [h] at this
      omega]
    exact bind_step hSys ((require_ok_iff ..).mpr ⟨rfl, rfl⟩)
  · rw [splBalance, SPL_TOKEN_AMOUNT_OFF, rdPost _ (by omega), hSrcB, amt]
    exact congrArg (· - amount) vB
  · rw [splBalance, SPL_TOKEN_AMOUNT_OFF, rdPost _ (by omega), hDstB, amt]
    exact congrArg (· + amount) dB
  · rw [post, pmOut x hv hd, pre x hx]
section Op7Steps
theorem op7_ld64 {β : Type} {p o : UInt64} {f : UInt64 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU64 (p + o)) s = .ok b s') : (loadU64 p o >>= f) s = .ok b s' :=
  bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) hf
theorem op7_ld8 {β : Type} {p o : UInt64} {f : UInt8 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU8 (p + o)) s = .ok b s') : (loadU8 p o >>= f) s = .ok b s' :=
  bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) hf
theorem op7_st64 {β : Type} {p o v : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU64 (p + o) v) = .ok b s') : (storeU64 p o v >>= f) s = .ok b s' :=
  bind_step ((storeU64_ok_iff ..).mpr rfl) hf
theorem op7_req {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hc : c = true) (hf : f () s = .ok b s') : (SolanaM.require c e >>= f) s = .ok b s' :=
  bind_step (guard hc) hf
private theorem op7_legPtr_toNat (p j : UInt64) (hp : p.toNat + 976 ≤ 2 ^ 64) (hj : j.toNat < 8) :
    (Core.Kernels.legPtrAt p j).toNat = p.toNat + 144 + j.toNat * 104 := by
  change (p + PflOff.headerSize + j * PflOff.legStride).toNat = _
  have hHS : PflOff.headerSize.toNat = 144 := rfl
  have hMul : (j * PflOff.legStride).toNat = j.toNat * 104 := by
    rw [UInt64.toNat_mul, show PflOff.legStride.toNat = 104 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by omega), hHS, hMul]
      omega), u64_add_toNat_noWrap (by omega), hHS, hMul]
/-- An all-flat portfolio passes the Op 7 freshness loop without touching state. -/
private theorem op7_flatLoop {p ctx slot : UInt64} {s t : SvmState} (hp : STACK_MEM_HI.toNat ≤ p.toNat)
    (hpw : p.toNat + 976 ≤ 2 ^ 64) (same : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (flat : ∀ j : UInt64, j.toNat < 8 → s.mem (Core.Kernels.legPtrAt p j + LegOff.active) = 0 ∨
      s.mem (Core.Kernels.legPtrAt p j + LegOff.side) = SIDE_FLAT) :
    ∀ (k : Nat) (idx : UInt64), idx.toNat + k = 8 →
      Core.Kernels.checkAllLegsFreshLoop p ctx slot idx true t = .ok () t := by
  intro k
  induction k with
  | zero =>
    intro idx hk
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_left (UInt64.le_iff_toNat_le.mpr (by
      change 8 ≤ idx.toNat
      omega))]
    rfl
  | succ k ih =>
    intro idx hk
    have step : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap (by
      change idx.toNat + 1 < 2 ^ 64
      omega)
    have next := ih (idx + 1) (by omega)
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right (fun h => by
      have := UInt64.le_iff_toNat_le.mp h
      change 8 ≤ idx.toNat at this
      omega)]
    have lp := op7_legPtr_toNat p idx (by omega) (by omega)
    have rd (off : UInt64) (fit : off.toNat < 104) :
        t.readU8 (Core.Kernels.legPtrAt p idx + off) = s.mem (Core.Kernels.legPtrAt p idx + off) :=
      same _ (by
        rw [u64_add_toNat_noWrap (by omega), lp]
        omega)
    rcases flat idx (by omega) with h | h
    · have inactive : ¬ (t.readU8 (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = true := by
        rw [rd _ (by decide)]
        simpa using h
      svm_fwd using [fwd_of_eq next]
    · have flatSide : ¬ (t.readU8 (Core.Kernels.legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true := by
        rw [rd _ (by decide)]
        simpa using h
      by_cases active : (t.readU8 (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = true
      all_goals svm_fwd using [fwd_of_eq next]
private theorem coreClock_of_ok {s t : SvmState} {r : UInt64}
    (h : LeanSVM.getClockSlot s = .ok r t) : Core.Kernels.getClockSlot s = .ok r t := by
  unfold LeanSVM.getClockSlot at h
  obtain ⟨p, u, alloc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, v, clock, h⟩ := (bind_ok_iff ..).mp h
  svm_peel_fast h
  unfold Core.Kernels.getClockSlot
  exact bind_step alloc (bind_step clock (bind_step (guard (beq_iff_eq.mpr hg))
    (by simpa only [loadU64, u64_add_0] using h)))
theorem op7_clock (s : SvmState) (hSpLo : 48 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ s', Core.Kernels.getClockSlot s = .ok s.slot s' ∧ s'.stackSp = s.stackSp - 40 ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  obtain ⟨r, t, clock, rfl, sp⟩ := fwd_getClockSlot s ⟨by omega, hSpHi⟩ hAlign
  have run := coreClock_of_ok clock.run
  have below : s.stackSp.toNat < ACC_MEM_LO.toNat :=
    Nat.lt_of_le_of_lt hSpHi (by decide)
  have same := (getClockSlotWithErr_ok_iff Err.invalidAccountData _ _ _ (by omega) below hAlign).mp
    (by simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using run)
  exact ⟨t, run, sp, SvmMetaPres.getClockSlot.cpiHandler clock.run,
    SvmMetaPres.getClockSlot.callerProgramId clock.run, same.2 ▸ rfl,
    fun x hx => clock.mem x (by simp [stackOrRegion, Nat.not_lt.mpr hx])⟩
theorem op7_checkOwnedMagic {acc : AccountView} {progId : Ptr} {exactLen : UInt64} {magic : UInt32}
    {err : UInt64} {s : SvmState} (hO : accOwner s acc = readPubkey s progId)
    (hL : s.readU64 (acc + ABI.accDataLenOffset) = exactLen) (hM : s.readU32 (AccountView.dataPtr acc + 0) = magic) :
    checkOwnedMagic acc progId exactLen magic err s = .ok () s := by
  unfold checkOwnedMagic
  exact bind_step (fwd_checkOwned acc progId exactLen s hO hL).run
    (fwd_checkMagic acc magic err s (by simpa only [u64_add_0] using! hM)).run
theorem op7_checkDexVault {dData : Ptr} {mint vaultPda tokProg : AccountView} {s : SvmState}
    (hT : s.mem tokProg = ABI.nonDupMarker) (hM : s.mem mint = ABI.nonDupMarker)
    (hV : s.mem vaultPda = ABI.nonDupMarker) (hTok : accKey s tokProg = splTokenProgId)
    (hMint : accKey s mint = readPubkey s (dData + DexOff.quoteMint))
    (hVault : accKey s vaultPda = readPubkey s (dData + DexOff.vaultPda)) :
    Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg s = .ok () s := by
  unfold Core.Kernels.checkDexVaultAndMint
  exact bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hT, rfl⟩)
    (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hM, rfl⟩)
    (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hV, rfl⟩)
    (bind_step ((Percolator.Verify.TypedVaultSpecs.kernel_checkToken_iff _ _ _).mpr ⟨hTok, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hMint, rfl⟩) ((requireKeyEq_ok_iff ..).mpr ⟨hVault, rfl⟩)))))
private def freshContext (progId : Ptr) : SolanaM Ptr := do
  let p ← stackAlloc Core.Kernels.FreshCtx.size
  Core.Kernels.FreshCtx.set_progId p progId
  Core.Kernels.FreshCtx.set_mktArr p 0
  Core.Kernels.FreshCtx.set_nArr p 0
  Core.Kernels.FreshCtx.set_trailStart p 0
  Core.Kernels.FreshCtx.set_trailCnt p 0
  pure p
private theorem freshContext_frame {progId p : Ptr} {s t : SvmState}
    (lo : 40 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : freshContext progId s = .ok p t) : MemStackOr s t (fun _ => False) := by
  unfold freshContext Core.Kernels.FreshCtx.set_progId Core.Kernels.FreshCtx.set_mktArr
    Core.Kernels.FreshCtx.set_nArr Core.Kernels.FreshCtx.set_trailStart Core.Kernels.FreshCtx.set_trailCnt at run
  change 40 ≤ s.stackSp.toNat at lo
  simp only [Core.Kernels.FreshCtx.size, Core.Kernels.FreshCtx.progIdOff,
    Core.Kernels.FreshCtx.mktArrOff, Core.Kernels.FreshCtx.nArrOff, Core.Kernels.FreshCtx.trailStartOff,
    Core.Kernels.FreshCtx.trailCntOff] at run
  svm_symexec run
  have memory : s₁.mem = s.mem := by
    rw [hs₁]
    rfl
  svm_frame_close
private theorem freshContext_continue {α : Type} {progId p : Ptr} {s t u : SvmState}
    {k : Ptr → SolanaM α} {r : α} (prep : freshContext progId s = .ok p t)
    (next : k p t = .ok r u) : (do
      let p ← stackAlloc Core.Kernels.FreshCtx.size
      Core.Kernels.FreshCtx.set_progId p progId
      Core.Kernels.FreshCtx.set_mktArr p 0
      Core.Kernels.FreshCtx.set_nArr p 0
      Core.Kernels.FreshCtx.set_trailStart p 0
      Core.Kernels.FreshCtx.set_trailCnt p 0
      k p) s = .ok r u := by
  simpa only [freshContext, bind_assoc, pure_bind] using bind_step prep next
/-- State-level Core Op 7 liveness on flat portfolios. -/
theorem op7_core_withdraw_flat {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64} {trailStart : Ptr} {s : SvmState}
    (hParse : parseStrict7Trail input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg,
      trailStart, 0, ix, progId) s) (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 1024 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hCallerL : s.callerProgramId.length = 32) (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat)
    (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64) (hPflHi : STACK_MEM_HI.toNat ≤ pfl.toNat)
    (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64) (hTokHi : STACK_MEM_HI.toNat ≤ tokProg.toNat)
    (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hVaultHi : STACK_MEM_HI.toNat ≤ vaultPda.toNat)
    (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64) (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat)
    (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64) (hDestHi : STACK_MEM_HI.toNat ≤ destTok.toNat)
    (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0) (hDexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0)
    (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0) (hVaultWr : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0)
    (hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0) (hDexOwn : accOwner s dex = readPubkey s progId)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMagic : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker)
    (hVaultND : s.mem vaultPda = ABI.nonDupMarker) (hTokId : accKey s tokProg = splTokenProgId)
    (hDexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hSpAlign : s.stackSp.toNat % 8 = 0)
    (hFlat : ∀ j : UInt64, j.toNat < 8 → s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
      s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT)
    (hCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) + (s.readU64
      (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤ ((s.readU64 (AccountView.dataPtr pfl +
      PflOff.capital)).toNat - amount.toNat) + (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId)
    (hDestOwn : accOwner s destTok = splTokenProgId) (hVaultSz : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165)
    (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165) (hMintInit : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt : s.mem (AccountView.dataPtr vaultPda + 108) = 1)
    (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint)
    (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0)
    (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultAuth : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal : amount.toNat ≤ (splBalance s vaultPda).toNat)
    (hSplNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
      s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s', Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) -
        amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧ splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hPsz : PflOff.size.toNat = 976 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have hDS : (88 + DexOff.size).toNat = 224 := rfl
  have hPS : (88 + PflOff.size).toNat = 1064 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have hDD := dataPtr_toNat_of_lt (a := dex) (by omega)
  have hFD := dataPtr_toNat_of_lt (a := pfl) (by omega)
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkHi⟩ := op7_clock s (by omega) hSpHi hSpAlign
  have hClkN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hClkSp, u64_sub_toNat_noWrap (by omega), h40]
  have hFcN : (sClk.stackSp - 40).toNat = s.stackSp.toNat - 80 := by
    rw [u64_sub_toNat_noWrap (by omega), h40, hClkN]
    omega
  obtain ⟨sF, prep⟩ : ∃ t, freshContext progId sClk = .ok (sClk.stackSp - 40) t := ⟨_, rfl⟩
  obtain ⟨hFSp, hFCpi, hFCid, hFAl⟩ : sF.stackSp = sClk.stackSp - 40 ∧ sF.cpiHandler = sClk.cpiHandler ∧
      sF.callerProgramId = sClk.callerProgramId ∧ sF.txDataAllocated = sClk.txDataAllocated := by
    cases prep
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hFN : sF.stackSp.toNat = s.stackSp.toNat - 80 := by rw [hFSp, hFcN]
  have hFS : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sF.mem x = s.mem x := fun x hx =>
    (freshContext_frame (by omega) (by omega) prep x (fun h => h.elim (by omega) id)).trans (hClkHi x hx)
  have hLoop := op7_flatLoop (ctx := sClk.stackSp - 40) (slot := s.slot) (by omega) (by omega) hFS hFlat 8 0 rfl
  have rdF (off : UInt64) (h : off.toNat + 8 ≤ 976) :
      sF.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) := by
    have := offsetNat (AccountView.dataPtr pfl) off off.toNat rfl (by omega)
    exact op7_readU64_of_eqHi hFS (by omega) (by omega)
  let cap := AccountView.dataPtr pfl + PflOff.capital
  let tot := AccountView.dataPtr dex + DexOff.totalCapital
  let bal := AccountView.dataPtr dex + DexOff.vaultBalance
  have hcap : cap.toNat = pfl.toNat + 176 := (offsetNat _ _ 88 rfl (by omega)).trans (by omega)
  have htot : tot.toNat = dex.toNat + 184 := (offsetNat _ _ 96 rfl (by omega)).trans (by omega)
  have hbal : bal.toNat = dex.toNat + 176 := (offsetNat _ _ 88 rfl (by omega)).trans (by omega)
  let sW1 := sF.writeU64 cap (s.readU64 cap - amount)
  let sW2 := sW1.writeU64 tot (sW1.readU64 tot - amount)
  let sW3 := sW2.writeU64 bal (sW2.readU64 bal - amount)
  have rdTot : sW1.readU64 tot = s.readU64 tot := by
    rw [readU64_writeU64_disjoint_span sF cap tot _ (by omega) (by omega) (by
      unfold spansDisjoint at hDisjDP ⊢
      omega)]
    exact op7_readU64_of_eqHi hFS (by omega) (by omega)
  have rdBal : sW2.readU64 bal = s.readU64 bal := by
    rw [readU64_writeU64_disjoint_span sW1 tot bal _ (by omega) (by omega) (by
      unfold spansDisjoint
      omega), readU64_writeU64_disjoint_span sF cap bal _ (by omega) (by omega) (by
      unfold spansDisjoint at hDisjDP ⊢
      omega)]
    exact op7_readU64_of_eqHi hFS (by omega) (by omega)
  have hW : MemStackOr s sW3 (fun x => ((False ∨ inSpan cap 8 x) ∨ inSpan tot 8 x) ∨ inSpan bal 8 x) :=
    (((WireAuto.CpiBufAuto.stackOnly_of_forall hFS).trans (WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by omega))).trans
      (WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by omega))).trans
      (WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by omega))
  have keep {a sz : UInt64} (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + sz.toNat < 2 ^ 64)
      (dD : spansDisjoint dex (88 + DexOff.size) a sz) (dP : spansDisjoint pfl (88 + PflOff.size) a sz) :
      AccMemUnchanged s sW3 a sz :=
    hW.accMemUnchanged ⟨lo, hi⟩ fun x hx h => by
      unfold spansDisjoint at dD dP
      simp only [inSpan, false_or] at hx h
      omega
  obtain ⟨kV, kM, kD, kT, kX, oV, oM, oD, mI, mDec, vS, dS, vM, dM, vA, vN, dN, vB, dB, wV, wD, zV, zM, zD⟩ :=
    acctReads (keep hVaultHi (by omega) hDisjDV hDisjPV) (keep hMintHi (by omega) hDisjDM hDisjPM)
      (keep hDestHi (by omega) hDisjDD hDisjPD) (keep hTokHi hTokNW hDisjDT hDisjPT)
      (hW.accMemUnchanged ⟨hDexHi, by omega⟩ fun x hx h => by
        unfold spansDisjoint at hDisjDP
        simp only [inSpan, false_or] at hx h
        omega) (by omega) hTokNW hVaultNW hMintNW hDestNW
  obtain ⟨sCpi, hCpiRun, hCpiV, hCpiD, hCpiFr⟩ := tokenTransferCheckedSigned_succeeds_agave (s := sW3)
    (amount := amount) (dec := s.mem (dex.dataPtr + DexOff.decimals)) (bump := s.mem (dex.dataPtr + DexOff.vaultBump))
    (tagU32 := TAG_DEX_VAULT) (hFCpi.trans (hClkCpi.trans hCpi)) (by
      change 512 ≤ sF.stackSp.toNat
      omega) (by
      change sF.stackSp.toNat ≤ _
      omega) (hFAl.trans hClkAl ▸ hTxAlloc) (hFCid.trans hClkCid ▸ hCallerL) hDexHi (by omega) hTokHi hTokNW
    hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW (fun h => hVaultWr (wV.symm.trans h))
    (fun h => hDestWr (wD.symm.trans h)) (kT.trans hTokId) (oV.trans hVaultOwn) (oM.trans hMintOwn)
    (oD.trans hDestOwn) (zV.trans hVaultSz) (zM.trans hMintSz)
    (zD.trans hDestSz) (mI.trans hMintInit) (mDec.trans hMintDec) (vS.trans hVaultSt) (dS.trans hDestSt)
    (vM.trans (hVaultMint.trans kM.symm)) (dM.trans (hDestMint.trans kM.symm)) (vN.trans hVaultNN)
    (dN.trans hDestNN) (vA.trans (hVaultAuth.trans kV.symm)) (fun h => hDestNeV (kD.symm.trans (h.symm.trans kV)))
    (fun h => hMintNeD (kM.symm.trans (h.trans kD))) hDisjVD (by
      rw [vB]
      exact hSplBal) (by
      rw [dB]
      exact hSplNoOv) (by
      rw [kX, kV, show sW3.callerProgramId = s.callerProgramId from hFCid.trans hClkCid]
      exact hPda) (by
      rw [kV]
      exact hPdaOffCurve)
  have hV64 : (vaultPda.dataPtr + 64).toNat = vaultPda.toNat + 152 := offsetNat _ _ 64 rfl (by
    rw [dataPtr_toNat_of_lt (by omega)]
    omega) |>.trans (by rw [dataPtr_toNat_of_lt (by omega)])
  have dexByte (off : UInt64) (fit : off.toNat < 88) :
      sW3.readU8 (dex.dataPtr + off) = s.mem (dex.dataPtr + off) := hW _ fun h => by
    have := offsetNat dex.dataPtr off off.toNat rfl (by omega)
    unfold spansDisjoint at hDisjDP
    simp only [stackOrRegion, inSpan, false_or] at h
    omega
  have hD64 : (destTok.dataPtr + 64).toNat = destTok.toNat + 152 := offsetNat _ _ 64 rfl (by
    rw [dataPtr_toNat_of_lt (by omega)]
    omega) |>.trans (by rw [dataPtr_toNat_of_lt (by omega)])
  have cpiRd {p : UInt64} {a sz : UInt64} (dv : spansDisjoint a sz vaultPda 253)
      (dd : spansDisjoint a sz destTok 253) (lo : a.toNat ≤ p.toNat) (hi : p.toNat + 8 ≤ a.toNat + sz.toNat)
      (hs : STACK_MEM_HI.toNat ≤ a.toNat) (nw : p.toNat + 8 ≤ 2 ^ 64) : sCpi.readU64 p = sW3.readU64 p :=
    readU64_eq_of_memEqRange nw fun x hx => by
      unfold spansDisjoint at dv dd
      unfold inSpan at hx
      exact hCpiFr x (by omega) (fun h => by
        unfold inSpan at h
        omega) fun h => by
        unfold inSpan at h
        omega
  have dCT : spansDisjoint cap 8 tot 8 := by
    unfold spansDisjoint at hDisjDP ⊢
    omega
  have dCB : spansDisjoint cap 8 bal 8 := by
    unfold spansDisjoint at hDisjDP ⊢
    omega
  have dTB : spansDisjoint tot 8 bal 8 := by
    unfold spansDisjoint
    omega
  refine ⟨sCpi, ?_, ?_, ?_, ?_, hCpiV.trans (congrArg (· - amount) vB), hCpiD.trans (congrArg (· + amount) dB), ?_⟩
  · unfold Core.VaultOps.handleWithdrawCollateral
    refine bind_step hParse (op7_req (by simp [hIxLen]) ?_)
    refine bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩) ?_
    refine bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) (bind_step ((requireWritable_ok_iff ..).mpr
      ⟨hPflWr, rfl⟩) ?_)
    refine bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0] using hDexMagic)) ?_
    refine bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0] using hPflMagic)) ?_
    refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) (bind_step ((requireKeyEq_ok_iff ..).mpr
      ⟨hPflOwner, rfl⟩) ?_)
    refine bind_step (op7_checkDexVault hTokND hMintND hVaultND hTokId hDexMint hDexVault) ?_
    refine bind_step ((requireKeyNe_ok_iff ..).mpr ⟨hDestNeV, rfl⟩) (op7_ld64 ?_)
    rw [hAmtLoad]
    refine op7_req (by simp [hAmtPos]) (bind_step hClkOk ?_)
    simp only [show ¬ (0 : UInt64) > 0 by decide, ↓reduceIte]
    refine freshContext_continue prep (bind_step hLoop (op7_ld64 ?_))
    have rCap : sF.readU64 (pfl.dataPtr + PortfolioHeader.capitalOff) = s.readU64 cap := rdF _ (by decide)
    have rLm : sF.readU64 (pfl.dataPtr + PortfolioHeader.totalLockedMmOff) =
        s.readU64 (pfl.dataPtr + PflOff.totalLockedMm) := rdF _ (by decide)
    have rIm : sF.readU64 (pfl.dataPtr + PortfolioHeader.totalImOff) =
        s.readU64 (pfl.dataPtr + PflOff.totalIm) := rdF _ (by decide)
    have spanT : tot.toNat + 8 ≤ 2 ^ 64 := by omega
    have spanB : bal.toNat + 8 ≤ 2 ^ 64 := by omega
    have hRem : (s.readU64 cap - amount).toNat = (s.readU64 cap).toNat - amount.toNat :=
      u64_sub_toNat_noWrap hCapGe
    refine bind_step (checkedSub64_succeeds _ amount _ sF (rCap.symm ▸ hCapGe)) ?_
    unfold PortfolioHeader.get_totalLockedMm PortfolioHeader.get_totalIm PortfolioHeader.set_capital
      Dex.get_decimals Dex.get_vaultBump
    rw [rCap]
    refine op7_ld64 (bind_step (checkedAdd64_succeeds _ _ _ (rLm.symm ▸ hRem.symm ▸ hNoOvTot)) (op7_ld64 ?_))
    refine op7_req (by
      rw [rLm, rIm]
      simpa [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (hRem ▸ hNoOvTot : _ < 2 ^ 64), hRem] using hImOk) ?_
    refine op7_st64 (bind_step (fwd_subU64AtErr dex.dataPtr DexOff.totalCapital amount Err.arithmeticOverflow sW1
      (rdTot.symm ▸ hTotCapGe) spanT).run (bind_step (fwd_subU64AtErr dex.dataPtr DexOff.vaultBalance amount
      Err.arithmeticOverflow sW2 (rdBal.symm ▸ hVaultBalGe) spanB).run (op7_ld8 (op7_ld8 ?_))))
    rw [dexByte _ (by decide), dexByte _ (by decide)]
    exact hCpiRun
  · rw [cpiRd (p := cap) hDisjPV hDisjPD (by omega) (by omega) hPflHi (by omega)]
    exact (readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (spansDisjoint_symm dCB)).trans
      ((readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (spansDisjoint_symm dCT)).trans
        (SvmState.readU64_writeU64_same ..))
  · rw [cpiRd (p := tot) hDisjDV hDisjDD (by omega) (by omega) hDexHi (by omega), ← rdTot]
    exact (readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (spansDisjoint_symm dTB)).trans
      (SvmState.readU64_writeU64_same ..)
  · rw [cpiRd (p := bal) hDisjDV hDisjDD (by omega) (by omega) hDexHi (by omega), ← rdBal]
    exact SvmState.readU64_writeU64_same ..
  · intro x hx hc ht hb hv hd
    refine (hCpiFr x hx hv hd).trans (hW x ?_)
    simp only [stackOrRegion, not_or, false_or]
    exact ⟨by omega, ⟨hc, ht⟩, hb⟩
end Op7Steps
section Op13
open Percolator.Core.Kernels.Specs
theorem bind_totP {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t : SvmState} {P : SvmState → Prop}
    (a : α) (hf : f s = .ok a t) (hk : ∃ b u, k a t = .ok b u ∧ P u) :
    ∃ b u, (f >>= k) s = .ok b u ∧ P u := hk.imp fun _ ⟨u, h, hp⟩ => ⟨u, bind_step hf h, hp⟩
theorem bind_totQ {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t : SvmState} {Q : β → SvmState → Prop}
    (a : α) (hf : f s = .ok a t) (hk : ∃ b u, k a t = .ok b u ∧ Q b u) :
    ∃ b u, (f >>= k) s = .ok b u ∧ Q b u := hk.imp fun _ ⟨u, h, hp⟩ => ⟨u, bind_step hf h, hp⟩
set_option hygiene false in
macro "qL " R:ident V:term : tactic =>
  `(tactic| refine bind_totQ $V (($R _ _ _ _).mpr ⟨by rw [c.rl], rfl⟩) ?_)
set_option hygiene false in
macro "qM " R:ident V:term : tactic =>
  `(tactic| refine bind_totQ $V (($R _ _ _ _).mpr ⟨by rw [c.rm], rfl⟩) ?_)
-- Each generated lemma keeps the public binder order and record-update postcondition.
local macro "ctx_setters " type:ident ptr:ident valid:ident value:ident lift:ident
    "[" fields:ident,* "]" " width " width:ident : command => do
  let mut commands := #[]
  for field in fields.getElems do
    let member := field.getId.toString
    let setter := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple ("set_" ++ member))
    let reader := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple ("read_after_set_" ++ member))
    let name := Lean.mkIdent (Lean.Name.mkSimple ("ctx_set_" ++ type.getId.toString ++ "_" ++ member))
    let (hd, hm, hh, hl) ← match type.getId with
      | `Leg => pure (← `(D), ← `(M), ← `(H), ← `({ L with $field:ident := v }))
      | `Market => pure (← `(D), ← `({ M with $field:ident := v }), ← `(H), ← `(L))
      | _ => pure (← `(D), ← `(M), ← `({ H with $field:ident := v }), ← `(L))
    let position ← if ptr.getId == `lp then `(lp) else if ptr.getId == `m then `(m) else `(p)
    let write := Lean.mkIdent (if width.getId == `UInt8 then `storeU8_ok_iff else `storeU64_ok_iff)
    commands := commands.push (← `(command|
      theorem $name {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
          {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : $width) :
          ∃ s', $setter $position v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
            Ctx s0 s' d m p lp $hd $hm $hh $hl := by
        obtain ⟨t, run⟩ : ∃ t, $setter $position v s = .ok () t := ⟨_, rfl⟩
        obtain ⟨updated, writes⟩ := $reader _ _ _ _ (f.$valid:ident) run
        rw [c.$value:ident] at updated
        refine ⟨t, run, ?_, c.$lift:ident f (by decide) (by decide) updated writes⟩
        rw [($write ..).mp run]
        rfl))
  return ⟨Lean.mkNullNode commands⟩
ctx_setters Leg lp vl rl wL
  [cachedMm, cachedIm, lastRefreshSlot, lockedMm, entryK, rawBasis, posPnl] width UInt64
ctx_setters Leg lp vl rl wL [bankruptMark, postOracle, side] width UInt8
ctx_setters PortfolioHeader p vp rh wH [totalMm, totalIm, capital] width UInt64
ctx_setters Market m vm rm wM [rawBasisLong, rawBasisShort, adlLong, adlShort, oiLong, oiShort] width UInt64
-- Checked counter updates; same binder order and postcondition shape as the setters above.
set_option hygiene false in
local macro "ctx_arith " type:ident ptr:ident valid:ident value:ident lift:ident op:ident field:ident : command => do
  let sub := op.getId == `sub
  let pre := op.getId.toString ++ "_"
  let fn := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple (pre ++ field.getId.toString))
  let reader := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple ("read_after_" ++ pre ++ field.getId.toString))
  let name := Lean.mkIdent (Lean.Name.mkSimple ("ctx_" ++ pre ++ type.getId.toString ++ "_" ++ field.getId.toString))
  let off := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple (field.getId.toString ++ "Off"))
  let rec ← if type.getId == `Market then `(M) else `(H)
  let (hyp, upd, ok, iff, rd) ← if sub then
      pure (← `(v.toNat ≤ ($rec.$field:ident).toNat), ← `($rec.$field:ident - v), ← `(op17_sub_ok),
        ← `(subU64At_ok_iff), ← `($reader _ _ _ _ _ _ f.$valid:ident hk))
    else
      pure (← `(($rec.$field:ident).toNat + v.toNat < 2 ^ 64), ← `($rec.$field:ident + v), ← `(op17_add_ok),
        ← `(addU64AtErr_ok_iff), ← `($reader _ _ _ _ _ f.$valid:ident hk))
  let (hm, hh) ← if type.getId == `Market then pure (← `({ M with $field:ident := $upd }), ← `(H))
    else pure (← `(M), ← `({ H with $field:ident := $upd }))
  `(command|
    theorem $name {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
        {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : UInt64)
        (hv : $hyp) : ∃ r s', $fn $ptr v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
          Ctx s0 s' d m p lp D $hm $hh L := by
      obtain ⟨r, s', hk⟩ := $ok (err := Err.arithmeticOverflow) (ptr := $ptr) (off := $off) (delta := v) (s := s)
        (by rwa [← c.$value:ident] at hv)
      obtain ⟨rd, -, -, -, w⟩ := $rd
      exact ⟨r, s', hk, (($iff ..).mp hk).2.2.2 ▸ rfl, c.$lift:ident f (by decide) (by decide) (c.$value:ident ▸ rd) w⟩)
ctx_arith PortfolioHeader p vp rh wH sub totalLockedMm
ctx_arith PortfolioHeader p vp rh wH add capital
ctx_arith PortfolioHeader p vp rh wH add totalLockedMm
ctx_arith Market m vm rm wM sub activeLegs
theorem effQ_zero_oi (rawB raw : UInt64) (s : SvmState) : Core.Kernels.effQtyCeil rawB 0 raw s = .ok 0 s := by
  by_cases h : raw = 0 <;> simp [Core.Kernels.effQtyCeil, LeanSVM.Math.mulDiv64Ceil, h, UInt64.le_zero_iff]
  exact bind_step (guard (bne_iff_ne.mpr h)) rfl
set_option hygiene false in
macro "gL " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rl], rfl⟩) ?_)
set_option hygiene false in
macro "gM " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rm], rfl⟩) ?_)
set_option hygiene false in
macro "gH " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rh], rfl⟩) ?_)
set_option hygiene false in
/-- One `Ctx` setter step of a `bind_totP` chain, threading the stack-pointer equation `hsp`. -/
local macro "cstep " R:ident V:term:max : tactic => `(tactic| (
  obtain ⟨_, h, sp, c⟩ := $R f c $V
  try dsimp only at c
  replace hsp := sp.trans hsp
  refine bind_totP () h ?_))
open Lean in
local elab "kspec% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Verify.TypedKernelSpecs
  (`Percolator.Core.Kernels.Specs ++ id.getId)))
theorem sync_total {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp := by
  have f := pf.leg hi
  refine (fun ⟨(), u, h, sp⟩ => ⟨u, h, sp⟩ : (∃ (b : Unit) (u : SvmState),
    Core.Kernels.syncLegMargins m p i curSlot s = .ok b u ∧ u.stackSp = s.stackSp) → _) ?_
  unfold Core.Kernels.syncLegMargins
  dsimp only
  gL Leg.get_cachedMm_ok_iff L.cachedMm
  gL Leg.get_cachedIm_ok_iff L.cachedIm
  gL Leg.get_side_ok_iff L.side
  gL Leg.get_rawBasis_ok_iff L.rawBasis
  obtain ⟨e1, e2⟩ := (kspec% read_mkt_oi) c.rm L.side
  refine bind_totP _ ((loadU64_ok_iff ..).mpr ⟨e1.symm, rfl⟩) (bind_totP _ ((loadU64_ok_iff ..).mpr ⟨e2.symm, rfl⟩)
    (bind_totP (t := s) 0 ?_ ?_))
  · unfold Core.Kernels.activeEffQty
    split <;> rcases h0 with h | h | h <;> simp_all [effQ_zero_oi]
  gM Market.get_markPrice_ok_iff M.markPrice
  gM Market.get_minMm_ok_iff M.minMm
  gM Market.get_mmBps_ok_iff M.mmBps
  gM Market.get_imBps_ok_iff M.imBps
  refine bind_totP (t := s) 0 (by simp [Core.Kernels.marginNotional]) ?_
  refine bind_totP (t := s) 0 (by simp [Core.Kernels.marginFromNotional]) ?_
  refine bind_totP (t := s) 0 (by simp [Core.Kernels.marginFromNotional]) ?_
  gH PortfolioHeader.get_totalMm_ok_iff H.totalMm
  gH PortfolioHeader.get_totalIm_ok_iff H.totalIm
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (0 < M.minMm)) = true
    then M.minMm else 0) = nM
  have hnM : nM.toNat ≤ M.minMm.toNat := by
    subst hNM
    split <;> simp
  refine bind_totP _ (checkedAdd64_succeeds _ _ s (by omega)) (bind_totP _ (checkedAdd64_succeeds _ _ s (by omega)) ?_)
  have hsp : s.stackSp = s.stackSp := rfl
  cstep ctx_set_PortfolioHeader_totalMm _
  cstep ctx_set_PortfolioHeader_totalIm _
  cstep ctx_set_Leg_cachedMm nM
  cstep ctx_set_Leg_cachedIm nM
  cstep ctx_set_Leg_lastRefreshSlot curSlot
  cstep ctx_set_Leg_bankruptMark 0
  gM Market.get_lastOracleSlot_ok_iff M.lastOracleSlot
  cstep ctx_set_Leg_postOracle (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
  gL Leg.get_lockedMm_ok_iff L.lockedMm
  by_cases hA : L.lockedMm > nM <;> simp only [hA, ↓reduceIte]
  · have hsub := u64_sub_toNat (x := L.lockedMm) (y := nM) (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hA))
    cstep ctx_set_Leg_lockedMm nM
    obtain ⟨r1, _, h9, sp9, c⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c (L.lockedMm - nM)
      (show (L.lockedMm - nM).toNat ≤ H.totalLockedMm.toNat by omega)
    obtain ⟨r2, _, h10, sp10, -⟩ := ctx_add_PortfolioHeader_capital f c (L.lockedMm - nM)
      (show H.capital.toNat + (L.lockedMm - nM).toNat < 2 ^ 64 by omega)
    exact bind_totP r1 h9 (bind_totP r2 h10 ⟨(), _, rfl, sp10.trans (sp9.trans hsp)⟩)
  by_cases hB : nM > L.lockedMm <;> simp only [hB, ↓reduceIte]
  · gH PortfolioHeader.get_capital_ok_iff H.capital
    generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
    have htu : tu.toNat ≤ H.capital.toNat := by
      subst hTU
      split <;> simp_all [UInt64.lt_iff_toNat_lt, Nat.le_of_lt]
    by_cases hT : tu > 0 <;> simp only [hT, ↓reduceIte]
    · cstep ctx_set_PortfolioHeader_capital (H.capital - tu)
      obtain ⟨r1, _, h9, sp9, c⟩ := ctx_add_PortfolioHeader_totalLockedMm f c tu
        (show H.totalLockedMm.toNat + tu.toNat < 2 ^ 64 by omega)
      obtain ⟨_, h10, sp10, -⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm + tu)
      exact bind_totP r1 h9 ⟨(), _, h10, sp10.trans (sp9.trans hsp)⟩
    exact ⟨(), _, rfl, hsp⟩
  exact ⟨(), _, rfl, hsp⟩
theorem _root_.Percolator.Core.Kernels.Specs.Ctx.cc {s0 s : SvmState} {d m p lp : Ptr} {D D' : Dex} {M M' : Market}
    {H H' : PortfolioHeader} {L L' : Leg}
    (c : Ctx s0 s d m p lp D M H L) (eD : D = D') (eM : M = M') (eH : H = H') (eL : L = L') :
    Ctx s0 s d m p lp D' M' H' L' := eD ▸ eM ▸ eH ▸ eL ▸ c
theorem effNat_zero {L : Leg} {M : Market} (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0) : effNat L M = 0 := by
  unfold effNat
  split
  · rfl
  · rename_i h1
    simp only [(h0.resolve_left fun h => h1 (.inl h)).resolve_left fun h => h1 (.inr h)]
    generalize (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = raw
    by_cases hr : raw = 0 <;> simp [hr, UInt64.le_zero_iff]
    omega
private theorem newMargin_le {L : Leg} {M : Market} (bps : UInt64) (he : effNat L M = 0) :
    newMarginNat L M bps ≤ M.minMm.toNat ∧ (L.side = SIDE_FLAT → newMarginNat L M bps = 0) := by
  simp only [newMarginNat, he, marginAdlFloorNat, ↓reduceIte]
  by_cases hc : (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧ 0 < M.minMm.toNat <;> simp_all
theorem sync_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40)
    (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨ (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      nM.toNat ≤ M.minMm.toNat ∧ nI.toNat ≤ M.minMm.toNat ∧ (L.side = SIDE_FLAT → nM = 0 ∧ nI = 0) ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                 lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨s', run, spr⟩ := sync_total pf hi curSlot c h0 hMm hIm hlock hcap
  obtain ⟨nM, nI, hnM, hnI, cs, hLF, -⟩ := syncLegMargins_spec pf hi curSlot s s' c.rd c.rm c.rh c.rl hSp run
  have h1 := newMargin_le M.mmBps (effNat_zero h0)
  have h2 := newMargin_le M.imBps (effNat_zero h0)
  exact ⟨s', nM, nI, run, spr, by omega, by omega, fun hf => ⟨UInt64.toNat_inj.mp (hnM.trans (h1.2 hf)),
    UInt64.toNat_inj.mp (hnI.trans (h2.2 hf))⟩, c.trans cs, hLF⟩
private theorem deriveAdl_zeroOi (raw : UInt64) (s : SvmState) :
    Core.Kernels.deriveAdlU64 0 raw s = .ok (if raw = 0 then ADL_ONE else 0) s := by
  by_cases h : raw = 0 <;> simp [Core.Kernels.deriveAdlU64, LeanSVM.Math.mulDiv64, h, UInt64.le_zero_iff]
  exact bind_step (guard (bne_iff_ne.mpr h)) rfl
def closeM (M : Market) (side : UInt8) (rawB : UInt64) : Market :=
  if side = SIDE_LONG then
    { M with rawBasisLong := M.rawBasisLong - rawB, adlLong := if M.rawBasisLong - rawB = 0 then ADL_ONE else 0 }
  else
    { M with rawBasisShort := M.rawBasisShort - rawB, adlShort := if M.rawBasisShort - rawB = 0 then ADL_ONE else 0 }
private theorem closeM_fix (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeM M side rawB).activeLegs = M.activeLegs ∧ (closeM M side rawB).minMm = M.minMm := by
  unfold closeM
  split <;> exact ⟨rfl, rfl⟩
set_option hygiene false in
/-- `closeSingleLegSide` on a side with zero open interest, for either wind-down flag. -/
local macro "close_side " oi:ident raw:ident wOi:ident wRaw:ident wAdl:ident : tactic => `(tactic| (
  unfold Core.Kernels.closeSingleLegSide
  refine bind_totP _ ((loadU64_ok_iff ..).mpr ⟨congrArg (·.$oi:ident) c.rm.symm, rfl⟩) ?_
  refine bind_totP _ ((loadU64_ok_iff ..).mpr ⟨congrArg (·.$raw:ident) c.rm.symm, rfl⟩) ?_
  cases isWD
  · simp only [Bool.not_false, ↓reduceIte]
    refine bind_totP () (guard (beq_iff_eq.mpr hoi)) (bind_totP _ (checkedSub64_succeeds _ _ _ s hr) ?_)
    obtain ⟨s1, h1, sp1, c1⟩ := $wRaw f c (M.$raw:ident - rawB)
    refine bind_totP () h1 (bind_totP _ (by simpa only [hoi] using deriveAdl_zeroOi (M.$raw:ident - rawB) s1) ?_)
    obtain ⟨s2, h2, sp2, c2⟩ := $wAdl f c1 (if M.$raw:ident - rawB = 0 then ADL_ONE else 0)
    exact ⟨(), s2, h2, sp2.trans sp1, c2⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bind_totP _ (checkedSub64_succeeds _ _ _ s hr) ?_
    rw [ite_eq_left (by simp [hoi])]
    refine bind_totP (0 : UInt64) rfl (bind_totP _ (checkedSub64_succeeds _ _ _ s (hoi ▸ Nat.le_refl _)) ?_)
    obtain ⟨s1, h1, sp1, c1⟩ := $wOi f c (M.$oi:ident - 0)
    obtain ⟨s2, h2, sp2, c2⟩ := $wRaw f c1 (M.$raw:ident - rawB)
    refine bind_totP () h1 (bind_totP () h2 (bind_totP _
      (by simpa only [hoi, UInt64.sub_zero] using deriveAdl_zeroOi (M.$raw:ident - rawB) s2) ?_))
    obtain ⟨s3, h3, sp3, c3⟩ := $wAdl f c2 (if M.$raw:ident - rawB = 0 then ADL_ONE else 0)
    exact ⟨(), s3, h3, sp3.trans (sp2.trans sp1), c3.cc rfl (by simp only [UInt64.sub_zero]) rfl rfl⟩))
theorem close_run {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (isWD : Bool)
    (hoi : (if side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ b s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB isWD else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB isWD) s
        = .ok b s' ∧ s'.stackSp = s.stackSp ∧ Ctx s0 s' d m p lp D (closeM M side rawB) H L := by
  by_cases hl : side = SIDE_LONG
  · simp only [hl, closeM, beq_self_eq_true, ↓reduceIte] at hoi hr ⊢
    close_side oiLong rawBasisLong ctx_set_Market_oiLong ctx_set_Market_rawBasisLong ctx_set_Market_adlLong
  · simp only [hl, closeM, beq_eq_false_iff_ne.mpr hl, Bool.false_eq_true, ↓reduceIte] at hoi hr ⊢
    close_side oiShort rawBasisShort ctx_set_Market_oiShort ctx_set_Market_rawBasisShort ctx_set_Market_adlShort
theorem lockRebal_zero_fst (old cap tlm : UInt64) : (lockRebal old 0 cap tlm).1 = 0 := by
  by_cases h : old = 0 <;> simp [lockRebal, h, UInt64.pos_iff_ne_zero]
private theorem settle_pre {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p
    (Core.Kernels.legPtrAt p i) D M H L) (hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort)) (hp : L.posPnl = 0) :
    ∃ s', Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M H L ∧ s'.stackSp = s.stackSp ∧
      ∀ u, Core.Kernels.syncLegMargins m p i curSlot s' = .ok () u →
        Core.Kernels.settleAndRefreshLeg d m p i curSlot true s = .ok 0 u := by
  have f := pf.leg hi
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK f c L.entryK
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 0
  refine ⟨s2, c2.cc rfl rfl rfl (hp ▸ rfl), sp2.trans sp1, fun u hu => ?_⟩
  unfold Core.Kernels.settleAndRefreshLeg
  dsimp only
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨by rw [c.rl], rfl⟩) (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr
    ⟨by rw [c.rl], rfl⟩) (bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨by rw [c.rl], rfl⟩) ?_))
  rw [ite_eq_left hc]
  have hld : loadU64 m (if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) s =
      .ok L.entryK s := by
    rw [hk, ← c.rm]
    by_cases hL : L.side = SIDE_LONG <;> simp [hL] <;> rfl
  refine bind_step hld (bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨by rw [c.rl], rfl⟩) ?_)
  simp only [gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte, hp]
  refine bind_step h1 (bind_step (rfl : Core.Kernels.realizeWinnerPnl d m p 0 s1 = .ok 0 s1) ?_)
  exact bind_step h2 (bind_step hu rfl)
theorem tot_back (base n : UInt64) (h : base.toNat + n.toNat < 2 ^ 64) :
    (if base + n ≥ n then base + n - n else 0) = base := by
  rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (u64_add_toNat_noWrap h ▸ Nat.le_add_left _ _)), UInt64.add_sub_cancel]
def clearDeadIx : ByteArray := ⟨#[IxOp.clearDeadLeg]⟩
theorem op13_clearDeadLeg_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat) (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧ (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨ (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8) (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat) (settled : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (zeroOi : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
        else (Market.readBytes m.data).oiShort) = 0) (rawFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
        else (Market.readBytes m.data).rawBasisShort).toNat) (legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat)
    (mmFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] clearDeadIx pid) = .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        f'.data.size = f.data.size ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data =
          { closeM (Market.readBytes m.data) l.side l.rawBasis with
            activeLegs := (Market.readBytes m.data).activeLegs - 1 } ∧ PortfolioHeader.readBytes f'.data =
          { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
                   totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
                   capital := h.capital + l.lockedMm, totalLockedMm := h.totalLockedMm - l.lockedMm } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg ∧ (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let metas := op17Metas dexKey mktKey pflKey
  let b : TxSlotBundle c metas [] clearDeadIx pid 3 :=
    mkStrictBundle bounds (by simp [metas, op17Metas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, op17Metas, List.map_cons,
        List.map_nil] using distinct) j.val j.isLt)
  let dp := b.dataPtr (0 : Fin 3).val
  let mp := b.dataPtr (1 : Fin 3).val
  let fp := b.dataPtr (2 : Fin 3).val
  have ⟨ndD, ndM, ndF⟩ : b.nonDup 0 = true ∧ b.nonDup 1 = true ∧ b.nonDup 2 = true := ⟨rfl, rfl, rfl⟩
  have ⟨getD, getM, getF⟩ : c.accts (b.key 0) = some d ∧ c.accts (b.key 1) = some m ∧
    c.accts (b.key 2) = some f := ⟨hd, hm, hf⟩
  obtain ⟨wD, wM, wF⟩ : metaIsWritable metas (b.key 0) = true ∧ metaIsWritable metas (b.key 1) = true ∧
      metaIsWritable metas (b.key 2) = true := by
    simp [metas, op17Metas, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ownD := owned_magic b (i := 0) ndD getD owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := 1) ndM getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := 2) ndF getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, dspan⟩ := b.lift_checkOwnedMagic ndD (by decide) ownD
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic ndM (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic ndF (by decide) ownF
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := slot_acct b getD ▸ (Nat.le_of_eq size.1.symm)
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := slot_acct b getM ▸ (Nat.le_of_eq size.2.1.symm)
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := slot_acct b getF ▸ (Nat.le_of_eq size.2.2.symm)
  have preD := slot_acct b getD ▸ Dex.readBytes_eq_read_pre b ndD ds
  have preM := slot_acct b getM ▸ Market.readBytes_eq_read_pre b ndM ms
  obtain ⟨preF, preLeg, _⟩ := slot_acct b getF ▸ portfolioLayout.readBytes_pre b (i := 2) ndF fs
  change PortfolioHeader.readBytes f.data = _ at preF
  have leg0 (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot b.sPre fp j = portfolioLayout.readSlotBytes f.data j.toNat := by
    simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm
  obtain ⟨clk, clock, clockFrame, sp⟩ := clock_sample b
  have find := find_leg_from_slots idxLt (fun j hj => (leg_read_of_frame fspan hj clockFrame).trans (leg0 j hj))
    first ⟨target.1, target.2.1⟩
  have dkey := b.lift_read_keyPtr (i := 0) ndD
  have mkey := clockFrame.readPubkey_outside (b.keyPtr_spanValid (i := 1) ndM) (off := 0) (by decide) (by simp)
  rw [u64_add_0] at mkey
  have pf : PFrame dp mp fp := ⟨dspan, mspan, fspan, b.lift_disj_data (i := 0) (j := 1) (by decide) ndD ndM ds ms,
      b.lift_disj_data (i := 0) (j := 2) (by decide) ndD ndF ds fs,
      b.lift_disj_data (i := 1) (j := 2) (by decide) ndM ndF ms fs⟩
  have f0 := pf.leg idxLt
  have c0 := (Ctx.stackOnly Ctx.init f0 clockFrame).cc preD.symm preM.symm preF.symm (leg0 idx idxLt)
  have room : MathSpecs.StackRoom clk 40 := ⟨sp ▸ by decide, sp ▸ by decide⟩
  generalize hL0 : portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  generalize hM0 : Market.readBytes m.data = M0 at *
  generalize hH0 : PortfolioHeader.readBytes f.data = H0 at *
  have hc : (L0.side != SIDE_FLAT && decide (L0.rawBasis > 0)) = true :=
    (Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr target.2.2.2.1,
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr target.2.2.2.2)⟩
  obtain ⟨s1, c1, sp1, hset⟩ := settle_pre pf idxLt c.slot c0 hc settled.1 settled.2
  obtain ⟨s2, nM, nI, hsync, sp2, a1, a2, -, c2, ⟨f1, f2⟩⟩ := sync_run pf idxLt c.slot c1
    ⟨sp1 ▸ room.1, sp1 ▸ room.2⟩ (Or.inr (Or.inr zeroOi)) mmFits imFits lockFits capFits
  generalize lockRebal L0.lockedMm nM H0.capital H0.totalLockedMm = R at *
  obtain ⟨_, s3, h3, sp3, c3⟩ := close_run f0 c2 L0.side L0.rawBasis (M0.status == STATUS_WINDDOWN) zeroOi rawFits
  obtain ⟨s4, h4, sp4, c4⟩ := ctx_set_Leg_side f0 c3 SIDE_FLAT
  obtain ⟨s5, h5, sp5, c5⟩ := ctx_set_Leg_rawBasis f0 c4 0
  obtain ⟨_, s6, h6, sp6, c6⟩ := ctx_sub_Market_activeLegs f0 c5 1
    ((closeM_fix M0 L0.side L0.rawBasis).1.symm ▸ legsLeft)
  have e1 := tot_back (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) nM (by omega)
  have e2 := tot_back (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) nI (by omega)
  have sp6' : s6.stackSp = clk.stackSp := sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))))
  obtain ⟨s7, nM2, nI2, hsync2, -, -, -, hflat, c7, ⟨g1, g2⟩⟩ := sync_run pf idxLt c.slot c6
    ⟨sp6' ▸ room.1, sp6' ▸ room.2⟩ (Or.inl rfl) (by simpa only [e1, (closeM_fix ..).2] using mmFits)
    (by simpa only [e2, (closeM_fix ..).2] using imFits) (show R.1.toNat ≤ R.2.2.toNat by omega)
    (show R.2.1.toNat + R.2.2.toNat < 2 ^ 64 by omega)
  obtain ⟨rfl, rfl⟩ := hflat rfl
  obtain ⟨s8, hfree⟩ := op17_freeLeg_total fp idx s7
  obtain ⟨w8, z8, -, o8, hh8, dd8, mm8⟩ := freeLegIfEmpty_spec pf idx idxLt _ s8 hfree
  have dispatch : Core.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () s8 := by
    rw [route_serialized bounds (by decide)]
    refine bind_step (dexMarketPortfolio_unpack b ndD ndM ndF) ?_
    dsimp only
    refine bind_step (bind_step (writable b (i := 0) ndD wD) (bind_step (writable b (i := 1) ndM wM)
      (bind_step (writable b (i := 2) ndF wF) (bind_step ownD (bind_step ownM ownF))))) ?_
    refine bind_step ((Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex preM).symm.trans
      (linked.1.trans dkey.symm), rfl⟩) (bind_step ((PortfolioHeader.require_dex_ok_iff ..).mpr
        ⟨(congrArg PortfolioHeader.dex preF).symm.trans (linked.2.trans dkey.symm), rfl⟩) ?_)
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status preM, rfl⟩) ?_
    refine bind_step (guard ((Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr)))
      (bind_step clock ?_)
    refine bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId c0.rm.symm, rfl⟩)
      (bind_step find (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market c0.rl).trans
      (target.2.2.1.trans (mkey.trans (b.lift_read_keyPtr (i := 1) ndM)).symm), rfl⟩) ?_
    refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c0.rl.symm, rfl⟩)
      (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c0.rl.symm, rfl⟩)
        (bind_step (guard hc) ?_))
    refine bind_step (hset _ hsync) ?_
    simp only [gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte]
    by_cases hb : (L0.side == SIDE_LONG) = true <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h3 ⊢ <;>
      exact bind_step h3 (bind_step h4 (bind_step h5 (bind_step h6 (bind_step hsync2 hfree))))
  have written : MemStackOr b.sPre s8 (b.inDirtyDataSlots [0, 1, 2]) := ((op17_wall_of_ctx f0 c7).trans_same
    (MemStackOr.weaken (fun _ h => Or.inr (Or.inr (Or.inr (inFieldSpans_inSpan f0.vl (by decide) h)))) w8)).weaken
      fun _ => op17_wall_slots b ndD ndM ndF ds ms fs idxLt fspan
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl written ndD getD (Nat.le_of_eq size.1.symm) wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ :=
    Market.readBytes_commitTx b rfl written ndM getM (Nat.le_of_eq size.2.1.symm) wM
  obtain ⟨f', hf', fOwn, fSz, _, fHdr, fSlots, _⟩ :=
    portfolioLayout.readBytes_commitTx b rfl written ndF getF (Nat.le_of_eq size.2.2.symm) wF
  refine ⟨s8, dispatch, ⟨d', m', f', hd', hm', hf', dOwn.trans owner.1, mOwn.trans owner.2.1,
    fOwn.trans owner.2.2, dSz, mSz, fSz, ?_, ?_, ?_, ?_, fun j hj hne => ?_⟩, fun key h1 h2 h3 => ?_⟩
  · rw [dRead, dd8, c7.rd]
  · rw [mRead, mm8, c7.rm, (closeM_fix ..).1]
  · rw [show PortfolioHeader.readBytes f'.data = PortfolioHeader.read s8 fp from fHdr, hh8, c7.rh]
    simp only [e1, e2, u64_add_0, lockRebal_zero_fst, UInt64.toNat_zero] at g1 g2 ⊢
    congr 1 <;> apply UInt64.toNat_inj.mp <;> simp only [UInt64.toNat_add, UInt64.toNat_sub] <;> omega
  · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    exact z8 (c7.rl ▸ ⟨target.1, rfl, rfl, settled.2, lockRebal_zero_fst _ _ _⟩)
  · have hjn : (UInt64.ofNat j).toNat = j := Nat.mod_eq_of_lt (by omega)
    have hjne : UInt64.ofNat j ≠ idx := fun e => hne (hjn.symm.trans (congrArg UInt64.toNat e))
    exact (fSlots j hj).trans ((o8 _ (by omega) hjne).trans ((Ctx.other_leg pf idxLt (by omega) hjne.symm c7).trans
      ((leg0 _ (by omega)).trans (by rw [hjn]))))
  · apply commitTx_not_writable_eq
    simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
      beq_false_of_ne (Ne.symm h3)]
end Op13
section Op2
open LeanSVM.Math
abbrev zeroMarket' := Market.readBytes ByteArray.empty
private theorem mw {mp : Ptr} {s0 s s' : SvmState} {R : Market} {off w : UInt64} (g : Market → Market)
    (I : Market.read s mp = R ∧ MemStackOr s0 s (inSpan mp Market.size)) (hv : SpanValid mp Market.size)
    (fit : off.toNat + w.toNat ≤ Market.size.toNat)
    (h : Market.read s' mp = g (Market.read s mp) ∧ StructMemWrites mp [⟨off, w⟩] s s') :
    Market.read s' mp = g R ∧ MemStackOr s0 s' (inSpan mp Market.size) :=
  ⟨I.1 ▸ h.1, I.2.trans_same (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact hv.inSpan_sub fit hx) h.2)⟩
private theorem mclock {mp : Ptr} {s0 s s' : SvmState} {R : Market}
    (I : Market.read s mp = R ∧ MemStackOr s0 s (inSpan mp Market.size)) (hv : SpanValid mp Market.size)
    (hsp : s.stackSp = s'.stackSp) (room : StackRoom s' 41) (al : s'.stackSp.toNat % 8 = 0) {sl : UInt64}
    (hsl : s.slot = sl) : ∃ t, Core.Kernels.getClockSlot s = .ok sl t ∧
      Market.read t mp = R ∧ MemStackOr s0 t (inSpan mp Market.size) := by
  obtain ⟨_, t, c, rfl, -⟩ := fwd_getClockSlot s (by rwa [StackRoom, hsp]) (hsp ▸ al)
  exact ⟨t, hsl ▸ coreClock_of_ok c.run, (Market.read_eq_of_memStackOr hv c.mem fun _ _ h => h).trans I.1,
    I.2.trans_same (c.mem.weaken fun _ h => h.elim)⟩
set_option hygiene false in
local macro "mset " f:ident v:term:max : tactic => do
  let rd := Lean.mkIdent (`Market ++ Lean.Name.mkSimple ("read_after_set_" ++ f.getId.toString))
  `(tactic| have I := mw (fun r => {r with $f:ident := $v}) I hvm (by decide) ($rd _ $v _ _ hvm rfl))
def cmMetas (dexKey mktKey mintKey oracleKey : Pubkey) : List TxAccMeta :=
  mkMetas [(dexKey, true), (mktKey, true), (mintKey, false), (oracleKey, false)]
/-- Validity of the CreateMarket parameters, mirroring the handler guards (trade fee 0,
no optional trailing instruction data). -/
def MarketParamsOk (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64) : Prop :=
  0 < minMm ∧ (0 < initPrice ∧ initPrice ≤ MAX_PRICE) ∧ (1 ≤ maxStaleness ∧ maxStaleness ≤ MAX_STALENESS) ∧
  (0 < mmBps ∧ mmBps < imBps ∧ imBps ≤ BPS_DEN) ∧ (liqFeeBps ≤ mmBps ∧ maxMoveBps ≤ 1500) ∧
  (let k5 := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
   let liq := liqFeeBps + (liqFeeBps * k5 + 9999) / 10000
   k5.toNat + liq.toNat < 2 ^ 64 ∧ k5 + liq ≤ mmBps ∧
   mmBps.toNat + maxMoveBps.toNat < 2 ^ 64 ∧ mmBps + maxMoveBps ≤ imBps) ∧ (0 < maxOi ∧ maxOi ≤ MAX_OI) ∧
  (maxOi.toNat * initPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat
theorem op2_initMarket_constructive
    (c : Chain) (pid dexKey mktKey mintKey oracleKey : Pubkey) (d m : ChainAcct)
    (distinct : [dexKey, mktKey, mintKey, oracleKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (downer : d.owner = pid) (mowner : m.owner = pid)
    (dsize : d.data.size = Dex.size.toNat) (msize : m.data.size = Market.size.toNat)
    (dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (fresh : byteArrayReadU32 m.data 0 = 0)
    (quote : (Dex.readBytes d.data).quoteMint = mintKey)
    (room : (Dex.readBytes d.data).nextMarketId.toNat + 1 < 2 ^ 64)
    (ix : ByteArray) (isz : 81 ≤ ix.size) (isz' : ix.size < 113)
    (op : byteArrayRead ix 0 = IxOp.createMarket)
    (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64)
    (r1 : byteArrayReadU64 ix 1 = initPrice) (r9 : byteArrayReadU64 ix 9 = imBps)
    (r17 : byteArrayReadU64 ix 17 = mmBps) (r25 : byteArrayReadU64 ix 25 = liqFeeBps)
    (r33 : byteArrayReadU64 ix 33 = 0) (r41 : byteArrayReadU64 ix 41 = maxMoveBps)
    (r49 : byteArrayReadU64 ix 49 = maxOi) (r65 : byteArrayReadU64 ix 65 = maxStaleness)
    (r73 : byteArrayReadU64 ix 73 = minMm)
    (params : MarketParamsOk initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm)
    (bounds : AgaveTxBounds c (cmMetas dexKey mktKey mintKey oracleKey) [] ix) :
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid) = .ok () t ∧
      let post := commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t
      (∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        d'.owner = pid ∧ d'.data.size = Dex.size.toNat ∧
        m'.owner = pid ∧ m'.data.size = Market.size.toNat ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          nextMarketId := (Dex.readBytes d.data).nextMarketId + 1 } ∧
        Market.readBytes m'.data = { zeroMarket' with
          magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0
          marketId := (Dex.readBytes d.data).nextMarketId
          dex := dexKey, oracleAuth := oracleKey, markPrice := initPrice
          lastOracleSlot := c.slot, maxStaleness := maxStaleness
          imBps := imBps, mmBps := mmBps, liqFeeBps := liqFeeBps, tradeFeeBps := 0
          maxMoveBps := maxMoveBps, maxOi := maxOi, adlLong := ADL_ONE, adlShort := ADL_ONE
          kLong := K_ZERO, kShort := K_ZERO, minMm := minMm, fundingCfg := 0, premiumEwma := PREM_ZERO }) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → post.accts key = c.accts key := by
  let metas := cmMetas dexKey mktKey mintKey oracleKey
  let b : TxSlotBundle c metas [] ix pid 4 :=
    mkStrictBundle bounds (by simp [metas, cmMetas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, cmMetas, mkMetas,
        List.map_cons, List.map_nil] using distinct) j.val j.isLt)
  have nd (i : Fin 4) : b.nonDup i = true := rfl
  have getD : c.accts (b.key 0) = some d := hd
  have getM : c.accts (b.key 1) = some m := hm
  obtain ⟨wD, wM⟩ : metaIsWritable metas (b.key 0) = true ∧ metaIsWritable metas (b.key 1) = true := by
    simp [metas, cmMetas, mkMetas, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ixlen := b.ixSlice_len_toNat
  have szLe : Dex.size.toNat ≤ (b.acct 0).data.size := Nat.le_of_eq (by rw [slot_acct b getD, dsize])
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := Nat.le_of_eq (by rw [slot_acct b getM, msize])
  have preD := Dex.readBytes_eq_read_pre b (nd 0) szLe
  rw [slot_acct b getD] at preD
  have hvd : SpanValid (AccountView.dataPtr (b.slotPtr 0)) Dex.size :=
    FrameAuto.slot_spanValid (FrameAuto.slot_data_span (i := ⟨0, by decide⟩) (nd _)
      (Nat.le_trans szLe (Nat.le_add_right ..))) (nd _)
  have hvm : SpanValid (AccountView.dataPtr (b.slotPtr 1)) Market.size :=
    FrameAuto.slot_spanValid (FrameAuto.slot_data_span (i := ⟨1, by decide⟩) (nd _)
      (Nat.le_trans ms (Nat.le_add_right ..))) (nd _)
  have hdm := b.lift_disj_data (i := 0) (j := 1) (by decide) (nd 0) (nd 1) szLe ms
  unfold MarketParamsOk at params
  dsimp only at params
  obtain ⟨pMm, ⟨pP1, pP2⟩, ⟨pS1, pS2⟩, ⟨pM1, pM2, pM3⟩, ⟨pL1, pL2⟩, ⟨pA, pB, pC, pD⟩, ⟨pO1, pO2⟩, pN⟩ := params
  have bsp : b.sPre.stackSp = STACK_MEM_HI := rfl
  obtain ⟨q, s1, runQ, hqv, hSp1, _⟩ := Math.mulDiv64Ceil_succeeds maxOi initPrice POS_SCALE
    b.sPre (by decide) (Nat.lt_of_le_of_lt pN (by decide)) (bsp ▸ by decide)
  have frame1 : MemStackOr b.sPre s1 (fun _ => False) := Core.Kernels.Specs.memStackOr_false_of_stack
    (WritesWithin.mulDiv64Ceil_stack_frame _ _ _ q b.sPre s1 (bsp ▸ by decide) (bsp ▸ Nat.le_refl _) runQ)
  have slot1 : s1.slot = b.sPre.slot := SvmMetaPres.slot (SvmMetaPres.mdc _ _ _) runQ
  have hlo1 : 41 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s1.stackSp.toNat % 8 = 0 := by
    rcases hSp1 with h | h <;> rw [h, bsp] <;> decide
  let D := Dex.readBytes d.data
  have rD1 : Dex.read s1 (AccountView.dataPtr (b.slotPtr 0)) = D :=
    (Dex.read_eq_of_memStackOr hvd frame1 (fun _ _ h => h)).trans preD.symm
  have hmid : Dex.get_nextMarketId (AccountView.dataPtr (b.slotPtr 0)) s1 = .ok D.nextMarketId s1 :=
    (Dex.get_nextMarketId_ok_iff ..).mpr ⟨by rw [rD1], rfl⟩
  have frD := (frame1.weaken fun _ h => h.elim).trans_same ((Dex.set_nextMarketId_memStackOr_struct _
    (D.nextMarketId + 1) s1 _ hvd rfl).weaken fun _ => WireAuto.in_dirtyData_base (dirty := [0, 1]) (i := 0)
      (by decide) (nd 0) (Nat.le_trans szLe (Nat.le_add_right ..)))
  have toDirty {S : SvmState} (f : MemStackOr _ S (inSpan (AccountView.dataPtr (b.slotPtr 1)) Market.size)) :
      MemStackOr b.sPre S (b.inDirtyDataSlots [0, 1]) := frD.trans_same (f.weaken fun _ =>
    WireAuto.in_dirtyData_base (dirty := [0, 1]) (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)))
  obtain ⟨rD2, -⟩ := Dex.read_after_set_nextMarketId _ (D.nextMarketId + 1) s1 _ hvd rfl
  rw [rD1] at rD2
  obtain ⟨⟨⟩, s3, zc, sp3, -⟩ := fwd_zeroWords (AccountView.dataPtr (b.slotPtr 1)) 0 (Market.size >>> 3)
    (s1.writeU64 (AccountView.dataPtr (b.slotPtr 0) + Dex.nextMarketIdOff) (D.nextMarketId + 1)) hvm.2
  obtain ⟨w3, -, -, -, h8, h16, h32, h64, hKey⟩ := zeroInit_all_zero_fields _ Market.size hvm (by decide) zc.run
  obtain ⟨z, hz⟩ : ∃ z, z = zeroMarket' := ⟨_, rfl⟩
  have z3 : Market.read s3 (AccountView.dataPtr (b.slotPtr 1)) = z := by
    rw [hz]
    unfold Market.read zeroMarket' Market.readBytes
    simp (discharger := decide) only [h8, h16, h32, h64, hKey]
    rfl
  have I := mw (fun _ => z) ⟨rfl, .refl _ _⟩ hvm (by decide) ⟨z3, w3⟩
  mset magic MAGIC_MARKET
  mset status STATUS_ACTIVE
  mset maxFrontBps 0
  mset marketId D.nextMarketId
  have key {S : SvmState} (f : MemStackOr _ S (inSpan (AccountView.dataPtr (b.slotPtr 1)) Market.size))
      (i : Fin 4) : readPubkey S (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
    (b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots (toDirty f) (nd i))).1
  have c0 := b.data_disj_keyPtr (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (nd _) (nd _)
    (off := Market.dexOff) (Nat.le_trans (by decide) ms)
  have I := mw (fun r => {r with dex := dexKey}) I hvm (by decide)
    (key I.2 ⟨0, by decide⟩ ▸ Market.read_after_copy_dex _ _ _ _ hvm c0.1 c0.2 rfl)
  have c3 := b.data_disj_keyPtr (i := ⟨1, by decide⟩) (j := ⟨3, by decide⟩) (nd _) (nd _)
    (off := Market.oracleAuthOff) (Nat.le_trans (by decide) ms)
  have I := mw (fun r => {r with oracleAuth := oracleKey}) I hvm (by decide)
    (key I.2 ⟨3, by decide⟩ ▸ Market.read_after_copy_oracleAuth _ _ _ _ hvm c3.1 c3.2 rfl)
  mset markPrice initPrice
  obtain ⟨t11, clk, I⟩ := mclock I hvm sp3 ⟨hlo1.1, hlo1.2.1⟩ hlo1.2.2 (zc.slotEq.trans slot1)
  mset lastOracleSlot b.sPre.slot
  mset maxStaleness maxStaleness
  mset imBps imBps
  mset mmBps mmBps
  mset liqFeeBps liqFeeBps
  mset tradeFeeBps 0
  mset maxMoveBps maxMoveBps
  mset maxOi maxOi
  mset adlLong ADL_ONE
  mset adlShort ADL_ONE
  mset kLong K_ZERO
  mset kShort K_ZERO
  mset minMm minMm
  mset fundingCfg 0
  mset premiumEwma PREM_ZERO
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl (toDirty I.2) (nd 0) getD
    (Nat.le_of_eq dsize.symm) wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl (toDirty I.2) (nd 1) getM
    (Nat.le_of_eq msize.symm) wM
  rw [← hz]
  refine ⟨_, ?_, ⟨d', m', hd', hm', dOwn.trans downer, dSz.trans dsize, mOwn.trans mowner, mSz.trans msize,
    dRead.trans ((Dex.read_eq_of_memStackOr hvd I.2 fun _ hx hy => not_inSpan_of_spansDisjoint hdm hy hx).trans
    rD2), mRead.trans I.1⟩, fun key h1 h2 => commitTx_not_writable_eq _ _ _ _ (by
      simp [cmMetas, mkMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)])⟩
  have ld {off v : UInt64} (h : byteArrayReadU64 ix off.toNat = v) (fit : off.toNat + 8 ≤ 81 := by decide) :
      loadU64 b.ixSlice.ptr off b.sPre = .ok v b.sPre :=
    (loadU64_ok_iff ..).mpr ⟨((readIxWord b off (Nat.le_trans fit isz)).trans h).symm, rfl⟩
  have ga {x : Bool} {r : Prop} [Decidable r] (hx : x = true) (hr : r) : (x && decide r) = true := by
    simp [hx, hr]
  have n113 : ¬ (b.ixSlice.len ≥ 113) := fun h => absurd (UInt64.le_iff_toNat_le.mp h)
    (show ¬ 113 ≤ b.ixSlice.len.toNat by omega)
  have nge (k : UInt64) (hk : 113 ≤ k) : ¬ (b.ixSlice.len ≥ k) := fun h => n113 (UInt64.le_trans hk h)
  rw [route_serialized bounds (by omega), op]
  change Core.SimpleOps.handleCreateMarket ACC_MEM_LO b.sPre = _
  unfold Core.SimpleOps.handleCreateMarket
  have unpack : Lifecycle.CreateMarketAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.ixSlice, b.progIdPtr) b.sPre :=
    bind_step (fwd_unpack4 b PErr.aliasedAccounts (Nat.le_refl _) (fun _ _ => rfl)).run rfl
  refine bind_step unpack (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr (ixlen ▸ isz)))) ?_)
  simp only [nge 121 (by decide), nge 123 (by decide), n113, nge 155 (by decide), nge 187 (by decide), ↓reduceIte]
  refine bind_step (writable b (i := ⟨0, by decide⟩) (nd _) wD) (bind_step (owned_magic b (i := ⟨0, by decide⟩)
    (nd _) getD downer dsize (by decide) dmagic (err := PErr.invalidMagic)) ?_)
  refine bind_step (bind_step (writable b (i := ⟨1, by decide⟩) (nd _) wM) (owned_magic b (i := ⟨1, by decide⟩)
    (nd _) getM mowner msize (by decide) fresh (err := Err.accountAlreadyInitialized))) (bind_step
    ((Dex.require_quoteMint_ok_iff ..).mpr ⟨(congrArg Dex.quoteMint preD.symm).trans
      (quote.trans (b.lift_read_keyPtr (i := ⟨2, by decide⟩) (nd _)).symm), rfl⟩) ?_)
  refine bind_step (ld r1) (bind_step (ld r9) (bind_step (ld r17) (bind_step (ld r25) (bind_step (ld r33)
    (bind_step (ld r41) (bind_step (ld r49) (bind_step (ld r65) (bind_step (ld r73) ?_))))))))
  refine bind_step rfl (bind_step rfl (bind_step (guard (decide_eq_true pMm))
    (bind_step (guard (decide_eq_true (by decide))) ?_)))
  rw [ite_eq_right (by decide : ¬ ((0 : UInt64) > 0))]
  refine bind_step (guard (ga (decide_eq_true pP1) pP2)) (bind_step (guard (ga (decide_eq_true pS1) pS2)) ?_)
  refine bind_step (guard (ga (ga (decide_eq_true pM1) pM2) pM3)) (bind_step (guard (ga (decide_eq_true pL1) pL2))
    (bind_step (fwd_checkedAdd64 _ _ _ pA).run (bind_step (fwd_checkedAdd64 _ _ _ pC).run ?_)))
  refine bind_step (guard (ga (decide_eq_true pB) pD)) (bind_step (guard (ga (ga (decide_eq_true (by decide)) pO1)
    pO2)) (bind_step (a := ()) rfl ?_))
  refine bind_step runQ (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr (hqv ▸ pN)))) ?_)
  refine bind_step hmid (bind_step (fwd_checkedAdd64 D.nextMarketId 1 s1 room).run (bind_step rfl
    (bind_step zc.run ?_)))
  iterate 7 refine bind_step rfl ?_
  refine bind_step clk ?_
  rfl
theorem op14_windDown_certified (c : Chain) (pid mktKey : Pubkey) (a : ChainAcct)
    (ha : c.accts mktKey = some a) (ho : a.owner = pid) (hs : a.data.size = Market.size.toNat)
    (hm : (Market.readBytes a.data).magic = MAGIC_MARKET) (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat +
      (Market.readBytes a.data).maxStaleness.toNat < c.slot.toNat)
    (hB : AgaveTxBounds c (windDownMetas mktKey) [] windDownIx) : let metas := windDownMetas mktKey
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [] windDownIx pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
          (matcherIxGuard : ByteArray → Prop),
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [] t) []) ∧
      (∃ a', (commitTx c metas [] t).accts mktKey = some a' ∧ a'.owner = pid ∧
        a'.data.size = Market.size.toNat ∧ Market.readBytes a'.data = { Market.readBytes a.data with
          status := STATUS_WINDDOWN }) ∧ ∀ key, key ≠ mktKey → (commitTx c metas [] t).accts key = c.accts key := by
  obtain ⟨t, disp, acct, frame⟩ := op14_startWindDown_constructive c pid mktKey a ha ho hs hm active stale hB
  let b : TxSlotBundle c (windDownMetas mktKey) [] windDownIx pid 1 :=
    mkStrictBundle hB (by simp [windDownMetas]) (fun i =>
      txAccSpecs_all_nonDup_of_nodup c (windDownMetas mktKey) [] (by simp [windDownMetas]) i.val i.isLt)
  exact ⟨t, disp, fun _ _ _ _ _ => TxCommitFrame.AgaveConstructiveStep.target_of_ok b (by simp) disp, acct, frame⟩
/-- Reachability of the wind-down trigger from an initialized Dex and a preallocated,
zero-magic, program-owned market account: Op 2 (`CreateMarket`) succeeds, a slot advance to any
`ns` strictly past `c.slot + maxStaleness` keeps the accounts, and then the permissionless Op 14
(`StartWindDown`) succeeds on the resulting chain.  Every intermediate chain is an explicit
function of `c` (`commitTx` of the actual entrypoint post-state, then a slot update). -/
theorem dex_to_windDown_reachable
    (c : Chain) (pid dexKey mktKey mintKey oracleKey : Pubkey) (d m : ChainAcct)
    (distinct : [dexKey, mktKey, mintKey, oracleKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (downer : d.owner = pid) (mowner : m.owner = pid)
    (dsize : d.data.size = Dex.size.toNat) (msize : m.data.size = Market.size.toNat)
    (dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (fresh : byteArrayReadU32 m.data 0 = 0)
    (quote : (Dex.readBytes d.data).quoteMint = mintKey)
    (room : (Dex.readBytes d.data).nextMarketId.toNat + 1 < 2 ^ 64)
    (ix : ByteArray) (isz : 81 ≤ ix.size) (isz' : ix.size < 113)
    (op : byteArrayRead ix 0 = IxOp.createMarket)
    (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64)
    (r1 : byteArrayReadU64 ix 1 = initPrice) (r9 : byteArrayReadU64 ix 9 = imBps)
    (r17 : byteArrayReadU64 ix 17 = mmBps) (r25 : byteArrayReadU64 ix 25 = liqFeeBps)
    (r33 : byteArrayReadU64 ix 33 = 0) (r41 : byteArrayReadU64 ix 41 = maxMoveBps)
    (r49 : byteArrayReadU64 ix 49 = maxOi) (r65 : byteArrayReadU64 ix 65 = maxStaleness)
    (r73 : byteArrayReadU64 ix 73 = minMm)
    (params : MarketParamsOk initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm)
    (bounds : AgaveTxBounds c (cmMetas dexKey mktKey mintKey oracleKey) [] ix)
    (ns : UInt64) (hns : c.slot.toNat + maxStaleness.toNat < ns.toNat) :
    let t1 := (Core.entrypoint ACC_MEM_LO
      (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid)).2
    let c1 := commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t1
    let c2 : Chain := { c1 with slot := ns }
    (Core.entrypoint ACC_MEM_LO
      (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid)).1 = 0 ∧
    (∃ m', c2.accts mktKey = some m' ∧ m'.owner = pid ∧ m'.data.size = Market.size.toNat ∧
      (Market.readBytes m'.data).magic = MAGIC_MARKET ∧
      (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m'.data).dex = dexKey ∧
      (Market.readBytes m'.data).lastOracleSlot.toNat + (Market.readBytes m'.data).maxStaleness.toNat
        < c2.slot.toNat) ∧
    ∃ t2, Core.entrypoint ACC_MEM_LO (serializeTx c2 (windDownMetas mktKey) [] windDownIx pid) =
        (0, t2) ∧
      ∃ a', (commitTx c2 (windDownMetas mktKey) [] t2).accts mktKey = some a' ∧
        a'.owner = pid ∧ a'.data.size = Market.size.toNat ∧
        (Market.readBytes a'.data).status = STATUS_WINDDOWN ∧
        (Market.readBytes a'.data).dex = dexKey := by
  obtain ⟨t, hdisp, ⟨d', m', hd', hm', _, _, mown, msz, _, mRead⟩, _⟩ :=
    op2_initMarket_constructive c pid dexKey mktKey mintKey oracleKey d m distinct hd hm downer
      mowner dsize msize dmagic fresh quote room ix isz isz' op initPrice imBps mmBps liqFeeBps
      maxMoveBps maxOi maxStaleness minMm r1 r9 r17 r25 r33 r41 r49 r65 r73 params bounds
  have hent := TypedChainComposition.entrypoint_of_dispatch_ok hdisp
  simp only [hent]
  have hlast : (Market.readBytes m'.data).lastOracleSlot.toNat + (Market.readBytes m'.data).maxStaleness.toNat <
      ns.toNat := mRead ▸ hns
  obtain ⟨t2, hdisp2, -, ⟨a', ha', hao, has, hread⟩, -⟩ := op14_windDown_certified
    { commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t with slot := ns } pid mktKey m' hm' mown msz
    (by rw [mRead]) (by rw [mRead]) hlast
    (agaveTxBounds_of_slot_sizes (show 1 ≤ MAX_TX_ACCOUNTS by decide) (by decide) fun _ hk => by
      rw [List.mem_singleton.mp hk, Chain.acctOrEmpty]
      simp only [hm', msz]
      decide)
  exact ⟨trivial, ⟨m', hm', mown, msz, by rw [mRead], by rw [mRead], by rw [mRead], hlast⟩, t2,
    TypedChainComposition.entrypoint_of_dispatch_ok hdisp2, a', ha', hao, has, by rw [hread], hread ▸ by rw [mRead]⟩
end Op2
end Percolator.Verify.TypedWindDownTrace
