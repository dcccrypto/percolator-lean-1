import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.AbstractInsuranceSpecsModel
import LeanSVM.Verify.CalleeLinkDepth
import LeanSVM.Verify.CpiCommitAuto

/-!
# Linked CPI into the compiled Core program (issue 176)

`linkedCore reg d fb stack linked` is the memory component of `depthCpiFullHandler reg (d + 1) fb stack linked`,
the depth-indexed linked CPI handler of `LeanSVM.Verify.CalleeLinkDepth` (the form `withDepthCpi` installs).
Every theorem assumes `reg pid = some Core.dispatch`: the registry runs the compiled Core entrypoint for the
invoked program id. Nothing is assumed about `fb` or the other registry entries. Items 1 and 4 assume nothing
about the caller memory or the invocation, item 2 assumes the premises of the contract it speaks about, and
item 3 assumes the account-info geometry and distinct resolved keys.

1. `linked_core_cpi_run`, `linked_core_cpi_handler`: a successful CPI ran `Core.dispatch` on the marshalled
   callee state, the callee saw the caller's account data and instruction bytes, the handler named by the
   caller's opcode byte ran (6/7 for `PercolatorVault`, 8/9/24/25 for `InsuranceModule`), and the proposed
   caller memory is the committed writeback of that run. Withdrawals (7, 9, 25) carry Core's guards.
2. `linked_core_withdraw_allowed`: for `WithdrawInsurance` (9) and `WithdrawBuffer` (25) the amount in the
   caller's instruction is at most the cash word of the caller's market account (meta 1). This is the first
   conjunct of `CoreWithdrawCpiContract`, under the premises of that contract only.
3. `linked_core_slot_words`: given `CpiSlotsGeom` AND distinct resolved keys (`Nodup`), caller words of a
   writable account before and after the CPI are the callee's words before and after `Core.dispatch`.
4. `linked_core_cpi_frame`: caller bytes outside the writable account infos are unchanged.

No theorem here constructs a successful CPI. With `d = 0` the nested handler rejects every CPI, so the six
transfer opcodes cannot succeed there and the statements hold vacuously for them at that depth.

## What is not proved, and why

`CoreInsDepositCpiContract`, `CoreBufDepositCpiContract` and `CoreWithdrawCpiContract` are NOT discharged
for this handler. Only the `allowed` conjunct of the two withdraw contracts is (item 2).

* Post-state conjuncts (all four opcodes). The contracts quantify over every caller memory and invocation and
  read the proposed memory at `info.dataPtr`. The writeback `commitCpiCalleeWritable` copies each writable
  info in meta order, and a successful handler run alone does not enforce disjoint caller info pointers (the
  runtime checks layout in `sysInvokeSignedC`, before the handler is called). Proving them cleanly here is
  left to future work with the geometry + distinct-key premises of item 3 and a post-state equation for the
  Core handlers on a marshalled callee state. No leaf at this revision has the second: the specifications in
  `AbstractVaultSpecs` are stated on `serializeTxWithCpi` states and assume `CpiPolicyAgave` for the nested
  token CPI, which here is `nested`, an arbitrary handler.
* Deposit `allowed` (opcodes 8 and 24, no overflow of the cash word). It reads only the pre-state, but the
  compiled check runs after the nested token CPI, and there is no callee-state frame across that CPI.
  Nothing at contract level is proved for the two deposit opcodes.
* Preservation of Core's invariants by the linked call, and any `PercolatorVault` contract: this revision
  has no Core-CPI contract proposition for the vault. For opcodes 6 and 7 the result is item 1.
-/

namespace Percolator.Verify.PromiseLinkedCoreCpi

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.CalleeLinkDepth
open Percolator Percolator.Core.VaultOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractInsuranceSpecs

/-- Callee instruction-data pointer of a marshalled CPI. -/
abbrev calleeIx (mem : UInt64 → UInt8) (inv : CpiInvocation) : Ptr :=
  afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8

/-- Callee data pointer of resolved account `i` of a marshalled CPI. -/
abbrev calleeData (mem : UInt64 → UInt8) (inv : CpiInvocation) (i : Nat) : Ptr :=
  AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i)

/-- Memory component of the depth-indexed linked handler with at least one level of budget. -/
abbrev linkedCore (reg : ProgramRegistry) (d : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey)
    (linked : List (List UInt8)) : VerifyCpiHandler :=
  fun m i => (depthCpiFullHandler reg (d + 1) fb stack linked m i).1

/-- The handler the callee `pid` itself calls for its own CPIs: one level less, `pid` pushed on the stack. -/
abbrev nested (reg : ProgramRegistry) (d : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey)
    (linked : List (List UInt8)) (pid : Pubkey) (inv : CpiInvocation) : VerifyCpiFullHandler :=
  depthCpiFullHandler reg d fb (pid :: if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack) linked

/-- One successful linked CPI into Core: `cs` is exactly the callee state marshalled from the caller's memory
    with nested handler `inner`, `cs'` the state after the compiled `Core.dispatch`, `o` the handler that ran. -/
structure CoreCpiRun (pid : Pubkey) (inner : VerifyCpiFullHandler) (linked : List (List UInt8))
    (mem proposed : UInt64 → UInt8) (inv : CpiInvocation) (cs cs' : SvmState) (o : LiveOp) : Prop where
  marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (inner m i).1) linked (fun m i => (inner m i).2) =
    some cs
  input : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen
  run : Core.dispatch ACC_MEM_LO cs = .ok () cs'
  dataBytes : ∀ (resolved : List CpiAccountInfo) (i : Nat) (hi : i < resolved.length) (spec : SerializedAccSpec),
    resolveCpiInfos mem inv = some resolved → (cpiCalleeAccSpecs mem inv)[i]? = some spec → spec.isDup = false →
    ∀ k : Nat, k < (resolved[i]'hi).dataLen.toNat →
      cs.mem (calleeData mem inv i + UInt64.ofNat k) = mem ((resolved[i]'hi).dataPtr + UInt64.ofNat k)
  ixBytes : ∀ k : Nat, k < inv.dataLen.toNat →
    cs.mem (calleeIx mem inv + UInt64.ofNat k) = mem (inv.dataPtr + UInt64.ofNat k)
  opcode : 1 ≤ inv.dataLen.toNat ∧ o.code = mem inv.dataPtr
  handler : o.handler ACC_MEM_LO cs = .ok () cs'
  collateral : o = .withdrawCollateral → CollateralSigner ACC_MEM_LO cs cs'
  insurance : o = .withdrawInsurance → InsuranceSigner ACC_MEM_LO cs cs'
  buffer : o = .withdrawBuffer → BufferSigner ACC_MEM_LO cs cs'
  writeback : proposed = commitCpiCalleeWritable mem inv cs'

/-- A marshal with linked programs and a nested return-data handler shares its memory with the default one. -/
theorem marshal_default {pid : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation} {inner : VerifyCpiHandler}
    {linked : List (List UInt8)} {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    {cs : SvmState} (hM : marshalCpiCalleeStateWith pid mem inv inner linked ret = some cs) :
    ∃ cs0, marshalCpiCalleeStateWith pid mem inv inner = some cs0 ∧ cs.mem = cs0.mem := by
  unfold marshalCpiCalleeStateWith at hM ⊢
  split at hM
  · rename_i hb
    cases hM
    rw [hb]
    exact ⟨_, rfl, rfl⟩
  · cases hM

variable {reg : ProgramRegistry} {pid : Pubkey} {d : Nat} {fb inner : VerifyCpiFullHandler}
  {stack : List Pubkey} {linked : List (List UInt8)} {mem proposed : UInt64 → UInt8} {inv : CpiInvocation}

/-- A successful linked CPI into Core executed the compiled `Core.dispatch` on the marshalled accounts,
    opcode and instruction bytes, and proposes exactly the committed writeback of that run. -/
theorem linked_core_cpi_run (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed)) :
    isIndirectReentrancy inv stack pid = false ∧
      ∃ cs cs' o, CoreCpiRun pid (nested reg d fb stack linked pid inv) linked mem proposed inv cs cs' o := by
  have hKey : memReadPubkey mem inv.progKeyPtr = pid := isProgInv_eq_of_both ⟨rfl, rfl, rfl, rfl⟩ hProg
  obtain ⟨hNoR, cs, cs', hM, hRun, hProp, -⟩ :=
    depthCpiFullHandler_callee_ok reg d fb stack linked mem proposed inv Core.dispatch (hKey ▸ hReg) hOk
  rw [hKey] at hNoR hM
  obtain ⟨cs0, hM0, hMem0⟩ := marshal_default hM
  have hv := LinkedCpiAuto.validSerializedInput_of_mem_eq hMem0 (marshalCpiCalleeState_valid_input hM0)
  obtain ⟨o, _, _, _, _, hp, hop, hH, hC, hI, _, hB⟩ := core_outflow_ops_exhaustive.2 hRun
  obtain ⟨_, _, _, _, _, _, hp', hLen, _⟩ := dispatch_ok_exists_op hRun
  rw [hv.parseIxOnly_valid] at hp hp'
  cases hp
  cases hp'
  have hBytes : ∀ k : Nat, k < inv.dataLen.toNat →
      cs.mem (calleeIx mem inv + UInt64.ofNat k) = mem (inv.dataPtr + UInt64.ofNat k) :=
    fun k hk => (congrFun hMem0 _).trans (marshalCpiCalleeState_ix_byte hM0 hk)
  replace hLen : 1 ≤ inv.dataLen.toNat := hLen
  have h0 : cs.mem (calleeIx mem inv) = mem inv.dataPtr := by simpa [u64_add_0] using hBytes 0 (by omega)
  have hData : ∀ (resolved : List CpiAccountInfo) (i : Nat) (hi : i < resolved.length) (spec : SerializedAccSpec),
      resolveCpiInfos mem inv = some resolved → (cpiCalleeAccSpecs mem inv)[i]? = some spec → spec.isDup = false →
      ∀ k : Nat, k < (resolved[i]'hi).dataLen.toNat →
        cs.mem (calleeData mem inv i + UInt64.ofNat k) = mem ((resolved[i]'hi).dataPtr + UInt64.ofNat k) := by
    intro resolved i hi spec hRes hs hnd k hk
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hs
    exact (congrFun hMem0 _).trans (marshalCpiCalleeState_data_byte hM0 hRes hi hnd hk)
  exact ⟨hNoR, cs, cs', o, hM, hv, hRun, hData, hBytes, ⟨hLen, hop.symm.trans h0⟩, hH, hC, hI,
    hB, hProp⟩

/-- Withdraw opcodes and the market cash word each one debits. -/
def WithdrawOp (op : UInt8) (off : UInt64) : Prop :=
  (op = IxOp.withdrawInsurance ∧ off = MktOff.insurance) ∨ (op = IxOp.withdrawBuffer ∧ off = MktOff.buffer)

theorem word_of_bytes {m1 m2 : UInt64 → UInt8} {p1 p2 off : UInt64}
    (h : ∀ k : Nat, k < 8 → m1 (p1 + UInt64.ofNat (off.toNat + k)) = m2 (p2 + UInt64.ofNat (off.toNat + k))) :
    memReadU64 m1 (p1 + off) = memReadU64 m2 (p2 + off) :=
  CpiCommitAuto.memReadU64_eq_of_8bytes_ptrs fun k hk => by
    have hb := h k hk
    rwa [UInt64.ofNat_add, UInt64.ofNat_toNat, ← u64_add_assoc, ← u64_add_assoc] at hb

theorem code_inj {o p : LiveOp} (h : o.code = p.code) : o = p := by
  revert h
  cases o
  all_goals cases p
  all_goals decide

/-- The opcode byte the caller wrote selects the compiled handler that ran: for the Core CPIs of
    `InsuranceModule` (8, 9, 24, 25) and `PercolatorVault` (6, 7), `p.handler` is the named `VaultOps` handler. -/
theorem linked_core_cpi_handler (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed)) (p : LiveOp)
    (hOp : mem inv.dataPtr = p.code) :
    ∃ cs cs', CoreCpiRun pid (nested reg d fb stack linked pid inv) linked mem proposed inv cs cs' p := by
  obtain ⟨-, cs, cs', _, run⟩ := linked_core_cpi_run hReg hProg hOk
  cases code_inj (run.opcode.2.trans hOp)
  exact ⟨cs, cs', run⟩

/-- The callee's amount word and market word are the caller's: instruction bytes `1..9` and the data of the
    account resolved for meta 1, which the strict seven-account parse placed in callee slot 1. -/
theorem callee_words {cs cs' : SvmState} {o : LiveOp} (run : CoreCpiRun pid inner linked mem proposed inv cs cs' o)
    {dex subject auth dest mint vault tok : AccountView} {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (hU : VaultTransferAccs.unpack ACC_MEM_LO cs = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) cs)
    (hLen : inv.dataLen = 9) {info : CpiAccountInfo} (hInfo : cpiMetaInfo mem inv 1 = some info)
    {off : UInt64} (hOff : off.toNat + 8 ≤ info.dataLen.toNat) :
    cs.readU64 (ix.ptr + 1) = memReadU64 mem (inv.dataPtr + 1) ∧
      cs.readU64 (subject.dataPtr + off) = memReadU64 mem (info.dataPtr + off) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hp, hPure⟩ := (bind_ok_iff ..).mp hU
  obtain ⟨-, h7, -, rfl, -, -, -, -, -, rfl, -, -, hNd, -⟩ := run.input.parseStrict7_ok hp
  obtain ⟨hTup, -⟩ := (pure_ok_iff ..).mp hPure
  cases hTup
  cases hRes : resolveCpiInfos mem inv with
  | none => simp [cpiCalleeAccSpecs, hRes] at h7
  | some resolved =>
    have hl := cpiCalleeAccSpecs_length hRes
    have hr : 1 < resolved.length := by omega
    have hm : 1 < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by
      rw [decodeCpiMetas_length, ← resolveCpiInfos_length hRes]
      exact hr
    have hGet := resolveCpiInfos_getElem hRes hm hr
    simp only [cpiMetaInfo, List.getElem?_eq_getElem hm, Option.bind_some, hGet, Option.some.injEq] at hInfo
    subst hInfo
    have h9 : inv.dataLen.toNat = 9 := congrArg UInt64.toNat hLen
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    exact ⟨word_of_bytes (off := 1) fun k hk => run.ixBytes (1 + k) (by omega),
      word_of_bytes fun k hk => run.dataBytes resolved 1 hr _ hRes (List.getElem?_eq_getElem (by omega)) hNd
        (off.toNat + k) (by omega)⟩

/-- `WithdrawInsurance` (9) and `WithdrawBuffer` (25) through the linked handler: the compiled Core guard
    `amount <= cash` holds on the caller's own instruction and market words. This is the `allowed` conjunct
    of `CoreWithdrawCpiContract` for the real handler, with that contract's premises and nothing else. -/
theorem linked_core_withdraw_allowed {op : UInt8} {off : UInt64} (hW : WithdrawOp op off)
    (hReg : reg pid = some Core.dispatch)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed))
    (hProg : isProgInv pid mem inv) (hLen : inv.dataLen = 9) (hOp : mem inv.dataPtr = op)
    {info : CpiAccountInfo} (hInfo : cpiMetaInfo mem inv 1 = some info)
    (hSz : MktOff.size.toNat ≤ info.dataLen.toNat) :
    Kit.debit.allowed (memReadU64 mem (info.dataPtr + off)) (memReadU64 mem (inv.dataPtr + 1)) := by
  rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := linked_core_cpi_handler hReg hProg hOk .withdrawInsurance hOp
    obtain ⟨_, _, _, _, _, _, _, _, _, hU, -, -, -, -, hLe, -⟩ := run.insurance rfl
    obtain ⟨hA, hC⟩ := callee_words run hU hLen hInfo (off := MktOff.insurance) (Nat.le_trans (by decide) hSz)
    exact hC ▸ hA ▸ UInt64.le_iff_toNat_le.mp hLe
  · obtain ⟨_, _, run⟩ := linked_core_cpi_handler hReg hProg hOk .withdrawBuffer hOp
    obtain ⟨_, _, _, _, _, _, _, _, _, hU, -, -, -, -, hLe, -⟩ := run.buffer rfl
    obtain ⟨hA, hC⟩ := callee_words run hU hLen hInfo (off := MktOff.buffer) (Nat.le_trans (by decide) hSz)
    exact hC ▸ hA ▸ UInt64.le_iff_toNat_le.mp hLe

/-- Under the account-info geometry `geom` (as produced by `CpiSlotsGeom.of_expected`) AND distinct resolved keys
    `hNd`, every word of a writable resolved account `i` is the caller's word on entry to the callee and the
    callee's word in the proposed memory. A caller-side statement about such a word is therefore a statement
    about the compiled `Core.dispatch` run from `cs` to `cs'`. -/
theorem linked_core_slot_words (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed))
    {resolved : List CpiAccountInfo} {views : List AccountView} (hRes : resolveCpiInfos mem inv = some resolved)
    (hNd : (resolved.map (cpiInfoKey mem)).Nodup) (geom : CpiCommitAuto.CpiSlotsGeom resolved views)
    {i : Nat} (hi : i < resolved.length) (hWr : cpiMetaAllowsWrite mem inv (resolved[i]'hi) = true) :
    ∃ cs cs' o, CoreCpiRun pid (nested reg d fb stack linked pid inv) linked mem proposed inv cs cs' o ∧
      ∀ off : UInt64, off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat →
        cs.readU64 (calleeData mem inv i + off) = memReadU64 mem ((resolved[i]'hi).dataPtr + off) ∧
        memReadU64 proposed ((resolved[i]'hi).dataPtr + off) = cs'.readU64 (calleeData mem inv i + off) := by
  obtain ⟨-, cs, cs', o, run⟩ := linked_core_cpi_run hReg hProg hOk
  have hGet : (cpiCalleeAccSpecs mem inv)[i]? = some ((cpiCalleeAccSpecsOf mem inv resolved)[i]'(by
      rw [cpiCalleeAccSpecsOf_length]
      exact hi)) := by
    simp only [cpiCalleeAccSpecs, hRes]
    exact List.getElem?_eq_getElem _
  refine ⟨cs, cs', o, run, fun off hOff => ⟨?_, ?_⟩⟩
  · rw [← memReadU64_eq_readU64]
    exact word_of_bytes fun k hk => run.dataBytes resolved i hi _ hRes hGet
      (CpiCommitAuto.specs_nonDup_of_nodup hNd i hi) (off.toNat + k) (by omega)
  · rw [run.writeback]
    exact CpiCommitAuto.commitCpiCalleeWritable_slot_data_u64 hRes hNd geom hi hWr hOff

/-- Caller bytes outside every writable info's owner, length, data and lamports fields are unchanged. -/
theorem linked_core_cpi_frame (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed)) (x : UInt64)
    (hOut : ∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpanNat info.ownerPtr 32 x ∧ ¬ inSpanNat (info.infoPtr + 16) 8 x ∧
      ¬ inSpanNat (info.lamportsPtr + 8) 8 x ∧ ¬ inSpanNat info.dataPtr info.dataLen.toNat x ∧
      ¬ inSpan info.lamportsPtr 8 x) : proposed x = mem x := by
  obtain ⟨-, _, cs', _, run⟩ := linked_core_cpi_run hReg hProg hOk
  rw [run.writeback]
  exact commitCpiCalleeWritable_preserves_outside mem inv cs' x (fun i hi hw => (hOut i hi hw).1)
    (fun i hi hw => (hOut i hi hw).2.1) (fun i hi hw => (hOut i hi hw).2.2.1) (fun i hi hw => (hOut i hi hw).2.2.2.1)
    (fun i hi hw => (hOut i hi hw).2.2.2.2)

end Percolator.Verify.PromiseLinkedCoreCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseLinkedCoreCpi."
