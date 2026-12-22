import LeanSVM.Verify.StrictInput
import LeanSVM.Verify.HandlerCertified
import LeanSVM.Verify.HandlerCpiWriteback
import Percolator.Verify.InsuranceContract
import LeanSVM.Verify.ExitInput
/-
  Percolator.Verify.PromiseInsBufDelayedExitFwd (#200 G3, #203)
  Compiled forward liveness of the queued-exit flow of `InsuranceModule` for insurance (`kind = 0`) and buffer
  (`kind = 1`) pools, over any chain and `LocalTxSetup`, as committed `ConstructiveExitAuto.ExitStep`s of
  `InsuranceModule.dispatch`, using `ExitViewAuto`. Account bytes are read through the typed views
  `InsReceipt` / `InsPool` / `Market` and the handlers' own `InsRecOff` / `InsPoolOff` / `MktOff` accessors, and each
  receipt postcondition is one record equation:
    1. `ins_buf_cancel_exists`: `CancelWithdraw` commits for the receipt owner and clears any queued request.
    2. `ins_buf_request_withdraw_exists`: `RequestWithdraw` commits the request, its slots and its exit cap.
    3. `ins_buf_request_matures_after_delay`: the request's `ExitStep`, then a wait of the delay opens the timer gate.
    4. `ins_buf_cancel_and_rerequest_exists`: the cancel `ExitStep` followed by the re-request `ExitStep` (`S99`).
  Pool and market accounts may be longer than their layouts (`≥ InsPoolOff.size`, `≥ MktOff.size`).
  `PromiseInsBufWithdrawCpi.delayed_settlement_of_ledger` connects the committed request and wait to the linked payout.
-/
import Percolator.Verify.TypedCertifiedInsuranceModule
import Percolator.Verify.PromiseDelayedExitFwdKit

namespace Percolator.Verify.PromiseInsBufDelayedExitFwd
open LeanSVM.Verify.ExitViewAuto (Funded)

open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.InsuranceModule Percolator.Verify.PromiseDelayedExitFwdKit
open LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.TypedCertifiedInsuranceModule (dispatch_eq_of_opcode)
open Percolator.Insurance.Proofs
open LeanSVM.Verify.CheckedDispatch (OpcodeInput)

view_write wr_pending InsReceipt.read InsReceipt.size InsRecOff.pendingWithdrawShares pending
  InsReceipt.set_pending_succeeds
view_write wr_unlock InsReceipt.read InsReceipt.size InsRecOff.withdrawUnlockSlot unlock InsReceipt.set_unlock_succeeds
view_write wr_start InsReceipt.read InsReceipt.size InsRecOff.startSlot startSlot InsReceipt.set_startSlot_succeeds
view_write wr_request InsReceipt.read InsReceipt.size InsRecOff.withdrawRequestSlot requestSlot
  InsReceipt.set_requestSlot_succeeds
view_write wr_cap InsReceipt.read InsReceipt.size InsRecOff.exitCapPayout exitCap InsReceipt.set_exitCap_succeeds

open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.HandlerCpiWriteback (words_apply_other byteArrayReadU64_patch_disjoint)

section Aliases

open StrictInput CheckedDispatch Percolator.Verify.TypedCertifiedInsuranceModule
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A repeated key among the accounts of Op 5 or Op 4, which are all the accounts that these entries accept. -/
def QueueAlias (ms : List TxAccMeta) (ix : ByteArray) : Prop :=
  (byteArrayRead ix 0 = 5 ∧ ms.length = 2 ∧ Aliased 2 ms) ∨
  (byteArrayRead ix 0 = 4 ∧ ms.length = 4 ∧ Aliased 4 ms)

/-- A repeated key returns the alias error before checking a signature, reading the clock or writing a receipt. -/
theorem alias_error (bounds : AgaveTxBounds c ms sg ix) (alias : QueueAlias ms ix) :
    Rejects InsuranceModule.dispatch c ⟨pid, ms, sg⟩ ix PErr.aliasedAccounts := by
  intro sp
  have hv := Contract.stack_input sp (bounds.valid_input pid)
  rcases alias with ⟨tag, n, dup⟩ | ⟨tag, n, dup⟩
  · refine (dispatch_eq_of_opcode (opcode bounds tag (by decide) pid sp)).trans ?_
    change cancelEntry ACC_MEM_LO _ = _
    rw [CancelRun.cancelEntry_eq, exactly_run (pid := pid) bounds (by exact rfl), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact bind_error (VerifiedHandler.parsePrefixStrict_reject_alias 2 _ hv dup (by omega))
  · refine (dispatch_eq_of_opcode (opcode bounds tag (by decide) pid sp)).trans ?_
    change requestEntry ACC_MEM_LO _ = _
    rw [RequestRun.requestEntry_eq, exactly_run (pid := pid) bounds (by exact rfl), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact bind_error (VerifiedHandler.parsePrefixStrict_reject_alias 4 _ hv dup (by omega))

/-- More accounts than Op 5 or Op 4 names are refused before anything else is read. -/
theorem extra_error (bounds : AgaveTxBounds c ms sg ix)
    (extra : (byteArrayRead ix 0 = 5 ∧ 2 < ms.length) ∨ (byteArrayRead ix 0 = 4 ∧ 4 < ms.length)) :
    Rejects InsuranceModule.dispatch c ⟨pid, ms, sg⟩ ix Err.invalidArgument := by
  intro sp
  rcases extra with ⟨tag, n⟩ | ⟨tag, n⟩
  · refine (dispatch_eq_of_opcode (opcode bounds tag (by decide) pid sp)).trans ?_
    change cancelEntry ACC_MEM_LO _ = _
    rw [CancelRun.cancelEntry_eq, exactly_run (pid := pid) bounds (by exact rfl), ite_eq_right (by omega),
      ite_eq_left n]
  · refine (dispatch_eq_of_opcode (opcode bounds tag (by decide) pid sp)).trans ?_
    change requestEntry ACC_MEM_LO _ = _
    rw [RequestRun.requestEntry_eq, exactly_run (pid := pid) bounds (by exact rfl), ite_eq_right (by omega),
      ite_eq_left n]

theorem alias_rollback (bounds : AgaveTxBounds c ms sg ix) (alias : QueueAlias ms ix) :
    executeChainTxn c pid InsuranceModule.dispatch ms sg ix = c :=
  (alias_error (pid := pid) bounds alias).rollback

open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CertifiedAdmissibility
theorem alias_checked (bounds : AgaveTxBounds c ms sg ix) (alias : QueueAlias ms ix)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {x : Input} {sp : UInt64} (ptr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x (serializeTxSp c ms sg ix pid sp)) :
    CheckedCursorMachineOutcome art x PErr.aliasedAccounts (serializeTxSp c ms sg ix pid sp) :=
  (alias_error (pid := pid) bounds alias).checked (by decide) ptr obs

end Aliases

variable {P : AgavePolicy} {pid pool receipt owner mkt : Pubkey} {c : Chain} {ix : ByteArray} {sg : List Pubkey}

local macro "slot!" : term => `(by simp [cancelMetas])

variable {q : QueueShape}

open StrictInput
section Cancellation

local notation "cm" => cancelMetas receipt owner q
local notation "cs" => Scope.mk pid (cancelMetas receipt owner q) sg
local notation "cK" => cancelContract c pid receipt owner sg ix q
local notation "en" => Contract.Enabled (fun _ _ => False) (cancelContract c pid receipt owner sg ix q) cs
  (Chain.acctOrEmpty c)

abbrev cancelEntry (S : Prefix 2 c cm sg ix pid) (sp : UInt64) : SvmState :=
  { S.slots.sPre with stackSp := sp }

theorem clock_at {s : SvmState} (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0) :
    ∃ w, TxExecState (fun _ => False) LeanSVM.getClockSlot s s.slot w :=
  let ⟨_, w, run, value, _⟩ := SplExitAuto.clock_plain s room align
  ⟨w, value ▸ run⟩

/-- A record that a declared handler wrote: the clock was read first, then the words were stored. -/
def Stored {len : UInt64} {α β : Type} {k : Nat} (u : DslEvent.UpdateEv (Fin k) len α β) (x : Query.Inputs (Fin k))
    (slot : UInt64) (p : Ptr) (s t : SvmState) : Prop :=
  ∃ w, MemStackOr s w (fun _ => False) ∧ u.WrittenEv x slot p w t

/-- All signer and writable patterns, with distinct required keys. Trailing accounts disable the contract. -/
theorem cancel_record {ms : List TxAccMeta} (S : Prefix 2 c ms sg ix pid)
    (count : 2 ≤ ms.length) (tag : byteArrayRead ix 0 = 5) {sp : UInt64}
    (room : StackRoom { S.slots.sPre with stackSp := sp } 41) (align : sp.toNat % 8 = 0) :
    Verified (cancelModel c pid ms sg ix count) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } (InsuranceModule.dispatch ACC_MEM_LO)
      (dirtyData S.slots [⟨0, by omega⟩])
      (Stored cancel.toUpdateEv (Query.inputs c ms sg ix pid (VerifiedHandler.prefixIndex 2 count)) c.slot
        (S.slots.dataPtr 0) S.slots.sPre) := by
  obtain ⟨w, time⟩ : ∃ w, TxExecState (fun _ => False) LeanSVM.getClockSlot { S.slots.sPre with stackSp := sp }
      c.slot w := clock_at room align
  have v := cancel.verify_prefix CancelRun.cancel_safe CancelRun.cancel_bounded S PErr.aliasedAccounts sp c.slot
    count time
  have v := exact_verified (tooMany := Err.invalidArgument) (pid := pid) S.bounds (by exact rfl) (by decide) count v
  have route : InsuranceModule.dispatch ACC_MEM_LO { S.slots.sPre with stackSp := sp } =
      CheckedDispatch.exactly 2 (cancel.entry LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument ACC_MEM_LO
        { S.slots.sPre with stackSp := sp } :=
    (dispatch_eq_of_opcode (opcode S.bounds tag (by decide) pid sp)).trans
      (congrFun (congrFun CancelRun.cancelEntry_eq _) _)
  refine ⟨by
    rw [route]
    exact v.valid, fun ok => ?_⟩
  obtain ⟨r, t, run, seen⟩ := v.forward ok
  exact ⟨r, t, { run with run := route.trans run.run }, w, time.mem, seen⟩

theorem cancel_verified (S : Prefix 2 c cm sg ix pid) (tag : byteArrayRead ix 0 = 5)
    {sp : UInt64} (room : StackRoom (cancelEntry S sp) 41) (align : sp.toNat % 8 = 0) :
    Verified (cK) (fun _ _ => False) cs c (cancelEntry S sp)
      (InsuranceModule.dispatch ACC_MEM_LO) (dirtyData S.slots [⟨0, slot!⟩]) fun t =>
      InsReceipt.read t (S.slots.dataPtr 0) = { recOf c receipt with
        pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  have checked := cancel_record S slot! tag (sp := sp) room align
  refine ⟨checked.valid, fun ok => ?_⟩
  obtain ⟨r, t, run, u, before, after⟩ := checked.forward ok
  refine ⟨r, t, run, ?_⟩
  obtain ⟨pair, eval⟩ := (update_enabled CancelRun.cancel_safe).mp (exact_enabled.mp ok).2
  have size := ((cancel_enabled S.bounds (cancel_eval.mp eval).1).mp ok).2.2.2.2.1
  unfold DslEvent.UpdateEv.WrittenEv at after
  rw [eval, (cancel_eval.mp eval).2.2.2.2] at after
  have span := (S.facts 0 slot! (by decide)).spanValid (w := InsReceipt.size) (Nat.le_of_eq size.symm)
  have pre : InsReceipt.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0)) = recOf c receipt :=
    (S.facts 0 slot! (by decide)).readStruct (svm_codec InsReceipt) (Nat.le_of_eq size.symm)
  have frame : MemStackOr (Contract.writeWords (S.slots.dataPtr 0) u (CancelRun.cancelWords c.slot)) t
      (fun _ => False) := fun i _ => congrFun after.1 i
  refine (InsReceipt.read_eq_of_memStackOr span frame fun _ _ h => h).trans ?_
  simp only [Contract.writeWords, TxSlotBundle.dataPtr,
    wr_start span, wr_cap span, wr_unlock span, wr_request span,
    wr_pending span, InsReceipt.read_eq_of_memStackOr span before fun _ _ h => h, pre]

theorem cancel_refines (S : Prefix 2 c cm sg ix pid) (tag : byteArrayRead ix 0 = 5) :
    (cK).Outcome (fun _ _ => False) cs c
      (Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid InsuranceModule.dispatch cm sg ix).accts :=
  Contract.refines (prog := InsuranceModule.dispatch) (ix := ix)
    (cancel_verified S tag (sp := STACK_MEM_HI) (S.room (by decide)) (by decide)).valid

open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.ProgramMachine LeanSVM.Verify.CertifiedProgramAuto
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedCertifiedInsuranceModule

/-- The pinned insurance binary commits the contract or returns a nonzero code and rolls back.
    Validation uses the runtime stack directly. No cross-stack agreement is assumed. -/
theorem cancel_checked (S : Prefix 2 c cm sg ix pid) (tag : byteArrayRead ix 0 = 5)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {x : Input} {sp : UInt64} (ptr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x (serializeTxSp c cm sg ix pid sp))
    (room : 41 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0) :
    Contract.CheckedResult art x (cK) (fun _ _ => False) cs c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata x z →
      (z.retCode == 0) = Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre) ∧
      Contract.machineAccounts c cs z = (executeChainTxn c pid InsuranceModule.dispatch cm sg ix).accts := by
  have checked : Contract.CheckedResult art x (cK) (fun _ _ => False) cs c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact (cancel_verified S tag (sp := sp) room align).valid
  exact ⟨checked, fun _ halt => checked.agrees (cancel_refines S tag) halt⟩

theorem packet_of {ix : ByteArray} (tag : byteArrayRead ix 0 = 5) : 1 ≤ ix.size := by
  refine Nat.pos_of_ne_zero fun zero => ?_
  rw [byteArrayRead, dite_eq_right (by omega)] at tag
  exact absurd tag (by decide)

/-- **CancelWithdraw liveness**: for the receipt owner with an open request, compiled `dispatch` commits and clears
    the queued request (pending shares, request slot, unlock slot, exit cap) and restarts the risk clock at the current
    slot. -/
theorem ins_buf_cancel_exists (S : LocalTxSetup c (cancelMetas receipt owner q) sg ix pid) (signed : P.Signed sg)
    (funded : Funded c (cancelMetas receipt owner q))
    (auth : owner ∈ sg) (tag : byteArrayRead ix 0 = 5) (own : (c.acctOrEmpty receipt).owner = pid)
    (size : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat)
    (magic : (recOf c receipt).magic = MAGIC_INS_RECPT) (mine : (recOf c receipt).owner = owner)
    (asked : (recOf c receipt).pending ≠ 0) (alone : q.extra = [] := by rfl)
    (wr : q.receipt = true := by rfl) :
    ∃ t, ExitStep P pid InsuranceModule.dispatch S [⟨0, slot!⟩] t ∧
      recOf (commitTx c (cancelMetas receipt owner q) sg t) receipt = { recOf c receipt with
        pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  have funds : (c.acctOrEmpty receipt).lamports ≠ 0 := funded ⟨0, slot!⟩ (S.metaWritable ⟨0, slot!⟩ wr)
  have ok : en := (cancel_enabled S.bounds (packet_of tag)).mpr
    ⟨alone, S.metaWritable ⟨0, slot!⟩ wr, auth, own, size, magic, mine, asked, funds⟩
  have ex := cancel_verified (Prefix.ofLocal 2 S) tag (sp := STACK_MEM_HI) (S.room (by decide)) (stack_aligned S)
  obtain ⟨t, p, q⟩ := exists_exit_step_of_txExecution (P := P) S signed
    (ex.forward ok) (Prefix.dirty S) (by
      simp only [List.mem_singleton, forall_eq]
      exact S.metaWritable _ wr) funded
  exact ⟨t, p, (post_view p ⟨0, slot!⟩ receipt (svm_codec InsReceipt) (Nat.le_of_eq size.symm) rfl wr).trans
    q⟩

end Cancellation

local macro "rslot!" : term => `(by simp [requestMetas])
local notation "σ" S:max => TxSlotBundle.sPre (Prefix.slots S)
local notation "dp" S:max i:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) i)
section Requests
local notation "RM" => requestMetas pool receipt owner mkt q

local notation "rs" => Scope.mk pid (requestMetas pool receipt owner mkt q) sg
local notation "rc" => requestContract c pid pool receipt owner mkt sg ix q
local notation "args" => requestInput c pid pool receipt owner mkt sg ix q
abbrev entry (S : Prefix 4 c RM sg ix pid) (sp : UInt64) : SvmState := { S.slots.sPre with stackSp := sp }

open LeanSVM.Verify.CheckedDispatch

/-- The dispatcher runs the declared handler for Op 4. -/
theorem request_dispatch {ms : List TxAccMeta} (S : Prefix 4 c ms sg ix pid) (tag : byteArrayRead ix 0 = 4)
    (sp : UInt64) : InsuranceModule.dispatch ACC_MEM_LO { S.slots.sPre with stackSp := sp } =
      requestEntry ACC_MEM_LO { S.slots.sPre with stackSp := sp } :=
  dispatch_eq_of_opcode (StrictInput.opcode S.bounds tag (by decide) pid sp)

/-- All signer and writable patterns, with distinct required keys. Trailing accounts disable the contract. -/
theorem request_record {ms : List TxAccMeta} (S : Prefix 4 c ms sg ix pid) (count : 4 ≤ ms.length)
    (tag : byteArrayRead ix 0 = 4) {sp : UInt64}
    (room : StackRoom { S.slots.sPre with stackSp := sp } 41) (align : sp.toNat % 8 = 0) :
    Verified (requestModel c pid ms sg ix count) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } (InsuranceModule.dispatch ACC_MEM_LO)
      (dirtyData S.slots [⟨1, by omega⟩])
      (Stored request.toUpdateEv (Query.inputs c ms sg ix pid (VerifiedHandler.prefixIndex 4 count)) c.slot
        (S.slots.dataPtr 1) S.slots.sPre) := by
  obtain ⟨w, time⟩ : ∃ w, TxExecState (fun _ => False) LeanSVM.getClockSlot { S.slots.sPre with stackSp := sp }
      c.slot w := clock_at room align
  have v := request.verify_prefix RequestRun.request_safe RequestRun.request_bounded S PErr.aliasedAccounts sp c.slot
    count time
  have v := exact_verified (tooMany := Err.invalidArgument) (pid := pid) S.bounds (by exact rfl) (by decide) count v
  have route : InsuranceModule.dispatch ACC_MEM_LO { S.slots.sPre with stackSp := sp } =
      CheckedDispatch.exactly 4 (request.entry LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument
        ACC_MEM_LO { S.slots.sPre with stackSp := sp } :=
    (request_dispatch S tag sp).trans (congrFun (congrFun RequestRun.requestEntry_eq _) _)
  refine ⟨by
    rw [route]
    exact v.valid, fun ok => ?_⟩
  obtain ⟨r, t, run, seen⟩ := v.forward ok
  exact ⟨r, t, { run with run := route.trans run.run }, w, time.mem, seen⟩

theorem request_verified (S : Prefix 4 c RM sg ix pid) (tag : byteArrayRead ix 0 = 4)
    {sp : UInt64} (room : StackRoom (entry S sp) 41) (align : sp.toNat % 8 = 0) :
    Verified (rc) (fun _ _ => False) rs c (entry S sp) (InsuranceModule.dispatch ACC_MEM_LO)
      (dirtyData S.slots [⟨1, rslot!⟩])
      (Stored request.toUpdateEv args c.slot (S.slots.dataPtr 1) S.slots.sPre) :=
  request_record S rslot! tag room align

/-- All outcomes with the four required accounts, including short instructions, overflow and stale markets. -/
theorem request_refines (S : Prefix 4 c RM sg ix pid) (tag : byteArrayRead ix 0 = 4) :
    (rc).Outcome (fun _ _ => False) rs c (Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO (σ S)))
      (executeChainTxn c pid InsuranceModule.dispatch RM sg ix).accts :=
  Contract.refines (prog := InsuranceModule.dispatch) (ix := ix)
    (request_verified S tag (sp := STACK_MEM_HI) (S.room (by decide)) (by decide)).valid

open LeanSVM.Compiler LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Verify.CertifiedProgramAuto

/-- At the actual entry stack the pinned insurance binary realizes the same request contract. -/
theorem request_checked (S : Prefix 4 c RM sg ix pid) (tag : byteArrayRead ix 0 = 4)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {x : Input} {sp : UInt64} (ptr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x (serializeTxSp c RM sg ix pid sp))
    (room : 41 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0) :
    Contract.CheckedResult art x (rc) (fun _ _ => False) rs c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata x z →
      (z.retCode == 0) = Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre) ∧
      Contract.machineAccounts c rs z = (executeChainTxn c pid InsuranceModule.dispatch RM sg ix).accts := by
  have checked : Contract.CheckedResult art x (rc) (fun _ _ => False) rs c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact (request_verified S tag (sp := sp) room align).valid
  exact ⟨checked, fun _ halt => checked.agrees (request_refines S tag) halt⟩

theorem request_forward (S : Prefix 4 c RM sg ix pid)
    (R : RequestReady c pid pool receipt owner mkt ix) (auth : owner ∈ sg) (idle : (recOf c receipt).pending = 0)
    (wr : metaIsWritable RM receipt = true) (alone : q.extra = []) :
    TxExecution (dirtyData S.slots [⟨1, rslot!⟩]) (InsuranceModule.dispatch ACC_MEM_LO) S.slots.sPre fun _ t =>
      InsReceipt.read t (S.slots.dataPtr 1) = requested c pool mkt ix (recOf c receipt) := by
  have v := request_verified S R.tag (sp := STACK_MEM_HI) (S.room (by decide)) (by decide)
  obtain ⟨r, t, run, w, before, after⟩ := v.forward ((request_enabled S.bounds R).mpr ⟨alone, wr, auth, idle⟩)
  obtain ⟨ev, eval⟩ := price S.bounds R auth idle wr
  unfold DslEvent.UpdateEv.WrittenEv at after
  rw [eval] at after
  have mem := after.1
  have span := (S.facts 1 rslot! (by decide)).spanValid (w := InsReceipt.size) (Nat.le_of_eq R.recSize.symm)
  have pre : InsReceipt.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 1)) = recOf c receipt :=
    (S.facts 1 rslot! (by decide)).readStruct (svm_codec InsReceipt) (Nat.le_of_eq R.recSize.symm)
  refine ⟨r, t, run, ?_⟩
  have frame : MemStackOr (Contract.writeWords (S.slots.dataPtr 1) w
      (requestFields (requested c pool mkt ix (recOf c receipt)))) t (fun _ => False) := fun i _ => congrFun mem i
  refine (InsReceipt.read_eq_of_memStackOr span frame fun _ _ h => h).trans ?_
  simp only [requestFields, queueFields, Contract.writeWords, TxSlotBundle.dataPtr,
    wr_cap span, wr_unlock span, wr_request span, wr_pending span,
    InsReceipt.read_eq_of_memStackOr span before fun _ _ h => h, pre]
  rfl

/-- **RequestWithdraw liveness** (insurance and buffer pools): for the receipt owner with no pending request and
    `0 < req ≤ shares`, compiled `dispatch` commits the request, its request slot, unlock slot and exit cap. -/
theorem ins_buf_request_withdraw_exists (S : LocalTxSetup c RM sg ix pid) (signed : P.Signed sg) (auth : owner ∈ sg)
    (funded : Funded c RM)
    (R : RequestReady c pid pool receipt owner mkt ix) (idle : (recOf c receipt).pending = 0)
    (alone : q.extra = [] := by rfl) (wr : q.receipt = true := by rfl) :
    ∃ t, ExitStep P pid InsuranceModule.dispatch S [⟨1, rslot!⟩] t ∧
      recOf (commitTx c RM sg t) receipt = requested c pool mkt ix (recOf c receipt) := by
  obtain ⟨t, p, q⟩ := exists_exit_step_of_txExecution (P := P) S signed
    (request_forward (Prefix.ofLocal 4 S) R auth idle (S.metaWritable ⟨1, rslot!⟩ wr) alone) (Prefix.dirty S) (by
      simp only [List.mem_singleton, forall_eq]
      exact S.metaWritable _ wr) funded
  exact ⟨t, p, (post_view p ⟨1, rslot!⟩ receipt (svm_codec InsReceipt) (Nat.le_of_eq R.recSize.symm) rfl wr).trans q⟩

/-- **A queued request matures by waiting**: the request's `ExitStep`, then a slot advance of `withdrawDelaySlots`
    (a legal wait), leaves the pending shares at an unlock slot the clock has reached (`Withdraw`'s timer gate). -/
theorem ins_buf_request_matures_after_delay (S : LocalTxSetup c RM sg ix pid) (signed : P.Signed sg) (auth : owner ∈ sg)
    (funded : Funded c RM)
    (R : RequestReady c pid pool receipt owner mkt ix) (idle : (recOf c receipt).pending = 0)
    (alone : q.extra = [] := by rfl) (wr : q.receipt = true := by rfl) :
    ∃ t c', ExitStep P pid InsuranceModule.dispatch S [⟨1, rslot!⟩] t ∧
      c' = advanceSlot (commitTx c RM sg t) (c.slot + (poolOf c pool).delay) ∧ c.slot.toNat ≤ c'.slot.toNat ∧
      recOf c' receipt = requested c pool mkt ix (recOf c receipt) ∧
      0 < (recOf c' receipt).pending ∧ (recOf c' receipt).unlock ≤ c'.slot :=
  PromiseDelayedExitFwdKit.request_matures_of_step
    (ins_buf_request_withdraw_exists (P := P) S signed auth funded R idle alone wr)
    (fun _ _ => rfl) R.slotFit R.pos rfl

variable {flags : QueueShape}
local notation "CM" => cancelMetas receipt owner flags

/-- **Cancel and re-request liveness** (`S99`): for an open request, the receipt owner's `CancelWithdraw`
    commits and clears it (`ExitStep` at `S₁`), after which a fresh `RequestWithdraw` commits from the cancelled
    chain in the same slot (`ExitStep` at the transported setup `S₂'`). -/
theorem ins_buf_cancel_and_rerequest_exists {ix₁ : ByteArray}
    (S₁ : LocalTxSetup c CM sg ix₁ pid) (S₂ : LocalTxSetup c RM sg ix pid)
    (fc : Funded c CM) (fr : Funded c RM)
    (signed : P.Signed sg) (auth : owner ∈ sg) (tag : byteArrayRead ix₁ 0 = 5)
    (R : RequestReady c pid pool receipt owner mkt ix) (asked : (recOf c receipt).pending ≠ 0)
    (ac : flags.extra = [] := by rfl) (ar : q.extra = [] := by rfl)
    (wc : flags.receipt = true := by rfl) (wr : q.receipt = true := by rfl) :
    ∃ t₁ t₂, ExitStep P pid InsuranceModule.dispatch S₁ [⟨0, slot!⟩] t₁ ∧
      ∃ S₂' : LocalTxSetup (commitTx c CM sg t₁) RM sg ix pid,
        RequestReady (commitTx c CM sg t₁) pid pool receipt owner mkt ix ∧
        (recOf (commitTx c CM sg t₁) receipt).pending = 0 ∧
        ExitStep P pid InsuranceModule.dispatch S₂' [⟨1, rslot!⟩] t₂ ∧
        recOf (commitTx (commitTx c CM sg t₁) RM sg t₂) receipt =
          requested c pool mkt ix { recOf c receipt with
            pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  obtain ⟨t₁, p₁, q₁⟩ := ins_buf_cancel_exists (P := P) S₁ signed fc auth tag R.recOwn R.recSize R.recMagic R.mine
    asked ac wc
  have nP : pool ≠ receipt := S₂.key_ne (i := ⟨0, rslot!⟩) (j := ⟨1, rslot!⟩) (Fin.ne_of_val_ne Nat.zero_ne_one)
  have nM : mkt ≠ receipt :=
    S₂.key_ne (i := ⟨3, rslot!⟩) (j := ⟨1, rslot!⟩) (Fin.ne_of_val_ne (by decide : (3 : Nat) ≠ 1))
  have vP := p₁.view pool fun h => nP (List.mem_singleton.mp h)
  have vM := p₁.view mkt fun h => nM (List.mem_singleton.mp h)
  have sh := p₁.shape receipt
  have R₁ : RequestReady (commitTx c CM sg t₁) pid pool receipt owner mkt ix := by
    cases R
    constructor
    case recFunded => exact fr.after p₁.toLocalStepPost ⟨1, rslot!⟩ (S₂.metaWritable ⟨1, rslot!⟩ wr)
    all_goals try simp only [requestCash, matching, poolOf, mktOf, vP, vM, q₁, sh.owner, sh.size]
    all_goals assumption
  obtain ⟨t₂, p₂, q₂⟩ := ins_buf_request_withdraw_exists (P := P) (p₁.chain.setup S₂) signed auth
    (fr.after p₁.toLocalStepPost) R₁ (by rw [q₁]) ar wr
  refine ⟨t₁, t₂, p₁, _, R₁, by rw [q₁], p₂, q₂.trans ?_⟩
  rw [q₁]
  unfold requested requestCash matching poolOf mktOf
  rw [vP, vM]
  rfl

end Requests

section CloseReceipt

open LeanSVM.Verify.CheckedDispatch
local notation "cm" => cancelMetas receipt owner q
local notation "cs" => Scope.mk pid (cancelMetas receipt owner q) sg
local notation "cargs" => closeInput c pid receipt owner sg ix q
local notation "cc" => closeContract c pid receipt owner sg ix q

private theorem close_required (S : Prefix 2 c cm sg ix pid) (i : ClosePos) :
    S.slots.nonDup (closeIndex q i) = true := by
  apply S.full
  cases i
  all_goals simp [closeIndex]

/-- `CloseReceipt` (Op 3): validated clock-free account closure via `Query.Close.verifySlots`. -/
theorem close_verified (S : Prefix 2 c cm sg ix pid) (tag : byteArrayRead ix 0 = 3) (sp : UInt64) :
    Verified (cc) (fun _ _ => False) cs c (cancelEntry S sp) (InsuranceModule.dispatch ACC_MEM_LO)
      (Query.Close.dirty S.slots ⟨0, slot!⟩ ⟨1, slot!⟩)
      (closeAction.Written cargs 0 (S.slots.slotPtr 0) (S.slots.slotPtr 1) S.slots.sPre) := by
  refine Query.Close.verifySlots closeAction close_layout close_bounded S.slots (closeIndex q)
    (close_required S) sp 0 (fwd_pure _ 0) ?_
  have op := StrictInput.opcode S.bounds tag (by decide) pid sp
  dsimp only
  rw [show InsuranceModule.dispatch ACC_MEM_LO (cancelEntry S sp) =
      handleCloseReceipt ACC_MEM_LO (cancelEntry S sp) from dispatch_eq_of_opcode op]
  unfold handleCloseReceipt
  rw [bind_ok (parsePair S.slots sp PErr.aliasedAccounts slot! S.full)]
  apply congrArg (fun p => closeAction.runNoClock p (cancelEntry S sp))
  congr 1
  funext i
  cases i
  all_goals rfl

/-- All outcomes of `CloseReceipt` (Op 3) refine `closeContract`, including short instructions and overflow. -/
theorem close_refines (S : Prefix 2 c cm sg ix pid) (tag : byteArrayRead ix 0 = 3) :
    (cc).Outcome (fun _ _ => False) cs c
      (Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid InsuranceModule.dispatch cm sg ix).accts :=
  Contract.refines (prog := InsuranceModule.dispatch) (ix := ix)
    (close_verified S tag STACK_MEM_HI).valid

/-- When `CloseReceipt` is enabled, outer transaction commit reaps the receipt account to `none`. -/
theorem close_step_reaped (S : Prefix 2 c cm sg ix pid) (tag : byteArrayRead ix 0 = 3)
    (ok : ∃ fs, closeAction.eval cargs 0 = .ok fs) :
    (executeChainTxn c pid InsuranceModule.dispatch cm sg ix).accts receipt = none := by
  have out := close_refines S tag
  have en : (cc).Enabled (fun _ _ => False) cs c.acctOrEmpty :=
    (Query.Close.enabled closeAction close_layout (c := c) (ms := cm) (sg := sg) (ix := ix)
      (pid := pid) (closeIndex q) 0).mpr ok
  cases h : Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre)
  · rw [h] at out
    exact Bool.noConfusion (out.1.mpr en)
  · rw [h] at out
    rw [out.2]
    exact close_reaped ok

/-- When `CloseReceipt` succeeds and the destination remains funded, `owner` receives the exact
    rent lamports of `receipt` while its data and metadata stay unchanged. -/
theorem close_rent_reclaimed (S : Prefix 2 c cm sg ix pid) (tag : byteArrayRead ix 0 = 3)
    (ok : ∃ fs, closeAction.eval cargs 0 = .ok fs)
    (live : (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports ≠ 0) :
    (executeChainTxn c pid InsuranceModule.dispatch cm sg ix).accts owner =
      some { c.acctOrEmpty owner with
        lamports := (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports } := by
  have out := close_refines S tag
  have en : (cc).Enabled (fun _ _ => False) cs c.acctOrEmpty :=
    (Query.Close.enabled closeAction close_layout (c := c) (ms := cm) (sg := sg) (ix := ix)
      (pid := pid) (closeIndex q) 0).mpr ok
  cases h : Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre)
  · rw [h] at out
    exact Bool.noConfusion (out.1.mpr en)
  · rw [h] at out
    rw [out.2]
    exact close_credit ok live

/-- When `receipt` and `owner` are aliased (`receipt = owner`), `CloseReceipt` rejects with
    `PErr.aliasedAccounts` and leaves the chain unchanged. -/
theorem close_alias (bounds : AgaveTxBounds c (cancelMetas owner owner q) sg ix)
    (tag : byteArrayRead ix 0 = 3) :
    Rejects InsuranceModule.dispatch c ⟨pid, cancelMetas owner owner q, sg⟩ ix PErr.aliasedAccounts ∧
    executeChainTxn c pid InsuranceModule.dispatch (cancelMetas owner owner q) sg ix = c := by
  have dup : Aliased 2 (cancelMetas owner owner q) := by simp [Aliased, cancelMetas]
  have rej : Rejects InsuranceModule.dispatch c ⟨pid, cancelMetas owner owner q, sg⟩ ix PErr.aliasedAccounts := by
    intro sp
    have hv := Contract.stack_input sp (bounds.valid_input pid)
    refine (dispatch_eq_of_opcode (opcode bounds tag (by decide) pid sp)).trans ?_
    change handleCloseReceipt ACC_MEM_LO _ = _
    unfold handleCloseReceipt
    exact bind_error (pair hv dup (by simp [cancelMetas]) _)
  exact ⟨rej, rej.rollback⟩

/-- `CloseReceipt` preserves `LedgerFunds` across receipt reaping for any non-SPL program ID. -/
theorem close_step_ledger (S : Prefix 2 c cm sg ix pid) (tag : byteArrayRead ix 0 = 3)
    (token : pid ≠ splTokenProgId) (initial : LedgerFunds c) :
    LedgerFunds (executeChainTxn c pid InsuranceModule.dispatch cm sg ix) :=
  close_ledger (close_refines S tag) token initial

open LeanSVM.Compiler LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Verify.CertifiedProgramAuto
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedCertifiedInsuranceModule

/-- At the actual entry stack the pinned insurance binary realizes `closeContract`. -/
theorem close_checked (S : Prefix 2 c cm sg ix pid) (tag : byteArrayRead ix 0 = 3)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {x : Input} {sp : UInt64} (ptr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x (serializeTxSp c cm sg ix pid sp)) :
    Contract.CheckedResult art x (cc) (fun _ _ => False) cs c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata x z →
      (z.retCode == 0) = Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre) ∧
      Contract.machineAccounts c cs z = (executeChainTxn c pid InsuranceModule.dispatch cm sg ix).accts := by
  have checked : Contract.CheckedResult art x (cc) (fun _ _ => False) cs c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact (close_verified S tag sp).valid
  exact ⟨checked, fun _ halt => checked.agrees (close_refines S tag) halt⟩

end CloseReceipt

section WithdrawZero

open LeanSVM.Verify.CheckedDispatch
open scoped LeanSVM.Verify.Query
variable {dex dest mint vault token core : Pubkey} {w : WithdrawShape}

local notation "wm" => withdrawMetas pool receipt owner dex mkt dest mint vault token core w
local notation "ws" => Scope.mk pid (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) sg
local notation "wargs" => withdrawInput c pid pool receipt owner dex mkt dest mint vault token core sg ix w
local notation "wact" => withdrawAction (InsPool.kind (poolOf c pool))
local notation "wc" => withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault token core sg ix w

private abbrev wEntry (S : Prefix 10 c wm sg ix pid) (sp : UInt64) : SvmState :=
  { S.slots.sPre with stackSp := sp }

private theorem withdraw_required (S : Prefix 10 c wm sg ix pid) (i : WithdrawPos) :
    S.slots.nonDup (withdrawIndex w i) = true := by
  apply S.full
  cases i
  all_goals simp [withdrawIndex]

private theorem withdraw_peek (S : Prefix 10 c wm sg ix pid) (sp : UInt64) :
    TxExecState (fun _ => False) (peekPoolKind ACC_MEM_LO) (wEntry S sp) (poolOf c pool).kind (wEntry S sp) := by
  have hv := Contract.stack_input sp S.slots.validInput
  have facts := Query.decodeSlots S.slots (l := 0) (withdrawIndex w) (withdraw_required S)
    (t := wEntry S sp) (MemStackOr.refl _ _) (Nat.zero_le _)
  have dl : S.slots.sPre.readU64 (accPtr ACC_MEM_LO S.slots.specs 0 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty pool).data.size :=
    (S.slots.slot_info (S.full ⟨0, by simp [withdrawMetas]⟩ (by simp))).2.2.2.2.2.2.1
  have count : decide (UInt64.ofNat S.slots.specs.length ≥ 1) = true := by
    refine decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, TxSlotBundle.specs, txAccSpecs_length]
    simp [withdrawMetas]
  have len : (UInt64.ofNat (c.acctOrEmpty pool).data.size).toNat = (c.acctOrEmpty pool).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 ⟨pool, w.pool⟩ (by simp [withdrawMetas]))
  apply fwd_of_eq
  unfold peekPoolKind
  rw [bind_ok hv.parseIxOnly_valid]
  dsimp only
  rw [bind_ok (fwd_dataLen ..).run]
  rw [Contract.stack64, dl]
  simp only [count, Bool.true_and, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, len]
  split
  · exact facts.byte .pool InsPoolOff.poolKind (by
      change InsPoolOff.poolKind.toNat + 1 ≤ (UInt64.ofNat (c.acctOrEmpty pool).data.size).toNat
      rwa [len])
  rename_i short
  have zero : (poolOf c pool).kind = 0 := dite_eq_right short
  rw [zero]
  rfl

/-- Routing opcode-2 `InsuranceModule.dispatch` directly into `(withdrawAction kind).run getClockSlot`. -/
theorem withdraw_route (S : Prefix 10 c wm sg ix pid) (tag : byteArrayRead ix 0 = 2) (sp : UInt64) :
    InsuranceModule.dispatch ACC_MEM_LO (wEntry S sp) =
      (wact).run InsuranceModule.getClockSlot (Query.slotCursor S.slots (withdrawIndex w)) (wEntry S sp) := by
  have op := StrictInput.opcode S.bounds tag (by decide) pid sp
  have hv := Contract.stack_input sp S.slots.validInput
  have h10 : 10 ≤ S.slots.specs.length := by simp [TxSlotBundle.specs, withdrawMetas, txAccSpecs_length]
  have count : decide (UInt64.ofNat S.slots.specs.length ≥ 10) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr
    (((UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt hv.lenLt64)).symm ▸ h10))
  obtain ⟨parse, nc⟩ := TypedInsCpiForward.fwd_parse10_valid hv h10
  have nd (j : Nat) (hj : j < 10) : InsuranceModule.requireNonDup (S.slots.slotPtr j) (wEntry S sp) =
      .ok () (wEntry S sp) := by
    have := hv.requireNonDup_at (k := j) (Nat.lt_of_lt_of_le hj h10)
      (S.slots.hNonDup ⟨j, Nat.lt_of_lt_of_le hj (by simp [withdrawMetas])⟩ (S.full _ hj))
      PErr.aliasedAccounts
    exact this
  refine Eq.trans (show _ = handleWithdraw ACC_MEM_LO (wEntry S sp) from dispatch_eq_of_opcode op) ?_
  unfold handleWithdraw
  rw [bind_ok (withdraw_peek S sp).run]
  rw [handleWithdrawK_eq]
  refine (bind_ok parse).trans ?_
  dsimp only
  refine (bind_ok (require_succeeds _ _ _ count)).trans ?_
  iterate 9 refine (bind_ok (nc _ (by decide))).trans ?_
  iterate 10 refine (bind_ok (nd _ (by decide))).trans ?_
  apply congrArg (fun p => (wact).run InsuranceModule.getClockSlot p (wEntry S sp))
  congr 1
  funext i
  cases i
  all_goals rfl

/-- On any reaped market (`c.accts mkt = none`), `withdrawAction.eval` forces `payout = 0`
    for both queued (`delay > 0`) and instant (`delay = 0`) pools (#234). -/
theorem withdraw_reaped_zero (reaped : c.accts mkt = none) (v : WithdrawRead) (res : WithdrawPlan)
    (fs₁ fs₂ : Contract.Words) (ok : (wact).eval wargs c.slot = .ok (v, res, fs₁, fs₂)) :
    res.payout = 0 := by
  obtain ⟨_, hRead, hComp, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp ok
  svm_query_ok [withdrawAction, withdrawQuery, queryIsTokenProg] at hRead
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ins, hins, hEq⟩ := hRead
  have hIns0 : ins = 0 := by
    have hSz : ((wargs).acct .mkt).data.size = 0 := by
      simp [withdrawInput, Query.inputs, withdrawMetas, withdrawIndex, Chain.acctOrEmpty, reaped]
    unfold Query.branch at hins
    rw [hSz] at hins
    have hShort : ¬ (UInt64.ofNat 0 ≥ MktOff.size) := by decide
    simp only [hShort, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, Query.pure, Except.ok.injEq] at hins
    exact hins.symm
  have hvIns : v.ins = 0 := by
    cases hEq
    exact hIns0
  dsimp only [withdrawAction, withdrawCompute, withdrawComputeSpec] at hComp
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit] at hComp
  obtain ⟨_, capLimit, _, livePayout, hLive, _, _, hPlan⟩ := hComp
  have hL0 : livePayout = 0 := by
    simp only [Query.Scalar.mulDiv, hvIns, UInt64.toNat_zero, Nat.mul_zero, Nat.zero_div] at hLive
    split at hLive
    · exact (Except.ok.inj hLive).symm
    · cases hLive
  subst hL0 hPlan
  simp [mkWithdrawPlan]

/-- Validated zero-payout `Withdraw` (`CpiUpdate2.verify_local`): covers forward zero-payout burn
    on a reaped/mismatched market (#234) and instant (`delay = 0`) pools. -/
theorem withdraw_zero_verified (S : Prefix 10 c wm sg ix pid) (tag : byteArrayRead ix 0 = 2)
    {sp : UInt64} (room : StackRoom (wEntry S sp) 41) (align : sp.toNat % 8 = 0)
    (zero : ∀ v res fs₁ fs₂, (wact).eval wargs c.slot = .ok (v, res, fs₁, fs₂) → res.payout = 0) :
    (wc).Validates (fun _ _ => False) ws c (InsuranceModule.dispatch ACC_MEM_LO (wEntry S sp)) := by
  refine (wact).verify_local (withdraw_layout _) (withdraw_bounded _) S.slots (withdrawIndex w)
    (withdraw_required S) sp c.slot ((fwd_clock_of InsuranceModule.getClockSlot) _ room align).1
    (withdraw_route S tag sp) ?_
  intro v res fs₁ fs₂ ok
  have h0 := zero v res fs₁ fs₂ ok
  dsimp only [withdrawAction, withdrawAfter]
  rw [h0]
  simp only [show ¬ ((0 : UInt64) > 0) from by decide, ↓reduceIte]
  obtain ⟨t, hLog, hMem⟩ := Contract.logged EVT_INS_WITHDRAW v.burn 0 res.newTotSh v.ins _
  exact ⟨t, hLog.run, hMem⟩

/-- All outcomes of a zero-payout `Withdraw` (including reaped markets and instant pools) refine
    `withdrawLocalContract`. -/
theorem withdraw_zero_refines (S : Prefix 10 c wm sg ix pid) (tag : byteArrayRead ix 0 = 2)
    (zero : ∀ v res fs₁ fs₂, (wact).eval wargs c.slot = .ok (v, res, fs₁, fs₂) → res.payout = 0) :
    (wc).Outcome (fun _ _ => False) ws c
      (Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid InsuranceModule.dispatch wm sg ix).accts :=
  Contract.refines (prog := InsuranceModule.dispatch) (ix := ix)
    (withdraw_zero_verified S tag (sp := STACK_MEM_HI) (S.room (by decide)) (by decide) zero)

/-- Explicit unfolded transaction-level success iff for zero-payout `Withdraw`, composing
    `withdraw_zero_refines` with `withdraw_enabled` for both instant (`delay = 0`) and delayed
    (`delay > 0`) pools as well as reaped markets. -/
theorem withdraw_zero_enabled_iff (S : Prefix 10 c wm sg ix pid) (tag : byteArrayRead ix 0 = 2)
    (zero : ∀ v res fs₁ fs₂, (wact).eval wargs c.slot = .ok (v, res, fs₁, fs₂) → res.payout = 0) :
    Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre) = true ↔
      WithdrawEnabled c wm sg ix pid pool receipt owner dex mkt dest mint vault token core :=
  (withdraw_zero_refines S tag zero).1.trans (withdraw_enabled S)

/-- Zero-payout `Withdraw` preserves `LedgerFunds` via `CpiUpdate2.ledger_local`. -/
theorem withdraw_zero_ledger (S : Prefix 10 c wm sg ix pid) (tag : byteArrayRead ix 0 = 2)
    (zero : ∀ v res fs₁ fs₂, (wact).eval wargs c.slot = .ok (v, res, fs₁, fs₂) → res.payout = 0)
    (token : pid ≠ splTokenProgId) (initial : LedgerFunds c) :
    LedgerFunds (executeChainTxn c pid InsuranceModule.dispatch wm sg ix) :=
  (wact).ledger_local (withdrawIndex w) c.slot
    (withdraw_zero_verified S tag (sp := STACK_MEM_HI) (S.room (by decide)) (by decide) zero)
    token initial

/-- When `(withdrawCompute v c.slot).eval` rejects with `IErr.minPayoutNotMet`, Op 2 `InsuranceModule.dispatch`
    returns `IErr.minPayoutNotMet` and `executeChainTxn` leaves the chain unchanged. -/
theorem handleWithdrawK_rejects_below_minPayout (S : Prefix 10 c wm sg ix pid)
    (tag : byteArrayRead ix 0 = 2) (hLen : 9 ≤ ix.size) (v : WithdrawRead)
    (hRead : (withdrawQuery (poolOf c pool).kind).eval wargs = .ok v)
    (hMin : (withdrawCompute v c.slot).eval = .error IErr.minPayoutNotMet) :
    (∃ t, InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre = .err IErr.minPayoutNotMet t) ∧
    executeChainTxn c pid InsuranceModule.dispatch wm sg ix = c := by
  have hEval : (wact).eval wargs c.slot = .error IErr.minPayoutNotMet := by
    have hNotLt : ¬ (wargs).ix.size < (9 : UInt64).toNat := Nat.not_lt.mpr hLen
    unfold Query.CpiUpdate2.eval
    simp only [hNotLt, ↓reduceIte, Bind.bind, Except.bind, withdrawAction, hRead, hMin]
  have hTime := ((fwd_clock_of InsuranceModule.getClockSlot) (wEntry S STACK_MEM_HI)
    (S.room (by decide)) (by decide : STACK_MEM_HI.toNat % 8 = 0)).1.run
  obtain ⟨t, hRun⟩ := (wact).run_error (withdraw_bounded _) (x := wargs)
    (p := Query.slotCursor S.slots (withdrawIndex w)) S.slots.ixSlice_len_toNat
    (Query.decodeSlots (t := wEntry S STACK_MEM_HI) S.slots (withdrawIndex w)
      (withdraw_required S) (fun _ _ => rfl)) hTime hEval
  have hDisp : InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre = .err IErr.minPayoutNotMet t := by
    have hPre : wEntry S STACK_MEM_HI = S.slots.sPre := rfl
    rw [← hPre, withdraw_route S tag STACK_MEM_HI]
    exact hRun
  refine ⟨⟨t, hDisp⟩, ?_⟩
  unfold executeChainTxn
  change (match InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre with
    | .ok () sPost => commitTx c wm sg sPost
    | .err _ _ => c) = c
  rw [hDisp]

open LeanSVM.Compiler LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Verify.CertifiedProgramAuto
open Percolator.Verify.TypedCertifiedInsuranceModule

/-- At the actual entry stack the pinned insurance binary realizes `withdrawLocalContract`
    whenever `withdrawAction.eval` forces `payout = 0` (including reaped markets and instant pools). -/
theorem withdraw_zero_checked (S : Prefix 10 c wm sg ix pid) (tag : byteArrayRead ix 0 = 2)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {x : Input} {sp : UInt64} (ptr : x.ptr = ACC_MEM_LO)
    (room : StackRoom (wEntry S sp) 41) (align : sp.toNat % 8 = 0)
    (zero : ∀ v res fs₁ fs₂, (wact).eval wargs c.slot = .ok (v, res, fs₁, fs₂) → res.payout = 0)
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x (serializeTxSp c wm sg ix pid sp)) :
    Contract.CheckedResult art x (wc) (fun _ _ => False) ws c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata x z →
      (z.retCode == 0) = Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre) ∧
      Contract.machineAccounts c ws z = (executeChainTxn c pid InsuranceModule.dispatch wm sg ix).accts := by
  have checked : Contract.CheckedResult art x (wc) (fun _ _ => False) ws c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact withdraw_zero_verified S tag room align zero
  exact ⟨checked, fun _ halt => checked.agrees (withdraw_zero_refines S tag zero) halt⟩

theorem patch_u32_disjoint {ba : ByteArray} {off p : Nat} {v : UInt64}
    (hFit : p + 4 ≤ ba.size) (hDisj : p + 4 ≤ off ∨ off + 8 ≤ p) :
    byteArrayReadU32 (patch ba off (u64ToLeBytes v)) p = byteArrayReadU32 ba p := by
  have hLen8 : (u64ToLeBytes v).length = 8 := rfl
  have hB : ∀ j < 4, byteArrayRead (patch ba off (u64ToLeBytes v)) (p + j) = byteArrayRead ba (p + j) := by
    intro j hj
    have hlt : p + j < ba.size := by omega
    rw [patch_byte hlt]
    rcases hDisj with hL | hR
    · rw [ite_eq_right (by omega)]
      simp [byteArrayRead, hlt]
    · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega), Option.getD_none]
      simp [byteArrayRead, hlt]
  unfold byteArrayReadU32
  have hB0 : byteArrayRead (patch ba off (u64ToLeBytes v)) p = byteArrayRead ba p := hB 0 (by decide)
  have hB1 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 1) = byteArrayRead ba (p + 1) := hB 1 (by decide)
  have hB2 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 2) = byteArrayRead ba (p + 2) := hB 2 (by decide)
  have hB3 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 3) = byteArrayRead ba (p + 3) := hB 3 (by decide)
  rw [hB0, hB1, hB2, hB3]

theorem patch_pk_disjoint {ba : ByteArray} {off p : Nat} {v : UInt64}
    (hFit : p + 32 ≤ ba.size) (hDisj : p + 32 ≤ off ∨ off + 8 ≤ p) :
    byteArrayReadPubkey (patch ba off (u64ToLeBytes v)) p = byteArrayReadPubkey ba p := by
  unfold byteArrayReadPubkey
  rw [byteArrayReadU64_patch_disjoint (by omega) (by omega),
    byteArrayReadU64_patch_disjoint (by omega) (by omega),
    byteArrayReadU64_patch_disjoint (by omega) (by omega),
    byteArrayReadU64_patch_disjoint (by omega) (by omega)]

/-- Composed #234 reaped-market escape hatch: on a reaped market (`c.accts mkt = none`), an LP
    can burn all remaining receipt shares to `0` via zero-payout Op 2 (`Withdraw`), and then
    immediately execute Op 3 (`CloseReceipt`) on the resulting chain to reap the receipt account
    to `none` and reclaim its full rent lamports to `owner`, preserving `LedgerFunds` end-to-end. -/
theorem reaped_market_burn_and_close
    (reaped : c.accts mkt = none)
    (S1 : Prefix 10 c wm sg ix pid) (tag1 : byteArrayRead ix 0 = 2)
    (en1 : (wc).Enabled (fun _ _ => False) ws c.acctOrEmpty)
    (fullBurn : ixReq ix = (recOf c receipt).shares)
    (hPidTok : pid ≠ splTokenProgId) (initial : LedgerFunds c) :
    let c1 := executeChainTxn c pid InsuranceModule.dispatch wm sg ix
    Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S1.slots.sPre) = true ∧
    (recOf c1 receipt).shares = 0 ∧
    (c1.acctOrEmpty receipt).lamports = (c.acctOrEmpty receipt).lamports ∧
    LedgerFunds c1 ∧
    ∀ {q : QueueShape} {sg2 : List Pubkey} {ix2 : ByteArray}
      (S2 : Prefix 2 c1 (cancelMetas receipt owner q) sg2 ix2 pid),
      byteArrayRead ix2 0 = 3 → 1 ≤ ix2.size → receipt ≠ owner →
      metaIsWritable (cancelMetas receipt owner q) receipt = true →
      metaIsWritable (cancelMetas receipt owner q) owner = true →
      owner ∈ sg2 →
      (c1.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty receipt).lamports.toNat < 2 ^ 64 →
      let c2 := executeChainTxn c1 pid InsuranceModule.dispatch (cancelMetas receipt owner q) sg2 ix2
      Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S2.slots.sPre) = true ∧
      c2.accts receipt = none ∧
      c2.accts owner = some { c1.acctOrEmpty owner with
        lamports := (c1.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports } ∧
      LedgerFunds c2 := by
  have zero : ∀ v res fs₁ fs₂, (wact).eval wargs c.slot = .ok (v, res, fs₁, fs₂) → res.payout = 0 :=
    withdraw_reaped_zero reaped
  have out1 := withdraw_zero_refines S1 tag1 zero
  have hSucc1 : Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S1.slots.sPre) = true := out1.1.mpr en1
  let c1 := executeChainTxn c pid InsuranceModule.dispatch wm sg ix
  have hAccts1 : c1.accts = (wc).commit ws c := by
    have h2 := out1.2
    rw [hSucc1] at h2
    exact h2
  have hLedger1 : LedgerFunds c1 := withdraw_zero_ledger S1 tag1 zero hPidTok initial
  have hEn := (withdraw_enabled S1).mp en1
  obtain ⟨r, hEv⟩ := (Query.CpiUpdate2.localModel_enabled (wact) (withdraw_layout _)
    (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawIndex w) c.slot).mp en1
  rw [((withdraw_eval_ok_iff S1 r).mp hEv).2] at hEv
  have hRecLive : (c.acctOrEmpty receipt).lamports ≠ 0 := by
    have hPos : 0 < (c.acctOrEmpty receipt).data.size := by
      rw [hEn.recSize]
      decide
    cases hA : c.accts receipt with
    | none =>
      simp [Chain.acctOrEmpty, hA] at hPos
    | some a =>
      simpa [Chain.acctOrEmpty, hA] using initial.live receipt a hA
  have hLocRec : (wc).apply c.acctOrEmpty receipt =
      (Contract.words receipt (withdrawReceiptWrites
        (withdrawReadOf c pool receipt dex mkt dest vault token ix wm) c.slot
        (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm)).words).apply c.acctOrEmpty receipt := by
    unfold withdrawLocalContract Query.CpiUpdate2.localModel
    rw [hEv]
    simp only [Query.CpiUpdate2.localContract, Contract.apply,
      show (wargs).key (wact).first = pool from rfl,
      show (wargs).key (wact).second = receipt from rfl]
    let rw1 := (withdrawReceiptWrites (withdrawReadOf c pool receipt dex mkt dest vault token ix wm) c.slot
      (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm)).words
    let pw1 := (withdrawPoolWrites (withdrawReadOf c pool receipt dex mkt dest vault token ix wm) c.slot
      (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm)).words
    have hP0 : (Contract.words pool pw1).apply c.acctOrEmpty receipt = c.acctOrEmpty receipt :=
      words_apply_other pool receipt pw1 c.acctOrEmpty hEn.poolNeRec.symm
    have hEqA : ∀ (ws1 : Contract.Words) (db1 db2 : AccountDb), db1 receipt = db2 receipt →
        (Contract.words receipt ws1).apply db1 receipt = (Contract.words receipt ws1).apply db2 receipt := by
      intro ws1
      induction ws1 with
      | nil =>
        intro _ _ h
        exact h
      | cons w1 rest ih =>
        intro db1 db2 h
        simp only [Contract.words, Contract.apply]
        apply ih
        simp only [↓reduceIte, h]
    exact hEqA rw1 _ _ hP0
  have hLam1 : ((wc).apply c.acctOrEmpty receipt).lamports = (c.acctOrEmpty receipt).lamports := by
    rw [hLocRec]
    exact Contract.words_lamports ..
  have hC1Rec : c1.acctOrEmpty receipt = (wc).apply c.acctOrEmpty receipt := by
    have hLive1 : ((wc).apply c.acctOrEmpty receipt).lamports ≠ 0 := hLam1.symm ▸ hRecLive
    simp only [Chain.acctOrEmpty, hAccts1, Contract.commit, hEn.wrRec, ↓reduceIte, beq_iff_eq, hLive1]
  have hRecLam1 : (c1.acctOrEmpty receipt).lamports = (c.acctOrEmpty receipt).lamports := by
    rw [hC1Rec, hLam1]
  have hRecOwn1 : (c1.acctOrEmpty receipt).owner = pid := by
    rw [hC1Rec, hLocRec, ((Contract.words ..).metadata c.acctOrEmpty receipt).2.1]
    exact hEn.recOwner
  have hRecSz1 : (c1.acctOrEmpty receipt).data.size = InsReceipt.size.toNat := by
    rw [hC1Rec, hLocRec, ((Contract.words ..).metadata c.acctOrEmpty receipt).2.2.2]
    exact hEn.recSize
  let pl := withdrawPlanOf c pool receipt dex mkt dest vault token ix wm
  have hRecW : (withdrawReceiptWrites
      (withdrawReadOf c pool receipt dex mkt dest vault token ix wm) c.slot pl).words =
      [(InsRecOff.shares, pl.newRecSh), (InsRecOff.minShares, pl.newMin),
       (InsRecOff.pendingWithdrawShares, pl.newPending), (InsRecOff.withdrawRequestSlot, pl.newReqSlot),
       (InsRecOff.withdrawUnlockSlot, pl.newUnlock), (InsRecOff.exitCapPayout, pl.newCap)] := rfl
  have hC1RecData : (c1.acctOrEmpty receipt).data =
      patch (patch (patch (patch (patch (patch (c.acctOrEmpty receipt).data
        InsRecOff.shares.toNat (u64ToLeBytes pl.newRecSh))
        InsRecOff.minShares.toNat (u64ToLeBytes pl.newMin))
        InsRecOff.pendingWithdrawShares.toNat (u64ToLeBytes pl.newPending))
        InsRecOff.withdrawRequestSlot.toNat (u64ToLeBytes pl.newReqSlot))
        InsRecOff.withdrawUnlockSlot.toNat (u64ToLeBytes pl.newUnlock))
        InsRecOff.exitCapPayout.toNat (u64ToLeBytes pl.newCap) := by
    rw [hC1Rec, hLocRec, hRecW]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
  have hSzPatch (ba : ByteArray) (off : Nat) (v : UInt64) : (patch ba off (u64ToLeBytes v)).size = ba.size :=
    patch_size ..
  have hFitSh {ba : ByteArray} (hB : ba.size = InsReceipt.size.toNat) : InsRecOff.shares.toNat + 8 ≤ ba.size := by
    rw [hB]
    decide
  have hFitMag {ba : ByteArray} (hB : ba.size = InsReceipt.size.toNat) : InsRecOff.magic.toNat + 4 ≤ ba.size := by
    rw [hB]
    decide
  have hFitOwn {ba : ByteArray} (hB : ba.size = InsReceipt.size.toNat) : InsRecOff.owner.toNat + 32 ≤ ba.size := by
    rw [hB]
    decide
  have hSh1 : byteArrayReadU64 (c1.acctOrEmpty receipt).data InsRecOff.shares.toNat = 0 := by
    rw [hC1RecData]
    rw [byteArrayReadU64_patch_disjoint (hFitSh (by simp only [hSzPatch, hEn.recSize])) (by decide),
      byteArrayReadU64_patch_disjoint (hFitSh (by simp only [hSzPatch, hEn.recSize])) (by decide),
      byteArrayReadU64_patch_disjoint (hFitSh (by simp only [hSzPatch, hEn.recSize])) (by decide),
      byteArrayReadU64_patch_disjoint (hFitSh (by simp only [hSzPatch, hEn.recSize])) (by decide),
      byteArrayReadU64_patch_disjoint (hFitSh (by simp only [hSzPatch, hEn.recSize])) (by decide)]
    rw [Contract.byteArrayReadU64_patch_u64 (hFitSh hEn.recSize)]
    show (recOf c receipt).shares - ixReq ix = 0
    rw [fullBurn, UInt64.sub_self]
  have hMag1 : byteArrayReadU32 (c1.acctOrEmpty receipt).data InsRecOff.magic.toNat = MAGIC_INS_RECPT := by
    rw [hC1RecData]
    rw [patch_u32_disjoint (hFitMag (by simp only [hSzPatch, hEn.recSize])) (by decide),
      patch_u32_disjoint (hFitMag (by simp only [hSzPatch, hEn.recSize])) (by decide),
      patch_u32_disjoint (hFitMag (by simp only [hSzPatch, hEn.recSize])) (by decide),
      patch_u32_disjoint (hFitMag (by simp only [hSzPatch, hEn.recSize])) (by decide),
      patch_u32_disjoint (hFitMag (by simp only [hSzPatch, hEn.recSize])) (by decide),
      patch_u32_disjoint (hFitMag (by simp only [hEn.recSize])) (by decide)]
    exact hEn.recMagic
  have hROwn1 : byteArrayReadPubkey (c1.acctOrEmpty receipt).data InsRecOff.owner.toNat = owner := by
    rw [hC1RecData]
    rw [patch_pk_disjoint (hFitOwn (by simp only [hSzPatch, hEn.recSize])) (by decide),
      patch_pk_disjoint (hFitOwn (by simp only [hSzPatch, hEn.recSize])) (by decide),
      patch_pk_disjoint (hFitOwn (by simp only [hSzPatch, hEn.recSize])) (by decide),
      patch_pk_disjoint (hFitOwn (by simp only [hSzPatch, hEn.recSize])) (by decide),
      patch_pk_disjoint (hFitOwn (by simp only [hSzPatch, hEn.recSize])) (by decide),
      patch_pk_disjoint (hFitOwn (by simp only [hEn.recSize])) (by decide)]
    exact hEn.recAuth
  refine ⟨hSucc1, hSh1, hRecLam1, hLedger1, ?_⟩
  intro q sg2 ix2 S2 tag2 hLen2 hNeRO hWrR2 hWrO2 hAuth2 hNoOv2
  have hCloseOk : ∃ fs, closeAction.eval (closeInput c1 pid receipt owner sg2 ix2 q) 0 = .ok fs := by
    refine ⟨closeWrites.words, ?_⟩
    unfold Query.Close.eval closeAction
    have hNotLt : ¬ ix2.size < (1 : UInt64).toNat := Nat.not_lt.mpr hLen2
    have hNotLt' : ¬ (closeInput c1 pid receipt owner sg2 ix2 q).ix.size < (1 : UInt64).toNat := hNotLt
    simp only [hNotLt', ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    have hReadOk : closeQuery.eval (closeInput c1 pid receipt owner sg2 ix2 q) = .ok () := by
      have hSzU : UInt64.ofNat (c1.acctOrEmpty receipt).data.size = InsRecOff.size := by
        rw [hRecSz1]
        decide
      have hWrR2' : metaIsWritable
          ({ key := receipt, isWritable := q.receipt } :: { key := owner, isWritable := q.owner } :: q.extra)
          receipt = true := hWrR2
      have hWrO2' : metaIsWritable
          ({ key := receipt, isWritable := q.receipt } :: { key := owner, isWritable := q.owner } :: q.extra)
          owner = true := hWrO2
      simp only [closeQuery, Query.check, Query.same, Query.writable, Query.signer, Query.size,
        Query.tag, Query.word, Query.Key.get, Bind.bind, Query.bind,
        Except.bind, closeInput, Query.inputs, cancelMetas, closeIndex,
        List.getElem_cons_zero, List.getElem_cons_succ,
        hNeRO, hWrR2', hWrO2', hAuth2, hRecOwn1, hSzU, hMag1, hROwn1, hSh1,
        decide_false, decide_true, Bool.not_false, beq_self_eq_true, ↓reduceIte]
    rw [hReadOk]
    have hSumLt : ((closeInput c1 pid receipt owner sg2 ix2 q).acct ClosePos.owner).lamports.toNat +
        ((closeInput c1 pid receipt owner sg2 ix2 q).acct ClosePos.receipt).lamports.toNat < 2 ^ 64 := by
      simp only [closeInput, Query.inputs, cancelMetas, closeIndex,
        List.getElem_cons_zero, List.getElem_cons_succ, hRecLam1]
      exact hNoOv2
    simp only [hSumLt, ↓reduceIte]
  have hLiveO2 : (c1.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports ≠ 0 := by
    intro hZ
    have hToNat : ((c1.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports).toNat = 0 :=
      congrArg UInt64.toNat hZ
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNoOv2] at hToNat
    have hR0 : (c.acctOrEmpty receipt).lamports.toNat = 0 := by omega
    apply hRecLive
    rw [← UInt64.ofNat_toNat (x := (c.acctOrEmpty receipt).lamports), hR0]
    rfl
  have out2 := close_refines S2 tag2
  have en2 : (closeContract c1 pid receipt owner sg2 ix2 q).Enabled (fun _ _ => False)
      ⟨pid, cancelMetas receipt owner q, sg2⟩ c1.acctOrEmpty :=
    (Query.Close.enabled closeAction close_layout (c := c1) (ms := cancelMetas receipt owner q)
      (sg := sg2) (ix := ix2) (pid := pid) (closeIndex q) 0).mpr hCloseOk
  have hSucc2 : Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S2.slots.sPre) = true := out2.1.mpr en2
  have hReap2 := close_step_reaped S2 tag2 hCloseOk
  have hRent2 := close_rent_reclaimed S2 tag2 hCloseOk (hRecLam1.symm ▸ hLiveO2)
  rw [hRecLam1] at hRent2
  have hLedger2 := close_step_ledger S2 tag2 hPidTok hLedger1
  exact ⟨hSucc2, hReap2, hRent2, hLedger2⟩

end WithdrawZero

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Verify.PromiseInsBufDelayedExitFwd.")

end Percolator.Verify.PromiseInsBufDelayedExitFwd
