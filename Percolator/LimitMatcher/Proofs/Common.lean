import Percolator.LimitMatcher.Audit.LimitMatcher
import Percolator.Verify.TypedCertifiedLimitMatcher

/-!
# Percolator.LimitMatcher.Proofs.Common

Shared steps: a successful run gives a post-state, an error leaves the chain unchanged, the opcode
byte selects the handler, the strict account parses name the first slots, and the serialized slots
read back as the chain's accounts.
-/
namespace Percolator.LimitMatcher.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.LimitMatcher Percolator.LimitMatcher.Audit

variable {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

/-- The serialized pre-state (no CPI is ever made by the matcher; default handler). -/
abbrev sP (S : LocalTxSetup c ms sg ix pid) : SvmState := S.slots.sPreCpi defaultCpiHandler

theorem step_ok_of_succeeded {step : SvmStep Unit} (h : Contract.succeeded step = true) :
    ∃ post, step = .ok () post := by
  cases step with
  | ok u post => exact ⟨post, rfl⟩
  | err e post => cases h

/-- The promise run is the dispatch on the serialized pre-state. -/
theorem run_eq (S : LocalTxSetup c ms sg ix pid) :
    LimitMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = LimitMatcher.dispatch ACC_MEM_LO (sP S) := by
  show _ = LimitMatcher.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)
  rw [serializeTxWithCpi_default]

/-- A failing transaction leaves every account unchanged. -/
theorem accts_of_fail (h : lmOk c pid ms sg ix = false) : (runLm c pid ms sg ix).accts = c.accts := by
  unfold lmOk at h
  cases hR : LimitMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post => rw [hR] at h; cases h
  | err e t => simp [runLm, executeChainTxn, hR]

theorem valid (S : LocalTxSetup c ms sg ix pid) :
    ValidSerializedInput (sP S) ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
  validSerializedInput_of_mem_eq (s1 := S.slots.sPre) (s2 := sP S) rfl S.slots.validInput

/-- The opcode byte of the instruction, read from the serialized pre-state. -/
theorem lm_op (S : LocalTxSetup c ms sg ix pid) (op : UInt8)
    (tag : byteArrayRead ix 0 = op) (packet : 0 < ix.size) : OpcodeInput op ACC_MEM_LO (sP S) := by
  have hInj := SvmStep.ok.inj (S.slots.validInput.parseIxOnly_valid.symm.trans (TxBuilderAuto.parseIxOnly_ok S.slots))
  exact ⟨_, _, _, _, hInj.1 ▸ (valid S).parseIxOnly_valid, S.ixLen ▸ packet, (u64_add_0 _ ▸ S.ixByte 0 packet).trans tag⟩

/-- The deployed dispatch on opcode `op` runs that opcode's handler. -/
theorem dispatch_handler (S : LocalTxSetup c ms sg ix pid) {op : UInt8}
    (tag : byteArrayRead ix 0 = op) (packet : 0 < ix.size) :
    LimitMatcher.dispatch ACC_MEM_LO (sP S) =
      selectOp Percolator.Verify.TypedCertifiedLimitMatcher.rows PErr.invalidInstruction op ACC_MEM_LO (sP S) :=
  Percolator.Verify.TypedCertifiedLimitMatcher.dispatch_eq_of_opcode (lm_op S op tag packet)

section
variable (input : Ptr) (s : SvmState)
theorem sel0 : selectOp Percolator.Verify.TypedCertifiedLimitMatcher.rows PErr.invalidInstruction 0 input s =
    handleInitBook input s := rfl
theorem sel1 : selectOp Percolator.Verify.TypedCertifiedLimitMatcher.rows PErr.invalidInstruction 1 input s =
    handlePlaceOrder input s := rfl
theorem sel2 : selectOp Percolator.Verify.TypedCertifiedLimitMatcher.rows PErr.invalidInstruction 2 input s =
    handleFillOrders input s := rfl
theorem sel3 : selectOp Percolator.Verify.TypedCertifiedLimitMatcher.rows PErr.invalidInstruction 3 input s =
    handleCancelOrder input s := rfl
theorem sel4 : selectOp Percolator.Verify.TypedCertifiedLimitMatcher.rows PErr.invalidInstruction 4 input s =
    handleCancelAll input s := rfl
theorem sel5 : selectOp Percolator.Verify.TypedCertifiedLimitMatcher.rows PErr.invalidInstruction 5 input s =
    handleCrankTrailing input s := rfl
end

/-- `parseStrict2` on the serialized pre-state names slots 0 and 1. -/
theorem strict2 (S : LocalTxSetup c ms sg ix pid) {err : UInt64} {a0 a1 : AccountView} {ixs : LeanSVM.ByteSlice}
    {p : Ptr} (h : Input.parseStrict2 ACC_MEM_LO err (sP S) = .ok (a0, a1, ixs, p) (sP S)) :
    ∃ _ : 2 ≤ ms.length, a0 = S.slots.slotPtr 0 ∧ a1 = S.slots.slotPtr 1 ∧
      ixs = TxBuilderAuto.ixSlice S.slots ∧ p = S.slots.progIdPtr := by
  obtain ⟨-, hL, h0, h1, hix, hp, -, -⟩ := (valid S).parseStrict2_ok h
  exact ⟨by simpa [TxSlotBundle.specs, txAccSpecs_length] using hL, h0, h1, hix, hp⟩

theorem strict3 (S : LocalTxSetup c ms sg ix pid) {err : UInt64} {a0 a1 a2 : AccountView} {ixs : LeanSVM.ByteSlice}
    {p : Ptr} (h : Input.parseStrict3 ACC_MEM_LO err (sP S) = .ok (a0, a1, a2, ixs, p) (sP S)) :
    ∃ _ : 3 ≤ ms.length, a0 = S.slots.slotPtr 0 ∧ a1 = S.slots.slotPtr 1 ∧ a2 = S.slots.slotPtr 2 ∧
      ixs = TxBuilderAuto.ixSlice S.slots ∧ p = S.slots.progIdPtr := by
  obtain ⟨-, hL, h0, h1, h2, hix, hp, -, -, -⟩ := (valid S).parseStrict3_ok h
  exact ⟨by simpa [TxSlotBundle.specs, txAccSpecs_length] using hL, h0, h1, h2, hix, hp⟩

theorem strict4 (S : LocalTxSetup c ms sg ix pid) {err : UInt64} {a0 a1 a2 a3 : AccountView}
    {ixs : LeanSVM.ByteSlice} {p : Ptr}
    (h : Input.parseStrict4 ACC_MEM_LO err (sP S) = .ok (a0, a1, a2, a3, ixs, p) (sP S)) :
    ∃ _ : 4 ≤ ms.length, a0 = S.slots.slotPtr 0 ∧ a1 = S.slots.slotPtr 1 ∧ a2 = S.slots.slotPtr 2 ∧
      a3 = S.slots.slotPtr 3 ∧ ixs = TxBuilderAuto.ixSlice S.slots ∧ p = S.slots.progIdPtr := by
  obtain ⟨-, hL, h0, h1, h2, h3, hix, hp, -, -, -, -⟩ := (valid S).parseStrict4_ok h
  exact ⟨by simpa [TxSlotBundle.specs, txAccSpecs_length] using hL, h0, h1, h2, h3, hix, hp⟩

/-! ### Reading the serialized slots back as chain accounts -/

/-- An account's stored size, read from the serialized header. -/
theorem size_of_len (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {n : UInt64}
    (h : S.slots.sPre.readU64 (S.slots.slotPtr k + ABI.accDataLenOffset) = n) :
    (S.slots.acct ⟨k, hk⟩).data.size = n.toNat := by
  have F := S.facts k hk
  have hf := F.fits
  rw [F.dataLen] at h
  rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem owner_of_read (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length)
    (h : readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr k)) = readPubkey S.slots.sPre S.slots.progIdPtr) :
    (S.slots.acct ⟨k, hk⟩).owner = pid :=
  (S.facts k hk).owner.symm.trans (h.trans S.progIdRead)

theorem key_of_read (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) :
    readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr k)) = S.slots.key ⟨k, hk⟩ :=
  (S.facts k hk).key

theorem signer_of_read (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length)
    (h : S.slots.sPre.readU8 (S.slots.slotPtr k + ABI.accIsSignerOffset) ≠ 0) :
    S.slots.key ⟨k, hk⟩ ∈ sg :=
  (S.facts k hk).signer.mp h

theorem rd8 (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {n : Nat}
    (hsz : (S.slots.acct ⟨k, hk⟩).data.size = n) (off : UInt64) (fit : off.toNat + 1 ≤ n) :
    S.slots.sPre.readU8 (AccountView.dataPtr (S.slots.slotPtr k) + off) =
      byteArrayRead (S.slots.acct ⟨k, hk⟩).data off.toNat :=
  (S.facts k hk).readU8 off (hsz ▸ fit)

theorem rd32 (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {n : Nat}
    (hsz : (S.slots.acct ⟨k, hk⟩).data.size = n) (off : UInt64) (fit : off.toNat + 4 ≤ n) :
    S.slots.sPre.readU32 (AccountView.dataPtr (S.slots.slotPtr k) + off) =
      byteArrayReadU32 (S.slots.acct ⟨k, hk⟩).data off.toNat :=
  (S.facts k hk).readU32 off (hsz ▸ fit)

theorem rd64 (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {n : Nat}
    (hsz : (S.slots.acct ⟨k, hk⟩).data.size = n) (off : UInt64) (fit : off.toNat + 8 ≤ n) :
    S.slots.sPre.readU64 (AccountView.dataPtr (S.slots.slotPtr k) + off) =
      byteArrayReadU64 (S.slots.acct ⟨k, hk⟩).data off.toNat :=
  (S.facts k hk).readU64 off (hsz ▸ fit)

theorem rdKey (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {n : Nat}
    (hsz : (S.slots.acct ⟨k, hk⟩).data.size = n) (off : UInt64) (fit : off.toNat + 32 ≤ n) :
    readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr k) + off) =
      byteArrayReadPubkey (S.slots.acct ⟨k, hk⟩).data off.toNat :=
  (S.facts k hk).readPubkey off (hsz ▸ fit)

/-! ### After the clock syscall

`getSlot` only writes its 40-byte stack buffer, so every read in the input region (above the stack)
is the same after it as before. -/

/-- `t` agrees with `s` on all memory above the stack. -/
def AboveStack (t s : SvmState) : Prop := ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x

theorem getClockSlot_ok {s t : SvmState} {v : UInt64} (hLo : 40 < s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : getClockSlot s = .ok v t) :
    v = s.slot ∧ AboveStack t s := by
  obtain ⟨h1, -, -, hOut, -⟩ := LeanSVM.Verify.DoStep.do_getSlot_ok hLo hHi h
  exact ⟨h1, fun x hx => hOut x (by omega)⟩

theorem stack_sp (S : LocalTxSetup c ms sg ix pid) :
    (sP S).stackSp = STACK_MEM_HI := rfl

section
variable {t s : SvmState} (hA : AboveStack t s) {p : Ptr} (hp : STACK_MEM_HI.toNat ≤ p.toNat)
include hA hp

theorem above_u8 : t.readU8 p = s.readU8 p := hA p hp
theorem above_u64 (hw : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_agree hw fun x hx => hA x (Nat.le_trans hp hx.1)
end

/-- Data fields of a slot sit above the stack, without wrap. -/
theorem data_addr (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {n : Nat}
    (hsz : (S.slots.acct ⟨k, hk⟩).data.size = n) (off : UInt64) (w : Nat) (fit : off.toNat + w ≤ n) :
    STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (S.slots.slotPtr k) + off).toNat ∧
      (AccountView.dataPtr (S.slots.slotPtr k) + off).toNat + w ≤ 2 ^ 64 := by
  have F := S.facts k hk
  have ha := F.above
  have hf := F.fits
  have h88 : (AccountView.dataPtr (S.slots.slotPtr k)).toNat = (S.slots.slotPtr k).toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]
    rfl
  rw [u64_add_toNat_noWrap (by omega), h88]
  omega

/-- Instruction bytes sit above the stack, without wrap. -/
theorem ix_addr (S : LocalTxSetup c ms sg ix pid) (off : UInt64) (w : Nat) (fit : off.toNat + w ≤ ix.size) :
    STACK_MEM_HI.toNat ≤ ((TxBuilderAuto.ixSlice S.slots).ptr + off).toNat ∧
      ((TxBuilderAuto.ixSlice S.slots).ptr + off).toNat + w ≤ 2 ^ 64 := by
  have hNoWrap := S.slots.hB.2.2
  change ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + ix.size + 32 < 2 ^ 64 at hNoWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hAfter : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs := by
    unfold afterAccsPtr accPtr
    change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes S.slots.specs)).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  have hA8 : (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hP : (TxBuilderAuto.ixSlice S.slots).ptr = afterAccsPtr ACC_MEM_LO S.slots.specs + 8 := rfl
  rw [hP, u64_add_toNat_noWrap (by rw [hA8]; omega), hA8]
  omega

/-- An order-slot field address, as one offset from the book's data pointer. -/
theorem ord_addr (d i o : UInt64) :
    orderPtrAt d i + o = d + (BookOff.ordersBase + i * BookOff.orderStride + o) := by
  unfold orderPtrAt
  simp only [UInt64.add_assoc]

theorem ord_toNat {i o : UInt64} (hi : i.toNat < 8) (ho : o.toNat < 80) :
    (BookOff.ordersBase + i * BookOff.orderStride + o).toNat = 256 + i.toNat * 80 + o.toNat := by
  show (256 + i * 80 + o : UInt64).toNat = _
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]
  have h256 : (256 : UInt64).toNat = 256 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  rw [h256, h80]
  omega

end Percolator.LimitMatcher.Proofs
