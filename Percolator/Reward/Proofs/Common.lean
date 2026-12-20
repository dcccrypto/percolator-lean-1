import Percolator.Reward.Audit.Reward
import Percolator.Verify.TypedCertifiedRewardModule

/-!
# Percolator.Reward.Proofs.Common

Shared steps: a successful run gives a post-state, an error leaves the chain unchanged, the opcode
byte selects the handler, and the serialized slots read back as the chain's accounts.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Audit

variable {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

/-- The serialized pre-state with CPI behaviour `cpiH`. -/
abbrev sPreCpi (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler) : SvmState :=
  S.slots.sPreCpi cpiH

theorem step_ok_of_succeeded {step : SvmStep Unit} (h : Contract.succeeded step = true) :
    ∃ post, step = .ok () post := by
  cases step with
  | ok u post => exact ⟨post, rfl⟩
  | err e post => cases h

/-- An erroring transaction leaves every account unchanged. -/
theorem run_err_accts {e : UInt64} {t : SvmState}
    (hErr : Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t) :
    (runReward c pid ms sg ix).accts = c.accts := by
  simp [runReward, executeChainTxn, hErr]

/-- With the default token program, the promise run is the plain serialized transaction. -/
theorem rewardRun_default :
    rewardRun c pid ms sg ix defaultCpiHandler = Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  show Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = _
  rw [serializeTxWithCpi_default]

/-- A transaction that fails under the default token program leaves every account unchanged. -/
theorem accts_of_fail (h : rewardOk c pid ms sg ix defaultCpiHandler = false) :
    (runReward c pid ms sg ix).accts = c.accts := by
  unfold rewardOk at h
  rw [rewardRun_default] at h
  cases hR : Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post => rw [hR] at h; cases h
  | err e t => exact run_err_accts hR

/-- The opcode byte of the instruction, read from the serialized pre-state. -/
theorem reward_op (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler) (op : UInt8)
    (tag : byteArrayRead ix 0 = op) (packet : 0 < ix.size) :
    OpcodeInput op ACC_MEM_LO (sPreCpi S cpiH) := by
  have hv := validSerializedInput_of_mem_eq (s1 := S.slots.sPre) (s2 := sPreCpi S cpiH) rfl S.slots.validInput
  have hInj := SvmStep.ok.inj (S.slots.validInput.parseIxOnly_valid.symm.trans (TxBuilderAuto.parseIxOnly_ok S.slots))
  exact ⟨_, _, _, _, hInj.1 ▸ hv.parseIxOnly_valid, S.ixLen ▸ packet, (u64_add_0 _ ▸ S.ixByte 0 packet).trans tag⟩

/-- The deployed dispatch on opcode `op` runs that opcode's handler. -/
theorem dispatch_handler (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler) {op : UInt8}
    (tag : byteArrayRead ix 0 = op) (packet : 0 < ix.size) :
    Percolator.RewardModule.dispatch ACC_MEM_LO (sPreCpi S cpiH) =
      selectOp Percolator.Verify.TypedCertifiedRewardModule.rows PErr.invalidInstruction op ACC_MEM_LO (sPreCpi S cpiH) :=
  Percolator.Verify.TypedCertifiedRewardModule.dispatch_eq_of_opcode (reward_op S cpiH op tag packet)

/-- The run of the promises is the dispatch on the serialized pre-state. -/
theorem run_eq (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler) :
    rewardRun c pid ms sg ix cpiH = Percolator.RewardModule.dispatch ACC_MEM_LO (sPreCpi S cpiH) := rfl

section
variable (input : Ptr) (s : SvmState)
theorem sel2 : selectOp Percolator.Verify.TypedCertifiedRewardModule.rows PErr.invalidInstruction 2 input s =
    handleSubmitBid input s := rfl
theorem sel3 : selectOp Percolator.Verify.TypedCertifiedRewardModule.rows PErr.invalidInstruction 3 input s =
    handleSettleEpoch input s := rfl
theorem sel4 : selectOp Percolator.Verify.TypedCertifiedRewardModule.rows PErr.invalidInstruction 4 input s =
    handleClaimQuote input s := rfl
end

/-! ### Reading the serialized slots back as chain accounts -/

theorem parse_cpi (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler) :
    Input.parseIxOnly ACC_MEM_LO (sPreCpi S cpiH) =
      .ok (UInt64.ofNat ms.length, S.slots.slotPtr 0, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr)
        (sPreCpi S cpiH) := by
  have hv := validSerializedInput_of_mem_eq (s1 := S.slots.sPre) (s2 := sPreCpi S cpiH) rfl S.slots.validInput
  have hInj := SvmStep.ok.inj (S.slots.validInput.parseIxOnly_valid.symm.trans (TxBuilderAuto.parseIxOnly_ok S.slots))
  exact hInj.1 ▸ hv.parseIxOnly_valid

theorem parse_eq (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {v : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr}
    (h : Input.parseIxOnly ACC_MEM_LO (sPreCpi S cpiH) = .ok v (sPreCpi S cpiH)) :
    v = (UInt64.ofNat ms.length, S.slots.slotPtr 0, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) :=
  (SvmStep.ok.inj (h.symm.trans (parse_cpi S cpiH))).1

theorem len_of_ge (S : LocalTxSetup c ms sg ix pid) {n : UInt64}
    (h : UInt64.ofNat ms.length ≥ n) : n.toNat ≤ ms.length := by
  have hC := S.count
  have hlt : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt hC (by decide)
  have := UInt64.le_iff_toNat_le.mp h
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at this

theorem cursor_eq (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler) {i : Nat} (hi : i < ms.length)
    {p : Ptr} (h : AccountView.nextCursor (S.slots.slotPtr i) (sPreCpi S cpiH) = .ok p (sPreCpi S cpiH)) :
    p = S.slots.slotPtr (i + 1) :=
  (SvmStep.ok.inj (h.symm.trans (S.slots.nextCursor_at_cpi cpiH hi))).1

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

theorem getSlot_ok {s t : SvmState} {v : UInt64} (hLo : 40 < s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : getSlot s = .ok v t) :
    v = s.slot ∧ AboveStack t s := by
  have h' : getClockSlot s = .ok v t := by
    simpa only [getSlot, getClockSlot, getClock, loadU64, UInt64.add_zero, bind_ok_iff, require_ok_iff] using h
  obtain ⟨h1, -, -, hOut, -⟩ := LeanSVM.Verify.DoStep.do_getSlot_ok hLo hHi h'
  exact ⟨h1, fun x hx => hOut x (by omega)⟩

theorem stack_sp (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler) :
    (sPreCpi S cpiH).stackSp = STACK_MEM_HI := rfl

section
variable {t s : SvmState} (hA : AboveStack t s) {p : Ptr} (hp : STACK_MEM_HI.toNat ≤ p.toNat)
include hA hp

theorem above_u8 : t.readU8 p = s.readU8 p := hA p hp
theorem above_u32 (hw : p.toNat + 4 ≤ 2 ^ 64) : t.readU32 p = s.readU32 p :=
  readU32_eq_of_mem_agree hw fun x hx => hA x (Nat.le_trans hp hx.1)
theorem above_u64 (hw : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_agree hw fun x hx => hA x (Nat.le_trans hp hx.1)
theorem above_key (hw : p.toNat + 32 ≤ 2 ^ 64) : readPubkey t p = readPubkey s p :=
  readPubkey_eq_of_mem_agree hw fun x hx => hA x (Nat.le_trans hp hx.1)
end

/-- Header fields of a slot sit above the stack, without wrap. -/
theorem hdr_addr (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) (off : UInt64) (w : Nat)
    (h : off.toNat + w ≤ 88) :
    STACK_MEM_HI.toNat ≤ (S.slots.slotPtr k + off).toNat ∧ (S.slots.slotPtr k + off).toNat + w ≤ 2 ^ 64 := by
  have F := S.facts k hk
  have ha := F.above
  have hf := F.fits
  rw [u64_add_toNat_noWrap (by omega)]
  omega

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

/-- The program id sits above the stack, without wrap. -/
theorem pid_addr (S : LocalTxSetup c ms sg ix pid) :
    STACK_MEM_HI.toNat ≤ S.slots.progIdPtr.toNat ∧ S.slots.progIdPtr.toNat + 32 ≤ 2 ^ 64 := by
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
  have hP : S.slots.progIdPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + ix.size := by
    unfold TxSlotBundle.progIdPtr
    rw [u64_add_ofNat_toNat_noWrap (by rw [hA8]; omega), hA8]
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  rw [hP]
  omega

section
variable {t : SvmState} (S : LocalTxSetup c ms sg ix pid) (hA : AboveStack t S.slots.sPre)
  {k : Nat} (hk : k < ms.length)
include hA

theorem post_pid : readPubkey t S.slots.progIdPtr = readPubkey S.slots.sPre S.slots.progIdPtr :=
  above_key hA (pid_addr S).1 (pid_addr S).2

include hk

theorem post_key : readPubkey t (AccountView.keyPtr (S.slots.slotPtr k)) =
    readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr k)) :=
  above_key hA (hdr_addr S hk ABI.accKeyOffset 32 (by decide)).1 (hdr_addr S hk ABI.accKeyOffset 32 (by decide)).2

theorem post_owner : readPubkey t (AccountView.ownerPtr (S.slots.slotPtr k)) =
    readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr k)) :=
  above_key hA (hdr_addr S hk ABI.accOwnerOffset 32 (by decide)).1 (hdr_addr S hk ABI.accOwnerOffset 32 (by decide)).2

theorem post_len : t.readU64 (S.slots.slotPtr k + ABI.accDataLenOffset) =
    S.slots.sPre.readU64 (S.slots.slotPtr k + ABI.accDataLenOffset) :=
  above_u64 hA (hdr_addr S hk ABI.accDataLenOffset 8 (by decide)).1 (hdr_addr S hk ABI.accDataLenOffset 8 (by decide)).2

theorem post_signer : t.readU8 (S.slots.slotPtr k + ABI.accIsSignerOffset) =
    S.slots.sPre.readU8 (S.slots.slotPtr k + ABI.accIsSignerOffset) :=
  above_u8 hA (hdr_addr S hk ABI.accIsSignerOffset 1 (by decide)).1

variable {n : Nat} (hsz : (S.slots.acct ⟨k, hk⟩).data.size = n) (off : UInt64)
include hsz

theorem post_d32 (fit : off.toNat + 4 ≤ n) : t.readU32 (AccountView.dataPtr (S.slots.slotPtr k) + off) =
    S.slots.sPre.readU32 (AccountView.dataPtr (S.slots.slotPtr k) + off) :=
  above_u32 hA (data_addr S hk hsz off 4 fit).1 (data_addr S hk hsz off 4 fit).2

theorem post_d64 (fit : off.toNat + 8 ≤ n) : t.readU64 (AccountView.dataPtr (S.slots.slotPtr k) + off) =
    S.slots.sPre.readU64 (AccountView.dataPtr (S.slots.slotPtr k) + off) :=
  above_u64 hA (data_addr S hk hsz off 8 fit).1 (data_addr S hk hsz off 8 fit).2

theorem post_dkey (fit : off.toNat + 32 ≤ n) : readPubkey t (AccountView.dataPtr (S.slots.slotPtr k) + off) =
    readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr k) + off) :=
  above_key hA (data_addr S hk hsz off 32 fit).1 (data_addr S hk hsz off 32 fit).2
end

/-- Six accounts or more split as six named accounts and the rest. -/
theorem split6 {ms : List TxAccMeta} (h : 6 ≤ ms.length) :
    ∃ (h0 : 0 < ms.length) (h1 : 1 < ms.length) (h2 : 2 < ms.length) (h3 : 3 < ms.length)
      (h4 : 4 < ms.length) (h5 : 5 < ms.length),
      ms = ms[0] :: ms[1] :: ms[2] :: ms[3] :: ms[4] :: ms[5] :: ms.drop 6 := by
  match ms, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, rfl⟩

/-- Eight accounts or more split as eight named accounts and the rest. -/
theorem split8 {ms : List TxAccMeta} (h : 8 ≤ ms.length) :
    ∃ (h0 : 0 < ms.length) (h1 : 1 < ms.length) (h2 : 2 < ms.length) (h3 : 3 < ms.length)
      (h4 : 4 < ms.length) (h5 : 5 < ms.length) (h6 : 6 < ms.length) (h7 : 7 < ms.length),
      ms = ms[0] :: ms[1] :: ms[2] :: ms[3] :: ms[4] :: ms[5] :: ms[6] :: ms[7] :: ms.drop 8 := by
  match ms, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => exact ⟨by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, rfl⟩

/-- Nine accounts or more split as nine named accounts and the rest. -/
theorem split9 {ms : List TxAccMeta} (h : 9 ≤ ms.length) :
    ∃ (h0 : 0 < ms.length) (h1 : 1 < ms.length) (h2 : 2 < ms.length) (h3 : 3 < ms.length)
      (h4 : 4 < ms.length) (h5 : 5 < ms.length) (h6 : 6 < ms.length) (h7 : 7 < ms.length)
      (h8 : 8 < ms.length),
      ms = ms[0] :: ms[1] :: ms[2] :: ms[3] :: ms[4] :: ms[5] :: ms[6] :: ms[7] :: ms[8] :: ms.drop 9 := by
  match ms, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => exact ⟨by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, rfl⟩

end Percolator.Reward.Proofs
