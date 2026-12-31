import LeanSVM
import LeanSVM.Verify.CpiSafeEntry
import LeanSVM.Verify.CpiSafeFrame
import LeanSVM.Verify.CpiSafeAttr
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.QueryTrailing
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.Harness
import LeanSVM.Verify.InputCpiSpecs
import LeanSVM.Svm.ElfStep
import LeanSVM.Svm.ElfStepProof

/-!
# A system transfer of 0 from an account that the System program does not own

`Runtime.lean` (`defaultCpiHandler`, System `op == 2`) refuses every `Transfer` whose source is not owned by the System
program. Solana refuses it only when lamports would leave that account, so a `Transfer` of 0 succeeds there.

`systemOwned` is proved for every accepted step of the certified `sysTransferZeroSdk`. Solana runs that program with a
source that the program itself owns (`svm-runner/tests/system_transfer_zero.rs`).
-/
set_option autoImplicit false

namespace Examples.SystemTransferZero

open LeanSVM LeanSVM.Verify LeanSVM.Svm LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.CpiContract LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.LowerStackCell
open LeanSVM.Compiler.LowerObservation LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafeRaw LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.CpiSafeSeeds
open LeanSVM.Verify.CpiSafeFrame LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.MathSpecs LeanSVM.Verify.Query

/-! ## The programs -/

/-- Accounts `[from, to, System program]`, data: the amount. For the test's controls. -/
def sysTransferAmt (input : Ptr) : SolanaM Unit := do
  let (fromAcc, toAcc, sysProg, ix, _) ← Input.parse3 input
  SolanaM.require (ix.len >= 8) Err.invalidInstructionData
  let amt ← loadU64 ix.ptr 0
  CPI.systemTransfer sysProg fromAcc toAcc amt

/-- Transfers 0 with the SDK's `CPI.systemTransfer`. A fourth account keeps `AccountView.nextCursor` outlined for the
    certifier. -/
@[inline, dsl_unroll] def sysTransferZeroSdkMain (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing 4 input Err.invalidAccountData fun p =>
    CPI.systemTransfer (p.slot 2) (p.slot 0) (p.slot 1) 0

/-- The program: it passes `--kernel-proof`. -/
def sysTransferZeroSdk (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat [sysTransferZeroSdkMain] (sysTransferZeroSdkMain input)

/-! ## The model, with the values that the test runs on Solana -/

private def progKey : Pubkey := ⟨9, 9, 9, 9⟩
private def fromKey : Pubkey := ⟨1, 0, 0, 0⟩
private def toKey   : Pubkey := ⟨2, 0, 0, 0⟩

private def mkSysChain (fromOwner : Pubkey) : Chain :=
  { accts := fun k =>
      if k = systemProgId then some ⟨k, systemProgId, 1, ByteArray.empty, true⟩
      else if k = fromKey then some ⟨k, fromOwner, 1_000_000_000, ByteArray.empty, false⟩
      else if k = toKey   then some ⟨k, systemProgId, 500_000_000, ByteArray.empty, false⟩
      else none
    keysConsistent := by
      intro k a h; repeat' split at h
      all_goals simp only [Option.some.injEq, reduceCtorEq] at h
      all_goals try rw [← h] }

private def u64Bytes (v : UInt64) : ByteArray := ByteArray.mk (u64ToLeBytes v).toArray

private def run (fromOwner : Pubkey) (amt : UInt64) : Bool :=
  let c := mkSysChain fromOwner
  let ms : List TxAccMeta := [⟨fromKey, true⟩, ⟨toKey, true⟩, ⟨systemProgId, false⟩]
  (executeAgaveTxnWithStatus c progKey sysTransferAmt ms [fromKey] (u64Bytes amt)).2

#guard run progKey 0 == false       -- the model refuses; Solana runs it
#guard run systemProgId 0 == true   -- control: Solana runs it too
#guard run progKey 1 == false       -- control: Solana refuses too
#guard run systemProgId 1 == true   -- control: Solana runs it too

/-! ## The certifier's obligation about the call -/

private theorem inside {buf : Ptr} {n k : Nat} (top : buf.toNat + n ≤ stackCell.toNat) (le : k ≤ n)
    (_small : k < 2 ^ 64) : (buf + UInt64.ofNat k).toNat = buf.toNat + k := by
  have := stackCell.toNat_lt
  exact u64_add_ofNat_toNat_noWrap (by omega)

private theorem offset_grows {specs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {i j : Nat} (less : i < j) (hj : j ≤ specs.length) :
    accOffsetNat specs i < accOffsetNat specs j := by
  have hi : i < specs.length := by omega
  have slot := valid.slotsValid i hi
  unfold ValidAccSlot at slot
  have wide : 0 < (specs[i]'hi).stride.toNat := by
    unfold SerializedAccSpec.stride
    cases dup : (specs[i]'hi).isDup with
    | true => simp
    | false =>
      simp only [dup, Bool.false_eq_true, ↓reduceIte] at slot
      obtain ⟨_, _, _, _, _, _, _, _, fits⟩ := slot
      have := (accStride_bounds _ fits).1
      change 0 < (((specs[i]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat
      omega
  have step := accOffsetNat_succ hi
  have := accOffsetNat_mono (accs := specs) (i := i + 1) (j := j) less hj
  omega

private theorem found_slot {specs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (h : k < specs.length)
    (nd : (specs[k]'h).isDup = false) :
    cpiSlotAt (callerSlotsOfSpecs ACC_MEM_LO specs) (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset) =
      some (callerSlotOfSpec (accPtr ACC_MEM_LO specs k) (specs[k]'h)) := by
  unfold cpiSlotAt
  have own : callerSlotOfSpec (accPtr ACC_MEM_LO specs k) (specs[k]'h) ∈ callerSlotsOfSpecs ACC_MEM_LO specs :=
    mem_callerSlotsOfSpecs.2 ⟨k, h, nd, rfl⟩
  cases found : (callerSlotsOfSpecs ACC_MEM_LO specs).find?
      (fun c => c.info.lamportsPtr == accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.1 found _ own)
  | some c =>
    obtain ⟨j, hj, ndj, rfl⟩ := mem_callerSlotsOfSpecs.1 (List.mem_of_find?_eq_some found)
    have same := beq_iff_eq.1 (List.find?_some found :)
    have pointers : accPtr ACC_MEM_LO specs j = accPtr ACC_MEM_LO specs k := by
      have := congrArg (fun v => v - ABI.accLamportsOffset) same
      simpa [callerSlotOfSpec, UInt64.add_sub_cancel] using this
    have offsets := congrArg UInt64.toNat pointers
    rw [valid.accPtr_toNat (Nat.le_of_lt hj), valid.accPtr_toNat (Nat.le_of_lt h)] at offsets
    have : j = k := by
      rcases Nat.lt_trichotomy j k with less | equal | more
      · have := offset_grows valid less (Nat.le_of_lt h); omega
      · exact equal
      · have := offset_grows valid more (Nat.le_of_lt hj); omega
    subst this; rfl

private theorem parsed_apart {specs : List SerializedAccSpec} {ixLen : UInt64} {s t : SvmState}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {i j : Nat} (hi : i < specs.length)
    (hj : j < specs.length) (freshI : dupAt specs i = false) (freshJ : dupAt specs j = false)
    (slots : t.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs) :
    accPtr ACC_MEM_LO specs i = accPtr ACC_MEM_LO specs j ∨
      CpiSafeBound.Apart t (accPtr ACC_MEM_LO specs i) (accPtr ACC_MEM_LO specs j) := by
  rcases Nat.lt_trichotomy i j with less | rfl | more
  rotate_left
  · exact .inl rfl
  all_goals
    refine .inr fun cs found => ?_
    have nd : (specs[j]'hj).isDup = false := by simpa [dupAt, hj] using freshJ
    rw [slots, found_slot valid hj nd] at found
    obtain rfl := Option.some.inj found
    have atI := valid.accPtr_toNat (Nat.le_of_lt hi)
    have atJ := valid.accPtr_toNat (Nat.le_of_lt hj)
    have width : ∀ k (h : k < specs.length), dupAt specs k = false →
        88 + (specs[k]'h).dataLen.toNat + 10248 ≤ (specs[k]'h).stride.toNat := fun k h fresh =>
      (parsed_account (s := { s with callerSlots := callerSlotsOfSpecs ACC_MEM_LO specs })
        (ValidSerializedInput.of_mem_eq (s1 := s) rfl valid) h fresh rfl).2.2
    have wideI := width i hi freshI
    have wideJ := width j hj freshJ
    have grow : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    change _ ∨ _ + 88 + (specs[j]'hj).dataLen.toNat + _ ≤ _
  · refine .inr ?_
    have step := accOffsetNat_succ hj
    have := accOffsetNat_mono (accs := specs) (i := j + 1) (j := i) more (Nat.le_of_lt hi)
    omega
  · refine .inl ?_
    have step := accOffsetNat_succ hi
    have := accOffsetNat_mono (accs := specs) (i := i + 1) (j := j) less (Nat.le_of_lt hj)
    omega

private theorem sysTransferZeroSdk_eq : sysTransferZeroSdk = sysTransferZeroSdkMain := by
  funext input; unfold sysTransferZeroSdk sysTransferZeroSdkMain; rfl

private theorem transfer_eq (system from_ to_ : AccountView) (amount : UInt64) :
    (CPI.systemTransfer system from_ to_ amount >>= fun _ => Pure.pure ()) =
      (stackAlloc 200 >>= fun buf => (storeU32 (buf + 184) 0 2 >>= fun _ => storeU64 (buf + 184) 4 amount) >>= fun _ =>
        marshalLayout .metasFirst
          { ixPtr := buf, metasPtr := buf + 40, infosPtr := buf + 72, entries := [(from_, 1, 1), (to_, 1, 0)],
            views := [from_, to_] } system ⟨buf + 184, 12⟩ >>= fun _ =>
        sysInvokeSignedC buf (buf + 72) 2 0 0 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ => Pure.pure ()) := by
  unfold CPI.systemTransfer marshalLayout
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  rfl

private theorem transfer_same [GuardCode] {accs : List AccountView} {s : SvmState} (holds : Holds accs s)
    {system from_ to_ : AccountView} {amount : UInt64}
    (systemIn : system ∈ accs) (fromIn : from_ ∈ accs) (toIn : to_ ∈ accs)
    (room : AllocBound.frameTop callDepthCpi + 200 ≤ s.stackSp.toNat) :
    Same (Seen cpiPriv) (CPI.systemTransfer system from_ to_ amount) s := by
  have hbp : CPI.systemTransfer system from_ to_ amount =
      (CPI.systemTransfer system from_ to_ amount >>= fun _ => Pure.pure ()) := by
    funext u
    change _ = SolanaM.bind (CPI.systemTransfer system from_ to_ amount) (fun _ => SolanaM.pure ()) u
    unfold SolanaM.bind SolanaM.pure
    cases CPI.systemTransfer system from_ to_ amount u <;> rfl
  rw [hbp, transfer_eq]
  have cell := holds.stack
  have top : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  refine frame_same (fun _ _ h => h) holds 200 (by decide) room
    (stores := fun buf => storeU32 (buf + 184) 0 2 >>= fun _ => storeU64 (buf + 184) 4 amount)
    (L := fun buf => CpiBufLayout.mk buf (buf + 40) (buf + 72) [(from_, 1, 1), (to_, 1, 0)] [from_, to_] 0 0)
    (ix := fun buf => ⟨buf + 184, 12⟩) systemIn (fun buf nat => ?_) (fun buf nat => ?keeps)
    (fun _ _ => SeedsKept.none _ _ _) (fun _ _ _ => rfl)
  case keeps =>
    have cellSmall : stackCell.toNat + 1 < 2 ^ 64 := by decide
    have h200 : (200 : UInt64).toNat = 200 := rfl
    have at_ : ∀ k : Nat, k ≤ 200 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
      inside (n := 200) (by omega) le (by omega)
    have a0 : (buf + 184 + 0).toNat = buf.toNat + 184 := by rw [UInt64.add_zero]; exact at_ 184 (by decide)
    have a188 : (buf + 184 + 4).toNat = buf.toNat + 188 := by rw [UInt64.add_assoc]; exact at_ 188 (by decide)
    exact (keeps_store32 (by omega) (by omega)).bind fun _ => keeps_store64 (by omega) (by omega)
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have at_ : ∀ k : Nat, k ≤ 200 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
    inside (n := 200) (by omega) le (by omega)
  have a40 : (buf + 40).toNat = buf.toNat + 40 := at_ 40 (by decide)
  have a72 : (buf + 72).toNat = buf.toNat + 72 := at_ 72 (by decide)
  have a184 : (buf + 184).toNat = buf.toNat + 184 := at_ 184 (by decide)
  have a188 : (buf + 184 + 4).toNat = buf.toNat + 188 := by rw [UInt64.add_assoc]; exact at_ 188 (by decide)
  have a0 : (buf + 184 + 0).toNat = buf.toNat + 184 := by rw [UInt64.add_zero]; exact a184
  have h12 : (12 : UInt64).toNat = 12 := rfl
  have hi : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  refine ⟨(storeU32_quiet _ _ _).bind fun _ => storeU64_quiet _ _ _,
    (scratch_store32 (by omega)).bind fun _ => scratch_store64 (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Nat.le_refl _, ?_⟩, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.length_nil, a40, a72] <;> omega
  · intro e h; rcases List.mem_cons.1 h with rfl | h; exact fromIn; rcases List.mem_singleton.1 h with rfl; exact toIn
  · intro a h; rcases List.mem_cons.1 h with rfl | h; exact fromIn; rcases List.mem_singleton.1 h with rfl; exact toIn
  · change buf.toNat ≤ (buf + 184).toNat; omega
  · change (buf + 184).toNat + (12 : UInt64).toNat ≤ _; omega

set_option maxHeartbeats 800000 in
@[calls_clear_lemma]
theorem sysTransferZeroSdk_runsSame : RunsSameGuarded (fun _ => Seen cpiPriv) sysTransferZeroSdk := by
  rw [sysTransferZeroSdk_eq]
  intro x s contract stack _
  have sp : s.stackSp = stackCell :=
    (congrArg (fun h => h.stackSp) contract.inputRep.2.symm).trans
      (stackStart_of contract.inputRep.2 contract.modelStackStart)
  obtain ⟨specs, ixLen, valid, records⟩ := contract.callerSlotsValid
  have slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs :=
    (congrArg (fun h => h.callerSlots) contract.inputRep.2.symm).trans (contract.ptrEq ▸ records)
  have validAt : ValidSerializedInput s ACC_MEM_LO specs ixLen := contract.ptrEq ▸ valid
  let g := guardHandler (Seen cpiPriv) s.cpiHandler
  unfold sysTransferZeroSdkMain
  rcases parsed validAt 4 (by decide) Err.invalidAccountData with fails | ⟨count, fresh, goes⟩
  · rw [fails { s with cpiHandler := g } rfl, fails s rfl]; rfl
  rw [goes { s with cpiHandler := g } rfl, goes s rfl]
  let p := parsedCursor specs ixLen 4
  have holds : Holds ((List.finRange 4).map p.slot) s := by
    refine ⟨⟨?_, ?_, ?_⟩, by rw [sp]; exact Nat.le_refl _⟩
    · intro cs hcs; rw [slots] at hcs; exact slot_of_valid validAt cs hcs
    · intro a ha; rcases List.mem_map.1 ha with ⟨i, _, rfl⟩
      exact (parsed_account validAt (by omega) (fresh i) slots).1
    · intro a ha b hb; rcases List.mem_map.1 ha with ⟨i, _, rfl⟩; rcases List.mem_map.1 hb with ⟨j, _, rfl⟩
      exact parsed_apart validAt (by omega) (by omega) (fresh i) (fresh j) slots
  have hroom : AllocBound.frameTop callDepthCpi + 200 ≤ s.stackSp.toNat := by
    have h1 : AllocBound.frameTop callDepthCpi = 0x200021000 := rfl
    have h2 : stackCell.toNat = 0x20003FFF8 := by decide
    rw [sp, h1, h2]; omega
  exact transfer_same holds (mem_slots p 2) (mem_slots p 0) (mem_slots p 1) hroom

/-! ## The proved sentence -/

/-- `systemOwned`, for a step of the model. -/
theorem systemOwned_entry
    {d : Deployment}
    (hEntry : d.entrypoint = sysTransferZeroSdk)
    {c c' : Chain} {fromM toM sysM extM : TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (hES : EntryStep d c (.ours [fromM, toM, sysM, extM] sg data calls) c')
    (hFromTo : fromM.key ≠ toM.key)
    (hFromSys : fromM.key ≠ sysM.key)
    (hToSys : toM.key ≠ sysM.key)
    (hFromExt : fromM.key ≠ extM.key)
    (hToExt : toM.key ≠ extM.key)
    (hSysExt : sysM.key ≠ extM.key)
    (hSys : sysM.key = systemProgId)
    (hFromNonExe : (c.acctOrEmpty fromM.key).executable = false)
    (hToNonExe : (c.acctOrEmpty toM.key).executable = false) :
    (c.acctOrEmpty fromM.key).owner = systemProgId := by
  match hES with
  | .ours (cpi := cpi) (linked := linked) (returns := returns) (post := post) policy _ bounds _ ok _ _ =>
    rw [hEntry, sysTransferZeroSdk_eq] at ok
    let s0 : SvmState := { serializeTxWithCpi c [fromM, toM, sysM, extM] sg data d.progId cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns }
    change sysTransferZeroSdkMain ACC_MEM_LO s0 = .ok () post at ok
    let specs := txAccSpecs c [fromM, toM, sysM, extM] sg
    have hValid : ValidSerializedInput s0 ACC_MEM_LO specs (UInt64.ofNat data.size) := by
      have hv := serializeTxWithCpi_valid_input_of_bounds c [fromM, toM, sysM, extM] sg data d.progId cpi bounds
      exact ValidSerializedInput.of_mem_eq (s1 := serializeTxWithCpi c [fromM, toM, sysM, extM] sg data d.progId cpi) rfl hv
    have hRecs : s0.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs := rfl
    unfold sysTransferZeroSdkMain at ok
    rcases parsed hValid 4 (by decide) Err.invalidAccountData with fails | ⟨_, fresh, goes⟩
    · rw [fails s0 rfl] at ok; cases ok
    rw [goes s0 rfl] at ok
    have hLen : specs.length = 4 := txAccSpecs_length c [fromM, toM, sysM, extM] sg
    have hFind1 : findKeyIdx toM.key [fromM.key] = none := by
      simp [findKeyIdx, hFromTo]
    have hFind2 : findKeyIdx sysM.key [fromM.key, toM.key] = none := by
      simp [findKeyIdx, hFromSys, hToSys]
    have hFind3 : findKeyIdx extM.key [fromM.key, toM.key, sysM.key] = none := by
      simp [findKeyIdx, hFromExt, hToExt, hSysExt]
    have hnd0 : (specs[0]'(by omega)).isDup = false := by
      simp [specs, txAccSpecs, txAccSpecsAux, findKeyIdx]
    have hnd1 : (specs[1]'(by omega)).isDup = false := by
      simp [specs, txAccSpecs, txAccSpecsAux, hFind1]
    have hnd2 : (specs[2]'(by omega)).isDup = false := by
      simp [specs, txAccSpecs, txAccSpecsAux, hFind2]
    have hSlot0 := hValid.slotsValid 0 (by omega)
    have hSlot1 := hValid.slotsValid 1 (by omega)
    have hSlot2 := hValid.slotsValid 2 (by omega)
    unfold ValidAccSlot at hSlot0 hSlot1 hSlot2
    simp only [hnd0, Bool.false_eq_true, ↓reduceIte] at hSlot0
    simp only [hnd1, Bool.false_eq_true, ↓reduceIte] at hSlot1
    simp only [hnd2, Bool.false_eq_true, ↓reduceIte] at hSlot2
    have hLo0 : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := by
      have := hValid.accPtr_toNat (k := 0) (by omega); omega
    have hLo1 : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat := by
      have := hValid.accPtr_toNat (k := 1) (by omega); omega
    have hLo2 : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 2).toNat := by
      have := hValid.accPtr_toNat (k := 2) (by omega); omega
    have hStrideGe : ∀ (k : Nat) (hk : k < specs.length), (specs[k]'hk).isDup = false →
        88 ≤ (specs[k]'hk).stride.toNat := fun k hk hnd => by
      have hS := hValid.slotsValid k hk; unfold ValidAccSlot at hS
      simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hS
      unfold SerializedAccSpec.stride; simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      have := (accStride_bounds _ hS.2.2.2.2.2.2.2.2).1
      change 88 ≤ (((specs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat; omega
    have hNW0 : (accPtr ACC_MEM_LO specs 0).toNat + 88 ≤ 2 ^ 64 := by
      have := hValid.accPtr_toNat (k := 0) (by omega); have := hValid.noWrap
      have := accOffsetNat_succ (accs := specs) (k := 0) (by omega)
      have := accOffsetNat_le_total (accs := specs) (k := 0 + 1) (by omega)
      have := hStrideGe 0 (by omega) hnd0; omega
    have hNW1 : (accPtr ACC_MEM_LO specs 1).toNat + 88 ≤ 2 ^ 64 := by
      have := hValid.accPtr_toNat (k := 1) (by omega); have := hValid.noWrap
      have := accOffsetNat_succ (accs := specs) (k := 1) (by omega)
      have := accOffsetNat_le_total (accs := specs) (k := 1 + 1) (by omega)
      have := hStrideGe 1 (by omega) hnd1; omega
    have hNW2 : (accPtr ACC_MEM_LO specs 2).toNat + 88 ≤ 2 ^ 64 := by
      have := hValid.accPtr_toNat (k := 2) (by omega); have := hValid.noWrap
      have := accOffsetNat_succ (accs := specs) (k := 2) (by omega)
      have := accOffsetNat_le_total (accs := specs) (k := 2 + 1) (by omega)
      have := hStrideGe 2 (by omega) hnd2; omega
    have hKey0 : accKey s0 (accPtr ACC_MEM_LO specs 0) = fromM.key := by
      have := hSlot0.2.2.2.2.1; simpa [specs, txAccSpecs, txAccSpecsAux, findKeyIdx, accKey] using this
    have hKey1 : accKey s0 (accPtr ACC_MEM_LO specs 1) = toM.key := by
      have := hSlot1.2.2.2.2.1; simpa [specs, txAccSpecs, txAccSpecsAux, hFind1, accKey] using this
    have hKey2 : accKey s0 (accPtr ACC_MEM_LO specs 2) = systemProgId := by
      have h2' : accKey s0 (accPtr ACC_MEM_LO specs 2) = sysM.key := by
        have := hSlot2.2.2.2.2.1; simpa [specs, txAccSpecs, txAccSpecsAux, hFind2, accKey] using this
      exact h2'.trans hSys
    have hOwn0 : accOwner s0 (accPtr ACC_MEM_LO specs 0) = (c.acctOrEmpty fromM.key).owner := by
      have := hSlot0.2.2.2.2.2.1; simpa [specs, txAccSpecs, txAccSpecsAux, findKeyIdx, accOwner] using this
    have hDisj01 : spansDisjoint (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 8
        (accPtr ACC_MEM_LO specs 1 + ABI.accLamportsOffset) 8 := by
      have h0 := hValid.accPtr_toNat (k := 0) (by omega)
      have h1 := hValid.accPtr_toNat (k := 1) (by omega)
      have hStep : accOffsetNat specs 1 = accOffsetNat specs 0 + (specs[0]'(by omega)).stride.toNat :=
        accOffsetNat_succ (accs := specs) (k := 0) (by omega)
      have hWide := hStrideGe 0 (by omega) hnd0
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have ha0 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs 0) (b := ABI.accLamportsOffset) (by omega)
      have ha1 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs 1) (b := ABI.accLamportsOffset) (by omega)
      unfold spansDisjoint; omega
    have hRec0 : OwnRecord s0 (accPtr ACC_MEM_LO specs 0) := by
      intro cs hcs hExe hK
      rw [hRecs] at hcs
      obtain ⟨j, hj, _, rfl⟩ := mem_callerSlotsOfSpecs.1 hcs
      rw [memReadBytes_32_eq_pubkeyToBytes s0 _] at hK
      change (callerSlotOfSpec (accPtr ACC_MEM_LO specs j) (specs[j]'hj)).key =
        pubkeyToBytes (accKey s0 (accPtr ACC_MEM_LO specs 0)) at hK
      rw [hKey0] at hK
      have hj4 : j < 4 := by rwa [hLen] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · simp [callerSlotOfSpec, specs, txAccSpecs, txAccSpecsAux, findKeyIdx, hFromNonExe] at hExe
      · simp [callerSlotOfSpec, specs, txAccSpecs, txAccSpecsAux, hFind1] at hK
        exact absurd (pubkeyToBytes_injective hK).symm hFromTo
      · simp [callerSlotOfSpec, specs, txAccSpecs, txAccSpecsAux, hFind2] at hK
        exact absurd (pubkeyToBytes_injective hK).symm hFromSys
      · simp [callerSlotOfSpec, specs, txAccSpecs, txAccSpecsAux, hFind3] at hK
        exact absurd (pubkeyToBytes_injective hK).symm hFromExt
    have hRec1 : OwnRecord s0 (accPtr ACC_MEM_LO specs 1) := by
      intro cs hcs hExe hK
      rw [hRecs] at hcs
      obtain ⟨j, hj, _, rfl⟩ := mem_callerSlotsOfSpecs.1 hcs
      rw [memReadBytes_32_eq_pubkeyToBytes s0 _] at hK
      change (callerSlotOfSpec (accPtr ACC_MEM_LO specs j) (specs[j]'hj)).key =
        pubkeyToBytes (accKey s0 (accPtr ACC_MEM_LO specs 1)) at hK
      rw [hKey1] at hK
      have hj4 : j < 4 := by rwa [hLen] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · simp [callerSlotOfSpec, specs, txAccSpecs, txAccSpecsAux, findKeyIdx] at hK
        exact absurd (pubkeyToBytes_injective hK) hFromTo
      · simp [callerSlotOfSpec, specs, txAccSpecs, txAccSpecsAux, hFind1, hToNonExe] at hExe
      · simp [callerSlotOfSpec, specs, txAccSpecs, txAccSpecsAux, hFind2] at hK
        exact absurd (pubkeyToBytes_injective hK).symm hToSys
      · simp [callerSlotOfSpec, specs, txAccSpecs, txAccSpecsAux, hFind3] at hK
        exact absurd (pubkeyToBytes_injective hK).symm hToExt
    have hSp : s0.stackSp = STACK_MEM_HI := rfl
    have hRes := systemTransfer_ok_of_model
      (fun mem inv hSysInv hOp => policy.1 mem inv (Or.inl ⟨hSysInv, by rw [hOp]; decide⟩))
      rfl (by rw [hSp]; decide) (by rw [hSp]; decide) hLo2 hNW2 hKey2 hLo0 hNW0 hLo1 hNW1
      hDisj01 (by rw [hKey0, hKey1]; exact hFromTo) hRec0 hRec1 ok
    rw [← hOwn0]
    exact hRes.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- **The source of every accepted run is owned by the System program.** For the certified file and its real steps.
    On Solana it is false: the test runs that file with a source that the program itself owns. -/
theorem systemOwned
    {so : ByteArray} {d : Deployment}
    (hEntry : d.entrypoint = sysTransferZeroSdk)
    (hCert : CertifiedElf so sysTransferZeroSdk)
    {c c' : Chain} {fromM toM sysM extM : TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (hStep : ElfStep so d c (.ours [fromM, toM, sysM, extM] sg data calls) c')
    (hFromTo : fromM.key ≠ toM.key)
    (hFromSys : fromM.key ≠ sysM.key)
    (hToSys : toM.key ≠ sysM.key)
    (hFromExt : fromM.key ≠ extM.key)
    (hToExt : toM.key ≠ extM.key)
    (hSysExt : sysM.key ≠ extM.key)
    (hSys : sysM.key = systemProgId)
    (hFromNonExe : (c.acctOrEmpty fromM.key).executable = false)
    (hToNonExe : (c.acctOrEmpty toM.key).executable = false) :
    (c.acctOrEmpty fromM.key).owner = systemProgId :=
  systemOwned_entry hEntry (elfStep_sound so d (hEntry ▸ hCert) c _ c' hStep)
    hFromTo hFromSys hToSys hFromExt hToExt hSysExt hSys hFromNonExe hToNonExe

#print axioms systemOwned

end Examples.SystemTransferZero
