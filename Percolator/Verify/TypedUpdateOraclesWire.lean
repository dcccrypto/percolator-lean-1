/-
  Percolator.Verify.TypedUpdateOraclesWire
  Op 27 (`handleUpdateOracles`): `HandlerPres w .updateOracles`.
-/
import Percolator.Verify.TypedRefreshLegsWire
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedCensorshipBounds
namespace Percolator.Verify.TypedUpdateOraclesWire
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.HandlerAuto
open LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs
open Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedRefreshLegsWire (slot_after_nonDup notDirty_of_ge span_sub_dirty data_unchanged dataSpanValid
  inDirty_mono nonDup_stride_ge' accOffsetNat_add_stride_le_of_lt' fullBundle_slotPtr_ge_accLo)

section Geometry
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}

/-- Every serialized slot (duplicate stub or full account) occupies at least 8 bytes. -/
theorem stride_ge8 (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j < metas.length) :
    8 ≤ ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).stride.toNat := by
  by_cases hd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = true
  · have h8 : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).stride = 8 := by
      simp [SerializedAccSpec.stride, hd]
    rw [h8]
    exact Nat.le_refl _
  · have hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
      simpa using hd
    have := nonDup_stride_ge' progId hB hj hnd
    omega

/-- Slots are laid out in index order with at least 8 bytes each. -/
theorem slot_lt (b : TxSlotBundle c metas signers ix progId n) {j i : Nat} (hji : j < i) (hi : i < metas.length) :
    (b.slotPtr j).toNat + 8 ≤ (b.slotPtr i).toNat := by
  have hv := b.validInput
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; omega
  have hi' : i < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hi
  have hpj : (b.slotPtr j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs j :=
    hv.accPtr_toNat (Nat.le_of_lt hj')
  have hpi : (b.slotPtr i).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs i :=
    hv.accPtr_toNat (Nat.le_of_lt hi')
  have hLe := accOffsetNat_add_stride_le_of_lt' (specs := txAccSpecs c metas signers) hji hi'
  have h8 := stride_ge8 b.hB progId (by omega : j < metas.length)
  replace hpj : (b.slotPtr j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) j := hpj
  replace hpi : (b.slotPtr i).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) i := hpi
  omega

/-- The leading marker byte of ANY slot (duplicate stub or full account) is outside every dirty data span. -/
theorem slot_byte_clean (b : TxSlotBundle c metas signers ix progId n) {s : SvmState} {l : List Nat}
    (hMem : MemStackOr b.sPre s (b.inDirtyDataSlots l)) {j : Nat} (hj : j < metas.length) :
    s.mem (b.slotPtr j) = b.sPre.mem (b.slotPtr j) := by
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hpj : (b.slotPtr j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs j :=
    b.validInput.accPtr_toNat (Nat.le_of_lt hj')
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  apply hMem
  rintro (hs | ⟨i, _, hnd, hxi⟩)
  · omega
  · have hI := b.slot_info hnd
    have hPD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    change inSpanNat (AccountView.dataPtr (b.slotPtr i.val)) _ (b.slotPtr j) at hxi
    unfold inSpanNat at hxi
    rw [hPD] at hxi
    rcases Nat.lt_trichotomy i.val j with hlt | heq | hgt
    · have := slot_after_nonDup b hnd hlt hj
      omega
    · subst heq
      omega
    · have := slot_lt b hgt (Nat.lt_of_lt_of_le i.isLt b.hLen)
      omega

/-- `nextCursor` walks from any slot to the next slot after writes confined to dirty data spans. -/
theorem nextCursor_dirty (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {s : SvmState} {l : List Nat}
    (hMem : MemStackOr (fullBundle hB progId).sPre s ((fullBundle hB progId).inDirtyDataSlots l))
    {j : Nat} (hj : j < metas.length) :
    AccountView.nextCursor ((fullBundle hB progId).slotPtr j) s = .ok ((fullBundle hB progId).slotPtr (j + 1)) s := by
  have pre := (fullBundle hB progId).nextCursor_at hj
  have hm : s.readU8 ((fullBundle hB progId).slotPtr j) = (fullBundle hB progId).sPre.readU8 ((fullBundle hB progId).slotPtr j) :=
    slot_byte_clean (fullBundle hB progId) hMem hj
  rw [nextCursor_ok_iff] at pre ⊢
  refine ⟨rfl, ?_⟩
  obtain ⟨-, hn⟩ := pre
  rw [hm]
  by_cases hmk : ((fullBundle hB progId).sPre.readU8 ((fullBundle hB progId).slotPtr j) == ABI.nonDupMarker) = true
  · have hnd : (fullBundle hB progId).nonDup ⟨j, hj⟩ = true :=
      (CommitCoverage.full_nonDup hB _).2 (nonDup_of_marker_on_validInput (fullBundle hB progId).validInput
        (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hj) (beq_iff_eq.mp hmk))
    have hHdr : AccMemUnchanged (fullBundle hB progId).sPre s ((fullBundle hB progId).slotPtr j) 88 :=
      (fullBundle hB progId).hdr_unchanged_of_inDirtyDataSlots hMem hnd
    have hb : ((fullBundle hB progId).slotPtr j).toNat + 88 + ((fullBundle hB progId).acct ⟨j, hj⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := ((fullBundle hB progId).slot_info hnd).2.1
    have e80 := ptr_add (b := (fullBundle hB progId).slotPtr j) ABI.accDataLenOffset 80 rfl (by omega)
    have r64 : s.readU64 ((fullBundle hB progId).slotPtr j + ABI.accDataLenOffset) =
        (fullBundle hB progId).sPre.readU64 ((fullBundle hB progId).slotPtr j + ABI.accDataLenOffset) :=
      (readU64_eq_of_mem_agree (by omega) (fun x hx => hHdr x (by
        unfold inSpanNat at hx; unfold inSpan; have : (88 : UInt64).toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl
        omega))).symm
    rw [r64]
    exact hn
  · have hf := (Bool.not_eq_true _).mp hmk
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hn ⊢
    exact hn

/-- Guard facts of a market slot whose `requireWritable` / `checkOwnedMagic` ran at a state `s` that agrees with
`b.sPre` from this slot onwards. -/
theorem mkt_guard_facts (b : TxSlotBundle c metas signers ix progId n) {j : Fin n}
    (hNd : b.nonDup j = true) {s : SvmState}
    (hAg : ∀ x : Ptr, (b.slotPtr j.val).toNat ≤ x.toNat → s.mem x = b.sPre.mem x)
    (hPid : (b.slotPtr j.val).toNat ≤ b.progIdPtr.toNat) (hPidNW : b.progIdPtr.toNat + 32 ≤ 2 ^ 64)
    (hW : s.readU8 (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0)
    (hOwn : accOwner s (b.slotPtr j.val) = readPubkey s b.progIdPtr)
    (hLen : s.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = Market.size)
    (hMag : s.readU32 (b.slotPtr j.val + ABI.accDataOffset) = MAGIC_MARKET) :
    metaIsWritable metas (b.key j) = true ∧ ∃ mAcct : ChainAcct, c.accts (b.key j) = some mAcct ∧
      IsMktAcct progId mAcct ∧ SpanValid (b.dataPtr j.val) Market.size := by
  have hInfo := b.slot_info hNd
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hLo : ACC_MEM_LO.toNat = 17179869184 := rfl
  have e2 := ptr_add (b := b.slotPtr j.val) ABI.accIsWritableOffset 2 rfl (by omega)
  have hPidAg : readPubkey s b.progIdPtr = readPubkey b.sPre b.progIdPtr :=
    readPubkey_eq_of_mem_agree hPidNW (fun x hx => hAg x (by unfold inSpanNat at hx; omega))
  obtain ⟨mAcct, hmSome, hmOwn, hmSz, hmMag, hmSv⟩ := b.unpack_owned_magic_slot_of_agree hNd (by decide)
    (fun x hx => hAg x hx.1)
    (hOwn.trans (hPidAg.trans b.lift_progId)) hLen hMag
  exact ⟨hInfo.2.2.2.2.2.2.2.2.1.mp fun h0 => hW ((hAg _ (by omega)).trans h0), mAcct, hmSome,
    ⟨hmOwn, hmSz, hmMag⟩, hmSv⟩
/-- Every byte at or after the end of the serialized accounts is outside every dirty data span. -/
theorem notDirty_end (b : TxSlotBundle c metas signers ix progId n) {l : List Nat} {x : Ptr}
    (hx : (afterAccsPtr ACC_MEM_LO b.specs).toNat ≤ x.toNat) : ¬ b.inDirtyDataSlots l x := by
  rintro ⟨i, hi, hnd, hxi⟩
  have hI := b.slot_info hnd
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  change inSpanNat (AccountView.dataPtr (b.slotPtr i.val)) _ x at hxi
  unfold inSpanNat at hxi
  rw [hPD] at hxi
  have hi' : i.val < (txAccSpecs c metas signers).length := by
    rw [txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt b.hLen
  have hpi : (b.slotPtr i.val).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) i.val :=
    b.validInput.accPtr_toNat (Nat.le_of_lt hi')
  have hend : (afterAccsPtr ACC_MEM_LO b.specs).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length :=
    b.validInput.accPtr_toNat (Nat.le_refl _)
  have hLe := accOffsetNat_add_stride_le_total hi'
  have hGe := nonDup_stride_ge' progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd)
  have h3 : (b.acct i).data.size =
      (c.acctOrEmpty (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data.size := rfl
  have h4 : ((txAccSpecs c metas signers)[i.val]'hi').stride.toNat =
      ((txAccSpecs c metas signers)[i.val]'(by rw [txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt b.hLen)).stride.toNat := rfl
  unfold totalAccsBytes at hLe
  omega

/-- Facts about an authority slot `i` that is a full account and whose header is untouched since `b.sPre`:
its signer flag is set (so its key is a transaction signer) and its key bytes read as `b.key i`. -/
theorem authSlot_facts (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (hnd : b.nonDup i = true)
    {s : SvmState} (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hSig : s.readU8 (b.slotPtr i.val + ABI.accIsSignerOffset) ≠ 0) :
    b.key i ∈ signers ∧ b.sPre.readU8 (b.slotPtr i.val + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
  have hI := b.slot_info hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have e1 := ptr_add (b := b.slotPtr i.val) ABI.accIsSignerOffset 1 rfl (by omega)
  have e8 := ptr_add (b := b.slotPtr i.val) 8 8 rfl (by omega)
  have hSigEq : s.readU8 (b.slotPtr i.val + ABI.accIsSignerOffset) =
      b.sPre.readU8 (b.slotPtr i.val + ABI.accIsSignerOffset) :=
    (readU8_eq_of_mem_agree (fun x hx => (hHdr x (by
      unfold inSpanNat at hx; unfold inSpan; rw [h88]; omega)).symm))
  have hSig' : b.sPre.readU8 (b.slotPtr i.val + ABI.accIsSignerOffset) ≠ 0 := hSigEq ▸ hSig
  refine ⟨hI.2.2.2.2.2.2.2.1.mp hSig', hSig', ?_⟩
  have hk : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 := e8
  have hKeyEq : readPubkey s (AccountView.keyPtr (b.slotPtr i.val)) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) :=
    readPubkey_eq_of_mem_agree (by omega)
      (fun x hx => (hHdr x (by
        unfold inSpanNat at hx; unfold inSpan; rw [h88]; omega)).symm)
  rw [hKeyEq]
  exact hI.2.2.2.1
end Geometry

section Pair

theorem sidePay_stack {m delta : UInt64} {side : Bool} {s t : SvmState} (room : StackRoom s 24)
    (run : applySidePay m side delta s = .ok () t) : StackStep s t 24 := by
  by_cases hz : delta = 0
  · simp only [applySidePay, hz, beq_self_eq_true, ↓reduceIte] at run
    cases run
    unfold StackStep
    omega
  unfold applySidePay at run
  cases side
  · svm_symexec +split run using [winnerGainK]
    all_goals (unfold StackStep at *; omega)
  · svm_symexec +split run using [winnerGainK]
    all_goals (unfold StackStep at *; omega)

theorem updateOracleOne_guards (mkt auth : AccountView) (progId rec curSlot : UInt64) {s s' : SvmState}
    (h : updateOracleOne mkt auth progId rec curSlot s = .ok () s') :
    s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s mkt = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ s.readU32 (mkt + ABI.accDataOffset) = MAGIC_MARKET := by
  unfold updateOracleOne at h
  svm_symexec h
  exact ⟨hwritable, howned, howned_1, howned_2⟩

/-- The authority account of one Op 27 pair has its signer flag set and its key equals the market's stored
`oracleAuth`, and the market was `STATUS_ACTIVE` (the Op 4 checks `requireSigner oracleAuth`, the status check
and `require_oracleAuth`, which `updateOracleOne` runs). -/
theorem updateOracleOne_auth (mkt auth : AccountView) (progId rec curSlot : UInt64) {s s' : SvmState}
    (h : updateOracleOne mkt auth progId rec curSlot s = .ok () s') :
    s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      (Market.read s (AccountView.dataPtr mkt)).oracleAuth = readPubkey s (AccountView.keyPtr auth) ∧
      (Market.read s (AccountView.dataPtr mkt)).status = STATUS_ACTIVE := by
  unfold updateOracleOne at h
  svm_symexec h
  exact ⟨hsigner, by simpa [Market.read] using hkey, by simpa [Market.read] using hreq⟩

theorem updateOracleOne_post (mkt auth : AccountView) (progId rec curSlot : UInt64) {s s' : SvmState}
    (room : StackRoom s 360) (hv : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : updateOracleOne mkt auth progId rec curSlot s = .ok () s') :
    StackStep s s' 64 ∧ MemStackOr s s' (inSpan (AccountView.dataPtr mkt) Market.size) := by
  obtain ⟨hr1, hr2⟩ := room
  unfold updateOracleOne at h
  svm_symexec +split h using [TypedSimpleSpecs.sidePay_writes]
  all_goals
    try have hsp := sidePay_stack ⟨by unfold StackStep at *; omega, by unfold StackStep at *; omega⟩ happlySidePay
    refine ⟨by unfold StackStep at *; omega, ?_⟩
    apply (hframe.to_memStackOr hr2).weaken
    change SpanValid (AccountView.dataPtr mkt) Market.size at hv
    svm_wall_sub
  all_goals exact fun _ => wSpan_inSpan hv (by decide)

end Pair

section Loop
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

/-- Op 27 oracle-step facts of one market: the strict per-slot rate limit and the clamp. -/
def OracleStepFacts (slot : UInt64) (pre post : Market) : Prop :=
  pre.lastOracleSlot < slot ∧ post.lastOracleSlot = slot ∧ 0 < post.markPrice.toNat ∧ post.markPrice ≤ MAX_PRICE ∧
    (¬ (pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) →
      (if post.markPrice ≥ pre.markPrice then post.markPrice - pre.markPrice
        else pre.markPrice - post.markPrice).toNat ≤
      pre.markPrice.toNat * (if slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
        else pre.maxMoveBps).toNat / BPS_DEN.toNat)

theorem oracleStepFacts_of_rules {s : SvmState} {rec slot : UInt64} {pre post : Market}
    (h : TypedCoreExactRules.OneRules s rec slot pre post) : OracleStepFacts slot pre post := by
  dsimp only [TypedCoreExactRules.OneRules] at h
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, -, -, -⟩ := h
  refine ⟨h1, h5, h4 ▸ h2, h4 ▸ h3, fun hn => ?_⟩
  have := (h8 hn).1
  rw [h4]
  exact Nat.le_trans (Nat.le_add_right _ _) this

theorem keep_of_one_rules {s : SvmState} {rec slot : UInt64} {pre post : Market}
    (rules : TypedCoreExactRules.OneRules s rec slot pre post) : TypedSimpleWire.MktKeep post pre := by
  have eq := rules.2.2.2.2.2.2.2.2.2.2
  have framed := congrArg (fun m => { m with premiumEwma := pre.premiumEwma }) eq
  exact (congrArg (TypedSimpleWire.MktKeep post) framed).mp ⟨rfl, rfl, rfl, id⟩

/-- Pointer to the 17-byte record of pair `j`, given the pointer `rec0` to the first record. -/
def recPtr (rec0 : Ptr) (j : Nat) : Ptr := rec0 + UInt64.ofNat (17 * j)

theorem recPtr_succ (rec0 : Ptr) (j : Nat) : recPtr rec0 j + 17 = recPtr rec0 (j + 1) := by
  unfold recPtr
  rw [Nat.mul_succ, UInt64.ofNat_add, UInt64.add_assoc]
  rfl

theorem recPtr_toNat {rec0 : Ptr} {j : Nat} (h : rec0.toNat + 17 * j < 2 ^ 64) :
    (recPtr rec0 j).toNat = rec0.toNat + 17 * j := by
  unfold recPtr
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 17 * j < 2 ^ 64)]
  exact Nat.mod_eq_of_lt h

/-- The record bytes read by `OneRules` agree between two states that agree on the record. -/
theorem oneRules_of_agree {s t : SvmState} {rec cs : UInt64} {pre post : Market}
    (hNW : rec.toNat + 17 ≤ 2 ^ 64) (hAg : ∀ x : Ptr, rec.toNat ≤ x.toNat → s.mem x = t.mem x)
    (h : TypedCoreExactRules.OneRules s rec cs pre post) : TypedCoreExactRules.OneRules t rec cs pre post := by
  have e8 := ptr_add (b := rec) 8 8 rfl (by omega)
  have e9 := ptr_add (b := rec) 9 9 rfl (by omega)
  have h1 : s.readU64 (rec + 0) = t.readU64 (rec + 0) :=
    readU64_eq_of_mem_agree (by rw [UInt64.add_zero]; omega)
      (fun x hx => hAg x (by unfold inSpanNat at hx; rw [UInt64.add_zero] at hx; omega))
  have h2 : s.readU8 (rec + 8) = t.readU8 (rec + 8) :=
    readU8_eq_of_mem_agree (fun x hx => hAg x (by unfold inSpanNat at hx; omega))
  have h3 : s.readU64 (rec + 9) = t.readU64 (rec + 9) :=
    readU64_eq_of_mem_agree (by omega)
      (fun x hx => hAg x (by unfold inSpanNat at hx; omega))
  unfold TypedCoreExactRules.OneRules at h ⊢
  simp only [h1, h2, h3] at h
  exact h

def dirtyO (lo n : Nat) : List Nat := (List.range' lo n).map (2 * ·)

/-- Authorization of market pair `j` in the pre-state `s`: the authority account actually used is the full
account `ja` (the pair's own `auth_j` at slot `2j+1`, or `auth_1` at slot `1` when slot `2j+1` is a duplicate
stub with index byte `1`); its key is a transaction signer, its signer flag is set, and its key equals the
market's stored `oracleAuth`. -/
def AuthFacts (b : TxSlotBundle c metas signers ix progId metas.length) (s : SvmState) (j : Nat) : Prop :=
  ∃ (ja : Nat) (hja : ja < metas.length), b.nonDup ⟨ja, hja⟩ = true ∧
    (ja = 2 * j + 1 ∨ (ja = 1 ∧ ∃ h : 2 * j + 1 < metas.length, b.nonDup ⟨2 * j + 1, h⟩ = false ∧
        b.sPre.readU8 (b.slotPtr (2 * j + 1)) = 1)) ∧
    b.key ⟨ja, hja⟩ ∈ signers ∧ b.sPre.readU8 (b.slotPtr ja + ABI.accIsSignerOffset) ≠ 0 ∧
    (Market.read s (b.dataPtr (2 * j))).oracleAuth = b.key ⟨ja, hja⟩

def MktFacts (b : TxSlotBundle c metas signers ix progId metas.length) (rec0 : Ptr) (curSlot : UInt64)
    (s sEnd : SvmState) (j : Nat) : Prop :=
  ∃ hj : 2 * j < metas.length, b.nonDup ⟨2 * j, hj⟩ = true ∧
    metaIsWritable metas (b.key ⟨2 * j, hj⟩) = true ∧
    (∃ mAcct : ChainAcct, c.accts (b.key ⟨2 * j, hj⟩) = some mAcct ∧ IsMktAcct progId mAcct) ∧
    TypedSimpleWire.MktKeep (Market.read sEnd (b.dataPtr (2 * j))) (Market.read s (b.dataPtr (2 * j))) ∧
    OracleStepFacts curSlot (Market.read s (b.dataPtr (2 * j))) (Market.read sEnd (b.dataPtr (2 * j))) ∧
    AuthFacts b s j ∧
    TypedCoreExactRules.OneRules b.sPre (recPtr rec0 j) curSlot (Market.read s (b.dataPtr (2 * j)))
      (Market.read sEnd (b.dataPtr (2 * j))) ∧
    (Market.read s (b.dataPtr (2 * j))).status = STATUS_ACTIVE

def LoopPost (b : TxSlotBundle c metas signers ix progId metas.length) (rec0 : Ptr) (curSlot : UInt64) (k i : Nat)
    (s sEnd : SvmState) : Prop :=
  StackStep s sEnd (64 * (k - i)) ∧ MemStackOr s sEnd (b.inDirtyDataSlots (dirtyO i (k - i))) ∧
  ∀ j, i ≤ j → j < k → MktFacts b rec0 curSlot s sEnd j

variable (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
local notation "FB" => fullBundle hB progId

theorem updateOraclesLoop_spec {curSlot auth1 : UInt64} {k : Nat} (hMLen : 2 * k ≤ metas.length)
    (hA1 : 0 < k → ∃ h : 1 < metas.length, auth1 = (FB).slotPtr 1 ∧ (FB).nonDup ⟨1, h⟩ = true)
    {rec0 : Ptr} (hRecNW : rec0.toNat + 17 * k ≤ 2 ^ 64)
    (hFar : ∀ x : Ptr, rec0.toNat ≤ x.toNat →
      STACK_MEM_HI.toNat ≤ x.toNat ∧ ∀ l, ¬ (FB).inDirtyDataSlots l x) :
    ∀ (n i : Nat) (rec rem : UInt64) (s sEnd : SvmState), n = k - i → i ≤ k → rec = recPtr rec0 i →
      rem.toNat = k - i → StackRoom s (360 + 64 * (k - i)) →
      MemStackOr (FB).sPre s ((FB).inDirtyDataSlots (dirtyO 0 i)) →
      updateOraclesLoop (FB).progIdPtr curSlot auth1 ((FB).slotPtr (2 * i)) rec rem s = .ok () sEnd →
      LoopPost (FB) rec0 curSlot k i s sEnd := by
  intro n
  induction n with
  | zero =>
    intro i rec rem s sEnd hn hik hrec hrem hRoom hPre hOk
    have hrem0 : ¬ rem > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; change ¬ 0 < rem.toNat; omega
    rw [updateOraclesLoop, dite_eq_right hrem0] at hOk
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    exact ⟨⟨by omega, Nat.le_refl _⟩, MemStackOr.refl _ _, fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro i rec rem s sEnd hn hik hrec hrem hRoom hPre hOk
    have hik' : i < k := by omega
    have hjLt : 2 * i < metas.length := by omega
    have hrem0 : rem > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; change 0 < rem.toNat; omega
    rw [updateOraclesLoop, dite_eq_left hrem0] at hOk
    svm_symexec +split hOk
    have hHi := hRoom.2
    have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hLo := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hjLt)
    have hdirtyLt : ∀ m ∈ dirtyO 0 i, m < 2 * i := by
      intro m hm
      simp only [dirtyO, List.mem_map, List.mem_range'_1] at hm
      obtain ⟨a, ha, rfl⟩ := hm
      omega
    have hPnot : ∀ x : Ptr, ((FB).slotPtr (2 * i)).toNat ≤ x.toNat →
        ¬ (FB).inDirtyDataSlots (dirtyO 0 i) x := fun x hx => notDirty_of_ge FB hjLt hdirtyLt hx
    have hAg : ∀ x : Ptr, ((FB).slotPtr (2 * i)).toNat ≤ x.toNat → s.mem x = (FB).sPre.mem x :=
      fun x hx => hPre x (fun h => h.elim (fun hs => by omega) (hPnot x hx))
    have hNd : (FB).nonDup ⟨2 * i, hjLt⟩ = true :=
      (CommitCoverage.full_nonDup hB _).2 (nonDup_of_marker_on_validInput (FB).validInput
        (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hjLt)
        ((hAg _ (Nat.le_refl _)).symm.trans hreq))
    have hSlotEq : slot = (FB).slotPtr (2 * i + 1) := by
      have h1 := nextCursor_dirty hB progId hPre hjLt
      have h2 := hcursor.symm.trans h1
      exact (SvmStep.ok.inj h2).1
    subst hSlotEq
    obtain ⟨rr, s₂, hUpd, hOk⟩ := (bind_ok_iff ..).mp hOk
    obtain ⟨hWrt, hOwnS, hLenS, hMagS⟩ := updateOracleOne_guards _ _ _ _ _ hUpd
    have hPidB := (FB).disj_progId hNd
    obtain ⟨hWr, mAcct, hmSome, hmIs, hmSv⟩ := mkt_guard_facts (FB) (j := ⟨2 * i, hjLt⟩) hNd hAg
      (by omega) (by omega) hWrt hOwnS hLenS hMagS
    have hmAcct : (FB).acct ⟨2 * i, hjLt⟩ = mAcct := slotAcct_eq hmSome
    have hSzM : Market.size.toNat ≤ ((FB).acct ⟨2 * i, hjLt⟩).data.size := by
      rw [hmAcct, hmIs.2.1]; exact Nat.le_refl _
    have vM := dataSpanValid (FB) hNd hSzM
    have hRoom360 : StackRoom s 360 := hRoom.mono (by omega)
    obtain ⟨hStk1, hMemW⟩ := updateOracleOne_post _ _ _ _ _ hRoom360 vM hUpd
    have rules := TypedCoreExactRules.updateOracleOne_funding_and_snap _ _ _ _ _ s s₂ hRoom360.1 hHi hUpd vM
    have hKeep := keep_of_one_rules rules
    have hStep := oracleStepFacts_of_rules rules
    -- record bytes agree with the pre-state, so the per-pair rules hold against `b.sPre`
    have hRecN : rec.toNat = rec0.toNat + 17 * i := by
      rw [hrec]; exact recPtr_toNat (by omega)
    have hRules : TypedCoreExactRules.OneRules (FB).sPre rec curSlot (Market.read s (AccountView.dataPtr ((FB).slotPtr (2 * i))))
        (Market.read s₂ (AccountView.dataPtr ((FB).slotPtr (2 * i)))) :=
      oneRules_of_agree (s := s) (by omega)
        (fun x hx => (hPre x (fun h => h.elim (fun hs => by have := (hFar x (by omega)).1; omega)
          (fun hd => (hFar x (by omega)).2 _ hd)))) rules
    -- authorization: the authority account actually used is a signer and holds the market's `oracleAuth`
    obtain ⟨hSig, hAEq, hAct⟩ := updateOracleOne_auth _ _ _ _ _ hUpd
    have hj1 : 2 * i + 1 < metas.length := by omega
    have hAuth : AuthFacts (FB) s i := by
      by_cases hT : (s.readU8 ((FB).slotPtr (2 * i + 1)) == ABI.nonDupMarker) = true
      · simp only [hT, ↓reduceIte] at hSig hAEq
        have hnd1 : (FB).nonDup ⟨2 * i + 1, hj1⟩ = true :=
          (CommitCoverage.full_nonDup hB _).2 (nonDup_of_marker_on_validInput (FB).validInput
            (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hj1)
            ((slot_byte_clean (FB) hPre hj1).symm.trans (beq_iff_eq.mp hT)))
        obtain ⟨hKey, hSig', hPk⟩ := authSlot_facts (FB) hnd1 ((FB).hdr_unchanged_of_inDirtyDataSlots hPre hnd1) hSig
        exact ⟨2 * i + 1, hj1, hnd1, Or.inl rfl, hKey, hSig', hAEq.trans hPk⟩
      · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hSig hAEq
        obtain ⟨h1, hA1eq, hnd1⟩ := hA1 (by omega)
        subst hA1eq
        have hTag : s.readU8 ((FB).slotPtr (2 * i + 1)) = 1 := by
          rcases hreq_1 with h | h
          · exact absurd (beq_iff_eq.mpr h) hT
          · exact h
        have hTag' : (FB).sPre.readU8 ((FB).slotPtr (2 * i + 1)) = 1 :=
          (slot_byte_clean (FB) hPre hj1).symm.trans hTag
        have hdup : (FB).nonDup ⟨2 * i + 1, hj1⟩ = false := by
          cases hb : (FB).nonDup ⟨2 * i + 1, hj1⟩
          · rfl
          · exfalso
            have := ((FB).slot_info hb).2.2.1
            change (FB).sPre.readU8 ((FB).slotPtr (2 * i + 1)) = ABI.nonDupMarker at this
            rw [hTag'] at this
            exact absurd this (by decide)
        obtain ⟨hKey, hSig', hPk⟩ := authSlot_facts (FB) hnd1 ((FB).hdr_unchanged_of_inDirtyDataSlots hPre hnd1) hSig
        exact ⟨1, h1, hnd1, Or.inr ⟨rfl, hj1, hdup, hTag'⟩, hKey, hSig', hAEq.trans hPk⟩
    have hMemW' : MemStackOr s s₂ ((FB).inDirtyDataSlots [2 * i]) :=
      hMemW.weaken (fun x hx => span_sub_dirty (FB) hNd (i := ⟨2 * i, hjLt⟩) (by simp) hSzM hx)
    have hL1 : ∀ m ∈ [2 * i], m ∈ dirtyO 0 (i + 1) := by
      intro m hm
      simp only [List.mem_singleton] at hm
      subst hm
      simp only [dirtyO, List.mem_map, List.mem_range'_1]
      exact ⟨i, by omega, rfl⟩
    have hL2 : ∀ m ∈ dirtyO 0 i, m ∈ dirtyO 0 (i + 1) := by
      intro m hm
      simp only [dirtyO, List.mem_map, List.mem_range'_1] at hm ⊢
      obtain ⟨a, ha, rfl⟩ := hm
      exact ⟨a, by omega, rfl⟩
    have hPre' : MemStackOr (FB).sPre s₂ ((FB).inDirtyDataSlots (dirtyO 0 (i + 1))) :=
      (hPre.trans hMemW').weaken (fun x hx => hx.elim (inDirty_mono (FB) hL2) (inDirty_mono (FB) hL1))
    obtain ⟨nxt, s₄, hCur, hRec⟩ := (bind_ok_iff ..).mp hOk
    have hNxt : nxt = (FB).slotPtr (2 * (i + 1)) ∧ s₄ = s₂ := by
      have h1 := nextCursor_dirty hB progId hPre' (by omega : 2 * i + 1 < metas.length)
      have h2 := hCur.symm.trans h1
      have h3 := SvmStep.ok.inj h2
      exact ⟨by rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]; exact h3.1, h3.2⟩
    obtain ⟨hn1, hs4⟩ := hNxt
    subst hn1
    rw [hs4] at hRec
    have hRem' : (rem - 1).toNat = k - (i + 1) := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
    have hRoom' : StackRoom s₂ (360 + 64 * (k - (i + 1))) :=
      StackStep.room_after (need := 360 + 64 * (k - (i + 1))) (k := 64) (hRoom.mono (by omega)) hStk1
    obtain ⟨hS', hF', hMk'⟩ := ih (i + 1) (rec + 17) (rem - 1) s₂ sEnd (by omega) (by omega)
      (by rw [hrec]; exact recPtr_succ rec0 i) hRem' hRoom' hPre' hRec
    refine ⟨?_, ?_, ?_⟩
    · have := hS'.1; have := hS'.2; have := hStk1.1; have := hStk1.2
      unfold StackStep
      have e : 64 * (k - i) = 64 * (k - (i + 1)) + 64 := by omega
      rw [e]; omega
    · have hL : ∀ m ∈ [2 * i], m ∈ dirtyO i (k - i) := by
        intro m hm
        simp only [List.mem_singleton] at hm
        subst hm
        simp only [dirtyO, List.mem_map, List.mem_range'_1]
        exact ⟨i, by omega, rfl⟩
      have hL' : ∀ m ∈ dirtyO (i + 1) (k - (i + 1)), m ∈ dirtyO i (k - i) := by
        intro m hm
        simp only [dirtyO, List.mem_map, List.mem_range'_1] at hm ⊢
        obtain ⟨a, ha, rfl⟩ := hm
        exact ⟨a, by omega, rfl⟩
      exact (hMemW'.trans hF').weaken (fun x hx => hx.elim (inDirty_mono (FB) hL) (inDirty_mono (FB) hL'))
    · intro j hij hjk
      by_cases hji : j = i
      · subst hji
        have hmNot : (2 * j) ∉ dirtyO (j + 1) (k - (j + 1)) := by
          simp only [dirtyO, List.mem_map, List.mem_range'_1]
          rintro ⟨a, ha, h2⟩
          omega
        have hUn : AccMemUnchanged s₂ sEnd ((FB).dataPtr (2 * j)) Market.size :=
          data_unchanged (FB) hF' (i := ⟨2 * j, hjLt⟩) hNd hmNot hSzM
        have hRd := Market.read_eq_of_mem_agree vM hUn
        refine ⟨hjLt, hNd, hWr, ⟨mAcct, hmSome, hmIs⟩, ?_, ?_, hAuth, ?_, hAct⟩
        · rw [hRd]; exact hKeep
        · rw [hRd]; exact hStep
        · rw [hRd]; rw [hrec] at hRules; exact hRules
      · obtain ⟨hj', ndj, wrj, ⟨mA, hmS2, hIs2⟩, hp, hq, haj, hrj, hst⟩ := hMk' j (by omega) hjk
        have hSzJ : Market.size.toNat ≤ ((FB).acct ⟨2 * j, hj'⟩).data.size := by
          rw [slotAcct_eq hmS2, hIs2.2.1]; exact Nat.le_refl _
        have hjNot : (2 * j) ∉ [2 * i] := by
          simp only [List.mem_singleton]; omega
        have hUn : AccMemUnchanged s s₂ ((FB).dataPtr (2 * j)) Market.size :=
          data_unchanged (FB) hMemW' (i := ⟨2 * j, hj'⟩) ndj hjNot hSzJ
        have vJ : SpanValid ((FB).dataPtr (2 * j)) Market.size := dataSpanValid (FB) ndj hSzJ
        have hRd := Market.read_eq_of_mem_agree vJ hUn
        refine ⟨hj', ndj, wrj, ⟨mA, hmS2, hIs2⟩, ?_, ?_, ?_, ?_, ?_⟩
        · have hp' : TypedSimpleWire.MktKeep (Market.read sEnd ((FB).dataPtr (2 * j))) (Market.read s₂ ((FB).dataPtr (2 * j))) := hp
          rw [hRd] at hp'
          exact hp'
        · have hq' : OracleStepFacts curSlot (Market.read s₂ ((FB).dataPtr (2 * j))) (Market.read sEnd ((FB).dataPtr (2 * j))) := hq
          rw [hRd] at hq'
          exact hq'
        · obtain ⟨ja, hja, h1, h2, h3, h4, h5⟩ := haj
          exact ⟨ja, hja, h1, h2, h3, h4, by rw [← h5, hRd]⟩
        · have hrj' : TypedCoreExactRules.OneRules (FB).sPre (recPtr rec0 j) curSlot
              (Market.read s₂ ((FB).dataPtr (2 * j))) (Market.read sEnd ((FB).dataPtr (2 * j))) := hrj
          rw [hRd] at hrj'
          exact hrj'
        · rw [hRd] at hst
          exact hst
end Loop

section Main
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  (hB : AgaveTxBounds c metas signers ix) (w : TypedWorld)
local notation "FB" => fullBundle hB w.progId
include hB

/-- Pointer to the first 17-byte oracle record (`ix.ptr + 1`) of the serialized instruction data. -/
def recBase (b : TxSlotBundle c metas signers ix progId n) : Ptr := afterAccsPtr ACC_MEM_LO b.specs + 8 + 1

/-- The per-market content of a successful Op 27: `k = n / 2` pairs (`n` even, `1 ≤ k ≤ 8`), every market slot
`2j` is a distinct (non-duplicate) writable market account, and each market took exactly one strictly newer,
clamped oracle step at the clock slot of the transaction. Each market also carries its authorization
(`AuthFacts`: the authority account used is a signer holding the market's stored `oracleAuth`) and the full
Op 4 post-state rules of `OneRules` (funding cap, empty-market snap, exact `k` update, premium and framing)
against the instruction bytes of the transaction. -/
def MarketsStep (b : TxSlotBundle c metas signers ix progId metas.length) (slot : UInt64) (sPost : SvmState) : Prop :=
  metas.length % 2 = 0 ∧ 1 ≤ metas.length / 2 ∧ metas.length / 2 ≤ 8 ∧
  (∀ j j' (hj : 2 * j < metas.length) (hj' : 2 * j' < metas.length), j < metas.length / 2 → j' < metas.length / 2 →
    b.key ⟨2 * j, hj⟩ = b.key ⟨2 * j', hj'⟩ → j = j') ∧
  ∀ j, j < metas.length / 2 → ∃ hj : 2 * j < metas.length, b.nonDup ⟨2 * j, hj⟩ = true ∧
    metaIsWritable metas (b.key ⟨2 * j, hj⟩) = true ∧
    (∃ mAcct : ChainAcct, c.accts (b.key ⟨2 * j, hj⟩) = some mAcct ∧ IsMktAcct progId mAcct) ∧
    OracleStepFacts slot (Market.read b.sPre (b.dataPtr (2 * j))) (Market.read sPost (b.dataPtr (2 * j))) ∧
    AuthFacts b b.sPre j ∧
    TypedCoreExactRules.OneRules b.sPre (recPtr (recBase b) j) slot (Market.read b.sPre (b.dataPtr (2 * j)))
      (Market.read sPost (b.dataPtr (2 * j))) ∧
    (Market.read b.sPre (b.dataPtr (2 * j))).status = STATUS_ACTIVE

theorem updateOracles_core (hCpi : VerifyCpiHandler) {sPost : SvmState} (hInv : w.Inv c)
    (hRun : handleUpdateOracles ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    StepFacts w (.live .updateOracles) c (commitTx c metas signers sPost) ∧
      MarketsStep (FB) (serializeTxWithCpi c metas signers ix w.progId hCpi).slot sPost := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix w.progId hCpi) ACC_MEM_LO
      (FB).specs (UInt64.ofNat ix.size) := (FB).validInputWithCpi hCpi
  unfold handleUpdateOracles at hRun
  obtain ⟨⟨n, first, ixS, pid⟩, s1, hP, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hP' := valid.parseIxOnly_valid
  rw [hP] at hP'
  simp only [SvmStep.ok.injEq, Prod.mk.injEq] at hP'
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hP'
  dsimp only at hRun
  svm_symexec hRun
  have hSpLen : (FB).specs.length = metas.length := txAccSpecs_length c metas signers
  have hLenLt : metas.length < 2 ^ 64 := by
    have := valid.lenLt64
    rw [hSpLen] at this
    exact this
  have hOfNat : (UInt64.ofNat (FB).specs.length).toNat = metas.length := by
    rw [hSpLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt]
  have hEven : metas.length % 2 = 0 := by
    have h1 : UInt64.ofNat (FB).specs.length &&& 1 = 0 := hreq.1.1
    have h2 := congrArg UInt64.toNat h1
    rw [UInt64.toNat_and, hOfNat] at h2
    simpa using h2
  have hShift : (UInt64.ofNat (FB).specs.length >>> 1).toNat = metas.length / 2 := by
    rw [UInt64ArithAuto.toNat_shiftRight, hOfNat]
    rfl
  have hk1 : 1 ≤ metas.length / 2 := by
    have h := UInt64.le_iff_toNat_le.mp hreq.1.2
    rw [hShift] at h
    exact h
  have hk8 : metas.length / 2 ≤ 8 := by
    have h := UInt64.le_iff_toNat_le.mp hreq.2
    rw [hShift] at h
    exact h
  have hMLen : 2 * (metas.length / 2) ≤ metas.length := by omega
  obtain ⟨curSlot, sC, hClk, hLoop⟩ := (bind_ok_iff ..).mp hRun
  have hR0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 360 + 64 * 8 + 41) (by omega)
  obtain ⟨hCurSlot, hStep⟩ := getClockSlot_stepB (hR0.mono (by omega)) hClk
  -- authority slot 1, record bytes and their separation from every account data span
  have hA1 : 0 < metas.length / 2 → ∃ h : 1 < metas.length, auth1 = (FB).slotPtr 1 ∧ (FB).nonDup ⟨1, h⟩ = true := by
    intro _
    have h1 : 1 < metas.length := by omega
    have e : auth1 = (FB).slotPtr 1 :=
      (SvmStep.ok.inj (hcursor.symm.trans ((FB).nextCursor_at_cpi hCpi (i := 0) (by omega)))).1
    refine ⟨h1, e, ?_⟩
    subst e
    exact (CommitCoverage.full_nonDup hB _).2 (nonDup_of_marker_on_validInput (FB).validInput
      (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h1) hreq_2)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hNoWrap := valid.noWrap
  have hAfter : (afterAccsPtr ACC_MEM_LO (FB).specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (FB).specs := valid.accPtr_toNat (Nat.le_refl _)
  have hAbove := valid.aboveAccLo
  have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by
    have := hB.2.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]; omega
  have hLen17 : 1 + 17 * (metas.length / 2) ≤ ix.size := by
    have h := UInt64.le_iff_toNat_le.mp hreq_1
    have h17 : (17 : UInt64).toNat = 17 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_add, UInt64.toNat_mul, hShift, h17, h1, hIxSz] at h
    omega
  have e8 := ptr_add (b := afterAccsPtr ACC_MEM_LO (FB).specs) 8 8 rfl (by omega)
  have e9 := ptr_add (b := afterAccsPtr ACC_MEM_LO (FB).specs + 8) 1 1 rfl (by omega)
  have hRecNW : (recBase (FB)).toNat + 17 * (metas.length / 2) ≤ 2 ^ 64 := by
    change (afterAccsPtr ACC_MEM_LO (FB).specs + 8 + 1).toNat + _ ≤ _
    omega
  have hFar : ∀ x : Ptr, (recBase (FB)).toNat ≤ x.toNat →
      STACK_MEM_HI.toNat ≤ x.toNat ∧ ∀ l, ¬ (FB).inDirtyDataSlots l x := by
    intro x hx
    change (afterAccsPtr ACC_MEM_LO (FB).specs + 8 + 1).toNat ≤ x.toNat at hx
    exact ⟨by omega, fun l => notDirty_end (FB) (by omega)⟩
  have hRoomC : StackRoom sC (360 + 64 * (metas.length / 2 - 0)) :=
    StackStep.room_after (need := 360 + 64 * (metas.length / 2 - 0)) (k := 40) (hR0.mono (by omega)) hStep.1
  have hPre0 : MemStackOr (FB).sPre sC ((FB).inDirtyDataSlots (dirtyO 0 0)) :=
    (hStep.2.1.to_memStackOr hR0.2).weaken (fun _ h => h.elim)
  obtain ⟨hS, hF, hMk⟩ := updateOraclesLoop_spec hB w.progId (curSlot := curSlot) hMLen hA1
    (rec0 := recBase (FB)) hRecNW hFar
    (metas.length / 2 - 0) 0 (recBase (FB)) (UInt64.ofNat (FB).specs.length >>> 1) sC
    sPost rfl (Nat.zero_le _) (by simp [recPtr]) (by rw [hShift]; omega) hRoomC hPre0 hLoop
  have hMem0 : MemStackOr (FB).sPre sC (fun _ => False) := hStep.2.1.to_memStackOr hR0.2
  simp only [Nat.sub_zero] at hF hMk
  have hTot : MemStackOr (FB).sPre sPost ((FB).inDirtyDataSlots (dirtyO 0 (metas.length / 2))) :=
    (hMem0.trans hF).weaken (fun x hx => hx.elim (fun h => h.elim) id)
  -- per-market facts, restated against the pre-state
  have hMkts : ∀ j, j < metas.length / 2 → ∃ hj : 2 * j < metas.length, (FB).nonDup ⟨2 * j, hj⟩ = true ∧
      metaIsWritable metas ((FB).key ⟨2 * j, hj⟩) = true ∧
      (∃ mAcct : ChainAcct, c.accts ((FB).key ⟨2 * j, hj⟩) = some mAcct ∧ IsMktAcct w.progId mAcct) ∧
      TypedSimpleWire.MktKeep (Market.read sPost ((FB).dataPtr (2 * j))) (Market.read (FB).sPre ((FB).dataPtr (2 * j))) ∧
      OracleStepFacts curSlot (Market.read (FB).sPre ((FB).dataPtr (2 * j))) (Market.read sPost ((FB).dataPtr (2 * j))) ∧
      AuthFacts (FB) (FB).sPre j ∧
      TypedCoreExactRules.OneRules (FB).sPre (recPtr (recBase (FB)) j) curSlot
        (Market.read (FB).sPre ((FB).dataPtr (2 * j))) (Market.read sPost ((FB).dataPtr (2 * j))) ∧
      (Market.read (FB).sPre ((FB).dataPtr (2 * j))).status = STATUS_ACTIVE := by
    intro j hjk
    obtain ⟨hj, nd, wr, ⟨mA, hmS, hIs⟩, hp, hq, ha, hr, hst⟩ := hMk j (Nat.zero_le _) hjk
    have hSzJ : Market.size.toNat ≤ ((FB).acct ⟨2 * j, hj⟩).data.size := by
      rw [slotAcct_eq hmS, hIs.2.1]; exact Nat.le_refl _
    have vJ : SpanValid ((FB).dataPtr (2 * j)) Market.size := dataSpanValid (FB) nd hSzJ
    have hUn : AccMemUnchanged (FB).sPre sC ((FB).dataPtr (2 * j)) Market.size :=
      hMem0.accMemUnchanged vJ (fun x _ h => h)
    refine ⟨hj, nd, wr, ⟨mA, hmS, hIs⟩, ?_, ?_, ?_, ?_, ?_⟩
    · have hp' : TypedSimpleWire.MktKeep (Market.read sPost ((FB).dataPtr (2 * j))) (Market.read sC ((FB).dataPtr (2 * j))) := hp
      rw [Market.read_eq_of_mem_agree vJ hUn] at hp'
      exact hp'
    · have hq' : OracleStepFacts curSlot (Market.read sC ((FB).dataPtr (2 * j))) (Market.read sPost ((FB).dataPtr (2 * j))) := hq
      rw [Market.read_eq_of_mem_agree vJ hUn] at hq'
      exact hq'
    · obtain ⟨ja, hja, h1, h2, h3, h4, h5⟩ := ha
      rw [Market.read_eq_of_mem_agree vJ hUn] at h5
      exact ⟨ja, hja, h1, h2, h3, h4, h5⟩
    · have hr' : TypedCoreExactRules.OneRules (FB).sPre (recPtr (recBase (FB)) j) curSlot
          (Market.read sC ((FB).dataPtr (2 * j))) (Market.read sPost ((FB).dataPtr (2 * j))) := hr
      rw [Market.read_eq_of_mem_agree vJ hUn] at hr'
      exact hr'
    · rw [Market.read_eq_of_mem_agree vJ hUn] at hst
      exact hst
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMkInv, -⟩ := id hInv
  have hMS : MarketsStep (FB) (serializeTxWithCpi c metas signers ix w.progId hCpi).slot sPost := by
    refine ⟨hEven, hk1, hk8, ?_, fun j hjk => ?_⟩
    · intro j j' hj hj' hjk hjk' hkey
      have hnd := (hMkts j hjk).choose_spec.1
      have hnd' := (hMkts j' hjk').choose_spec.1
      have := txAccSpecs_nonDup_unique c metas signers hj hj'
        ((CommitCoverage.full_nonDup hB _).1 hnd) ((CommitCoverage.full_nonDup hB _).1 hnd') hkey
      omega
    · obtain ⟨hj, nd, wr, mk, -, hq, ha, hr, hst⟩ := hMkts j hjk
      exact ⟨hj, nd, wr, mk, by rw [hCurSlot] at hq; exact hq, ha, by rw [hCurSlot] at hr; exact hr, hst⟩
  refine ⟨?_, hMS⟩
  refine TypedSimpleWire.stepFacts_of_avoid (o := .updateOracles)
    (fun key => ∃ i : Fin metas.length, i.val ∈ dirtyO 0 (metas.length / 2) ∧ (FB).key i = key)
    hB hInv hTot ?_ ?_ ?_ ?_
  · exact SlotsAvoid.of_dirtyDataSlots (b := FB) (slots := dirtyO 0 (metas.length / 2))
      (fun i hi => ⟨i, hi, rfl⟩)
  · rintro ⟨i, hi, hk⟩
    simp only [dirtyO, List.mem_map, List.mem_range'_1] at hi
    obtain ⟨a, ha, hia⟩ := hi
    obtain ⟨hj, nd, wr, ⟨mA, hmS, hIs⟩, -, -⟩ := hMkts a (by omega)
    have hi' : i = ⟨2 * a, hj⟩ := Fin.ext (by simp only; omega)
    subst hi'
    exact TypedSimpleWire.ne_vault hInv (AgaveAuto.acctOrEmpty_eq_of_lookup hmS ▸ hIs.2.1 ▸ by decide) hk.symm
  · rintro ⟨i, hi, hk⟩
    simp only [dirtyO, List.mem_map, List.mem_range'_1] at hi
    obtain ⟨a, ha, hia⟩ := hi
    obtain ⟨hj, nd, wr, ⟨mA, hmS, hIs⟩, -, -⟩ := hMkts a (by omega)
    have hi' : i = ⟨2 * a, hj⟩ := Fin.ext (by simp only; omega)
    subst hi'
    exact absurd hk.symm (TypedSimpleWire.ne_dex hInv (AgaveAuto.acctOrEmpty_eq_of_lookup hmS ▸ hIs.2.1 ▸ by decide))
  · rintro key ⟨i, hi, rfl⟩
    simp only [dirtyO, List.mem_map, List.mem_range'_1] at hi
    obtain ⟨a, ha, hia⟩ := hi
    obtain ⟨hj, nd, wr, ⟨mA, hmS, hIs⟩, hKeep, -⟩ := hMkts a (by omega)
    have hi' : i = ⟨2 * a, hj⟩ := Fin.ext (by simp only; omega)
    subst hi'
    have hSzJ : Market.size.toNat ≤ ((FB).acct ⟨2 * a, hj⟩).data.size := by
      rw [slotAcct_eq hmS, hIs.2.1]; exact Nat.le_refl _
    obtain ⟨m', hm', hO', hS', -, hR'⟩ := Market.readBytes_commitTx (FB) rfl hTot nd hmS (hIs.2.1 ▸ Nat.le_refl _) wr
    have hPre := Market.readBytes_eq_read_pre (FB) nd hSzJ
    rw [slotAcct_eq hmS] at hPre
    refine TypedVaultWire.dirtyOK_market hmS hm' hO' hS' hIs ?_ (hMkInv _ _ hmS hIs)
    rw [show mktOf m' = Market.read sPost ((FB).dataPtr (2 * a)) from hR']
    change TypedSimpleWire.MktKeep (Market.read sPost ((FB).dataPtr (2 * a))) (Market.readBytes mA.data)
    rw [hPre]
    exact hKeep
end Main

/-- **Op 27**: `updateOracles` discharges `HandlerPres`. -/
theorem handleUpdateOracles_pres (w : TypedWorld) : HandlerPres w .updateOracles :=
  fun _ _ _ _ hCpi _ hB hInv _ _ hRun _ => (updateOracles_core hB w hCpi hInv hRun).1

/-- **Op 27 censorship-window link.** An oracle step with the facts of `OracleStepFacts` is one `Reach.step` of the
censorship-bound model of `TypedCensorshipBounds` (strictly later slot, within the clamp of the stored
`maxMoveBps`), exactly as proved for Op 4 by `compiled_handleUpdateOracle_is_reach_step`. -/
theorem oracleStepFacts_reach_step {slot : UInt64} {pre post : Market} {E q : Nat}
    (hf : OracleStepFacts slot pre post) (hE : slot.toNat ≤ E)
    (hne : ¬ (pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0))
    (hr : TypedCensorshipBounds.Reach pre.maxMoveBps.toNat E slot.toNat post.markPrice.toNat q) :
    TypedCensorshipBounds.Reach pre.maxMoveBps.toNat E pre.lastOracleSlot.toNat pre.markPrice.toNat q := by
  obtain ⟨hlt, -, -, -, hclamp⟩ := hf
  refine TypedCensorshipBounds.Reach.step _ _ _ _ _ (UInt64.lt_iff_toNat_lt.mp hlt) hE ?_ hr
  rw [TypedCensorshipBounds.Within,
    ← TypedCensorshipBounds.effU64_toNat slot pre.lastOracleSlot pre.maxMoveBps _ hlt rfl]
  change MathSpecs.natAbsDiff _ _ ≤ _
  rw [← UInt64ArithAuto.raw_absDiff]
  exact hclamp hne

section Censorship
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  (hB : AgaveTxBounds c metas signers ix) (w : TypedWorld)

/-- **Op 27 is a rate-limited oracle step on every market it names.** For a successful compiled
`handleUpdateOracles`, every one of the `k` markets (distinct, non-duplicate accounts) took exactly one oracle
step at the clock slot of the transaction, strictly later than its previous `lastOracleSlot`, with the move
inside the clamp: each market's step is one `Reach.step` of the censorship-bound model, so the per-market
per-slot bound of `TypedCensorshipBounds` also covers Op 27 (two Op 27 pairs, or an Op 27 pair and an Op 4,
cannot update one market twice in a slot because the second step needs `lastOracleSlot < slot`). -/
theorem handleUpdateOracles_markets_reach_step (hCpi : VerifyCpiHandler) {sPost : SvmState} (hInv : w.Inv c)
    (hRun : handleUpdateOracles ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∀ j, j < metas.length / 2 → ∀ (E q : Nat),
      (serializeTxWithCpi c metas signers ix w.progId hCpi).slot.toNat ≤ E →
      (¬ ((Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (2 * j))).oiLong = 0 ∧
          (Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (2 * j))).oiShort = 0 ∧
          (Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (2 * j))).rawBasisLong = 0 ∧
          (Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (2 * j))).rawBasisShort = 0)) →
      TypedCensorshipBounds.Reach
        (Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (2 * j))).maxMoveBps.toNat E
        (serializeTxWithCpi c metas signers ix w.progId hCpi).slot.toNat
        (Market.read sPost ((fullBundle hB w.progId).dataPtr (2 * j))).markPrice.toNat q →
      TypedCensorshipBounds.Reach
        (Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (2 * j))).maxMoveBps.toNat E
        (Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (2 * j))).lastOracleSlot.toNat
        (Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (2 * j))).markPrice.toNat q := by
  intro j hjk E q hE hne hr
  obtain ⟨-, -, -, -, hAll⟩ := (updateOracles_core hB w hCpi hInv hRun).2
  obtain ⟨-, -, -, -, hf, -, -, -⟩ := hAll j hjk
  exact oracleStepFacts_reach_step hf hE hne hr
end Censorship

section Handler
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  (hB : AgaveTxBounds c metas signers ix) (w : TypedWorld)

/-- **Op 27 status, authorization and clamp, per market (the Op 27 counterpart of the market-side facts of
`core_op4_oracle_auth_and_clamp` and `handleUpdateOracle_spec`).** For a successful compiled
`handleUpdateOracles`, every market `mkt_j` was `STATUS_ACTIVE` in the pre-state and was updated through an authority account that is a transaction signer with its signer flag set and whose key equals the
market's stored `oracleAuth` in the pre-state. That account is `auth_j` (slot `2j+1`) or, when slot `2j+1` is a
duplicate stub with index byte `1`, `auth_1` (slot `1`). The market also took one strictly newer, in-range,
clamped oracle step at the transaction's clock slot. -/
theorem handleUpdateOracles_auth_and_clamp (hCpi : VerifyCpiHandler) {sPost : SvmState} (hInv : w.Inv c)
    (hRun : handleUpdateOracles ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∀ j, j < metas.length / 2 →
      (Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (2 * j))).status =
        STATUS_ACTIVE ∧
      AuthFacts (fullBundle hB w.progId) (fullBundle hB w.progId).sPre j ∧
      OracleStepFacts (serializeTxWithCpi c metas signers ix w.progId hCpi).slot
        (Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (2 * j)))
        (Market.read sPost ((fullBundle hB w.progId).dataPtr (2 * j))) := by
  intro j hjk
  obtain ⟨-, -, -, -, hAll⟩ := (updateOracles_core hB w hCpi hInv hRun).2
  obtain ⟨-, -, -, -, hf, ha, -, hst⟩ := hAll j hjk
  exact ⟨hst, ha, hf⟩

/-- **Op 27 funding cap, empty-market snap and exact `k` update, per market (analogue of
`handleUpdateOracle_funding_and_snap`).** For a successful compiled `handleUpdateOracles`, every market's
pre/post state satisfies exactly the Op 4 rules `OneRules` (a copy of `OracleRules` with the record at
`ix.ptr + 1 + 17 j` and the clock slot of the transaction): price in range and snapped, zero funding when
funding is off or the market is empty, `|Δprice| + funding` within the clamp on every non-empty market,
`sign ≤ 1`, `kLong`/`kShort` moved exactly as the single combined `applySidePay`, and every other field
unchanged except the decayed premium. -/
theorem handleUpdateOracles_funding_and_snap (hCpi : VerifyCpiHandler) {sPost : SvmState} (hInv : w.Inv c)
    (hRun : handleUpdateOracles ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∀ j, j < metas.length / 2 →
      TypedCoreExactRules.OneRules (fullBundle hB w.progId).sPre
        (recPtr (recBase (fullBundle hB w.progId)) j) (serializeTxWithCpi c metas signers ix w.progId hCpi).slot
        (Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (2 * j)))
        (Market.read sPost ((fullBundle hB w.progId).dataPtr (2 * j))) := by
  intro j hjk
  obtain ⟨-, -, -, -, hAll⟩ := (updateOracles_core hB w hCpi hInv hRun).2
  obtain ⟨-, -, -, -, -, -, hr, -⟩ := hAll j hjk
  exact hr
end Handler

section Equivalence
open TypedCoreExactRules
open Percolator.TypedAccounts

/-- `OracleRules` (Op 4) and `OneRules` (Op 27 pair) are the same characterization once the 17 payload bytes
are the same: the record of Op 4 starts at `ix.ptr + 1` and the clock slot is `s.slot`. -/
theorem oracleRules_iff_oneRules (s : SvmState) (ix : LeanSVM.ByteSlice) (pre post : Market) :
    OracleRules s ix pre post ↔ OneRules s (ix.ptr + 1) s.slot pre post := by
  have e9 : ix.ptr + 1 + 8 = ix.ptr + 9 := by rw [UInt64.add_assoc]; rfl
  have e10 : ix.ptr + 1 + 9 = ix.ptr + 10 := by rw [UInt64.add_assoc]; rfl
  unfold OracleRules OneRules
  rw [UInt64.add_zero, e9, e10]

theorem kUpdate_unique {pre : Market} {nl : Bool} {nd a b a' b' : UInt64}
    (h : KUpdate pre nl nd a b) (h' : KUpdate pre nl nd a' b') : a = a' ∧ b = b' := by
  obtain ⟨z, p, q⟩ := h
  obtain ⟨z', p', q'⟩ := h'
  by_cases hz : nd = 0
  · obtain ⟨h1, h2⟩ := z hz
    obtain ⟨h1', h2'⟩ := z' hz
    exact ⟨h1.trans h1'.symm, h2.trans h2'.symm⟩
  · cases nl
    · obtain ⟨h1, h2, -⟩ := q hz rfl
      obtain ⟨h1', h2', -⟩ := q' hz rfl
      exact ⟨UInt64.toNat_inj.mp (h2.trans h2'.symm), UInt64.toNat_inj.mp (h1.trans h1'.symm)⟩
    · obtain ⟨h1, h2, -⟩ := p hz rfl
      obtain ⟨h1', h2', -⟩ := p' hz rfl
      exact ⟨UInt64.toNat_inj.mp (h1.trans h1'.symm), UInt64.toNat_inj.mp (h2.trans h2'.symm)⟩

/-- `OneRules` (hence Op 4's `OracleRules`) determines the post-state market uniquely from the pre-state market,
the 17 payload bytes and the clock slot. Together with the market-only write frame of `updateOraclesLoop_spec`
this gives the equivalence of Op 27 with `k` sequential Op 4s; that composition is not stated as one theorem. -/
theorem oneRules_post_unique {s : SvmState} {rec cs : UInt64} {pre post post' : Market}
    (h : OneRules s rec cs pre post) (h' : OneRules s rec cs pre post') : post = post' := by
  unfold OneRules at h h'
  obtain ⟨-, -, -, hm, hl, -, -, -, -, hk, hf⟩ := h
  obtain ⟨-, -, -, hm', hl', -, -, -, -, hk', hf'⟩ := h'
  obtain ⟨hkL, hkS⟩ := kUpdate_unique hk hk'
  have hff := hf.trans hf'.symm
  cases post
  cases post'
  simp only [Market.mk.injEq] at hff hkL hkS hm hm' hl hl' ⊢
  simp_all

/-- **Op 27 per-pair equivalence with Op 4.** Take a successful Op 4 `handleUpdateOracle` from `s`, with the
accounts `mkt`, `oracleAuth` and instruction slice `ix` it unpacks. If `updateOracleOne mkt oracleAuth progId
(ix.ptr + 1) s.slot` (the same accounts, the same 17 payload bytes `price, fundSign, fundE6`, and the clock slot
Op 4 reads) also succeeds from `s`, both leave the same market state. Both satisfy the same post-state
characterization (`OracleRules` / `OneRules`), which determines the market uniquely. -/
theorem updateOracleOne_matches_op4 (input : Ptr) (s s4 : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h4 : handleUpdateOracle input s = .ok () s4) :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size → SpanValid ix.ptr ix.len →
        OracleRules s ix (Market.read s (AccountView.dataPtr mkt)) (Market.read s4 (AccountView.dataPtr mkt)) ∧
        ∀ t, updateOracleOne mkt oracleAuth progId (ix.ptr + 1) s.slot s = .ok () t →
          OneRules s (ix.ptr + 1) s.slot (Market.read s (AccountView.dataPtr mkt))
              (Market.read t (AccountView.dataPtr mkt)) ∧
            Market.read t (AccountView.dataPtr mkt) = Market.read s4 (AccountView.dataPtr mkt)) := by
  obtain ⟨mkt, oracleAuth, ix, progId, hUn, hRules⟩ := handleUpdateOracle_funding_and_snap input s s4 hLo hHi hNe h4
  refine ⟨mkt, oracleAuth, ix, progId, hUn, fun hv hix => ⟨hRules hv hix, fun t hOne => ?_⟩⟩
  have r4 := (oracleRules_iff_oneRules _ _ _ _).mp (hRules hv hix)
  have r1 := updateOracleOne_funding_and_snap mkt oracleAuth progId (ix.ptr + 1) s.slot s t
    (by omega) hHi hOne hv
  exact ⟨r1, oneRules_post_unique r1 r4⟩
end Equivalence

end Percolator.Verify.TypedUpdateOraclesWire
