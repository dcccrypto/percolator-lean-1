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
  inDirty_mono nonDup_stride_ge' accOffsetNat_add_stride_le_of_lt')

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

theorem updateOracleOne_post (mkt auth : AccountView) (progId rec curSlot : UInt64) {s s' : SvmState}
    (room : StackRoom s 360) (hv : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : updateOracleOne mkt auth progId rec curSlot s = .ok () s') :
    StackStep s s' 64 ∧ MemStackOr s s' (inSpan (AccountView.dataPtr mkt) Market.size) := by
  obtain ⟨hr1, hr2⟩ := room
  unfold updateOracleOne at h
  svm_symexec +split h using [TypedSimpleWire.sidePay_writes]
  all_goals
    try have hsp := sidePay_stack ⟨by unfold StackStep at *; omega, by unfold StackStep at *; omega⟩ happlySidePay
    refine ⟨by unfold StackStep at *; omega, ?_⟩
    apply (hframe.to_memStackOr hr2).weaken
    change SpanValid (AccountView.dataPtr mkt) Market.size at hv
    svm_wall_sub
  all_goals exact TypedSimpleWire.fieldWriteWithin (width := 8) hv (by decide)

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
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, -, -⟩ := h
  refine ⟨h1, h5, h4 ▸ h2, h4 ▸ h3, fun hn => ?_⟩
  have := (h8 hn).1
  rw [h4]
  exact Nat.le_trans (Nat.le_add_right _ _) this

theorem keep_of_one_rules {s : SvmState} {rec slot : UInt64} {pre post : Market}
    (rules : TypedCoreExactRules.OneRules s rec slot pre post) : TypedSimpleWire.MktKeep post pre := by
  have eq := rules.2.2.2.2.2.2.2.2.2
  have framed := congrArg (fun m => { m with premiumEwma := pre.premiumEwma }) eq
  exact (congrArg (TypedSimpleWire.MktKeep post) framed).mp ⟨rfl, rfl, rfl, id⟩

def dirtyO (lo n : Nat) : List Nat := (List.range' lo n).map (2 * ·)

def MktFacts (b : TxSlotBundle c metas signers ix progId metas.length) (curSlot : UInt64) (s sEnd : SvmState)
    (j : Nat) : Prop :=
  ∃ hj : 2 * j < metas.length, b.nonDup ⟨2 * j, hj⟩ = true ∧
    metaIsWritable metas (b.key ⟨2 * j, hj⟩) = true ∧
    (∃ mAcct : ChainAcct, c.accts (b.key ⟨2 * j, hj⟩) = some mAcct ∧ IsMktAcct progId mAcct) ∧
    TypedSimpleWire.MktKeep (Market.read sEnd (b.dataPtr (2 * j))) (Market.read s (b.dataPtr (2 * j))) ∧
    OracleStepFacts curSlot (Market.read s (b.dataPtr (2 * j))) (Market.read sEnd (b.dataPtr (2 * j)))

def LoopPost (b : TxSlotBundle c metas signers ix progId metas.length) (curSlot : UInt64) (k i : Nat)
    (s sEnd : SvmState) : Prop :=
  StackStep s sEnd (64 * (k - i)) ∧ MemStackOr s sEnd (b.inDirtyDataSlots (dirtyO i (k - i))) ∧
  ∀ j, i ≤ j → j < k → MktFacts b curSlot s sEnd j

variable (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
local notation "FB" => fullBundle hB progId

theorem updateOraclesLoop_spec {curSlot auth1 : UInt64} {k : Nat} (hMLen : 2 * k ≤ metas.length) :
    ∀ (n i : Nat) (rec rem : UInt64) (s sEnd : SvmState), n = k - i → i ≤ k → rem.toNat = k - i →
      StackRoom s (360 + 64 * (k - i)) →
      MemStackOr (FB).sPre s ((FB).inDirtyDataSlots (dirtyO 0 i)) →
      updateOraclesLoop (FB).progIdPtr curSlot auth1 ((FB).slotPtr (2 * i)) rec rem s = .ok () sEnd →
      LoopPost (FB) curSlot k i s sEnd := by
  intro n
  induction n with
  | zero =>
    intro i rec rem s sEnd hn hik hrem hRoom hPre hOk
    have hrem0 : ¬ rem > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; change ¬ 0 < rem.toNat; omega
    rw [updateOraclesLoop, dite_eq_right hrem0] at hOk
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    exact ⟨⟨by omega, Nat.le_refl _⟩, MemStackOr.refl _ _, fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro i rec rem s sEnd hn hik hrem hRoom hPre hOk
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
    obtain ⟨hS', hF', hMk'⟩ := ih (i + 1) (rec + 17) (rem - 1) s₂ sEnd (by omega) (by omega) hRem' hRoom' hPre' hRec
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
        refine ⟨hjLt, hNd, hWr, ⟨mAcct, hmSome, hmIs⟩, ?_, ?_⟩
        all_goals
          have hmNot : (2 * j) ∉ dirtyO (j + 1) (k - (j + 1)) := by
            simp only [dirtyO, List.mem_map, List.mem_range'_1]
            rintro ⟨a, ha, h2⟩
            omega
          have hUn : AccMemUnchanged s₂ sEnd ((FB).dataPtr (2 * j)) Market.size :=
            data_unchanged (FB) hF' (i := ⟨2 * j, hjLt⟩) hNd hmNot hSzM
          rw [Market.read_eq_of_mem_agree vM hUn]
        · exact hKeep
        · exact hStep
      · obtain ⟨hj', ndj, wrj, ⟨mA, hmS2, hIs2⟩, hp, hq⟩ := hMk' j (by omega) hjk
        refine ⟨hj', ndj, wrj, ⟨mA, hmS2, hIs2⟩, ?_, ?_⟩
        all_goals
          have hSzJ : Market.size.toNat ≤ ((FB).acct ⟨2 * j, hj'⟩).data.size := by
            rw [slotAcct_eq hmS2, hIs2.2.1]; exact Nat.le_refl _
          have hjNot : (2 * j) ∉ [2 * i] := by
            simp only [List.mem_singleton]; omega
          have hUn : AccMemUnchanged s s₂ ((FB).dataPtr (2 * j)) Market.size :=
            data_unchanged (FB) hMemW' (i := ⟨2 * j, hj'⟩) ndj hjNot hSzJ
          have vJ : SpanValid ((FB).dataPtr (2 * j)) Market.size := dataSpanValid (FB) ndj hSzJ
        · have hp' : TypedSimpleWire.MktKeep (Market.read sEnd ((FB).dataPtr (2 * j))) (Market.read s₂ ((FB).dataPtr (2 * j))) := hp
          rw [Market.read_eq_of_mem_agree vJ hUn] at hp'
          exact hp'
        · have hq' : OracleStepFacts curSlot (Market.read s₂ ((FB).dataPtr (2 * j))) (Market.read sEnd ((FB).dataPtr (2 * j))) := hq
          rw [Market.read_eq_of_mem_agree vJ hUn] at hq'
          exact hq'
end Loop

section Main
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  (hB : AgaveTxBounds c metas signers ix) (w : TypedWorld)
local notation "FB" => fullBundle hB w.progId
include hB

/-- The per-market content of a successful Op 27: `k = n / 2` pairs (`n` even, `1 ≤ k ≤ 8`), every market slot
`2j` is a distinct (non-duplicate) writable market account, and each market took exactly one strictly newer,
clamped oracle step at the clock slot of the transaction. -/
def MarketsStep (b : TxSlotBundle c metas signers ix progId metas.length) (slot : UInt64) (sPost : SvmState) : Prop :=
  metas.length % 2 = 0 ∧ 1 ≤ metas.length / 2 ∧ metas.length / 2 ≤ 8 ∧
  (∀ j j' (hj : 2 * j < metas.length) (hj' : 2 * j' < metas.length), j < metas.length / 2 → j' < metas.length / 2 →
    b.key ⟨2 * j, hj⟩ = b.key ⟨2 * j', hj'⟩ → j = j') ∧
  ∀ j, j < metas.length / 2 → ∃ hj : 2 * j < metas.length, b.nonDup ⟨2 * j, hj⟩ = true ∧
    metaIsWritable metas (b.key ⟨2 * j, hj⟩) = true ∧
    (∃ mAcct : ChainAcct, c.accts (b.key ⟨2 * j, hj⟩) = some mAcct ∧ IsMktAcct progId mAcct) ∧
    OracleStepFacts slot (Market.read b.sPre (b.dataPtr (2 * j))) (Market.read sPost (b.dataPtr (2 * j)))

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
  have hRoomC : StackRoom sC (360 + 64 * (metas.length / 2 - 0)) :=
    StackStep.room_after (need := 360 + 64 * (metas.length / 2 - 0)) (k := 40) (hR0.mono (by omega)) hStep.1
  have hPre0 : MemStackOr (FB).sPre sC ((FB).inDirtyDataSlots (dirtyO 0 0)) :=
    (hStep.2.1.to_memStackOr hR0.2).weaken (fun _ h => h.elim)
  obtain ⟨hS, hF, hMk⟩ := updateOraclesLoop_spec hB w.progId (curSlot := curSlot) hMLen
    (metas.length / 2 - 0) 0 _ (UInt64.ofNat (FB).specs.length >>> 1) sC
    sPost rfl (Nat.zero_le _) (by rw [hShift]; omega) hRoomC hPre0 hLoop
  have hMem0 : MemStackOr (FB).sPre sC (fun _ => False) := hStep.2.1.to_memStackOr hR0.2
  simp only [Nat.sub_zero] at hF hMk
  have hTot : MemStackOr (FB).sPre sPost ((FB).inDirtyDataSlots (dirtyO 0 (metas.length / 2))) :=
    (hMem0.trans hF).weaken (fun x hx => hx.elim (fun h => h.elim) id)
  -- per-market facts, restated against the pre-state
  have hMkts : ∀ j, j < metas.length / 2 → ∃ hj : 2 * j < metas.length, (FB).nonDup ⟨2 * j, hj⟩ = true ∧
      metaIsWritable metas ((FB).key ⟨2 * j, hj⟩) = true ∧
      (∃ mAcct : ChainAcct, c.accts ((FB).key ⟨2 * j, hj⟩) = some mAcct ∧ IsMktAcct w.progId mAcct) ∧
      TypedSimpleWire.MktKeep (Market.read sPost ((FB).dataPtr (2 * j))) (Market.read (FB).sPre ((FB).dataPtr (2 * j))) ∧
      OracleStepFacts curSlot (Market.read (FB).sPre ((FB).dataPtr (2 * j))) (Market.read sPost ((FB).dataPtr (2 * j))) := by
    intro j hjk
    obtain ⟨hj, nd, wr, ⟨mA, hmS, hIs⟩, hp, hq⟩ := hMk j (Nat.zero_le _) hjk
    have hSzJ : Market.size.toNat ≤ ((FB).acct ⟨2 * j, hj⟩).data.size := by
      rw [slotAcct_eq hmS, hIs.2.1]; exact Nat.le_refl _
    have vJ : SpanValid ((FB).dataPtr (2 * j)) Market.size := dataSpanValid (FB) nd hSzJ
    have hUn : AccMemUnchanged (FB).sPre sC ((FB).dataPtr (2 * j)) Market.size :=
      hMem0.accMemUnchanged vJ (fun x _ h => h)
    refine ⟨hj, nd, wr, ⟨mA, hmS, hIs⟩, ?_, ?_⟩
    · have hp' : TypedSimpleWire.MktKeep (Market.read sPost ((FB).dataPtr (2 * j))) (Market.read sC ((FB).dataPtr (2 * j))) := hp
      rw [Market.read_eq_of_mem_agree vJ hUn] at hp'
      exact hp'
    · have hq' : OracleStepFacts curSlot (Market.read sC ((FB).dataPtr (2 * j))) (Market.read sPost ((FB).dataPtr (2 * j))) := hq
      rw [Market.read_eq_of_mem_agree vJ hUn] at hq'
      exact hq'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMkInv, -⟩ := id hInv
  have hMS : MarketsStep (FB) (serializeTxWithCpi c metas signers ix w.progId hCpi).slot sPost := by
    refine ⟨hEven, hk1, hk8, ?_, fun j hjk => ?_⟩
    · intro j j' hj hj' hjk hjk' hkey
      have hnd := (hMkts j hjk).choose_spec.1
      have hnd' := (hMkts j' hjk').choose_spec.1
      have := txAccSpecs_nonDup_unique c metas signers hj hj'
        ((CommitCoverage.full_nonDup hB _).1 hnd) ((CommitCoverage.full_nonDup hB _).1 hnd') hkey
      omega
    · obtain ⟨hj, nd, wr, mk, -, hq⟩ := hMkts j hjk
      exact ⟨hj, nd, wr, mk, by rw [hCurSlot] at hq; exact hq⟩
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
  obtain ⟨-, -, -, -, hf⟩ := hAll j hjk
  exact oracleStepFacts_reach_step hf hE hne hr
end Censorship

end Percolator.Verify.TypedUpdateOraclesWire
