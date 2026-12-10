/-
  Percolator.Verify.TypedRefreshLegsWire
  Op 26 (`handleRefreshLegs`): `HandlerPres w .refreshLegs`.
  Loop invariant over `refreshLegsLoop` (induction on the remaining market count) with a multi-market
  frame over the DEX, portfolio and up to 8 distinct market data slots; the per-market step reduces to the
  Op 10 kernels (`settleAndRefreshLeg_pres`, `freeLegIfEmpty_pres`), and the commit is lifted with the
  shared `commitTx_tradeOps_stepFacts` used by Ops 11 and 23.
-/
import Percolator.Verify.TypedTradeWire3
namespace Percolator.Verify.TypedRefreshLegsWire
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.HandlerAuto
open LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedTradeWire3

def dirtyL (lo n : Nat) : List Nat := 0 :: 1 :: List.range' lo n

section Geometry
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}

theorem accOffsetNat_add_stride_le_of_lt' :
    ∀ {specs : List SerializedAccSpec} {i j : Nat} (hlt : i < j) (hj : j < specs.length),
      accOffsetNat specs i + (specs[i]'(Nat.lt_trans hlt hj)).stride.toNat ≤ accOffsetNat specs j
  | [], _, _, _, hj => by simp at hj
  | _ :: _, 0, _ + 1, _, _ => by
    simp only [accOffsetNat, List.getElem_cons_zero, Nat.zero_add]; exact Nat.le_add_right _ _
  | _ :: rest, i + 1, j + 1, hlt, hj => by
    simp only [accOffsetNat, List.getElem_cons_succ]
    have ih := accOffsetNat_add_stride_le_of_lt' (specs := rest) (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_of_succ_lt_succ hj)
    omega

theorem nonDup_stride_ge' (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).stride.toNat := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hS := hv.slotsValid j hj'; unfold ValidAccSlot at hS; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hS
  have hStr : ((txAccSpecs c metas signers)[j]'hj').stride =
      (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  have hBnd := accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hS.2.2.2.2.2.2.2.2
  rw [← hStr] at hBnd
  have hF := txAccSpecs_nonDup_fields c metas signers hj hnd
  have hSz := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hDN : ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hF.2.2.2.2.2.2, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  omega

/-- A later slot (of any kind) starts after the whole padded data region of an earlier non-duplicate slot. -/
theorem slot_after_nonDup (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (hnd : b.nonDup i = true)
    {j : Nat} (hij : i.val < j) (hj : j < metas.length) :
    (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (b.slotPtr j).toNat := by
  have hv := b.validInput
  have hi' : i.val < (txAccSpecs c metas signers).length := by
    rw [txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt b.hLen
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hpi : (b.slotPtr i.val).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs i.val :=
    hv.accPtr_toNat (Nat.le_of_lt hi')
  have hpj : (b.slotPtr j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs j :=
    hv.accPtr_toNat (Nat.le_of_lt hj')
  have hLe := accOffsetNat_add_stride_le_of_lt' (specs := txAccSpecs c metas signers) hij hj'
  have hGe := nonDup_stride_ge' progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd)
  replace hpj : (b.slotPtr j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) j := hpj
  replace hpi : (b.slotPtr i.val).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) i.val := hpi
  have h3 : (b.acct i).data.size = (c.acctOrEmpty (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data.size := rfl
  have h4 : ((txAccSpecs c metas signers)[i.val]'hi').stride.toNat = ((txAccSpecs c metas signers)[i.val]'(by rw [txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt b.hLen)).stride.toNat := rfl
  omega

theorem notDirty_of_ge (b : TxSlotBundle c metas signers ix progId n) {P : List Nat} {j : Nat}
    (hj : j < metas.length) (hP : ∀ i ∈ P, i < j) {x : Ptr} (hx : (b.slotPtr j).toNat ≤ x.toNat) :
    ¬ b.inDirtyDataSlots P x := by
  rintro ⟨i, hi, hnd, hxi⟩
  have h1 := slot_after_nonDup b hnd (hP _ hi) hj
  have hI := b.slot_info hnd
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  change inSpanNat (AccountView.dataPtr (b.slotPtr i.val)) _ x at hxi
  unfold inSpanNat at hxi
  rw [hPD] at hxi
  omega
end Geometry

section Helpers
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}

theorem inDirty_mono (b : TxSlotBundle c metas signers ix progId n) {l1 l2 : List Nat}
    (h : ∀ j ∈ l1, j ∈ l2) {x : Ptr} (hx : b.inDirtyDataSlots l1 x) : b.inDirtyDataSlots l2 x :=
  let ⟨i, hi, nd, hx⟩ := hx; ⟨i, h _ hi, nd, hx⟩

theorem span_sub_dirty (b : TxSlotBundle c metas signers ix progId n) {i : Fin n}
    (hnd : b.nonDup i = true) {dirty : List Nat} (hi : i.val ∈ dirty) {sz : UInt64}
    (hSz : sz.toNat ≤ (b.acct i).data.size) {x : Ptr} (hx : inSpan (b.dataPtr i.val) sz x) :
    b.inDirtyDataSlots dirty x := by
  refine ⟨i, hi, hnd, ?_⟩
  unfold inSpan at hx; unfold inSpanNat
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

theorem data_unchanged (b : TxSlotBundle c metas signers ix progId n) {s1 s2 : SvmState} {l : List Nat}
    (hMem : MemStackOr s1 s2 (b.inDirtyDataSlots l)) {i : Fin n} (nd : b.nonDup i = true)
    (hi : i.val ∉ l) {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size) :
    AccMemUnchanged s1 s2 (b.dataPtr i.val) sz := by
  have h := (b.slot_unchanged_of_memStackOr (hMem.weaken fun _ hx => b.inDirtyDataSlots_sub_inDirtySlots hx) nd hi).2
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hO : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  intro x hx
  exact h x ⟨hx.1, by have := hx.2; rw [hO]; omega⟩

theorem dataSpanValid (b : TxSlotBundle c metas signers ix progId n) {i : Fin n}
    (hnd : b.nonDup i = true) {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size) :
    SpanValid (b.dataPtr i.val) sz :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span hnd (Nat.le_add_right_of_le hsz)) hnd

end Helpers

/-- Re-added from the pre-compression `TypedTradeWire3` (upstream inlined it). -/
theorem mkt_dex_of_req {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    {iM iD : Fin k} (hndM : b.nonDup iM = true) (hndD : b.nonDup iD = true)
    {mA : ChainAcct} (hmSome : c.accts (b.key iM) = some mA) (hmSz : Market.size.toNat ≤ mA.data.size)
    (hReq : readPubkey b.sPre (b.dataPtr iM.val + Market.dexOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr iD.val))) :
    (mktOf mA).dex = b.key iD := by
  have hPre := Market.readBytes_eq_read_pre b hndM (slotAcct_eq hmSome ▸ hmSz)
  rw [slotAcct_eq hmSome] at hPre
  exact (congrArg Market.dex hPre).trans (hReq.trans (b.lift_read_keyPtr hndD))
theorem fullBundle_slotPtr_ge_accLo {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j ≤ metas.length) :
    ACC_MEM_LO.toNat ≤ ((fullBundle hB progId).slotPtr j).toNat := by
  have hP := (fullBundle hB progId).validInput.accPtr_toNat
    (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hj)
  unfold TxSlotBundle.slotPtr
  rw [hP]
  omega

section Facts
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}

/-- Local variant of `mkt_slot_facts`: the guards ran at `s`, which agrees with `b.sPre` on slot `j`
(header and data, and everything after it) and on the header of the DEX slot `d`. -/
theorem mkt_slot_facts_local (b : TxSlotBundle c metas signers ix progId n) {j d : Fin n}
    (hNd : b.nonDup j = true) (hNdD : b.nonDup d = true) {s : SvmState}
    (hAg : ∀ x : Ptr, (b.slotPtr j.val).toNat ≤ x.toNat → s.mem x = b.sPre.mem x)
    (hAgD : AccMemUnchanged b.sPre s (b.slotPtr d.val) 88)
    (hPid : (b.slotPtr j.val).toNat ≤ b.progIdPtr.toNat) (hPidNW : b.progIdPtr.toNat + 32 ≤ 2 ^ 64)
    (hW : s.readU8 (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0)
    (hOwn : accOwner s (b.slotPtr j.val) = readPubkey s b.progIdPtr)
    (hLen : s.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = MktOff.size)
    (hMag : s.readU32 (b.slotPtr j.val + ABI.accDataOffset) = MAGIC_MARKET)
    (hDex : readPubkey s (b.dataPtr j.val + Market.dexOff) = readPubkey s (AccountView.keyPtr (b.slotPtr d.val))) :
    metaIsWritable metas (b.key j) = true ∧ ∃ mAcct : ChainAcct, c.accts (b.key j) = some mAcct ∧
      IsMktAcct progId mAcct ∧ (mktOf mAcct).dex = b.key d ∧ SpanValid (b.dataPtr j.val) Market.size := by
  have hInfo := b.slot_info hNd
  have hInfoD := b.slot_info hNdD
  have hPidB := b.disj_progId hNd
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hLo : ACC_MEM_LO.toNat = 17179869184 := rfl
  have e2 := ptr_add (b := b.slotPtr j.val) ABI.accIsWritableOffset 2 rfl (by omega)
  have hD88 : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have e16 := ptr_add (b := b.dataPtr j.val) Market.dexOff 16 rfl (by omega)
  have hK0 := keyPtr_toNat_of_lt (a := b.slotPtr d.val) (by omega)
  have hPidAg : readPubkey s b.progIdPtr = readPubkey b.sPre b.progIdPtr :=
    readPubkey_eq_of_mem_agree hPidNW (fun x hx => hAg x (by unfold inSpanNat at hx; omega))
  obtain ⟨mAcct, hmSome, hmOwn, hmSz, hmMag, hmSv⟩ := b.unpack_owned_magic_slot_of_agree hNd (by decide)
    (fun x hx => hAg x hx.1)
    (hOwn.trans (hPidAg.trans b.lift_progId)) hLen hMag
  refine ⟨hInfo.2.2.2.2.2.2.2.2.1.mp fun h0 => hW ((hAg _ (by omega)).trans h0), mAcct, hmSome,
    ⟨hmOwn, hmSz, hmMag⟩, mkt_dex_of_req b hNd hNdD hmSome (Nat.le_of_eq hmSz.symm) ?_, hmSv⟩
  have h1 : readPubkey s (b.dataPtr j.val + Market.dexOff) = readPubkey b.sPre (b.dataPtr j.val + Market.dexOff) :=
    readPubkey_eq_of_mem_agree (by omega) (fun x hx => hAg x (by unfold inSpanNat at hx; omega))
  have h2 : readPubkey s (AccountView.keyPtr (b.slotPtr d.val)) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr d.val)) :=
    readPubkey_eq_of_mem_agree (by omega) (fun x hx => (hAgD x (by unfold inSpanNat at hx; unfold inSpan; have : (88 : UInt64).toNat = 88 := rfl; omega)).symm)
  rw [← h1, ← h2]
  exact hDex
end Facts

section Loop
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

/-- Facts about the `j`-th trailing market slot (`2 + j`) established by the loop guards. -/
def MktFacts (b : TxSlotBundle c metas signers ix progId metas.length) (s sEnd : SvmState) (j : Nat) : Prop :=
  ∃ hj : 2 + j < metas.length, b.nonDup ⟨2 + j, hj⟩ = true ∧
    metaIsWritable metas (b.key ⟨2 + j, hj⟩) = true ∧
    (∃ mAcct : ChainAcct, c.accts (b.key ⟨2 + j, hj⟩) = some mAcct ∧ IsMktAcct progId mAcct ∧
      (mktOf mAcct).dex = b.key ⟨0, by omega⟩) ∧
    MktPres (Market.read s (b.dataPtr (2 + j))) (Market.read sEnd (b.dataPtr (2 + j)))

def LoopPost (b : TxSlotBundle c metas signers ix progId metas.length) (k i : Nat) (s sEnd : SvmState) : Prop :=
  StackStep s sEnd (56 * (k - i)) ∧ MemStackOr s sEnd (b.inDirtyDataSlots (dirtyL (2 + i) (k - i))) ∧
  DexPres (Dex.read s (b.dataPtr 0)) (Dex.read sEnd (b.dataPtr 0)) ∧ PflPres s sEnd (b.dataPtr 1) ∧
  ∀ j, i ≤ j → j < k → MktFacts b s sEnd j


variable (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
local notation "FB" => fullBundle hB progId

theorem refreshLegsLoop_spec {curSlot : UInt64} {k : Nat} (hk8 : k ≤ 8) (hMLen : 2 + k ≤ metas.length)
    (hNd0 : (FB).nonDup ⟨0, by omega⟩ = true) (hNd1 : (FB).nonDup ⟨1, by omega⟩ = true)
    (hSz0 : Dex.size.toNat ≤ ((FB).acct ⟨0, by omega⟩).data.size)
    (hSz1 : PflOff.size.toNat ≤ ((FB).acct ⟨1, by omega⟩).data.size) :
    ∀ (n i : Nat) (rem : UInt64) (s sEnd : SvmState), n = k - i → i ≤ k → rem.toNat = k - i →
      StackRoom s (56 * (k - i)) →
      MemStackOr (FB).sPre s ((FB).inDirtyDataSlots (dirtyL 2 i)) →
      refreshLegsLoop ((FB).dataPtr 0) (AccountView.keyPtr ((FB).slotPtr 0)) ((FB).dataPtr 1)
        (FB).progIdPtr curSlot ((FB).slotPtr (2 + i)) rem s = .ok () sEnd →
      LoopPost (FB) k i s sEnd := by
  intro n
  induction n with
  | zero =>
    intro i rem s sEnd hn hik hrem hRoom hPre hOk
    have hrem0 : ¬ rem > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; change ¬ 0 < rem.toNat; omega
    rw [refreshLegsLoop, dite_eq_right hrem0] at hOk
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    exact ⟨StackStep.refl _ _, MemStackOr.refl _ _, DexPres.refl _, PflPres.refl _ _,
      fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro i rem s sEnd hn hik hrem hRoom hPre hOk
    have hik' : i < k := by omega
    have hjLt : 2 + i < metas.length := by omega
    have hrem0 : rem > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; change 0 < rem.toNat; omega
    rw [refreshLegsLoop, dite_eq_left hrem0] at hOk
    svm_symexec +split hOk using [@checkOwnedMagic, @checkMagic, findLegLoop_spec]
    subst hs₁
    have hHi := hRoom.2
    have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hLo := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hjLt)
    have hPnot : ∀ x : Ptr, ((FB).slotPtr (2 + i)).toNat ≤ x.toNat →
        ¬ (FB).inDirtyDataSlots (dirtyL 2 i) x := fun x hx =>
      notDirty_of_ge FB hjLt (fun m hm => by
        simp only [dirtyL, List.mem_cons, List.mem_range'_1] at hm; omega) hx
    have hAg : ∀ x : Ptr, ((FB).slotPtr (2 + i)).toNat ≤ x.toNat → s₁.mem x = (FB).sPre.mem x :=
      fun x hx => hPre x (fun h => h.elim (fun hs => by omega) (hPnot x hx))
    have hNd : (FB).nonDup ⟨2 + i, hjLt⟩ = true :=
      (CommitCoverage.full_nonDup hB _).2 (nonDup_of_marker_on_validInput (FB).validInput
        (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hjLt)
        ((hAg _ (Nat.le_refl _)).symm.trans hreq))
    have hNd0' : (FB).nonDup (⟨0, by omega⟩ : Fin metas.length) = true := hNd0
    have hHdr0 := (FB).hdr_unchanged_of_inDirtyDataSlots hPre hNd0'
    have hPidB := (FB).disj_progId hNd
    obtain ⟨hWr, mAcct, hmSome, hmIs, hmDex, hmSv⟩ := mkt_slot_facts_local (FB)
      (j := ⟨2 + i, hjLt⟩) (d := ⟨0, by omega⟩) hNd hNd0' hAg hHdr0 (by omega) (by omega)
      hwritable howned howned_1 howned_2 hkey
    have hmAcct : (FB).acct ⟨2 + i, hjLt⟩ = mAcct := slotAcct_eq hmSome
    have hSzM : Market.size.toNat ≤ ((FB).acct ⟨2 + i, hjLt⟩).data.size := by rw [hmAcct, hmIs.2.1]; exact Nat.le_refl _
    have hi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_2
    have hAct := FirstRes.active hfindLegLoop_1 hreq_2
    have vD := dataSpanValid (FB) hNd0' hSz0
    have vM := dataSpanValid (FB) hNd hSzM
    have vP := dataSpanValid (FB) (i := ⟨1, by omega⟩) hNd1 hSz1
    have pf : PFrame ((FB).dataPtr 0) ((FB).dataPtr (2 + i)) ((FB).dataPtr 1) :=
      ⟨vD, vM, vP,
        (FB).lift_disj_data (i := ⟨0, by omega⟩) (j := ⟨2 + i, hjLt⟩) (by simp only [ne_eq, Fin.mk.injEq]; omega) hNd0' hNd hSz0 hSzM,
        (FB).lift_disj_data (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp only [ne_eq, Fin.mk.injEq]; omega) hNd0' hNd1 hSz0 hSz1,
        (FB).lift_disj_data (i := ⟨2 + i, hjLt⟩) (j := ⟨1, by omega⟩) (by simp only [ne_eq, Fin.mk.injEq]; omega) hNd hNd1 hSzM hSz1⟩
    have hSp56 : StackRoom s₁ 56 := hRoom.mono (by
      have : 1 ≤ k - i := by omega
      omega)
    obtain ⟨rr, s₂, hSet, hOk⟩ := (bind_ok_iff ..).mp hOk
    obtain ⟨hD2, hM2, hP2, hAct2, hOth2, hMem2, hSt2, hSlot2⟩ :=
      settleAndRefreshLeg_pres pf hi8 curSlot hAct hSp56 hSet
    obtain ⟨u, s₃, hFree, hOk⟩ := (bind_ok_iff ..).mp hOk
    obtain ⟨hD3, hM3, hH3, hO3, hP3, hMem3, hSp3, hSl3⟩ := freeLegIfEmpty_pres pf hi8 hFree
    obtain ⟨nxt, s₄, hCur, hRec⟩ := (bind_ok_iff ..).mp hOk
    have hSt3 : StackStep s₁ s₃ 56 := by unfold StackStep at *; rw [hSp3]; exact hSt2
    have hHi2 : s₂.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSt2.2 hHi
    have mem12 : MemStackOr s₁ s₂ (TriWall ((FB).dataPtr 0) ((FB).dataPtr (2 + i)) ((FB).dataPtr 1)) :=
      hMem2.to_memStackOr hHi
    have mem23 : MemStackOr s₂ s₃ (inSpan ((FB).dataPtr 1) PflOff.size) := hMem3.to_memStackOr hHi2
    have hL3 : ∀ m ∈ [0, 1, 2 + i], m ∈ dirtyL 2 (i + 1) := by
      intro m hm
      simp only [dirtyL, List.mem_cons, List.mem_range'_1, List.mem_nil_iff, or_false] at hm ⊢
      omega
    have hL3' : ∀ m ∈ dirtyL 2 i, m ∈ dirtyL 2 (i + 1) := by
      intro m hm
      simp only [dirtyL, List.mem_cons, List.mem_range'_1] at hm ⊢
      omega
    have hWall : ∀ x : Ptr, (TriWall ((FB).dataPtr 0) ((FB).dataPtr (2 + i)) ((FB).dataPtr 1) x ∨
        inSpan ((FB).dataPtr 1) PflOff.size x) → (FB).inDirtyDataSlots [0, 1, 2 + i] x := by
      intro x hx
      rcases hx with (h | h | h) | h
      · exact span_sub_dirty (FB) hNd0' (by simp) hSz0 h
      · exact span_sub_dirty (FB) hNd (i := ⟨2 + i, hjLt⟩) (by simp) hSzM h
      · exact span_sub_dirty (FB) hNd1 (i := ⟨1, by omega⟩) (by simp) hSz1 h
      · exact span_sub_dirty (FB) hNd1 (i := ⟨1, by omega⟩) (by simp) hSz1 h
    have hMem13 : MemStackOr s₁ s₃ ((FB).inDirtyDataSlots [0, 1, 2 + i]) :=
      (mem12.trans mem23).weaken (fun x hx => hx.elim (fun h => hWall x (Or.inl h)) (fun h => hWall x (Or.inr h)))
    have hPre' : MemStackOr (FB).sPre s₃ ((FB).inDirtyDataSlots (dirtyL 2 (i + 1))) :=
      (hPre.trans hMem13).weaken (fun x hx => hx.elim (inDirty_mono (FB) hL3') (inDirty_mono (FB) hL3))
    have hHdrJ := (FB).hdr_unchanged_of_inDirtyDataSlots hPre' hNd
    dsimp only at hHdrJ
    have hNxt : nxt = (FB).slotPtr (2 + (i + 1)) ∧ s₄ = s₃ := by
      obtain ⟨hs4, hn⟩ := (nextCursor_ok_iff _ _ _ _).mp hCur
      obtain ⟨-, hn2⟩ := (nextCursor_ok_iff _ _ _ _).mp ((FB).nextCursor_at hjLt)
      have hb : ((FB).slotPtr (2 + i)).toNat + 88 + ((FB).acct ⟨2 + i, hjLt⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := ((FB).slot_info hNd).2.1
      have hMx : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have e80 := ptr_add (b := (FB).slotPtr (2 + i)) ABI.accDataLenOffset 80 rfl (by omega)
      have r8 : s₃.readU8 ((FB).slotPtr (2 + i)) = (FB).sPre.readU8 ((FB).slotPtr (2 + i)) :=
        (readU8_eq_of_mem_agree (fun x hx => hHdrJ x (by
          unfold inSpanNat at hx; unfold inSpan; have : (88 : UInt64).toNat = 88 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega))).symm
      have r64 : s₃.readU64 ((FB).slotPtr (2 + i) + ABI.accDataLenOffset) =
          (FB).sPre.readU64 ((FB).slotPtr (2 + i) + ABI.accDataLenOffset) :=
        (readU64_eq_of_mem_agree (by omega) (fun x hx => hHdrJ x (by
          unfold inSpanNat at hx; unfold inSpan; have : (88 : UInt64).toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))).symm
      refine ⟨?_, hs4⟩
      rw [show 2 + (i + 1) = 2 + i + 1 by omega, hn, r8, r64]
      exact hn2.symm
    obtain ⟨hn1, hs4⟩ := hNxt
    subst hn1
    rw [hs4] at hRec
    have hRem' : (rem - 1).toNat = k - (i + 1) := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
    have hRoom' : StackRoom s₃ (56 * (k - (i + 1))) :=
      StackStep.room_after (need := 56 * (k - (i + 1))) (k := 56) (hRoom.mono (by omega)) hSt3
    obtain ⟨hS', hF', hD', hP', hMk'⟩ := ih (i + 1) (rem - 1) s₃ sEnd (by omega) (by omega) hRem' hRoom' hPre' hRec
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := hS'.1; have := hS'.2; have := hSt3.1; have := hSt3.2
      unfold StackStep
      have e : 56 * (k - i) = 56 * (k - (i + 1)) + 56 := by omega
      rw [e]; omega
    · have hL : ∀ m ∈ [0, 1, 2 + i], m ∈ dirtyL (2 + i) (k - i) := by
        intro m hm; simp only [dirtyL, List.mem_cons, List.mem_range'_1, List.mem_nil_iff, or_false] at hm ⊢; omega
      have hL' : ∀ m ∈ dirtyL (2 + (i + 1)) (k - (i + 1)), m ∈ dirtyL (2 + i) (k - i) := by
        intro m hm; simp only [dirtyL, List.mem_cons, List.mem_range'_1] at hm ⊢; omega
      exact (hMem13.trans hF').weaken (fun x hx => hx.elim (inDirty_mono (FB) hL) (inDirty_mono (FB) hL'))
    · have hDp : DexPres (Dex.read s₁ ((FB).dataPtr 0)) (Dex.read s₃ ((FB).dataPtr 0)) := by rw [hD3]; exact hD2
      exact hDp.trans hD'
    · exact (hP2.trans hP3).trans hP'
    · intro j hij hjk
      by_cases hji : j = i
      · subst hji
        refine ⟨hjLt, hNd, hWr, ⟨mAcct, hmSome, hmIs, hmDex⟩, ?_⟩
        have hMp : MktPres (Market.read s₁ ((FB).dataPtr (2 + j))) (Market.read s₃ ((FB).dataPtr (2 + j))) := by
          rw [hM3]; exact hM2
        have hmNot : (2 + j) ∉ dirtyL (2 + (j + 1)) (k - (j + 1)) := by
          simp only [dirtyL, List.mem_cons, List.mem_range'_1]; omega
        have hUn : AccMemUnchanged s₃ sEnd ((FB).dataPtr (2 + j)) Market.size :=
          data_unchanged (FB) hF' (i := ⟨2 + j, hjLt⟩) hNd hmNot hSzM
        rw [Market.read_eq_of_mem_agree vM hUn]
        exact hMp
      · obtain ⟨hj', ndj, wrj, ⟨mA, hmS2, hIs2, hdex2⟩, hp⟩ := hMk' j (by omega) hjk
        refine ⟨hj', ndj, wrj, ⟨mA, hmS2, hIs2, hdex2⟩, ?_⟩
        have hSzJ : Market.size.toNat ≤ ((FB).acct ⟨2 + j, hj'⟩).data.size := by
          rw [slotAcct_eq hmS2, hIs2.2.1]; exact Nat.le_refl _
        have hjNot : (2 + j) ∉ [0, 1, 2 + i] := by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega
        have hUn : AccMemUnchanged s₁ s₃ ((FB).dataPtr (2 + j)) Market.size :=
          data_unchanged (FB) hMem13 (i := ⟨2 + j, hj'⟩) ndj hjNot hSzJ
        have vJ : SpanValid ((FB).dataPtr (2 + j)) Market.size := dataSpanValid (FB) ndj hSzJ
        have hp' : MktPres (Market.read s₃ ((FB).dataPtr (2 + j))) (Market.read sEnd ((FB).dataPtr (2 + j))) := hp
        rw [Market.read_eq_of_mem_agree vJ hUn] at hp'
        exact hp'
end Loop

section Main
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  (hB : AgaveTxBounds c metas signers ix) (w : TypedWorld)
local notation "FB" => fullBundle hB w.progId
include hB

theorem refreshLegs_core (hCpi : VerifyCpiHandler) {sPost : SvmState} (hInv : w.Inv c)
    (hRun : handleRefreshLegs ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    StepFacts w (.live .refreshLegs) c (commitTx c metas signers sPost) := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix w.progId hCpi) ACC_MEM_LO
      (FB).specs (UInt64.ofNat ix.size) := (FB).validInputWithCpi hCpi
  unfold handleRefreshLegs at hRun
  obtain ⟨⟨dex, pfl, ts, tc, ixS, pid⟩, s1, hP, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, hTc, rfl, rfl, m0, m1⟩ := valid.parseStrict2Trail_ok hP
  dsimp only at hRun
  svm_symexec hRun
  have hSpLen : (FB).specs.length = metas.length := txAccSpecs_length c metas signers
  have hk1 : 1 ≤ metas.length - 2 := by
    have h := UInt64.le_iff_toNat_le.mp hreq.1; rw [hTc] at h; change 1 ≤ _ at h; omega
  have hk8 : metas.length - 2 ≤ 8 := by
    have h := UInt64.le_iff_toNat_le.mp hreq.2; rw [hTc] at h; change _ ≤ 8 at h; omega
  have hMLen : 2 + (metas.length - 2) ≤ metas.length := by omega
  have hNd0 : (FB).nonDup ⟨0, by omega⟩ = true := (CommitCoverage.full_nonDup hB _).2 m0
  have hNd1 : (FB).nonDup ⟨1, by omega⟩ = true := (CommitCoverage.full_nonDup hB _).2 m1
  simp only [serializeTxWithCpi_accOwner, serializeTxWithCpi_readPubkey, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readU32, serializeTxWithCpi_readU8] at howned howned_1 howned_2 howned_3 howned_1_1 howned_2_1 hrequireWritable hrequireWritable_1
  have hW0 := ((FB).slot_info hNd0).2.2.2.2.2.2.2.2.1.mp hrequireWritable
  have hW1 := ((FB).slot_info hNd1).2.2.2.2.2.2.2.2.1.mp hrequireWritable_1
  have hPid := (FB).lift_progId
  obtain ⟨dAcct, hdSome, hdOwn, hdSz, hdMag, hdSv⟩ :=
    (FB).unpack_owned_magic_slot hNd0 (by decide) (howned.trans hPid) howned_1 howned_2
  obtain ⟨pAcct, hpSome, hpOwn, hpSz, hpMag, hpSv⟩ :=
    (FB).unpack_owned_magic_slot hNd1 (by decide) (howned_3.trans hPid) howned_1_1 howned_2_1
  have hSz0 : Dex.size.toNat ≤ ((FB).acct ⟨0, by omega⟩).data.size := by
    rw [slotAcct_eq hdSome, hdSz]; exact Nat.le_refl _
  have hSz1 : PflOff.size.toNat ≤ ((FB).acct ⟨1, by omega⟩).data.size := by
    rw [slotAcct_eq hpSome, hpSz]; exact Nat.le_refl _
  obtain ⟨curSlot, sC, hClk, hLoop⟩ := (bind_ok_iff ..).mp hRun
  have hR0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi (k := 56 * 8 + 41) (by omega)
  obtain ⟨-, hStep⟩ := getClockSlot_stepB (hR0.mono (by omega)) hClk
  have hRoomC : StackRoom sC (56 * (metas.length - 2 - 0)) :=
    StackStep.room_after (need := 56 * (metas.length - 2 - 0)) (k := 40) (hR0.mono (by omega)) hStep.1
  have hPre0 : MemStackOr (FB).sPre sC ((FB).inDirtyDataSlots (dirtyL 2 0)) :=
    (hStep.2.1.to_memStackOr hR0.2).weaken (fun _ h => h.elim)
  have hrem : (UInt64.ofNat ((FB).specs.length - 2)).toNat = metas.length - 2 - 0 := by omega
  obtain ⟨hS, hF, hD, hPf, hMk⟩ := refreshLegsLoop_spec hB w.progId hk8 hMLen hNd0 hNd1 hSz0 hSz1
    (metas.length - 2 - 0) 0 (UInt64.ofNat ((FB).specs.length - 2)) sC sPost rfl (Nat.zero_le _) hrem hRoomC
    hPre0 hLoop
  simp only [Nat.add_zero, Nat.sub_zero] at hF hMk hrem
  have hMem0 : MemStackOr (FB).sPre sC (fun _ => False) := hStep.2.1.to_memStackOr hR0.2
  have hTot : MemStackOr (FB).sPre sPost ((FB).inDirtyDataSlots (dirtyL 2 (metas.length - 2))) :=
    (hMem0.trans hF).weaken (fun x hx => hx.elim (fun h => h.elim) id)
  have hNd0' : (FB).nonDup (⟨0, by omega⟩ : Fin metas.length) = true := hNd0
  have vD := dataSpanValid (FB) hNd0' hSz0
  have vP := dataSpanValid (FB) (i := ⟨1, by omega⟩) hNd1 hSz1
  have hUnD : AccMemUnchanged (FB).sPre sC ((FB).dataPtr 0) Dex.size := hMem0.accMemUnchanged vD (fun x _ h => h)
  have hUnP : AccMemUnchanged (FB).sPre sC ((FB).dataPtr 1) PflOff.size := hMem0.accMemUnchanged vP (fun x _ h => h)
  have hDpre : Dex.read sC ((FB).dataPtr 0) = Dex.read (FB).sPre ((FB).dataPtr 0) :=
    Dex.read_eq_of_mem_agree vD hUnD
  obtain ⟨hHdrEq, hLegsEq⟩ := TypedKernelInvPfl.portfolioReads vP hUnP
  have hPflPre : PflPres (FB).sPre sC ((FB).dataPtr 1) := PflPres.of_reads hHdrEq hLegsEq
  have dexO : Owned (FB) ⟨0, by omega⟩ Dex.size MAGIC_DEX := by
    obtain rfl := slotAcct_eq hdSome; exact ⟨hNd0, hW0, hdSome, hdOwn, hdSz, hdMag⟩
  have pflO : Owned (FB) ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO := by
    obtain rfl := slotAcct_eq hpSome; exact ⟨hNd1, hW1, hpSome, hpOwn, hpSz, hpMag⟩
  have key := commitTx_tradeOps_stepFacts (FB) (sPost := sPost) (w := w)
    (iDex := ⟨0, by omega⟩) (iPfl1 := ⟨1, by omega⟩) (iPfl2 := ⟨1, by omega⟩)
    (mktSlots := (List.finRange (metas.length - 2)).map fun idx => (⟨2 + idx.val, by omega⟩ : Fin metas.length))
    (cpi := []) (dirty := dirtyL 2 (metas.length - 2))
    dexO pflO pflO
    (by dsimp only; rw [← hDpre]; exact hD) (hPflPre.trans hPf) (hPflPre.trans hPf)
    ?_ (hTot.weaken (fun x hx => Or.inr hx)) ?_ (fun i hi => absurd hi (by simp)) hInv
  · obtain ⟨a1, a2, a3, a4⟩ := key
    exact ⟨a1, a2, a3, fun _ => a4 rfl⟩
  · intro im him
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp him
    obtain ⟨hj', nd, wr, mf, hp⟩ := hMk j.val (Nat.zero_le _) j.isLt
    obtain ⟨mA, hmS, hIs, hdx⟩ := mf
    have hSzJ : Market.size.toNat ≤ ((FB).acct ⟨2 + j.val, hj'⟩).data.size := by
      rw [slotAcct_eq hmS, hIs.2.1]; exact Nat.le_refl _
    have vJ : SpanValid ((FB).dataPtr (2 + j.val)) Market.size := dataSpanValid (FB) nd hSzJ
    have hUn : AccMemUnchanged (FB).sPre sC ((FB).dataPtr (2 + j.val)) Market.size :=
      hMem0.accMemUnchanged vJ (fun x _ h => h)
    have hp' : MktPres (Market.read sC ((FB).dataPtr (2 + j.val))) (Market.read sPost ((FB).dataPtr (2 + j.val))) := hp
    rw [Market.read_eq_of_mem_agree vJ hUn] at hp'
    refine ⟨?_, hp'⟩
    obtain rfl := slotAcct_eq hmS
    exact ⟨nd, wr, hmS, hIs⟩
  · intro i hi
    simp only [dirtyL, List.mem_cons, List.mem_range'_1] at hi
    rcases hi with h0 | h1 | ⟨h2, h3⟩
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr
        ⟨⟨i.val - 2, by omega⟩, List.mem_finRange _, Fin.ext (by simp only; omega)⟩)))
end Main

/-- **Op 26**: `refreshLegs` discharges `HandlerPres`. -/
theorem handleRefreshLegs_pres (w : TypedWorld) : HandlerPres w .refreshLegs :=
  fun _ _ _ _ hCpi _ hB hInv _ _ hRun _ => refreshLegs_core hB w hCpi hInv hRun
