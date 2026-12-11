import Percolator.Verify.TypedRefreshLegsWire
namespace Percolator.Verify.TypedTradeFreshWire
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
open Percolator.Verify.TypedRefreshLegsWire

section Helpers
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- The cursor step from a non-duplicate slot reads only its 88-byte header: if that header is unchanged
since `sPre`, the next cursor is the canonical next slot. -/
theorem trail_nxt (b : TxSlotBundle c metas signers ix progId metas.length) {j : Nat} (hj : j < metas.length)
    (hnd : b.nonDup ⟨j, hj⟩ = true) {s : SvmState} {nxt : Ptr}
    (hHdr : AccMemUnchanged b.sPre s (b.slotPtr j) 88)
    (hc : AccountView.nextCursor (b.slotPtr j) s = .ok nxt s) : nxt = b.slotPtr (j + 1) := by
  obtain ⟨-, hn⟩ := (nextCursor_ok_iff _ _ _ _).mp hc
  obtain ⟨-, hn2⟩ := (nextCursor_ok_iff _ _ _ _).mp (b.nextCursor_at hj)
  have hb : (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (b.slot_info hnd).2.1
  have hMx : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have e80 := ptr_add (b := b.slotPtr j) ABI.accDataLenOffset 80 rfl (by omega)
  have r8 : s.readU8 (b.slotPtr j) = b.sPre.readU8 (b.slotPtr j) :=
    (readU8_eq_of_mem_agree (fun x hx => hHdr x (by
      unfold inSpanNat at hx; unfold inSpan; have : (88 : UInt64).toNat = 88 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega))).symm
  have r64 : s.readU64 (b.slotPtr j + ABI.accDataLenOffset) = b.sPre.readU64 (b.slotPtr j + ABI.accDataLenOffset) :=
    (readU64_eq_of_mem_agree (by omega) (fun x hx => hHdr x (by
      unfold inSpanNat at hx; unfold inSpan; have : (88 : UInt64).toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))).symm
  rw [hn, r8, r64]
  exact hn2.symm

/-- Owned, magic-checked and sized as a market, read at a state agreeing with `sPre` on the header and magic. -/
theorem trail_static_of_agree (b : TxSlotBundle c metas signers ix progId metas.length) {j : Nat} (hj : j < metas.length)
    (hnd : b.nonDup ⟨j, hj⟩ = true) {s : SvmState}
    (hAg : ∀ x : Ptr, (b.slotPtr j).toNat ≤ x.toNat → s.mem x = b.sPre.mem x)
    (hOwn : accOwner s (b.slotPtr j) = readPubkey s b.progIdPtr)
    (hLen : s.readU64 (b.slotPtr j + ABI.accDataLenOffset) = Market.size)
    (hMag : s.readU32 (b.slotPtr j + ABI.accDataOffset) = MAGIC_MARKET) :
    ∃ mAcct : ChainAcct, c.accts (b.key ⟨j, hj⟩) = some mAcct ∧ IsMktAcct progId mAcct := by
  have hPidB := b.disj_progId hnd
  dsimp only at hPidB
  have hPidNW : b.progIdPtr.toNat + 32 ≤ 2 ^ 64 := by omega
  have hPidAg : readPubkey s b.progIdPtr = readPubkey b.sPre b.progIdPtr :=
    readPubkey_eq_of_mem_agree hPidNW (fun x hx => hAg x (by unfold inSpanNat at hx; omega))
  obtain ⟨mAcct, hmSome, hmOwn, hmSz, hmMag, -⟩ := b.unpack_owned_magic_slot_of_agree hnd (by decide)
    (fun x hx => hAg x hx.1) (hOwn.trans (hPidAg.trans b.lift_progId)) hLen hMag
  exact ⟨mAcct, hmSome, hmOwn, hmSz, hmMag⟩

end Helpers

section Loop
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

/-- Slot `m` is a writable account of the transaction. -/
def wrAt (b : TxSlotBundle c metas signers ix progId metas.length) (m : Nat) : Bool :=
  if h : m < metas.length then metaIsWritable metas (b.key ⟨m, h⟩) else false

/-- Data slots possibly written by one trailing-market refresh loop on portfolio slot `p`: the DEX, the
portfolio and the writable trailing market slots in `[lo, lo + n)`. -/
def trailL (b : TxSlotBundle c metas signers ix progId metas.length) (p lo n : Nat) : List Nat :=
  0 :: p :: (List.range' lo n).filter (wrAt b)

theorem mem_trailL (b : TxSlotBundle c metas signers ix progId metas.length) {p lo n m : Nat} :
    m ∈ trailL b p lo n ↔ m = 0 ∨ m = p ∨ (lo ≤ m ∧ m < lo + n ∧ wrAt b m = true) := by
  simp only [trailL, List.mem_cons, List.mem_filter, List.mem_range'_1]
  constructor
  · rintro (h | h | ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
  · rintro (h | h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨⟨h1, h2⟩, h3⟩)

theorem trailL_sub (b : TxSlotBundle c metas signers ix progId metas.length) {p lo n lo' n' : Nat}
    (h : lo' ≤ lo ∧ lo + n ≤ lo' + n') : ∀ m ∈ trailL b p lo n, m ∈ trailL b p lo' n' := by
  intro m hm
  rw [mem_trailL] at hm ⊢
  rcases hm with h1 | h1 | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨by omega, by omega, h3⟩)

theorem trailL_cons (b : TxSlotBundle c metas signers ix progId metas.length) {p lo n m : Nat}
    (hw : wrAt b m = true) (h1 : lo ≤ m) (h2 : m < lo + n) : m ∈ trailL b p lo n :=
  (mem_trailL b).mpr (Or.inr (Or.inr ⟨h1, h2, hw⟩))

/-- Static facts about the `j`-th trailing slot (`6 + j`): a distinct, program-owned market account. -/
def TrailStatic (b : TxSlotBundle c metas signers ix progId metas.length) (j : Nat) : Prop :=
  ∃ hj : 6 + j < metas.length, b.nonDup ⟨6 + j, hj⟩ = true ∧
    ∃ mAcct : ChainAcct, c.accts (b.key ⟨6 + j, hj⟩) = some mAcct ∧ IsMktAcct progId mAcct

def TrailFacts (b : TxSlotBundle c metas signers ix progId metas.length) (s sEnd : SvmState) (j : Nat) : Prop :=
  TrailStatic b j ∧ MktPres (Market.read s (b.dataPtr (6 + j))) (Market.read sEnd (b.dataPtr (6 + j)))

def TrailPost (b : TxSlotBundle c metas signers ix progId metas.length) (p k i : Nat) (s sEnd : SvmState) : Prop :=
  StackStep s sEnd (56 * (k - i)) ∧ MemStackOr s sEnd (b.inDirtyDataSlots (trailL b p (6 + i) (k - i))) ∧
  DexPres (Dex.read s (b.dataPtr 0)) (Dex.read sEnd (b.dataPtr 0)) ∧ PflPres s sEnd (b.dataPtr p) ∧
  ∀ j, i ≤ j → j < k → TrailFacts b s sEnd j

variable (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
local notation "FB" => fullBundle hB progId

theorem refreshTrailLoop_spec {curSlot : UInt64} {p k : Nat} (hp : p = 2 ∨ p = 4) (hMLen : 6 + k ≤ metas.length)
    (hpl : p < metas.length)
    (hNd0 : (FB).nonDup ⟨0, by omega⟩ = true) (hNdp : (FB).nonDup ⟨p, hpl⟩ = true)
    (hSz0 : Dex.size.toNat ≤ ((FB).acct ⟨0, by omega⟩).data.size)
    (hSzp : PflOff.size.toNat ≤ ((FB).acct ⟨p, hpl⟩).data.size)
    (Dbase : List Nat) (hMode : Dbase = [] ∨ ∀ j, j < k → TrailStatic (FB) j) :
    ∀ (n i : Nat) (cur : Ptr) (rem mask r : UInt64) (s sEnd : SvmState), n = k - i → i ≤ k → rem.toNat = k - i →
      (i < k → cur = (FB).slotPtr (6 + i)) →
      StackRoom s (56 * (k - i)) →
      MemStackOr (FB).sPre s ((FB).inDirtyDataSlots (Dbase ++ trailL (FB) p 6 i)) →
      refreshTrailMaskLoop ((FB).dataPtr 0) (AccountView.keyPtr ((FB).slotPtr 0)) ((FB).dataPtr p)
        (FB).progIdPtr curSlot cur rem mask s = .ok r sEnd →
      TrailPost (FB) p k i s sEnd := by
  intro n
  induction n with
  | zero =>
    intro i cur rem mask r s sEnd hn hik hrem hcur hRoom hPre hOk
    have hrem0 : ¬ rem > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; change ¬ 0 < rem.toNat; omega
    rw [refreshTrailMaskLoop, dite_eq_right hrem0] at hOk
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    exact ⟨StackStep.refl _ _, MemStackOr.refl _ _, DexPres.refl _, PflPres.refl _ _,
      fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro i cur rem mask r s sEnd hn hik hrem hcur hRoom hPre hOk
    have hik' : i < k := by omega
    have hjLt : 6 + i < metas.length := by omega
    have hrem0 : rem > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; change 0 < rem.toNat; omega
    rw [refreshTrailMaskLoop, dite_eq_left hrem0] at hOk
    have hc := hcur hik'
    subst hc
    svm_symexec +split hOk using [@checkOwnedMagic, @checkMagic, findLegLoop_spec]
    all_goals
      subst hs₁
      have hHi := hRoom.2
      have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hLo := fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hjLt)
    all_goals
      obtain ⟨hNd, mAcct, hmSome, hmIs⟩ : (FB).nonDup ⟨6 + i, hjLt⟩ = true ∧
          ∃ mAcct : ChainAcct, c.accts ((FB).key ⟨6 + i, hjLt⟩) = some mAcct ∧ IsMktAcct progId mAcct := by
        rcases hMode with hD | hSt
        · subst hD
          simp only [List.nil_append] at hPre
          have hPnot : ∀ x : Ptr, ((FB).slotPtr (6 + i)).toNat ≤ x.toNat →
              ¬ (FB).inDirtyDataSlots (trailL (FB) p 6 i) x := fun x hx =>
            notDirty_of_ge FB hjLt (fun m hm => by
              simp only [trailL, List.mem_cons, List.mem_filter, List.mem_range'_1] at hm; omega) hx
          have hAg : ∀ x : Ptr, ((FB).slotPtr (6 + i)).toNat ≤ x.toNat → _ = (FB).sPre.mem x :=
            fun x hx => hPre x (fun h => h.elim (fun hs => by omega) (hPnot x hx))
          have hNd : (FB).nonDup ⟨6 + i, hjLt⟩ = true :=
            (CommitCoverage.full_nonDup hB _).2 (nonDup_of_marker_on_validInput (FB).validInput
              (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hjLt)
              ((hAg _ (Nat.le_refl _)).symm.trans hreq))
          exact ⟨hNd, trail_static_of_agree (FB) hjLt hNd hAg howned howned_1 howned_2⟩
        · obtain ⟨_, hnd, mA, h1, h2⟩ := hSt i hik'
          exact ⟨hnd, mA, h1, h2⟩
      have hmAcct : (FB).acct ⟨6 + i, hjLt⟩ = mAcct := slotAcct_eq hmSome
      have hSzM : Market.size.toNat ≤ ((FB).acct ⟨6 + i, hjLt⟩).data.size := by
        rw [hmAcct, hmIs.2.1]; exact Nat.le_refl _
      have vM := dataSpanValid (FB) hNd hSzM
      have hHdr := (FB).hdr_unchanged_of_inDirtyDataSlots hPre hNd
      have hNxt : nxt = (FB).slotPtr (6 + i + 1) := trail_nxt (FB) hjLt hNd hHdr hcursor
      have hRem' : (rem - 1).toNat = k - (i + 1) := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
      have hcur' : i + 1 < k → nxt = (FB).slotPtr (6 + (i + 1)) := fun _ => hNxt
    · -- found: settle, refresh and free the leg, then continue
      have hNd0' : (FB).nonDup (⟨0, by omega⟩ : Fin metas.length) = true := hNd0
      have hNdp' : (FB).nonDup (⟨p, hpl⟩ : Fin metas.length) = true := hNdp
      have hWr : metaIsWritable metas ((FB).key ⟨6 + i, hjLt⟩) = true := by
        have hI := (FB).slot_info hNd
        have hPidB := (FB).disj_progId hNd
        dsimp only at hI hPidB
        have e2 := ptr_add (b := (FB).slotPtr (6 + i)) ABI.accIsWritableOffset 2 rfl (by omega)
        refine hI.2.2.2.2.2.2.2.2.1.mp fun h0 => hwritable ?_
        have := hHdr ((FB).slotPtr (6 + i) + ABI.accIsWritableOffset) (by
          unfold inSpan; have : (88 : UInt64).toNat = 88 := rfl; dsimp only; omega)
        exact this.symm.trans h0
      have hwrAt : wrAt (FB) (6 + i) = true := by unfold wrAt; rw [dif_pos hjLt]; exact hWr
      have hi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hc
      have hAct := FirstRes.active hfindLegLoop_1 hc
      have vD := dataSpanValid (FB) hNd0' hSz0
      have vP := dataSpanValid (FB) hNdp' hSzp
      have pf : PFrame ((FB).dataPtr 0) ((FB).dataPtr (6 + i)) ((FB).dataPtr p) :=
        ⟨vD, vM, vP,
          (FB).lift_disj_data (i := ⟨0, by omega⟩) (j := ⟨6 + i, hjLt⟩) (by simp only [ne_eq, Fin.mk.injEq]; omega) hNd0' hNd hSz0 hSzM,
          (FB).lift_disj_data (i := ⟨0, by omega⟩) (j := ⟨p, hpl⟩) (by simp only [ne_eq, Fin.mk.injEq]; omega) hNd0' hNdp' hSz0 hSzp,
          (FB).lift_disj_data (i := ⟨6 + i, hjLt⟩) (j := ⟨p, hpl⟩) (by simp only [ne_eq, Fin.mk.injEq]; omega) hNd hNdp' hSzM hSzp⟩
      have hSp56 : StackRoom s₁ 56 := hRoom.mono (by
        have : 1 ≤ k - i := by omega
        omega)
      obtain ⟨rr, s₂, hSet, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨hD2, hM2, hP2, hAct2, hOth2, hMem2, hSt2, hSlot2⟩ :=
        settleAndRefreshLeg_pres pf hi8 curSlot hAct hSp56 hSet
      obtain ⟨u, s₃, hFree, hRec⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨hD3, hM3, hH3, hO3, hP3, hMem3, hSp3, hSl3⟩ := freeLegIfEmpty_pres pf hi8 hFree
      have hSt3 : StackStep s₁ s₃ 56 := by unfold StackStep at *; rw [hSp3]; exact hSt2
      have hHi2 : s₂.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSt2.2 hHi
      have mem12 : MemStackOr s₁ s₂ (TriWall ((FB).dataPtr 0) ((FB).dataPtr (6 + i)) ((FB).dataPtr p)) :=
        hMem2.to_memStackOr hHi
      have mem23 : MemStackOr s₂ s₃ (inSpan ((FB).dataPtr p) PflOff.size) := hMem3.to_memStackOr hHi2
      have hL3 : ∀ m ∈ [0, p, 6 + i], m ∈ Dbase ++ trailL (FB) p 6 (i + 1) := by
        intro m hm
        refine List.mem_append_right _ ((mem_trailL (FB)).mpr ?_)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨by omega, by omega, h ▸ hwrAt⟩)
      have hL3' : ∀ m ∈ Dbase ++ trailL (FB) p 6 i, m ∈ Dbase ++ trailL (FB) p 6 (i + 1) := fun m hm =>
        (List.mem_append.mp hm).elim (fun h => List.mem_append_left _ h)
          (fun h => List.mem_append_right _ (trailL_sub (FB) (by omega) m h))
      have hWall : ∀ x : Ptr, (TriWall ((FB).dataPtr 0) ((FB).dataPtr (6 + i)) ((FB).dataPtr p) x ∨
          inSpan ((FB).dataPtr p) PflOff.size x) → (FB).inDirtyDataSlots [0, p, 6 + i] x := by
        intro x hx
        rcases hx with (h | h | h) | h
        · exact span_sub_dirty (FB) hNd0' (by simp) hSz0 h
        · exact span_sub_dirty (FB) hNd (i := ⟨6 + i, hjLt⟩) (by simp) hSzM h
        · exact span_sub_dirty (FB) hNdp' (i := ⟨p, hpl⟩) (by simp) hSzp h
        · exact span_sub_dirty (FB) hNdp' (i := ⟨p, hpl⟩) (by simp) hSzp h
      have hMem13 : MemStackOr s₁ s₃ ((FB).inDirtyDataSlots [0, p, 6 + i]) :=
        (mem12.trans mem23).weaken (fun x hx => hx.elim (fun h => hWall x (Or.inl h)) (fun h => hWall x (Or.inr h)))
      have hPre' : MemStackOr (FB).sPre s₃ ((FB).inDirtyDataSlots (Dbase ++ trailL (FB) p 6 (i + 1))) :=
        (hPre.trans hMem13).weaken (fun x hx => hx.elim (inDirty_mono (FB) hL3') (inDirty_mono (FB) hL3))
      have hRoom' : StackRoom s₃ (56 * (k - (i + 1))) :=
        StackStep.room_after (need := 56 * (k - (i + 1))) (k := 56) (hRoom.mono (by omega)) hSt3
      obtain ⟨hS', hF', hD', hP', hMk'⟩ := ih (i + 1) nxt (rem - 1) (mask ||| 1 <<< slotIdx) r s₃ sEnd (by omega)
        (by omega) hRem' hcur' hRoom' hPre' hRec
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have := hS'.1; have := hS'.2; have := hSt3.1; have := hSt3.2
        unfold StackStep
        have e : 56 * (k - i) = 56 * (k - (i + 1)) + 56 := by omega
        rw [e]; omega
      · have hL : ∀ m ∈ [0, p, 6 + i], m ∈ trailL (FB) p (6 + i) (k - i) := by
          intro m hm
          refine (mem_trailL (FB)).mpr ?_
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hm with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨by omega, by omega, h ▸ hwrAt⟩)
        exact (hMem13.trans hF').weaken (fun x hx => hx.elim (inDirty_mono (FB) hL)
          (inDirty_mono (FB) (trailL_sub (FB) (by omega))))
      · have hDp : DexPres (Dex.read s₁ ((FB).dataPtr 0)) (Dex.read s₃ ((FB).dataPtr 0)) := by rw [hD3]; exact hD2
        exact hDp.trans hD'
      · exact (hP2.trans hP3).trans hP'
      · intro j hij hjk
        by_cases hji : j = i
        · subst hji
          refine ⟨⟨hjLt, hNd, mAcct, hmSome, hmIs⟩, ?_⟩
          have hMp : MktPres (Market.read s₁ ((FB).dataPtr (6 + j))) (Market.read s₃ ((FB).dataPtr (6 + j))) := by
            rw [hM3]; exact hM2
          have hmNot : (6 + j) ∉ trailL (FB) p (6 + (j + 1)) (k - (j + 1)) := by
            intro h
            rcases (mem_trailL (FB)).mp h with h | h | ⟨h1, h2, h3⟩ <;> omega
          have hUn : AccMemUnchanged s₃ sEnd ((FB).dataPtr (6 + j)) Market.size :=
            data_unchanged (FB) hF' (i := ⟨6 + j, hjLt⟩) hNd hmNot hSzM
          rw [Market.read_eq_of_mem_agree vM hUn]
          exact hMp
        · obtain ⟨⟨hj', ndj, mA, hmS2, hIs2⟩, hp⟩ := hMk' j (by omega) hjk
          refine ⟨⟨hj', ndj, mA, hmS2, hIs2⟩, ?_⟩
          have hSzJ : Market.size.toNat ≤ ((FB).acct ⟨6 + j, hj'⟩).data.size := by
            rw [slotAcct_eq hmS2, hIs2.2.1]; exact Nat.le_refl _
          have hjNot : (6 + j) ∉ [0, p, 6 + i] := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega
          have hUn : AccMemUnchanged s₁ s₃ ((FB).dataPtr (6 + j)) Market.size :=
            data_unchanged (FB) hMem13 (i := ⟨6 + j, hj'⟩) ndj hjNot hSzJ
          have vJ : SpanValid ((FB).dataPtr (6 + j)) Market.size := dataSpanValid (FB) ndj hSzJ
          have hp' : MktPres (Market.read s₃ ((FB).dataPtr (6 + j))) (Market.read sEnd ((FB).dataPtr (6 + j))) := hp
          rw [Market.read_eq_of_mem_agree vJ hUn] at hp'
          exact hp'
    · -- skip: no leg of this portfolio in the market
      have hRoom' : StackRoom s₁ (56 * (k - (i + 1))) := hRoom.mono (by omega)
      have hPre' : MemStackOr (FB).sPre s₁ ((FB).inDirtyDataSlots (Dbase ++ trailL (FB) p 6 (i + 1))) :=
        hPre.weaken fun x hx => inDirty_mono (FB) (fun m hm => (List.mem_append.mp hm).elim
          (fun h => List.mem_append_left _ h)
          (fun h => List.mem_append_right _ (trailL_sub (FB) (by omega) m h))) hx
      obtain ⟨hS', hF', hD', hP', hMk'⟩ := ih (i + 1) nxt (rem - 1) mask r s₁ sEnd (by omega) (by omega) hRem'
        hcur' hRoom' hPre' hOk
      refine ⟨⟨by have := hS'.1; omega, hS'.2⟩,
        hF'.weaken (fun x hx => inDirty_mono (FB) (trailL_sub (FB) (by omega)) hx), hD', hP', ?_⟩
      intro j hij hjk
      by_cases hji : j = i
      · subst hji
        refine ⟨⟨hjLt, hNd, mAcct, hmSome, hmIs⟩, ?_⟩
        have hmNot : (6 + j) ∉ trailL (FB) p (6 + (j + 1)) (k - (j + 1)) := by
          intro h
          rcases (mem_trailL (FB)).mp h with h | h | ⟨h1, h2, h3⟩ <;> omega
        have hUn : AccMemUnchanged s₁ sEnd ((FB).dataPtr (6 + j)) Market.size :=
          data_unchanged (FB) hF' (i := ⟨6 + j, hjLt⟩) hNd hmNot hSzM
        rw [Market.read_eq_of_mem_agree vM hUn]
        exact MktPres.refl _
      · exact hMk' j (by omega) hjk
end Loop

theorem nat_bit_ne_zero (x n : Nat) : ((x >>> n) &&& 1 ≠ 0) ↔ x.testBit n = true := by
  rw [Nat.and_one_is_mod]
  have : (x >>> n).testBit 0 = x.testBit n := by rw [Nat.testBit_shiftRight]; simp
  rw [← this, Nat.testBit_zero]
  simp only [decide_eq_true_eq]
  omega

theorem u64_bit_ne_zero (m i : UInt64) : ((m >>> i) &&& 1 ≠ 0) ↔ m.toNat.testBit (i.toNat % 64) = true := by
  rw [← nat_bit_ne_zero]
  have key : ((m >>> i) &&& 1).toNat = (m.toNat >>> (i.toNat % 64)) &&& 1 := by
    simp [UInt64.toNat_and, UInt64.toNat_shiftRight]
  constructor
  · intro h h0; apply h; apply UInt64.toNat_inj.mp; rw [key, h0]; rfl
  · intro h h0; apply h; rw [← key, h0]; rfl

theorem bit_or_shl (m i j : UInt64) (hi : i.toNat < 8) (hj : j.toNat < 8) :
    ((m ||| 1 <<< j) >>> i &&& 1 ≠ 0) → (m >>> i &&& 1 ≠ 0) ∨ i = j := by
  rw [u64_bit_ne_zero, u64_bit_ne_zero]
  intro h
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hjm : j.toNat % 64 = j.toNat := Nat.mod_eq_of_lt (by omega)
    have him : i.toNat % 64 = i.toNat := Nat.mod_eq_of_lt (by omega)
    have hlt : 2 ^ j.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [h1, Nat.one_shiftLeft, hjm, Nat.mod_eq_of_lt hlt, Nat.testBit_two_pow, him] at h
    simp only [decide_eq_true_eq] at h
    exact UInt64.toNat_inj.mp (by omega)

section Mask
/-- The mask requirement scan only reads: a successful run leaves the state unchanged. -/
theorem requireMaskedLegsLoop_pure (pflData tmid mask : UInt64) :
    ∀ (n : Nat) (idx : UInt64) (s s' : SvmState), idx.toNat ≤ 8 → 8 - idx.toNat = n →
      requireMaskedLegsLoop pflData tmid mask idx s = .ok () s' → s' = s := by
  have h8 : MAX_LEGS.toNat = 8 := rfl
  intro n
  induction n with
  | zero =>
    intro idx s s' hle hn h
    have hge : idx >= MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [requireMaskedLegsLoop, dite_eq_left hge] at h
    exact ((pure_ok_iff _ _ _ _).mp h).2
  | succ n ih =>
    intro idx s s' hle hn h
    have hlt : ¬ (idx >= MAX_LEGS) := fun hge => by have := UInt64.le_iff_toNat_le.mp hge; omega
    rw [requireMaskedLegsLoop, dite_eq_right hlt] at h
    have hlt' : idx.toNat < 8 :=
      Nat.lt_of_not_le (fun hh => hlt (UInt64.le_iff_toNat_le.mpr (by omega)))
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
    svm_symexec +split h
    all_goals exact ih (idx + 1) s s' (by omega) (by omega) h

/-- **Soundness of the mask requirement scan**: if it succeeds, every active, non-flat leg outside the traded
market has its slot bit set in `mask`. -/
theorem requireMaskedLegsLoop_sound (pfl tmid mask : UInt64) {s s' : SvmState}
    (h : requireMaskedLegsLoop pfl tmid mask 0 s = .ok () s') :
    ∀ i : UInt64, i.toNat < 8 → s.readU8 (legPtrAt pfl i + Leg.activeOff) ≠ 0 →
      s.readU8 (legPtrAt pfl i + Leg.sideOff) ≠ SIDE_FLAT →
      s.readU64 (legPtrAt pfl i + Leg.marketIdOff) ≠ tmid → (mask >>> i) &&& 1 ≠ 0 := by
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have key : ∀ (n : Nat) (idx : UInt64) (s s' : SvmState), idx.toNat ≤ 8 → 8 - idx.toNat = n →
      requireMaskedLegsLoop pfl tmid mask idx s = .ok () s' →
      ∀ i : UInt64, idx.toNat ≤ i.toNat → i.toNat < 8 → s.readU8 (legPtrAt pfl i + Leg.activeOff) ≠ 0 →
        s.readU8 (legPtrAt pfl i + Leg.sideOff) ≠ SIDE_FLAT →
        s.readU64 (legPtrAt pfl i + Leg.marketIdOff) ≠ tmid → (mask >>> i) &&& 1 ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro idx s s' hle hn h i hi1 hi2
      omega
    | succ n ih =>
      intro idx s s' hle hn h
      have hlt : ¬ (idx >= MAX_LEGS) := fun hge => by have := UInt64.le_iff_toNat_le.mp hge; omega
      rw [requireMaskedLegsLoop, dite_eq_right hlt] at h
      have hlt' : idx.toNat < 8 :=
        Nat.lt_of_not_le (fun hh => hlt (UInt64.le_iff_toNat_le.mpr (by omega)))
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := by
        rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
      svm_symexec +split h
      all_goals
        intro i hi1 hi2 ha hs hm
        by_cases hii : i = idx
        · subst hii
          first
            | exact hreq
            | exact absurd ha hc
            | exact absurd hs hc_1
            | exact absurd hm hc_2
        · exact ih (idx + 1) s s' (by omega) (by omega) h i (by
            have : i.toNat ≠ idx.toNat := fun e => hii (UInt64.toNat_inj.mp e)
            omega) hi2 ha hs hm
  intro i hi
  exact key 8 0 s s' (by decide) (by decide) h i (Nat.zero_le _) hi

end Mask

section Sound

/-- Guards and reads of one loop iteration at trailing account `cur`, up to the leg lookup and cursor step. -/
structure TrailHead (fData progId : UInt64) (cur : Ptr) (s : SvmState) (slotIdx : UInt64) (nxt : Ptr) : Prop where
  req : s.readU8 cur = ABI.nonDupMarker
  owned : accOwner s cur = readPubkey s progId
  ownedLen : s.readU64 (cur + ABI.accDataLenOffset) = Market.size
  ownedMag : s.readU32 (cur + ABI.accDataOffset) = MAGIC_MARKET
  find : findLegLoop fData (s.readU64 (AccountView.dataPtr cur + Market.marketIdOff)) 0 s = .ok slotIdx s
  cursor : AccountView.nextCursor cur s = .ok nxt s

/-- The extra guards of the found branch: writable, same DEX, live status, and the leg's stored market key is the account's key. -/
structure TrailFoundG (dKey fData : UInt64) (cur : Ptr) (s : SvmState) (slotIdx : UInt64) : Prop where
  lt : slotIdx < MAX_LEGS
  writable : s.readU8 (cur + ABI.accIsWritableOffset) ≠ 0
  dex : readPubkey s (AccountView.dataPtr cur + Market.dexOff) = readPubkey s dKey
  status : s.readU8 (AccountView.dataPtr cur + Market.statusOff) = STATUS_ACTIVE ∨
    s.readU8 (AccountView.dataPtr cur + Market.statusOff) = STATUS_WINDDOWN
  legKey : readPubkey s (legPtrAt fData slotIdx + Leg.marketOff) = readPubkey s (AccountView.keyPtr cur)

/-- One whole iteration of the loop, from the state `s` at account `cur` to the state `s3` at `nxt`. -/
inductive TrailStep (dData dKey fData progId curSlot : UInt64) :
    Ptr → SvmState → Ptr → UInt64 → UInt64 → SvmState → Prop
  | skip {cur s nxt m slotIdx} (hd : TrailHead fData progId cur s slotIdx nxt) (hnot : ¬ slotIdx < MAX_LEGS) :
      TrailStep dData dKey fData progId curSlot cur s nxt m m s
  | found {cur s nxt m slotIdx rr s2 s3} (hd : TrailHead fData progId cur s slotIdx nxt)
      (g : TrailFoundG dKey fData cur s slotIdx)
      (hset : settleAndRefreshLeg dData (AccountView.dataPtr cur) fData slotIdx curSlot false s = .ok rr s2)
      (hfree : freeLegIfEmpty fData slotIdx s2 = .ok () s3) :
      TrailStep dData dKey fData progId curSlot cur s nxt m (m ||| 1 <<< slotIdx) s3

/-- The loop run from `(cur, rem, m, s)` to `(r, sEnd)` reaches, through whole iterations, the iteration at
account `acc` in state `sIter`, which found leg `i` (`findLegLoop` returned `i`), passed the market guards,
ran `settleAndRefreshLeg dData (dataPtr acc) fData i curSlot false` and then `freeLegIfEmpty`; the rest of the
run from there ends at `(r, sEnd)`. -/
inductive TrailHit (dData dKey fData progId curSlot i r : UInt64) (sEnd : SvmState) :
    Ptr → UInt64 → UInt64 → SvmState → Ptr → SvmState → Prop
  | here {cur rem m s nxt rr s2 s3} (hrem : rem > 0) (hd : TrailHead fData progId cur s i nxt)
      (g : TrailFoundG dKey fData cur s i)
      (hset : settleAndRefreshLeg dData (AccountView.dataPtr cur) fData i curSlot false s = .ok rr s2)
      (hfree : freeLegIfEmpty fData i s2 = .ok () s3)
      (htail : refreshTrailMaskLoop dData dKey fData progId curSlot nxt (rem - 1) (m ||| 1 <<< i) s3 = .ok r sEnd) :
      TrailHit dData dKey fData progId curSlot i r sEnd cur rem m s cur s
  | later {cur rem m s nxt m' s3 acc sIter} (hrem : rem > 0)
      (st : TrailStep dData dKey fData progId curSlot cur s nxt m m' s3)
      (rest : TrailHit dData dKey fData progId curSlot i r sEnd nxt (rem - 1) m' s3 acc sIter) :
      TrailHit dData dKey fData progId curSlot i r sEnd cur rem m s acc sIter

/-- **Soundness of the mask bits**: every bit `i` set in the loop's result mask (starting from a mask without it)
comes from an iteration of this very run that refreshed leg `i` from the trailing account reached at `acc`. -/
theorem refreshTrailMaskLoop_bits_sound (dData dKey fData progId curSlot : UInt64) :
    ∀ (n : Nat) (cur : Ptr) (rem mask r : UInt64) (s sEnd : SvmState), rem.toNat = n →
      refreshTrailMaskLoop dData dKey fData progId curSlot cur rem mask s = .ok r sEnd →
      ∀ i : UInt64, i.toNat < 8 → (r >>> i) &&& 1 ≠ 0 → (mask >>> i) &&& 1 = 0 →
        ∃ acc sIter, TrailHit dData dKey fData progId curSlot i r sEnd cur rem mask s acc sIter := by
  intro n
  induction n with
  | zero =>
    intro cur rem mask r s sEnd hn hOk i hi hr hm
    have hrem0 : ¬ rem > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; change ¬ 0 < rem.toNat; omega
    rw [refreshTrailMaskLoop, dite_eq_right hrem0] at hOk
    obtain ⟨hrm, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    subst hrm
    exact absurd hm hr
  | succ n ih =>
    intro cur rem mask r s sEnd hn hOk i hi hr hm
    have hrem0 : rem > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; change 0 < rem.toNat; omega
    have hRem' : (rem - 1).toNat = n := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
    rw [refreshTrailMaskLoop, dite_eq_left hrem0] at hOk
    svm_symexec +split hOk using [@checkOwnedMagic, @checkMagic, findLegLoop_spec]
    · subst hs₁
      obtain ⟨rr, s₂, hSet, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨u, s₃, hFree, hRec⟩ := (bind_ok_iff ..).mp hOk
      have hd : TrailHead fData progId cur s₁ slotIdx nxt :=
        ⟨hreq, howned, howned_1, howned_2, hfindLegLoop, hcursor⟩
      have g : TrailFoundG dKey fData cur s₁ slotIdx := ⟨hc, hwritable, hkey, hreq_1, hkey_1⟩
      by_cases hji : slotIdx = i
      · subst hji
        exact ⟨cur, s₁, TrailHit.here hrem0 hd g hSet hFree hRec⟩
      · have hsl : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hc
        have hm' : ((mask ||| 1 <<< slotIdx) >>> i) &&& 1 = 0 := by
          by_cases hz : ((mask ||| 1 <<< slotIdx) >>> i) &&& 1 = 0
          · exact hz
          · rcases bit_or_shl mask i slotIdx hi hsl hz with h | h
            · exact absurd hm h
            · exact absurd h.symm hji
        obtain ⟨acc, sIter, hit⟩ := ih nxt (rem - 1) _ r s₃ sEnd hRem' hRec i hi hr hm'
        exact ⟨acc, sIter, TrailHit.later hrem0 (TrailStep.found hd g hSet hFree) hit⟩
    · subst hs₁
      have hd : TrailHead fData progId cur s₁ slotIdx nxt :=
        ⟨hreq, howned, howned_1, howned_2, hfindLegLoop, hcursor⟩
      obtain ⟨acc, sIter, hit⟩ := ih nxt (rem - 1) mask r s₁ sEnd hRem' hOk i hi hr hm
      exact ⟨acc, sIter, TrailHit.later hrem0 (TrailStep.skip hd hc) hit⟩

end Sound

section Tail
/-- The argument block and trade core call of Op 28 are a `TradeStep` on the four accounts. -/
theorem tradeTail_spec {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    {key qty px : UInt64} {mode : UInt8}
    (hlo : 3456 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
        let args ← stackAlloc 40
        storeU64 args 0 key
        storeU64 args 8 mode.toUInt64
        storeU8 args 9 1
        storeU64 args 16 qty
        storeU64 args 24 px
        storeU64 args 32 0
        if (mode == 4) = true then tradeNettedCore d m pL pS args else tradeCore d m pL pS args : SolanaM Unit) s
      = .ok () s') :
    ∃ k, TradeStep d m pL pS s s' k := by
  svm_symexec +split h using [tradeCore_trule, tradeNetted_trule]
  all_goals
    have before := TradeStep.ofStack (s := s) qf hHi
      (show SymExec.MemBelowSpOr s _ _ by svm_frame_close) hstack hframe.slotEq
    exact ⟨_, before.trans (n := 3368) (by assumption)⟩
end Tail

section Totals
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Every data slot an Op 28 run may write: DEX, traded market, both portfolios, writable trailing markets. -/
def dirtyAll (b : TxSlotBundle c metas signers ix progId metas.length) (K : Nat) : List Nat :=
  0 :: 1 :: 2 :: 4 :: (List.range' 6 K).filter (wrAt b)

theorem mem_dirtyAll (b : TxSlotBundle c metas signers ix progId metas.length) {K m : Nat} :
    m ∈ dirtyAll b K ↔ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨ (6 ≤ m ∧ m < 6 + K ∧ wrAt b m = true) := by
  simp only [dirtyAll, List.mem_cons, List.mem_filter, List.mem_range'_1]
  constructor
  · rintro (h | h | h | h | ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩)))
  · rintro (h | h | h | h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨h1, h2⟩, h3⟩)))

/-- The market slots whose data an Op 28 run may write: the traded market and writable trailing markets. -/
def mktList (b : TxSlotBundle c metas signers ix progId metas.length) (K : Nat) : List (Fin metas.length) :=
  (List.finRange metas.length).filter (fun i => decide (i.val = 1 ∨ (6 ≤ i.val ∧ i.val < 6 + K ∧ wrAt b i.val = true)))

theorem mem_mktList (b : TxSlotBundle c metas signers ix progId metas.length) {K : Nat} {i : Fin metas.length} :
    i ∈ mktList b K ↔ i.val = 1 ∨ (6 ≤ i.val ∧ i.val < 6 + K ∧ wrAt b i.val = true) := by
  simp only [mktList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

theorem wrAt_writable (b : TxSlotBundle c metas signers ix progId metas.length) {m : Nat} (hm : m < metas.length)
    (h : wrAt b m = true) : metaIsWritable metas (b.key ⟨m, hm⟩) = true := by
  unfold wrAt at h; rw [dif_pos hm] at h; exact h

end Totals

/-- The part of `handleTradeFresh` after the prefix checks, over generic account pointers. -/
def freshTail (dData dKey mData fLData fSData progId mKey : UInt64) (mode : UInt8) (qty px : UInt64)
    (trailStart : Ptr) (trailCnt : UInt64) : SolanaM Unit := do
  let curSlot ← Percolator.Core.Kernels.getClockSlot
  let maskL ← refreshTrailMaskLoop dData dKey fLData progId curSlot trailStart trailCnt 0
  let maskS ← refreshTrailMaskLoop dData dKey fSData progId curSlot trailStart trailCnt 0
  let tmid ← Market.get_marketId mData
  requireMaskedLegsLoop fLData tmid maskL 0
  requireMaskedLegsLoop fSData tmid maskS 0
  let args ← stackAlloc 40
  storeU64 args 0 mKey
  storeU64 args 8 mode.toUInt64
  storeU8 args 9 1
  storeU64 args 16 qty
  storeU64 args 24 px
  storeU64 args 32 0
  if (mode == 4) = true then tradeNettedCore dData mData fLData fSData args
    else tradeCore dData mData fLData fSData args

theorem zero_bit (i : UInt64) : ((0 : UInt64) >>> i) &&& 1 = 0 := by
  by_cases h : ((0 : UInt64) >>> i) &&& 1 = 0
  · exact h
  · exfalso
    have h' : ((0 : UInt64) >>> i) &&& 1 ≠ 0 := h
    rw [u64_bit_ne_zero] at h'
    simp at h'

/-- **Core-level every-other-leg theorem.** In a successful `freshTail`, every leg of the long (short) portfolio
that is active, non-flat and not in the traded market, at the state where the mask requirements run, was refreshed
by `settleAndRefreshLeg` from the trailing market account whose key is its stored market key, in the first (second)
refresh loop of this very run. -/
theorem freshTail_every_other_leg_refreshed (dData dKey mData fLData fSData progId mKey : UInt64) (mode : UInt8)
    (qty px : UInt64) (trailStart : Ptr) (trailCnt : UInt64) {s sPost : SvmState}
    (hRun : freshTail dData dKey mData fLData fSData progId mKey mode qty px trailStart trailCnt s = .ok () sPost) :
    ∃ (curSlot : UInt64) (sC sL sS : SvmState) (maskL maskS : UInt64),
      refreshTrailMaskLoop dData dKey fLData progId curSlot trailStart trailCnt 0 sC = .ok maskL sL ∧
      refreshTrailMaskLoop dData dKey fSData progId curSlot trailStart trailCnt 0 sL = .ok maskS sS ∧
      (∀ i : UInt64, i.toNat < 8 → sS.readU8 (legPtrAt fLData i + Leg.activeOff) ≠ 0 →
        sS.readU8 (legPtrAt fLData i + Leg.sideOff) ≠ SIDE_FLAT →
        sS.readU64 (legPtrAt fLData i + Leg.marketIdOff) ≠ sS.readU64 (mData + Market.marketIdOff) →
        ∃ acc sIter, TrailHit dData dKey fLData progId curSlot i maskL sL trailStart trailCnt 0 sC acc sIter) ∧
      (∀ i : UInt64, i.toNat < 8 → sS.readU8 (legPtrAt fSData i + Leg.activeOff) ≠ 0 →
        sS.readU8 (legPtrAt fSData i + Leg.sideOff) ≠ SIDE_FLAT →
        sS.readU64 (legPtrAt fSData i + Leg.marketIdOff) ≠ sS.readU64 (mData + Market.marketIdOff) →
        ∃ acc sIter, TrailHit dData dKey fSData progId curSlot i maskS sS trailStart trailCnt 0 sL acc sIter) := by
  unfold freshTail at hRun
  obtain ⟨curSlot, sC, hClk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨maskL, sL, hL1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨maskS, sS, hL2, hRun⟩ := (bind_ok_iff ..).mp hRun
  svm_symexec hRun 1
  obtain ⟨u1, s5, hRq1, hRun⟩ := (bind_ok_iff ..).mp hRun
  have e1 := requireMaskedLegsLoop_pure _ _ _ 8 0 sS s5 (by decide) (by decide) hRq1
  rw [e1] at hRun
  obtain ⟨u2, s6, hRq2, hRun⟩ := (bind_ok_iff ..).mp hRun
  refine ⟨curSlot, sC, sL, sS, maskL, maskS, hL1, hL2, ?_, ?_⟩
  · intro i hi ha hs hm
    have hbit := requireMaskedLegsLoop_sound _ _ _ hRq1 i hi ha hs hm
    exact refreshTrailMaskLoop_bits_sound dData dKey fLData progId curSlot _ trailStart trailCnt 0 maskL sC sL rfl hL1
      i hi hbit (zero_bit i)
  · intro i hi ha hs hm
    have hbit := requireMaskedLegsLoop_sound _ _ _ hRq2 i hi ha hs hm
    exact refreshTrailMaskLoop_bits_sound dData dKey fSData progId curSlot _ trailStart trailCnt 0 maskS sL sS rfl hL2
      i hi hbit (zero_bit i)

theorem stackRoom_init (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (hCpi : VerifyCpiHandler) {k : Nat} (hk : k ≤ 65536) :
    StackRoom (serializeTxWithCpi c metas signers ix pid hCpi) k :=
  ⟨Nat.le_trans hk (by decide : 65536 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩

section Main
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  (hB : AgaveTxBounds c metas signers ix) (w : TypedWorld)
local notation "FB" => fullBundle hB w.progId
include hB

theorem tradeFresh_core (hCpi : VerifyCpiHandler) {sPost : SvmState} (hInv : w.Inv c)
    (hLen6 : 6 ≤ metas.length)
    (dex : Owned (FB) ⟨0, by omega⟩ Dex.size MAGIC_DEX) (market : Owned (FB) ⟨1, by omega⟩ Market.size MAGIC_MARKET)
    (left : Owned (FB) ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned (FB) ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    {trailStart : Ptr} {trailCnt : UInt64} {mode : UInt8} {qty px : UInt64}
    (hTc : trailCnt.toNat = metas.length - 6) (hTs : 6 < metas.length → trailStart = (FB).slotPtr 6)
    (hRun : freshTail ((FB).dataPtr 0) (AccountView.keyPtr ((FB).slotPtr 0)) ((FB).dataPtr 1) ((FB).dataPtr 2)
      ((FB).dataPtr 4) (FB).progIdPtr (AccountView.keyPtr ((FB).slotPtr 1)) mode qty px trailStart trailCnt
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    StepFacts w (.live .tradeFresh) c (commitTx c metas signers sPost) := by
  have hk255 : metas.length ≤ 255 := hB.1
  unfold freshTail at hRun
  obtain ⟨curSlot, sC, hClk, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hR0 := stackRoom_init c metas signers ix w.progId hCpi (k := 56 * 255 * 2 + 4096) (by omega)
  obtain ⟨-, hStep⟩ := getClockSlot_stepB (hR0.mono (by omega)) hClk
  obtain ⟨maskL, sL, hL1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨maskS, sS, hL2, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hNd0 := dex.nd
  have hNd2 := left.nd
  have hNd4 := right.nd
  have hNd1 := market.nd
  have hSz0 := dex.fits
  have hSz1 := market.fits
  have hSz2 := left.fits
  have hSz4 := right.fits
  have hMem0 : MemStackOr (FB).sPre sC (fun _ => False) := hStep.2.1.to_memStackOr hR0.2
  have hRoomC : StackRoom sC (56 * (metas.length - 6) + 56 * (metas.length - 6) + 4000) :=
    StackStep.room_after (need := 56 * (metas.length - 6) + 56 * (metas.length - 6) + 4000) (k := 40)
      (hR0.mono (by omega)) hStep.1
  have hPre0 : MemStackOr (FB).sPre sC ((FB).inDirtyDataSlots ([] ++ trailL (FB) 2 6 0)) :=
    hMem0.weaken (fun _ h => h.elim)
  obtain ⟨hS1, hF1, hD1, hP1, hMk1⟩ := refreshTrailLoop_spec hB w.progId (curSlot := curSlot) (p := 2)
    (k := metas.length - 6) (Or.inl rfl) (by omega) (by omega) hNd0 hNd2 hSz0 hSz2 [] (Or.inl rfl)
    (metas.length - 6) 0 trailStart trailCnt 0 maskL sC sL (by omega) (Nat.zero_le _) (by omega)
    (fun hlt => hTs (by omega)) (hRoomC.mono (by omega)) hPre0 hL1
  have hRoomL : StackRoom sL (56 * (metas.length - 6) + 4000) :=
    StackStep.room_after (need := 56 * (metas.length - 6) + 4000) (k := 56 * (metas.length - 6 - 0))
      (hRoomC.mono (by omega)) hS1
  have hPre1 : MemStackOr (FB).sPre sL ((FB).inDirtyDataSlots (trailL (FB) 2 (6 + 0) (metas.length - 6 - 0) ++
      trailL (FB) 4 6 0)) :=
    (hMem0.trans hF1).weaken (fun x hx => hx.elim (fun h => h.elim) (inDirty_mono (FB)
      (fun m hm => List.mem_append_left _ hm)))
  obtain ⟨hS2, hF2, hD2, hP2, hMk2⟩ := refreshTrailLoop_spec hB w.progId (curSlot := curSlot) (p := 4)
    (k := metas.length - 6) (Or.inr rfl) (by omega) (by omega) hNd0 hNd4 hSz0 hSz4
    (trailL (FB) 2 (6 + 0) (metas.length - 6 - 0))
    (Or.inr (fun j hj => (hMk1 j (Nat.zero_le _) hj).1))
    (metas.length - 6) 0 trailStart trailCnt 0 maskS sL sS (by omega) (Nat.zero_le _) (by omega)
    (fun hlt => hTs (by omega)) (hRoomL.mono (by omega)) hPre1 hL2
  have hRoomS : StackRoom sS 4000 :=
    StackStep.room_after (need := 4000) (k := 56 * (metas.length - 6 - 0)) (hRoomL.mono (by omega)) hS2
  svm_symexec hRun 1
  obtain ⟨u1, s5, hRq1, hRun⟩ := (bind_ok_iff ..).mp hRun
  have e1 := requireMaskedLegsLoop_pure _ _ _ 8 0 sS s5 (by decide) (by decide) hRq1
  rw [e1] at hRun
  obtain ⟨u2, s6, hRq2, hRun⟩ := (bind_ok_iff ..).mp hRun
  have e2 := requireMaskedLegsLoop_pure _ _ _ 8 0 sS s6 (by decide) (by decide) hRq2
  rw [e2] at hRun
  have qf := dataSlots_frame dex market left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨kT, body⟩ := tradeTail_spec qf (by have := hRoomS.1; omega) hRoomS.2 hRun
  have hWallT := dataSlots_wall dex market left right
  -- memory frame of the whole run
  have hMemS : MemStackOr (FB).sPre sS ((FB).inDirtyDataSlots (trailL (FB) 2 (6 + 0) (metas.length - 6 - 0) ++
      trailL (FB) 4 (6 + 0) (metas.length - 6 - 0))) :=
    ((hMem0.trans hF1).trans hF2).weaken (fun x hx => hx.elim (fun h => h.elim (fun h => h.elim)
      (inDirty_mono (FB) (fun m hm => List.mem_append_left _ hm)))
      (inDirty_mono (FB) (fun m hm => List.mem_append_right _ hm)) |> fun h => h)
  have hMemT : MemStackOr sS sPost ((FB).inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr hRoomS.2).weaken (fun _ h => hWallT _ h)
  have hSubD : ∀ m ∈ trailL (FB) 2 (6 + 0) (metas.length - 6 - 0) ++ trailL (FB) 4 (6 + 0) (metas.length - 6 - 0),
      m ∈ dirtyAll (FB) (metas.length - 6) := by
    intro m hm
    rw [mem_dirtyAll]
    rcases List.mem_append.mp hm with h | h <;> rcases (mem_trailL (FB)).mp h with h | h | ⟨h1, h2, h3⟩
    all_goals first
      | omega
      | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h3⟩)))
  have hTot : MemStackOr (FB).sPre sPost ((FB).inDirtyDataSlots (dirtyAll (FB) (metas.length - 6))) :=
    (hMemS.trans hMemT).weaken (fun x hx => hx.elim (inDirty_mono (FB) hSubD)
      (inDirty_mono (FB) (fun m hm => by
        rw [mem_dirtyAll]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm; omega)))
  have vD := dex.valid
  have vP2 := left.valid
  have vP4 := right.valid
  have hUnD : AccMemUnchanged (FB).sPre sC ((FB).dataPtr 0) Dex.size := hMem0.accMemUnchanged vD (fun x _ h => h)
  have hDpre : Dex.read sC ((FB).dataPtr 0) = Dex.read (FB).sPre ((FB).dataPtr 0) :=
    Dex.read_eq_of_mem_agree vD hUnD
  have hDfull : DexPres (Dex.read (FB).sPre ((FB).dataPtr 0)) (Dex.read sPost ((FB).dataPtr 0)) := by
    rw [← hDpre]; exact (hD1.trans hD2).trans body.effect.dex
  have hNot2in4 : 2 ∉ trailL (FB) 4 (6 + 0) (metas.length - 6 - 0) := by
    intro h; rcases (mem_trailL (FB)).mp h with h | h | ⟨h1, h2, h3⟩ <;> omega
  have hNot4in2 : 4 ∉ trailL (FB) 2 (6 + 0) (metas.length - 6 - 0) := by
    intro h; rcases (mem_trailL (FB)).mp h with h | h | ⟨h1, h2, h3⟩ <;> omega
  have hP1full : PflPres (FB).sPre sPost ((FB).dataPtr 2) := by
    have hUn0 : AccMemUnchanged (FB).sPre sC ((FB).dataPtr 2) PflOff.size := hMem0.accMemUnchanged vP2 (fun x _ h => h)
    obtain ⟨a0, b0⟩ := TypedKernelInvPfl.portfolioReads vP2 hUn0
    have hUn2 : AccMemUnchanged sL sS ((FB).dataPtr 2) PflOff.size :=
      data_unchanged (FB) hF2 (i := ⟨2, by omega⟩) hNd2 hNot2in4 hSz2
    obtain ⟨a2, b2⟩ := TypedKernelInvPfl.portfolioReads vP2 hUn2
    exact (((PflPres.of_reads a0 b0).trans hP1).trans (PflPres.of_reads a2 b2)).trans body.effect.pl
  have hP2full : PflPres (FB).sPre sPost ((FB).dataPtr 4) := by
    have hUn0 : AccMemUnchanged (FB).sPre sC ((FB).dataPtr 4) PflOff.size := hMem0.accMemUnchanged vP4 (fun x _ h => h)
    obtain ⟨a0, b0⟩ := TypedKernelInvPfl.portfolioReads vP4 hUn0
    have hUn1 : AccMemUnchanged sC sL ((FB).dataPtr 4) PflOff.size :=
      data_unchanged (FB) hF1 (i := ⟨4, by omega⟩) hNd4 hNot4in2 hSz4
    obtain ⟨a1, b1⟩ := TypedKernelInvPfl.portfolioReads vP4 hUn1
    exact (((PflPres.of_reads a0 b0).trans (PflPres.of_reads a1 b1)).trans hP2).trans body.effect.ps
  have hMktSpec : ∀ im ∈ mktList (FB) (metas.length - 6), Owned (FB) im Market.size MAGIC_MARKET ∧
      MktPres (Market.read (FB).sPre ((FB).dataPtr im.val)) (Market.read sPost ((FB).dataPtr im.val)) := by
    intro im him
    rw [mem_mktList] at him
    obtain ⟨i, hi⟩ := im
    rcases him with h1 | ⟨h6, hlt, hwr⟩
    · have h1' : i = 1 := h1
      subst h1'
      refine ⟨market, ?_⟩
      have hUn : AccMemUnchanged (FB).sPre sS ((FB).dataPtr 1) Market.size :=
        data_unchanged (FB) hMemS (i := ⟨1, by omega⟩) hNd1 (by
          intro h
          rcases List.mem_append.mp h with h | h <;>
            rcases (mem_trailL (FB)).mp h with h | h | ⟨h1, h2, h3⟩ <;> omega) hSz1
      have e := Market.read_eq_of_mem_agree market.valid hUn
      change MktPres (Market.read (FB).sPre ((FB).dataPtr 1)) (Market.read sPost ((FB).dataPtr 1))
      rw [← e]
      exact body.effect.mkt
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h6
      obtain ⟨⟨hj, nd, mA, hmS, hIs⟩, hp1⟩ := hMk1 j (Nat.zero_le _) (by omega)
      obtain ⟨_, hp2⟩ := hMk2 j (Nat.zero_le _) (by omega)
      have hSzJ : Market.size.toNat ≤ ((FB).acct ⟨6 + j, hi⟩).data.size := by
        rw [slotAcct_eq hmS, hIs.2.1]; exact Nat.le_refl _
      have vJ : SpanValid ((FB).dataPtr (6 + j)) Market.size := dataSpanValid (FB) nd hSzJ
      have hUn0 : AccMemUnchanged (FB).sPre sC ((FB).dataPtr (6 + j)) Market.size :=
        hMem0.accMemUnchanged vJ (fun x _ h => h)
      have e0 := Market.read_eq_of_mem_agree vJ hUn0
      have hUnT : AccMemUnchanged sS sPost ((FB).dataPtr (6 + j)) Market.size :=
        data_unchanged (FB) hMemT (i := ⟨6 + j, hi⟩) nd (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega) hSzJ
      have eT := Market.read_eq_of_mem_agree vJ hUnT
      refine ⟨?_, ?_⟩
      · obtain rfl := slotAcct_eq hmS
        exact ⟨nd, wrAt_writable (FB) hi hwr, hmS, hIs⟩
      · change MktPres (Market.read (FB).sPre ((FB).dataPtr (6 + j))) (Market.read sPost ((FB).dataPtr (6 + j)))
        rw [← e0, eT]
        exact hp1.trans hp2
  have hData : ∀ i : Fin metas.length, i.val ∈ dirtyAll (FB) (metas.length - 6) →
      i = ⟨0, by omega⟩ ∨ i = ⟨2, by omega⟩ ∨ i = ⟨4, by omega⟩ ∨ i ∈ mktList (FB) (metas.length - 6) := by
    intro i hi
    rw [mem_dirtyAll] at hi
    rcases hi with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inr (Or.inr ((mem_mktList (FB)).mpr (Or.inl h))))
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr ((mem_mktList (FB)).mpr (Or.inr h))))
  have key := commitTx_tradeOps_stepFacts (FB) (sPost := sPost) (w := w)
    (iDex := ⟨0, by omega⟩) (iPfl1 := ⟨2, by omega⟩) (iPfl2 := ⟨4, by omega⟩)
    (mktSlots := mktList (FB) (metas.length - 6)) (cpi := []) (dirty := dirtyAll (FB) (metas.length - 6))
    dex left right hDfull hP1full hP2full hMktSpec (hTot.weaken (fun x hx => Or.inr hx)) hData
    (fun i hi => absurd hi (by simp)) hInv
  obtain ⟨a1, a2, a3, a4⟩ := key
  exact ⟨a1, a2, a3, fun _ => a4 rfl⟩
end Main

section Handler
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
local notation "FB" => fullBundle hB progId
include hB

/-- **Op 28 every-other-leg theorem.** On success of `handleTradeFresh`, for each of the two portfolios every leg
that is active, non-flat and outside the traded market (read at the state where the mask requirements run) was
refreshed in this instruction by `settleAndRefreshLeg` from the trailing market account whose key is the leg's
stored market key, in that portfolio's own refresh loop; the trailing list is the transaction's accounts from
slot 6. -/
theorem handleTradeFresh_every_other_leg_refreshed (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hRun : handleTradeFresh ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (trailStart : Ptr) (trailCnt : UInt64) (curSlot : UInt64) (sC sL sS : SvmState) (maskL maskS : UInt64),
      (6 < metas.length → trailStart = (FB).slotPtr 6 ∧ trailCnt.toNat = metas.length - 6) ∧
      (metas.length = 6 → trailCnt = 0) ∧
      refreshTrailMaskLoop ((FB).dataPtr 0) (AccountView.keyPtr ((FB).slotPtr 0)) ((FB).dataPtr 2) (FB).progIdPtr
        curSlot trailStart trailCnt 0 sC = .ok maskL sL ∧
      refreshTrailMaskLoop ((FB).dataPtr 0) (AccountView.keyPtr ((FB).slotPtr 0)) ((FB).dataPtr 4) (FB).progIdPtr
        curSlot trailStart trailCnt 0 sL = .ok maskS sS ∧
      (∀ i : UInt64, i.toNat < 8 → sS.readU8 (legPtrAt ((FB).dataPtr 2) i + Leg.activeOff) ≠ 0 →
        sS.readU8 (legPtrAt ((FB).dataPtr 2) i + Leg.sideOff) ≠ SIDE_FLAT →
        sS.readU64 (legPtrAt ((FB).dataPtr 2) i + Leg.marketIdOff) ≠
          sS.readU64 ((FB).dataPtr 1 + Market.marketIdOff) →
        ∃ acc sIter, TrailHit ((FB).dataPtr 0) (AccountView.keyPtr ((FB).slotPtr 0)) ((FB).dataPtr 2)
          (FB).progIdPtr curSlot i maskL sL trailStart trailCnt 0 sC acc sIter) ∧
      (∀ i : UInt64, i.toNat < 8 → sS.readU8 (legPtrAt ((FB).dataPtr 4) i + Leg.activeOff) ≠ 0 →
        sS.readU8 (legPtrAt ((FB).dataPtr 4) i + Leg.sideOff) ≠ SIDE_FLAT →
        sS.readU64 (legPtrAt ((FB).dataPtr 4) i + Leg.marketIdOff) ≠
          sS.readU64 ((FB).dataPtr 1 + Market.marketIdOff) →
        ∃ acc sIter, TrailHit ((FB).dataPtr 0) (AccountView.keyPtr ((FB).slotPtr 0)) ((FB).dataPtr 4)
          (FB).progIdPtr curSlot i maskS sS trailStart trailCnt 0 sL acc sIter) := by
  let b := fullBundle hB progId
  suffices H : ∃ (ts : Ptr) (tc : UInt64) (mode : UInt8) (qty px : UInt64),
      (6 < metas.length → ts = (FB).slotPtr 6 ∧ tc.toNat = metas.length - 6) ∧ (metas.length = 6 → tc = 0) ∧
      freshTail ((FB).dataPtr 0) (AccountView.keyPtr ((FB).slotPtr 0)) ((FB).dataPtr 1) ((FB).dataPtr 2)
        ((FB).dataPtr 4) (FB).progIdPtr (AccountView.keyPtr ((FB).slotPtr 1)) mode qty px ts tc
        (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost by
    obtain ⟨ts, tc, mode, qty, px, hts, hz, hF⟩ := H
    obtain ⟨curSlot, sC, sL, sS, mL, mS, h1, h2, h3, h4⟩ := freshTail_every_other_leg_refreshed _ _ _ _ _ _ _ _ _ _ _ _ hF
    exact ⟨ts, tc, curSlot, sC, sL, sS, mL, mS, hts, hz, h1, h2, h3, h4⟩
  change handleTradeFresh ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTradeFresh at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  obtain ⟨execPrice, hRun⟩ := pure_ite_bind hRun
  svm_symexec hRun 3
  have hNA : (b.sPreCpi hCpi).readU64 ACC_MEM_LO = UInt64.ofNat metas.length := by
    have := (b.validInputWithCpi hCpi).numAccsEq
    rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at this
    exact this
  rw [hNA] at hRun
  have hv := b.validInputWithCpi hCpi
  have hSpLen : b.specs.length = metas.length := txAccSpecs_length c metas signers
  have hLen255 : metas.length ≤ 255 := hB.1
  have hOfNat : (UInt64.ofNat metas.length).toNat = metas.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  by_cases hgt : 6 < metas.length
  · have hc1 : UInt64.ofNat metas.length > 6 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hOfNat]; change 6 < metas.length; exact hgt
    have h6 : (6 : UInt64).toNat = 6 := rfl
    have hsub : (UInt64.ofNat metas.length - 6).toNat = metas.length - 6 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hOfNat, h6]
    have hc2 : UInt64.ofNat metas.length - 6 > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hsub]; change 0 < metas.length - 6; omega
    rw [if_pos hc1, if_pos hc2] at hRun
    obtain ⟨osr, sA, hC1, hRun⟩ := (bind_ok_iff ..).mp hRun
    rw [hv.nextCursor_at (k := 4) (by omega)] at hC1
    cases hC1
    obtain ⟨ts, sB, hC2, hRun⟩ := (bind_ok_iff ..).mp hRun
    rw [hv.nextCursor_at (k := 5) (by omega)] at hC2
    cases hC2
    exact ⟨accPtr ACC_MEM_LO b.specs (5 + 1), UInt64.ofNat metas.length - 6, _, _, _,
      fun _ => ⟨rfl, hsub⟩, fun h => absurd h (by omega), hRun⟩
  · have hlen6 : metas.length = 6 := by omega
    have hc1 : ¬ (UInt64.ofNat metas.length > 6) := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hOfNat]; intro h; change 6 < metas.length at h; omega
    rw [if_neg hc1] at hRun
    rw [if_neg (by decide)] at hRun
    obtain ⟨ts, sB, hC2, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hC2
    exact ⟨0, 0, _, _, _, fun h => absurd h (by omega), fun _ => rfl, hRun⟩
end Handler

theorem handleTradeFresh_pres (w : TypedWorld) : HandlerPres w .tradeFresh := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun _
  let b := fullBundle hB w.progId
  change handleTradeFresh ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTradeFresh at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  obtain ⟨execPrice, hRun⟩ := pure_ite_bind hRun
  svm_symexec hRun 3
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPreCpi hCpi)
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ hreq) (by decide) hrequireWritable howned howned_1 howned_2
  have market : Owned b ⟨1, by omega⟩ Market.size MAGIC_MARKET :=
    .of_checks (canonical ⟨1, by omega⟩ hreq_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have left : Owned b ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨2, by omega⟩ hreq_2) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have right : Owned b ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨4, by omega⟩ hreq_4) (by decide) hrequireWritable_3 howned_5 howned_1_3 howned_2_3
  have hNA : (b.sPreCpi hCpi).readU64 ACC_MEM_LO = UInt64.ofNat metas.length := by
    have := (b.validInputWithCpi hCpi).numAccsEq
    rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at this
    exact this
  rw [hNA] at hRun
  have hv := b.validInputWithCpi hCpi
  have hSpLen : b.specs.length = metas.length := txAccSpecs_length c metas signers
  have hLen255 : metas.length ≤ 255 := hB.1
  have hOfNat : (UInt64.ofNat metas.length).toNat = metas.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  by_cases hgt : 6 < metas.length
  · have hc1 : UInt64.ofNat metas.length > 6 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hOfNat]; change 6 < metas.length; exact hgt
    have h6 : (6 : UInt64).toNat = 6 := rfl
    have hsub : (UInt64.ofNat metas.length - 6).toNat = metas.length - 6 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hOfNat, h6]
    have hc2 : UInt64.ofNat metas.length - 6 > 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hsub]; change 0 < metas.length - 6; omega
    rw [if_pos hc1, if_pos hc2] at hRun
    obtain ⟨osr, sA, hC1, hRun⟩ := (bind_ok_iff ..).mp hRun
    rw [hv.nextCursor_at (k := 4) (by omega)] at hC1
    cases hC1
    obtain ⟨ts, sB, hC2, hRun⟩ := (bind_ok_iff ..).mp hRun
    rw [hv.nextCursor_at (k := 5) (by omega)] at hC2
    cases hC2
    exact tradeFresh_core hB w hCpi hInv (by omega) dex market left right
      (trailStart := accPtr ACC_MEM_LO b.specs (5 + 1)) (trailCnt := UInt64.ofNat metas.length - 6)
      hsub (fun _ => rfl) hRun
  · have hlen6 : metas.length = 6 := by omega
    have hc1 : ¬ (UInt64.ofNat metas.length > 6) := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hOfNat]; intro h; change 6 < metas.length at h; omega
    rw [if_neg hc1] at hRun
    rw [if_neg (by decide)] at hRun
    obtain ⟨ts, sB, hC2, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hC2
    exact tradeFresh_core hB w hCpi hInv (by omega) dex market left right
      (trailStart := 0) (trailCnt := 0) (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega)
      (fun h => absurd h (by omega)) hRun
end Percolator.Verify.TypedTradeFreshWire
