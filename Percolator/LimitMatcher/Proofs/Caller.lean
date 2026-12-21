import Percolator.LimitMatcher.Proofs.Common
/-!
# Percolator.LimitMatcher.Proofs.Caller

The instructions-sysvar check of `FillOrders` (`checkCallerIsPercolatorTradeWithMatcher`): its
`UInt64` bounds keep every offset in range, so its memory reads are the account's bytes, decoded
as `Audit.currentTopIx`.
-/
namespace Percolator.LimitMatcher.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr)
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.LimitMatcher Percolator.LimitMatcher.Audit

theorem caller_checks {ctx sv lp : AccountView} {pp dp : Ptr} {s post : SvmState}
    (h : checkCallerIsPercolatorTradeWithMatcher ctx sv lp pp dp s = .ok () post) :
    let L := s.readU64 (sv + ABI.accDataLenOffset)
    let cur := (s.readU16 (dataPtr sv + (L - 2))).toUInt64
    let st := (s.readU16 (dataPtr sv + (2 + cur * 2))).toUInt64
    let n := (s.readU16 (dataPtr sv + st + 0)).toUInt64
    L ≥ 6 ∧ 2 + cur * 2 + 2 ≤ L ∧ st + 2 ≤ L ∧ n ≥ 8 ∧ n ≤ 64 ∧ st + 37 + n * 33 ≤ L ∧
      readPubkey s (dataPtr sv + st + 3) = readPubkey s dp ∧
      readPubkey s (dataPtr sv + st + 102) = readPubkey s (keyPtr lp) ∧
      readPubkey s (dataPtr sv + st + 168) = readPubkey s (keyPtr ctx) ∧
      readPubkey s (dataPtr sv + st + 2 + n * 33) = readPubkey s pp ∧
      s.readU8 (dataPtr sv + st + (36 + n * 33)) = IxOp.tradeWithMatcher := by
  unfold checkCallerIsPercolatorTradeWithMatcher at h
  svm_symexec h
  exact ⟨hreq_1, hreq_2.2, hreq_3, hreq_4.1, hreq_4.2, hreq_5, hreq_6, hreq_7, hreq_8, hreq_9,
    hreq_11⟩


variable {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

theorem u64_ofNat_succ {off : UInt64} (h : off.toNat + 1 < 2 ^ 64) : off + 1 = UInt64.ofNat (off.toNat + 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt h]

/-- A `u16` read in an account's data is the account's bytes. -/
theorem rd16 (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {n : Nat}
    (hsz : (S.slots.acct ⟨k, hk⟩).data.size = n) (off : UInt64) (fit : off.toNat + 2 ≤ n) :
    (sP S).readU16 (dataPtr (S.slots.slotPtr k) + off) = byteArrayReadU16 (S.slots.acct ⟨k, hk⟩).data off.toNat := by
  have F := S.facts k hk
  have hf := F.fits
  have h0 := F.data off.toNat (by omega)
  have h1 := F.data (off.toNat + 1) (by omega)
  rw [UInt64.ofNat_toNat] at h0
  have hDP : (dataPtr (S.slots.slotPtr k)).toNat = (S.slots.slotPtr k).toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]
    rfl
  have hA : (dataPtr (S.slots.slotPtr k) + off).toNat = (dataPtr (S.slots.slotPtr k)).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have e : dataPtr (S.slots.slotPtr k) + off + 1 = dataPtr (S.slots.slotPtr k) + UInt64.ofNat (off.toNat + 1) := by
    rw [UInt64.add_assoc, u64_ofNat_succ (by omega)]
  have h0' : (sP S).mem (dataPtr (S.slots.slotPtr k) + off) = byteArrayRead (S.slots.acct ⟨k, hk⟩).data off.toNat := h0
  have h1' : (sP S).mem (dataPtr (S.slots.slotPtr k) + UInt64.ofNat (off.toNat + 1)) =
      byteArrayRead (S.slots.acct ⟨k, hk⟩).data (off.toNat + 1) := h1
  show ((sP S).mem _).toUInt16 ||| ((sP S).mem _).toUInt16 <<< 8 = _
  unfold byteArrayReadU16
  rw [e, h0', h1']

theorem tn_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem tn_mul {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

/-- The caller check, read as the decoded current top-level instruction of account `k`. -/
theorem topIx_lift (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {post : SvmState}
    {ctx lp : AccountView} {pp dp : Ptr}
    (hC : checkCallerIsPercolatorTradeWithMatcher ctx (S.slots.slotPtr k) lp pp dp (sP S) = .ok () post) :
    let t := currentTopIx (S.slots.acct ⟨k, hk⟩).data
    readPubkey (sP S) dp = t.acct0 ∧ readPubkey (sP S) (keyPtr lp) = t.acct3 ∧
      readPubkey (sP S) (keyPtr ctx) = t.acct5 ∧ readPubkey (sP S) pp = t.program ∧
      t.op = IxOp.tradeWithMatcher := by
  obtain ⟨h6, hCur, hSt, h8, h64, hEnd, k0, k3, k5, kP, kOp⟩ := caller_checks hC
  have F := S.facts k hk
  have hMax : (S.slots.acct ⟨k, hk⟩).data.size ≤ MAX_PERMITTED_DATA_LENGTH := S.sizes _ (List.getElem_mem hk)
  have hMaxN : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
  rw [hMaxN] at hMax
  have hR16 := rd16 S hk rfl
  have hR8 := rd8 S hk rfl
  have hRK := rdKey S hk rfl
  have hDL := F.dataLen
  generalize hD : (S.slots.acct ⟨k, hk⟩).data = D at *
  have hDsz : D.size ≤ 10485760 := hMax
  have hL : (sP S).readU64 (S.slots.slotPtr k + ABI.accDataLenOffset) = UInt64.ofNat D.size := by
    rw [sP, TxSlotBundle.sPreCpi_readU64, hDL]
  have hLn : (UInt64.ofNat D.size).toNat = D.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [hL] at h6 hCur hSt h8 h64 hEnd k0 k3 k5 kP kOp
  have h6n : 6 ≤ D.size := by have := UInt64.le_iff_toNat_le.mp h6; rwa [hLn] at this
  have hSub : (UInt64.ofNat D.size - 2).toNat = D.size - 2 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hLn]; show 2 ≤ D.size; omega)), hLn]
    rfl
  simp only [sP, TxSlotBundle.sPreCpi_readPubkey, TxSlotBundle.sPreCpi_readU8] at k0 k3 k5 kP kOp ⊢
  unfold currentTopIx
  dsimp only
  -- current index
  simp only [hR16 (UInt64.ofNat D.size - 2) (by rw [hSub]; omega), hSub] at hCur hSt h8 h64 hEnd k0 k3 k5 kP kOp
  generalize hA : byteArrayReadU16 D (D.size - 2) = A at *
  have hA16 : A.toNat < 65536 := A.toNat_lt
  have hAn : A.toUInt64.toNat = A.toNat := by simp
  have hOff2 : (2 + A.toUInt64 * 2).toNat = 2 + A.toNat * 2 := by
    have h2 : (2 : UInt64).toNat = 2 := rfl
    rw [tn_add (by rw [tn_mul (by rw [hAn, h2]; omega), hAn, h2]; omega), tn_mul (by rw [hAn, h2]; omega), hAn, h2]
  have hCurN : 2 + A.toNat * 2 + 2 ≤ D.size := by
    have := UInt64.le_iff_toNat_le.mp hCur
    rwa [tn_add (by rw [hOff2]; have : (2 : UInt64).toNat = 2 := rfl; omega), hOff2, hLn] at this
  -- instruction offset
  simp only [hR16 (2 + A.toUInt64 * 2) (by rw [hOff2]; omega), hOff2] at hSt h8 h64 hEnd k0 k3 k5 kP kOp
  generalize hB : byteArrayReadU16 D (2 + A.toNat * 2) = B at *
  have hB16 : B.toNat < 65536 := B.toNat_lt
  have hBn : B.toUInt64.toNat = B.toNat := by simp
  simp only [UInt64.add_zero] at h8 h64 hEnd kP kOp
  have hStN : B.toNat + 2 ≤ D.size := by
    have := UInt64.le_iff_toNat_le.mp hSt
    rwa [tn_add (by rw [hBn]; have : (2 : UInt64).toNat = 2 := rfl; omega), hBn, hLn] at this
  -- account count
  simp only [hR16 B.toUInt64 (by rw [hBn]; omega), hBn] at h8 h64 hEnd kP kOp
  generalize hC : byteArrayReadU16 D B.toNat = C at *
  have hCn : C.toUInt64.toNat = C.toNat := by simp
  have h8n : 8 ≤ C.toNat := by have := UInt64.le_iff_toNat_le.mp h8; rwa [hCn] at this
  have h64n : C.toNat ≤ 64 := by have := UInt64.le_iff_toNat_le.mp h64; rwa [hCn] at this
  have h33 : (C.toUInt64 * 33).toNat = C.toNat * 33 := by
    have e33 : (33 : UInt64).toNat = 33 := rfl
    rw [tn_mul (by rw [hCn, e33]; omega), hCn, e33]
  have hEndN : B.toNat + 37 + C.toNat * 33 ≤ D.size := by
    have := UInt64.le_iff_toNat_le.mp hEnd
    have h37 : (37 : UInt64).toNat = 37 := rfl
    rwa [tn_add (by rw [tn_add (by rw [hBn, h37]; omega), hBn, h37, h33]; omega), tn_add (by rw [hBn, h37]; omega),
      hBn, h37, h33, hLn] at this
  -- fields
  have aK : ∀ o : UInt64, o.toNat < 300 →
      dataPtr (S.slots.slotPtr k) + B.toUInt64 + o = dataPtr (S.slots.slotPtr k) + (B.toUInt64 + o) :=
    fun _ _ => UInt64.add_assoc _ _ _
  have tK : ∀ o : UInt64, o.toNat < 2000 → (B.toUInt64 + o).toNat = B.toNat + o.toNat := fun o ho =>
    by rw [tn_add (by rw [hBn]; omega), hBn]
  rw [aK 3 (by decide)] at k0
  rw [aK 102 (by decide)] at k3
  rw [aK 168 (by decide)] at k5
  rw [hRK _ (by rw [tK 3 (by decide)]; show B.toNat + 3 + 32 ≤ D.size; omega), tK 3 (by decide)] at k0
  rw [hRK _ (by rw [tK 102 (by decide)]; show B.toNat + 102 + 32 ≤ D.size; omega), tK 102 (by decide)] at k3
  rw [hRK _ (by rw [tK 168 (by decide)]; show B.toNat + 168 + 32 ≤ D.size; omega), tK 168 (by decide)] at k5
  have tP : (B.toUInt64 + 2 + C.toUInt64 * 33).toNat = B.toNat + 2 + C.toNat * 33 := by
    have h2 : (2 : UInt64).toNat = 2 := rfl
    rw [tn_add (by rw [tn_add (by rw [hBn, h2]; omega), hBn, h2, h33]; omega), tn_add (by rw [hBn, h2]; omega),
      hBn, h2, h33]
  have tO : (36 + C.toUInt64 * 33).toNat = 36 + C.toNat * 33 := by
    have h36 : (36 : UInt64).toNat = 36 := rfl
    rw [tn_add (by rw [h36, h33]; omega), h36, h33]
  have tO' : (B.toUInt64 + (36 + C.toUInt64 * 33)).toNat = B.toNat + 36 + C.toNat * 33 := by
    rw [tn_add (by rw [hBn, tO]; omega), hBn, tO]; omega
  rw [UInt64.add_assoc, UInt64.add_assoc] at kP
  have tP' : (B.toUInt64 + (2 + C.toUInt64 * 33)).toNat = B.toNat + 2 + C.toNat * 33 := by
    rw [← UInt64.add_assoc]; exact tP
  rw [hRK _ (by rw [tP']; omega), tP'] at kP
  rw [UInt64.add_assoc, hR8 _ (by rw [tO']; omega), tO'] at kOp
  exact ⟨k0.symm, k3.symm, k5.symm, kP.symm, kOp⟩

end Percolator.LimitMatcher.Proofs
