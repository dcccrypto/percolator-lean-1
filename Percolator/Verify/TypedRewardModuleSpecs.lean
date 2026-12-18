import LeanSVM.CPI
import LeanSVM.Input
import LeanSVM.Math
import LeanSVM.Runtime
import LeanSVM.Sha256
import LeanSVM.Types
import LeanSVM.Verify.ExecAuto
import LeanSVM.Verify.HandlerAuto
import LeanSVM.Verify.HandlerStepAuto
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.Memory
import LeanSVM.Verify.Pure
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.Token2022Specs
import Percolator.RewardModule
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM Input CPI Verify Verify.DoStep Verify.SvmPeel Verify.MathSpecs
open Percolator Percolator.RewardModule
namespace Percolator.Verify.TypedRewardModuleSpecs
instance (a : AccountView) : PureOp (RewardModule.requireNonDup a) :=
  inferInstanceAs (PureOp (LeanSVM.requireNonDup a PErr.aliasedAccounts))
instance (m : AccountView) : PureOp (isNativeMint m) := by
  unfold isNativeMint
  infer_instance
instance (a b c d : AccountView) : PureOp (checkInitializedTokAcc a b c d) := by
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)
instance (tm len : UInt64) (ty : UInt16) : PureOp (rejectMintExt tm len ty) := by
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)
instance (tm len : UInt64) : PureOp (checkToken2022MintTlv tm len) := by
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)
private theorem verify_acc_mem (cfg pda : AccountView) (bump : UInt8) (progId : Ptr) (s s' : SvmState)
    (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : verifyRewAuthPda cfg pda bump progId s = .ok () s') :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold verifyRewAuthPda at h
  svm_symexec h
  have hmem : MemStackOr s s₁₇ (fun _ => False) := by svm_pres_close
  have ordered : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨_, _, call, h⟩ := SymExec.step_bind h
  unfold sysSha256 at call
  split at call
  · cases call
  cases call
  svm_peel_all h
  obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp h
  intro x hx
  apply Eq.trans (writeBytes_stack_preserves_acc_mem _ _ _ _ ?_ hx)
  · exact hmem x fun h => h.elim (fun _ => by omega) False.elim
  simp only [Sha256.hash_length, UInt64.toNat_add, UInt64.reduceToNat]
  omega
theorem rewardModule_deposit_claim_conserved (input : Ptr) (s sBid sClaim sDisp : SvmState) : (handleSubmitBid input s
    = .ok () sBid → ∃ bidder cfg epochAcc bidReceipt, nextCursor cfg s = .ok epochAcc s ∧ nextCursor epochAcc s =
    .ok bidReceipt s ∧ nextCursor bidReceipt s = .ok bidder s ∧ s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧ 0 < s.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
    s.readU8 (dataPtr epochAcc + EpochOff.settled) = 0 ∧ readPubkey s (keyPtr epochAcc) = readPubkey s (dataPtr cfg +
    RewOff.activeEpochAcc)) ∧ (handleClaimQuote input s = .ok () sClaim → ∃ bidder cfg epochAcc bidReceipt
    quoteVault, s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (dataPtr epochAcc + EpochOff.settled) = 1
    ∧ s.readU32 (dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧ readPubkey s (dataPtr bidReceipt + BidOff.bidder)
    = readPubkey s (keyPtr bidder) ∧ readPubkey s (keyPtr quoteVault) = readPubkey s (dataPtr cfg + RewOff.quoteVault)
    ∧ s.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD) ∧ (dispatch input s = .ok () sDisp → ∃ ix :
    LeanSVM.ByteSlice, s.readU8 ix.ptr = 0 ∨ s.readU8 ix.ptr = 1 ∨ s.readU8 ix.ptr = 2 ∨ s.readU8 ix.ptr = 3 ∨
    s.readU8 ix.ptr = 4) ∧ (∀ Q B Bv, epochQuotePaidNat Q B Bv ≤ Q ∧ epochQuotePaidNat Q B Bv + epochRolloverNat
    Q B Bv = Q) ∧ (∀ Q Bv (bids : List Nat), (bids.map (fun b => batchPayoutNat Q b bids.sum Bv)).sum ≤
    epochQuotePaidNat Q bids.sum Bv ∧ epochQuotePaidNat Q bids.sum Bv ≤ Q) ∧ (spansDisjoint RewOff.percProg 32
    RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.dex 32 RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.market 32
    RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.percProg 32 RewOff.activeQuote 8 ∧ spansDisjoint RewOff.dex 32
    RewOff.rolloverQuote 8 ∧ spansDisjoint RewOff.market 32 RewOff.totalQuoteSpent 8 ∧ spansDisjoint RewOff.market
    32 RewOff.totalTargetBurned 8 ∧ spansDisjoint RewOff.percProg 32 RewOff.activeEpochId 8) := by
  refine ⟨?_, ?_, ?_, epochQuotePaid_le_pot, batch_solvency_all_bidders_claimable, by
    unfold spansDisjoint
    decide⟩
  all_goals intro h
  case refine_3 =>
    unfold dispatch at h
    svm_symexec h
    svm_peel_branches h
    all_goals exact ⟨ix, by simp_all only [beq_iff_eq, UInt64.add_zero, true_or, or_true]⟩
  all_goals
    first | unfold handleSubmitBid at h | unfold handleClaimQuote at h
    unfold checkRewardCfg checkEpochAcc at h
    simp only [bind_assoc] at h
    svm_symexec h
    first | refine ⟨bidder, v.2.1, epochAcc, bidReceipt, hcursor, hcursor_1, hcursor_2, ?_⟩
          | refine ⟨bidder, v.2.1, epochAcc, bidReceipt, quoteVault, ?_⟩
    repeat' first | assumption | apply And.intro
private abbrev Stamp (c progKey dexKey marketKey : Ptr) (bump : UInt8) (s s' : SvmState) : Prop := s'.readU32 (c +
    RewOff.magic) = MAGIC_REWARD ∧ s'.readU8 (c + RewOff.pdaBump) = bump ∧ readPubkey s' (c + RewOff.percProg) =
    readPubkey s progKey ∧ readPubkey s' (c + RewOff.dex) = readPubkey s dexKey ∧ readPubkey s' (c + RewOff.market)
    = readPubkey s marketKey ∧ s'.readU64 (c + RewOff.activeEpochId) = 0 ∧ s'.readU64 (c + RewOff.activeQuote) = 0
    ∧ s'.readU64 (c + RewOff.rolloverQuote) = 0 ∧ s'.readU64 (c + RewOff.pendingClaims) = 0 ∧ s'.readU64 (c +
    RewOff.totalQuoteSpent) = 0 ∧ s'.readU64 (c + RewOff.totalTargetBurned) = 0
abbrev InitStamp (s s' : SvmState) (cfg dex mkt percProg rewAuthPda quoteMint : AccountView) (ix : LeanSVM.ByteSlice)
    : Prop := readPubkey s (ownerPtr dex) = readPubkey s (keyPtr percProg) ∧ s.readU64 (dex + ABI.accDataLenOffset) =
    DexOff.size ∧ s.readU32 (dataPtr dex + DexOff.magic) = MAGIC_DEX ∧ readPubkey s (ownerPtr mkt) = readPubkey s
    (keyPtr percProg) ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧ s.readU32 (dataPtr mkt +
    MktOff.magic) = MAGIC_MARKET ∧ readPubkey s (keyPtr dex) = readPubkey s (dataPtr mkt + MktOff.dex) ∧ readPubkey
    s (keyPtr quoteMint) = readPubkey s (dataPtr dex + DexOff.quoteMint) ∧ readPubkey s (keyPtr rewAuthPda) =
    readPubkey s (dataPtr mkt + MktOff.rewardRecipient) ∧ ((dataPtr cfg).toNat + 400 < 2 ^ 64 → spansDisjoint
    (dataPtr cfg) 400 (keyPtr percProg) 32 → spansDisjoint (dataPtr cfg) 400 (keyPtr dex) 32 → spansDisjoint
    (dataPtr cfg) 400 (keyPtr mkt) 32 → ACC_MEM_LO.toNat ≤ (keyPtr percProg).toNat → ACC_MEM_LO.toNat ≤ (keyPtr
    dex).toNat → ACC_MEM_LO.toNat ≤ (keyPtr mkt).toNat → (keyPtr percProg).toNat + 32 ≤ 2 ^ 64 → (keyPtr
    dex).toNat + 32 ≤ 2 ^ 64 → (keyPtr mkt).toNat + 32 ≤ 2 ^ 64 → Stamp cfg.dataPtr percProg.keyPtr dex.keyPtr
    mkt.keyPtr (s.readU8 (ix.ptr + 1)) s s')
private theorem stamp_ok {c progKey dexKey marketKey : Ptr} {bump mode qDec tDec : UInt8} {tail : SolanaM Unit}
    {pre s t : SvmState} (room : c.toNat + 400 < 2 ^ 64) (dp : spansDisjoint c 400 progKey 32)
    (dd : spansDisjoint c 400 dexKey 32) (dm : spansDisjoint c 400 marketKey 32)
    (ap : ACC_MEM_LO.toNat ≤ progKey.toNat) (ad : ACC_MEM_LO.toNat ≤ dexKey.toNat)
    (am : ACC_MEM_LO.toNat ≤ marketKey.toNat) (np : progKey.toNat + 32 ≤ 2 ^ 64) (nd : dexKey.toNat + 32 ≤ 2 ^ 64)
    (nm : marketKey.toNat + 32 ≤ 2 ^ 64) (mem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = pre.mem x)
    (h : (do
      zeroWords c 0 (RewOff.size >>> 3)
      storeU32 c RewOff.magic MAGIC_REWARD
      storeU8  c RewOff.pdaBump bump
      storeU8  c RewOff.burnMode mode
      storeU8  c RewOff.quoteDecimals qDec
      storeU8  c RewOff.targetDecimals tDec
      pubkeyCopy (c + RewOff.percProg)      progKey
      pubkeyCopy (c + RewOff.dex)           dexKey
      pubkeyCopy (c + RewOff.market)        marketKey
      tail) s = .ok () t) (keeps : ∀ u, tail u = .ok () t →
      memEqOutside t.mem u.mem (fun x => c.toNat + 104 ≤ x.toNat ∧ x.toNat < c.toNat + 352)) :
    Stamp c progKey dexKey marketKey bump pre t := by
  have key {p : Ptr} (fits : p.toNat + 32 ≤ 2 ^ 64) (live : ACC_MEM_LO.toNat ≤ p.toNat) :=
    readPubkey_eq_of_memEqRange (s1 := s) (s2 := pre) fits (fun x hx => mem x (Nat.le_trans live hx.1))
  unfold Stamp
  rw [← key np ap, ← key nd ad, ← key nm am]
  svm_symexec h
  have frame := keeps _ h
  have zeroed := (zeroWords_exact c 0 50 _ _ (show c.toNat + 0 + 50 * 8 < 2^64 by omega) hzero).2.1
  have zero (off : UInt64) (lo : 352 ≤ off.toNat) (hi : off.toNat + 8 ≤ 400) : t.readU64 (c + off) = 0 := by
    have addr := u64_add_toNat_noWrap (a := c) (b := off) (by omega)
    rw [show t.readU64 (c + off) = s₁.readU64 (c + off) by svm_frame_close]
    exact readU64_of_mem_zero _ _ (by omega) fun x hx hy =>
      zeroed x (show c.toNat + 0 ≤ x.toNat by omega) (show x.toNat < c.toNat + 0 + 50 * 8 by omega)
  repeat' first | apply And.intro | exact zero _ (by decide) (by decide) | svm_pres_close
/-- A guarded read-only prefix can be discarded when both arms reach the same continuation. -/
private theorem skipChecks {a b : SolanaM Unit} {c : Prop} [Decidable c] {s t : SvmState}
    (h : (if c then a else b) s = .ok () t) (resume : a s = .ok () t → b s = .ok () t := by
      intro run
      repeat' first | exact run | svm_peel_fast_step run | obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run) :
    b s = .ok () t :=
  (do_ite_ok_iff ..).mp h |>.elim (fun arm => resume arm.2) And.right
theorem rewardModule_init_pins_authorities (input : Ptr) (s s' : SvmState) (hSp : 144 ≤ s.stackSp.toNat) (hHi :
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitReward input s = .ok () s') : ∃ (n : UInt64) (cfg dex mkt
    percProg rewAuthPda quoteMint : AccountView) (progId : Ptr) (ix : LeanSVM.ByteSlice), Input.parseIxOnly input s =
    .ok (n, cfg, ix, progId) s ∧ s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (ownerPtr cfg) =
    readPubkey s progId ∧ s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size ∧ s.readU32 (dataPtr cfg + 0) = 0 ∧
    InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  unfold handleInitReward at h
  svm_symexec h
  repeat first | svm_peel_fast_step h | replace h := skipChecks h | svm_peel_step h
  obtain ⟨_, sV, verified, h⟩ := SymExec.step_bind h
  repeat first | svm_peel_fast_step h | replace h := skipChecks h | svm_peel_step h
  refine ⟨n, cfg, dex, mkt, percProg, rewAuthPda, quoteMint, progId, ix, hparse, ?_⟩
  repeat' first | with_reducible assumption | apply And.intro
  intro room dp dd dm ap ad am np nd nm
  apply stamp_ok room dp dd dm ap ad am np nd nm (verify_acc_mem _ _ _ _ s sV hSp hHi verified) h
  intro u run
  svm_symexec +split run
  all_goals svm_frame_close
theorem rewardModule_epoch_layout_valid :
    EpochOff.claimedBids + 8 ≤ EpochOff.size ∧ EpochOff.size % 8 == 0 ∧
    spansDisjoint EpochOff.claimedQuote 8 EpochOff.claimedBids 8 ∧
    spansDisjoint EpochOff.quotePaid 8 EpochOff.claimedBids 8 := by
  unfold spansDisjoint
  decide

/-- When a resolved market's sub-minimum drain sets `virtBids = 0`, `nextReserveRateU64` never
    divides by zero or overflows and always returns a rate in `[MIN_RATE_E6, MAX_RATE_E6]`. -/
theorem rewardModule_nextReserveRate_virtZero_ok (prevRate Q B : UInt64) (s : SvmState)
    (hLo : MIN_RATE_E6 ≤ prevRate) (hHi : prevRate ≤ MAX_RATE_E6) (hQ : 0 < Q.toNat)
    (hSp : 8 ≤ s.stackSp.toNat) :
    ∃ r s', nextReserveRateU64 prevRate Q B 0 s = .ok r s' ∧
      MIN_RATE_E6 ≤ r ∧ r ≤ MAX_RATE_E6 := by
  unfold nextReserveRateU64
  dsimp only
  split
  split
  rotate_left
  · rename_i hq
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_div, Nat.not_le, Nat.div_lt_iff_lt_mul hQ] at hq
    obtain ⟨cr, s', hcr, -⟩ := LeanSVM.Math.mulDiv64_succeeds B POS_SCALE Q s (by grind)
      (Nat.div_lt_of_lt_mul (show B.toNat * 1000000 < Q.toNat * 2 ^ 64 by grind)) hSp
    exact ⟨_, s', (bind_ok_iff ..).mpr ⟨cr, s', hcr, rfl⟩, by grind [MIN_RATE_E6, MAX_RATE_E6]⟩
  repeat' split
  all_goals exact ⟨_, s, rfl, by grind [MIN_RATE_E6, MAX_RATE_E6]⟩

private theorem maxEpochPotU64_succeeds (r : UInt64) (s : SvmState) (hSp : StackRoom s 8) :
    ∃ mp s1, maxEpochPotU64 r s = .ok mp s1 ∧
      (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x) ∧ s1.slot = s.slot ∧
      (s1.stackSp.toNat = s.stackSp.toNat ∨ s1.stackSp.toNat = s.stackSp.toNat - 8) := by
  unfold maxEpochPotU64
  split
  · exact ⟨_, s, rfl, fun _ _ => rfl, rfl, Or.inl rfl⟩
  dsimp only
  split
  · exact ⟨_, s, rfl, fun _ _ => rfl, rfl, Or.inl rfl⟩
  rename_i hz hq
  have hr : r ≠ 0 := fun h => hz (beq_iff_eq.mpr h)
  have hrPos : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hr (UInt64.toNat_inj.mp h)
  have hV : MAX_VIRT_BIDS.toNat = 4_611_686_018_427_387_903 := by decide
  have hPos : POS_SCALE.toNat = 1_000_000 := rfl
  have hQ : (MAX_VIRT_BIDS / r).toNat ≤ 18_446_744_073_709 :=
    Nat.le_of_not_lt fun h => hq (UInt64.lt_iff_toNat_lt.mpr h)
  have hD := Nat.div_add_mod MAX_VIRT_BIDS.toNat r.toNat
  have hM := Nat.mod_lt MAX_VIRT_BIDS.toNat hrPos
  have hfl : (MAX_VIRT_BIDS % r).toNat * POS_SCALE.toNat / r.toNat < 1_000_000 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (UInt64.toNat_mod .. ▸ hM) (by decide))
  obtain ⟨frac, s1, hmd, hfr, hsp, -⟩ := Math.mulDiv64_succeeds (MAX_VIRT_BIDS % r) POS_SCALE r s hr (by omega) hSp.1
  obtain ⟨-, -, hLo, -, -, hMem, -, hSlot⟩ := mulDiv64_full_spec _ _ _ _ _ _ hSp hmd
  refine ⟨_, s1, (bind_ok_iff ..).mpr ⟨frac, s1, hmd, checkedAdd64_succeeds _ _ _ ?_⟩,
    fun x hx => hMem x (Nat.not_lt.mpr hx), hSlot,
    hsp.imp (congrArg _) fun h => (congrArg _ h).trans (u64_sub_toNat_noWrap (b := 8) hSp.1)⟩
  rw [UInt64.toNat_div] at hQ
  rw [UInt64.toNat_mul, UInt64.toNat_div, hPos, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_mod] at hLo
  simp only [hV, hPos] at *
  by_cases hEq : 4_611_686_018_427_387_903 / r.toNat = 18_446_744_073_709
  · rw [hEq] at hD ⊢
    obtain hR : r.toNat = 250_000 := by omega
    rw [hR] at hLo
    omega
  · omega

private theorem startEpoch_tail_writes (cfg epochAcc : AccountView)
    (curSlot endSlot newId epochPot excessRoll virtBids : UInt64) (s s' : SvmState)
    (hC : (dataPtr cfg).toNat + 400 < 2 ^ 64)
    (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 400 (dataPtr epochAcc) 112)
    (h : (do
      let eData := dataPtr epochAcc
      zeroWords eData 0 (EpochOff.size >>> 3)
      storeU32 eData EpochOff.magic MAGIC_EPOCH
      storeU8  eData EpochOff.settled 0
      pubkeyCopy (eData + EpochOff.cfg) (keyPtr cfg)
      storeU64 eData EpochOff.epochId newId
      storeU64 eData EpochOff.quotePot epochPot
      storeU64 eData EpochOff.virtBids virtBids
      storeU64 eData EpochOff.startSlot curSlot
      storeU64 eData EpochOff.endSlot endSlot
      let cData := dataPtr cfg
      pubkeyCopy (cData + RewOff.activeEpochAcc) (keyPtr epochAcc)
      storeU64 cData RewOff.activeEpochId newId
      storeU64 cData RewOff.activeQuote epochPot
      storeU64 cData RewOff.rolloverQuote excessRoll
      log64 EVT_EPOCH_START newId epochPot virtBids endSlot) s = .ok () s') :
    s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = epochPot ∧
    s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = virtBids ∧
    s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot ∧
    s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = excessRoll := by
  svm_symexec h
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals svm_frame_close

private theorem startEpoch_pot_tail (cfg epochAcc : AccountView)
    (mktTerminal : Bool) (pulled : UInt64) (s0 s' : SvmState)
    (_hSp : StackRoom s0 57) (_hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat)
    (_hAccE : ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat)
    (hC : (dataPtr cfg).toNat + 400 < 2 ^ 64)
    (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 400 (dataPtr epochAcc) 112)
    (h : startEpochTail cfg epochAcc mktTerminal pulled s0 = .ok () s') :
    let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
    let minBatch := s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)
    (totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧
    (totalPot < minBatch → mktTerminal = true ∧ 0 < totalPot) ∧
    s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
    s'.readU64 (dataPtr cfg + RewOff.activeQuote) + s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = totalPot ∧
    (mktTerminal = true ∧ (totalPot < minBatch ∨ totalPot = 1) →
      0 < totalPot ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
      ∀ B : Nat, 0 < B →
        epochQuotePaidNat totalPot.toNat B 0 = totalPot.toNat ∧
        epochRolloverNat totalPot.toNat B 0 = 0) := by
  intro totalPot minBatch
  unfold startEpochTail at h
  svm_symexec h
  obtain ⟨maxPot, sMax, _, h⟩ := SymExec.step_bind h
  let epochPot := if (mktTerminal && (decide (totalPot < minBatch) || totalPot == 1) ||
    decide (totalPot ≤ maxPot)) = true then totalPot else maxPot
  rcases (do_ite_ok_iff ..).mp h with ⟨hcD, hv⟩ | ⟨hcD, hv⟩
  all_goals
    obtain ⟨vb, _, hv1, hv⟩ := SymExec.step_bind hv
    iterate 5 obtain ⟨_, _, _, hv⟩ := SymExec.step_bind hv
    obtain ⟨p1, p2, p3, p4⟩ := startEpoch_tail_writes cfg epochAcc _ _ _ epochPot _ vb _ s' hC hE hDisj hv
    refine ⟨hreq, fun hlt => hreq.resolve_left (UInt64.not_le.mpr hlt), p1.trans p3.symm, ?_, ?_⟩
    · rw [p3, p4, UInt64.add_comm, UInt64.sub_add_cancel]
    · rintro ⟨rfl, hcase⟩
      have hEp : epochPot = totalPot := ite_eq_left (by simpa using Or.inl hcase)
      refine ⟨hcase.elim (fun hlt => (hreq.resolve_left (UInt64.not_le.mpr hlt)).2) fun h1 => h1 ▸ by decide,
        p1.trans hEp, p3.trans hEp, p4.trans ((congrArg _ hEp).trans (UInt64.sub_self _)), p2.trans ?_, fun B hB => ?_⟩
      · first
        | exact ((pure_ok_iff ..).mp hv1).1
        | exact absurd (by simpa using hcase) hcD
      · unfold epochRolloverNat epochQuotePaidNat batchPayoutNat
        rw [ite_eq_right (fun hz => absurd hz (by omega)), Nat.add_zero, Nat.mul_div_cancel _ hB]
        exact ⟨rfl, Nat.sub_self _⟩

local macro "dead_market " s:ident hc:ident hX:ident : tactic => `(tactic| (
  simp only [Bool.eq_false_iff.mpr $hc, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.true_or] at $hX:ident ⊢
  exact ⟨$s, 0, fun _ => ⟨rfl, rfl⟩, fun hp => absurd hp (by decide), $hX⟩))

/-- Constructive terminal-dust liveness for `startEpochTail`: whenever `mktTerminal = true`,
    `0 < totalPot`, and `totalPot < minBatch ∨ totalPot = 1` (with non-wrapping arithmetic and
    disjoint `cfg`/`epochAcc` accounts + 57B stack room), `startEpochTail` succeeds and writes
    `virtBids = 0`, `quotePot = activeQuote = totalPot`, and `rolloverQuote = 0`. -/
theorem startEpochTail_terminal_dust_succeeds (cfg epochAcc : AccountView) (pulled : UInt64) (s0 : SvmState)
    (hSp : StackRoom s0 57) (hAlign : s0.stackSp.toNat % 8 = 0)
    (hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat)
    (hAccE : ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat)
    (hC : (dataPtr cfg).toNat + 400 < 2 ^ 64)
    (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hKC : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64)
    (hKE : (keyPtr epochAcc).toNat + 32 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 400 (dataPtr epochAcc) 112)
    (hKDC : spansDisjoint (dataPtr cfg) 400 (keyPtr epochAcc) 32)
    (hKDE : spansDisjoint (dataPtr epochAcc) 112 (keyPtr cfg) 32)
    (hPotNW : (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat + pulled.toNat < 2 ^ 64)
    (hPos : 0 < s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled)
    (hDust : s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled <
      s0.readU64 (dataPtr cfg + RewOff.minBatchQuote) ∨
      s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled = 1)
    (hEpNW : (s0.readU64 (dataPtr cfg + RewOff.activeEpochId)).toNat + 1 < 2 ^ 64)
    (hSlotNW : s0.slot.toNat + (s0.readU64 (dataPtr cfg + RewOff.epochSlots)).toNat < 2 ^ 64) :
    let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
    ∃ s', startEpochTail cfg epochAcc true pulled s0 = .ok () s' ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 := by
  intro totalPot
  obtain ⟨maxPot, sMax, hMaxOk, hMaxMem, hMaxSlot, hMaxSp⟩ :=
    maxEpochPotU64_succeeds (s0.readU64 (dataPtr cfg + RewOff.reserveRateE6)) s0 (hSp.mono (by decide))
  have ⟨hSp1, hSp2⟩ := hSp
  obtain ⟨sSlot, hSlotOk, hSlotF, -⟩ := SlotFrameAuto.getClockSlot_succeeds sMax ⟨by omega, by omega⟩ (by omega)
  replace hSlotOk : getSlot sMax = .ok sMax.slot sSlot := by
    simpa only [getSlot, getClockSlot, getClock, loadU64, UInt64.add_zero, bind_ok_iff, require_ok_iff] using hSlotOk
  have hB : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have rd (st : SvmState) (hm : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s0.mem x) (off : UInt64)
      (ho : off.toNat + 8 ≤ 400) : st.readU64 (dataPtr cfg + off) = s0.readU64 (dataPtr cfg + off) := by
    have hNw := u64_add_toNat_noWrap (a := dataPtr cfg) (b := off) (by omega)
    exact readU64_eq_of_mem_agree (by omega) fun x hx =>
      hm x (Nat.le_trans hB (Nat.le_trans hAccC (Nat.le_trans (by omega) hx.1)))
  have hDustBool : (true && (decide (totalPot < s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)) ||
      (totalPot == 1))) = true := by simpa using hDust
  obtain ⟨_, sZ, hZOk, _⟩ := ExecAuto.exec_zeroWords (dataPtr epochAcc) 0 (EpochOff.size >>> 3) sSlot hE
  have pk {a b sz : UInt64} (off : UInt64) (st : SvmState) (hD : spansDisjoint a sz b 32)
      (hA : a.toNat + sz.toNat < 2 ^ 64) (hFit : off.toNat + 32 ≤ sz.toNat) (hK : b.toNat + 32 ≤ 2 ^ 64) :
      pubkeyCopy (a + off) b st = .ok () (writePubkey st (a + off) (readPubkey st b)) :=
    (pubkeyCopy_ok_iff _ _ _ _ (by grind [spansDisjoint]) (by grind) hK).mpr rfl
  have stepEx {α : Type} {f : SolanaM α} {g : α → SolanaM Unit} {a : α} {s1 s2 : SvmState}
      (hf : f s1 = .ok a s2) (hg : ∃ s3, g a s2 = .ok () s3) : ∃ s3, (f >>= g) s1 = .ok () s3 :=
    let ⟨s3, h3⟩ := hg
    ⟨s3, (bind_ok_iff ..).mpr ⟨a, s2, hf, h3⟩⟩
  obtain ⟨s', hs'⟩ : ∃ s', startEpochTail cfg epochAcc true pulled s0 = .ok () s' := by
    unfold startEpochTail
    refine stepEx rfl (stepEx (checkedAdd64_succeeds _ _ _ hPotNW) (stepEx rfl (stepEx rfl
      (stepEx (a := ()) ((require_ok_iff ..).mpr ⟨by simpa using Or.inr hPos, rfl⟩) (stepEx hMaxOk ?_)))))
    dsimp only
    rw [hDustBool]
    simp only [Bool.true_or, ↓reduceIte, UInt64.sub_self]
    refine stepEx rfl (stepEx rfl (stepEx hSlotOk (stepEx (checkedAdd64_succeeds _ _ _ ?_) (stepEx rfl
      (stepEx (checkedAdd64_succeeds _ _ _ ?_) (stepEx hZOk (stepEx rfl (stepEx rfl
      (stepEx (pk EpochOff.cfg _ hKDE hE (by decide) hKC) ?_)))))))))
    · rw [hMaxSlot, rd sMax hMaxMem _ (by decide)]
      exact hSlotNW
    · rw [rd sSlot (fun x hx => (hSlotF.memEq x hx id).trans (hMaxMem x hx)) _ (by decide)]
      exact hEpNW
    iterate 5 apply stepEx rfl
    apply stepEx (pk RewOff.activeEpochAcc _ hKDC hC (by decide) hKE)
    iterate 3 apply stepEx rfl
    exact ⟨_, rfl⟩
  obtain ⟨-, hQ, hA, hR, hV, -⟩ :=
    (startEpoch_pot_tail cfg epochAcc true pulled s0 s' hSp hAccC hAccE hC hE hDisj hs').2.2.2.2 ⟨rfl, hDust⟩
  exact ⟨s', hs', hV, hQ, hA, hR⟩

/-- Non-vacuous terminal-market `StartEpoch` soundness: every successful `handleStartEpoch` executes
    `startEpochTail` on `mktTerminal = (!mktIsLive || mktStatus == STATUS_RESOLVED)` and measured
    `pulled`, enforces `totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)` on the actual
    `RolloverQuote + pulled` and `MinBatchQuote` fields, conserves `activeQuote + rolloverQuote = totalPot`
    in post-state memory, and on terminal dust (`totalPot < minBatch ∨ totalPot = 1`) sets
    `virtBids = 0`, `quotePot = activeQuote = totalPot`, and `rolloverQuote = 0`. -/
theorem rewardModule_startEpoch_resolved_submin_clears (input : Ptr) (s s' : SvmState)
    (h : handleStartEpoch input s = .ok () s') :
    ∃ (n : UInt64) (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
        percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (stTail : SvmState) (pulled : UInt64),
      let mktIsLive := decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
        s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size &&
        s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET
      let mktStatus := if mktIsLive then s.readU8 (dataPtr mkt + MktOff.status) else 0
      let mktTerminal := !mktIsLive || mktStatus == STATUS_RESOLVED
      let availMkt := if mktIsLive then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0
      let totalPot := stTail.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
      let minBatch := stTail.readU64 (dataPtr cfg + RewOff.minBatchQuote)
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok epochAcc s ∧ nextCursor epochAcc s = .ok dex s ∧
      nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok rewAuthPda s ∧
      nextCursor rewAuthPda s = .ok quoteMint s ∧ nextCursor quoteMint s = .ok dexVault s ∧
      nextCursor dexVault s = .ok quoteVault s ∧ nextCursor quoteVault s = .ok quoteTokProg s ∧
      nextCursor quoteTokProg s = .ok percProg s ∧
      (availMkt = 0 → stTail = s ∧ pulled = 0) ∧
      (0 < availMkt →
        pulled = stTail.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)) ∧
      startEpochTail cfg epochAcc mktTerminal pulled stTail = .ok () s' ∧
      (StackRoom stTail 57 →
        ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat →
        ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat →
        (dataPtr cfg).toNat + 400 < 2 ^ 64 →
        (dataPtr epochAcc).toNat + 112 < 2 ^ 64 →
        spansDisjoint (dataPtr cfg) 400 (dataPtr epochAcc) 112 →
        (totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧
        (totalPot < minBatch → mktTerminal = true ∧ 0 < totalPot) ∧
        s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) + s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) =
          totalPot ∧
        (mktTerminal = true ∧ (totalPot < minBatch ∨ totalPot = 1) →
          0 < totalPot ∧
          s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
          s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
          ∀ B : Nat, 0 < B →
            epochQuotePaidNat totalPot.toNat B 0 = totalPot.toNat ∧
            epochRolloverNat totalPot.toNat B 0 = 0)) := by
  unfold handleStartEpoch checkRewardCfg at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨n, cfg, ix, progId⟩ := v
  obtain ⟨stTail, pulled, hZ, hP, hT⟩ : ∃ (stTail : SvmState) (pulled : UInt64),
      let mktIsLive := decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
        s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size &&
        s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET
      let mktStatus := if mktIsLive then s.readU8 (dataPtr mkt + MktOff.status) else 0
      let mktTerminal := !mktIsLive || mktStatus == STATUS_RESOLVED
      let availMkt := if mktIsLive then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0
      (availMkt = 0 → stTail = s ∧ pulled = 0) ∧
      (0 < availMkt → pulled = stTail.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)) ∧
      startEpochTail cfg epochAcc mktTerminal pulled stTail = .ok () s' := by
    rcases (do_ite_ok_iff ..).mp h with ⟨hc1, h1⟩ | ⟨hc1, h1⟩
    · svm_symexec h1
      rcases (do_ite_ok_iff ..).mp h1 with ⟨hc2, h2⟩ | ⟨hc2, h2⟩
      · svm_symexec h2
        rcases (do_ite_ok_iff ..).mp h2 with ⟨hAv, h3⟩ | ⟨hAv, h3⟩
        all_goals simp only [hc1, hc2, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.false_or] at h3 ⊢
        · obtain ⟨_, _, hPre, h3⟩ := SymExec.step_bind h3
          cases hPre
          iterate 10 obtain ⟨_, _, _, h3⟩ := SymExec.step_bind h3
          obtain ⟨_, _, hPost, h3⟩ := SymExec.step_bind h3
          cases hPost
          obtain ⟨_, _, hSub, hTail⟩ := SymExec.step_bind h3
          obtain ⟨-, rfl, -, rfl⟩ := (checkedSub64_ok_iff ..).mp hSub
          exact ⟨_, _, fun hz => absurd (hz ▸ hAv) (by decide), fun _ => rfl, hTail⟩
        · exact ⟨s, 0, fun _ => ⟨rfl, rfl⟩, fun hp => absurd hp hAv, h3⟩
      · svm_symexec h2
        dead_market s hc2 h2
    · svm_symexec h1
      dead_market s hc1 h1
  exact ⟨n, cfg, epochAcc, dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault, quoteTokProg, percProg,
    ix, progId, stTail, pulled, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
    hcursor_6, hcursor_7, hcursor_8, hZ, hP, hT, fun ha hb hc hd he hf =>
      startEpoch_pot_tail cfg epochAcc _ _ stTail s' ha hb hc hd he hf hT⟩
end Percolator.Verify.TypedRewardModuleSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardModuleSpecs."
