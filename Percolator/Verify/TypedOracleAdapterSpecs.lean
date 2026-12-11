import Percolator.Core.SimpleOps
import Percolator.OracleAdapter
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedCompanionFixes
import LeanSVM.Verify
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec
open Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts Percolator.OracleAdapter
namespace Percolator.Verify.TypedOracleAdapterSpecs
private theorem unpack_pure (input : Ptr) : PureM (Lifecycle.UpdateOracleAccs.unpack input) :=
  PureM.bind (PeelFrameAuto.instUnpack2 input _).pureM fun _ => PureM.pure _
private theorem pay_rule {m d : UInt64} {w : Bool} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 24)
    (h : applySidePay m w d s = .ok () s') :
    SymFrame (fun x => WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) s s' := by
  by_cases hZ : d = 0
  · simp only [applySidePay, hZ, beq_self_eq_true, ↓reduceIte] at h
    cases h
    exact SymFrame.refl _ _
  unfold applySidePay at h
  cases w <;> svm_symexec +split h using [winnerGainK]
  all_goals first | with_reducible exact hframe | exact hframe.weaken fun _ => Or.symm
private abbrev MktPost (pre post : Market) (np cs : UInt64) : Prop :=
  post.markPrice = np ∧ post.lastOracleSlot = cs ∧ post.realizedPool = pre.realizedPool ∧
    post.insurance = pre.insurance ∧ post.totalPosPnl = pre.totalPosPnl ∧ post.buffer = pre.buffer ∧
    post.rewardAccrued = pre.rewardAccrued ∧ post.insFronted = pre.insFronted ∧ post.oracleAuth = pre.oracleAuth ∧
    post.dex = pre.dex ∧ post.insuranceAuth = pre.insuranceAuth ∧ post.bufferAuth = pre.bufferAuth ∧
    post.rewardRecipient = pre.rewardRecipient
private theorem post_of_frame {m a np cs : UInt64} {s u t s' : SvmState}
    (h8 : s' = u.writeU64 (m + Market.lastOracleSlotOff) cs) (h7 : u = t.writeU64 (m + Market.markPriceOff) np)
    (f : SymFrame (fun x => (((WSpan a 40 x ∨ WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) ∨
      WSpan (m + Market.premiumEwmaOff) 8 x) ∨
      WSpan (m + Market.markPriceOff) 8 x) ∨ WSpan (m + Market.lastOracleSlotOff) 8 x) s s')
    (hv : SpanValid m Market.size) (ha : a.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : MktPost (Market.read s m) (Market.read s' m) np cs := by
  dsimp only [MktPost, Market.read]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> svm_frame_close
theorem core_op4_oracle_auth_and_clamp (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : handleUpdateOracle input s = .ok () s') : ∃ mkt oracleAuth ix progId,
    Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
    s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧ (Market.read s (dataPtr mkt)).oracleAuth =
    readPubkey s (keyPtr oracleAuth) ∧ (SpanValid (dataPtr mkt) Market.size →
        let mData := dataPtr mkt
        let pre := Market.read s mData
        let post := Market.read s' mData
        ∃ newPrice eff, post.lastOracleSlot = s.slot ∧ pre.lastOracleSlot < s.slot ∧ post.markPrice = newPrice ∧
          0 < newPrice ∧ newPrice ≤ MAX_PRICE ∧ eff ≤ pre.maxMoveBps ∧
          eff = (if s.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1
                 then pre.maxMoveBps >>> 1 else pre.maxMoveBps) ∧
          ((pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) ∨
            (let diff := if newPrice ≥ pre.markPrice then newPrice - pre.markPrice
                         else pre.markPrice - newPrice
             diff.toNat ≤ (pre.markPrice.toNat * eff.toNat) / BPS_DEN.toNat)) ∧
          post.realizedPool = pre.realizedPool ∧ post.insurance = pre.insurance ∧ post.totalPosPnl = pre.totalPosPnl ∧
          post.buffer = pre.buffer ∧ post.rewardAccrued = pre.rewardAccrued ∧ post.insFronted = pre.insFronted ∧
          post.oracleAuth = pre.oracleAuth ∧ post.dex = pre.dex ∧ post.insuranceAuth = pre.insuranceAuth ∧
          post.bufferAuth = pre.bufferAuth ∧ post.rewardRecipient = pre.rewardRecipient) := by
  rcases bind_pureM_ok (unpack_pure input) h with ⟨⟨mkt, oracleAuth, ix, progId⟩, hUn, h⟩
  simp only [Market.get_status, Market.require_oracleAuth] at h
  svm_peel_ext_all h
  refine ⟨mkt, oracleAuth, ix, progId, hUn, by assumption, by simpa [Market.read] using hg, fun hv => ?_⟩
  svm_symexec h using [Percolator.Core.Kernels.getClockSlot]
  have hsl : s₂.readU64 (a + 0) = s.slot := by
    rcases hclock_1 with ⟨ha0, -⟩ | ⟨-, -, -, -, h5, -⟩
    · exact absurd (ha.symm.trans ha0) hNe
    · rw [UInt64.add_zero, h5, hs₁, withStackSp_slot]
  have hp : Market.read s₂ (dataPtr mkt) = Market.read s (dataPtr mkt) := by svm_frame_close
  have ha : a.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  have hgt : (Market.read s (dataPtr mkt)).lastOracleSlot < s.slot := by
    rw [← hp, ← hsl]
    exact hreq_1
  have g : MktPost (Market.read s (dataPtr mkt)) (Market.read s' (dataPtr mkt))
      (s₂.readU64 (ix.ptr + 1)) (s₂.readU64 (a + 0)) := by
    svm_symexec +split h using [pay_rule]
    all_goals first
      | exact post_of_frame ‹_› ‹_› hframe hv ha hHi
      | exact post_of_frame ‹_› ‹_› (hframe.weaken fun _ => Or.imp_left (Or.imp_left (Or.imp_left Or.inl))) hv ha hHi
  refine ⟨s₂.readU64 (ix.ptr + 1), _, g.2.1.trans hsl, hgt, g.1, hreq_2.1, hreq_2.2, ?_, rfl, ?_, g.2.2⟩
  · split
    · exact UInt64.le_iff_toNat_le.mpr ((UInt64ArithAuto.toNat_shiftRight ..).symm ▸ Nat.div_le_self ..)
    · exact UInt64.le_refl _
  rcases (DoStep.do_ite_ok_iff ..).mp h with ⟨hE, -⟩ | ⟨-, h⟩
  · left
    rw [← hp]
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    exact ⟨hE.1.1.1, hE.1.1.2, hE.1.2, hE.2⟩
  right
  svm_symexec h
  rw [← hp, ← hsl]
  have hd := UInt64.le_iff_toNat_le.mp hreq_3
  simp only [Market.read, beq_iff_eq]
  exact Nat.le_trans hd (Nat.le_of_eq (by congr 1))
theorem oracleAdapter_crank_respects_pin_and_auth (input : Ptr) (s s' : SvmState)
    (h : handleCrank input s = .ok () s') :
    ∃ n adp ix progId mkt feed orac perc aData curSlot curTs s1 feedType flags,
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ nextCursor adp s = .ok mkt s ∧ nextCursor mkt s =
    .ok feed s ∧ nextCursor feed s = .ok orac s ∧ nextCursor orac s = .ok perc s ∧ aData = dataPtr adp ∧
    readPubkey s (keyPtr perc) = readPubkey s (aData + AdpOff.percProg) ∧ readPubkey s (keyPtr mkt) =
    readPubkey s (aData + AdpOff.market) ∧ getClockSlotAndTs s = .ok (curSlot, curTs) s1 ∧ feedType =
    s1.readU8 (aData + AdpOff.feedType) ∧ flags = s1.readU8 (aData + AdpOff.flags) ∧ (feedType = FEED_PYTH_V2 →
    (flags &&& FLAG_PIN_FID) ≠ 0 → readPubkey s1 (dataPtr feed + PythOff.feedId) =
    readPubkey s1 (aData + AdpOff.feedId)) := by
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  svm_symexec h
  obtain ⟨⟨curSlot, curTs⟩, s1, hClk, h⟩ := step_bind h
  svm_symexec h
  obtain ⟨pr, _, hP, _⟩ := step_bind h
  refine ⟨n, adp, ix, progId, mkt, feed, oracAuthPda, percProg, dataPtr adp, curSlot, curTs, s1, _, _,
    hParse, hcursor, hcursor_1, hcursor_2, hcursor_3, rfl, by assumption, by assumption, hClk, rfl, rfl,
    fun hty hnz => ?_⟩
  rw [hty, (bne_iff_ne).mpr hnz] at hP
  unfold parseOracleFeed at hP
  svm_symexec +split hP
  all_goals first | assumption | exact absurd hc (by decide)
private theorem or_pin_stable (f o : UInt8) (ho : (o &&& FLAG_PIN_FID) = 0) :
    ((f ||| o) &&& FLAG_PIN_FID) = (f &&& FLAG_PIN_FID) := by
  apply UInt8.toBitVec_inj.mp
  have hb := by simpa [UInt8.toBitVec_and] using congrArg UInt8.toBitVec ho
  simp [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.and_or_distrib_right, hb]
private abbrev Out (aData pK mK : Ptr) (ft fl : UInt8) (s s' : SvmState) : Prop :=
  s'.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER ∧ s'.readU8 (aData + AdpOff.feedType) = ft ∧
    readPubkey s' (aData + AdpOff.percProg) = readPubkey s pK ∧ readPubkey s' (aData + AdpOff.market) =
    readPubkey s mK ∧ (s'.readU8 (aData + AdpOff.flags) &&& FLAG_PIN_FID) = (fl &&& FLAG_PIN_FID) ∧
    readPubkey s' (aData + AdpOff.feedId) = readPubkey s (aData + AdpOff.feedId)
private theorem Out.pre {aData pK mK : Ptr} {ft fl fl' : UInt8} {s s1 s' : SvmState} (o : Out aData pK mK ft fl' s1 s')
    (hp : readPubkey s1 pK = readPubkey s pK) (hm : readPubkey s1 mK = readPubkey s mK)
    (hf : readPubkey s1 (aData + AdpOff.feedId) = readPubkey s (aData + AdpOff.feedId))
    (hfl : (fl' &&& FLAG_PIN_FID) = (fl &&& FLAG_PIN_FID)) : Out aData pK mK ft fl s s' :=
  ⟨o.1, o.2.1, o.2.2.1.trans hp, o.2.2.2.1.trans hm, o.2.2.2.2.1.trans hfl, o.2.2.2.2.2.trans hf⟩
private theorem commit_ok {fl pdaBump feedType qFeedType : UInt8} {aData : Ptr} {percProg mkt feed : AccountView}
  {maxFeedAge maxConfBps fundBpsStep : UInt64} {s s' : SvmState} (hv : SpanValid aData AdpOff.hybridSize)
  (hDP : spansDisjoint aData AdpOff.hybridSize (keyPtr percProg) 32)
  (hDM : spansDisjoint aData AdpOff.hybridSize (keyPtr mkt) 32)
  (hNP : (keyPtr percProg).toNat + 32 ≤ 2 ^ 64) (hNM : (keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (h : (do
      storeU32 aData AdpOff.magic MAGIC_ADAPTER
      storeU8  aData AdpOff.pdaBump pdaBump
      storeU8  aData AdpOff.feedType feedType
      storeU8  aData AdpOff.quoteFeedType qFeedType
      storeU8  aData AdpOff.flags fl
      pubkeyCopy (aData + AdpOff.percProg)    (keyPtr percProg)
      pubkeyCopy (aData + AdpOff.market)      (keyPtr mkt)
      pubkeyCopy (aData + AdpOff.feedAccount) (keyPtr feed)
      pubkeyCopy (aData + AdpOff.feedOwner)   (ownerPtr feed)
      storeU64 aData AdpOff.maxFeedAge        maxFeedAge
      storeU64 aData AdpOff.maxConfBps        maxConfBps
      storeU64 aData AdpOff.fundingBpsPerStep fundBpsStep) s = .ok () s') :
    Out aData (keyPtr percProg) (keyPtr mkt) feedType fl s s' := by
  svm_symexec h
  refine ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close, ?_, by svm_frame_close⟩
  rw [show s'.readU8 (aData + AdpOff.flags) = fl by svm_frame_close]
private theorem pin_after_zero {k : Unit → UInt8 → SolanaM Unit} {d prog market src n : Ptr}
    {ty : UInt8} {s t : SvmState} {c : Prop} [Decidable c]
    (hv : SpanValid d AdpOff.hybridSize) (dp : spansDisjoint d AdpOff.hybridSize prog 32)
    (dm : spansDisjoint d AdpOff.hybridSize market 32) (df : spansDisjoint d AdpOff.hybridSize src 32)
    (np : prog.toNat + 32 ≤ 2 ^ 64) (nm : market.toNat + 32 ≤ 2 ^ 64) (nf : src.toNat + 32 ≤ 2 ^ 64)
    (words : n.toNat * 8 ≤ AdpOff.hybridSize.toNat)
    (quoted : ∀ {fl u}, k () fl u = .ok () t → Out d prog market ty fl u t)
    (h : (CPI.zeroWords d 0 n >>= fun _ => if c then
      pubkeyCopy (d + AdpOff.feedId) src >>= fun u => k u (0 ||| FLAG_PIN_FID) else k () 0) s = .ok () t) :
    t.readU32 (d + AdpOff.magic) = MAGIC_ADAPTER ∧ t.readU8 (d + AdpOff.feedType) = ty ∧
    readPubkey t (d + AdpOff.percProg) = readPubkey s prog ∧ readPubkey t (d + AdpOff.market) = readPubkey s market ∧
    ((t.readU8 (d + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 → readPubkey t (d + AdpOff.feedId) = readPubkey s src) := by
  svm_symexec +split h
  all_goals
    obtain ⟨magic, kind, progKey, marketKey, flags, feedId⟩ := quoted h
    refine ⟨magic, kind, progKey.trans (by svm_frame_close), marketKey.trans (by svm_frame_close), fun pin => ?_⟩
    first | exact feedId.trans (by svm_frame_close) | exact absurd (flags ▸ pin) (by decide)
private theorem adapterWords_le (len : UInt64) (h : validAdapterSize len = true) :
    (len >>> 3).toNat * 8 ≤ AdpOff.hybridSize.toNat := by
  simp only [validAdapterSize, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> decide
theorem oracleAdapter_init_pins_feed_and_market (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s = .ok () s') :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (admin perc mkt : AccountView) (aData : Ptr) (feedType : UInt8),
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ nextCursor adp s = .ok admin s ∧ nextCursor admin s =
    .ok perc s ∧ nextCursor perc s = .ok mkt s ∧ aData = dataPtr adp ∧ feedType = s.readU8 (ix.ptr + 2) ∧
    (SpanValid aData AdpOff.hybridSize → spansDisjoint aData AdpOff.hybridSize (keyPtr perc) 32 →
    spansDisjoint aData AdpOff.hybridSize (keyPtr mkt) 32 → spansDisjoint aData AdpOff.hybridSize (ix.ptr + 28) 32 →
    (keyPtr perc).toNat + 32 ≤ 2 ^ 64 → (keyPtr mkt).toNat + 32 ≤ 2 ^ 64 → (ix.ptr + 28).toNat + 32 ≤ 2 ^ 64 →
    s'.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER ∧ s'.readU8 (aData + AdpOff.feedType) = feedType ∧
    readPubkey s' (aData + AdpOff.percProg) = readPubkey s (keyPtr perc) ∧ readPubkey s' (aData + AdpOff.market) =
    readPubkey s (keyPtr mkt) ∧ ((s'.readU8 (aData + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 →
    readPubkey s' (aData + AdpOff.feedId) = readPubkey s (ix.ptr + 28))) := by
  obtain ⟨⟨n, adp, ix, progId⟩, hp, h⟩ := step_parseIxOnly h
  svm_symexec h
  refine ⟨n, adp, ix, progId, admin, percProg, mkt, _, _, hp, hcursor, hcursor_1, hcursor_2,
    rfl, rfl, fun hv dp dm df np nm nf => ?_⟩
  extract_lets data idle stamp ewma quote pinned at h
  let good (k : Unit → UInt8 → SolanaM Unit) := ∀ {fl u}, k () fl u = .ok () s' →
    Out adp.dataPtr (keyPtr percProg) (keyPtr mkt) (s.readU8 (ix.ptr + 2)) fl u s'
  have extend : (good stamp → good ewma) ∧ (good ewma → good quote) := by
    constructor <;> intro previous fl u run
    case' left =>
      dsimp only [ewma, data] at run
    case' right =>
      dsimp only [quote, data] at run
    all_goals
      svm_symexec +split run
      all_goals
        apply (previous run).pre (s := u) (by svm_frame_close) (by svm_frame_close) (by svm_frame_close)
        first | rfl | exact or_pin_stable _ _ (by decide)
              | exact (or_pin_stable _ _ (by decide)).trans (or_pin_stable _ _ (by decide))
  have quoted : good quote := extend.2 (extend.1 (fun {_ _} run => commit_ok hv dp dm np nm run))
  split at h
  all_goals try svm_peel_ext_all h
  all_goals exact pin_after_zero (c := ix.len ≥ 60) hv dp dm df np nm nf (adapterWords_le _ ‹_›) quoted h
theorem oracleAdapter_init_pythV2_rejects_zero_feedId (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s = .ok () s') :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr), Input.parseIxOnly input s =
    .ok (n, adp, ix, progId) s ∧ (ix.len ≥ 60 → s.readU8 (ix.ptr + 2) = FEED_PYTH_V2 → (s.readU64 (ix.ptr + 28) |||
    s.readU64 (ix.ptr + 36) ||| s.readU64 (ix.ptr + 44) ||| s.readU64 (ix.ptr + 52)) ≠ 0) := by
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  svm_symexec h
  refine ⟨n, adp, ix, progId, hParse, fun hLen hPyth => ?_⟩
  rw [ite_eq_left (by simp [hLen, hPyth])] at h
  svm_peel_ext_all h
  assumption
theorem oracleAdapter_init_maxFeedAge_capped (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s =
    .ok () s') : ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr), Input.parseIxOnly input s =
    .ok (n, adp, ix, progId) s ∧ 1 ≤ s.readU64 (ix.ptr + 4) ∧ s.readU64 (ix.ptr + 4) ≤ MAX_ORACLE_STALENESS := by
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  svm_symexec h
  exact ⟨n, adp, ix, progId, hParse, (show (_ ∧ _) ∧ _ from ‹_›).1.1⟩

/-- `crankStep` (Op 5 shared step) pins the feed: all its reads happen at its entry state `s`. -/
private theorem crankStep_pin (adp percProg qPrev qOkW ctx : UInt64) (s t : SvmState)
    (h : crankStep adp percProg qPrev qOkW ctx s = .ok () t) :
    ∃ mkt feed, nextCursor adp s = .ok mkt s ∧ nextCursor mkt s = .ok feed s ∧
    (s.readU8 (dataPtr adp + AdpOff.feedType) = FEED_PYTH_V2 →
      (s.readU8 (dataPtr adp + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 →
      readPubkey s (dataPtr feed + PythOff.feedId) = readPubkey s (dataPtr adp + AdpOff.feedId)) := by
  unfold crankStep at h
  svm_symexec h
  obtain ⟨pr, _, hP, _⟩ := step_bind h
  refine ⟨mkt, feed, hcursor, hcursor_1, fun hty hnz => ?_⟩
  rw [hty, (bne_iff_ne).mpr hnz] at hP
  unfold parseOracleFeed at hP
  svm_symexec +split hP
  all_goals first | assumption | exact absurd hc (by decide)

/-- What a successful Op 5 group has checked at its entry state `s`: four accounts present,
    non-duplicate markers, adapter owned by the running program, magic, `percProg` and market bound to the
    adapter, and the Pyth feed id pinned when the adapter says so (the Op 5 analogue of the facts in
    `oracleAdapter_crank_respects_pin_and_auth`). -/
def GroupPinAuth (percProg : AccountView) (progId rem adp : UInt64) (s : SvmState) : Prop :=
    ∃ mkt feed orac, 4 ≤ rem ∧ nextCursor adp s = .ok mkt s ∧ nextCursor mkt s = .ok feed s ∧
    nextCursor feed s = .ok orac s ∧
    s.readU8 adp = ABI.nonDupMarker ∧ s.readU8 mkt = ABI.nonDupMarker ∧
    s.readU8 feed = ABI.nonDupMarker ∧ s.readU8 orac = ABI.nonDupMarker ∧
    readPubkey s (ownerPtr adp) = readPubkey s progId ∧
    s.readU32 (dataPtr adp + AdpOff.magic) = MAGIC_ADAPTER ∧
    readPubkey s (keyPtr percProg) = readPubkey s (dataPtr adp + AdpOff.percProg) ∧
    readPubkey s (keyPtr mkt) = readPubkey s (dataPtr adp + AdpOff.market) ∧
    (s.readU8 (dataPtr adp + AdpOff.feedType) = FEED_PYTH_V2 →
      (s.readU8 (dataPtr adp + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 →
      readPubkey s (dataPtr feed + PythOff.feedId) = readPubkey s (dataPtr adp + AdpOff.feedId))

/-- `sysSha256` that returns `.ok 0 t` leaves the FIPS 180-4 digest of the `valsLen` slices described at
    `valsPtr` (read at the entry state `s`) in the 32 bytes at `resultPtr`. -/
private theorem sha_ok_bytes (v n r : UInt64) (s t : SvmState) (h : sysSha256 v n r s = .ok 0 t)
    (hnw : r.toNat + 32 ≤ 2 ^ 64) : t.readBytes r 32 = Sha256.hash (s.readSliceVec v n.toNat) := by
  unfold sysSha256 at h
  split at h
  · cases h
  · simp only [SvmStep.ok.injEq, true_and] at h
    subst h
    have hl := Sha256.hash_length (s.readSliceVec v n.toNat)
    have := SvmState.readBytes_writeBytes_same s r (Sha256.hash (s.readSliceVec v n.toNat)) (by omega)
    rwa [hl] at this

private theorem lit_toNat8 : (8 : UInt64).toNat = 8 := rfl
private theorem lit_toNat4 : (4 : UInt64).toNat = 4 := rfl

/-- A 64-bit store at `b` leaves a 32-bit read at a disjoint, non-wrapping `a` unchanged. -/
private theorem r32_w64 (x : SvmState) (a b v : UInt64) (h : a.toNat + 4 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) : (x.writeU64 b v).readU32 a = x.readU32 a :=
  readU32_eq_of_memEqRange ha (fun y hy => mem_writeU64_outside_span x b y v hb (by
    intro hy2; unfold inSpan at hy hy2; rw [lit_toNat4] at hy; rw [lit_toNat8] at hy2; omega))

private theorem r32_w8 (x : SvmState) (a b : UInt64) (v : UInt8) (h : a.toNat + 4 ≤ b.toNat ∨ b.toNat + 1 ≤ a.toNat)
    (ha : a.toNat + 4 ≤ 2 ^ 64) : (x.writeU8 b v).readU32 a = x.readU32 a :=
  readU32_eq_of_memEqRange ha (fun y hy => mem_writeU8_outside x b y v (by
    intro hy2; unfold inSpan at hy hy2; rw [lit_toNat4] at hy; have : (1 : UInt64).toNat = 1 := rfl
    rw [this] at hy2; omega))

private theorem r8_w64 (x : SvmState) (a b v : UInt64) (h : a.toNat + 1 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (hb : b.toNat + 8 ≤ 2 ^ 64) : (x.writeU64 b v).readU8 a = x.readU8 a :=
  readU8_eq_of_memEqRange (fun y hy => mem_writeU64_outside_span x b y v hb (by
    intro hy2; unfold inSpan at hy hy2; have : (1 : UInt64).toNat = 1 := rfl
    rw [this] at hy; rw [lit_toNat8] at hy2; omega))

private theorem r8_w8 (x : SvmState) (a b : UInt64) (v : UInt8) (h : a.toNat ≠ b.toNat) :
    (x.writeU8 b v).readU8 a = x.readU8 a :=
  readU8_writeU8_ne x b a v (fun e => h (by rw [e]))

private theorem hv_readback (x : SvmState) (hv v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : UInt64) (hNW : hv.toNat + 80 ≤ 2 ^ 64) :
    let t := (((((((((x.writeU64 (hv + 0) v0).writeU64 (hv + 8) v1).writeU64 (hv + 16) v2).writeU64 (hv + 24) v3).writeU64
      (hv + 32) v4).writeU64 (hv + 40) v5).writeU64 (hv + 48) v6).writeU64 (hv + 56) v7).writeU64 (hv + 64) v8).writeU64
      (hv + 72) v9
    t.readU64 (hv + 0) = v0 ∧ t.readU64 (hv + 8) = v1 ∧ t.readU64 (hv + 16) = v2 ∧ t.readU64 (hv + 24) = v3 ∧
    t.readU64 (hv + 32) = v4 ∧ t.readU64 (hv + 40) = v5 ∧ t.readU64 (hv + 48) = v6 ∧ t.readU64 (hv + 56) = v7 ∧
    t.readU64 (hv + 64) = v8 ∧ t.readU64 (hv + 72) = v9 := by
  intro t
  have r : ∀ (a b : UInt64) (v : UInt64) (y : SvmState), FieldSpan.disjoint ⟨a, 8⟩ ⟨b, 8⟩ = true →
      hv.toNat + a.toNat + 8 ≤ 2 ^ 64 → hv.toNat + b.toNat + 8 ≤ 2 ^ 64 →
      (y.writeU64 (hv + b) v).readU64 (hv + a) = y.readU64 (hv + a) :=
    fun a b v y hd ha hb => readU64_writeU64_field_disj y hv a b v hd ha hb
  have n0 : (0 : UInt64).toNat = 0 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n48 : (48 : UInt64).toNat = 48 := rfl
  have n56 : (56 : UInt64).toNat = 56 := rfl
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [t]
    rw [r 0 72 _ _ (by decide) (by omega) (by omega), r 0 64 _ _ (by decide) (by omega) (by omega), r 0 56 _ _ (by decide) (by omega) (by omega), r 0 48 _ _ (by decide) (by omega) (by omega), r 0 40 _ _ (by decide) (by omega) (by omega), r 0 32 _ _ (by decide) (by omega) (by omega), r 0 24 _ _ (by decide) (by omega) (by omega), r 0 16 _ _ (by decide) (by omega) (by omega), r 0 8 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [r 8 72 _ _ (by decide) (by omega) (by omega), r 8 64 _ _ (by decide) (by omega) (by omega), r 8 56 _ _ (by decide) (by omega) (by omega), r 8 48 _ _ (by decide) (by omega) (by omega), r 8 40 _ _ (by decide) (by omega) (by omega), r 8 32 _ _ (by decide) (by omega) (by omega), r 8 24 _ _ (by decide) (by omega) (by omega), r 8 16 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [r 16 72 _ _ (by decide) (by omega) (by omega), r 16 64 _ _ (by decide) (by omega) (by omega), r 16 56 _ _ (by decide) (by omega) (by omega), r 16 48 _ _ (by decide) (by omega) (by omega), r 16 40 _ _ (by decide) (by omega) (by omega), r 16 32 _ _ (by decide) (by omega) (by omega), r 16 24 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [r 24 72 _ _ (by decide) (by omega) (by omega), r 24 64 _ _ (by decide) (by omega) (by omega), r 24 56 _ _ (by decide) (by omega) (by omega), r 24 48 _ _ (by decide) (by omega) (by omega), r 24 40 _ _ (by decide) (by omega) (by omega), r 24 32 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [r 32 72 _ _ (by decide) (by omega) (by omega), r 32 64 _ _ (by decide) (by omega) (by omega), r 32 56 _ _ (by decide) (by omega) (by omega), r 32 48 _ _ (by decide) (by omega) (by omega), r 32 40 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [r 40 72 _ _ (by decide) (by omega) (by omega), r 40 64 _ _ (by decide) (by omega) (by omega), r 40 56 _ _ (by decide) (by omega) (by omega), r 40 48 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [r 48 72 _ _ (by decide) (by omega) (by omega), r 48 64 _ _ (by decide) (by omega) (by omega), r 48 56 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [r 56 72 _ _ (by decide) (by omega) (by omega), r 56 64 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [r 64 72 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    exact SvmState.readU64_writeU64_same _ _ _

private theorem r64_w64 (x : SvmState) (a b v : UInt64) (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) : (x.writeU64 b v).readU64 a = x.readU64 a :=
  readU64_eq_of_memEqRange ha (fun y hy => mem_writeU64_outside_span x b y v hb (by
    intro hy2; unfold inSpan at hy hy2; rw [lit_toNat8] at hy hy2; omega))

private theorem r64_w32 (x : SvmState) (a b : UInt64) (v : UInt32) (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 4 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 4 ≤ 2 ^ 64) : (x.writeU32 b v).readU64 a = x.readU64 a :=
  readU64_eq_of_memEqRange ha (fun y hy => mem_writeU32_outside x b y v hb (by
    intro hy2; unfold inSpan at hy hy2; rw [lit_toNat8] at hy; rw [lit_toNat4] at hy2; omega))

private theorem r64_w8 (x : SvmState) (a b : UInt64) (v : UInt8) (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 1 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) : (x.writeU8 b v).readU64 a = x.readU64 a :=
  readU64_eq_of_memEqRange ha (fun y hy => mem_writeU8_outside x b y v (by
    intro hy2; unfold inSpan at hy hy2; rw [lit_toNat8] at hy; have : (1 : UInt64).toNat = 1 := rfl
    rw [this] at hy2; omega))

/-- A step whose memory footprint is `[b, b + len)` leaves a 64-bit read at a disjoint `a` unchanged. -/
private theorem keep64 {y z : SvmState} {a b : UInt64} {len : Nat}
    (hf : ∀ x : UInt64, ¬ inSpanNat b len x → z.mem x = y.mem x) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + len ≤ a.toNat) : z.readU64 a = y.readU64 a :=
  readU64_eq_of_memEqRange ha (fun x hx => hf x (by
    intro h2; unfold inSpan at hx; unfold inSpanNat at h2; rw [lit_toNat8] at hx; omega))

private theorem r8_w32 (x : SvmState) (a b : UInt64) (v : UInt32)
    (h : a.toNat + 1 ≤ b.toNat ∨ b.toNat + 4 ≤ a.toNat) (hb : b.toNat + 4 ≤ 2 ^ 64) :
    (x.writeU32 b v).readU8 a = x.readU8 a :=
  readU8_eq_of_memEqRange (fun y hy => mem_writeU32_outside x b y v hb (by
    intro hy2; unfold inSpan at hy hy2; rw [lit_toNat4] at hy2; have : (1 : UInt64).toNat = 1 := rfl
    rw [this] at hy; omega))

/-- The adapter's data lies above the whole batch buffer `[buf, buf + 2112)` and its `328` bytes do not wrap
    (a stack buffer sits below the input accounts). Premise of the frame facts about adapter bytes. -/
def AdpAbove (buf adp : UInt64) : Prop :=
  buf.toNat + 2112 ≤ (dataPtr adp).toNat ∧ (dataPtr adp).toNat + 328 ≤ 2 ^ 64

section OpFrame
theorem oa_scale_pure (a b : UInt64) : PureM (scaleU64ToE6 a b) := by
  unfold scaleU64ToE6; exact SvmPeel.PureOp.pureM
theorem oa_scaleCeil_pure (a b : UInt64) : PureM (scaleU64ToE6Ceil a b) := by
  letI : SvmPeel.PureOp (scaleU64ToE6 a b) := ⟨oa_scale_pure a b⟩
  unfold scaleU64ToE6Ceil; exact SvmPeel.PureOp.pureM
theorem oa_div128_pure (a b c : UInt64) : PureM (divU128By64 a b c) := by
  unfold divU128By64; exact SvmPeel.PureOp.pureM
theorem oa_div128Ceil_pure (a b c : UInt64) : PureM (divU128By64Ceil a b c) := by
  letI : SvmPeel.PureOp (divU128By64 a b c) := ⟨oa_div128_pure a b c⟩
  unfold divU128By64Ceil; exact SvmPeel.PureOp.pureM
theorem oa_scale128_pure (a b c : UInt64) : PureM (scaleU128ToE6 a b c) := by
  letI : SvmPeel.PureOp (divU128By64 a b (pow10Loop 1 (c - 6))) := ⟨oa_div128_pure _ _ _⟩
  letI : SvmPeel.PureOp (scaleU64ToE6 b c) := ⟨oa_scale_pure _ _⟩
  unfold scaleU128ToE6; exact SvmPeel.PureOp.pureM
local instance (a b : UInt64) : SvmPeel.PureOp (scaleU64ToE6 a b) := ⟨oa_scale_pure a b⟩
local instance (a b : UInt64) : SvmPeel.PureOp (scaleU64ToE6Ceil a b) := ⟨oa_scaleCeil_pure a b⟩
local instance (a b c : UInt64) : SvmPeel.PureOp (scaleU128ToE6 a b c) := ⟨oa_scale128_pure a b c⟩
local instance (a b c : UInt64) : SvmPeel.PureOp (divU128By64 a b c) := ⟨oa_div128_pure a b c⟩
local instance (a b c : UInt64) : SvmPeel.PureOp (divU128By64Ceil a b c) := ⟨oa_div128Ceil_pure a b c⟩
theorem oa_parse_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8) (pf stl : Bool) (ma cs ct : UInt64) (s t : SvmState) (r)
    (h : parseOracleFeed feed a b c ft pf stl ma cs ct s = .ok r t) : t = s := by
  unfold parseOracleFeed at h
  svm_symexec +split h
  all_goals first | exact hpost | (simp [SolanaM.fail] at h; done) | exact (SvmPeel.PureOp.pureM : PureM _) _ _ _ h
theorem oa_prep_pure (adp mkt feed percProg : AccountView) (adpLen curSlot : UInt64) (feedType : UInt8)
    (baseValid : Bool) : PureM (prepareHybridBase adp mkt feed percProg adpLen curSlot feedType baseValid) :=
  Percolator.Verify.TypedCompanionFixes.prepareHybridBase_pure _ _ _ _ _ _ _ _
@[local svm_symexec_rule]
theorem oa_step_parse {β : Type} {feed : AccountView} {a b c : Ptr} {ft : UInt8} {pf stl : Bool} {ma cs ct : UInt64}
    {k : UInt64 × UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (h : (parseOracleFeed feed a b c ft pf stl ma cs ct >>= k) s = .ok r t) : ∃ x, k x s = .ok r t := by
  obtain ⟨x, mid, run, rest⟩ := (bind_ok_iff ..).mp h
  have := oa_parse_pure _ _ _ _ _ _ _ _ _ _ _ _ _ run
  subst this
  exact ⟨x, rest⟩
@[local svm_symexec_rule]
theorem oa_step_prep {β : Type} {adp mkt feed percProg : AccountView} {adpLen curSlot : UInt64} {ft : UInt8}
    {bv : Bool} {k : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (h : (prepareHybridBase adp mkt feed percProg adpLen curSlot ft bv >>= k) s = .ok r t) : ∃ x, k x s = .ok r t := by
  obtain ⟨x, mid, run, rest⟩ := (bind_ok_iff ..).mp h
  have := oa_prep_pure _ _ _ _ _ _ _ _ _ _ _ run
  subst this
  exact ⟨x, rest⟩
theorem oa_ccs_frame (a b c d e f g : UInt64) (x : Bool) (s t : SvmState) (r)
    (hroom : 24 ≤ s.stackSp.toNat)
    (h : computeCrankStep a b c d e f g x s = .ok r t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 24 := by
  unfold computeCrankStep at h
  svm_symexec +split h
  all_goals first
    | (subst hpost; exact ⟨SymFrame.refl _ _, MathSpecs.StackStep.refl _ _⟩)
    | exact ⟨hframe, by unfold MathSpecs.StackStep at hstack ⊢; omega⟩
@[local svm_symexec_rule]
theorem oa_step_ccs {β : Type} {a b c d e f g : UInt64} {x : Bool} {k : UInt64 × UInt8 × UInt64 → SolanaM β} {r : β}
    {s t : SvmState} (room : 24 ≤ s.stackSp.toNat)
    (h : (computeCrankStep a b c d e f g x >>= k) s = .ok r t) :
    ∃ mid, SymFrame (fun _ => False) s mid ∧ MathSpecs.StackStep s mid 24 ∧ ∃ v, k v mid = .ok r t := by
  obtain ⟨v, mid, run, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨h1, h2⟩ := oa_ccs_frame _ _ _ _ _ _ _ _ _ _ _ room run
  exact ⟨mid, h1, h2, v, rest⟩
theorem oa_wspan_in (ctx o : UInt64) (n : Nat) (x : UInt64) (hc : ctx.toNat + o.toNat + n ≤ 2 ^ 64)
    (h : WSpan (ctx + o) n x) : inSpanNat ctx (o.toNat + n) x := by
  unfold WSpan at h
  unfold inSpanNat
  rw [UInt64.toNat_add] at h
  have := x.toNat_lt
  have := o.toNat_lt
  have := ctx.toNat_lt
  omega
theorem oa_crankStep_frame (adp percProg qPrev qOkW ctx : UInt64) (s t : SvmState)
    (hroom : 64 ≤ s.stackSp.toNat) (hctx : ctx.toNat + 64 ≤ 2 ^ 64)
    (h : crankStep adp percProg qPrev qOkW ctx s = .ok () t) :
    SymFrame (fun x => WSpan (dataPtr adp + AdpOff.ewmaPrice) 8 x ∨ inSpanNat ctx 64 x) s t ∧
    s.stackSp.toNat ≤ t.stackSp.toNat + 56 := by
  unfold crankStep at h
  svm_symexec +split h
  all_goals refine ⟨hframe.weaken (fun x hx => ?_), by unfold MathSpecs.StackStep at hstack; omega⟩
  all_goals
    have := x.toNat_lt
    have := ctx.toNat_lt
    unfold WSpan at hx
    unfold WSpan inSpanNat
    simp only [UInt64.toNat_add, UInt64.reduceToNat] at hx ⊢
    omega



/-- Where one Op 5 group writes: the Op 27 record, metas and infos area, the context, hash and digest
    areas, the slot's own seed tag, bump and adapter key words, and three adapter words. -/
def GroupFoot (buf : UInt64) (adp : UInt64) (j : Nat) (x : UInt64) : Prop :=
  WSpan (dataPtr adp + AdpOff.ewmaPrice) 8 x ∨ WSpan (dataPtr adp + AdpOff.lastValidBaseSlot) 8 x ∨
  WSpan (dataPtr adp + AdpOff.lastBaseId) 8 x ∨
  (buf.toNat + 40 ≤ x.toNat ∧ x.toNat < buf.toNat + 1192) ∨
  (buf.toNat + 1768 ≤ x.toNat ∧ x.toNat < buf.toNat + 2112) ∨
  (buf.toNat + 1320 + 56 * j ≤ x.toNat ∧ x.toNat < buf.toNat + 1320 + 56 * j + 5) ∨
  (buf.toNat + 1344 + 56 * j ≤ x.toNat ∧ x.toNat < buf.toNat + 1352 + 56 * j)

theorem oa_sp_w64 (x : SvmState) (p v : UInt64) : (x.writeU64 p v).stackSp = x.stackSp := rfl
theorem oa_sp_w32 (x : SvmState) (p : UInt64) (v : UInt32) : (x.writeU32 p v).stackSp = x.stackSp := rfl
theorem oa_sp_w8 (x : SvmState) (p : UInt64) (v : UInt8) : (x.writeU8 p v).stackSp = x.stackSp := rfl
theorem oa_sha_frame (v n r : UInt64) (s t : SvmState) (h : sysSha256 v n r s = .ok 0 t)
    (hnw : r.toNat + 32 ≤ 2 ^ 64) : SymFrame (inSpanNat r 32) s t ∧ t.stackSp = s.stackSp := by
  unfold sysSha256 at h
  split at h
  · cases h
  · simp only [SvmStep.ok.injEq, true_and] at h
    subst h
    have hl := Sha256.hash_length (s.readSliceVec v n.toNat)
    refine ⟨SymFrame.of_memEqOutside (R := inSpanNat r 32) (fun x hx => ?_) (fun x hx => Or.inr hx) ?_ ?_, rfl⟩
    · exact SvmState.writeBytes_mem_outside s r _ x (by rw [hl]; exact hnw) (by
        rw [hl]; unfold inSpanNat at hx
        have : (32 : UInt64).toNat = 32 := rfl
        omega)
    · exact Nat.le_refl _
    · rfl
theorem oa_ws_nat (a : UInt64) (n : Nat) (x : UInt64) (hno : a.toNat + n ≤ 2 ^ 64) (h : WSpan a n x) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  unfold WSpan at h
  have := x.toNat_lt
  have := a.toNat_lt
  omega

theorem oa_foot_sub (buf adp i : UInt64) (hNW : buf.toNat + 2112 ≤ 2 ^ 64) (x : UInt64)
    (hx : ((((WSpan (dataPtr adp + AdpOff.ewmaPrice) 8 x ∨ inSpanNat (buf + CM_CTX) 64 x) ∨ (((((((((((((((((((WSpan (buf + CM_DATA + 1 + 17 * (i &&& 7) + 0) 8 x ∨ WSpan (buf + CM_DATA + 1 + 17 * (i &&& 7) + 8) 1 x) ∨ WSpan (buf + CM_DATA + 1 + 17 * (i &&& 7) + 9) 8 x) ∨ inSpanNat (buf + CM_METAS + 32 * (i &&& 7)) 16 x) ∨ inSpanNat (buf + CM_METAS + 32 * (i &&& 7) + 16) 16 x) ∨ inSpanNat (buf + CM_INFOS + 112 * (i &&& 7)) 56 x) ∨ inSpanNat (buf + CM_INFOS + 112 * (i &&& 7) + 56) 56 x) ∨ WSpan (buf + CM_SEEDS + 56 * (i &&& 7) + 0) 4 x) ∨ WSpan (buf + CM_SEEDS + 56 * (i &&& 7) + 4) 1 x) ∨ WSpan (buf + CM_SEEDS + 56 * (i &&& 7) + 8 + 16) 8 x) ∨ WSpan (buf + CM_HASHV + 0) 8 x) ∨ WSpan (buf + CM_HASHV + 8) 8 x) ∨ WSpan (buf + CM_HASHV + 16) 8 x) ∨ WSpan (buf + CM_HASHV + 24) 8 x) ∨ WSpan (buf + CM_HASHV + 32) 8 x) ∨ WSpan (buf + CM_HASHV + 40) 8 x) ∨ WSpan (buf + CM_HASHV + 48) 8 x) ∨ WSpan (buf + CM_HASHV + 56) 8 x) ∨ WSpan (buf + CM_HASHV + 64) 8 x) ∨ WSpan (buf + CM_HASHV + 72) 8 x)) ∨
      inSpanNat (buf + CM_DIGEST) 32 x) ∨
      (WSpan (dataPtr adp + AdpOff.lastValidBaseSlot) 8 x ∨ WSpan (dataPtr adp + AdpOff.lastBaseId) 8 x))) :
    GroupFoot buf adp (i &&& 7).toNat x := by
  have cM : CM_METAS.toNat = 40 := rfl
  have cI : CM_INFOS.toNat = 296 := rfl
  have cC : CM_CTX.toNat = 1912 := rfl
  have cS : CM_SEEDS.toNat = 1320 := rfl
  have cD : CM_DATA.toNat = 1768 := rfl
  have cH : CM_HASHV.toNat = 1976 := rfl
  have cG : CM_DIGEST.toNat = 2080 := rfl
  have jn : (i &&& 7).toNat ≤ 7 := by
    have := Nat.and_le_right (n := i.toNat) (m := 7)
    rw [UInt64.toNat_and]; simpa using this
  have := x.toNat_lt
  have := buf.toNat_lt
  rcases hx with ((((hE | hC) | hP) | hD) | (hL | hB))
  · exact Or.inl hE
  · unfold inSpanNat at hC
    simp (disch := omega) only [UInt64.toNat_add, cC, UInt64.reduceToNat, Nat.mod_eq_of_lt] at hC
    simp only [GroupFoot]; omega
  · rcases hP with (((((((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15) | h16) | h17) | h18) | h19)
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h0
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h1
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h2
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · unfold inSpanNat at h3
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at h3
      simp only [GroupFoot]; omega
    · unfold inSpanNat at h4
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at h4
      simp only [GroupFoot]; omega
    · unfold inSpanNat at h5
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at h5
      simp only [GroupFoot]; omega
    · unfold inSpanNat at h6
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at h6
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h7
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h8
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h9
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h10
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h11
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h12
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h13
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h14
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h15
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h16
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h17
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h18
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
    · have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) h19
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cC, cS, cD, cH, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at this
      simp only [GroupFoot]; omega
  · unfold inSpanNat at hD
    simp (disch := omega) only [UInt64.toNat_add, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt] at hD
    simp only [GroupFoot]; omega
  · exact Or.inr (Or.inl hL)
  · exact Or.inr (Or.inr (Or.inl hB))

theorem oa_crankGroup_frame (percProg : AccountView)
    (progId rem adp buf i nxt sz : UInt64) (s s' : SvmState) (hNW : buf.toNat + 2112 ≤ 2 ^ 64)
    (hroom : 64 ≤ s.stackSp.toNat)
    (h : crankGroup percProg progId rem adp buf i s = .ok (nxt, sz) s') :
    SymFrame (GroupFoot buf adp (i &&& 7).toNat) s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 56 ∧
    (s.stackSp.toNat ≤ buf.toNat → AdpAbove buf adp →
      s'.readU64 (buf + CM_SEEDS + 56 * (i &&& 7) + 8 + 16) = keyPtr adp) := by
  have cM : CM_METAS.toNat = 40 := rfl
  have cI : CM_INFOS.toNat = 296 := rfl
  have cC : CM_CTX.toNat = 1912 := rfl
  have cS : CM_SEEDS.toNat = 1320 := rfl
  have cD : CM_DATA.toNat = 1768 := rfl
  have cH : CM_HASHV.toNat = 1976 := rfl
  have cG : CM_DIGEST.toNat = 2080 := rfl
  unfold crankGroup at h
  svm_symexec h
  obtain ⟨pr, tC, hP, hrest⟩ := step_bind h
  have hF := oa_crankStep_frame _ _ _ _ _ _ _ hroom (by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) hP
  clear h hP
  have jn : (i &&& 7).toNat ≤ 7 := by
    have := Nat.and_le_right (n := i.toNat) (m := 7)
    rw [UInt64.toNat_and]; simpa using this
  svm_symexec +split hrest
  all_goals first | (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) | skip
  have hPre := hframe
  have sp1 : tC₃.stackSp = tC.stackSp := by simp only [htC₃, htC₂, htC₁, oa_sp_w64, oa_sp_w8, oa_sp_w32]
  obtain ⟨e4, -⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) hwriteMeta
  obtain ⟨e5, -⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) hwriteMeta_1
  obtain ⟨e6, -⟩ := writeAccountInfo_ok_spec _ _ _ _ (by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) hwriteAccountInfo
  obtain ⟨e7, -⟩ := writeAccountInfo_ok_spec _ _ _ _ (by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) hwriteAccountInfo_1
  have sp20 : tC₂₀.stackSp = tC.stackSp := by
    simp only [htC₂₀, htC₁₉, htC₁₈, htC₁₇, htC₁₆, htC₁₅, htC₁₄, htC₁₃, htC₁₂, htC₁₁, htC₁₀, htC₉, htC₈, oa_sp_w64, oa_sp_w8, oa_sp_w32]
    rw [e7, e6, e5, e4, sp1]
  obtain ⟨hrc, sd, hsha, hr1⟩ := step_bind hrest
  obtain ⟨hrc0, hr2⟩ := step_require hr1
  obtain ⟨b, sp, hpk, hr3⟩ := step_bind hr2
  obtain ⟨hb, hsp⟩ := (pubkeyEq_ok_iff ..).mp hpk
  subst hsp
  obtain ⟨hbt, hr4⟩ := step_require hr3
  have hrc' : hrc = 0 := by simpa using hrc0
  subst hrc'
  obtain ⟨hS, hSsp⟩ := oa_sha_frame _ _ _ _ _ hsha (by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
  clear hrest hr1 hr2 hr3
  have hs20 := sp20
  have hFF := hF
  svm_symexec +split hr4 using [commitBasePublication]
  all_goals
    have hC : SymFrame (fun x => WSpan (dataPtr adp + AdpOff.lastValidBaseSlot) 8 x ∨ WSpan (dataPtr adp + AdpOff.lastBaseId) 8 x) sp s' := by
      first | exact hframe | exact SymFrame.of_eq hpost _
    have hCsp : sp.stackSp.toNat ≤ s'.stackSp.toNat := by
      first | (unfold MathSpecs.StackStep at hstack; omega) | (rw [hpost]; exact Nat.le_refl _)
    have e1 := congrArg UInt64.toNat hSsp
    have e2 := congrArg UInt64.toNat hs20
    refine ⟨(((hFF.1.trans hPre).trans hS).trans hC).weaken (fun x hx => ?_), by omega, fun hsp hA => ?_⟩
    · exact oa_foot_sub buf adp i hNW x hx
    · obtain ⟨hA1, hA2⟩ := hA
      have cLV : AdpOff.lastValidBaseSlot.toNat = 312 := rfl
      have cLB : AdpOff.lastBaseId.toNat = 320 := rfl
      have c8 : (8 : UInt64).toNat = 8 := rfl
      have hspF := hFF.1.spLe
      have qN : (buf + CM_SEEDS + 56 * (i &&& 7) + 8 + 16).toNat = buf.toNat + 1344 + 56 * (i &&& 7).toNat := by
        simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cH, cG, cLV, cLB, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]
        omega
      have r1 : tC₁₀.readU64 (buf + CM_SEEDS + 56 * (i &&& 7) + 8 + 16) = keyPtr adp := by
        rw [htC₁₀]; exact SvmState.readU64_writeU64_same _ _ _
      have r2 : tC₂₀.readU64 (buf + CM_SEEDS + 56 * (i &&& 7) + 8 + 16) =
          tC₁₀.readU64 (buf + CM_SEEDS + 56 * (i &&& 7) + 8 + 16) := by
        rw [htC₂₀, htC₁₉, htC₁₈, htC₁₇, htC₁₆, htC₁₅, htC₁₄, htC₁₃, htC₁₂, htC₁₁]
        iterate 10 rw [r64_w64]
        all_goals (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cH, cG, cLV, cLB, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
      have r3 : sp.readU64 (buf + CM_SEEDS + 56 * (i &&& 7) + 8 + 16) =
          tC₂₀.readU64 (buf + CM_SEEDS + 56 * (i &&& 7) + 8 + 16) :=
        hS.readU64_preserved (by omega) (by omega) (fun x hx hd => by
          unfold inSpan at hx; unfold inSpanNat at hd
          rw [c8] at hx; simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cH, cG, cLV, cLB, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero] at hd; omega)
      have r4 : s'.readU64 (buf + CM_SEEDS + 56 * (i &&& 7) + 8 + 16) =
          sp.readU64 (buf + CM_SEEDS + 56 * (i &&& 7) + 8 + 16) :=
        hC.readU64_preserved (by omega) (by omega) (fun x hx hw => by
          unfold inSpan at hx; rw [c8] at hx
          rcases hw with hw | hw
          · unfold WSpan at hw; simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cH, cG, cLV, cLB, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero] at hw; omega
          · unfold WSpan at hw; simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cH, cG, cLV, cLB, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero] at hw; omega)
      rw [r4, r3, r2, r1]

/-- Where `writeSeedPtrs buf m` writes: slot `m`'s words at `+8, +16` and `+32 .. +56` (not `+24`, the adapter
    key word written by `crankGroup`) and its signer descriptor `16 * m` (16 bytes). -/
def SeedFoot (buf : UInt64) (m : Nat) (a : UInt64) : Prop :=
  (buf.toNat + 1328 + 56 * m ≤ a.toNat ∧ a.toNat < buf.toNat + 1344 + 56 * m) ∨
  (buf.toNat + 1352 + 56 * m ≤ a.toNat ∧ a.toNat < buf.toNat + 1376 + 56 * m) ∨
  (buf.toNat + 1192 + 16 * m ≤ a.toNat ∧ a.toNat < buf.toNat + 1208 + 16 * m)

/-- What `writeSeedPtrs buf j` leaves: slot `j`'s seed words `sb+8 = sb`, `sb+16 = 4`, `sb+32 = 32`,
    `sb+40 = sb+4`, `sb+48 = 1` (`sb = buf + CM_SEEDS + 56 * j`) and its signer descriptor
    `(sb + 8, 3)`, with the write footprint `SeedFoot`. -/
theorem oa_seedPtrs_spec (buf j : UInt64) (x t : SvmState) (hNW : buf.toNat + 2112 ≤ 2 ^ 64)
    (hj : j.toNat ≤ 7) (h : writeSeedPtrs buf j x = .ok () t) :
    t.readU64 (buf + CM_SEEDS + 56 * j + 8) = buf + CM_SEEDS + 56 * j ∧
    t.readU64 (buf + CM_SEEDS + 56 * j + 16) = 4 ∧
    t.readU64 (buf + CM_SEEDS + 56 * j + 32) = 32 ∧
    t.readU64 (buf + CM_SEEDS + 56 * j + 40) = buf + CM_SEEDS + 56 * j + 4 ∧
    t.readU64 (buf + CM_SEEDS + 56 * j + 48) = 1 ∧
    t.readU64 (buf + CM_SIGNERS + 16 * j) = buf + CM_SEEDS + 56 * j + 8 ∧
    t.readU64 (buf + CM_SIGNERS + 16 * j + 8) = 3 ∧
    SymFrame (SeedFoot buf j.toNat) x t := by
  have cS : CM_SEEDS.toNat = 1320 := rfl
  have cG : CM_SIGNERS.toNat = 1192 := rfl
  unfold writeSeedPtrs at h
  svm_symexec h
  have hf : SymFrame (SeedFoot buf j.toNat) x t := by
    refine hframe.weaken (fun a ha => ?_)
    have := a.toNat_lt
    rcases ha with (((((h1 | h1) | h1) | h1) | h1) | h1) | h1
    all_goals first
      | (have := oa_ws_nat _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) h1
         simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero] at this; unfold SeedFoot; omega)
  subst hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hx₇
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hf⟩
  · iterate 6 rw [r64_w64]
    · exact SvmState.readU64_writeU64_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · iterate 5 rw [r64_w64]
    · exact SvmState.readU64_writeU64_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · iterate 4 rw [r64_w64]
    · exact SvmState.readU64_writeU64_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · iterate 3 rw [r64_w64]
    · exact SvmState.readU64_writeU64_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · iterate 2 rw [r64_w64]
    · exact SvmState.readU64_writeU64_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · rw [r64_w64]
    · rw [UInt64.add_zero]
      exact SvmState.readU64_writeU64_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · exact SvmState.readU64_writeU64_same _ _ _
end OpFrame

/-- The per-group PDA binding a successful Op 5 group has checked, at its entry state `s`: `orac` is the
    group's third cursor step (`feed` + stride), and at some states `sh`, `t` inside the group
    `sysSha256` over the five slice descriptors at `buf + CM_HASHV` returned `.ok 0 t`, and the 32 bytes
    of `orac`'s key equal the 32 bytes at `buf + CM_DIGEST` (the `pubkeyEq` that `crankGroup` requires).
    When the digest span does not wrap, those bytes are `Sha256.hash` of the five slices read from the
    descriptors at `sh`. The descriptors at the hash input state `sh` are pinned (`sb` is the group's
    seed scratch `buf + CM_SEEDS + 56 * (i &&& 7)`): slice 0 is `sb` (4 bytes, holding `TAG_ORAC_AUTH`),
    slice 1 is the adapter's key (32 bytes), slice 2 is `sb + 4` (1 byte: the bump, which is the adapter's
    `pdaBump` byte at the group's entry state `s`: when `64 ≤ sp` (room for `crankStep`'s scratch), `sp ≤ buf`
    and the adapter data lies above the buffer (`AdpAbove`), neither `crankStep` nor the slot stores before the
    read touch that byte), slice 3 is the
    running program id (32 bytes), slice 4 is the `"ProgramDerivedAddress"` marker (21 bytes, at
    `buf + CM_PDAM`). What the marker bytes hold is a fact of the handler, not of one group. The group's
    CPI metas slot `buf + CM_METAS + 32 * (i &&& 7)` at `sh` holds the keys of `mkt` (word 0) and `orac`
    (word 2, at `+ 16`), the pairing of the PDA that is checked with the account that is signed. -/
def GroupPdaBind (adp buf progId i : UInt64) (s : SvmState) : Prop :=
    ∃ orac sh t, (∃ mkt feed, nextCursor adp s = .ok mkt s ∧ nextCursor mkt s = .ok feed s ∧
      nextCursor feed s = .ok orac s ∧
      sh.readU64 (buf + CM_METAS + 32 * (i &&& 7)) = keyPtr mkt ∧
      sh.readU64 (buf + CM_METAS + 32 * (i &&& 7) + 16) = keyPtr orac) ∧
    sysSha256 (buf + CM_HASHV) 5 (buf + CM_DIGEST) sh = .ok 0 t ∧
    readPubkey t (keyPtr orac) = readPubkey t (buf + CM_DIGEST) ∧
    ((buf + CM_DIGEST).toNat + 32 ≤ 2 ^ 64 →
      t.readBytes (buf + CM_DIGEST) 32 = Sha256.hash (sh.readSliceVec (buf + CM_HASHV) 5)) ∧
    (sh.readU64 (buf + CM_HASHV + 0) = buf + CM_SEEDS + 56 * (i &&& 7) ∧
     sh.readU64 (buf + CM_HASHV + 8) = 4 ∧
     sh.readU64 (buf + CM_HASHV + 16) = keyPtr adp ∧
     sh.readU64 (buf + CM_HASHV + 24) = 32 ∧
     sh.readU64 (buf + CM_HASHV + 32) = buf + CM_SEEDS + 56 * (i &&& 7) + 4 ∧
     sh.readU64 (buf + CM_HASHV + 40) = 1 ∧
     sh.readU64 (buf + CM_HASHV + 48) = progId ∧
     sh.readU64 (buf + CM_HASHV + 56) = 32 ∧
     sh.readU64 (buf + CM_HASHV + 64) = buf + CM_PDAM ∧
     sh.readU64 (buf + CM_HASHV + 72) = 21) ∧
    sh.readU32 (buf + CM_SEEDS + 56 * (i &&& 7)) = TAG_ORAC_AUTH ∧
    (64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ buf.toNat → AdpAbove buf adp →
      sh.readU8 (buf + CM_SEEDS + 56 * (i &&& 7) + 4) = s.readU8 (dataPtr adp + AdpOff.pdaBump))

/-- Premise (honest): `hNW : buf.toNat + 2112 ≤ 2 ^ 64`, the batch buffer does not wrap (the handler
    derives it from its stack allocation); it is used only for the descriptor readback. -/
theorem oracleAdapter_crankGroup_respects_pin_and_auth (percProg : AccountView)
    (progId rem adp buf i nxt sz : UInt64) (s s' : SvmState) (hNW : buf.toNat + 2112 ≤ 2 ^ 64)
    (h : crankGroup percProg progId rem adp buf i s = .ok (nxt, sz) s') :
    GroupPinAuth percProg progId rem adp s ∧ GroupPdaBind adp buf progId i s := by
  unfold GroupPinAuth GroupPdaBind
  unfold crankGroup at h
  svm_symexec h
  obtain ⟨pr, tC, hP, hrest⟩ := step_bind h
  obtain ⟨mkt', feed', hc1, hc2, hpin⟩ := crankStep_pin _ _ _ _ _ _ _ hP
  rw [hcursor] at hc1
  cases hc1
  rw [hcursor_1] at hc2
  cases hc2
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hreq_1
  have hFr := fun (hroom : 64 ≤ s.stackSp.toNat) (hctx : (buf + CM_CTX).toNat + 64 ≤ 2 ^ 64) =>
    oa_crankStep_frame _ _ _ _ _ s tC hroom hctx hP
  clear h hP
  obtain ⟨_, z1, hz1, hrest⟩ := step_bind hrest
  obtain ⟨_, z2, hz2, hrest⟩ := step_bind hrest
  obtain ⟨_, z3, hz3, hrest⟩ := step_bind hrest
  obtain ⟨_, z4, hz4, hrest⟩ := step_bind hrest
  obtain ⟨_, z5, hz5, hrest⟩ := step_bind hrest
  obtain ⟨_, z6, hz6, hrest⟩ := step_bind hrest
  obtain ⟨_, z7, hz7, hrest⟩ := step_bind hrest
  obtain ⟨_, z8, hz8, hrest⟩ := step_bind hrest
  obtain ⟨_, z9, hz9, hrest⟩ := step_bind hrest
  obtain ⟨_, y1, hm1, hrest⟩ := step_bind hrest
  obtain ⟨_, y2, hm2, hrest⟩ := step_bind hrest
  obtain ⟨_, y3, hi1, hrest⟩ := step_bind hrest
  obtain ⟨_, y4, hi2, hrest⟩ := step_bind hrest
  obtain ⟨_, x1, hw1, hrest⟩ := step_bind hrest
  obtain ⟨bump, x1', hld, hrest⟩ := step_bind hrest
  obtain ⟨hbump, hx1⟩ := (loadU8_ok_iff ..).mp hld
  obtain ⟨_, x2, hw2, hrest⟩ := step_bind hrest
  rw [hx1] at hw2
  obtain ⟨_, x3, hw3, hrest⟩ := step_bind hrest
  obtain ⟨_, t0, hv0, hrest⟩ := step_bind hrest
  obtain ⟨_, t1, hv1, hrest⟩ := step_bind hrest
  obtain ⟨_, t2, hv2, hrest⟩ := step_bind hrest
  obtain ⟨_, t3, hv3, hrest⟩ := step_bind hrest
  obtain ⟨_, t4, hv4, hrest⟩ := step_bind hrest
  obtain ⟨_, t5, hv5, hrest⟩ := step_bind hrest
  obtain ⟨_, t6, hv6, hrest⟩ := step_bind hrest
  obtain ⟨_, t7, hv7, hrest⟩ := step_bind hrest
  obtain ⟨_, t8, hv8, hrest⟩ := step_bind hrest
  obtain ⟨_, t9, hv9, hrest⟩ := step_bind hrest
  obtain ⟨hrc, sd, hsha, hrest⟩ := step_bind hrest
  obtain ⟨hrc0, hrest⟩ := step_require hrest
  obtain ⟨b, sp, hpk, hr3⟩ := step_bind hrest
  obtain ⟨hb, hsp⟩ := (pubkeyEq_ok_iff ..).mp hpk
  subst hsp
  obtain ⟨hbt, _⟩ := step_require hr3
  have hrc' : hrc = 0 := by simpa using hrc0
  subst hrc'
  rw [hb] at hbt
  have hkey := of_decide_eq_true hbt
  have hdig := fun hnw => sha_ok_bytes (buf + CM_HASHV) 5 (buf + CM_DIGEST) _ _ hsha hnw
  -- descriptor and seed-scratch readback at the hash input state `t9`
  rw [storeU32_ok_iff] at hw1
  rw [storeU8_ok_iff] at hw2
  rw [storeU64_ok_iff] at hw3 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9
  have cS : CM_SEEDS.toNat = 1320 := rfl
  have cG : CM_SIGNERS.toNat = 1192 := rfl
  have cH : CM_HASHV.toNat = 1976 := rfl
  have jn : (i &&& 7).toNat ≤ 7 := by
    have := Nat.and_le_right (n := i.toNat) (m := 7)
    rw [UInt64.toNat_and]; simpa using this
  have cM : CM_METAS.toNat = 40 := rfl
  have cI : CM_INFOS.toNat = 296 := rfl
  have hvN : (buf + CM_HASHV).toNat + 80 ≤ 2 ^ 64 := by
    simp (disch := omega) only [UInt64.toNat_add, cH, Nat.mod_eq_of_lt]; omega
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hv_readback x3 (buf + CM_HASHV)
    (buf + CM_SEEDS + 56 * (i &&& 7)) 4 (keyPtr adp) 32 (buf + CM_SEEDS + 56 * (i &&& 7) + 4) 1 progId 32
    (buf + CM_PDAM) 21 hvN
  have mtN : ((buf + CM_METAS + 32 * (i &&& 7)).toNat + 16 ≤ 2 ^ 64) := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, UInt64.reduceToNat, Nat.mod_eq_of_lt]
    omega
  obtain ⟨_, _, _, _, hk1, _, _, hf1⟩ := writeMeta_ok_spec _ _ _ _ _ _ mtN hm1
  obtain ⟨_, _, _, _, hk2, _, _, hf2⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, UInt64.reduceToNat, Nat.mod_eq_of_lt]
    omega) hm2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf3⟩ := writeAccountInfo_ok_spec _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) hi1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf4⟩ := writeAccountInfo_ok_spec _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) hi2
  have kA : y4.readU64 (buf + CM_METAS + 32 * (i &&& 7)) = keyPtr mkt := by
    rw [keep64 (a := (buf + CM_METAS + 32 * (i &&& 7))) hf4 (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega), keep64 (a := (buf + CM_METAS + 32 * (i &&& 7))) hf3 (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega),
      keep64 (a := (buf + CM_METAS + 32 * (i &&& 7))) hf2 (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega)]
    exact hk1
  have kB : y4.readU64 ((buf + CM_METAS + 32 * (i &&& 7)) + 16) = keyPtr oracAuthPda := by
    rw [keep64 (a := (buf + CM_METAS + 32 * (i &&& 7)) + 16) hf4 (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega), keep64 (a := (buf + CM_METAS + 32 * (i &&& 7)) + 16) hf3 (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega)]
    exact hk2
  have bumpEq : 64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ buf.toNat → AdpAbove buf adp →
      x1.readU8 (dataPtr adp + AdpOff.pdaBump) = s.readU8 (dataPtr adp + AdpOff.pdaBump) := by
    intro hroom hsp hA
    obtain ⟨hA1, hA2⟩ := hA
    have cB : AdpOff.pdaBump.toNat = 4 := rfl
    have cE : AdpOff.ewmaPrice.toNat = 296 := rfl
    have cC : CM_CTX.toNat = 1912 := rfl
    have cD : CM_DATA.toNat = 1768 := rfl
    have haN : (dataPtr adp + AdpOff.pdaBump).toNat = (dataPtr adp).toNat + 4 := by
      rw [UInt64.toNat_add, cB, Nat.mod_eq_of_lt (by omega)]
    have hF := hFr hroom (by rw [UInt64.toNat_add, cC, Nat.mod_eq_of_lt (by omega)]; omega)
    have h0 : tC.readU8 (dataPtr adp + AdpOff.pdaBump) = s.readU8 (dataPtr adp + AdpOff.pdaBump) := by
      refine hF.1.mem (dataPtr adp + AdpOff.pdaBump) ?_
      rintro (hl | hw | hc)
      · omega
      · unfold WSpan at hw
        simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero] at hw
        omega
      · unfold inSpanNat at hc
        simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero] at hc
        omega
    have k8 : ∀ {y z : SvmState} {b : UInt64} {len : Nat}, (∀ x, ¬ inSpanNat b len x → z.mem x = y.mem x) →
        ¬ inSpanNat (b) len (dataPtr adp + AdpOff.pdaBump) → z.readU8 (dataPtr adp + AdpOff.pdaBump) =
          y.readU8 (dataPtr adp + AdpOff.pdaBump) := fun hf hn => hf _ hn
    obtain ⟨-, e1⟩ := (loadU64_ok_iff ..).mp hz1
    obtain ⟨-, e2⟩ := (loadU64_ok_iff ..).mp hz2
    obtain ⟨-, e3⟩ := (loadU8_ok_iff ..).mp hz3
    obtain ⟨-, e4⟩ := (loadU64_ok_iff ..).mp hz4
    obtain ⟨-, e5⟩ := (loadU64_ok_iff ..).mp hz5
    obtain ⟨-, e6⟩ := (loadU8_ok_iff ..).mp hz6
    have e7 := (storeU64_ok_iff ..).mp hz7
    have e8 := (storeU8_ok_iff ..).mp hz8
    have e9 := (storeU64_ok_iff ..).mp hz9
    rw [hw1, r8_w32 _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega),
      k8 hf4 (by unfold inSpanNat; simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega), k8 hf3 (by unfold inSpanNat; simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega),
      k8 hf2 (by unfold inSpanNat; simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega), k8 hf1 (by unfold inSpanNat; simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega),
      e9, r8_w64 _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega), e8, r8_w8 _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega),
      e7, r8_w64 _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cM, cI, cS, cD, cC, cB, cE, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega), e6, e5, e4, e3, e2, e1]
    exact h0
  subst hw2 hw3 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9
  refine ⟨⟨_, _, _, hreq, hcursor, hcursor_1, hcursor_2, d1, d2, d3, d4, hreq_2, hreq_4, hreq_5, hreq_6, hpin⟩,
    _, _, _, ⟨_, _, hcursor, hcursor_1, hcursor_2, ?_, ?_⟩, hsha, hkey, hdig, ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩,
    ?_, fun h1 h2 h3 => ?_⟩
  · iterate 11 rw [r64_w64]
    rw [r64_w8]
    rw [hw1, r64_w32]
    · exact kA
    all_goals (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cH, cM, cI, UInt64.reduceToNat,
      Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · iterate 11 rw [r64_w64]
    rw [r64_w8]
    rw [hw1, r64_w32]
    · exact kB
    all_goals (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cH, cM, cI, UInt64.reduceToNat,
      Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · iterate 11 rw [r32_w64]
    rw [r32_w8]
    rw [hw1, UInt64.add_zero]
    · exact readU32_writeU32_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cH, UInt64.reduceToNat,
      Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · rw [← bumpEq h1 h2 h3, ← hbump]
    iterate 11 rw [r8_w64]
    · exact readU8_writeU8_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cH, UInt64.reduceToNat,
      Nat.mod_eq_of_lt, UInt64.add_zero]; omega)

/-- The loop runs its groups in sequence: there are cursor, remaining-count and state sequences
    starting at the loop's own `cur`, `rem`, `s`, ending at its final state `s'`, such that group `j` is
    exactly `crankGroup` at `(r j, c j, st j)` (index `i + j`) and produces the next cursor, the group size
    `r j - r (j + 1)` (so `r (j + 1) = r j - size`) and the next state. -/
private theorem crankManyLoop_chain (percProg : AccountView) (progId buf : UInt64) :
    ∀ (m : Nat) (rem cur i k : UInt64) (s s' : SvmState), k.toNat - i.toNat = m →
    crankManyLoop percProg progId rem cur buf i k s = .ok () s' →
    ∃ (c r : Nat → UInt64) (st : Nat → SvmState), c 0 = cur ∧ r 0 = rem ∧ st 0 = s ∧ st m = s' ∧
    ∀ j, j < m → crankGroup percProg progId (r j) (c j) buf (i + UInt64.ofNat j) (st j) =
      .ok (c (j + 1), r j - r (j + 1)) (st (j + 1)) := by
  intro m
  induction m with
  | zero =>
    intro rem cur i k s s' hm h
    have hlt : ¬ i < k := fun hl => by have := UInt64.lt_iff_toNat_lt.mp hl; omega
    rw [crankManyLoop, dite_eq_right hlt] at h
    have hs : s = s' := by
      have := (pure_ok_iff _ _ _ _).mp h
      exact this.2.symm
    exact ⟨fun _ => cur, fun _ => rem, fun _ => s, rfl, rfl, rfl, hs, fun j hj => absurd hj (by omega)⟩
  | succ m ih =>
    intro rem cur i k s s' hm h
    rw [crankManyLoop] at h
    have hlt : i < k := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [dite_eq_left hlt] at h
    obtain ⟨⟨nxt, sz⟩, s1, hg, h⟩ := step_bind h
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; have := k.toNat_lt; simp; omega
    obtain ⟨c, r, st, hc, hr, hst, hend, hall⟩ := ih (rem - sz) nxt (i + 1) k s1 s' (by omega) h
    refine ⟨fun j => match j with | 0 => cur | j + 1 => c j, fun j => match j with | 0 => rem | j + 1 => r j,
      fun j => match j with | 0 => s | j + 1 => st j, rfl, rfl, rfl, hend, fun j hj => ?_⟩
    cases j with
    | zero =>
      have e : rem - (rem - sz) = sz := by
        apply UInt64.toBitVec_inj.mp; simp [UInt64.toBitVec_sub]; bv_omega
      simpa [hc, hst, hr, e] using hg
    | succ j =>
      have h1 := hall j (by omega)
      have hidx : i + 1 + UInt64.ofNat j = i + UInt64.ofNat (j + 1) := by
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_add, UInt64.toNat_ofNat]
        omega
      simp only [← hidx]
      exact h1
private theorem kk_eq (v : UInt8) (h1 : v.toUInt64 ≥ 1) (h2 : v.toUInt64 ≤ 8) :
    ((v.toUInt64 - 1) &&& 7) + 1 = v.toUInt64 := by
  revert v; decide

private theorem cm_data_eq : CM_DATA = 1768 := rfl
private theorem ix_readback (s : SvmState) (buf pk m n d l : UInt64) (hNW : buf.toNat + 2112 ≤ 2 ^ 64)
    (h27 : s.readU8 (buf + CM_DATA) = 27) :
    let t := ((((s.writeU64 (buf + 0) pk).writeU64 (buf + 8) m).writeU64 (buf + 16) n).writeU64 (buf + 24) d).writeU64
      (buf + 32) l
    t.readU64 (buf + 0) = pk ∧ t.readU64 (buf + 8) = m ∧ t.readU64 (buf + 16) = n ∧ t.readU64 (buf + 24) = d ∧ t.readU64 (buf + 32) = l ∧
    t.readU8 (buf + CM_DATA) = 27 := by
  intro t
  have n0 : (0 : UInt64).toNat = 0 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have n1768 : (1768 : UInt64).toNat = 1768 := rfl
  have r : ∀ (a b : UInt64) (v : UInt64) (x : SvmState), FieldSpan.disjoint ⟨a, 8⟩ ⟨b, 8⟩ = true →
      buf.toNat + a.toNat + 8 ≤ 2 ^ 64 → buf.toNat + b.toNat + 8 ≤ 2 ^ 64 →
      (x.writeU64 (buf + b) v).readU64 (buf + a) = x.readU64 (buf + a) :=
    fun a b v x hd ha hb => readU64_writeU64_field_disj x buf a b v hd ha hb
  have r8 : ∀ (b : UInt64) (v : UInt64) (x : SvmState), FieldSpan.disjoint ⟨1768, 1⟩ ⟨b, 8⟩ = true →
      buf.toNat + b.toNat + 8 ≤ 2 ^ 64 →
      (x.writeU64 (buf + b) v).readU8 (buf + 1768) = x.readU8 (buf + 1768) :=
    fun b v x hd hb => readU8_writeU64_field_disj x buf 1768 b v hd (by omega) hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [t]
    rw [r 0 32 _ _ (by decide) (by omega) (by omega), r 0 24 _ _ (by decide) (by omega) (by omega),
      r 0 16 _ _ (by decide) (by omega) (by omega), r 0 8 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [r 8 32 _ _ (by decide) (by omega) (by omega), r 8 24 _ _ (by decide) (by omega) (by omega),
      r 8 16 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [r 16 32 _ _ (by decide) (by omega) (by omega), r 16 24 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [r 24 32 _ _ (by decide) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _
  · simp only [t]
    rw [cm_data_eq] at h27 ⊢
    rw [r8 32 _ _ (by decide) (by omega), r8 24 _ _ (by decide) (by omega), r8 16 _ _ (by decide) (by omega),
      r8 8 _ _ (by decide) (by omega), r8 0 _ _ (by decide) (by omega)]
    exact h27

/-- The eight constant-offset `writeSeedPtrs buf 0 .. 7` calls `handleCrankMany` makes right after the group
    loop, as a chain `s = w 0 → w 1 → ... → w 8 = sw` of successful steps. -/
def SeedPtrsWritten (buf : UInt64) (s sw : SvmState) : Prop :=
  ∃ w1 w2 w3 w4 w5 w6 w7 : SvmState,
    writeSeedPtrs buf 0 s = .ok () w1 ∧ writeSeedPtrs buf 1 w1 = .ok () w2 ∧
    writeSeedPtrs buf 2 w2 = .ok () w3 ∧ writeSeedPtrs buf 3 w3 = .ok () w4 ∧
    writeSeedPtrs buf 4 w4 = .ok () w5 ∧ writeSeedPtrs buf 5 w5 = .ok () w6 ∧
    writeSeedPtrs buf 6 w6 = .ok () w7 ∧ writeSeedPtrs buf 7 w7 = .ok () sw

/-- Slot `j`'s signer descriptor and seed words as the CPI reads them: the descriptor points at the seed array
    `sb + 8` and has length `3`, and the array holds `(sb, 4, key, 32, sb + 4, 1)` with `sb = buf + CM_SEEDS +
    56 * j` and `key` the adapter key pointer. -/
def SeedSlot (buf key j : UInt64) (r : SvmState) : Prop :=
  r.readU64 (buf + CM_SIGNERS + 16 * j) = buf + CM_SEEDS + 56 * j + 8 ∧
  r.readU64 (buf + CM_SIGNERS + 16 * j + 8) = 3 ∧
  r.readU64 (buf + CM_SEEDS + 56 * j + 8) = buf + CM_SEEDS + 56 * j ∧
  r.readU64 (buf + CM_SEEDS + 56 * j + 16) = 4 ∧
  r.readU64 (buf + CM_SEEDS + 56 * j + 8 + 16) = key ∧
  r.readU64 (buf + CM_SEEDS + 56 * j + 32) = 32 ∧
  r.readU64 (buf + CM_SEEDS + 56 * j + 40) = buf + CM_SEEDS + 56 * j + 4 ∧
  r.readU64 (buf + CM_SEEDS + 56 * j + 48) = 1

private theorem oa_keep64 {W : UInt64 → Prop} {s t : SvmState} (h : SymFrame W s t) (a : UInt64)
    (hsp : s.stackSp.toNat ≤ a.toNat) (hnw : a.toNat + 8 ≤ 2 ^ 64)
    (hav : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → ¬ W x) : t.readU64 a = s.readU64 a :=
  h.readU64_preserved hsp hnw (fun x hx => hav x hx.1 (by have := hx.2; rwa [lit_toNat8] at this))

/-- The eight `writeSeedPtrs` calls, as an indexed chain `w 0 → ... → w 8` from a state whose stack pointer is
    at or below `buf`: the adapter-key word `sb + 8 + 16` of every slot is untouched, and every other word of
    slot `j` ends as `writeSeedPtrs buf j` left it. -/
theorem oa_seedChain (buf : UInt64) (hNW : buf.toNat + 2112 ≤ 2 ^ 64) (w : Nat → SvmState)
    (hw : ∀ m, m < 8 → writeSeedPtrs buf (UInt64.ofNat m) (w m) = .ok () (w (m + 1)))
    (hsp : (w 0).stackSp.toNat ≤ buf.toNat) :
    ∀ j, j < 8 → ∀ key, (w 0).readU64 (buf + CM_SEEDS + 56 * UInt64.ofNat j + 8 + 16) = key →
      SeedSlot buf key (UInt64.ofNat j) (w 8) := by
  have cS : CM_SEEDS.toNat = 1320 := rfl
  have cG : CM_SIGNERS.toNat = 1192 := rfl
  have hofN : ∀ m, m < 8 → (UInt64.ofNat m).toNat = m := fun m hm => by
    rw [UInt64.toNat_ofNat']; omega
  have spec : ∀ m, m < 8 → _ := fun m hm => oa_seedPtrs_spec buf (UInt64.ofNat m) (w m) (w (m + 1)) hNW
    (by rw [hofN m hm]; omega) (hw m hm)
  have spmono : ∀ N, N ≤ 8 → (w N).stackSp.toNat ≤ buf.toNat := by
    intro N
    induction N with
    | zero => intro _; exact hsp
    | succ N ih =>
      intro hN
      have := (spec N (by omega)).2.2.2.2.2.2.2.spLe
      have := ih (by omega)
      omega
  intro j hj key hkey
  have hjN := hofN j hj
  have cJ : (UInt64.ofNat j).toNat = j := hjN
  -- the key word is outside every slot's write footprint
  have keyKeep : ∀ N, N ≤ 8 → (w N).readU64 (buf + CM_SEEDS + 56 * UInt64.ofNat j + 8 + 16) =
      (w 0).readU64 (buf + CM_SEEDS + 56 * UInt64.ofNat j + 8 + 16) := by
    intro N
    induction N with
    | zero => intro _; rfl
    | succ N ih =>
      intro hN
      rw [← ih (by omega)]
      refine oa_keep64 (spec N (by omega)).2.2.2.2.2.2.2 _ (by
          have := spmono N (by omega)
          simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]
          omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) (fun x hx1 hx2 hX => ?_)
      have hN8 : N < 8 := by omega
      have hm := hofN N hN8
      unfold SeedFoot at hX
      rw [hm] at hX
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero] at hx1 hx2
      omega
  -- the other words of slot `j` are not rewritten by later calls
  have wordKeep : ∀ a : UInt64, a.toNat + 8 ≤ 2 ^ 64 →
      ((buf.toNat + 1328 + 56 * j ≤ a.toNat ∧ a.toNat + 8 ≤ buf.toNat + 1376 + 56 * j) ∨
       (buf.toNat + 1192 + 16 * j ≤ a.toNat ∧ a.toNat + 8 ≤ buf.toNat + 1208 + 16 * j)) →
      ∀ N, j + 1 ≤ N → N ≤ 8 → (w N).readU64 a = (w (j + 1)).readU64 a := by
    intro a ha hslot N
    induction N with
    | zero => intro h; omega
    | succ N ih =>
      intro h1 h2
      by_cases hN : j + 1 ≤ N
      · rw [← ih hN (by omega)]
        refine oa_keep64 (spec N (by omega)).2.2.2.2.2.2.2 _ (by
            have := spmono N (by omega)
            have : buf.toNat ≤ a.toNat := by omega
            omega) ha (fun x hx1 hx2 hX => ?_)
        have hm := hofN N (by omega)
        unfold SeedFoot at hX
        rw [hm] at hX
        have hne : N ≠ j := by omega
        omega
      · have : N = j := by omega
        subst this
        rfl
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, -⟩ := spec j hj
  have e1 := wordKeep (buf + CM_SEEDS + 56 * UInt64.ofNat j + 8) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) 8 (by omega) (Nat.le_refl _)
  have e2 := wordKeep (buf + CM_SEEDS + 56 * UInt64.ofNat j + 16) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) 8 (by omega) (Nat.le_refl _)
  have e3 := wordKeep (buf + CM_SEEDS + 56 * UInt64.ofNat j + 32) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) 8 (by omega) (Nat.le_refl _)
  have e4 := wordKeep (buf + CM_SEEDS + 56 * UInt64.ofNat j + 40) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) 8 (by omega) (Nat.le_refl _)
  have e5 := wordKeep (buf + CM_SEEDS + 56 * UInt64.ofNat j + 48) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) 8 (by omega) (Nat.le_refl _)
  have e6 := wordKeep (buf + CM_SIGNERS + 16 * UInt64.ofNat j) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) 8 (by omega) (Nat.le_refl _)
  have e7 := wordKeep (buf + CM_SIGNERS + 16 * UInt64.ofNat j + 8) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, UInt64.reduceToNat, Nat.mod_eq_of_lt, UInt64.add_zero]; omega) 8 (by omega) (Nat.le_refl _)
  have ek := keyKeep 8 (Nat.le_refl _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e6]; exact s6
  · rw [e7]; exact s7
  · rw [e1]; exact s1
  · rw [e2]; exact s2
  · rw [ek]; exact hkey
  · rw [e3]; exact s3
  · rw [e4]; exact s4
  · rw [e5]; exact s5

/-- A group at slot `N` never writes slot `j ≠ N`'s adapter-key word `[buf + 1344 + 56 j, + 8)`. -/
theorem oa_foot_avoid (buf adp : UInt64) (hA : AdpAbove buf adp) (N j : Nat) (hN : N ≤ 7) (hj : j ≤ 7)
    (hne : N ≠ j) (x : UInt64) (h : GroupFoot buf adp N x) (hx1 : buf.toNat + 1344 + 56 * j ≤ x.toNat)
    (hx2 : x.toNat < buf.toNat + 1352 + 56 * j) : False := by
  obtain ⟨hA1, hA2⟩ := hA
  have cE : AdpOff.ewmaPrice.toNat = 296 := rfl
  have cLV : AdpOff.lastValidBaseSlot.toNat = 312 := rfl
  have cLB : AdpOff.lastBaseId.toNat = 320 := rfl
  unfold GroupFoot at h
  rcases h with h | h | h | h | h | h | h
  · have := oa_ws_nat _ 8 x (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) h
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · have := oa_ws_nat _ 8 x (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) h
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · have := oa_ws_nat _ 8 x (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) h
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at this
    omega
  all_goals omega

/-- **The Op 5 group chain keeps every slot's seed words.** For groups `0 .. k - 1` that are the successive
    `crankGroup` runs of the loop (adapter data above the buffer, stack pointer of the first group state at most
    `40` below `buf`, `496 ≤ buf`), and `SeedPtrsWritten` after them, slot `j`'s signer descriptor and seed words
    at the end read `(sb + 8, 3)` and `(sb, 4, key of group j's adapter, 32, sb + 4, 1)`. -/
theorem oa_chain_seed_slots (percProg : AccountView) (progId buf : UInt64) (k : Nat) (hk : k ≤ 8)
    (cur rem : Nat → UInt64) (st : Nat → SvmState) (hNW : buf.toNat + 2112 ≤ 2 ^ 64) (hb : 496 ≤ buf.toNat)
    (hst0 : (st 0).stackSp.toNat ≤ buf.toNat ∧ buf.toNat ≤ (st 0).stackSp.toNat + 40)
    (hgr : ∀ j, j < k → crankGroup percProg progId (rem j) (cur j) buf (UInt64.ofNat j) (st j) =
      .ok (cur (j + 1), rem j - rem (j + 1)) (st (j + 1)))
    (hA : ∀ j, j < k → AdpAbove buf (cur j)) (sw : SvmState) (hsw : SeedPtrsWritten buf (st k) sw) :
    ∀ j, j < k → SeedSlot buf (keyPtr (cur j)) (UInt64.ofNat j) sw := by
  have cS : CM_SEEDS.toNat = 1320 := rfl
  have hofN : ∀ m, m < 8 → (UInt64.ofNat m).toNat = m := fun m hm => by
    rw [UInt64.toNat_ofNat']; omega
  have hand : ∀ j, j < 8 → UInt64.ofNat j &&& 7 = UInt64.ofNat j := by decide
  have inv : ∀ N, N ≤ k → (st N).stackSp.toNat ≤ buf.toNat ∧ buf.toNat ≤ (st N).stackSp.toNat + 40 + 56 * N := by
    intro N
    induction N with
    | zero => intro _; omega
    | succ N ih =>
      intro hN
      obtain ⟨i1, i2⟩ := ih (by omega)
      have fr := oa_crankGroup_frame percProg progId (rem N) (cur N) buf (UInt64.ofNat N) _ _ (st N) (st (N + 1)) hNW
        (by omega) (hgr N (by omega))
      have := fr.1.spLe
      have := fr.2.1
      omega
  have fr : ∀ N, N < k → _ := fun N hN => oa_crankGroup_frame percProg progId (rem N) (cur N) buf (UInt64.ofNat N) _ _
    (st N) (st (N + 1)) hNW (by have := (inv N (by omega)).2; omega) (hgr N hN)
  have keyW : ∀ j, j < k → (st (j + 1)).readU64 (buf + CM_SEEDS + 56 * UInt64.ofNat j + 8 + 16) = keyPtr (cur j) := by
    intro j hj
    have := (fr j hj).2.2 (inv j (by omega)).1 (hA j hj)
    rwa [hand j (by omega)] at this
  have keep : ∀ j, j < k → ∀ N, j + 1 ≤ N → N ≤ k →
      (st N).readU64 (buf + CM_SEEDS + 56 * UInt64.ofNat j + 8 + 16) =
      (st (j + 1)).readU64 (buf + CM_SEEDS + 56 * UInt64.ofNat j + 8 + 16) := by
    intro j hj N
    induction N with
    | zero => intro h; omega
    | succ N ih =>
      intro h1 h2
      by_cases hN : j + 1 ≤ N
      · rw [← ih hN (by omega)]
        have hqN : (buf + CM_SEEDS + 56 * UInt64.ofNat j + 8 + 16).toNat = buf.toNat + 1344 + 56 * j := by
          have := hofN j (by omega)
          simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, this, UInt64.reduceToNat,
            Nat.mod_eq_of_lt]
          omega
        refine oa_keep64 (fr N (by omega)).1 _ (by
            have := (inv N (by omega)).1
            omega) (by omega) (fun x hx1 hx2 hX => ?_)
        have h8 := hand N (by omega)
        rw [h8, hofN N (by omega)] at hX
        exact oa_foot_avoid buf (cur N) (hA N (by omega)) N j (by omega) (by omega) (by omega) x hX
          (by omega) (by omega)
      · have : N = j := by omega
        subst this
        rfl
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, h0, h1, h2, h3, h4, h5, h6, h7⟩ := hsw
  let w : Nat → SvmState := fun m => match m with
    | 0 => st k | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4 | 5 => w5 | 6 => w6 | 7 => w7 | _ => sw
  have hw : ∀ m, m < 8 → writeSeedPtrs buf (UInt64.ofNat m) (w m) = .ok () (w (m + 1)) := by
    intro m hm
    match m, hm with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
    | 5, _ => exact h5
    | 6, _ => exact h6
    | 7, _ => exact h7
  intro j hj
  exact oa_seedChain buf hNW w hw (inv k (Nat.le_refl _)).1 j (by omega) _ (by
    show (st k).readU64 _ = _
    rw [keep j hj k (by omega) (Nat.le_refl _)]
    exact keyW j hj)

/-- **Op 5 end to end.** Premise (honest): `hSp : 2112 ≤ s.stackSp.toNat`, i.e. the batch buffer
    (`CM_SIZE = 2112` bytes, already a multiple of 8, so also the rounded allocation) is allocated without the
    stack pointer wrapping; this gives `buf.toNat + 2112 ≤ 2 ^ 64`, which the descriptor readback needs.
    One chain from the handler's prefix to the CPI, over one `buf`: `st 0` is the state right after the
    prefix (the `stackAlloc` of `CM_SIZE`, the clock read, the two ctx stores and the three
    `"ProgramDerivedAddress"` marker stores; the marker and ctx words are read back at `st 0`), group `j`
    is `crankGroup` at `(rem j, cur j, st j)` with `GroupPinAuth` and `GroupPdaBind` at its entry state, `ready`
    is `st k` after the eight `writeSeedPtrs` calls (slots 0..7, constant offsets), the Op 27 tag byte and `CPI.writeInstruction`, and the one `sysInvokeSignedC` over
    `k` PDA signers succeeds (the CPI target, the metas pointer, `2k` accounts, the data pointer and length).
    Not proved here: that the marker bytes survive the groups (a frame argument over `crankStep`) and that the
    group-`j` metas still hold at `ready`. -/
theorem oracleAdapter_crankMany_chain_to_cpi (input : Ptr) (s s' : SvmState)
    (hSp : 2112 ≤ s.stackSp.toNat) (h : handleCrankMany input s = .ok () s') :
    ∃ n percProg ix progId, Input.parseIxOnly input s = .ok (n, percProg, ix, progId) s ∧
    ∃ k, k = (s.readU8 (ix.ptr + 1)).toUInt64 ∧ 1 ≤ k ∧ k ≤ 8 ∧ 1 + 4 * k ≤ n ∧
    ∃ (buf : UInt64) (cur rem : Nat → UInt64) (st : Nat → SvmState) (ready : SvmState),
      buf.toNat + 2112 ≤ 2 ^ 64 ∧
      (∃ s1 s2 cs ct, stackAlloc CM_SIZE s = .ok buf s1 ∧ getClockSlotAndTs s1 = .ok (cs, ct) s2 ∧
        st 0 = (((((s2.writeU64 (buf + CM_CTX + 0) cs).writeU64 (buf + CM_CTX + 8) ct).writeU64
          (buf + CM_PDAM + 0) 0x446d6172676f7250).writeU64 (buf + CM_PDAM + 8) 0x6441646576697265).writeU64
          (buf + CM_PDAM + 16) 0x7373657264) ∧
        (st 0).readU64 (buf + CM_CTX + 0) = cs ∧ (st 0).readU64 (buf + CM_CTX + 8) = ct ∧
        (st 0).readU64 (buf + CM_PDAM + 0) = 0x446d6172676f7250 ∧
        (st 0).readU64 (buf + CM_PDAM + 8) = 0x6441646576697265 ∧
        (st 0).readU64 (buf + CM_PDAM + 16) = 0x7373657264) ∧
      nextCursor percProg (st 0) = .ok (cur 0) (st 0) ∧ rem 0 = n - 1 ∧
      (∀ j, j < k.toNat → crankGroup percProg progId (rem j) (cur j) buf (UInt64.ofNat j) (st j) =
        .ok (cur (j + 1), rem j - rem (j + 1)) (st (j + 1)) ∧
        GroupPinAuth percProg progId (rem j) (cur j) (st j) ∧
        GroupPdaBind (cur j) buf progId (UInt64.ofNat j) (st j)) ∧
      (∃ sw s10, SeedPtrsWritten buf (st k.toNat) sw ∧ storeU8 (buf + CM_DATA) 0 27 sw = .ok () s10 ∧
        CPI.writeInstruction buf (keyPtr percProg) (buf + CM_METAS) (2 * k) (buf + CM_DATA) (1 + 17 * k) s10 =
          .ok () ready) ∧
      sysInvokeSignedC buf (buf + CM_INFOS) (2 * k) (buf + CM_SIGNERS) k ready = .ok 0 s' ∧
      s'.cpiTrace = ready.cpiTrace ++
        [decodeCpiInvocation ready.mem buf (buf + CM_INFOS) (2 * k) (buf + CM_SIGNERS) k
          ready.callerProgramId ready.txDataAllocated] ∧
      ready.readU64 buf = keyPtr percProg ∧ ready.readU64 (buf + 8) = buf + CM_METAS ∧
      ready.readU64 (buf + 16) = 2 * k ∧
      ready.readU64 (buf + 24) = buf + CM_DATA ∧ ready.readU64 (buf + 32) = 1 + 17 * k ∧
      ready.readU8 (buf + CM_DATA) = 27 ∧
      (2700 ≤ s.stackSp.toNat → (∀ j, j < k.toNat → AdpAbove buf (cur j)) →
        ∀ j, j < k.toNat → SeedSlot buf (keyPtr (cur j)) (UInt64.ofNat j) ready) := by
  unfold handleCrankMany at h
  obtain ⟨⟨n, percProg, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  obtain ⟨hlen, h⟩ := step_require h
  obtain ⟨v, s0, hv, h⟩ := step_bind h
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff ..).mp hv
  obtain ⟨hk, h⟩ := step_require h
  obtain ⟨hn, h⟩ := step_require h
  obtain ⟨_, sA, hrl, h⟩ := step_bind h
  obtain ⟨rfl, hsA⟩ := (rawLoadU8_ok_iff ..).mp hrl
  subst hsA
  obtain ⟨_, h⟩ := step_require h
  obtain ⟨buf, s1, hal, h⟩ := step_bind h
  obtain ⟨⟨cs, ct⟩, s2, hclk, h⟩ := step_bind h
  obtain ⟨_, s3, hc0, h⟩ := step_bind h
  obtain ⟨_, s4, hc1, h⟩ := step_bind h
  obtain ⟨_, s5, hm0, h⟩ := step_bind h
  obtain ⟨_, s6, hm1, h⟩ := step_bind h
  obtain ⟨_, s7, hm2, h⟩ := step_bind h
  obtain ⟨first, s8, hfirst, h⟩ := step_bind h
  obtain ⟨_, s9, hloop, h⟩ := step_bind h
  obtain ⟨_, q1, hq0, h⟩ := step_bind h
  obtain ⟨_, q2, hq1, h⟩ := step_bind h
  obtain ⟨_, q3, hq2, h⟩ := step_bind h
  obtain ⟨_, q4, hq3, h⟩ := step_bind h
  obtain ⟨_, q5, hq4, h⟩ := step_bind h
  obtain ⟨_, q6, hq5, h⟩ := step_bind h
  obtain ⟨_, q7, hq6, h⟩ := step_bind h
  obtain ⟨_, q8, hq7, h⟩ := step_bind h
  obtain ⟨_, s10, hst, h⟩ := step_bind h
  obtain ⟨_, s11, hwi, h⟩ := step_bind h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk hn
  obtain ⟨hs8, hfirst'⟩ := (nextCursor_ok_iff ..).mp hfirst
  rw [kk_eq _ hk.1 hk.2] at h hwi
  have call := CpiInvokeAuto.signedCall_of_checked h
  have hbuf := ((stackAlloc_ok_iff ..).mp hal).1
  have hNW : buf.toNat + 2112 ≤ 2 ^ 64 := by
    have e : ((CM_SIZE + 7) &&& 0xFFFFFFFFFFFFFFF8) = 2112 := by decide
    rw [e] at hbuf
    have : (2112 : UInt64).toNat = 2112 := rfl
    rw [hbuf, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    have := UInt64.toNat_lt sA.stackSp
    omega
  have h27 : s10.readU8 (buf + CM_DATA) = 27 := by
    rw [(storeU8_ok_iff ..).mp hst, UInt64.add_zero]
    exact readU8_writeU8_same _ _ _
  obtain ⟨c, r, st, hc, hr, hst0, hend, hall⟩ := crankManyLoop_chain percProg progId buf _ _ _ 0 _ s8 s9 rfl hloop
  have hend' : st (UInt64.toNat (sA.readU8 (ix.ptr + 1)).toUInt64) = s9 := by simpa using hend
  have hwi0 := hwi
  unfold CPI.writeInstruction at hwi
  svm_symexec hwi
  obtain ⟨r1, r8, r2, r3, r4, r5⟩ := ix_readback s10 buf percProg.keyPtr (buf + CM_METAS) (2 * (sA.readU8 (ix.ptr + 1)).toUInt64)
    (buf + CM_DATA) (1 + 17 * (sA.readU8 (ix.ptr + 1)).toUInt64) hNW h27
  rw [← hs10₁, ← hs10₂, ← hs10₃, ← hs10₄, ← hs10₅] at r1 r8 r2 r3 r4 r5
  rw [UInt64.add_zero] at r1
  have hS : st 0 = (((((s2.writeU64 (buf + CM_CTX + 0) cs).writeU64 (buf + CM_CTX + 8) ct).writeU64
          (buf + CM_PDAM + 0) 0x446d6172676f7250).writeU64 (buf + CM_PDAM + 8) 0x6441646576697265).writeU64
          (buf + CM_PDAM + 16) 0x7373657264) := by
    rw [hst0, hs8, (storeU64_ok_iff ..).mp hm2, (storeU64_ok_iff ..).mp hm1, (storeU64_ok_iff ..).mp hm0,
      (storeU64_ok_iff ..).mp hc1, (storeU64_ok_iff ..).mp hc0]
  have cC : CM_CTX.toNat = 1912 := rfl
  have cP : CM_PDAM.toNat = 2056 := rfl
  have hSP : SeedPtrsWritten buf (st (UInt64.toNat (sA.readU8 (ix.ptr + 1)).toUInt64)) q8 := by
    rw [hend']; exact ⟨q1, q2, q3, q4, q5, q6, q7, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7⟩
  have hseed : 2700 ≤ sA.stackSp.toNat →
      (∀ j, j < (UInt64.toNat (sA.readU8 (ix.ptr + 1)).toUInt64) → AdpAbove buf (c j)) →
      ∀ j, j < (UInt64.toNat (sA.readU8 (ix.ptr + 1)).toUInt64) →
        SeedSlot buf (keyPtr (c j)) (UInt64.ofNat j) s11 := by
    intro hS27 hAd j hj
    have hk8 : (UInt64.toNat (sA.readU8 (ix.ptr + 1)).toUInt64) ≤ 8 := by
      have := UInt64.le_iff_toNat_le.mp hk.2
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega
    have hb : buf.toNat + 2112 = sA.stackSp.toNat := by
      have e : ((CM_SIZE + 7) &&& 0xFFFFFFFFFFFFFFF8) = 2112 := by decide
      rw [e] at hbuf
      have : (2112 : UInt64).toNat = 2112 := rfl
      rw [hbuf, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega
    have hs1sp : s1.stackSp = buf := by
      have := ((stackAlloc_ok_iff ..).mp hal).2
      rw [this]
    have h41 : 41 ≤ s1.stackSp.toNat := by rw [hs1sp]; omega
    have hcl := hclk
    unfold getClockSlotAndTs at hcl
    svm_symexec hcl
    have hs0sp : (st 0).stackSp = s2.stackSp := by rw [hS]; rfl
    unfold MathSpecs.StackStep at hstack
    have hstk0 : (st 0).stackSp.toNat ≤ buf.toNat ∧ buf.toNat ≤ (st 0).stackSp.toNat + 40 := by
      rw [hs0sp]; rw [hs1sp] at hstack; omega
    have hsl := oa_chain_seed_slots percProg progId buf _ hk8 c r st hNW (by omega) hstk0
      (fun j hj => by have := hall j hj; rwa [UInt64.zero_add] at this) hAd q8 hSP j hj
    have e10 := (storeU8_ok_iff ..).mp hst
    have cD : CM_DATA.toNat = 1768 := rfl
    have keepR : ∀ a : UInt64, buf.toNat + 40 ≤ a.toNat → a.toNat + 8 ≤ buf.toNat + 1768 →
        s11.readU64 a = q8.readU64 a := by
      intro a h1 h2
      have hA := a.toNat_lt
      rw [hs10₅, r64_w64 _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cD, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cD, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega), hs10₄,
        r64_w64 _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cD, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cD, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega), hs10₃,
        r64_w64 _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cD, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cD, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega), hs10₂,
        r64_w64 _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cD, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cD, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega), hs10₁,
        r64_w64 _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cD, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cD, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega), e10,
        r64_w8 _ _ _ _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cD, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by omega)]
    have cJ : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat']; omega
    have cS : CM_SEEDS.toNat = 1320 := rfl
    have cG : CM_SIGNERS.toNat = 1192 := rfl
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := hsl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [keepR _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega)]; exact t1
    · rw [keepR _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega)]; exact t2
    · rw [keepR _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega)]; exact t3
    · rw [keepR _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega)]; exact t4
    · rw [keepR _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega)]; exact t5
    · rw [keepR _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega)]; exact t6
    · rw [keepR _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega)]; exact t7
    · rw [keepR _ (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega) (by simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, cS, cG, cJ, UInt64.reduceToNat, Nat.mod_eq_of_lt]; omega)]; exact t8
  refine ⟨n, percProg, ix, progId, hParse, _, rfl, hk.1, hk.2, hn, buf, c, r, st, s11, hNW,
    ⟨s1, s2, cs, ct, hal, hclk, hS, ?_, ?_, ?_, ?_, ?_⟩, ?_, hr, fun j hj => ?_,
    ⟨q8, s10, by rw [hend']; exact ⟨q1, q2, q3, q4, q5, q6, q7, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7⟩, hst, hwi0⟩, call.run, call.trace, r1, r8, r2, r3, r4, r5, hseed⟩
  rotate_left 5
  · rw [hst0, hc, hs8]; exact (nextCursor_ok_iff ..).mpr ⟨rfl, hfirst'⟩
  · have hg := hall j hj
    rw [UInt64.zero_add] at hg
    exact ⟨hg, oracleAdapter_crankGroup_respects_pin_and_auth _ _ _ _ _ _ _ _ _ _ hNW hg⟩
  all_goals rw [hS]
  · iterate 4 rw [r64_w64]
    · exact SvmState.readU64_writeU64_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, cC, cP, UInt64.reduceToNat,
      Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · iterate 3 rw [r64_w64]
    · exact SvmState.readU64_writeU64_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, cC, cP, UInt64.reduceToNat,
      Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · iterate 2 rw [r64_w64]
    · exact SvmState.readU64_writeU64_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, cC, cP, UInt64.reduceToNat,
      Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · rw [r64_w64]
    · exact SvmState.readU64_writeU64_same _ _ _
    all_goals (simp (disch := omega) only [UInt64.toNat_add, cC, cP, UInt64.reduceToNat,
      Nat.mod_eq_of_lt, UInt64.add_zero]; omega)
  · exact SvmState.readU64_writeU64_same _ _ _


/-- The Op 5 group chain (the older, weaker projection of `oracleAdapter_crankMany_chain_to_cpi`, kept under its
    name): groups `j < k` chain through `crankGroup`, each with `GroupPinAuth` and `GroupPdaBind` at its entry
    state. The ends (`st 0`, `buf`) are anchored in the combined theorem; here they are only existential. -/
theorem oracleAdapter_crankMany_respects_pin_and_auth (input : Ptr) (s s' : SvmState)
    (hSp : 2112 ≤ s.stackSp.toNat) (h : handleCrankMany input s = .ok () s') :
    ∃ n percProg ix progId, Input.parseIxOnly input s = .ok (n, percProg, ix, progId) s ∧
    ∃ k, k = (s.readU8 (ix.ptr + 1)).toUInt64 ∧ 1 ≤ k ∧ k ≤ 8 ∧ 1 + 4 * k ≤ n ∧
    ∃ (buf : UInt64) (cur rem : Nat → UInt64) (st : Nat → SvmState),
      nextCursor percProg (st 0) = .ok (cur 0) (st 0) ∧ rem 0 = n - 1 ∧
      (∃ sw s9, SeedPtrsWritten buf (st k.toNat) sw ∧ storeU8 (buf + CM_DATA) 0 27 sw = .ok () s9) ∧
      ∀ j, j < k.toNat → crankGroup percProg progId (rem j) (cur j) buf (UInt64.ofNat j) (st j) =
        .ok (cur (j + 1), rem j - rem (j + 1)) (st (j + 1)) ∧
        GroupPinAuth percProg progId (rem j) (cur j) (st j) ∧
        GroupPdaBind (cur j) buf progId (UInt64.ofNat j) (st j) := by
  obtain ⟨n, percProg, ix, progId, hParse, k, hk, h1, h8, hn, buf, cur, rem, st, ready, _, _, hcur, hrem, hgr,
    ⟨sw, s10, hsw, hs10, _⟩, _⟩ := oracleAdapter_crankMany_chain_to_cpi input s s' hSp h
  exact ⟨n, percProg, ix, progId, hParse, k, hk, h1, h8, hn, buf, cur, rem, st, hcur, hrem, ⟨sw, s10, hsw, hs10⟩, hgr⟩

/-- Premise (honest): `hSp : 2112 ≤ s.stackSp.toNat`, i.e. the Op 5 batch buffer (`CM_SIZE = 2112` bytes,
    already a multiple of 8, so it is also the rounded allocation) is allocated without the stack pointer
    wrapping. Besides the CPI target/shape, the instruction's metas pointer is exported:
    `ready.readU64 (buf + 8) = buf + CM_METAS`. -/
theorem oracleAdapter_crankMany_cpi_target_and_shape (input : Ptr) (s s' : SvmState)
    (hSp : 2112 ≤ s.stackSp.toNat) (h : handleCrankMany input s = .ok () s') :
    ∃ n percProg ix progId, Input.parseIxOnly input s = .ok (n, percProg, ix, progId) s ∧
    ∃ k, k = (s.readU8 (ix.ptr + 1)).toUInt64 ∧ 1 ≤ k ∧ k ≤ 8 ∧
    ∃ buf ready, sysInvokeSignedC buf (buf + CM_INFOS) (2 * k) (buf + CM_SIGNERS) k ready = .ok 0 s' ∧
    s'.cpiTrace = ready.cpiTrace ++
      [decodeCpiInvocation ready.mem buf (buf + CM_INFOS) (2 * k) (buf + CM_SIGNERS) k
        ready.callerProgramId ready.txDataAllocated] ∧
    ready.readU64 buf = keyPtr percProg ∧ ready.readU64 (buf + 8) = buf + CM_METAS ∧
    ready.readU64 (buf + 16) = 2 * k ∧
    ready.readU64 (buf + 24) = buf + CM_DATA ∧ ready.readU64 (buf + 32) = 1 + 17 * k ∧
    ready.readU8 (buf + CM_DATA) = 27 := by
  obtain ⟨n, percProg, ix, progId, hParse, k, hk, h1, h8, hn, buf, cur, rem, st, ready, _, _, _, _, _, _, hr1, hr2,
    hr3, hr4, hr5, hr6, hr7, hr8, _⟩ := oracleAdapter_crankMany_chain_to_cpi input s s' hSp h
  exact ⟨n, percProg, ix, progId, hParse, k, hk, h1, h8, buf, ready, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8⟩
/-- The adapter dispatcher succeeds only on the live opcodes 0 (init), 1 (crank) and 5 (crank-many);
    retired ops 2, 3, 4 and every other byte fail. -/
theorem oracleAdapter_dispatch_live_opcodes (input : Ptr) (s s' : SvmState)
    (h : dispatch input s = .ok () s') :
    ∃ n adp ix progId, Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ ix.len ≥ 1 ∧
    (s.readU8 ix.ptr = 0 ∨ s.readU8 ix.ptr = 1 ∨ s.readU8 ix.ptr = 5) := by
  unfold dispatch at h
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  obtain ⟨hlen, h⟩ := step_require h
  obtain ⟨op, s0, hop, h⟩ := step_bind h
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff ..).mp hop
  refine ⟨n, adp, ix, progId, hParse, by simpa using hlen, ?_⟩
  by_cases h0 : s0.readU8 ix.ptr = 0
  · exact Or.inl h0
  by_cases h1 : s0.readU8 ix.ptr = 1
  · exact Or.inr (Or.inl h1)
  by_cases h5 : s0.readU8 ix.ptr = 5
  · exact Or.inr (Or.inr h5)
  exfalso
  simp [h0, h1, h5, SolanaM.fail] at h
end Percolator.Verify.TypedOracleAdapterSpecs
