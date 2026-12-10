/-
  Percolator.Verify.TypedMultiMarketOutageExit -- PDD fix for Issue #44 Finding 1.

  The exiting user's OWN portfolio holds open legs in TWO markets (the wound-down `m0` and a
  stale sibling `m1 ≠ m0`).  This file proves, directly against the compiled `Core.dispatch`:
    (a) the stale sibling leg is refreshed by a permissionless Op 10 (`RefreshLeg`), so freshness
        at `curSlot` is NOT assumed;
    (b) the `m0` wind-down exit runs (Op 14 -> Op 13 -> Op 16);
    (c) the owner withdraws free capital with Op 7 passing `m1` as the trailing account while the
        `m1` leg is still open.
-/
import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedLiqMeta
import LeanSVM.Verify.TxForward

namespace Percolator.Verify.TypedMultiMarketOutageExit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.TypedAccounts Percolator.Core.Kernels.Specs

private abbrev mOf (b : ByteArray) := Market.readBytes b
private abbrev hOf (b : ByteArray) := PortfolioHeader.readBytes b
private abbrev lOf (b : ByteArray) (i : Nat) := portfolioLayout.readSlotBytes b i
private abbrev cHOf (fD : ByteArray) (i0 : Nat) := clearedH (hOf fD) (lOf fD i0)
private abbrev fitMm (tot c m : UInt64) : Prop := (if tot ≥ c then tot - c else 0).toNat + m.toNat < 2 ^ 64

/-- Portfolio header right after the Op 10 refresh of open leg `l` of a zero-effective-position market
record with floor `minMm`. -/
@[reducible] def refreshedH (H : PortfolioHeader) (l : Leg) (minMm : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ l.cachedMm then H.totalMm - l.cachedMm else 0) + minMm
           totalIm := (if H.totalIm ≥ l.cachedIm then H.totalIm - l.cachedIm else 0) + minMm
           capital := (lockRebal l.lockedMm minMm H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal l.lockedMm minMm H.capital H.totalLockedMm).2.2 }

private abbrev rHOf (sD fD : ByteArray) (i0 i1 : Nat) := refreshedH (cHOf fD i0) (lOf fD i1) (mOf sD).minMm

/-- Leg record right after the Op 10 refresh. -/
@[reducible] def refreshedL (l : Leg) (M : Market) (H : PortfolioHeader) (slot : UInt64) : Leg :=
  { l with cachedMm := M.minMm, cachedIm := M.minMm, lastRefreshSlot := slot, bankruptMark := 0
           postOracle := (if (M.lastOracleSlot == slot) = true then 1 else 0)
           lockedMm := (lockRebal l.lockedMm M.minMm H.capital H.totalLockedMm).1 }

/-- A side-selected 64-bit load is the side-selected field. -/
theorem load_sideSel (s : SvmState) (mData : Ptr) (side : UInt8) (offL offS vL vS : UInt64)
    (hL : s.readU64 (mData + offL) = vL) (hS : s.readU64 (mData + offS) = vS) :
    loadU64 mData (if (side == SIDE_LONG) = true then offL else offS) s =
      .ok (if side = SIDE_LONG then vL else vS) s := by
  by_cases h : side = SIDE_LONG
  · simp only [beq_iff_eq, h, ite_true]
    svm_fwd
  · simp only [beq_iff_eq, h, ite_false]
    svm_fwd

private theorem newMarginNat_zero_eff {L : Leg} {M : Market} (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hoi : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0) (bps : UInt64) :
    newMarginNat L M bps = M.minMm.toNat := by
  have he := effNat_zero (L := L) (M := M) (.inr (.inr hoi))
  simp only [newMarginNat, he, marginAdlFloorNat, ↓reduceIte]
  by_cases h : 0 < M.minMm.toNat
  · simp [hs, hr, h]
  · simp [show M.minMm.toNat = 0 by omega]

/-- `settleAndRefreshLeg ... (allowBankrupt := false)` (the Op 10 call) on a settled open leg of a
zero-effective-position (stale/abandoned) market refreshes the cached margins to exactly `minMm`. -/
private theorem settle_run_f {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort)) (hp : L.posPnl = 0)
    (h0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : fitMm H.totalMm L.cachedMm M.minMm) (hIm : fitMm H.totalIm L.cachedIm M.minMm)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (b : UInt64) (s' : SvmState), Core.Kernels.settleAndRefreshLeg d m p i curSlot false s = .ok b s' ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M (refreshedH H L M.minMm) (refreshedL L M H curSlot) ∧
      LockFacts L.lockedMm M.minMm H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK f c L.entryK
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 0
  have c2' : Ctx s0 s2 d m p (Core.Kernels.legPtrAt p i) D M H L := c2.cc rfl rfl rfl (by
    cases L
    cases hp
    rfl)
  obtain ⟨s', hsync, _⟩ := sync_total pf hi curSlot c2' (.inr (.inr h0)) hMm hIm hlock hcap
  obtain ⟨nM, nI, hnM, hnI, cs, hLF, -⟩ := syncLegMargins_spec pf hi curSlot s2 s' c2'.rd c2'.rm c2'.rh c2'.rl
    ⟨sp2 ▸ sp1 ▸ hSp.1, sp2 ▸ sp1 ▸ hSp.2⟩ hsync
  obtain rfl : nM = M.minMm := UInt64.toNat_inj.mp (hnM.trans (newMarginNat_zero_eff hs hr h0 M.mmBps))
  obtain rfl : nI = M.minMm := UInt64.toNat_inj.mp (hnI.trans (newMarginNat_zero_eff hs hr h0 M.imBps))
  refine ⟨0, s', ?_, c2'.trans cs, hLF⟩
  unfold Core.Kernels.settleAndRefreshLeg
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩)
    (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩)
      (bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl c.rl.symm, rfl⟩) ?_))
  rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr)]
  refine bind_step (load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
    (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm))
    (bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK c.rl.symm, rfl⟩) ?_)
  rw [← hk, ite_eq_right (by simp only [gt_iff_lt, UInt64.lt_irrefl, not_false_eq_true]),
    ite_eq_right (by simp only [gt_iff_lt, UInt64.lt_irrefl, not_false_eq_true])]
  exact bind_step h1 (bind_step (by
      rw [hp]
      rfl : Core.Kernels.realizeWinnerPnl d m p L.posPnl s1 = .ok 0 s1)
    (bind_step h2 (bind_step hsync rfl)))

private theorem freeLegIfEmpty_open (p i : UInt64) (s : SvmState) (L : Leg)
    (hL : Leg.read s (Core.Kernels.legPtrAt p i) = L) (hs : L.side ≠ SIDE_FLAT) :
    Core.Kernels.freeLegIfEmpty p i s = .ok () s := by
  let ptr := Core.Kernels.legPtrAt p i
  have side : s.readU8 (ptr + Leg.sideOff) ≠ SIDE_FLAT := by
    change (Leg.read s ptr).side ≠ SIDE_FLAT
    rwa [hL]
  have nonempty : ¬ (s.readU8 (ptr + Leg.sideOff) == SIDE_FLAT && s.readU64 (ptr + Leg.rawBasisOff) == 0 &&
      s.readU64 (ptr + Leg.posPnlOff) == 0 && s.readU64 (ptr + Leg.lockedMmOff) == 0) = true := by
    simp only [beq_false_of_ne side, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  by_cases active : (s.readU8 (ptr + Leg.activeOff) != 0) = true
  · svm_fwd
  · svm_fwd

/-- Byte-level hypotheses of an Op 10 refresh of slot `idx` of market `m` in portfolio `f`. -/
def RefreshHyps (dexKey mktKey : Pubkey) (m f d : ChainAcct) (idx : UInt64) : Prop :=
  ((Dex.readBytes d.data).magic = MAGIC_DEX ∧ (mOf m.data).magic = MAGIC_MARKET ∧
    (hOf f.data).magic = MAGIC_PORTFOLIO) ∧ ((mOf m.data).dex = dexKey ∧ (hOf f.data).dex = dexKey) ∧
  ((mOf m.data).status = STATUS_ACTIVE ∨ (mOf m.data).status = STATUS_WINDDOWN) ∧ idx.toNat < 8 ∧
  (∀ j < idx.toNat, (lOf f.data j).active = 0 ∨ (lOf f.data j).marketId ≠ (mOf m.data).marketId) ∧
  ((lOf f.data idx.toNat).active ≠ 0 ∧ (lOf f.data idx.toNat).marketId = (mOf m.data).marketId ∧
    (lOf f.data idx.toNat).market = mktKey ∧ (lOf f.data idx.toNat).side ≠ SIDE_FLAT ∧
    0 < (lOf f.data idx.toNat).rawBasis.toNat) ∧
  ((lOf f.data idx.toNat).entryK = (if (lOf f.data idx.toNat).side = SIDE_LONG then (mOf m.data).kLong else
    (mOf m.data).kShort) ∧ (lOf f.data idx.toNat).posPnl = 0) ∧
  ((if (lOf f.data idx.toNat).side = SIDE_LONG then (mOf m.data).oiLong else (mOf m.data).oiShort) = 0) ∧
  fitMm (hOf f.data).totalMm (lOf f.data idx.toNat).cachedMm (mOf m.data).minMm ∧
  fitMm (hOf f.data).totalIm (lOf f.data idx.toNat).cachedIm (mOf m.data).minMm ∧
  (lOf f.data idx.toNat).lockedMm.toNat ≤ (hOf f.data).totalLockedMm.toNat ∧
  (hOf f.data).capital.toNat + (hOf f.data).totalLockedMm.toNat < 2 ^ 64

def refreshIx : ByteArray := ⟨#[IxOp.refreshLeg]⟩

theorem op10_refreshLeg_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat) (idx : UInt64) (H : RefreshHyps dexKey mktKey m f d idx) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) = .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      let M0 := Market.readBytes m.data
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        f'.data.size = f.data.size ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data = M0 ∧
        PortfolioHeader.readBytes f'.data =
          { h with totalMm := (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0) + M0.minMm
                   totalIm := (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0) + M0.minMm
                   capital := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).2.1
                   totalLockedMm := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).2.2 } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          { l with cachedMm := M0.minMm, cachedIm := M0.minMm, lastRefreshSlot := c.slot, bankruptMark := 0
                   postOracle := (if (M0.lastOracleSlot == c.slot) = true then 1 else 0)
                   lockedMm := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).1 } ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
        LockFacts l.lockedMm M0.minMm h.capital h.totalLockedMm) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨magic, linked, live, idxLt, first, target, settled, zeroOi, mmFits, imFits, lockFits, capFits⟩ := H
  let metas := op17Metas dexKey mktKey pflKey
  let b : TxSlotBundle c metas [] refreshIx pid 3 := mkStrictBundle bounds (by simp [metas, op17Metas]) (fun j =>
    txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa [metas, op17Metas] using distinct) j.val j.isLt)
  let dp := b.dataPtr 0
  let mp := b.dataPtr 1
  let fp := b.dataPtr 2
  have nd (i : Fin 3) : b.nonDup i = true := rfl
  have wr (i : Fin 3) : metaIsWritable metas (b.key i) = true := match i with
    | 0 | 1 | 2 => by simp [metas, op17Metas, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  obtain ⟨rfl, rfl, rfl⟩ : b.acct 0 = d ∧ b.acct 1 = m ∧ b.acct 2 = f :=
    ⟨slot_acct b hd, slot_acct b hm, slot_acct b hf⟩
  have ownD := owned_magic b (nd 0) hd owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (nd 1) hm owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (nd 2) hf owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, dspan⟩ := b.lift_checkOwnedMagic (nd 0) (by decide) ownD
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic (nd 1) (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic (nd 2) (by decide) ownF
  obtain ⟨ds, ms, fs⟩ : Dex.size.toNat ≤ (b.acct 0).data.size ∧ Market.size.toNat ≤ (b.acct 1).data.size ∧
      portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size :=
    ⟨Nat.le_of_eq size.1.symm, Nat.le_of_eq size.2.1.symm, Nat.le_of_eq size.2.2.symm⟩
  have preD := Dex.readBytes_eq_read_pre b (nd 0) ds
  have preM := Market.readBytes_eq_read_pre b (nd 1) ms
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := 2) (nd 2) fs
  change hOf (b.acct 2).data = PortfolioHeader.read b.sPre fp at preF
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample b
  have leg (j : UInt64) (hj : j.toNat < 8) : portfolioLayout.readSlot clk fp j = lOf (b.acct 2).data j.toNat :=
    (leg_read_of_frame fspan hj clockFrame).trans (by simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm)
  have market : Market.read clk mp = mOf (b.acct 1).data :=
    (Market.read_eq_of_memStackOr mspan clockFrame (by simp)).trans preM.symm
  have mkeyClock : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = mktKey :=
    (u64_add_0 _ ▸ clockFrame.readPubkey_outside (b.keyPtr_spanValid (i := 1) (nd 1)) (off := 0) (by decide)
      (by simp)).trans (b.lift_read_keyPtr (i := 1) (nd 1))
  have pf : PFrame dp mp fp := ⟨dspan, mspan, fspan,
    b.lift_disj_data (i := 0) (j := 1) (by decide) (nd 0) (nd 1) ds ms,
    b.lift_disj_data (i := 0) (j := 2) (by decide) (nd 0) (nd 2) ds fs,
    b.lift_disj_data (i := 1) (j := 2) (by decide) (nd 1) (nd 2) ms fs⟩
  have c0 : Ctx clk clk dp mp fp (Core.Kernels.legPtrAt fp idx) (Dex.readBytes (b.acct 0).data)
      (mOf (b.acct 1).data) (hOf (b.acct 2).data) (lOf (b.acct 2).data idx.toNat) :=
    ⟨(Dex.read_eq_of_memStackOr dspan clockFrame (by simp)).trans preD.symm, market,
      (PortfolioHeader.read_eq_of_memStackOr (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid clockFrame
        (by simp)).trans preF.symm, leg idx idxLt, MemStackOr.refl _ _⟩
  obtain ⟨_, sa, hsettle, cs, hLF1⟩ := settle_run_f pf idxLt c.slot c0 ⟨clockSp ▸ by decide, clockSp ▸ by decide⟩
    target.2.2.2.1 target.2.2.2.2 settled.1 settled.2 zeroOi mmFits imFits lockFits capFits
  have hrun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO b.sPre = .ok () sa := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack b (nd 0) (nd 1) (nd 2)) (bind_step (bind_step (writable b (i := 0)
      (nd 0) (wr 0)) (bind_step (writable b (i := 1) (nd 1) (wr 1)) (bind_step (writable b (i := 2) (nd 2) (wr 2))
        (bind_step ownD (bind_step ownM ownF))))) ?_)
    refine bind_step ((Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex preM).symm.trans
      (linked.1.trans (b.lift_read_keyPtr (i := 0) (nd 0)).symm), rfl⟩) (bind_step ((PortfolioHeader.require_dex_ok_iff
      ..).mpr ⟨(congrArg PortfolioHeader.dex preF).symm.trans (linked.2.trans (b.lift_read_keyPtr (i := 0)
      (nd 0)).symm), rfl⟩) (bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status preM, rfl⟩)
      (bind_step (guard ((Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr))) (bind_step clock
      (bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId market.symm, rfl⟩) ?_)))))
    refine bind_step (find_leg_from_slots idxLt leg first ⟨target.1, target.2.1⟩) (bind_step (guard (decide_eq_true
      (UInt64.lt_iff_toNat_lt.mpr idxLt))) (bind_step ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market
      (leg idx idxLt)).trans (target.2.2.1.trans mkeyClock.symm), rfl⟩) ?_))
    rw [ite_eq_right (by decide : ¬ (UInt64.ofNat refreshIx.size ≥ 2))]
    refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    dsimp only
    rw [ite_eq_right (by decide : ¬ ((0 : UInt8) == 2) = true)]
    exact bind_step (guard (by decide : ((0 : UInt8) == 0) = true))
      (bind_step hsettle (freeLegIfEmpty_open fp idx sa _ cs.rl (by simpa using target.2.2.2.1)))
  have writes : MemStackOr b.sPre sa (b.inDirtyDataSlots [0, 1, 2]) := WireAuto.MemStackOr.stack_then clockFrame
    ((op17_wall_of_ctx (pf.leg idxLt) cs).weaken fun _ => op17_wall_slots b (nd 0) (nd 1) (nd 2) ds ms fs idxLt fspan)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl writes (nd 0) hd ds (wr 0)
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl writes (nd 1) hm ms (wr 1)
  obtain ⟨f', hf', fOwn, fSz, _, fHdr, fSlots, _⟩ := portfolioLayout.readBytes_commitTx b rfl writes (nd 2) hf fs (wr 2)
  refine ⟨sa, (route_serialized bounds (by decide)).trans hrun, ⟨d', m', f', hd', hm', hf', dOwn.trans owner.1,
    mOwn.trans owner.2.1, fOwn.trans owner.2.2, dSz, mSz, fSz, dRead.trans cs.rd, mRead.trans cs.rm,
    (fHdr : _ = PortfolioHeader.read sa fp).trans cs.rh, ?_, fun j hj hne => ?_, hLF1⟩, fun key h1 h2 h3 =>
    commitTx_not_writable_eq _ _ _ _ (by simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1),
      beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h3)])⟩
  · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    exact cs.rl
  · have hjn : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [fSlots j hj]
    exact (Ctx.other_leg pf idxLt (by omega : (UInt64.ofNat j).toNat < 8)
      (fun e => hne (hjn.symm.trans (congrArg UInt64.toNat e.symm))) cs).trans (by
      simpa only [hjn] using! leg (UInt64.ofNat j) (by omega))

private theorem freshContext_writes (s : SvmState) (buf progId trail : Ptr)
    (bound : buf.toNat + 40 ≤ STACK_MEM_HI.toNat) :
    let t := (((s.writeU64 (buf + 0) progId).writeU64 (buf + 8) 0).writeU64 (buf + 16) 0).writeU64
      (buf + 24) trail |>.writeU64 (buf + 32) 1
    MemStackOr s t (fun _ => False) ∧ t.readU64 (buf + 0) = progId ∧ t.readU64 (buf + 8) = 0 ∧
      t.readU64 (buf + 16) = 0 ∧ t.readU64 (buf + 24) = trail ∧ t.readU64 (buf + 32) = 1 := by
  have width : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have top (off : UInt64) (fit : off.toNat + 8 ≤ 40) : (buf + off).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  refine ⟨(CpiBufAuto.stackOnly_writeU64 progId (top 0 (by decide))).trans_same
    ((CpiBufAuto.stackOnly_writeU64 0 (top 8 (by decide))).trans_same ((CpiBufAuto.stackOnly_writeU64 0
      (top 16 (by decide))).trans_same ((CpiBufAuto.stackOnly_writeU64 trail (top 24 (by decide))).trans_same
        (CpiBufAuto.stackOnly_writeU64 1 (top 32 (by decide)))))), ?_, ?_, ?_, ?_, ?_⟩
  all_goals svm_raw_read

theorem op7_core_withdraw_open {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64} {trailStart : Ptr} {s : SvmState}
    (hParse : parseStrict7Trail input PErr.aliasedAccounts s =
      .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, 1, ix, progId) s)
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 1024 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hCallerL : s.callerProgramId.length = 32) (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat)
    (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64) (hPflHi : STACK_MEM_HI.toNat ≤ pfl.toNat)
    (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64) (hTokHi : STACK_MEM_HI.toNat ≤ tokProg.toNat)
    (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hVaultHi : STACK_MEM_HI.toNat ≤ vaultPda.toNat)
    (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64) (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat)
    (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64) (hDestHi : STACK_MEM_HI.toNat ≤ destTok.toNat)
    (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64) (hDisjDP : spansDisjoint dex (88 + DexOff.size) pfl (88 +
      PflOff.size)) (hDisjDV : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0) (hDexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0)
    (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0) (hVaultWr : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0)
    (hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0) (hDexOwn : accOwner s dex = readPubkey s progId)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size) (hDexMagic : s.readU32 (AccountView.dataPtr dex +
      DexOff.magic) = MAGIC_DEX) (hPflOwn : accOwner s pfl = readPubkey s progId)
    (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size) (hPflMagic : s.readU32 (AccountView.dataPtr pfl +
      PflOff.magic) = MAGIC_PORTFOLIO) (hPflDex : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker)
    (hVaultND : s.mem vaultPda = ABI.nonDupMarker) (hTokId : accKey s tokProg = splTokenProgId)
    (hDexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hSpAlign : s.stackSp.toNat % 8 = 0) (hLoop : ∀ (fc : Ptr) (sF0 : SvmState), fc.toNat = s.stackSp.toNat - 80 →
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF0.mem x = s.mem x) →
      sF0.readU64 (fc + 0) = progId → sF0.readU64 (fc + 8) = 0 → sF0.readU64 (fc + 16) = 0 →
      sF0.readU64 (fc + 24) = trailStart → sF0.readU64 (fc + 32) = 1 → sF0.stackSp = fc →
      sF0.cpiHandler = s.cpiHandler → sF0.callerProgramId = s.callerProgramId →
      sF0.txDataAllocated = s.txDataAllocated → ∃ sF : SvmState,
      Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) fc s.slot 0 true sF0 = .ok () sF ∧
        512 ≤ sF.stackSp.toNat ∧ sF.stackSp.toNat ≤ fc.toNat ∧
        (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF.mem x = sF0.mem x) ∧ sF.cpiHandler = sF0.cpiHandler ∧
        sF.callerProgramId = sF0.callerProgramId ∧ sF.txDataAllocated = sF0.txDataAllocated)
    (hCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
      (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤ ((s.readU64 (AccountView.dataPtr pfl +
      PflOff.capital)).toNat - amount.toNat) + (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId)
    (hDestOwn : accOwner s destTok = splTokenProgId) (hVaultSz : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165)
    (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82) (hDestSz : s.readU64 (destTok + ABI.accDataLenOffset) =
      165) (hMintInit : s.mem (AccountView.dataPtr mint + 45) = 1) (hMintDec : s.mem (AccountView.dataPtr mint + 44) =
      s.mem (AccountView.dataPtr dex + DexOff.decimals)) (hVaultSt : s.mem (AccountView.dataPtr vaultPda + 108) = 1)
    (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1) (hVaultMint : readPubkey s (AccountView.dataPtr
      vaultPda) = accKey s mint) (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0) (hDestNN : s.readU32 (AccountView.dataPtr destTok +
      109) = 0) (hVaultAuth : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal : amount.toNat ≤ (splBalance s vaultPda).toNat) (hSplNoOv : (splBalance s destTok).toNat + amount.toNat <
      2 ^ 64) (hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex +
      DexOff.vaultBump))) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s', Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧ s'.readU64 (AccountView.dataPtr pfl +
        PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = s.readU64 (AccountView.dataPtr dex +
        DexOff.totalCapital) - amount ∧ s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64
        (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧ splBalance s' vaultPda = splBalance s vaultPda -
        amount ∧ splBalance s' destTok = splBalance s destTok + amount ∧ (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x → ¬ inSpan (AccountView.dataPtr dex +
          DexOff.totalCapital) 8 x → ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x → ¬ inSpan
          (AccountView.dataPtr vaultPda + 64) 8 x → ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x →
        s'.mem x = s.mem x) := by
  have ⟨hiN, c8, c40, c64, c82, c88, c165, c170, c253, cD, cP, hDsz, hPsz⟩ :
      STACK_MEM_HI.toNat = 12884901888 ∧ (8 : UInt64).toNat = 8 ∧ (40 : UInt64).toNat = 40 ∧
      (64 : UInt64).toNat = 64 ∧ (82 : UInt64).toNat = 82 ∧ (88 : UInt64).toNat = 88 ∧
      (165 : UInt64).toNat = 165 ∧ (88 + 82 : UInt64).toNat = 170 ∧ (88 + 165 : UInt64).toNat = 253 ∧
      (88 + DexOff.size).toNat = 224 ∧ (88 + PflOff.size).toNat = 1064 ∧ DexOff.size.toNat = 136 ∧
      PflOff.size.toNat = 976 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ⟨dPtrD, dPtrF, dPtrV, dPtrM, dPtrT⟩ := And.intro (dataPtr_toNat_of_lt (a := dex) (by omega))
    (And.intro (dataPtr_toNat_of_lt (a := pfl) (by omega)) (And.intro (dataPtr_toNat_of_lt (a := vaultPda) (by omega))
      (And.intro (dataPtr_toNat_of_lt (a := mint) (by omega)) (dataPtr_toNat_of_lt (a := destTok) (by omega)))))
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkHi⟩ := op7_clock s (by omega) hSpHi hSpAlign
  have hClkSpN : sClk.stackSp.toNat = s.stackSp.toNat - 40 :=
    (congrArg UInt64.toNat hClkSp).trans ((u64_sub_toNat_noWrap (by omega)).trans (by omega))
  let fc : Ptr := sClk.stackSp - 40
  have hFcNat : fc.toNat = s.stackSp.toNat - 80 := (u64_sub_toNat_noWrap (by omega)).trans (by omega)
  obtain ⟨sFc0, hsFc0⟩ : ∃ sFc0 : SvmState, sFc0 = { sClk with stackSp := fc } := ⟨_, rfl⟩
  obtain ⟨sFc5, hsFc5⟩ : ∃ sFc5 : SvmState, sFc5 = ((((sFc0.writeU64 (fc + 0) progId).writeU64 (fc + 8) 0).writeU64
      (fc + 16) 0).writeU64 (fc + 24) trailStart).writeU64 (fc + 32) 1 := ⟨_, rfl⟩
  have ⟨freshFrame, r0, r8, r16, r24, r32⟩ := freshContext_writes sFc0 fc progId trailStart (by omega)
  rw [← hsFc5] at freshFrame r0 r8 r16 r24 r32
  have ⟨hF0Sp, hF0Cpi, hF0Cid, hF0Al⟩ : sFc5.stackSp = fc ∧ sFc5.cpiHandler = s.cpiHandler ∧
      sFc5.callerProgramId = s.callerProgramId ∧ sFc5.txDataAllocated = s.txDataAllocated := by
    rw [hsFc5, hsFc0]
    exact ⟨rfl, hClkCpi, hClkCid, hClkAl⟩
  have hFc (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) :=
    ((CpiBufAuto.stackOnly_iff.mp freshFrame x hx).trans (by rw [hsFc0])).trans (hClkHi x hx)
  obtain ⟨sF, hFreshOk, hFSpLo, hFSpHi, hFHi, hFCpi, hFCid, hFAl⟩ :=
    hLoop fc sFc5 hFcNat hFc r0 r8 r16 r24 r32 hF0Sp hF0Cpi hF0Cid hF0Al
  have hF (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sF.mem x = s.mem x := (hFHi x hx).trans (hFc x hx)
  let cap := AccountView.dataPtr pfl + PflOff.capital
  let tc := AccountView.dataPtr dex + DexOff.totalCapital
  let vb := AccountView.dataPtr dex + DexOff.vaultBalance
  have ⟨hCapOff, hTcOff, hVbOff⟩ :
      PflOff.capital.toNat = 88 ∧ DexOff.totalCapital.toNat = 96 ∧ DexOff.vaultBalance.toNat = 88 := ⟨rfl, rfl, rfl⟩
  have hCapN : cap.toNat = pfl.toNat + 176 := (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have hTcN : tc.toNat = dex.toNat + 184 := (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have hVbN : vb.toNat = dex.toNat + 176 := (u64_add_toNat_noWrap (by omega)).trans (by omega)
  obtain ⟨sW1, hsW1⟩ : ∃ t, t = sF.writeU64 cap (s.readU64 cap - amount) := ⟨_, rfl⟩
  obtain ⟨sW2, hsW2⟩ : ∃ t, t = sW1.writeU64 tc (s.readU64 tc - amount) := ⟨_, rfl⟩
  obtain ⟨sW3, hsW3⟩ : ∃ t, t = sW2.writeU64 vb (s.readU64 vb - amount) := ⟨_, rfl⟩
  have rdF (p : Ptr) (lo : STACK_MEM_HI.toNat ≤ p.toNat) (hi : p.toNat + 8 ≤ 2 ^ 64) : sF.readU64 p = s.readU64 p :=
    op7_readU64_of_eqHi hF lo hi
  have dDP : pfl.toNat + 1064 ≤ dex.toNat ∨ dex.toNat + 224 ≤ pfl.toNat := by
    unfold spansDisjoint at hDisjDP
    omega
  have uDj {t : SvmState} {a p v : UInt64} (h : STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ 2 ^ 64 ∧ (a.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ a.toNat)) :
      (t.writeU64 a v).readU64 p = t.readU64 p :=
    readU64_writeU64_disjoint_span t a p v (by omega) (by omega) (by
      unfold spansDisjoint
      omega)
  have tcEq : sW1.readU64 tc = s.readU64 tc := by
    rw [hsW1]
    exact (uDj (by omega)).trans (rdF tc (by omega) (by omega))
  have vbEq : sW2.readU64 vb = s.readU64 vb := by
    rw [hsW2, hsW1]
    exact (uDj (by omega)).trans ((uDj (by omega)).trans (rdF vb (by omega) (by omega)))
  have capW : sW3.readU64 cap = s.readU64 cap - amount := by
    rw [hsW3, hsW2, hsW1]
    exact (uDj (by omega)).trans ((uDj (by omega)).trans (SvmState.readU64_writeU64_same ..))
  have tcW : sW3.readU64 tc = s.readU64 tc - amount := by
    rw [hsW3, hsW2]
    exact (uDj (by omega)).trans (SvmState.readU64_writeU64_same ..)
  have hW : MemStackOr s sW3 (fun x => ((False ∨ inSpan cap 8 x) ∨ inSpan tc 8 x) ∨ inSpan vb 8 x) := by
    rw [hsW3, hsW2, hsW1]
    exact (((CpiBufAuto.stackOnly_of_forall hF).trans (CpiBufAuto.memStackOr_writeU64 _ (by omega))).trans
      (CpiBufAuto.memStackOr_writeU64 _ (by omega))).trans (CpiBufAuto.memStackOr_writeU64 _ (by omega))
  have unch {a : AccountView} (sz : UInt64) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 + sz.toNat < 2 ^ 64)
      (dD : spansDisjoint dex (88 + DexOff.size) a (88 + sz))
      (dP : spansDisjoint pfl (88 + PflOff.size) a (88 + sz)) :
      CpiBufAuto.HdrEq s sW3 a ∧ AccMemUnchanged s sW3 (AccountView.dataPtr a) sz ∧
        SpanValid (AccountView.dataPtr a) sz := by
    have nw : (88 + sz).toNat = 88 + sz.toNat := u64_add_toNat_noWrap (by omega)
    have hu : AccMemUnchanged s sW3 a (88 + sz) := hW.accMemUnchanged ⟨lo, by omega⟩ fun x hx hh => by
      unfold spansDisjoint at dD dP
      simp only [inSpan, false_or] at hx hh
      omega
    have hd := hu.subspan ⟨lo, by omega⟩ (off := 0) (subSz := 88) (by simp [nw])
    rw [u64_add_0] at hd
    have dpa : (AccountView.dataPtr a).toNat = a.toNat + 88 := dataPtr_toNat_of_lt (by omega)
    exact ⟨CpiBufAuto.HdrEq.of_unchanged ⟨lo, by omega⟩ hd,
      hu.subspan ⟨lo, by omega⟩ (off := 88) (subSz := sz) (by simp [nw]), ⟨by omega, by omega⟩⟩
  have uX : AccMemUnchanged s sW3 dex 88 := hW.accMemUnchanged ⟨hDexHi, by omega⟩ fun x hx hh => by
    simp only [inSpan, false_or] at hx hh
    omega
  obtain ⟨hV, dV, vV⟩ := unch 165 hVaultHi hVaultNW hDisjDV hDisjPV
  obtain ⟨hT, dT, vT⟩ := unch 165 hDestHi hDestNW hDisjDD hDisjPD
  obtain ⟨hM, dM, vM⟩ := unch 82 hMintHi hMintNW hDisjDM hDisjPM
  obtain ⟨hK, -, -⟩ := unch 0 hTokHi (by simpa using hTokNW) hDisjDT hDisjPT
  have ⟨hW3Sp, hW3Cpi, hW3Al, hW3Cid⟩ : sW3.stackSp = sF.stackSp ∧ sW3.cpiHandler = sF.cpiHandler ∧
      sW3.txDataAllocated = sF.txDataAllocated ∧ sW3.callerProgramId = sF.callerProgramId := by
    rw [hsW3, hsW2, hsW1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have balV : splBalance sW3 vaultPda = splBalance s vaultPda := (dV.readU64 vV (off := 64) (by decide)).symm
  have balT : splBalance sW3 destTok = splBalance s destTok := (dT.readU64 vT (off := 64) (by decide)).symm
  have dexKey : accKey sW3 dex = accKey s dex :=
    (uX.readPubkey ⟨hDexHi, by omega⟩ (off := ABI.accKeyOffset) (by decide)).symm
  have vmV : readPubkey sW3 (AccountView.dataPtr vaultPda) = readPubkey s (AccountView.dataPtr vaultPda) := by
    simpa only [u64_add_0] using (dV.readPubkey vV (off := 0) (by decide)).symm
  have dmT : readPubkey sW3 (AccountView.dataPtr destTok) = readPubkey s (AccountView.dataPtr destTok) := by
    simpa only [u64_add_0] using (dT.readPubkey vT (off := 0) (by decide)).symm
  obtain ⟨sCpi, hCpiRun, hCpiVBal, hCpiDBal, hCpiFrame⟩ :=
    tokenTransferCheckedSigned_succeeds_agave (tokProg := tokProg) (vaultPda := vaultPda) (mint := mint)
      (destTok := destTok) (dex := dex) (amount := amount) (dec := s.mem (AccountView.dataPtr dex + DexOff.decimals))
      (bump := s.mem (AccountView.dataPtr dex + DexOff.vaultBump)) (tagU32 := TAG_DEX_VAULT) (s := sW3)
      (hW3Cpi.trans (hFCpi.trans (hF0Cpi.trans hCpi))) (hW3Sp ▸ hFSpLo)
      (hW3Sp ▸ Nat.le_trans hFSpHi (by omega)) ((hW3Al.trans (hFAl.trans hF0Al)) ▸ hTxAlloc)
      ((hW3Cid.trans (hFCid.trans hF0Cid)) ▸ hCallerL) hDexHi (by omega) hTokHi hTokNW hVaultHi hVaultNW hMintHi
      hMintNW hDestHi hDestNW (fun h => hVaultWr (hV.isWritable.symm.trans h))
      (fun h => hDestWr (hT.isWritable.symm.trans h)) (hK.key.trans hTokId) (hV.owner.trans hVaultOwn)
      (hM.owner.trans hMintOwn) (hT.owner.trans hDestOwn) (hV.dataLen.trans hVaultSz) (hM.dataLen.trans hMintSz)
      (hT.dataLen.trans hDestSz) ((dM.readU8 vM (off := 45) (by decide)).symm.trans hMintInit)
      ((dM.readU8 vM (off := 44) (by decide)).symm.trans hMintDec)
      ((dV.readU8 vV (off := 108) (by decide)).symm.trans hVaultSt)
      ((dT.readU8 vT (off := 108) (by decide)).symm.trans hDestSt)
      (vmV.trans (hVaultMint.trans hM.key.symm)) (dmT.trans (hDestMint.trans hM.key.symm))
      ((dV.readU32 vV (off := 109) (by decide)).symm.trans hVaultNN)
      ((dT.readU32 vT (off := 109) (by decide)).symm.trans hDestNN)
      ((dV.readPubkey vV (off := 32) (by decide)).symm.trans (hVaultAuth.trans hV.key.symm))
      (fun e => hDestNeV (hT.key.symm.trans (e.symm.trans hV.key)))
      (fun e => hMintNeD (hM.key.symm.trans (e.trans hT.key)))
      hDisjVD (balV.symm ▸ hSplBal) (balT.symm ▸ hSplNoOv) (by
        rw [dexKey, hV.key, hW3Cid, hFCid, hF0Cid]
        exact hPda) (hV.key.symm ▸ hPdaOffCurve)
  have v64 : (AccountView.dataPtr vaultPda + 64).toNat = vaultPda.toNat + 152 :=
    (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have d64 : (AccountView.dataPtr destTok + 64).toNat = destTok.toNat + 152 :=
    (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have cpiRd (a : AccountView) (n p : UInt64) (lo : STACK_MEM_HI.toNat ≤ a.toNat)
      (hV : spansDisjoint a n vaultPda (88 + 165)) (hD : spansDisjoint a n destTok (88 + 165))
      (sub : a.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ a.toNat + n.toNat) (hi : p.toNat + 8 ≤ 2 ^ 64) :
      sCpi.readU64 p = sW3.readU64 p := by
    unfold spansDisjoint at hV hD
    exact readU64_eq_of_memEqRange hi fun x ⟨_, _⟩ => hCpiFrame x (by omega)
      (by
        unfold inSpan
        omega)
      (by
        unfold inSpan
        omega)
  refine ⟨sCpi, ?_, (cpiRd pfl _ cap hPflHi hDisjPV hDisjPD ⟨by omega, by omega⟩ (by omega)).trans capW,
    (cpiRd dex _ tc hDexHi hDisjDV hDisjDD ⟨by omega, by omega⟩ (by omega)).trans tcW,
    (cpiRd dex _ vb hDexHi hDisjDV hDisjDD ⟨by omega, by omega⟩ (by omega)).trans (by
      rw [hsW3]
      exact SvmState.readU64_writeU64_same ..),
    hCpiVBal.trans (congrArg (· - amount) balV), hCpiDBal.trans (congrArg (· + amount) balT),
    fun x hx h1 h2 h3 h4 h5 => (hCpiFrame x hx h4 h5).trans (hW x (by
      simp only [stackOrRegion, not_or, Nat.not_lt]
      exact ⟨hx, ⟨⟨⟨not_false, h1⟩, h2⟩, h3⟩⟩))⟩
  unfold Core.VaultOps.handleWithdrawCollateral
  refine bind_step hParse (op7_req (by simp [hIxLen]) (bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) (bind_step ((requireWritable_ok_iff ..).mpr
      ⟨hPflWr, rfl⟩) (bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0]
        using hDexMagic)) (bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0]
          using hPflMagic)) (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) (bind_step
            ((requireKeyEq_ok_iff ..).mpr ⟨hPflOwner, rfl⟩) (bind_step (op7_checkDexVault hTokND hMintND hVaultND
              hTokId hDexMint hDexVault) (bind_step ((requireKeyNe_ok_iff ..).mpr ⟨hDestNeV, rfl⟩)
                (op7_ld64 ?_)))))))))))
  rw [hAmtLoad]
  refine op7_req (by simpa using hAmtPos) (bind_step hClkOk (bind_step ((stackAlloc_ok_iff 40 fc sClk sFc0).mpr
    ⟨rfl, hsFc0⟩) ?_))
  unfold Core.Kernels.FreshCtx.set_progId Core.Kernels.FreshCtx.set_mktArr Core.Kernels.FreshCtx.set_nArr
    Core.Kernels.FreshCtx.set_trailStart Core.Kernels.FreshCtx.set_trailCnt
  rw [ite_eq_left (by decide : (1 : UInt64) > 0)]
  refine op7_st64 (op7_st64 (op7_st64 (op7_st64 (op7_st64 ?_))))
  rw [← hsFc5]
  refine bind_step hFreshOk (op7_ld64 ?_)
  have rdP (off : UInt64) (fit : off.toNat + 8 ≤ 976) :
      sF.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) := by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := off) (by omega)
    exact rdF _ (by omega) (by omega)
  have ⟨rCap, rLm, rIm, remN⟩ := And.intro (rdP PortfolioHeader.capitalOff (by decide)) (And.intro
    (rdP PortfolioHeader.totalLockedMmOff (by decide)) (And.intro (rdP PortfolioHeader.totalImOff (by decide))
      (u64_sub_toNat_noWrap hCapGe)))
  rw [rCap]
  refine bind_step (checkedSub64_succeeds _ amount _ sF (rCap ▸ hCapGe)) ?_
  unfold PortfolioHeader.get_totalLockedMm PortfolioHeader.get_totalIm PortfolioHeader.set_capital
    Dex.get_decimals Dex.get_vaultBump
  refine op7_ld64 (bind_step (checkedAdd64_succeeds _ _ _ (by
      rw [rLm, remN]
      exact hNoOvTot)) (op7_ld64 ?_))
  refine op7_req (by
    rw [rLm, rIm]
    simpa [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (remN ▸ hNoOvTot), remN] using hImOk) ?_
  have dexByte (off : UInt64) (fit : off.toNat < 8) :
      sW3.readU8 (AccountView.dataPtr dex + off) = s.mem (AccountView.dataPtr dex + off) := hW _ fun h => by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr dex) (b := off) (by omega)
    simp only [stackOrRegion, inSpan, false_or] at h
    omega
  refine op7_st64 ?_
  rw [← hsW1]
  refine bind_step (fwd_subU64AtErr (AccountView.dataPtr dex) DexOff.totalCapital amount Err.arithmeticOverflow
    sW1 (tcEq.symm ▸ hTotCapGe) (by omega : tc.toNat + 8 ≤ 2 ^ 64)).run ?_
  rw [tcEq, ← hsW2]
  refine bind_step (fwd_subU64AtErr (AccountView.dataPtr dex) DexOff.vaultBalance amount Err.arithmeticOverflow
    sW2 (vbEq.symm ▸ hVaultBalGe) (by omega : vb.toNat + 8 ≤ 2 ^ 64)).run ?_
  rw [vbEq, ← hsW3]
  refine op7_ld8 (op7_ld8 ?_)
  rw [dexByte DexOff.decimals (by decide), dexByte DexOff.vaultBump (by decide)]
  exact hCpiRun

private theorem cmaf_zero (a b c d e : UInt64) (s : SvmState) :
    Core.Kernels.computeMarginWithAdlFloor 0 a b c d e s = .ok 0 s := by
  unfold Core.Kernels.computeMarginWithAdlFloor
  simp only [beq_self_eq_true, ↓reduceIte]
  rfl

private theorem mnot_zero (a : UInt64) (s : SvmState) :
    Core.Kernels.marginNotional 0 a s = .ok 0 s := by
  unfold Core.Kernels.marginNotional
  simp only [beq_self_eq_true, ↓reduceIte]
  rfl

private theorem mfn_zero (a b c d e : UInt64) (s : SvmState) :
    Core.Kernels.marginFromNotional 0 a b c d e s = .ok 0 s := by
  unfold Core.Kernels.marginFromNotional
  simp only [beq_self_eq_true, ↓reduceIte]
  rfl

theorem findMktInTrailLoop_first (mkt lpKey : UInt64) (s : SvmState)
    (hND : s.mem mkt = ABI.nonDupMarker) (hKey : readPubkey s (AccountView.keyPtr mkt) = readPubkey s lpKey) :
    Core.Kernels.findMktInTrailLoop mkt lpKey 1 s = .ok mkt s := by
  have hND' : s.readU8 mkt = ABI.nonDupMarker := hND
  rw [Core.Kernels.findMktInTrailLoop]
  svm_fwd

private theorem freshLoop_open {p ctx progId mkt slot i0 : UInt64} {s : SvmState} {key : Pubkey} {L : Leg} {M : Market}
    (flat : ∀ j : UInt64, j.toNat < 8 → j ≠ i0 →
      (Leg.read s (Core.Kernels.legPtrAt p j)).active = 0 ∨ (Leg.read s (Core.Kernels.legPtrAt p j)).side = SIDE_FLAT)
    (hL : Leg.read s (Core.Kernels.legPtrAt p i0) = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (c0 : s.readU64 (ctx + Core.Kernels.FreshCtx.progIdOff) = progId)
    (c16 : s.readU64 (ctx + Core.Kernels.FreshCtx.nArrOff) = 0)
    (c24 : s.readU64 (ctx + Core.Kernels.FreshCtx.trailStartOff) = mkt)
    (c32 : s.readU64 (ctx + Core.Kernels.FreshCtx.trailCntOff) = 1) (ctxNe : ctx ≠ 0) (mktNe : mkt ≠ 0)
    (hND : s.mem mkt = ABI.nonDupMarker) (hKey : readPubkey s (AccountView.keyPtr mkt) = key)
    (hOwn : accOwner s mkt = readPubkey s progId) (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hMagic : M.magic = MAGIC_MARKET)
    (openLeg : L.active ≠ 0 ∧ L.side ≠ SIDE_FLAT ∧ L.market = key ∧ L.lastRefreshSlot = slot ∧ L.bankruptMark = 0 ∧
      L.cachedMm.toNat ≤ L.lockedMm.toNat ∧ L.cachedMm = M.minMm ∧ L.cachedIm = M.minMm ∧
      L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort) ∧ (M.lastOracleSlot ≠ slot ∨ L.postOracle = 1) ∧
      0 < L.rawBasis.toNat ∧ (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0) (idx : UInt64) :
    Core.Kernels.checkAllLegsFreshLoop p ctx slot idx true s = .ok () s := by
  subst hL hM
  obtain ⟨act, side, hmk, fresh, hbk, lk, hcm, hci, hk, horac, hr, hoi⟩ := openLeg
  have hreq (v : UInt64) (hv : v = (Market.read s (AccountView.dataPtr mkt)).minMm) :
      (v == if (decide ((Leg.read s (Core.Kernels.legPtrAt p i0)).rawBasis > 0) &&
        decide ((0 : UInt64) < (Market.read s (AccountView.dataPtr mkt)).minMm)) = true
        then (Market.read s (AccountView.dataPtr mkt)).minMm else 0) = true := by
    have hr' : decide ((Leg.read s (Core.Kernels.legPtrAt p i0)).rawBasis > 0) = true :=
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hr)
    by_cases hm0 : (0 : UInt64) < (Market.read s (AccountView.dataPtr mkt)).minMm
    · simp [hv, hr', hm0]
    · simp [hv, show (Market.read s (AccountView.dataPtr mkt)).minMm = 0 from UInt64.toNat_inj.mp
        (Nat.eq_zero_of_not_pos fun h => hm0 (UInt64.lt_iff_toNat_lt.mpr h))]
  have market : Core.Kernels.verifyLegFreshAgainstMkt p (Core.Kernels.legPtrAt p i0) mkt progId slot true s =
      .ok () s := by
    unfold Core.Kernels.verifyLegFreshAgainstMkt AccountView.dataLen
    refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩) (bind_step ((rawLoadU64_ok_iff ..).mpr ⟨rfl, rfl⟩)
      (bind_step (guard (beq_iff_eq.mpr hLen)) (bind_step ((Market.get_magic_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step
        (guard (beq_iff_eq.mpr hMagic)) (bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)))))
    refine bind_step (load_sideSel s _ _ Market.kLongOff Market.kShortOff (Market.read s (AccountView.dataPtr
      mkt)).kLong (Market.read s (AccountView.dataPtr mkt)).kShort rfl rfl) (bind_step ((Leg.get_entryK_ok_iff
      ..).mpr ⟨rfl, rfl⟩) (bind_step ((Leg.get_bankruptMark_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_))
    rw [ite_eq_left (Bool.or_true _)]
    refine bind_step (guard (beq_iff_eq.mpr hbk)) (bind_step (guard (beq_iff_eq.mpr hk)) (bind_step
      ((Market.get_lastOracleSlot_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((Leg.get_postOracle_ok_iff ..).mpr
      ⟨rfl, rfl⟩) (bind_step (guard (horac.elim (fun h => by simp [h]) (fun h => by simp [h]))) (bind_step
      ((Leg.get_rawBasis_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)))))
    refine bind_step (load_sideSel s _ _ Market.oiLongOff Market.oiShortOff (Market.read s (AccountView.dataPtr
      mkt)).oiLong (Market.read s (AccountView.dataPtr mkt)).oiShort rfl rfl) (bind_step (load_sideSel s _ _
      Market.rawBasisLongOff Market.rawBasisShortOff (Market.read s (AccountView.dataPtr mkt)).rawBasisLong
      (Market.read s (AccountView.dataPtr mkt)).rawBasisShort rfl rfl) (bind_step ((Market.get_markPrice_ok_iff
      ..).mpr ⟨rfl, rfl⟩) (bind_step ((Market.get_mmBps_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step
      ((Market.get_minMm_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((Market.get_imBps_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)))))
    rw [hoi]
    refine bind_step (effQ_zero_oi _ _ _) (bind_step (mnot_zero _ _) (bind_step (mfn_zero _ _ _ _ _ _) (bind_step ((Leg.get_cachedMm_ok_iff
      ..).mpr ⟨rfl, rfl⟩) (bind_step (guard (hreq _ hcm)) ?_))))
    rw [ite_eq_left rfl]
    exact bind_step (mfn_zero _ _ _ _ _ _)
      (bind_step ((Leg.get_cachedIm_ok_iff ..).mpr ⟨rfl, rfl⟩) (guard (hreq _ hci)))
  have hv : Core.Kernels.verifyLegMktFresh p (Core.Kernels.legPtrAt p i0) ctx slot true s = .ok () s := by
    unfold Core.Kernels.verifyLegMktFresh Core.Kernels.FreshCtx.get_progId Core.Kernels.FreshCtx.get_mktArr
      Core.Kernels.FreshCtx.get_nArr Core.Kernels.FreshCtx.get_trailStart Core.Kernels.FreshCtx.get_trailCnt
    refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step
      ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step
      ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_))))
    rw [c0, c16, c24, c32, ite_eq_right (show ¬ ((0 : UInt64) > 0) by decide)]
    refine bind_step (a := (0 : UInt64)) rfl ?_
    dsimp only
    rw [ite_eq_right (show ¬ ((0 : UInt64) != 0) = true by decide), ite_eq_left (by decide : (1 : UInt64) > 0)]
    exact bind_step (findMktInTrailLoop_first mkt _ s hND (hKey.trans hmk.symm))
      (bind_step (guard (bne_iff_ne.mpr mktNe)) market)
  induction idx using Core.Kernels.checkAllLegsFreshLoop.induct p with
  | case1 idx h =>
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_left h]
    rfl
  | case2 idx h next =>
    have hLt : idx.toNat < 8 := Nat.lt_of_not_le fun e => h (UInt64.le_iff_toNat_le.mpr e)
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right h]
    by_cases hi : idx = i0
    · subst idx
      refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      rw [ite_eq_left (bne_iff_ne.mpr act)]
      refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      rw [ite_eq_left (bne_iff_ne.mpr side)]
      refine bind_step ((Leg.get_lastRefreshSlot_ok_iff ..).mpr ⟨rfl, rfl⟩)
        (bind_step (guard (beq_iff_eq.mpr fresh)) ?_)
      rw [ite_eq_left rfl]
      refine bind_step ((Leg.get_bankruptMark_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((Leg.get_lockedMm_ok_iff ..).mpr
        ⟨rfl, rfl⟩) (bind_step ((Leg.get_cachedMm_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step (guard ((Bool.and_eq_true _
          _).mpr ⟨beq_iff_eq.mpr hbk, decide_eq_true (UInt64.le_iff_toNat_le.mpr lk)⟩)) ?_)))
      rw [ite_eq_left (bne_iff_ne.mpr ctxNe)]
      exact bind_step hv next
    · refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      rcases flat idx hLt hi with hA | hS
      · rw [ite_eq_right (fun h => bne_iff_ne.mp h hA)]
        exact next
      · by_cases hA : ((Leg.read s (Core.Kernels.legPtrAt p idx)).active != 0) = true
        · rw [ite_eq_left hA]
          refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
          rw [ite_eq_right (fun h => bne_iff_ne.mp h hS)]
          exact next
        · rw [ite_eq_right hA]
          exact next

/-- Op 7 account metas when an open leg trails in slot 7. -/
def withdrawOpenMetas (dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey : Pubkey) :
    List TxAccMeta :=
  withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey ++ [⟨mktKey, false⟩]

theorem op7_withdraw_open_constructive
    (c : Chain) (pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey : Pubkey)
    (d f dst mnt vlt m1 : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (bounds : AgaveTxBounds c (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey)
      [ownerKey] ix) (distinct : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey, mktKey].Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (hdst : c.accts destKey = some dst)
    (hmnt : c.accts mintKey = some mnt) (hvlt : c.accts vaultKey = some vlt) (hm1 : c.accts mktKey = some m1)
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat) (owner : d.owner = pid ∧ f.owner = pid)
    (m1own : m1.owner = pid) (m1sz : m1.data.size = Market.size.toNat)
    (m1magic : (Market.readBytes m1.data).magic = MAGIC_MARKET)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (PortfolioHeader.readBytes f.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).owner = ownerKey)
    (tokId : tokKey = splTokenProgId) (dexMint : (Dex.readBytes d.data).quoteMint = mintKey)
    (dexVault : (Dex.readBytes d.data).vaultPda = vaultKey) (idx : UInt64) (idxLt : idx.toNat < 8)
    (flat8 : ∀ j : UInt64, j.toNat < 8 → j ≠ idx → (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT)
    (openLeg : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let M := Market.readBytes m1.data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = mktKey ∧ l.lastRefreshSlot = c.slot ∧ l.bankruptMark = 0 ∧
        l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm = M.minMm ∧ l.cachedIm = M.minMm ∧
        l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧ (M.lastOracleSlot ≠ c.slot ∨
        l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧ (if l.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (capGe : amount.toNat ≤ (PortfolioHeader.readBytes f.data).capital.toNat)
    (noOv : ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (PortfolioHeader.readBytes f.data).totalIm.toNat ≤ ((PortfolioHeader.readBytes f.data).capital.toNat -
      amount.toNat) + (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (vaultBalGe : amount.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat)
    (splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165) (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (Dex.readBytes d.data).decimals) (vaultSt : byteArrayRead vlt.data 108 = 1)
    (destSt : byteArrayRead dst.data 108 = 1) (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey) (vaultNN : byteArrayReadU32 vlt.data 109 = 0)
    (destNN : byteArrayReadU32 dst.data 109 = 0) (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey)
    (splBal : amount.toNat ≤ vlt.splAmount.toNat) (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (Dex.readBytes d.data).vaultBump) (pubkeyToBytes pid) =
      pubkeyToBytes vaultKey) (offCurve : ConcreteIsOffCurvePda vaultKey) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey
        tokKey mktKey) [ownerKey] ix pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop), allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
          (commitTx c (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey)
            [ownerKey] t) [ownerKey]) ∧
      (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey → (commitTx c (withdrawOpenMetas dexKey
        pflKey ownerKey destKey mintKey vaultKey tokKey mktKey) [ownerKey] t).accts key = c.accts key) ∧
      (let post := commitTx c (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey)
        [ownerKey] t
      ∃ d' f' vlt' dst', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧ post.accts vaultKey = some vlt' ∧
        post.accts destKey = some dst' ∧ d'.owner = pid ∧ f'.owner = pid ∧ vlt'.owner = vlt.owner ∧
        dst'.owner = dst.owner ∧ d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧
        vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧ (Dex.readBytes d'.data).totalCapital =
        (Dex.readBytes d.data).totalCapital - amount ∧ (Dex.readBytes d'.data).vaultBalance =
        (Dex.readBytes d.data).vaultBalance - amount ∧ (PortfolioHeader.readBytes f'.data).capital =
        (PortfolioHeader.readBytes f.data).capital - amount ∧ vlt'.splAmount = vlt.splAmount - amount ∧
        dst'.splAmount = dst.splAmount + amount) := by
  let metas := withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey
  let b : TxSlotBundle c metas [ownerKey] ix pid 8 := AgaveConstructiveStep.ofBounds (progId := pid) bounds distinct
  have nd (i : Fin 8) : b.nonDup i = true := rfl
  let b7 : TxSlotBundle c metas [ownerKey] ix pid 7 :=
    ⟨bounds, Nat.le_succ 7, fun _ => true, fun i _ => b.hNonDup ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ rfl⟩
  have sb (i : Fin 8) := slot_basic b (nd i)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : b.acct 0 = d ∧ b.acct 1 = f ∧ b.acct 3 = dst ∧ b.acct 4 = mnt ∧
      b.acct 5 = vlt ∧ b.acct 7 = m1 :=
    ⟨slot_acct b hd, slot_acct b hf, slot_acct b hdst, slot_acct b hmnt, slot_acct b hvlt, slot_acct b hm1⟩
  obtain ⟨g0, g1, g3, g4, g5, g7⟩ := And.intro (Nat.le_of_eq size.1.symm) (And.intro (Nat.le_of_eq size.2.symm)
    (And.intro (Nat.le_of_eq splSz.2.2.symm) (And.intro (Nat.le_of_eq splSz.2.1.symm)
      (And.intro (Nat.le_of_eq splSz.1.symm) (Nat.le_of_eq m1sz.symm)))))
  have fits (i : Fin 8) {w : Nat} (h : w ≤ (b.acct i).data.size) : (b.slotPtr i).toNat + 88 + w < 2 ^ 64 := by
    have := (sb i).2.1
    omega
  have dis (i j : Fin 8) (h : i ≠ j) {u v : UInt64} (hu : u.toNat ≤ (b.acct i).data.size)
      (hv : v.toNat ≤ (b.acct j).data.size) := slot_disj88 b h (nd i) (nd j) hu hv
  have hw : ∀ i ∈ ([0, 1, 3, 5] : List (Fin 8)), WritableSlot b i := fun i hi => ⟨rfl,
    metaIsWritable_of_getElem _ _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      all_goals rfl)⟩
  have preD : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) :=
    (TxBuilderAuto.readStruct b (nd 0) (svm_codec Dex) g0).symm
  obtain ⟨preH, preL, -⟩ := portfolioLayout.readBytes_pre b (nd 1) (Nat.le_of_eq size.2.symm)
  have preM := Market.readBytes_eq_read_pre b (nd 7) g7
  change hOf (b.acct 1).data = PortfolioHeader.read b.sPre (b.dataPtr 1) at preH
  have k0 : accKey b.sPre (b.slotPtr 0) = dexKey := (sb 0).2.2.2.1
  have k5 : accKey b.sPre (b.slotPtr 5) = vaultKey := (sb 5).2.2.2.1
  simp only [preD, preH] at magic linked dexMint dexVault capGe noOv imOk totCapGe vaultBalGe
  simp only [preD, dex_decimals_eq, dex_bump_eq] at mintDec pda
  rw [← k0, ← k5] at pda
  have hSp : b.sPre.stackSp = 0x300000000 := rfl
  have hb := bounds.2.2
  have hIx : (TxBuilderAuto.ixSlice b).len.toNat = ix.size := Nat.mod_eq_of_lt (by omega)
  have keys : destKey ≠ vaultKey ∧ mintKey ≠ destKey := by grind [List.nodup_cons]
  have core :=
    op7_core_withdraw_open (dex := b.slotPtr 0) (pfl := b.slotPtr 1) (owner := b.slotPtr 2) (destTok := b.slotPtr 3)
      (mint := b.slotPtr 4) (vaultPda := b.slotPtr 5) (tokProg := b.slotPtr 6) (ix := TxBuilderAuto.ixSlice b)
      (progId := b.progIdPtr) (amount := amount) (trailStart := b.slotPtr 7) (s := b.sPre)
      (parse7_exists b7 (fun _ => rfl)) rfl (hSp ▸ by decide) (hSp ▸ by decide)
      (show (0 : UInt64) ≤ MAX_TX_DATA_ALLOC by decide) (show (pubkeyToBytes pid).length = 32 by
        simp [pubkeyToBytes, u64ToLeBytes]) (sb 0).1 (Nat.le_of_lt (fits 0 g0)) (sb 1).1 (Nat.le_of_lt (fits 1 g1))
      (sb 6).1 (fits 6 (Nat.zero_le _)) (sb 5).1 (fits 5 g5) (sb 4).1 (fits 4 g4) (sb 3).1 (fits 3 g3) (dis 0 1
      (by decide) g0 g1) (dis 0 5 (by decide) g0 g5) (dis 0 4 (by decide) g0 g4) (dis 0 3 (by decide) g0 g3)
      (dis 0 6 (v := 0) (by decide) g0 (Nat.zero_le _)) (dis 1 5 (by decide) g1 g5) (dis 1 4 (by decide) g1 g4)
      (dis 1 3 (by decide) g1 g3) (dis 1 6 (v := 0) (by decide) g1 (Nat.zero_le _)) (data_field_disj b (i := 5)
      (j := 3) (by decide) (nd _) (nd _) (splSz.1 ▸ by decide) (splSz.2.2 ▸ by decide))
      (UInt64.le_iff_toNat_le.mpr (hIx ▸ ixLen)) ((TxBuilderAuto.readIxWord b 1 ixLen).trans ixAmt)
      (UInt64.lt_iff_toNat_lt.mpr amtPos) ((sb 2).2.2.2.2.2.2.1.mpr (List.mem_singleton_self _))
      ((sb 0).2.2.2.2.2.2.2.mpr (hw 0 (by decide)).2) ((sb 1).2.2.2.2.2.2.2.mpr (hw 1 (by decide)).2)
      ((sb 5).2.2.2.2.2.2.2.mpr (hw 5 (by decide)).2) ((sb 3).2.2.2.2.2.2.2.mpr (hw 3 (by decide)).2)
      ((sb 0).2.2.2.2.1.trans (owner.1.trans b.lift_progId.symm)) ((sb 0).2.2.2.2.2.1.trans (congrArg _ size.1)) magic.1
      ((sb 1).2.2.2.2.1.trans (owner.2.trans b.lift_progId.symm)) ((sb 1).2.2.2.2.2.1.trans (congrArg _ size.2)) magic.2
      (k0.trans linked.1.symm) ((sb 2).2.2.2.1.trans linked.2.symm) (sb 6).2.2.1 (sb 4).2.2.1 (sb 5).2.2.1
      ((sb 6).2.2.2.1.trans tokId) ((sb 4).2.2.2.1.trans dexMint.symm) (k5.trans dexVault.symm)
      (fun e => keys.1 ((sb 3).2.2.2.1.symm.trans (e.trans k5))) (fun e => keys.2 ((sb 4).2.2.2.1.symm.trans (e.trans
      (sb 3).2.2.2.1))) (hSp ▸ by decide) ?hLoop capGe noOv imOk totCapGe vaultBalGe ((sb 5).2.2.2.2.1.trans splOwn.1)
      ((sb 4).2.2.2.2.1.trans splOwn.2.1) ((sb 3).2.2.2.2.1.trans splOwn.2.2) ((sb 5).2.2.2.2.2.1.trans (congrArg _
      splSz.1)) ((sb 4).2.2.2.2.2.1.trans (congrArg _ splSz.2.1)) ((sb 3).2.2.2.2.2.1.trans (congrArg _ splSz.2.2))
      ((slot_rd8 b (nd 4) hmnt 45 (splSz.2.1 ▸ by decide)).trans mintInit) ((slot_rd8 b (nd 4) hmnt 44 (splSz.2.1 ▸
      by decide)).trans mintDec) ((slot_rd8 b (nd 5) hvlt 108 (splSz.1 ▸ by decide)).trans vaultSt) ((slot_rd8 b (nd 3)
      hdst 108 (splSz.2.2 ▸ by decide)).trans destSt) (by simpa only [u64_add_0] using! ((slot_rdPk b (nd 5) hvlt 0
      (splSz.1 ▸ by decide)).trans (vaultMint.trans (sb 4).2.2.2.1.symm))) (by simpa only [u64_add_0] using!
      ((slot_rdPk b (nd 3) hdst 0 (splSz.2.2 ▸ by decide)).trans (destMint.trans (sb 4).2.2.2.1.symm)))
      ((slot_rd32 b (nd 5) hvlt 109 (splSz.1 ▸ by decide)).trans vaultNN) ((slot_rd32 b (nd 3) hdst 109 (splSz.2.2 ▸
      by decide)).trans destNN) ((slot_rdPk b (nd 5) hvlt 32 (splSz.1 ▸ by decide)).trans (vaultAuth.trans k5.symm))
      (slot_splAmt b (nd 5) hvlt (splSz.1 ▸ by decide) ▸ splBal) (slot_splAmt b (nd 3) hdst (splSz.2.2 ▸ by decide) ▸
      splNoOv) pda (k5 ▸ offCurve)
  case hLoop =>
    intro fc sF0 hfc hAg r0 _ r16 r24 r32 hsp _ _ _
    subst hsp
    refine ⟨sF0, ?_, by
        rw [hfc, hSp]
        decide, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl⟩
    have frame : MemStackOr b.sPre sF0 (fun _ => False) := fun x h => hAg x (Nat.le_of_not_gt (h ∘ Or.inl))
    have fspan : SpanValid (b.dataPtr (1 : Fin 8)) portfolioLayout.totalSize := by
      have v := (b.slot_spanValid (nd 1)).1
      rwa [size.2] at v
    have mspan : SpanValid (b.dataPtr (7 : Fin 8)) Market.size := by
      have v := (b.slot_spanValid (nd 7)).1
      rwa [m1sz] at v
    have hiP : STACK_MEM_HI.toNat ≤ b.progIdPtr.toNat ∧ b.progIdPtr.toNat + 32 ≤ 2 ^ 64 := by
      have := b.disj_progId (nd 7)
      have := (sb 7).1
      omega
    have span : SpanValid (b.slotPtr 7) 88 := SpanValid.mono (by
      rw [m1sz]
      decide) (b.slot_spanValid (nd 7)).2
    have hdr := CpiBufAuto.HdrEq.of_unchanged span (fun x hx => (hAg x (Nat.le_trans span.1 hx.1)).symm)
    have legs (j : UInt64) (hj : j.toNat < 8) :
        Leg.read sF0 (Core.Kernels.legPtrAt (b.dataPtr (1 : Fin 8)) j) = lOf (b.acct 1).data j.toNat :=
      (leg_read_of_frame fspan hj frame).trans (by simpa only [UInt64.ofNat_toNat] using (preL j.toNat hj).symm)
    refine freshLoop_open (fun j hj hne => (legs j hj).symm ▸ flat8 j hj hne) (legs idx idxLt)
      ((Market.read_eq_of_memStackOr mspan frame (by simp)).trans preM.symm) r0 r16 r24 r32 (fun h => by
        rw [h, hSp] at hfc
        simp at hfc) (fun h => absurd (h ▸ (sb 7).1) (by decide)) ((hAg _ (sb 7).1).trans (sb 7).2.2.1)
      (hdr.key.trans (sb 7).2.2.2.1) (hdr.owner.trans (((sb 7).2.2.2.2.1.trans (m1own.trans b.lift_progId.symm)).trans
        (op7_readPubkey_of_eqHi hAg hiP.1 hiP.2).symm))
      (hdr.dataLen.trans ((sb 7).2.2.2.2.2.1.trans (congrArg _ m1sz))) m1magic openLeg 0
  obtain ⟨t, run, capOut, totalOut, vaultOut, srcOut, dstOut, frame⟩ := core
  have disp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    refine (route_serialized bounds (by omega)).trans ?_
    rw [ixOp]
    exact run
  have mem : MemStackOr b.sPre t (dirtyData b [0, 1, 3, 5]) := fun x h => frame x (Nat.le_of_not_gt (not_or.mp h).1)
    (fun hx => (not_or.mp h).2 (span_dirty b (i := 1) (by decide) (nd _) (Nat.le_trans (by decide) g1) hx))
    (fun hx => (not_or.mp h).2 (span_dirty b (i := 0) (by decide) (nd _) (Nat.le_trans (by decide) g0) hx))
    (fun hx => (not_or.mp h).2 (span_dirty b (i := 0) (by decide) (nd _) (Nat.le_trans (by decide) g0) hx))
    (fun hx => (not_or.mp h).2 (span_dirty b (i := 5) (by decide) (nd _) (Nat.le_trans (by decide) g5) hx))
    (fun hx => (not_or.mp h).2 (span_dirty b (i := 3) (by decide) (nd _) (Nat.le_trans (by decide) g3) hx))
  have cover : CommitCoverage b [0, 1, 3, 5] := commitCoverage_of_writable_present fun k hk => by
    simp [metas, withdrawOpenMetas, withdrawMetas, metaIsWritable, beq_iff_eq] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals simp [hd, hf, hdst, hvlt]
  have post := commit_dirty_and_clean rfl mem hw cover [] (by simp)
  refine ⟨t, disp, fun _ _ _ _ _ h => agaveStep_of_dispatch_ok bounds disp (by simpa using h),
    fun k h0 h1 h3 h5 => post.clean k (show k ∉ [dexKey, pflKey, destKey, vaultKey] by simp [*]), _, _, _, _,
    post.present 0 (by decide), post.present 1 (by decide), post.present 5 (by decide), post.present 3 (by decide),
    (post.owner 0 (by decide)).trans owner.1, (post.owner 1 (by decide)).trans owner.2, post.owner 5 (by decide),
    post.owner 3 (by decide), post.dataLen 0 (by decide), post.dataLen 1 (by decide), post.dataLen 5 (by decide),
    post.dataLen 3 (by decide),
    (congrArg Dex.totalCapital (post.readStruct 0 (by decide) (svm_codec Dex) g0)).trans (by
      simpa only [preD] using! totalOut),
    (congrArg Dex.vaultBalance (post.readStruct 0 (by decide) (svm_codec Dex) g0)).trans (by
      simpa only [preD] using! vaultOut),
    (congrArg PortfolioHeader.capital (post.readStruct 1 (by decide) (svm_codec PortfolioHeader) (Nat.le_trans
      (by decide) g1))).trans (by simpa only [preH] using! capOut),
    (commitSlot_readU64 (off := 64) (post.readback 5 (by decide)) (Nat.le_trans (by decide) g5)).trans (srcOut.trans
      (congrArg (· - amount) (slot_splAmt b (nd 5) hvlt (splSz.1 ▸ by decide)))),
    (commitSlot_readU64 (off := 64) (post.readback 3 (by decide)) (Nat.le_trans (by decide) g3)).trans (dstOut.trans
      (congrArg (· + amount) (slot_splAmt b (nd 3) hdst (splSz.2.2 ▸ by decide))))⟩

/-- The refreshed sibling leg satisfies every Op 7 open-leg freshness precondition. -/
private theorem refreshedL_open (L : Leg) (M : Market) (H : PortfolioHeader) (slot slot4 : UInt64)
    (sibKey : Pubkey) (h4 : slot = slot4) (hact : L.active ≠ 0) (hside : L.side ≠ SIDE_FLAT)
    (hmk : L.market = sibKey) (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort))
    (hr : 0 < L.rawBasis.toNat) (hoi : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hlk : M.minMm.toNat ≤ (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).1.toNat) :
    let l := refreshedL L M H slot
    l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = sibKey ∧ l.lastRefreshSlot = slot4 ∧ l.bankruptMark = 0 ∧
      l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm = M.minMm ∧ l.cachedIm = M.minMm ∧
      l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ slot4 ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      (if l.side = SIDE_LONG then M.oiLong else M.oiShort) = 0 :=
  ⟨hact, hside, hmk, h4, rfl, hlk, rfl, rfl, hk, by
    by_cases h : (M.lastOracleSlot == slot) = true
    · exact .inr (by
        show (if (M.lastOracleSlot == slot) = true then (1 : UInt8) else 0) = 1
        simp [h])
    · exact .inl fun e => h (h4 ▸ beq_iff_eq.mpr e), hr, hoi⟩

section Main
variable {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}

/-- Byte-level hypotheses on the two markets and the user's two-leg portfolio (wound-down market in slot
`idx0`, stale sibling market in slot `idx1`).  Nothing here says the sibling leg is fresh at `slot`. -/
def TwoMktHyps (slot : UInt64) (mktKey sibKey : Pubkey) (mD sD fD : ByteArray) (idx0 idx1 amount : UInt64) : Prop :=
  (mOf mD).status = STATUS_ACTIVE ∧ (mOf mD).lastOracleSlot.toNat + (mOf mD).maxStaleness.toNat < slot.toNat ∧
  idx0.toNat < 8 ∧ (∀ j < idx0.toNat, (lOf fD j).active = 0 ∨ (lOf fD j).marketId ≠ (mOf mD).marketId) ∧
  ((lOf fD idx0.toNat).active ≠ 0 ∧ (lOf fD idx0.toNat).marketId = (mOf mD).marketId ∧
    (lOf fD idx0.toNat).market = mktKey ∧ (lOf fD idx0.toNat).side ≠ SIDE_FLAT ∧
    0 < (lOf fD idx0.toNat).rawBasis.toNat) ∧
  ((lOf fD idx0.toNat).entryK = (if (lOf fD idx0.toNat).side = SIDE_LONG then (mOf mD).kLong else (mOf mD).kShort) ∧
    (lOf fD idx0.toNat).posPnl = 0) ∧ (mOf mD).oiLong = 0 ∧ (mOf mD).oiShort = 0 ∧
  (lOf fD idx0.toNat).rawBasis =
    (if (lOf fD idx0.toNat).side = SIDE_LONG then (mOf mD).rawBasisLong else (mOf mD).rawBasisShort) ∧
  (if (lOf fD idx0.toNat).side = SIDE_LONG then (mOf mD).rawBasisShort else (mOf mD).rawBasisLong) = 0 ∧
  (mOf mD).activeLegs = 1 ∧ (mOf mD).totalPosPnl ≠ 0 ∧
  fitMm (hOf fD).totalMm (lOf fD idx0.toNat).cachedMm (mOf mD).minMm ∧
  fitMm (hOf fD).totalIm (lOf fD idx0.toNat).cachedIm (mOf mD).minMm ∧
  (lOf fD idx0.toNat).lockedMm.toNat ≤ (hOf fD).totalLockedMm.toNat ∧
  (hOf fD).capital.toNat + (hOf fD).totalLockedMm.toNat < 2 ^ 64 ∧
  ((mOf sD).status = STATUS_ACTIVE ∨ (mOf sD).status = STATUS_WINDDOWN) ∧ idx1.toNat < 8 ∧ idx1 ≠ idx0 ∧
  (∀ j < idx1.toNat, j ≠ idx0.toNat → (lOf fD j).active = 0 ∨ (lOf fD j).marketId ≠ (mOf sD).marketId) ∧
  ((lOf fD idx1.toNat).active ≠ 0 ∧ (lOf fD idx1.toNat).marketId = (mOf sD).marketId ∧
    (lOf fD idx1.toNat).market = sibKey ∧ (lOf fD idx1.toNat).side ≠ SIDE_FLAT ∧
    0 < (lOf fD idx1.toNat).rawBasis.toNat) ∧
  ((lOf fD idx1.toNat).entryK = (if (lOf fD idx1.toNat).side = SIDE_LONG then (mOf sD).kLong else (mOf sD).kShort) ∧
    (lOf fD idx1.toNat).posPnl = 0) ∧
  ((if (lOf fD idx1.toNat).side = SIDE_LONG then (mOf sD).oiLong else (mOf sD).oiShort) = 0) ∧
  fitMm (cHOf fD idx0.toNat).totalMm (lOf fD idx1.toNat).cachedMm (mOf sD).minMm ∧
  fitMm (cHOf fD idx0.toNat).totalIm (lOf fD idx1.toNat).cachedIm (mOf sD).minMm ∧
  (lOf fD idx1.toNat).lockedMm.toNat ≤ (cHOf fD idx0.toNat).totalLockedMm.toNat ∧
  (cHOf fD idx0.toNat).capital.toNat + (cHOf fD idx0.toNat).totalLockedMm.toNat < 2 ^ 64 ∧
  (mOf sD).minMm.toNat ≤ (lockRebal (lOf fD idx1.toNat).lockedMm (mOf sD).minMm
    (cHOf fD idx0.toNat).capital (cHOf fD idx0.toNat).totalLockedMm).1.toNat ∧
  (∀ j < 8, j ≠ idx0.toNat → j ≠ idx1.toNat → (lOf fD j).active = 0 ∨ (lOf fD j).side = SIDE_FLAT) ∧
  amount.toNat ≤ (rHOf sD fD idx0.toNat idx1.toNat).capital.toNat ∧
  ((rHOf sD fD idx0.toNat idx1.toNat).capital.toNat - amount.toNat) +
    (rHOf sD fD idx0.toNat idx1.toNat).totalLockedMm.toNat < 2 ^ 64 ∧
  (rHOf sD fD idx0.toNat idx1.toNat).totalIm.toNat ≤
    ((rHOf sD fD idx0.toNat idx1.toNat).capital.toNat - amount.toNat) +
    (rHOf sD fD idx0.toNat idx1.toNat).totalLockedMm.toNat

/-- **Issue #44 Finding 1.**  The exiting user's own portfolio `f` holds an open leg in the wound-down market
`mktKey` (slot `idx0`) AND an open leg in a *different, possibly stale* sibling market `sibKey` (slot
`idx1`), violating `SingleMktPflInv`.  Nothing assumes the sibling leg is already refreshed at the current
slot.  The trace is Op 14 → Op 13 (clears the `mktKey` leg) → Op 16 (resolve `mktKey`), then the
permissionless Op 10 (no signer) refreshes the stale sibling leg, then Op 7 withdraws free capital passing
`sibKey` as the trailing account while the sibling leg is still open. -/
theorem multiMarket_withdraw_stale_sibling_ok
    (c : Chain) (pid dexKey mktKey sibKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d m sb f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64) (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey, sibKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hsb : c.accts sibKey = some sb)
    (hf : c.accts pflKey = some f) (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (sbown : sb.owner = pid) (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat) (sbsz : sb.data.size = Market.size.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO) (sbmagic : (Market.readBytes sb.data).magic =
      MAGIC_MARKET) (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (sblinked : (Market.readBytes sb.data).dex = dexKey)
    (pflOwner : (PortfolioHeader.readBytes f.data).owner = ownerKey)
    (idx0 idx1 : UInt64) (hyp : TwoMktHyps c.slot mktKey sibKey m.data sb.data f.data idx0 idx1 amount)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat) :
    ∃ c3 c4 t, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c3 ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c3 c4 ∧ c4.slot = c.slot ∧
      (∃ f4, c4.accts pflKey = some f4 ∧ portfolioLayout.readSlotBytes f4.data idx1.toNat =
          refreshedL (portfolioLayout.readSlotBytes f.data idx1.toNat) (Market.readBytes sb.data)
            (clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat)) c.slot ∧
        (portfolioLayout.readSlotBytes f4.data idx1.toNat).lastRefreshSlot = c.slot ∧
        (portfolioLayout.readSlotBytes f4.data idx1.toNat).active ≠ 0 ∧
        (portfolioLayout.readSlotBytes f4.data idx1.toNat).side ≠ SIDE_FLAT) ∧
      Core.dispatch ACC_MEM_LO (serializeTx c4 (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey
        tokKey sibKey) [ownerKey] ix pid) = .ok () t ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c (commitTx c4 (withdrawOpenMetas
        dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey) [ownerKey] t) ∧
      let post := commitTx c4 (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey)
        [ownerKey] t
      ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
        post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ Market.readBytes m'.data = resolvedM
        (clearedM (windM (Market.readBytes m.data)) (portfolioLayout.readSlotBytes f.data idx0.toNat)) ∧
        (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
        (PortfolioHeader.readBytes f'.data).capital = (refreshedH (clearedH (PortfolioHeader.readBytes f.data)
          (portfolioLayout.readSlotBytes f.data idx0.toNat)) (portfolioLayout.readSlotBytes f.data idx1.toNat)
          (Market.readBytes sb.data).minMm).capital - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  unfold TwoMktHyps at hyp
  delta mOf hOf lOf cHOf rHOf fitMm at hyp
  obtain ⟨active, stale, idx0Lt, first0, target0, settled0, ol, os, rbEq, rbOther, legsOne, pnl, mmFits0, imFits0,
    lockFits0, capFits0, sbLive, idx1Lt, ne01, first1, target1, settled1, zeroOi1, mmFits1, imFits1, lockFits1,
    capFits1, lockOk, otherFlat, capGe, noOv, imOk⟩ := hyp
  obtain ⟨⟨hdm, hdp, hmf, hds, hms, hsf⟩, dne, mne, vne, kne⟩ : (dexKey ≠ mktKey ∧ dexKey ≠ pflKey ∧ mktKey ≠ pflKey ∧
      dexKey ≠ sibKey ∧ mktKey ≠ sibKey ∧ sibKey ≠ pflKey) ∧ (destKey ≠ dexKey ∧ destKey ≠ mktKey ∧
      destKey ≠ sibKey ∧ destKey ≠ pflKey) ∧ (mintKey ≠ dexKey ∧ mintKey ≠ mktKey ∧ mintKey ≠ sibKey ∧
      mintKey ≠ pflKey) ∧ (vaultKey ≠ dexKey ∧ vaultKey ≠ mktKey ∧ vaultKey ≠ sibKey ∧ vaultKey ≠ pflKey) ∧
      (mktKey ≠ dexKey ∧ mktKey ≠ pflKey ∧ mktKey ≠ destKey ∧ mktKey ≠ vaultKey) := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false, List.nodup_nil, and_true] at distinct
    grind
  obtain ⟨c3, tr3, cdb3, sl3, fr3, d3, m3, f3, hd3, hm3, hf3, od3, om3, of3, sd3, sm3, sf3, rd3, rm3, rf3, rz3,
    ro3⟩ := prefixClear (isOffCurve := isOffCurve) (isProgPda := isProgPda) (allowedSigners := allowedSigners)
      (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard) c pid dexKey mktKey pflKey d m f
      hc (distinct.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))) hd hm hf owner size
      magic linked active stale idx0 idx0Lt first0 target0 settled0 ol os rbEq rbOther legsOne pnl mmFits0 imFits0
      lockFits0 capFits0
  change PortfolioHeader.readBytes f3.data = _ at rf3
  have hL1 : portfolioLayout.readSlotBytes f3.data idx1.toNat = portfolioLayout.readSlotBytes f.data idx1.toNat :=
    ro3 _ idx1Lt (fun e => ne01 (UInt64.toNat_inj.mp e))
  have bounds := bounds_of_cdb c3 (op17Metas dexKey sibKey pflKey) refreshIx cdb3 (by simp [op17Metas]) (by decide)
  have first3 : ∀ j < idx1.toNat, (portfolioLayout.readSlotBytes f3.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes f3.data j).marketId ≠ (Market.readBytes sb.data).marketId := fun j hj => by
    by_cases hji : j = idx0.toNat
    · rw [hji]
      exact .inl (congrArg Leg.active rz3)
    · rw [ro3 j (by omega) hji]
      exact first1 j hj hji
  have refresh : RefreshHyps dexKey sibKey sb f3 d3 idx1 :=
    ⟨⟨(by simpa only [rd3] using magic.1), sbmagic, (by simpa only [rf3, clearedH] using magic.2.2)⟩,
      ⟨sblinked, (by simpa only [rf3, clearedH] using linked.2)⟩, sbLive, idx1Lt, first3,
      (by simpa only [hL1] using target1), (by simpa only [hL1] using settled1), (by simpa only [hL1] using zeroOi1),
      (by simpa only [rf3, hL1] using mmFits1), (by simpa only [rf3, hL1] using imFits1),
      (by simpa only [rf3, hL1] using lockFits1), (by simpa only [rf3] using capFits1)⟩
  obtain ⟨refreshState, refreshRun, ⟨d4, sb4, f4, hd4, hsb4, hf4, od4, osb4, of4, sd4, ssb4, sf4, rd4, rsb4, rh4,
    rl4, ro4, _⟩, refreshFrame⟩ := op10_refreshLeg_constructive c3 pid dexKey sibKey pflKey d3 sb f3 bounds
      (by simpa only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true] using ⟨⟨hds, hdp⟩, hsf⟩)
      hd3 ((fr3 sibKey hds.symm hms.symm hsf).trans hsb) hf3 ⟨od3, sbown, of3⟩
      ⟨sd3.trans size.1, sbsz, sf3.trans size.2.2⟩ idx1 refresh
  let c4 := commitTx c3 (op17Metas dexKey sibKey pflKey) [] refreshState
  let FT := FramedAgaveTrace pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
    matcherIxGuard fun key => key ≠ dexKey ∧ key ≠ mktKey ∧ key ≠ sibKey ∧ key ≠ pflKey
  have refreshed : FT c3 c4 := ⟨.single (agaveStep_of_dispatch_ok bounds refreshRun (fun _ h => by cases h)),
    fun key h => refreshFrame key h.1 h.2.2.1 h.2.2.2⟩
  have unchanged := FramedAgaveTrace.trans ⟨tr3, fun key h => fr3 key h.1 h.2.1 h.2.2.2⟩ refreshed
  have rdd4 : Dex.readBytes d4.data = Dex.readBytes d.data := rd4.trans rd3
  have rh4' : PortfolioHeader.readBytes f4.data = refreshedH (clearedH (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data idx0.toNat)) (portfolioLayout.readSlotBytes f.data idx1.toNat)
      (Market.readBytes sb.data).minMm := by rw [rh4, rf3, hL1]
  have rl4' : portfolioLayout.readSlotBytes f4.data idx1.toNat = refreshedL (portfolioLayout.readSlotBytes f.data
      idx1.toNat) (Market.readBytes sb.data) (clearedH (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data idx0.toNat)) c.slot := by rw [rl4, rf3, hL1, sl3]
  have rz4 := (ro4 idx0.toNat idx0Lt (fun e => ne01 (UInt64.toNat_inj.mp e).symm)).trans rz3
  obtain ⟨⟨ixOp, ixLen, ixSz, ixAmt, amtPos⟩, tokId, dexMint, dexVault, vaultBalGe, splOwn, splSz, mintInit, mintDec,
    vaultSt, destSt, vaultMint, destMint, vaultNN, destNN, vaultAuth, splBal, splNoOv, pda, offCurve⟩ := spl
  have hB := agaveTxBounds_of_chainDataBounded c4
    (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey) [ownerKey] ix
    (cdb_update3 cdb3 hd3 ((fr3 sibKey hds.symm hms.symm hsf).trans hsb) hf3 hd4 hsb4 hf4 sd4 ssb4 sf4 refreshFrame)
    (show 8 ≤ MAX_TX_ACCOUNTS by decide) ixSz
  have hop := refreshedL_open _ _ _ c.slot c4.slot sibKey sl3.symm target1.1 target1.2.2.2.1 target1.2.2.1 settled1.1
    target1.2.2.2.2 zeroOi1 lockOk
  have hdr4 : (PortfolioHeader.readBytes f4.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes f4.data).dex = dexKey ∧ (PortfolioHeader.readBytes f4.data).owner = ownerKey := by
    rw [rh4']
    exact ⟨magic.2.2, linked.2, pflOwner⟩
  rw [← rdd4] at magic totCapGe
  simp only [← rdd4] at dexMint dexVault vaultBalGe mintDec pda
  rw [← rh4'] at capGe noOv imOk
  obtain ⟨t, hOk, step7, fr7, d', f', vlt', dst', hd', hf', hv', hs', -, -, -, -, -, -, -, -, tc, -, cap, va, da⟩ :=
    op7_withdraw_open_constructive c4 pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey d4 f4 dst mnt
      vlt sb4 ix amount hB (distinct.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hd4 hf4
      ((unchanged.lookup destKey dne).trans hdst) ((unchanged.lookup mintKey mne).trans hmnt)
      ((unchanged.lookup vaultKey vne).trans hvlt) hsb4 ixOp ixLen ixAmt amtPos ⟨od4, of4⟩ osb4 (ssb4.trans sbsz)
      (by simpa only [rsb4] using sbmagic) ⟨(sd4.trans sd3).trans size.1, (sf4.trans sf3).trans size.2.2⟩
      ⟨magic.1, hdr4.1⟩ hdr4.2 tokId dexMint dexVault idx1 idx1Lt (fun j hj hne => by
        have hne' : j.toNat ≠ idx1.toNat := fun e => hne (UInt64.toNat_inj.mp e)
        by_cases hj0 : j = idx0
        · rw [hj0]
          exact .inl (congrArg Leg.active rz4)
        · have hne0 : j.toNat ≠ idx0.toNat := fun e => hj0 (UInt64.toNat_inj.mp e)
          rw [ro4 j.toNat hj hne', ro3 j.toNat hj hne0]
          exact otherFlat j.toNat hj hne0 hne')
      (by
        rw [rl4', rsb4]
        exact hop) capGe noOv imOk totCapGe vaultBalGe splOwn splSz mintInit mintDec
      vaultSt destSt vaultMint destMint vaultNN destNN vaultAuth splBal splNoOv pda offCurve
  exact ⟨c3, c4, t, tr3, refreshed.trace, sl3, ⟨f4, hf4, rl4', (by rw [rl4']), (by
      rw [rl4']
      exact hop.1), (by
      rw [rl4']
      exact hop.2.1)⟩, hOk,
    unchanged.trace.step (step7 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard hSign), m3, d',
    f', vlt', dst', (fr7 mktKey kne.1 kne.2.1 kne.2.2.1 kne.2.2.2).trans ((refreshFrame mktKey hdm.symm hms hmf).trans
      hm3), hd', hf', hv', hs', rm3, (by rw [tc, rdd4]), (by rw [cap, rh4']), va, da⟩

end Main

/-! ### Concrete two-leg witness (the multi-market hypotheses are inhabited, not vacuous) -/

/-- `n` zero bytes with the listed `(offset, byte)` cells set. -/
def sparseBytes (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

/-- Market `m0` (`marketId = 1`), 464 bytes. -/
def witM0 : ByteArray := sparseBytes 464 [(0, 77), (1, 75), (2, 84), (3, 80), (8, 1), (16, 9), (88, 10),
  (112, 100), (192, 7), (224, 5), (256, 50), (288, 1), (296, 3)]

/-- Sibling market `m1` (`marketId = 2`), 464 bytes. -/
def witM1 : ByteArray := sparseBytes 464 [(0, 77), (1, 75), (2, 84), (3, 80), (8, 2), (16, 9), (88, 20),
  (112, 100), (224, 9), (256, 60), (288, 1), (296, 4)]

/-- User's 976-byte two-market portfolio. -/
def witP : ByteArray := sparseBytes 976 [(0, 80), (1, 70), (2, 76), (3, 79), (16, 6), (24, 9), (56, 8),
  (88, 232), (89, 3), (96, 3), (104, 3), (144, 1), (145, 1), (152, 1), (160, 1), (192, 5), (200, 50),
  (216, 2), (224, 2), (232, 132), (233, 3), (240, 2), (248, 1), (249, 1), (256, 2), (264, 2), (296, 9),
  (304, 60), (320, 1), (328, 1), (336, 244), (337, 1), (344, 4)]

def witKeyDex : Pubkey := ⟨9, 0, 0, 0⟩
def witKeyOwner : Pubkey := ⟨8, 0, 0, 0⟩
def witKeyM0 : Pubkey := ⟨1, 0, 0, 0⟩
def witKeyM1 : Pubkey := ⟨2, 0, 0, 0⟩

/-- **Non-vacuity.**  Concrete two-market portfolio witness satisfying `TwoMktHyps`. -/
theorem twoMarket_witness :
    TwoMktHyps 1000 witKeyM0 witKeyM1 witM0 witM1 witP 0 1 100 ∧
    (let a := portfolioLayout.readSlotBytes witP 0
     let b := portfolioLayout.readSlotBytes witP 1
     a.active ≠ 0 ∧ a.side ≠ SIDE_FLAT ∧ b.active ≠ 0 ∧ b.side ≠ SIDE_FLAT ∧
       a.marketId ≠ b.marketId ∧ a.market ≠ b.market) ∧
    (portfolioLayout.readSlotBytes witP 1).lastRefreshSlot ≠ 1000 ∧
    (Market.readBytes witM1).lastOracleSlot.toNat + (Market.readBytes witM1).maxStaleness.toNat < 1000 ∧
    (witM0.size = Market.size.toNat ∧ witM1.size = Market.size.toNat ∧
      witP.size = portfolioLayout.totalSize.toNat) ∧
    ((Market.readBytes witM0).magic = MAGIC_MARKET ∧ (Market.readBytes witM1).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes witP).magic = MAGIC_PORTFOLIO) ∧
    ((Market.readBytes witM0).dex = witKeyDex ∧ (Market.readBytes witM1).dex = witKeyDex ∧
      (PortfolioHeader.readBytes witP).dex = witKeyDex ∧ (PortfolioHeader.readBytes witP).owner = witKeyOwner) ∧
    [witKeyDex, witKeyM0, witKeyM1, witKeyOwner].Nodup := by
  unfold TwoMktHyps
  dsimp only
  repeat' refine And.intro ?_ ?_
  all_goals decide +kernel

end Percolator.Verify.TypedMultiMarketOutageExit
