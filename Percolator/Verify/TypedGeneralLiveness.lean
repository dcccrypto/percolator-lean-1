import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedMultiMarketOutageExit
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.StructFrameAuto

/-!
# TypedGeneralLiveness
-/

namespace Percolator.Verify.TypedGeneralLiveness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open TxForward WireAuto TxCommitFrame HandlerAuto
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLiveness
open LeanSVM.Input
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedMultiMarketOutageExit (load_sideSel findMktInTrailLoop_first)
open Percolator.TypedAccounts
open Percolator.Core.Kernels.Specs

theorem pubkeyIsZero_eq (p : Ptr) (s : SvmState) :
    Core.Kernels.pubkeyIsZero p s = .ok (decide (readPubkey s p = Pubkey.zero)) s :=
  (fwd_pubkeyIsZero p s).run

open Core.Kernels.Specs in
/-- `sweepResolvedDust` on a resolved market whose positive PnL is fully claimed: the residual dust moves to
insurance and `insFronted` is cleared. -/
private theorem sweep_run {d m p lp : Ptr} (f : Frame d m p lp) {s : SvmState} {D : Dex} {M : Market}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hP : M.totalPosPnl = 0) (hSt : M.status = STATUS_RESOLVED)
    (hIA : M.insuranceAuth ≠ Pubkey.zero) (hBA : M.bufferAuth ≠ Pubkey.zero)
    (hRes : M.realizedPool.toNat ≤ D.totalResidual.toNat)
    (hIns : M.insurance.toNat + M.realizedPool.toNat < 2 ^ 64)
    (hTI : D.totalInsurance.toNat + M.realizedPool.toNat < 2 ^ 64) :
    ∃ r s', Core.Kernels.sweepResolvedDust d m s = .ok r s' ∧
      Ctx s s' d m p lp
        { D with totalResidual := D.totalResidual - M.realizedPool,
                 totalInsurance := D.totalInsurance + M.realizedPool }
        { M with realizedPool := 0, insurance := M.insurance + M.realizedPool, insFronted := 0 }
        (PortfolioHeader.read s p) (Leg.read s lp) := by
  have c : Ctx s s d m p lp D M (PortfolioHeader.read s p) (Leg.read s lp) := ⟨hD, hM, rfl, rfl, MemStackOr.refl _ _⟩
  have pz {q : Ptr} {t : SvmState} (h : readPubkey t q ≠ Pubkey.zero) :
      Core.Kernels.pubkeyIsZero q t = .ok false t := by
    simpa [h] using pubkeyIsZero_eq q t
  unfold Core.Kernels.sweepResolvedDust
  refine bind_totP _ ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨congrArg Market.totalPosPnl c.rm.symm, rfl⟩) ?_
  rw [ite_eq_left (beq_iff_eq.mpr hP)]
  refine bind_totP false (pz fun h => hIA ((congrArg Market.insuranceAuth c.rm).symm.trans h)) ?_
  refine bind_totP _ (pubkeyIsZero_eq _ _) ?_
  refine bind_totP _ ((Market.get_realizedPool_ok_iff ..).mpr ⟨congrArg Market.realizedPool c.rm.symm, rfl⟩) ?_
  by_cases hd : M.realizedPool > 0
  focus
    obtain ⟨s1, h1⟩ : ∃ t, Market.set_realizedPool m 0 s = .ok () t := ⟨_, rfl⟩
    obtain ⟨r1, w1⟩ := Market.read_after_set_realizedPool _ _ _ _ f.vm h1
    have c1 := c.wM f (by decide) (by decide) (c.rm ▸ r1) w1
    obtain ⟨r2, s2, h2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalResidualOff)
      (s := s1) (delta := M.realizedPool)
      (show _ ≤ (Dex.read s1 d).totalResidual.toNat from c1.rd ▸ hRes)
    obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ f.vd h2
    have c2 := c1.wD f (by decide) (by decide) (c1.rd ▸ rd2) w2
    obtain ⟨r3, s3, h3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.insuranceOff)
      (s := s2) (delta := M.realizedPool)
      (show (Market.read s2 m).insurance.toNat + _ < _ from c2.rm ▸ hIns)
    obtain ⟨rd3, -, -, -, w3⟩ := Market.read_after_add_insurance _ _ _ _ _ f.vm h3
    have c3 := c2.wM f (by decide) (by decide) (c2.rm ▸ rd3) w3
    obtain ⟨r4, s, h4⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalInsuranceOff)
      (s := s3) (delta := M.realizedPool)
      (show (Dex.read s3 d).totalInsurance.toNat + _ < _ from c3.rd ▸ hTI)
    obtain ⟨rd4, -, -, -, w4⟩ := Dex.read_after_add_totalInsurance _ _ _ _ _ f.vd h4
    have c := c3.wD f (by decide) (by decide) (c3.rd ▸ rd4) w4
    rw [ite_eq_left hd]
    refine bind_totP () h1 (bind_totP r2 h2 ?_)
    rw [ite_eq_left (by simp)]
    refine bind_totP r3 h3 (bind_totP r4 h4 ?_)
  rotate_left
  focus
    have h0 := u64_eq_zero_of_not_pos hd
    rw [ite_eq_right hd]
    have c : Ctx s s d m p lp
        { D with totalResidual := D.totalResidual - M.realizedPool
                 totalInsurance := D.totalInsurance + M.realizedPool }
        { M with realizedPool := 0, insurance := M.insurance + M.realizedPool }
        (PortfolioHeader.read s p) (Leg.read s lp) :=
      c.cc (by rw [h0, UInt64.sub_zero, UInt64.add_zero]) (by
        cases M
        simp_all) rfl rfl
  all_goals
    obtain ⟨s5, h5⟩ : ∃ t, Market.set_insFronted m 0 s = .ok () t := ⟨_, rfl⟩
    obtain ⟨r5, w5⟩ := Market.read_after_set_insFronted _ _ _ _ f.vm h5
    have c5 := c.wM f (by decide) (by decide) (c.rm ▸ r5) w5
    refine bind_totP _ ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status c.rm.symm, rfl⟩) ?_
    rw [ite_eq_left (beq_iff_eq.mpr hSt)]
    refine bind_totP () h5 ?_
    rw [ite_eq_right (by simp)]
    refine bind_totP false (pz fun h => hBA ((congrArg Market.bufferAuth c5.rm).symm.trans h)) ?_
    exact ⟨(), s5, rfl, c5⟩

/-- The strict three-account bundle behind `op17Metas`. -/
private def bnd {c : Chain} {dexKey mktKey pflKey : Pubkey} {ix : ByteArray} (pid : Pubkey)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] ix)
    (distinct : [dexKey, mktKey, pflKey].Nodup) : TxSlotBundle c (op17Metas dexKey mktKey pflKey) [] ix pid 3 :=
  mkStrictBundle bounds (by simp [op17Metas]) (fun j =>
    txAccSpecs_all_nonDup_of_nodup c (op17Metas dexKey mktKey pflKey) []
    (by simpa only [op17Metas, List.map_cons, List.map_nil] using distinct) j.val j.isLt)

open Core.Kernels Core.Kernels.Specs in
/-- Pre-state reads, the handler's account checks and the commit epilogue of the strict 3-account bundle. -/
private theorem bnd_facts {c : Chain} {pid dexKey mktKey pflKey : Pubkey} {ix : ByteArray} {d m f : ChainAcct}
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] ix) (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    {idx : UInt64} (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey) :
    let b := bnd pid bounds distinct
    PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
    (do
      AccountView.requireWritable (b.slotPtr 0) Err.invalidAccountData
      AccountView.requireWritable (b.slotPtr 1) Err.invalidAccountData
      AccountView.requireWritable (b.slotPtr 2) Err.invalidAccountData
      checkOwnedMagic (b.slotPtr 0) b.progIdPtr Dex.size MAGIC_DEX PErr.invalidMagic
      checkOwnedMagic (b.slotPtr 1) b.progIdPtr Market.size MAGIC_MARKET PErr.invalidMagic
      checkOwnedMagic (b.slotPtr 2) b.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic : SolanaM Unit)
        b.sPre = .ok () b.sPre ∧
    Market.require_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch b.sPre = .ok () b.sPre ∧
    PortfolioHeader.require_dex (b.dataPtr 2) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch b.sPre =
      .ok () b.sPre ∧
    (∀ s, MemStackOr b.sPre s (fun _ => False) →
      Dex.read s (b.dataPtr 0) = Dex.readBytes d.data ∧ Market.read s (b.dataPtr 1) = Market.readBytes m.data ∧
      PortfolioHeader.read s (b.dataPtr 2) = PortfolioHeader.readBytes f.data ∧
      (∀ j : UInt64, j.toNat < 8 →
        Leg.read s (legPtrAt (b.dataPtr 2) j) = portfolioLayout.readSlotBytes f.data j.toNat) ∧
      Core.Kernels.findLegLoop (b.dataPtr 2) (Market.readBytes m.data).marketId 0 s = .ok idx s ∧
      Leg.require_market (legPtrAt (b.dataPtr 2) idx) (AccountView.keyPtr (b.slotPtr 1))
        PErr.marketMismatch s = .ok () s) ∧
    ∀ s t, MemStackOr b.sPre s (fun _ => False) →
      MemStackOr s t (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx)) →
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.read t (b.dataPtr 0) ∧ Market.readBytes m'.data = Market.read t (b.dataPtr 1) ∧
        PortfolioHeader.readBytes f'.data = PortfolioHeader.read t (b.dataPtr 2) ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Leg.read t (legPtrAt (b.dataPtr 2) idx) ∧
        ∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  intro b
  have ndD : b.nonDup 0 = true := rfl
  have ndM : b.nonDup 1 = true := rfl
  have ndF : b.nonDup 2 = true := rfl
  have getD : c.accts (b.key 0) = some d := hd
  have getM : c.accts (b.key 1) = some m := hm
  have getF : c.accts (b.key 2) = some f := hf
  have wr (i : Fin 3) : metaIsWritable (op17Metas dexKey mktKey pflKey) (b.key i) = true := by
    rcases i with ⟨_ | _ | _ | _, hi⟩
    all_goals first
      | omega
      | simp [op17Metas, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ownD := owned_magic b ndD getD owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b ndM getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b ndF getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, dspan⟩ := b.lift_checkOwnedMagic ndD (by decide) ownD
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic ndM (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic ndF (by decide) ownF
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by simp only [slot_acct b getD, size.1, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by simp only [slot_acct b getM, size.2.1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    simp only [slot_acct b getF, size.2.2, Nat.le_refl]
  have preD := Dex.readBytes_eq_read_pre b ndD ds
  have preM := Market.readBytes_eq_read_pre b ndM ms
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := 2) ndF fs
  rw [slot_acct b getD] at preD
  rw [slot_acct b getM] at preM
  rw [slot_acct b getF] at preF preLeg
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    ⟨dspan, mspan, fspan, b.lift_disj_data (i := 0) (j := 1) (by decide) ndD ndM ds ms,
      b.lift_disj_data (i := 0) (j := 2) (by decide) ndD ndF ds fs,
      b.lift_disj_data (i := 1) (j := 2) (by decide) ndM ndF ms fs⟩
  have dexKeyRead := b.lift_read_keyPtr (i := 0) ndD
  have reads (s : SvmState) (fr : MemStackOr b.sPre s (fun _ => False)) :
      Dex.read s (b.dataPtr 0) = Dex.readBytes d.data ∧ Market.read s (b.dataPtr 1) = Market.readBytes m.data ∧
      PortfolioHeader.read s (b.dataPtr 2) = PortfolioHeader.readBytes f.data ∧
      (∀ j : UInt64, j.toNat < 8 →
        Leg.read s (legPtrAt (b.dataPtr 2) j) = portfolioLayout.readSlotBytes f.data j.toNat) ∧
      Core.Kernels.findLegLoop (b.dataPtr 2) (Market.readBytes m.data).marketId 0 s = .ok idx s ∧
      Leg.require_market (legPtrAt (b.dataPtr 2) idx) (AccountView.keyPtr (b.slotPtr 1))
        PErr.marketMismatch s = .ok () s := by
    have leg (j : UInt64) (hj : j.toNat < 8) :
        portfolioLayout.readSlot s (b.dataPtr 2) j = portfolioLayout.readSlotBytes f.data j.toNat := by
      refine (leg_read_of_frame fspan hj fr).trans ?_
      simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm
    have mkey : readPubkey s (AccountView.keyPtr (b.slotPtr 1)) = mktKey := by
      have eq := fr.readPubkey_outside (b.keyPtr_spanValid (i := 1) ndM) (off := 0) (by decide) (by simp)
      rw [u64_add_0] at eq
      exact eq.trans (b.lift_read_keyPtr (i := 1) ndM)
    refine ⟨(Dex.read_eq_of_memStackOr dspan fr (by simp)).trans preD.symm,
      (Market.read_eq_of_memStackOr mspan fr (by simp)).trans preM.symm,
      (PortfolioHeader.read_eq_of_memStackOr (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid fr
        (by simp)).trans preF.symm, leg, find_leg_from_slots idxLt leg first ⟨target.1, target.2.1⟩,
      (Leg.require_market_ok_iff ..).mpr ⟨?_, rfl⟩⟩
    change (portfolioLayout.readSlot s (b.dataPtr 2) idx).market = _
    rw [leg idx idxLt, target.2.2, mkey]
  refine ⟨pf, ?_, ?_, ?_, reads, fun s t fr wall => ?_⟩
  · have w0 := writable b ndD (wr 0)
    have w1 := writable b ndM (wr 1)
    have w2 := writable b ndF (wr 2)
    exact bind_step w0 (bind_step w1 (bind_step w2 (bind_step ownD (bind_step ownM ownF))))
  · exact (Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex preM).symm.trans
      (linked.1.trans dexKeyRead.symm), rfl⟩
  · exact (PortfolioHeader.require_dex_ok_iff ..).mpr ⟨(congrArg PortfolioHeader.dex preF).symm.trans
      (linked.2.trans dexKeyRead.symm), rfl⟩
  have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
    WireAuto.MemStackOr.stack_then fr (wall.weaken fun _ => op17_wall_slots b ndD ndM ndF ds ms fs idxLt fspan)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ :=
    Dex.readBytes_commitTx b rfl writes ndD getD (Nat.le_of_eq size.1.symm) (wr 0)
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ :=
    Market.readBytes_commitTx b rfl writes ndM getM (Nat.le_of_eq size.2.1.symm) (wr 1)
  obtain ⟨f', hf', fOwn, fSz, _, fHdr, fSlots, _⟩ :=
    portfolioLayout.readBytes_commitTx b rfl writes ndF getF (Nat.le_of_eq size.2.2.symm) (wr 2)
  refine ⟨⟨d', m', f', hd', hm', hf', dOwn.trans owner.1, mOwn.trans owner.2.1, fOwn.trans owner.2.2, dSz, mSz,
    fSz, dRead, mRead, fHdr, ?_, fun j hj hne => ?_⟩, fun key h1 h2 h3 => commitTx_not_writable_eq _ _ _ _ ?_⟩
  · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    rfl
  · have hjn : (UInt64.ofNat j).toNat = j := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hjne : UInt64.ofNat j ≠ idx := fun e => hne (hjn.symm.trans (congrArg UInt64.toNat e))
    rw [fSlots j hj]
    change Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = _
    rw [op17_other_leg pf idxLt (by omega) hjne wall]
    simpa only [hjn] using (reads s fr).2.2.2.1 (UInt64.ofNat j) (by omega)
  · simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
      beq_false_of_ne (Ne.symm h3)]

theorem op17_claimResolved_final_sweep
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] op17Ix)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (resolved : (Market.readBytes m.data).status = STATUS_RESOLVED)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (den : (Market.readBytes m.data).resolvedDen ≠ 0)
    (payFits : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (payPool : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat ≤ (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (final : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl =
      (Market.readBytes m.data).totalPosPnl)
    (poolBacked : (Market.readBytes m.data).realizedPool.toNat ≤
      (Dex.readBytes d.data).totalResidual.toNat)
    (insAuth : (Market.readBytes m.data).insuranceAuth ≠ Pubkey.zero)
    (bufAuth : (Market.readBytes m.data).bufferAuth ≠ Pubkey.zero)
    (insFits : (Market.readBytes m.data).insurance.toNat +
      ((Market.readBytes m.data).realizedPool -
        UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
          (Market.readBytes m.data).resolvedNum.toNat /
          (Market.readBytes m.data).resolvedDen.toNat)).toNat < 2 ^ 64)
    (totInsFits : (Dex.readBytes d.data).totalInsurance.toNat +
      ((Market.readBytes m.data).realizedPool -
        UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
          (Market.readBytes m.data).resolvedNum.toNat /
          (Market.readBytes m.data).resolvedDen.toNat)).toNat < 2 ^ 64) :
    ∃ t,
      Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] op17Ix pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] op17Ix pid) =
        .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let pay : UInt64 := UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat)
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          totalResidual := ((Dex.readBytes d.data).totalResidual - pay) -
            ((Market.readBytes m.data).realizedPool - pay)
          totalCapital := (Dex.readBytes d.data).totalCapital + pay
          totalInsurance := (Dex.readBytes d.data).totalInsurance +
            ((Market.readBytes m.data).realizedPool - pay) } ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          realizedPool := 0
          totalPosPnl := 0
          insurance := (Market.readBytes m.data).insurance +
            ((Market.readBytes m.data).realizedPool - pay)
          insFronted := 0 } ∧
        PortfolioHeader.readBytes f'.data = { PortfolioHeader.readBytes f.data with
          capital := (PortfolioHeader.readBytes f.data).capital + pay } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          (if (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm = 0
            then Core.Kernels.Specs.zeroLeg
            else { portfolioLayout.readSlotBytes f.data idx.toNat with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨pf, ck, hMk, hPf, rd, epi⟩ := bnd_facts (pid := pid) bounds distinct hd hm hf owner size magic linked
    idxLt first ⟨target.1, target.2.1, target.2.2.1⟩
  have room : MathSpecs.StackRoom (bnd pid bounds distinct).sPre 8 :=
    show 8 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat by decide
  obtain ⟨q, s1, runQ, hq, _, _, hstk, _⟩ := MathSpecs.mulDiv64_succeeds_full _ _ _ _ den payFits room
  unfold floorMulDiv at hq
  obtain rfl : q = UInt64.ofNat _ := (UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat hq)
  have fr1 := Core.Kernels.Specs.memStackOr_false_of_stack hstk
  obtain ⟨rD, rM, rH, rL, -, -⟩ := rd s1 fr1
  obtain ⟨-, rM0, -, rL0, find, link⟩ := rd _ (MemStackOr.refl _ _)
  have hcond : ¬ (((Market.readBytes m.data).resolvedDen == 0 ||
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl == 0) = true) := by
    have h2 := target.2.2.2.2.2
    simp only [Bool.or_eq_true, beq_iff_eq, den, false_or]
    intro h
    simp [h] at h2
  have rL1 := rL idx idxLt
  have rL01 := rL0 idx idxLt
  generalize Dex.readBytes d.data = D0 at *
  generalize Market.readBytes m.data = M0 at *
  generalize PortfolioHeader.readBytes f.data = H0 at *
  generalize portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  subst rD rM rH rL1
  obtain ⟨s7, run, hD7, hM7, hH7, hL7, -, wall7⟩ := op17_before_sweep pf idxLt _ _ target.2.2.2.2.2
    (hq.symm ▸ payPool) (hq.symm ▸ payResidual) (hq.symm ▸ capFits) (hq.symm ▸ totalCapFits)
    (Nat.le_of_eq (congrArg UInt64.toNat final)) target.1 target.2.2.2.1 target.2.2.2.2.1
  have hsubR := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hq.symm ▸ payPool))
  have hsubRes := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hq.symm ▸ payResidual))
  obtain ⟨_, t, hsw, c8⟩ := sweep_run (pf.leg idxLt) hD7 hM7 (final ▸ UInt64.sub_self _) resolved insAuth bufAuth (by
    dsimp only
    omega) insFits totInsFits
  have hrun : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO (bnd pid bounds distinct).sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleClaimResolved
    refine bind_step (dexMarketPortfolio_unpack _ rfl rfl rfl) ?_
    refine bind_step ck (bind_step hMk (bind_step hPf ?_))
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status rM0.symm, rfl⟩)
      (bind_step (guard (beq_iff_eq.mpr resolved)) ?_)
    refine bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId rM0.symm, rfl⟩)
      (bind_step find (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step link (bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side rL01.symm, rfl⟩)
      (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis rL01.symm, rfl⟩)
        (bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr target.2.2.2.1,
          beq_iff_eq.mpr target.2.2.2.2.1⟩)) ?_)))
    refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl rL01.symm, rfl⟩) ?_
    refine bind_step ((Market.get_resolvedNum_ok_iff ..).mpr ⟨congrArg Market.resolvedNum rM0.symm, rfl⟩) ?_
    refine bind_step ((Market.get_resolvedDen_ok_iff ..).mpr ⟨congrArg Market.resolvedDen rM0.symm, rfl⟩) ?_
    rw [ite_eq_right hcond]
    exact bind_step runQ (run _ hsw)
  refine ⟨t, hrun, (route_serialized bounds (by decide)).trans hrun, ?_⟩
  obtain ⟨⟨d', m', f', hd', hm', hf', o1, o2, o3, z1, z2, z3, eD, eM, eH, eL, eO⟩, keys⟩ :=
    epi s1 t fr1 (wall7.trans_same (op17_wall_of_ctx (pf.leg idxLt) c8))
  refine ⟨⟨d', m', f', hd', hm', hf', o1, o2, o3, z1, z2, z3, eD.trans c8.rd, ?_, eH.trans (c8.rh.trans hH7),
    eL.trans (c8.rl.trans hL7), eO⟩, keys⟩
  rw [eM, c8.rm, final, UInt64.sub_self]



section Margin

open Core.Kernels.Specs in
/-- The margin-arithmetic side conditions of a leg refresh (no wrap in `newMargin`, lock rebalance). -/
def SyncFits (L : Leg) (M : Market) (H : PortfolioHeader) : Prop :=
  (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
    adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
    adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
  (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + newMarginNat L M M.mmBps < 2 ^ 64 ∧
  (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + newMarginNat L M M.imBps < 2 ^ 64 ∧
  L.lockedMm.toNat ≤ H.totalLockedMm.toNat ∧ H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64

open Core.Kernels Core.Kernels.Specs in
/-- `computeMarginWithAdlFloor` succeeds when its rounded requirement and ADL dust fit in `u64`. -/
private theorem cmaf_ok (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h2 : marginReqNat eff.toNat mark.toNat bps.toNat < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r s', computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s' := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he]⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, -⟩ := MathSpecs.mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ h2
  obtain ⟨q2, s2, r2, -⟩ := MathSpecs.mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  have hq2 := (computeMarginReq_spec hSp hReq).1
  exact ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rw [adlDustMargin_toNat, hq2]
    exact h3)) rfl)⟩

/-- `effQtyCeil` always succeeds (its ceiling quotient is at most `rawB`). -/
private theorem effQtyCeil_ok (rawB oi raw : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 8) :
    ∃ r s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s' := by
  unfold Core.Kernels.effQtyCeil
  by_cases h0 : (raw == 0) = true
  · exact ⟨0, s, by simp [h0]⟩
  rw [ite_eq_right h0]
  by_cases hge : oi ≥ raw
  · exact ⟨rawB, s, by simp [hge]⟩
  rw [ite_eq_right hge]
  have hlt : oi.toNat < raw.toNat := Nat.lt_of_not_le (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
  have h1 : rawB.toNat * oi.toNat + raw.toNat - 1 < raw.toNat * (rawB.toNat + 1) := by
    have : rawB.toNat * oi.toNat ≤ rawB.toNat * raw.toNat := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm raw.toNat rawB.toNat]
    omega
  have := Nat.div_lt_of_lt_mul h1
  have := rawB.toNat_lt
  obtain ⟨q, s', h, -⟩ := MathSpecs.mulDiv64Ceil_succeeds_full rawB oi raw s
    (fun e => h0 (beq_iff_eq.mpr e)) (show _ / raw.toNat < 2 ^ 64 by omega) hSp
  exact ⟨q, s', h⟩

open Core.Kernels Core.Kernels.Specs in
/-- `syncLegMargins` on an open leg runs to completion when the margin arithmetic fits. -/
private theorem sync_act {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ b s', syncLegMargins m p i curSlot s = .ok b s' ∧ True := by
  obtain ⟨hE1, hQm, hDm, hQi, hDi, hMm, hIm, hlock, hcap⟩ := hF
  have f := pf.leg hi
  unfold syncLegMargins
  refine bind_totP _ ((Leg.get_cachedMm_ok_iff ..).mpr ⟨congrArg Leg.cachedMm c.rl.symm, rfl⟩)
    (bind_totP _ ((Leg.get_cachedIm_ok_iff ..).mpr ⟨congrArg Leg.cachedIm c.rl.symm, rfl⟩) ?_)
  refine bind_totP _ ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩)
    (bind_totP _ ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩) ?_)
  refine bind_totP _ (load_sideSel s m L.side Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort
    (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)) ?_
  refine bind_totP _ (load_sideSel s m L.side Market.rawBasisLongOff Market.rawBasisShortOff
    M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)) ?_
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
    exact ⟨hs, hr⟩
  obtain ⟨eff, sA, hEffRun⟩ := effQtyCeil_ok L.rawBasis _ _ (hSp.mono (by omega))
  obtain ⟨hEffV, hEffStep⟩ := effQtyCeil_spec (hSp.mono (by omega)) hEffRun
  have hn : ¬ (L.side = SIDE_FLAT ∨ L.rawBasis = 0) := fun h => h.elim hs (fun e => by simp [e] at hr)
  have hEffN : eff.toNat = effNat L M := by
    rw [hEffV, effNat, ite_eq_right hn]
  refine bind_totP eff ((congrFun (ite_eq_left hact) s).trans hEffRun) ?_
  have c := c.stackOnly f hEffStep.2.1
  have hSpA := StackStep.room_after (need := 32) (k := 8) hSp hEffStep.1
  refine bind_totP _ ((Market.get_markPrice_ok_iff ..).mpr ⟨congrArg Market.markPrice c.rm.symm, rfl⟩)
    (bind_totP _ ((Market.get_minMm_ok_iff ..).mpr ⟨congrArg Market.minMm c.rm.symm, rfl⟩)
      (bind_totP _ ((Market.get_mmBps_ok_iff ..).mpr ⟨congrArg Market.mmBps c.rm.symm, rfl⟩) ?_))
  obtain ⟨n0, sB, hCm1⟩ := cmaf_ok eff _ _ M.markPrice M.mmBps M.minMm (hSpA.mono (by omega)) (hEffN ▸ hE1)
    (hEffN ▸ hQm) (hEffN ▸ hDm)
  obtain ⟨hq0, hCm1S⟩ := computeMarginWithAdlFloor_spec (hSpA.mono (by omega)) hCm1
  refine bind_totP n0 hCm1 ?_
  have c := c.stackOnly f hCm1S.2.1
  have hSpB := StackStep.room_after (need := 16) (k := 16) (hSpA.mono (by omega)) hCm1S.1
  refine bind_totP _ ((Market.get_imBps_ok_iff ..).mpr ⟨congrArg Market.imBps c.rm.symm, rfl⟩) ?_
  obtain ⟨n1, sC, hCm2⟩ := cmaf_ok eff _ _ M.markPrice M.imBps M.minMm hSpB (hEffN ▸ hE1) (hEffN ▸ hQi)
    (hEffN ▸ hDi)
  obtain ⟨hq1, hCm2S⟩ := computeMarginWithAdlFloor_spec hSpB hCm2
  refine bind_totP n1 hCm2 ?_
  have c := c.stackOnly f hCm2S.2.1
  refine bind_totP _ ((PortfolioHeader.get_totalMm_ok_iff ..).mpr ⟨congrArg PortfolioHeader.totalMm c.rh.symm, rfl⟩)
    (bind_totP _ ((PortfolioHeader.get_totalIm_ok_iff ..).mpr ⟨congrArg PortfolioHeader.totalIm c.rh.symm, rfl⟩) ?_)
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
    then M.minMm else n0) = nM
  generalize hNI : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n1 < M.minMm)) = true
    then M.minMm else n1) = nI
  have hnMv := newMargin_toNat hEffN hq0 hNM
  have hnIv := newMargin_toNat hEffN hq1 hNI
  refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
  refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
  obtain ⟨s1, h1, -, c⟩ := ctx_set_PortfolioHeader_totalMm f c _
  obtain ⟨s2, h2, -, c⟩ := ctx_set_PortfolioHeader_totalIm f c _
  obtain ⟨s3, h3, -, c⟩ := ctx_set_Leg_cachedMm f c nM
  obtain ⟨s4, h4, -, c⟩ := ctx_set_Leg_cachedIm f c nI
  obtain ⟨s5, h5, -, c⟩ := ctx_set_Leg_lastRefreshSlot f c curSlot
  obtain ⟨s6, h6, -, c⟩ := ctx_set_Leg_bankruptMark f c 0
  refine bind_totP () h1 (bind_totP () h2 (bind_totP () h3 (bind_totP () h4 (bind_totP () h5 (bind_totP () h6 ?_)))))
  refine bind_totP _ ((Market.get_lastOracleSlot_ok_iff ..).mpr ⟨congrArg Market.lastOracleSlot c.rm.symm, rfl⟩) ?_
  obtain ⟨s7, h7, -, c⟩ := ctx_set_Leg_postOracle f c (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
  refine bind_totP () h7 ?_
  refine bind_totP _ ((Leg.get_lockedMm_ok_iff ..).mpr ⟨congrArg Leg.lockedMm c.rl.symm, rfl⟩) ?_
  by_cases hA : L.lockedMm > nM
  · rw [ite_eq_left hA]
    have hsub := u64_sub_toNat (x := L.lockedMm) (y := nM) (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hA))
    obtain ⟨s8, h8, -, c⟩ := ctx_set_Leg_lockedMm f c nM
    obtain ⟨r1, s9, h9, -, c⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c (L.lockedMm - nM) (by
      show _ ≤ H.totalLockedMm.toNat
      omega)
    obtain ⟨r2, s10, h10, -, -⟩ := ctx_add_PortfolioHeader_capital f c (L.lockedMm - nM) (by
      show H.capital.toNat + _ < 2 ^ 64
      omega)
    exact bind_totP () h8 (bind_totP r1 h9 (bind_totP r2 h10 ⟨(), s10, rfl, trivial⟩))
  rw [ite_eq_right hA]
  by_cases hB : nM > L.lockedMm
  · rw [ite_eq_left hB]
    refine bind_totP _ ((PortfolioHeader.get_capital_ok_iff ..).mpr
      ⟨congrArg PortfolioHeader.capital c.rh.symm, rfl⟩) ?_
    generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
    have htu : tu.toNat ≤ H.capital.toNat := by
      subst hTU
      split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    by_cases hT : tu > 0
    · rw [ite_eq_left hT]
      obtain ⟨s8, h8, -, c⟩ := ctx_set_PortfolioHeader_capital f c (H.capital - tu)
      obtain ⟨r1, s9, h9, -, c⟩ := ctx_add_PortfolioHeader_totalLockedMm f c tu (by
        show H.totalLockedMm.toNat + _ < 2 ^ 64
        omega)
      obtain ⟨s10, h10, -, -⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm + tu)
      exact bind_totP () h8 (bind_totP r1 h9 ⟨(), s10, h10, trivial⟩)
    · rw [ite_eq_right hT]
      exact ⟨(), s7, rfl, trivial⟩
  · rw [ite_eq_right hB]
    exact ⟨(), s7, rfl, trivial⟩

end Margin

section WdClose

/-- Wind-down OI reduction of `closeSingleLegSide` (`⌊rawB·oi/r⌋`, snapping to `oi` when `rawB = r`). -/
def wdOiRed (oi r rawB : UInt64) : UInt64 :=
  if oi = 0 ∨ r = 0 then 0 else if rawB = r then oi
  else UInt64.ofNat (rawB.toNat * oi.toNat / r.toNat)

/-- `deriveAdlU64` value. -/
def wdAdl (oi r : UInt64) : UInt64 :=
  if r = 0 ∨ oi ≥ r then ADL_ONE else UInt64.ofNat (ADL_ONE.toNat * oi.toNat / r.toNat)

open Core.Kernels Core.Kernels.Specs in
/-- `deriveAdlU64` returns `wdAdl` and only touches the stack. -/
private theorem deriveAdl_run (oi r : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 8) :
    ∃ sB, deriveAdlU64 oi r s = .ok (wdAdl oi r) sB ∧ MemStackOr s sB (fun _ => False) := by
  unfold deriveAdlU64 wdAdl
  by_cases hc : r = 0 ∨ oi ≥ r
  · rw [ite_eq_left (by simpa using hc), ite_eq_left hc]
    exact ⟨s, rfl, MemStackOr.refl _ _⟩
  have hlt : oi.toNat < r.toNat := Nat.lt_of_not_le (fun h => hc (Or.inr (UInt64.le_iff_toNat_le.mpr h)))
  have hfit : ADL_ONE.toNat * oi.toNat / r.toNat < 2 ^ 64 := by
    have := Nat.div_le_of_le_mul (k := r.toNat)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.mul_le_mul_right ADL_ONE.toNat (Nat.le_of_lt hlt)))
    have := ADL_ONE.toNat_lt
    omega
  rw [ite_eq_right (by simpa using hc), ite_eq_right hc]
  obtain ⟨q, sB, hrun, hqv, -, -, hstk, -⟩ := MathSpecs.mulDiv64_succeeds_full ADL_ONE oi r s
    (fun e => hc (Or.inl e)) hfit hSp
  obtain rfl : q = UInt64.ofNat _ := (UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat hqv)
  exact ⟨sB, hrun, memStackOr_false_of_stack hstk⟩

/-- The `oiRed` computation of the wind-down branch of `closeSingleLegSide` returns `wdOiRed`. -/
private theorem oiRed_run (oi r rawB : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 8)
    (hr : rawB.toNat ≤ r.toNat) :
    ∃ sA, MemStackOr s sA (fun _ => False) ∧ StackStep s sA 8 ∧ (wdOiRed oi r rawB).toNat ≤ oi.toNat ∧
      ∀ {β : Type} (k : UInt64 → SolanaM β) {b : β} {t : SvmState}, k (wdOiRed oi r rawB) sA = .ok b t →
        (if (oi == 0 || r == 0) = true then pure 0 >>= k else if (rawB == r) = true then pure oi >>= k
          else LeanSVM.Math.mulDiv64 rawB oi r >>= k) s = .ok b t := by
  unfold wdOiRed
  have c1 : (oi == 0 || r == 0) = true ↔ oi = 0 ∨ r = 0 := by simp
  have c2 : (rawB == r) = true ↔ rawB = r := beq_iff_eq
  by_cases h1 : oi = 0 ∨ r = 0
  · rw [ite_eq_left h1]
    exact ⟨s, MemStackOr.refl _ _, StackStep.refl _ _, Nat.zero_le _, fun _ _ _ h => by
      rw [ite_eq_left (c1.mpr h1)]
      exact bind_step rfl h⟩
  rw [ite_eq_right h1]
  by_cases h2 : rawB = r
  · rw [ite_eq_left h2]
    exact ⟨s, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _, fun _ _ _ h => by
      rw [ite_eq_right (mt c1.mp h1), ite_eq_left (c2.mpr h2)]
      exact bind_step rfl h⟩
  rw [ite_eq_right h2]
  have hq : rawB.toNat * oi.toNat / r.toNat ≤ oi.toNat := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hr)
  have := oi.toNat_lt
  obtain ⟨q, sA, hrun, hqv, -, hst, hstk, -⟩ := MathSpecs.mulDiv64_succeeds_full rawB oi r s
    (fun e => h1 (Or.inr e)) (show rawB.toNat * oi.toNat / r.toNat < 2 ^ 64 by omega) hSp
  obtain rfl : q = UInt64.ofNat _ := (UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat hqv)
  refine ⟨sA, memStackOr_false_of_stack hstk, hst, ?_, fun _ _ _ h => ?_⟩
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hq
  · rw [ite_eq_right (mt c1.mp h1), ite_eq_right (mt c2.mp h2)]
    exact bind_step hrun h

open Core.Kernels.Specs in
/-- Wind-down `closeSingleLegSide` on one side, given that side's `Ctx`-preserving setters. -/
private theorem close_gen {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} {oiOff rawOff adlOff oi r : UInt64} {uOi uRaw uAdl : Market → UInt64 → Market}
    (c : Ctx s0 s d m p lp D M H L) (rawB : UInt64) (rOi : s.readU64 (m + oiOff) = oi)
    (rRaw : s.readU64 (m + rawOff) = r)
    (sOi : ∀ {s0 s D M H L}, Ctx s0 s d m p lp D M H L → ∀ v, ∃ s', storeU64 m oiOff v s = .ok () s' ∧
      s'.stackSp = s.stackSp ∧ Ctx s0 s' d m p lp D (uOi M v) H L)
    (sRaw : ∀ {s0 s D M H L}, Ctx s0 s d m p lp D M H L → ∀ v, ∃ s', storeU64 m rawOff v s = .ok () s' ∧
      s'.stackSp = s.stackSp ∧ Ctx s0 s' d m p lp D (uRaw M v) H L)
    (sAdl : ∀ {s0 s D M H L}, Ctx s0 s d m p lp D M H L → ∀ v, ∃ s', storeU64 m adlOff v s = .ok () s' ∧
      s'.stackSp = s.stackSp ∧ Ctx s0 s' d m p lp D (uAdl M v) H L)
    (hSp : MathSpecs.StackRoom s 16) (hr : rawB.toNat ≤ r.toNat) :
    ∃ s', Core.Kernels.closeSingleLegSide m oiOff rawOff adlOff rawB true s = .ok () s' ∧
      Ctx s0 s' d m p lp D (uAdl (uRaw (uOi M (oi - wdOiRed oi r rawB)) (r - rawB))
        (wdAdl (oi - wdOiRed oi r rawB) (r - rawB))) H L := by
  obtain ⟨sA, frA, stA, hle, hA⟩ := oiRed_run oi r rawB (hSp.mono (by omega)) hr
  obtain ⟨s1, h1, sp1, c1⟩ := sOi (c.stackOnly f frA) (oi - wdOiRed oi r rawB)
  obtain ⟨s2, h2, sp2, c2⟩ := sRaw c1 (r - rawB)
  have hSp2 : MathSpecs.StackRoom s2 8 := by
    have := StackStep.room_after (need := 8) (k := 8) hSp stA
    unfold MathSpecs.StackRoom at this ⊢
    rwa [sp2, sp1]
  obtain ⟨sB, hB, frB⟩ := deriveAdl_run (oi - wdOiRed oi r rawB) (r - rawB) hSp2
  obtain ⟨s3, h3, -, c3⟩ := sAdl (c2.stackOnly f frB) _
  refine ⟨s3, ?_, c3⟩
  unfold Core.Kernels.closeSingleLegSide
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rOi.symm, rfl⟩) (bind_step ((loadU64_ok_iff ..).mpr ⟨rRaw.symm, rfl⟩) ?_)
  rw [ite_eq_right (by decide)]
  exact bind_step (checkedSub64_succeeds _ _ _ s hr) (hA _ (bind_step (checkedSub64_succeeds _ _ _ sA hle)
    (bind_step h1 (bind_step h2 (bind_step hB h3)))))

/-- Market record after a wind-down `closeSingleLegSide` of `rawB` on `side`. -/
def closeWdM (M : Market) (side : UInt8) (rawB : UInt64) : Market :=
  if side = SIDE_LONG then
    { M with oiLong := M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB,
             rawBasisLong := M.rawBasisLong - rawB,
             adlLong := wdAdl (M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB)
               (M.rawBasisLong - rawB) }
  else
    { M with oiShort := M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB,
             rawBasisShort := M.rawBasisShort - rawB,
             adlShort := wdAdl (M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB)
               (M.rawBasisShort - rawB) }

private theorem close_wd_run {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64)
    (hSp : MathSpecs.StackRoom s 16)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true) s
        = .ok () s' ∧ StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  unfold closeWdM
  by_cases hl : side = SIDE_LONG
  · rw [ite_eq_left (beq_iff_eq.mpr hl), ite_eq_left hl]
    rw [ite_eq_left hl] at hr
    obtain ⟨s', h, c'⟩ := close_gen f c rawB (congrArg Market.oiLong c.rm) (congrArg Market.rawBasisLong c.rm)
      (ctx_set_Market_oiLong f) (ctx_set_Market_rawBasisLong f) (ctx_set_Market_adlLong f) hSp hr
    exact ⟨s', h, Percolator.Verify.TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp h, c'⟩
  · rw [ite_eq_right (fun e => hl (beq_iff_eq.mp e)), ite_eq_right hl]
    rw [ite_eq_right hl] at hr
    obtain ⟨s', h, c'⟩ := close_gen f c rawB (congrArg Market.oiShort c.rm) (congrArg Market.rawBasisShort c.rm)
      (ctx_set_Market_oiShort f) (ctx_set_Market_rawBasisShort f) (ctx_set_Market_adlShort f) hSp hr
    exact ⟨s', h, Percolator.Verify.TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp h, c'⟩

end WdClose

section Settle

private theorem realizeWinner_winddown (d m p : Ptr) (pp : UInt64) (s : SvmState) {M : Market}
    (hM : Market.read s m = M) (hSt : M.status = STATUS_WINDDOWN) :
    Core.Kernels.realizeWinnerPnl d m p pp s = .ok pp s := by
  have hst : (s.readU8 (m + Market.statusOff) != STATUS_ACTIVE) = true := by
    rw [show s.readU8 (m + Market.statusOff) = _ from (congrArg Market.status hM).trans hSt]
    decide
  unfold Core.Kernels.realizeWinnerPnl
  by_cases hp : pp = 0
  · subst hp
    rfl
  have hp' : ¬ (pp == 0) = true := by simpa using hp
  svm_fwd

/-- Portfolio header after `syncLegMargins` refreshes leg `L` to margins `nM`/`nI`. -/
@[reducible] private def syncH (H : PortfolioHeader) (L : Leg) (nM nI : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }

/-- Leg after `syncLegMargins` refreshes it to margins `nM`/`nI` at `curSlot`. -/
@[reducible] private def syncL (L : Leg) (los : UInt64) (H : PortfolioHeader) (curSlot nM nI : UInt64) : Leg :=
  { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
           postOracle := (if (los == curSlot) = true then 1 else 0)
           lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }

open Core.Kernels Core.Kernels.Specs in
/-- The settle tail `finK` (stamp `entryK`, wind-down winner realization, store `posPnl`, margin sync). -/
private theorem finK_win {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot kS pp : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40) (hSt : M.status = STATUS_WINDDOWN)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64), finK d m p i curSlot kS pp 0 s = .ok 0 s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (legPtrAt p i) D M (syncH H L nM nI)
        (syncL { { L with entryK := kS } with posPnl := pp } M.lastOracleSlot H curSlot nM nI) ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK f c kS
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 pp
  have room : MathSpecs.StackRoom s2 40 := by
    unfold MathSpecs.StackRoom at hSp ⊢
    rwa [sp2, sp1]
  obtain ⟨_, s', hrun, -⟩ := sync_act pf hi curSlot c2 room hs hr hF
  obtain ⟨nM, nI, a1, a2, cs, hLF, _⟩ := syncLegMargins_spec pf hi curSlot s2 s' c2.rd c2.rm c2.rh c2.rl room hrun
  exact ⟨s', nM, nI, bind_step h1 (bind_step (realizeWinner_winddown d m p pp s1 c1.rm hSt)
    (bind_step h2 (bind_step hrun rfl))), a1, a2, c2.trans cs, hLF⟩

private theorem mulDiv64Sat_ok (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hSp : MathSpecs.StackRoom s 8) :
    ∃ q s', Core.Kernels.mulDiv64Sat a b d s = .ok q s' := by
  unfold Core.Kernels.mulDiv64Sat
  by_cases hc : Core.Kernels.mulHi64 a b ≥ d
  · exact ⟨_, s, (congrFun (ite_eq_left hc) s).trans rfl⟩
  obtain ⟨q, s', h, -⟩ := MathSpecs.mulDiv64_succeeds_full a b d s hd
    (Core.Kernels.Specs.mulHi_lt (by simpa using hc)) hSp
  exact ⟨q, s', (congrFun (ite_eq_right hc) s).trans h⟩

/-- The side's `kSide` seen by a leg. -/
def kSideOf (L : Leg) (M : Market) : UInt64 := if L.side = SIDE_LONG then M.kLong else M.kShort

/-- Raw (saturating) gain `⌊rawBasis · (kSide - entryK) / (POS_SCALE·K_SCALE)⌋` of a winning leg. -/
def winRawGain (L : Leg) (M : Market) : UInt64 :=
  UInt64.ofNat (min (2 ^ 64 - 1) (L.rawBasis.toNat * (kSideOf L M - L.entryK).toNat /
    (POS_SCALE * K_SCALE).toNat))

/-- Saturated gain credited to `posPnl` and `totalPosPnl` (`0` when `entryK = kSide`). -/
def winGain (L : Leg) (M : Market) : UInt64 :=
  if kSideOf L M > L.entryK then Core.Kernels.satAddGain (winRawGain L M) L.posPnl M.totalPosPnl else 0

open Core.Kernels.Specs in
private theorem SyncFits.totPnl {L : Leg} {M : Market} {H : PortfolioHeader} (h : SyncFits L M H) (v : UInt64) :
    SyncFits L { M with totalPosPnl := v } H := h

open Core.Kernels.Specs in
private theorem newMarginNat_totPnl (L : Leg) (M : Market) (v bps : UInt64) :
    newMarginNat L { M with totalPosPnl := v } bps = newMarginNat L M bps := rfl

open Core.Kernels Core.Kernels.Specs in
/-- `settleAndRefreshLeg` (wind-down) on a non-losing open leg credits `winGain`, then refreshes its margins. -/
private theorem settle_win {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 48) (hSt : M.status = STATUS_WINDDOWN)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hk : L.entryK ≤ kSideOf L M) (hF : SyncFits L M H) :
    ∃ (b : UInt64) (s' : SvmState), settleAndRefreshLeg d m p i curSlot true s = .ok b s' ∧ b = 0 ∧
      ∃ nM nI : UInt64, nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl + winGain L M } (syncH H L nM nI)
        (syncL { { L with entryK := kSideOf L M } with posPnl := L.posPnl + winGain L M } M.lastOracleSlot H curSlot
          nM nI) ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  unfold settleAndRefreshLeg
  refine bind_totQ _ ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩)
    (bind_totQ _ ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩)
      (bind_totQ _ ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl c.rl.symm, rfl⟩) ?_))
  rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr)]
  refine bind_totQ (kSideOf L M) (load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
    (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) ?_
  refine bind_totQ _ ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK c.rl.symm, rfl⟩) ?_
  by_cases hg : kSideOf L M > L.entryK
  · rw [ite_eq_left hg]
    obtain ⟨rg, sA, hrg⟩ := mulDiv64Sat_ok L.rawBasis (kSideOf L M - L.entryK) (POS_SCALE * K_SCALE) s
      (by decide) (hSp.mono (by omega))
    obtain ⟨hrgv, hrgS⟩ := mulDiv64Sat_spec (by decide) (hSp.mono (by omega)) hrg
    have cA := c.stackOnly f hrgS.2.1
    obtain ⟨pn, sB, hcs⟩ : ∃ r t, creditSatGain m L.posPnl rg sA = .ok r t := ⟨_, _, rfl⟩
    obtain ⟨rfl, spB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ cA.rd cA.rm cA.rh cA.rl hcs
    have hwin : winGain L M = satAddGain rg L.posPnl M.totalPosPnl := by
      rw [winGain, ite_eq_left hg, winRawGain, ← hrgv, UInt64.ofNat_toNat]
    rw [hwin]
    refine bind_totQ rg hrg (bind_totQ _ hcs ?_)
    have hSpB : MathSpecs.StackRoom sB 40 := by
      have := StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) hrgS.1
      unfold MathSpecs.StackRoom at this ⊢
      rwa [spB]
    obtain ⟨s', nM, nI, hfin, a1, a2, cs, hLF⟩ := finK_win pf hi curSlot (kSideOf L M) _ (cA.trans cB) hSpB hSt
      hs hr (hF.totPnl _)
    exact ⟨0, s', hfin, rfl, nM, nI, a1.trans (newMarginNat_totPnl ..), a2.trans (newMarginNat_totPnl ..), cs, hLF⟩
  · rw [ite_eq_right hg, ite_eq_right (fun h => absurd (UInt64.le_iff_toNat_le.mp hk)
      (Nat.not_le.mpr (UInt64.lt_iff_toNat_lt.mp h)))]
    obtain ⟨s', nM, nI, hfin, a1, a2, cs, hLF⟩ := finK_win pf hi curSlot (kSideOf L M) L.posPnl c
      (hSp.mono (by omega)) hSt hs hr hF
    have hw0 : winGain L M = 0 := by rw [winGain, ite_eq_right hg]
    rw [hw0, UInt64.add_zero, UInt64.add_zero]
    exact ⟨0, s', hfin, rfl, nM, nI, a1, a2, cs, hLF⟩

end Settle

section Op13Gen

/-- The leg record after `ClearDeadLeg` flattens it and the flat margin sync runs (`lk` = its `lockedMm`). -/
def flatLeg (L : Leg) (curSlot : UInt64) (M : Market) (lk : UInt64) : Leg :=
  { { { L with side := SIDE_FLAT } with rawBasis := 0 } with
    cachedMm := 0, cachedIm := 0, lastRefreshSlot := curSlot, bankruptMark := 0
    postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
    lockedMm := lk }

private theorem closeWdM_minMm (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeWdM M side rawB).minMm = M.minMm := (apply_ite Market.minMm _ _ _).trans (ite_self _)

private theorem closeWdM_lastOracleSlot (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeWdM M side rawB).lastOracleSlot = M.lastOracleSlot :=
  (apply_ite Market.lastOracleSlot _ _ _).trans (ite_self _)

private theorem closeWdM_activeLegs (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeWdM M side rawB).activeLegs = M.activeLegs := (apply_ite Market.activeLegs _ _ _).trans (ite_self _)

private theorem newMarginNat_ge_minMm (L : Leg) (M : Market) (bps : UInt64) (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) : M.minMm.toNat ≤ newMarginNat L M bps := by
  unfold newMarginNat
  dsimp only
  generalize marginAdlFloorNat _ _ _ _ _ _ = X
  split
  · exact Nat.le_refl _
  · rename_i h
    exact Nat.not_lt.mp fun h' => h ⟨⟨hs, hr⟩, h'⟩

open Core.Kernels.Specs in
/-- The header after the settle refresh (`nM`/`nI`) and the flat refresh (`0`/`0`) of the same leg. -/
private theorem hdr_final' (H : PortfolioHeader) (L : Leg) (los slot nM nI : UInt64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + nM.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + nI.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (hLF1 : LockFacts L.lockedMm nM H.capital H.totalLockedMm)
    (hLF2 : LockFacts (syncL L los H slot nM nI).lockedMm 0 (syncH H L nM nI).capital
      (syncH H L nM nI).totalLockedMm) :
    syncH (syncH H L nM nI) (syncL L los H slot nM nI) 0 0 =
    { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
             totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
             capital := H.capital + L.lockedMm
             totalLockedMm := H.totalLockedMm - L.lockedMm } := by
  unfold LockFacts at hLF1 hLF2
  unfold syncH syncL at hLF2 ⊢
  dsimp only at hLF2 ⊢
  generalize lockRebal L.lockedMm nM H.capital H.totalLockedMm = R at hLF1 hLF2 ⊢
  obtain ⟨f1, f2⟩ := hLF1
  obtain ⟨g1, g2⟩ := hLF2
  simp only [lockRebal_zero_fst, UInt64.toNat_zero] at g2
  have := u64_add_toNat_noWrap (a := H.capital) (b := L.lockedMm) (by omega)
  have := u64_sub_toNat (x := H.totalLockedMm) (y := L.lockedMm) (by omega)
  have eCap : (lockRebal R.1 0 R.2.1 R.2.2).2.1 = H.capital + L.lockedMm := UInt64.toNat_inj.mp (by omega)
  have eTlm : (lockRebal R.1 0 R.2.1 R.2.2).2.2 = H.totalLockedMm - L.lockedMm := UInt64.toNat_inj.mp (by omega)
  simp only [tot_back _ nM (by omega), tot_back _ nI (by omega), UInt64.add_zero, eCap, eTlm]

end Op13Gen

section Op13Chain

open Core.Kernels.Specs in
theorem op13_clearDeadLeg_winddown_nonzero_oi
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (_stale : (Market.readBytes m.data).lastOracleSlot.toNat +
      (Market.readBytes m.data).maxStaleness.toNat < c.slot.toNat)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (_liveOi : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      0 < (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
        else (Market.readBytes m.data).oiShort).toNat)
    (notLosing : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK ≤ kSideOf l (Market.readBytes m.data))
    (rawFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
        else (Market.readBytes m.data).rawBasisShort).toNat)
    (legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat)
    (marginFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let M := Market.readBytes m.data
      let h := PortfolioHeader.readBytes f.data
      (effNat l M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat l M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat l M) M.markPrice.toNat M.mmBps.toNat +
        adlDustNat (effNat l M) (if l.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
          (if l.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
      marginReqNat (effNat l M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat l M) M.markPrice.toNat M.imBps.toNat +
        adlDustNat (effNat l M) (if l.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
          (if l.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        newMarginNat l M M.mmBps < 2 ^ 64 ∧
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        newMarginNat l M M.imBps < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64) :
    ∃ t,
      Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] clearDeadIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] clearDeadIx pid) =
        .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data =
          { closeWdM { Market.readBytes m.data with
              totalPosPnl := (Market.readBytes m.data).totalPosPnl + winGain l (Market.readBytes m.data) }
              l.side l.rawBasis with
            activeLegs := (Market.readBytes m.data).activeLegs - 1 } ∧
        PortfolioHeader.readBytes f'.data =
          { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
                   totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
                   capital := h.capital + l.lockedMm
                   totalLockedMm := h.totalLockedMm - l.lockedMm } ∧
        (l.posPnl + winGain l (Market.readBytes m.data) = 0 →
          portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
        (l.posPnl + winGain l (Market.readBytes m.data) ≠ 0 →
          portfolioLayout.readSlotBytes f'.data idx.toNat =
            flatLeg { { l with entryK := kSideOf l (Market.readBytes m.data) } with
              posPnl := l.posPnl + winGain l (Market.readBytes m.data) } c.slot
              (Market.readBytes m.data) 0) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨pf, ck, hMk, hPf, rd, epi⟩ := bnd_facts (pid := pid) bounds distinct hd hm hf owner size magic linked
    idxLt first ⟨target.1, target.2.1, target.2.2.1⟩
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample (bnd pid bounds distinct)
  obtain ⟨-, rM0, -, -, -, -⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨dex, market, port, leg, find, link⟩ := rd clk clockFrame
  have c0 := (⟨dex, market, port, leg idx idxLt, MemStackOr.refl _ _⟩ : Ctx clk clk _ _ _
    (Core.Kernels.legPtrAt _ idx) _ _ _ _)
  have room : MathSpecs.StackRoom clk 112 := by
    unfold MathSpecs.StackRoom
    rw [hspv]
    decide
  have f0 := pf.leg idxLt
  generalize hL0 : portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  generalize hM0 : Market.readBytes m.data = M0 at *
  generalize hH0 : PortfolioHeader.readBytes f.data = H0 at *
  generalize hD0 : Dex.readBytes d.data = D0 at *
  obtain ⟨hE1, hQm, hDm, hQi, hDi, hMmN, hImN⟩ := marginFits
  obtain ⟨_, sa, hsettle, rfl, nM, nI, a1, a2, cs, lf1⟩ := settle_win pf idxLt c.slot c0 (room.mono (by omega))
    winddown target.2.2.2.1 target.2.2.2.2 notLosing ⟨hE1, hQm, hDm, hQi, hDi, hMmN, hImN, lockFits, capFits⟩
  have hSpA := StackStep.room_after (need := 56) (k := 8 + (8 + 40)) room
    (Percolator.Verify.TypedLiqMode1.settle_keeps pf idxLt c.slot true (room.mono (by omega)) hsettle).2
  have c1 : Ctx sa sa _ _ _ (Core.Kernels.legPtrAt _ idx) _ _ _ _ := ⟨cs.rd, cs.rm, cs.rh, cs.rl, MemStackOr.refl _ _⟩
  have hmin1 := newMarginNat_ge_minMm L0 M0 M0.mmBps target.2.2.2.1 target.2.2.2.2
  have hmin2 := newMarginNat_ge_minMm L0 M0 M0.imBps target.2.2.2.1 target.2.2.2.2
  have hb1 := tot_back (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) nM (by omega)
  have hb2 := tot_back (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) nI (by omega)
  have lf := lf1
  obtain ⟨lf1a, lf1b⟩ := lf
  obtain ⟨s1, h1, sp1, c2⟩ := close_wd_run f0 c1 L0.side L0.rawBasis (hSpA.mono (by omega)) rawFits
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_side f0 c2 SIDE_FLAT
  obtain ⟨s3, h3, sp3, c2⟩ := ctx_set_Leg_rawBasis f0 c2 0
  obtain ⟨r4, s4, h4, sp4, c2⟩ := ctx_sub_Market_activeLegs f0 c2 1 (by
    rw [closeWdM_activeLegs]
    exact legsLeft)
  have hSp5 : MathSpecs.StackRoom s4 40 := by
    have := StackStep.room_after (need := 40) (k := 16) hSpA sp1
    unfold MathSpecs.StackRoom at this ⊢
    rwa [sp4, sp3, sp2]
  obtain ⟨s5, nM', nI', hrun5, -, -, -, hflat, cs5, hLF2⟩ := sync_run pf idxLt c.slot c2 hSp5 (Or.inl rfl) (by
      simp only [closeWdM_minMm, hb1]
      omega) (by
      simp only [closeWdM_minMm, hb2]
      omega) (by
      dsimp only
      omega) (by
      dsimp only
      omega)
  obtain ⟨rfl, rfl⟩ := hflat rfl
  obtain ⟨s6, h6⟩ := op17_freeLeg_total _ idx s5
  obtain ⟨w7, z7, nz7, -, hh7, dd7, mm7⟩ := freeLegIfEmpty_spec pf idx idxLt _ s6 h6
  have full7 : MemStackOr s5 s6 (Op17Wall ((bnd pid bounds distinct).dataPtr 0) ((bnd pid bounds distinct).dataPtr 1)
      ((bnd pid bounds distinct).dataPtr 2) (Core.Kernels.legPtrAt ((bnd pid bounds distinct).dataPtr 2) idx)) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) w7
  have hrun : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (bnd pid bounds distinct).sPre = .ok () s6 := by
    unfold Core.TradeAndLiqOps.handleClearDeadLeg
    refine bind_step (dexMarketPortfolio_unpack _ rfl rfl rfl) ?_
    refine bind_step ck (bind_step hMk (bind_step hPf ?_))
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status rM0.symm, rfl⟩) ?_
    refine bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr winddown)))) (bind_step clock ?_)
    refine bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId market.symm, rfl⟩)
      (bind_step find (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step link (bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c0.rl.symm, rfl⟩)
      (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c0.rl.symm, rfl⟩)
        (bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr target.2.2.2.1,
          decide_eq_true (UInt64.lt_iff_toNat_lt.mpr target.2.2.2.2)⟩)) ?_)))
    refine bind_step hsettle ?_
    rw [ite_eq_right (show ¬ ((0 : UInt64) > 0) by decide), beq_iff_eq.mpr winddown]
    by_cases hb : (L0.side == SIDE_LONG) = true
    · rw [ite_eq_left hb] at h1 ⊢
      exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step hrun5 h6))))
    · rw [ite_eq_right hb] at h1 ⊢
      exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step hrun5 h6))))
  refine ⟨s6, hrun, (route_serialized bounds (by decide)).trans hrun, ?_⟩
  obtain ⟨⟨d', m', f', hd', hm', hf', o1, o2, o3, z1, z2, z3, eD, eM, eH, eL, eO⟩, keys⟩ :=
    epi clk s6 clockFrame (((op17_wall_of_ctx f0 cs).trans_same (op17_wall_of_ctx f0 cs5)).trans_same full7)
  refine ⟨⟨d', m', f', hd', hm', hf', o1, o2, o3, z1, z2, z3, eD.trans (dd7.trans cs5.rd), ?_, ?_, fun hp => ?_,
    fun hp => ?_, eO⟩, keys⟩
  · rw [eM, mm7, cs5.rm, closeWdM_activeLegs]
  · rw [eH, hh7, cs5.rh]
    exact hdr_final' H0 L0 M0.lastOracleSlot c.slot nM nI (by omega) (by omega) lockFits capFits lf1 hLF2
  · rw [eL, z7 (cs5.rl ▸ ⟨target.1, rfl, rfl, hp, lockRebal_zero_fst _ _ _⟩)]
  · rw [eL, nz7 (fun h => hp (by
      rw [cs5.rl] at h
      exact h.2.2.2.1)), cs5.rl, lockRebal_zero_fst]
    simp only [flatLeg, closeWdM_lastOracleSlot]

end Op13Chain

section TxAlloc

/-- `m` leaves `txDataAllocated` unchanged whenever it succeeds. -/
private def TxA {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r s', m s = .ok r s' → s'.txDataAllocated = s.txDataAllocated

private theorem TxA.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (h : TxA m) (k : ∀ a, TxA (f a)) :
    TxA (m >>= f) := fun _ _ _ e =>
  let ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp e
  (k _ _ _ _ h2).trans (h _ _ _ h1)

private theorem TxA.ite {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α} (ha : TxA a) (hb : TxA b) :
    TxA (if c then a else b) := by
  split
  · exact ha
  · exact hb

private theorem TxA.pure {α : Type} (a : α) : TxA (pure a : SolanaM α) := fun _ _ _ e => by
  rw [((pure_ok_iff ..).mp e).2]

private theorem TxA.require (c : Bool) (err : UInt64) : TxA (SolanaM.require c err) := fun _ _ _ e => by
  rw [((require_ok_iff ..).mp e).2]

private theorem TxA.add (a b : UInt64) : TxA (checkedAdd64 a b) := fun _ _ _ e => by
  rw [((checkedAdd64_ok_iff ..).mp e).2.2.2]

private theorem TxA.mulDiv64 (a b d : UInt64) : TxA (LeanSVM.Math.mulDiv64 a b d) := fun _ _ _ e => by
  rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ e with rfl | rfl <;> rfl

private theorem TxA.mulDiv64Ceil (a b d : UInt64) : TxA (LeanSVM.Math.mulDiv64Ceil a b d) := by
  rw [LeanSVM.Math.mulDiv64Ceil_eq_ref]
  unfold LeanSVM.Math.mulDiv64CeilRef
  repeat' first
    | exact TxA.pure _ | exact TxA.require _ _ | exact TxA.add _ _ | exact TxA.mulDiv64 _ _ _
    | apply TxA.bind | apply TxA.ite | intro

private theorem TxA.eff (rawB oi raw : UInt64) : TxA (Core.Kernels.effQtyCeil rawB oi raw) := by
  unfold Core.Kernels.effQtyCeil
  repeat' first
    | exact TxA.pure _ | exact TxA.require _ _ | exact TxA.add _ _ | exact TxA.mulDiv64 _ _ _ | exact TxA.mulDiv64Ceil _ _ _
    | apply TxA.bind | apply TxA.ite | intro

private theorem TxA.cmaf (eff oi raw mark bps floor : UInt64) :
    TxA (Core.Kernels.computeMarginWithAdlFloor eff oi raw mark bps floor) := by
  unfold Core.Kernels.computeMarginWithAdlFloor Core.Kernels.computeMarginReq
  repeat' first
    | exact TxA.pure _ | exact TxA.require _ _ | exact TxA.add _ _ | exact TxA.mulDiv64 _ _ _ | exact TxA.mulDiv64Ceil _ _ _
    | apply TxA.bind | apply TxA.ite | intro

end TxAlloc

section Op7Fresh

open Core.Kernels.Specs in
/-- The exact margin of an open leg dominates its rounded requirement plus ADL dust, so a `u64`-sized cached
margin (`cachedIm`) bounds both intermediate sums of its `computeMarginWithAdlFloor` recomputation. -/
theorem marginReq_dust_le_newMargin (L : Leg) (M : Market) (bps : UInt64) :
    marginReqNat (effNat L M) M.markPrice.toNat bps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat ≤ newMarginNat L M bps := by
  by_cases he : effNat L M = 0
  · simp [he, marginReqNat, adlDustNat]
  · unfold newMarginNat marginAdlFloorNat
    simp only [he, ↓reduceIte]
    repeat' split
    all_goals omega

open Core.Kernels.Specs in
theorem vlfam_total (pflData lp mkt progId curSlot : UInt64) {s : SvmState} {L : Leg} {M : Market}
    (hvL : SpanValid lp Leg.size)
    (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (hOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hMagic : M.magic = MAGIC_MARKET) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hbk : L.bankruptMark = 0) (hK : L.entryK = kSideOf L M) (hStale : M.lastOracleSlot ≠ curSlot)
    (hCm : L.cachedMm.toNat = newMarginNat L M M.mmBps) (hCi : L.cachedIm.toNat = newMarginNat L M M.imBps)
    (hSp : MathSpecs.StackRoom s 40)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot true s = .ok () s' ∧
      StepOK s s' 40 ∧ s'.txDataAllocated = s.txDataAllocated := by
  have hn : ¬ (L.side = SIDE_FLAT ∨ L.rawBasis = 0) := fun h => h.elim hs (fun e => by simp [e] at hr)
  obtain ⟨eff, sA, hEffRun⟩ := effQtyCeil_ok L.rawBasis _ _ (hSp.mono (by omega))
  obtain ⟨hEffV, hEffStep⟩ := effQtyCeil_spec (hSp.mono (by omega)) hEffRun
  have hEffN : eff.toNat = effNat L M := by
    rw [hEffV, effNat, ite_eq_right hn]
  have hSpA := StackStep.room_after (need := 16) (k := 8) (hSp.mono (by omega)) hEffStep.1
  obtain ⟨n0, sB, hCmRun⟩ := cmaf_ok eff _ _ M.markPrice M.mmBps M.minMm hSpA (hEffN ▸ hE1) (hEffN ▸ hQm)
    (hEffN ▸ hDm)
  obtain ⟨hq0, hCmStep⟩ := computeMarginWithAdlFloor_spec hSpA hCmRun
  have hSpB := StackStep.room_after (need := 16) (k := 24) hSp (StepOK.trans hEffStep hCmStep).1
  have hDi := marginReq_dust_le_newMargin L M M.imBps
  have hCiLt := L.cachedIm.toNat_lt
  have hQi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 := by omega
  have hDi' : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat + adlDustNat (effNat L M)
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 := by omega
  obtain ⟨i0, sC, hCiRun⟩ := cmaf_ok eff _ _ M.markPrice M.imBps M.minMm hSpB (hEffN ▸ hE1) (hEffN ▸ hQi)
    (hEffN ▸ hDi')
  obtain ⟨hq1, hCiStep⟩ := computeMarginWithAdlFloor_spec hSpB hCiRun
  refine ⟨sC, ?_, ((StepOK.trans hEffStep hCmStep).trans hCiStep).mono (by omega),
    (TxA.cmaf _ _ _ _ _ _ _ _ _ hCiRun).trans ((TxA.cmaf _ _ _ _ _ _ _ _ _ hCmRun).trans
      (TxA.eff _ _ _ _ _ _ hEffRun))⟩
  have hnMv := newMargin_toNat (bps := M.mmBps) hEffN hq0 rfl
  have hnIv := newMargin_toNat (bps := M.imBps) hEffN hq1 rfl
  simp only [bne_iff_ne.mpr hs, Bool.true_and] at hnMv hnIv
  have hLB : Leg.read sB lp = L := by
    rw [Leg.read_eq_of_memStackOr hvL (MemStackOr.trans_same hEffStep.2.1 hCmStep.2.1) (fun _ _ h => h), hL]
  have hLC : Leg.read sC lp = L := by
    rw [Leg.read_eq_of_memStackOr hvL hCiStep.2.1 (fun _ _ h => h), hLB]
  subst hL hM
  unfold Core.Kernels.verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩) (bind_step ((rawLoadU64_ok_iff ..).mpr ⟨rfl, rfl⟩)
    (bind_step (guard (beq_iff_eq.mpr hLen)) ?_))
  refine bind_step ((Market.get_magic_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step (guard (beq_iff_eq.mpr hMagic))
    (bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_))
  refine bind_step (load_sideSel s _ _ Market.kLongOff Market.kShortOff _ _ rfl rfl)
    (bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((Leg.get_bankruptMark_ok_iff ..).mpr
      ⟨rfl, rfl⟩) ?_))
  rw [ite_eq_left (by simp)]
  refine bind_step (guard (beq_iff_eq.mpr hbk)) (bind_step (guard (beq_iff_eq.mpr hK)) ?_)
  refine bind_step ((Market.get_lastOracleSlot_ok_iff ..).mpr ⟨rfl, rfl⟩)
    (bind_step ((Leg.get_postOracle_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)
  refine bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inl (bne_iff_ne.mpr hStale))))
    (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)
  refine bind_step (load_sideSel s _ _ Market.oiLongOff Market.oiShortOff _ _ rfl rfl)
    (bind_step (load_sideSel s _ _ Market.rawBasisLongOff Market.rawBasisShortOff _ _ rfl rfl) ?_)
  refine bind_step ((Market.get_markPrice_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((Market.get_mmBps_ok_iff ..).mpr
    ⟨rfl, rfl⟩) (bind_step ((Market.get_minMm_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_))
  refine bind_step ((Market.get_imBps_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step hEffRun (bind_step hCmRun ?_))
  refine bind_step ((Leg.get_cachedMm_ok_iff ..).mpr ⟨by rw [hLB], rfl⟩)
    (bind_step (guard (beq_iff_eq.mpr (UInt64.toNat_inj.mp (hCm.trans hnMv.symm)))) ?_)
  rw [ite_eq_left rfl]
  exact bind_step hCiRun (bind_step ((Leg.get_cachedIm_ok_iff ..).mpr ⟨by rw [hLC], rfl⟩)
    (guard (beq_iff_eq.mpr (UInt64.toNat_inj.mp (hCi.trans hnIv.symm)))))

/-- `verifyLegMktFresh` through a one-market trail reduces to the market's own freshness check. -/
private theorem vlmf_run {pflData lp fc curSlot P T : UInt64} {s sV : SvmState}
    (c0 : s.readU64 (fc + 0) = P) (c16 : s.readU64 (fc + 16) = 0)
    (c24 : s.readU64 (fc + 24) = T) (c32 : s.readU64 (fc + 32) = 1) (hTne : T ≠ 0)
    (hND : s.mem T = ABI.nonDupMarker) (hKey : readPubkey s (AccountView.keyPtr T) = readPubkey s (lp + Leg.marketOff))
    (hv : Core.Kernels.verifyLegFreshAgainstMkt pflData lp T P curSlot true s = .ok () sV) :
    Core.Kernels.verifyLegMktFresh pflData lp fc curSlot true s = .ok () sV := by
  change s.readU64 (fc + Core.Kernels.FreshCtx.progIdOff) = P at c0
  change s.readU64 (fc + Core.Kernels.FreshCtx.nArrOff) = 0 at c16
  change s.readU64 (fc + Core.Kernels.FreshCtx.trailStartOff) = T at c24
  change s.readU64 (fc + Core.Kernels.FreshCtx.trailCntOff) = 1 at c32
  unfold Core.Kernels.verifyLegMktFresh Core.Kernels.FreshCtx.get_progId Core.Kernels.FreshCtx.get_mktArr
    Core.Kernels.FreshCtx.get_nArr Core.Kernels.FreshCtx.get_trailStart Core.Kernels.FreshCtx.get_trailCnt
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩)
    (bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩)
      (bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_))))
  rw [c0, c16, c24, c32, ite_eq_right (show ¬ ((0 : UInt64) > 0) by decide)]
  refine bind_step (a := (0 : UInt64)) rfl ?_
  dsimp only
  rw [ite_eq_right (show ¬ ((0 : UInt64) != 0) = true by decide), ite_eq_left (show (1 : UInt64) > 0 by decide)]
  exact bind_step (findMktInTrailLoop_first T _ s hND hKey) (bind_step (guard (bne_iff_ne.mpr hTne)) hv)

open Core.Kernels Core.Kernels.Specs in
/-- The Op 7 freshness loop over a portfolio whose only open leg (slot `jA`) passes its stale-oracle check. -/
private theorem freshLoop_open (p fc slot jA : UInt64) (hjA : jA.toNat < 8) (s0 : SvmState)
    (hSpan : ∀ j : UInt64, j.toNat < 8 → SpanValid (legPtrAt p j) Leg.size)
    (hSkip : ∀ j : UInt64, j.toNat < 8 → j ≠ jA →
      (Leg.read s0 (legPtrAt p j)).active = 0 ∨ (Leg.read s0 (legPtrAt p j)).side = SIDE_FLAT)
    (hAct : (Leg.read s0 (legPtrAt p jA)).active ≠ 0) (hSide : (Leg.read s0 (legPtrAt p jA)).side ≠ SIDE_FLAT)
    (hRef : (Leg.read s0 (legPtrAt p jA)).lastRefreshSlot = slot)
    (hBk : (Leg.read s0 (legPtrAt p jA)).bankruptMark = 0)
    (hLock : (Leg.read s0 (legPtrAt p jA)).cachedMm ≤ (Leg.read s0 (legPtrAt p jA)).lockedMm)
    (hFc : fc ≠ 0) {sV : SvmState} (hV : verifyLegMktFresh p (legPtrAt p jA) fc slot true s0 = .ok () sV)
    (hVS : MemStackOr s0 sV (fun _ => False)) (hVtx : sV.txDataAllocated = s0.txDataAllocated) :
    ∃ sF, checkAllLegsFreshLoop p fc slot 0 true s0 = .ok () sF ∧ sF.txDataAllocated = s0.txDataAllocated := by
  suffices key : ∀ idx s, MemStackOr s0 s (fun _ => False) → s.txDataAllocated = s0.txDataAllocated →
      (idx.toNat ≤ jA.toNat → s = s0) →
      ∃ sF, checkAllLegsFreshLoop p fc slot idx true s = .ok () sF ∧ sF.txDataAllocated = s0.txDataAllocated from
    key 0 s0 (MemStackOr.refl _ _) rfl (fun _ => rfl)
  intro idx
  induction idx using checkAllLegsFreshLoop.induct p with
  | case1 idx hge =>
    intro s _ htx _
    refine ⟨s, ?_, htx⟩
    rw [checkAllLegsFreshLoop, dite_eq_left hge]
    rfl
  | case2 idx hlt ih =>
    intro s hfr htx hEq
    have hLt := lt8_of_not_ge hlt
    have hAdd := succ_toNat hLt
    rw [checkAllLegsFreshLoop, dite_eq_right hlt]
    by_cases hij : idx = jA
    · subst hij
      obtain rfl := hEq (Nat.le_refl _)
      obtain ⟨sF, hF, hFtx⟩ := ih sV hVS hVtx (fun h => absurd h (by omega))
      have active : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := bne_iff_ne.mpr hAct
      have openSide : (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true := bne_iff_ne.mpr hSide
      have stamp : (s.readU64 (legPtrAt p idx + Leg.lastRefreshSlotOff) == slot) = true := beq_iff_eq.mpr hRef
      have safe : (s.readU8 (legPtrAt p idx + Leg.bankruptMarkOff) == 0 &&
          decide (s.readU64 (legPtrAt p idx + Leg.cachedMmOff) ≤ s.readU64 (legPtrAt p idx + Leg.lockedMmOff))) =
          true := (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hBk, decide_eq_true hLock⟩
      have ctxOpen : (fc != 0) = true := bne_iff_ne.mpr hFc
      exact ⟨sF, by svm_fwd using [hV, hF], hFtx⟩
    have hne : idx.toNat ≠ jA.toNat := fun e => hij (UInt64.toNat_inj.mp e)
    obtain ⟨sF, hF, hFtx⟩ := ih s hfr htx (fun h => hEq (by omega))
    have hS := (Leg.read_eq_of_memStackOr (hSpan idx hLt) hfr (fun _ _ h => h)).symm ▸ hSkip idx hLt hij
    refine ⟨sF, ?_, hFtx⟩
    rcases hS with inactive | flatSide
    · have stopped : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := fun h => (bne_iff_ne.mp h) inactive
      svm_fwd using [hF]
    · have flat' : ¬ (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true :=
        fun h => (bne_iff_ne.mp h) flatSide
      by_cases active : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true
      all_goals svm_fwd using [hF]

end Op7Fresh

section Op7Open

open Core.Kernels.Specs in
theorem op7_withdraw_open_leg_stale_oracle
    {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    {trailStart : Ptr} {s : SvmState}
    (hParse      : parseStrict7Trail input PErr.aliasedAccounts s =
                     .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, 1, ix, progId) s)
    (hCpi        : s.cpiHandler = defaultCpiHandler)
    (hSpLo       : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc    : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hDexHi      : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64)
    (hPflHi      : STACK_MEM_HI.toNat ≤ pfl.toNat) (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64)
    (hTokHi      : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi    : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi     : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi     : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP     : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV     : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM     : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD     : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT     : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV     : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM     : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD     : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT     : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD     : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen      : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig   : s.mem (owner + ABI.accIsSignerOffset) ≠ 0)
    (hDexWr      : s.mem (dex + ABI.accIsWritableOffset) ≠ 0) (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hVaultWr    : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0) (hDestWr : s.mem (destTok + ABI.accIsWritableOffset)
        ≠ 0)
    (hDexOwn     : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) =
        DexOff.size)
    (hDexMagic   : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn     : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) =
        PflOff.size)
    (hPflMagic   : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex     : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner   : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND      : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker) (hVaultND : s.mem
        vaultPda = ABI.nonDupMarker)
    (hTokId      : accKey s tokProg = splTokenProgId)
    (hDexMint    : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault   : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV    : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hSpAlign    : s.stackSp.toNat % 8 = 0)
    (jA : UInt64) (hjA : jA.toNat < 8)
    (hProgHi     : STACK_MEM_HI.toNat ≤ progId.toNat) (hProgNW : progId.toNat + 32 ≤ 2 ^ 64)
    (hTrHi       : STACK_MEM_HI.toNat ≤ trailStart.toNat) (hTrNW : trailStart.toNat + 88 + Market.size.toNat < 2 ^ 64)
    (hLegSpan    : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j) Leg.size)
    (hSkip       : ∀ j : UInt64, j.toNat < 8 → j ≠ jA →
                     (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j)).active = 0 ∨ (Leg.read s
                         (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j)).side = SIDE_FLAT)
    (hActive     : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).active ≠ 0)
    (hOpen       : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).side ≠ SIDE_FLAT)
    (hRawPos     : 0 < (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).rawBasis.toNat)
    (hRefreshed  : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).lastRefreshSlot = s.slot)
    (hBkZero     : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).bankruptMark = 0)
    (hLocked     : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).cachedMm ≤ (Leg.read s
        (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).lockedMm)
    (hTrND       : s.mem trailStart = ABI.nonDupMarker)
    (hTrKey      : accKey s trailStart = readPubkey s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA +
        Leg.marketOff))
    (hTrOwn      : accOwner s trailStart = readPubkey s progId)
    (hTrLen      : s.readU64 (trailStart + ABI.accDataLenOffset) = Market.size)
    (hTrMagic    : (Market.read s (AccountView.dataPtr trailStart)).magic = MAGIC_MARKET)
    (hStale      : (Market.read s (AccountView.dataPtr trailStart)).lastOracleSlot.toNat +
                     (Market.read s (AccountView.dataPtr trailStart)).maxStaleness.toNat < s.slot.toNat)
    (hEntryK     : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).entryK =
                     kSideOf (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s
                         (AccountView.dataPtr trailStart)))
    (hCachedMm   : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).cachedMm.toNat =
                     newMarginNat (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s
                         (AccountView.dataPtr trailStart))
                       (Market.read s (AccountView.dataPtr trailStart)).mmBps)
    (hCachedIm   : (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).cachedIm.toNat =
                     newMarginNat (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s
                         (AccountView.dataPtr trailStart))
                       (Market.read s (AccountView.dataPtr trailStart)).imBps)
    (hE1         : (effNat (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s
        (AccountView.dataPtr trailStart)) *
                     (Market.read s (AccountView.dataPtr trailStart)).markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm         : marginReqNat (effNat (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s
        (AccountView.dataPtr trailStart)))
                     (Market.read s (AccountView.dataPtr trailStart)).markPrice.toNat
                     (Market.read s (AccountView.dataPtr trailStart)).mmBps.toNat < 2 ^ 64)
    (hDm         : marginReqNat (effNat (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s
        (AccountView.dataPtr trailStart)))
                     (Market.read s (AccountView.dataPtr trailStart)).markPrice.toNat
                     (Market.read s (AccountView.dataPtr trailStart)).mmBps.toNat +
                     adlDustNat (effNat (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)) (Market.read s
                         (AccountView.dataPtr trailStart)))
                       (if (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).side = SIDE_LONG
                         then (Market.read s (AccountView.dataPtr trailStart)).oiLong
                         else (Market.read s (AccountView.dataPtr trailStart)).oiShort).toNat
                       (if (Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA)).side = SIDE_LONG
                         then (Market.read s (AccountView.dataPtr trailStart)).rawBasisLong
                         else (Market.read s (AccountView.dataPtr trailStart)).rawBasisShort).toNat < 2 ^ 64)
    (hCapGe      : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot    : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk       : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
                     ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe   : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn   : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId) (hDestOwn :
        accOwner s destTok = splTokenProgId)
    (hVaultSz    : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165) (hMintSz : s.readU64 (mint + ABI.accDataLenOffset)
        = 82)
    (hDestSz     : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintInit   : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec    : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt    : s.mem (AccountView.dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (AccountView.dataPtr destTok + 108)
        = 1)
    (hVaultMint  : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint) (hDestMint : readPubkey s
        (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN    : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0) (hDestNN : s.readU32 (AccountView.dataPtr destTok
        + 109) = 0)
    (hVaultAuth  : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal     : amount.toNat ≤ (splBalance s vaultPda).toNat) (hSplNoOv : (splBalance s destTok).toNat + amount.toNat
        < 2 ^ 64)
    (hPda        : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex)
                     (s.mem (AccountView.dataPtr dex + DexOff.vaultBump))) s.callerProgramId = pubkeyToBytes (accKey s
                         vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s',
      Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) -
          amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = s.readU64 (AccountView.dataPtr dex +
          DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex +
          DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  refine Percolator.Verify.TypedMultiMarketOutageExit.op7_core_withdraw_open hParse hCpi hSpLo hSpHi hTxAlloc hCallerL
    hDexHi hDexNW hPflHi hPflNW hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW hDisjDP hDisjDV
    hDisjDM hDisjDD hDisjDT hDisjPV hDisjPM hDisjPD hDisjPT hDisjVD hIxLen hAmtLoad hAmtPos hOwnerSig hDexWr hPflWr
    hVaultWr hDestWr hDexOwn hDexLen hDexMagic hPflOwn hPflLen hPflMagic hPflDex hPflOwner hTokND hMintND hVaultND
    hTokId hDexMint hDexVault hDestNeV hMintNeD hSpAlign ?_ hCapGe hNoOvTot hImOk hTotCapGe hVaultBalGe hVaultOwn
    hMintOwn hDestOwn hVaultSz hMintSz hDestSz hMintInit hMintDec hVaultSt hDestSt hVaultMint hDestMint hVaultNN
    hDestNN hVaultAuth hSplBal hSplNoOv hPda hPdaOffCurve
  intro freshCtx sFc5 hFcNat hFcHiEq hR0 hR8 hR16 hR24 hR32 hFc5Sp _ _ _
  have hMktData : (AccountView.dataPtr trailStart).toNat = trailStart.toNat + 88 :=
    dataPtr_toNat_of_lt (a := trailStart) (by omega)
  have hMktSpan : SpanValid (AccountView.dataPtr trailStart) Market.size := ⟨by omega, by omega⟩
  have hLegEq : ∀ j : UInt64, j.toNat < 8 →
      Leg.read sFc5 (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j) = Leg.read s (Core.Kernels.legPtrAt
          (AccountView.dataPtr pfl) j) := fun j hj =>
    Leg.read_eq_of_mem_agree (hLegSpan j hj)
      (fun x hx => (hFcHiEq x (Nat.le_trans (hLegSpan j hj).1 hx.1)).symm)
  have hMktEq : Market.read sFc5 (AccountView.dataPtr trailStart) =
      Market.read s (AccountView.dataPtr trailStart) :=
    Market.read_eq_of_mem_agree hMktSpan
      (fun x hx => (hFcHiEq x (Nat.le_trans hMktSpan.1 hx.1)).symm)
  have hFcN := congrArg UInt64.toNat hFc5Sp
  have hSpFc5 : MathSpecs.StackRoom sFc5 320 := ⟨by omega, by omega⟩
  have hOwnPtr : (AccountView.ownerPtr trailStart).toNat = trailStart.toNat + 40 :=
    ownerPtr_toNat_of_lt (by omega)
  have hKeyPtr : (AccountView.keyPtr trailStart).toNat = trailStart.toNat + 8 :=
    keyPtr_toNat_of_lt (by omega)
  have hMkOffN : (Leg.marketOff).toNat = 16 := rfl
  have hLpS := hLegSpan jA hjA
  have := hLpS.1
  have := hLpS.2
  have hLsz : Leg.size.toNat = 104 := rfl
  have hKeyLeg : (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA + Leg.marketOff).toNat = (Core.Kernels.legPtrAt
      (AccountView.dataPtr pfl) jA).toNat + 16 :=
    u64_add_toNat_noWrap (by omega)
  have hLenN : ABI.accDataLenOffset.toNat = 80 := rfl
  have hLenOff : (trailStart + ABI.accDataLenOffset).toNat = trailStart.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hStaleNe : (Market.read s (AccountView.dataPtr trailStart)).lastOracleSlot ≠ s.slot := fun h => by
    have := congrArg UInt64.toNat h
    omega
  obtain ⟨sV, hv, hstepV, htxV⟩ := vlfam_total (AccountView.dataPtr pfl)
    (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA) trailStart progId s.slot (hLegSpan jA hjA) (hLegEq jA hjA)
    hMktEq (by
      rw [op7_readPubkey_of_eqHi hFcHiEq (lo := STACK_MEM_HI) (by omega) (by omega),
        op7_readPubkey_of_eqHi hFcHiEq (lo := STACK_MEM_HI) hProgHi hProgNW]
      exact hTrOwn) (by
      rw [op7_readU64_of_eqHi hFcHiEq (lo := STACK_MEM_HI) (by omega) (by omega)]
      exact hTrLen)
    hTrMagic hOpen hRawPos hBkZero hEntryK hStaleNe hCachedMm hCachedIm (hSpFc5.mono (by omega)) hE1 hQm hDm
  have hND : sFc5.mem trailStart = ABI.nonDupMarker := (hFcHiEq _ hTrHi).trans hTrND
  have hKey : readPubkey sFc5 (AccountView.keyPtr trailStart) =
      readPubkey sFc5 (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) jA + Leg.marketOff) := by
    rw [op7_readPubkey_of_eqHi hFcHiEq (lo := STACK_MEM_HI) (by omega) (by omega),
      op7_readPubkey_of_eqHi hFcHiEq (lo := STACK_MEM_HI) (by omega) (by omega)]
    exact hTrKey
  have hVer := vlmf_run hR0 hR16 hR24 hR32 (fun h => absurd (h ▸ hTrHi) (by decide)) hND hKey hv
  have hFcNe : freshCtx ≠ 0 := fun h => by
    simp only [h, UInt64.toNat_zero] at hFcNat
    omega
  rw [← hLegEq jA hjA] at hActive hOpen hRefreshed hBkZero hLocked
  obtain ⟨sF, hLoop, hLtx⟩ := freshLoop_open (AccountView.dataPtr pfl) freshCtx s.slot jA hjA sFc5 hLegSpan
    (fun j hj hne => hLegEq j hj ▸ hSkip j hj hne) hActive hOpen hRefreshed hBkZero hLocked hFcNe hVer hstepV.2.1
    htxV
  obtain ⟨hMem, hStk⟩ := Percolator.Verify.TypedLiqMode1.checkAllLegsFreshLoop_stack
    (AccountView.dataPtr pfl) freshCtx s.slot 0 true (by simpa using hSpFc5) hLoop
  have hMeta := Percolator.Verify.TypedLiqMeta.mp_cafl (AccountView.dataPtr pfl) freshCtx s.slot true 8 0
    (by decide) sFc5 () sF hLoop
  replace hStk : StackStep sFc5 sF 320 := by simpa using hStk
  have h1 := hStk.1
  have h2 := hStk.2
  rw [hFc5Sp] at h1 h2
  refine ⟨sF, hLoop, by omega, h2, fun x hx => hMem x (fun hh => hh.elim (fun h => by omega) id),
    hMeta.2.2.2.2.2.2.2, hMeta.2.2.2.2.2.2.1, hLtx⟩

end Op7Open

end Percolator.Verify.TypedGeneralLiveness

#print axioms Percolator.Verify.TypedGeneralLiveness.op17_claimResolved_final_sweep
#print axioms Percolator.Verify.TypedGeneralLiveness.op13_clearDeadLeg_winddown_nonzero_oi
#print axioms Percolator.Verify.TypedGeneralLiveness.op7_withdraw_open_leg_stale_oracle
