import Percolator.Core.Proofs.ClearPositionSane
import Percolator.Core.Proofs.ClearPositionWorks
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.StoryCrashPrices

/-!
# The crash: Ann is paid, Bob is broke, and the market ends
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

theorem small_top : Small top := small_climbed _ _ _
theorem small_lent : Small lent := small_of (by decide +kernel)
theorem small_broken : Small broken := small_of (by decide +kernel)
theorem small_cleared : Small cleared := small_of (by decide +kernel)

/-! ### The cross-margin buffer lends the whole gain -/

def lentMoves : List Move := [⟨market, top.market, lent.market⟩, ⟨ann, top.ann, lent.ann⟩]

theorem lent_words : (Settling.walk .refresh).eval (seenBy .refresh top .one) top.slot = .ok [
    (market, [(360, 0), (368, 886178000), (376, 0), (384, 713822000)]),
    (ann, [(192, 4611686035565607904), (200, 0), (208, 856911000), (216, 1028293200), (224, 856911000),
      (104, 855911000), (112, 856911000), (120, 856911000), (128, 1028293200)])] :=
  (settle_pieces .refresh top .one (cash := 499000000) (s := ⟨1212822000, 0, 0, 1022⟩)
    (s' := ⟨1212822000, 0, 1212822000, 1022⟩) (g := ⟨1212822000, 0, 855911000, 1022⟩)
    (av := [(360, 0), (368, 886178000), (376, 0), (384, 713822000)])
    (rv := [(56, 4611686035565607904), (64, 0), (72, 856911000), (80, 1028293200), (88, 856911000)])
    (sums := [856911000, 856911000, 1028293200])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem lent_computed : settleOut .refresh top .one = some (lentMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ lent_words]
  decide +kernel

theorem to_lent : Leads top (refreshMetas .one) [] (settleData .refresh) lent := by
  have p := put_annFresh top lent.ann lent.market
  refine settle_step .refresh small_top .one lentMoves lent_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := top) .one, rfl, rfl⟩⟩) rfl p.1 p.2

/-! ### Bob is broke -/

def brokenMoves : List Move := [⟨market, lent.market, broken.market⟩, ⟨bob, lent.bob, broken.bob⟩]

theorem broken_words : (Settling.walk .close).eval (seenBy .close lent .two) lent.slot = .ok [
    (market, [(360, 0), (368, 1595178000), (376, 0), (384, 4822000), (0, 1407374889195948877), (456, 1022), (392, 0), (352, 1),
      (328, 0), (344, 0), (320, 1000000000)]),
    (bob, [(192, 0), (200, 0), (208, 0), (216, 0), (224, 0), (136, 0), (144, 0), (152, 0), (160, 0), (168, 0),
      (176, 0), (184, 0), (192, 0), (200, 0), (208, 0), (216, 0), (224, 0),
      (0, 5625366096), (104, 0), (112, 0), (120, 0), (128, 0)])] :=
  (settle_pieces .close lent .two (cash := 109000000) (s := ⟨109000000, 213822000, 0, 1022⟩)
    (s' := ⟨109000000, 213822000, 0, 1022⟩) (g := ⟨0, 213822000, 1, 1022⟩)
    (av := [(360, 0), (368, 1595178000), (376, 0), (384, 4822000), (0, 1407374889195948877), (456, 1022), (392, 0), (352, 1),
      (328, 0), (344, 0), (320, 1000000000)])
    (rv := [(56, 0), (64, 0), (72, 0), (80, 0), (88, 0), (0, 0), (8, 0), (16, 0), (24, 0), (32, 0), (40, 0), (48, 0),
      (56, 0), (64, 0), (72, 0), (80, 0), (88, 0)])
    (sums := [0, 0, 0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem broken_computed : settleOut .close lent .two = some (brokenMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ broken_words]
  decide +kernel

theorem to_broken : Leads lent (refreshMetas .two) [] (settleData .close) broken := by
  have p := put_bobFresh lent broken.bob broken.market
  refine settle_step .close small_lent .two brokenMoves broken_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := lent) .two, rfl, rfl⟩⟩) rfl p.1 p.2

/-! ### The way there -/

/-- No position above 10,000 units. Then no loss is cut, at whatever price (`fits_tiny`). -/
def SmallLegs (w : World) : Prop := ∀ who ∈ [Who.one, .two, .three],
  ∀ l ∈ (List.range 8).map (positionIn (w.of who).data), l.rawBasis.toNat ≤ POS_SCALE.toNat * K_SCALE.toNat
instance (w : World) : Decidable (SmallLegs w) := by
  unfold SmallLegs
  infer_instance

theorem fits_small {w : World} (three : OnlyThree w) (small : SmallLegs w) : Fits (chain w) := by
  have each : ∀ p, PortfolioOf (chain w) program dex p → ∀ l ∈ Headline.sided (chain w) p,
      l.rawBasis.toNat ≤ POS_SCALE.toNat * K_SCALE.toNat := fun p is l member => by
    obtain ⟨who, rfl⟩ := who_of three is
    have member := (List.mem_filter.mp member).1
    rw [positions_of] at member
    exact small who (by cases who <;> simp) l (List.mem_filter.mp member).1
  exact ⟨fits_tiny fun p is l member _ => each p is l member, fits_tiny fun p is l member _ => each p is l member⟩

/-- The next stage, by a call. -/
macro "then_by " step:term : term => `((fun way => Way.step way (fits_small (by decide +kernel) (by decide +kernel)) $step))

theorem way_moved_ : Way nothingYet (climbed 1010 1010 1080000) := first_is ▸ way_withMarket.trans way_moved

/-- Six prices, until 1.586873. -/
theorem way_sixth : Way nothingYet (climbed 1022 1020 1586873) := by
  have a := then_by to_second (way_moved_.wait (c := climbed 1012 1010 1080000) (by decide) rfl)
  have b := then_by to_third (a.wait (c := climbed 1014 1012 1166400) (by decide) rfl)
  have c := then_by to_fourth (b.wait (c := climbed 1016 1014 1259712) (by decide) rfl)
  have d := then_by to_fifth (c.wait (c := climbed 1018 1016 1360488) (by decide) rfl)
  have e := then_by to_sixth (d.wait (c := climbed 1020 1018 1469327) (by decide) rfl)
  exact e.wait (c := climbed 1022 1020 1586873) (by decide) rfl

theorem way_top : Way nothingYet top := then_by to_top way_sixth

theorem Way.goes {w : World} (way : Way nothingYet w) : Goes dep nothingYet w :=
  let ⟨_, path⟩ := way
  ⟨_, path_mono (fun _ _ _ good => good.2) path⟩

theorem Goes.leads {a b c : World} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (rest : Goes dep a b)
    (step : Leads b metas sg ix c) : Goes dep a c :=
  let ⟨_, step⟩ := step
  rest.then step

theorem goes_moved : Goes dep nothingYet (climbed 1010 1010 1080000) := way_moved_.goes
theorem goes_sixth : Goes dep nothingYet (climbed 1022 1020 1586873) := way_sixth.goes
theorem goes_broken : Goes dep nothingYet broken := (way_top.goes.leads to_lent).leads to_broken

theorem Goes.reached {w : World} (goes : Goes dep nothingYet w) : Reached Percolator.Core.program dep (chain w) :=
  let ⟨_, path⟩ := goes
  ⟨rfl, show program ≠ systemProgId by decide, _, _, starts_new, path⟩

/-! ### Op 13: Ann's position is cleared -/

/-- One entry of such a list. -/
theorem place_at {d : ByteArray} {l : List Rec.Leg} (all : (List.range 8).map (positionIn d) = l) {j : Nat}
    (low : j < 8) : l[j]? = some (positionIn d j) := by
  rw [← all, List.getElem?_map, List.getElem?_range low]
  rfl

theorem at_data (b : Body) (k : Pubkey) : (b.at_ k).data = b.data := rfl

def clearMetas : List TxAccMeta := [⟨market, true⟩, ⟨ann, true⟩]
def clearData : ByteArray := ⟨⟨[IxOp.clearDeadLeg]⟩⟩

def clearCall {w : World} (small : Small w) : ClearPosition.Call :=
  call w clearMetas [] clearData (by decide) ⟨by decide, rfl⟩
    (setup small (by decide) (show 1 ≤ _ by decide) (by decide +kernel))

theorem closed_once {x : Proofs.ClearPosition.Mine} {n a b : Proofs.ClearPosition.Numbers}
    (f : Proofs.ClearPosition.Closed x n a) (g : Proofs.ClearPosition.Closed x n b) : a = b := by
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7⟩ := f
  obtain ⟨-, b1, b2, b3, b4, b5, b6, b7⟩ := g
  cases a
  cases b
  simp only [Proofs.ClearPosition.Numbers.mk.injEq, ← UInt64.toNat_inj] at *
  omega

/-- What is left at the place: a gain that was not paid. -/
def leftOf (l : Rec.Leg) : Rec.Leg := if l.posPnl = 0 then noPosition else Proofs.ClearPosition.flatOf l

/-- In a market that winds down Ann holds one settled long position, `l`. Op 13 leaves the numbers `n`. -/
theorem clear_step {w : World} (small : Small w) (m b : Body) (l : Rec.Leg) (n : Proofs.ClearPosition.Numbers)
    (rest : Goes dep nothingYet w)
    (vault_ : (dexAt (chain w) dex).vaultPda = vault) (isDex : DexOf (chain w) program dex)
    (home : (clearCall small).dex = dex) (isP : PortfolioOf (chain w) program dex ann)
    (isM : MarketOf (chain w) program dex market)
    (places : (List.range 8).map (positionIn w.ann.data) = l :: List.replicate 7 noPosition)
    (left_ : (List.range 8).map (positionIn b.data) = leftOf l :: List.replicate 7 noPosition)
    (its : l.active ≠ 0 ∧ l.market = market ∧ l.side = SIDE_LONG)
    (settled_ : l.entryK = index (Rec.Market.readBytes w.market.data) l.side)
    (down : (Rec.Market.readBytes w.market.data).status = STATUS_WINDDOWN)
    (closed : Proofs.ClearPosition.Closed (Proofs.ClearPosition.mineOf l (Rec.Market.readBytes w.market.data)
      (byteArrayReadU64 w.ann.data 136))
      (Proofs.ClearPosition.numbersOf l (Rec.Market.readBytes w.market.data) (Rec.Portfolio.readBytes w.ann.data)) n)
    (newM : { Rec.Market.readBytes w.market.data with
      oiLong := n.contracts, rawBasisLong := n.units, activeLegs := n.openPositions } = Rec.Market.readBytes m.data)
    (newP : { Rec.Portfolio.readBytes w.ann.data with
      capital := n.free, totalLockedMm := n.locked, totalMm := n.mm, totalIm := n.im } = Rec.Portfolio.readBytes b.data)
    (bodyM : IsBody m Rec.Market.size Rec.Market.marker)
    (bodyP : IsBody b Rec.Portfolio.accountSize Rec.Portfolio.marker)
    (marked : byteArrayReadU32 w.ann.data 0 = Rec.Portfolio.marker)
    (likeM : m.owner = w.market.owner ∧ m.lamports = w.market.lamports ∧ m.lamports ≠ 0)
    (likeP : b.owner = w.ann.owner ∧ b.lamports = w.ann.lamports ∧ b.lamports ≠ 0) :
    Leads w clearMetas [] clearData { w with market := m, ann := b } := by
  let d := clearCall small
  have mOld : d.mkt.old = w.market.at_ market := holds market_in
  have pOld : d.pfl.old = w.ann.at_ ann := holds (of_in .one)
  have mRec : d.m = Rec.Market.readBytes w.market.data := by
    change Rec.Market.readBytes d.mkt.old.data = _
    rw [mOld]
    rfl
  have hRec : d.h = Rec.Portfolio.readBytes w.ann.data := by
    change Rec.Portfolio.readBytes d.pfl.old.data = _
    rw [pOld]
    rfl
  obtain ⟨sane, only_⟩ := Proofs.Never.staysSane dep _ dex rest.reached isDex
  rw [vault_] at only_
  have open_ : l.side ≠ SIDE_FLAT := by
    rw [its.2.2]
    decide
  have ok : d.ok := by
    refine Proofs.ClearPosition.itWorks d l vault rfl rfl rfl (home ▸ sane) (home ▸ (only_ onlyItSigns.1).2)
      (home ▸ isP) ⟨rfl, home ▸ isM, ?_, its.2.1, open_, mRec ▸ settled_, .inl (mRec ▸ down)⟩
    change l ∈ positions (chain w) Who.one.place
    rw [positions_of]
    refine List.mem_filter.mpr ⟨?_, by simpa using its.1⟩
    rw [show (w.of .one).data = w.ann.data from rfl, places]
    exact List.mem_cons_self
  have happened : d.Happened := ⟨ok, home ▸ sane⟩
  obtain ⟨i, l', n', f⟩ := Proofs.ClearPosition.facts _ happened
  have here : positionIn w.ann.data i = l' := by
    have h := f.here
    change positionIn d.pfl.old.data i = l' at h
    rwa [pOld] at h
  have at_i := place_at places f.small
  -- it is the position in the first place
  have first : i = 0 := by
    refine Decidable.byContradiction fun no => f.used ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero no
    have low := f.small
    rw [List.getElem?_cons_succ, List.getElem?_replicate, ite_eq_left (by omega)] at at_i
    rw [← here, ← Option.some.inj at_i]
    rfl
  subst first
  obtain rfl : l' = l := here.symm.trans (Option.some.inj at_i).symm
  have c := f.closed
  have word : byteArrayReadU64 (d.c.acctOrEmpty d.pfl.key).data (136 + 0 * 96) =
      byteArrayReadU64 w.ann.data 136 := by
    change byteArrayReadU64 d.pfl.old.data _ = _
    rw [pOld]
    rfl
  rw [word, mRec, hRec] at c
  obtain rfl := closed_once c closed
  have recordM : d.m' = Rec.Market.readBytes m.data := by
    rw [f.newMarket, mRec, ite_eq_left its.2.2]
    exact newM
  have recordP : d.h' = Rec.Portfolio.readBytes b.data := by
    rw [f.newHeader, hRec]
    exact newP
  have dataM : (d.after.acctOrEmpty market).data = m.data := by
    obtain ⟨data, size, marker, is⟩ := f.marketData
    have now_ : (d.after.acctOrEmpty market).data = data := congrArg ChainAcct.data is
    have record : Rec.Market.readBytes (d.after.acctOrEmpty market).data = _ := recordM
    rw [now_] at record ⊢
    exact same_market size bodyM.1 (marker.trans bodyM.2.symm) record
  have dataP : (d.after.acctOrEmpty ann).data = b.data := by
    obtain ⟨data, size, marker, is⟩ := f.portfolioData
    have now_ : (d.after.acctOrEmpty ann).data = data := congrArg ChainAcct.data is
    have record : Rec.Portfolio.readBytes (d.after.acctOrEmpty ann).data = _ := recordP
    have was : byteArrayReadU32 d.pfl.old.data 0 = Rec.Portfolio.marker := by
      rw [pOld]
      exact marked
    obtain ⟨others_, stays, gone⟩ := f.places
    have each : ∀ j < 8, positionIn (d.after.acctOrEmpty ann).data j = positionIn b.data j := fun j low => by
      have there := place_at left_ low
      by_cases zero : j = 0
      · subst zero
        rw [← Option.some.inj there]
        unfold leftOf
        by_cases p : l'.posPnl = 0
        · rw [ite_eq_left p]
          exact gone p
        · rw [ite_eq_right p]
          exact stays p
      · refine (others_ j low zero).trans ?_
        change positionIn d.pfl.old.data j = _
        rw [pOld]
        have was := place_at places low
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
        rw [List.getElem?_cons_succ] at was there
        exact Option.some.inj (was.symm.trans there)
    rw [now_] at record each ⊢
    exact same_portfolio size bodyP.1 (marker.trans (was.trans bodyP.2.symm)) record each
  obtain ⟨-, -, -, onlyM, onlyP, others_, -⟩ := Proofs.ClearPosition.closesOnePosition _ happened
  have p := put_annFresh w b m
  refine leads [m.at_ market, b.at_ ann] ok others_ rfl (by decide +kernel)
    (fun _ no => absurd no List.not_mem_nil) p.1 fun a member => ⟨p.2 a member, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact data_now (o := w.market) ok mOld onlyM.2.1 likeM dataM
  · exact data_now (o := w.ann) ok pOld onlyP.2.1 likeP dataP

theorem to_cleared : Leads broken clearMetas [] clearData cleared := by
  refine clear_step small_broken cleared.market cleared.ann
    (held SIDE_LONG 1000000000 4611686035565607904 856911000 1028293200 856911000) ⟨0, 0, 0, 1712822000, 0, 0, 0⟩
    goes_broken (by decide +kernel) (by unfold DexOf; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ ?_ ⟨by decide, rfl, rfl⟩ (by decide +kernel) (by decide +kernel)
    ⟨.inl (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨rfl, rfl, by decide⟩ ⟨rfl, rfl, by decide⟩
  · simp only [broken, lent]
    looked_up
  · simp only [cleared]
    looked_up
  rotate_right 2
  · simp only [broken, cleared, marketWith, poolWords]
    rw [market_read, market_read]
    exact of_numbers (by decide +kernel)
  · simp only [broken, lent, cleared]
    looked_up
  all_goals decide +kernel

/-! ### Op 16: the end -/

instance resolvedFits (n : Nat) : Decidable (Audit.Fits n) := inferInstanceAs (Decidable (n < 2 ^ 64))
instance (m : Rec.Market) : Decidable (Resolve.Room m) := by
  unfold Resolve.Room
  infer_instance

def endCall {w : World} (small : Small w) : Resolve.ResolveCall :=
  call w [⟨market, true⟩] [] ⟨⟨[IxOp.resolveMarket]⟩⟩ (by decide) ⟨by decide, rfl⟩
    (setup small (by decide) (show 1 ≤ _ by decide) (by decide +kernel))

theorem end_market {w : World} (small : Small w) :
    (endCall small).mkt.before = Rec.Market.readBytes w.market.data := by
  change Rec.Market.readBytes (endCall small).mkt.old.data = _
  rw [show (endCall small).mkt.old = w.market.at_ market from holds market_in]
  rfl

/-- What a resolving makes of a market. -/
def resolvedOf (m : Rec.Market) : Rec.Market := Resolve.settled { m with
  status := STATUS_RESOLVED, crossMarginLent := 0, resolvedNum := min m.realizedPool m.totalPosPnl
  resolvedDen := m.totalPosPnl }

theorem put_end (w : World) (b : Body) : ∀ a ∈ allAccounts { w with market := b },
    a ∈ allAccounts w ∨ a ∈ [b.at_ market] := by others

theorem end_step {w : World} (small : Small w) (ok : (endCall small).ok) (b : Body)
    (record : resolvedOf (Rec.Market.readBytes w.market.data) = Rec.Market.readBytes b.data)
    (body : IsBody b Rec.Market.size Rec.Market.marker)
    (like : b.owner = w.market.owner ∧ b.lamports = w.market.lamports ∧ b.lamports ≠ 0) :
    (endCall small).mkt.after = Rec.Market.readBytes b.data ∧
    Leads w [⟨market, true⟩] [] ⟨⟨[IxOp.resolveMarket]⟩⟩ { w with market := b } := by
  obtain ⟨after, only, isMarket, others_⟩ := Resolve.resolve_effect (endCall small) ok
  have now_ : (endCall small).mkt.after = Rec.Market.readBytes b.data := by
    refine after.trans (Eq.trans ?_ record)
    unfold Resolve.ResolveCall.resolved
    rw [end_market small]
    rfl
  refine ⟨now_, leads [b.at_ market] ok others_ rfl (by decide +kernel)
    (fun _ no => absurd no List.not_mem_nil) (put_end w _) fun a member => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  exact ⟨market_in (w := { w with market := b }), data_now (o := w.market) ok (holds market_in) only.2.1 like
    (market_is isMarket body now_)⟩

theorem end_ok : (endCall (w := slotAfter) small_cleared).ok := by
  refine Resolve.resolve_works _ ⟨rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

theorem to_ended : Leads slotAfter [⟨market, true⟩] [] ⟨⟨[IxOp.resolveMarket]⟩⟩ ended := by
  refine (end_step small_cleared end_ok ended.market ?_ ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩).2
  simp only [slotAfter, cleared, ended, marketWith, poolWords]
  rw [market_read, market_read]
  exact of_numbers (by decide +kernel)

theorem goes_ended : Goes dep nothingYet ended :=
  ((goes_broken.leads to_cleared).wait (c := slotAfter) (by decide) rfl).leads to_ended

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
