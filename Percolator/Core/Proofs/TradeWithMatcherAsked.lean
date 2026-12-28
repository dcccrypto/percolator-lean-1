import Percolator.Core.Proofs.TradeWithMatcherRun
import Percolator.Core.Proofs.TradeRequestBytes
import Percolator.Core.Proofs.TradeFirstPass
import Percolator.Core.Proofs.TakeoverRuns

/-!
# Op 23: the matcher is called once, with the request

`askedOnce` is `Audit/TradeOp23.AskedOnce`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherAsked

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith
open LeanSVM.Verify.OfferCall (OfferCall maxOffers)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (Call)
open Percolator.Core.Impl.TradeWithMatcher (call Row offerCalc)
open Percolator.Core.Impl.TradeRecords (holdings marketAsk)
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Proofs.TradeFolds (idAt ok_bind)
open Percolator.Core.Proofs.TradeRows (Good held held_some held_none)
open Percolator.Core.Proofs.TradeDone (positionOf)
open Percolator.Core.Proofs.TradeWithMatcherRun
open Percolator.Core.Proofs.TradeRequest (rowOf)

/-- Every offer is the row `f` of its market. -/
theorem offers_are (x : Query.Inputs (Fin 7)) (good : Good (x.acct 3).data) (slot : UInt64)
    (f : TrailEntry × Nat → Row) : ∀ (l : List (TrailEntry × Nat))
    (b b' : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St), b.state.slot = slot →
    (∀ p ∈ l, call.traded x p.2 = true → ∀ r, (offerCalc (call.legOf x p.2).buys (call.legOf x p.2).qty
      (call.legOf x p.2).limit slot (marketAsk.eval p.1.acct.data) (held (x.acct 3).data (idAt p.1))).eval = .ok r →
      r = f p) →
    l.foldlM (call.askOne x) b = .ok b' →
    b'.read = b.read ∧ b'.offers = b.offers ++
      (l.filter fun p => call.traded x p.2).map (fun p => call.asks.offerWords (f p)) ∧
    ∀ p ∈ l, call.traded x p.2 = true → ∃ r, (offerCalc (call.legOf x p.2).buys (call.legOf x p.2).qty
      (call.legOf x p.2).limit slot (marketAsk.eval p.1.acct.data) (held (x.acct 3).data (idAt p.1))).eval = .ok r
  | [], b, b', _, _, ok => by
    cases ok
    exact ⟨rfl, (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩
  | p :: l, b, b', at_, rows, ok => by
    rw [List.foldlM_cons] at ok
    obtain ⟨b₁, one, more⟩ := ok_bind ok
    have step : b₁.read = b.read ∧ b₁.state.slot = slot ∧ b₁.offers = b.offers ++
        ([p].filter fun p => call.traded x p.2).map (fun p => call.asks.offerWords (f p)) ∧
        (call.traded x p.2 = true → ∃ r, (offerCalc (call.legOf x p.2).buys (call.legOf x p.2).qty
          (call.legOf x p.2).limit slot (marketAsk.eval p.1.acct.data)
          (held (x.acct 3).data (idAt p.1))).eval = .ok r) := by
      obtain ⟨e, i⟩ := p
      unfold OfferCall.OfferCall.askOne at one
      obtain ⟨j, -, one⟩ := ok_bind one
      obtain ⟨k, found, one⟩ := ok_bind one
      obtain ⟨s, looked, one⟩ := ok_bind one
      have id : call.idOf e = idAt e := rfl
      have mine : call.positionAt call.reads.maker (x.acct 3).data k = held (x.acct 3).data (idAt e) := by
        rw [id] at found
        exact (TradeFirstPass.seen (h := call) rfl good found).1
      have still : s.slot = slot := by
        change ((Impl.TradeWithMatcher.lookCalc _ _ _ _ _ _ _ _ >>= fun v => Pure.pure _) :
          Scalar Impl.TradeRecords.St).eval = .ok s at looked
        rw [Scalar.eval_ok_bind] at looked
        obtain ⟨v, -, looked⟩ := looked
        rw [Scalar.eval_ok_pure] at looked
        subst looked
        exact at_
      by_cases t : call.traded x i = true
      · rw [ite_eq_left t] at one
        obtain ⟨offer, made, one⟩ := ok_bind one
        obtain rfl := Except.ok.inj one
        change (offerCalc (call.legOf x i).buys (call.legOf x i).qty (call.legOf x i).limit s.slot
          (marketAsk.eval e.acct.data) (call.positionAt call.reads.maker (x.acct 3).data k)).eval = .ok offer at made
        rw [still, mine] at made
        have is := rows (e, i) List.mem_cons_self t offer made
        refine ⟨rfl, still, ?_, fun _ => ⟨offer, made⟩⟩
        simp [t, is]
      · rw [ite_eq_right t] at one
        obtain rfl := Except.ok.inj one
        refine ⟨rfl, still, ?_, fun h => absurd h t⟩
        simp [t]
    obtain ⟨read, offers, all⟩ := offers_are x good slot f l b₁ b' step.2.1
      (fun q hq => rows q (List.mem_cons_of_mem _ hq)) more
    refine ⟨read.trans step.1, ?_, fun q hq => ?_⟩
    · rw [offers, step.2.2.1, List.append_assoc, ← List.map_append, ← List.filter_append]
      rfl
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact step.2.2.2
      · exact all q hq

/-! ### One row -/

/-- What the maker holds in a passed market: their record in it, or nothing. -/
theorem maker_holds {t : Call} {x : Query.Inputs (Fin 7)} {b} (s : Seen t x b) (sane : Sane t.c t.pid t.dex.key)
    (keys : x.key 1 = t.taker.key ∧ x.key 3 = t.maker.key) {e : TrailEntry} (he : e ∈ x.rest) :
    (∃ l ∈ positions t.c t.maker.key, legsIn t.c t.maker.key e.key = [l] ∧
        held (x.acct 3).data (idAt e) = positionOf l ∧ TradeLook.Kind (marketAt t.c e.key) l) ∨
      (legsIn t.c t.maker.key e.key = [] ∧ held (x.acct 3).data (idAt e) = ⟨0, 0, 0, 0, 0, 0, 0⟩) := by
  have at3 : x.acct 3 = t.c.acctOrEmpty t.maker.key := by rw [s.from_.acct 3, keys.2]
  have good : Good (x.acct 3).data := at3 ▸ TradeBridge.good_of sane s.records.2
  have each := (sane.2.1 _ s.records.2).2.2.2
  by_cases some : ∃ l ∈ positions t.c t.maker.key, l.market = e.key
  · obtain ⟨l, mem, market⟩ := some
    left
    have one := (TradeSignedDone.leg_read sane s.records.2 mem).1
    rw [market] at one
    obtain ⟨j, lt, leg, used⟩ := TradeBridge.mem_positions.mp mem
    rw [← at3] at leg
    have id : (positionIn (x.acct 3).data j).marketId = idAt e := by
      rw [leg, (each l mem).2.1, market, s.idIs e he]
    have kind := TradeSignedDone.kind_of sane s.records.2 mem
    rw [market] at kind
    refine ⟨l, mem, one, ?_, kind⟩
    rw [held_some good lt (by rw [leg]; exact used) id, leg]
  · right
    refine ⟨?_, held_none fun j lt used same => ?_⟩
    · unfold legsIn
      exact List.filter_eq_nil_iff.mpr fun l mem h => some ⟨l, mem, of_decide_eq_true h⟩
    · have mem : positionIn (x.acct 3).data j ∈ positions t.c t.maker.key :=
        TradeBridge.mem_positions.mpr ⟨j, lt, by rw [at3], used⟩
      have passed := held_passed s sane (.inr ⟨rfl, rfl⟩) keys _ mem
      have named := (each _ mem).2.1
      rw [same, s.idIs e he] at named
      exact some ⟨_, mem, s.apart _ passed _ (List.mem_map_of_mem he) named.symm⟩

/-- The row that the program writes is the row of `request`. -/
theorem row_is {t : Call} {x : Query.Inputs (Fin 7)} {b} (s : Seen t x b) (sane : Sane t.c t.pid t.dex.key)
    (keys : x.key 1 = t.taker.key ∧ x.key 3 = t.maker.key) {e : TrailEntry} (he : e ∈ x.rest) {i : Nat}
    {r : Row} (made : (offerCalc (call.legOf x i).buys (call.legOf x i).qty (call.legOf x i).limit t.c.slot
      (marketAsk.eval e.acct.data) (held (x.acct 3).data (idAt e))).eval = .ok r) :
    r = rowOf (TradeOp23.row t.c t.maker.key (lineOf x (e, i))) ∧
      (TradeOp23.row t.c t.maker.key (lineOf x (e, i))).makerSide ≤ 2 := by
  have market : marketAt t.c e.key = Rec.Market.readBytes e.acct.data := by
    unfold marketAt
    rw [← s.from_.rest e he]
  simp only [Impl.TradeWithMatcher.offerCalc, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require] at made
  obtain ⟨_, -, had, sum, contracts, worth_, band, sub, made⟩ := made
  subst made
  have band_ := (checkedSub_exact sub)
  have old : (if (Impl.TradeRecords.isActive (marketAsk.eval e.acct.data).word0 &&
        Impl.Portfolio.young (marketAsk.eval e.acct.data).mark t.c.slot (marketAsk.eval e.acct.data).lastSlot
          (marketAsk.eval e.acct.data).maxStale) = true then (0 : UInt64) else 1) =
      (if decide ¬((marketAt t.c e.key).status = STATUS_ACTIVE ∧ Young t.c (marketAt t.c e.key))
        then (1 : UInt8) else 0).toUInt64 := by
    have active := TradeViews.active_is e.acct.data
    have young := PortfolioLegs.young_iff (c := t.c) (m := Rec.Market.readBytes e.acct.data)
    rw [TradeLook.ask_eval]
    dsimp only
    rw [active, market]
    by_cases h : (Rec.Market.readBytes e.acct.data).status = STATUS_ACTIVE ∧
        Young t.c (Rec.Market.readBytes e.acct.data)
    · rw [ite_eq_left (by rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨h.1, young.mpr h.2⟩),
        decide_eq_false (not_not_intro h)]
      rfl
    · rw [ite_eq_right (fun both => by
        rw [Bool.and_eq_true, beq_iff_eq] at both
        exact h ⟨both.1, young.mp both.2⟩), decide_eq_true h]
      rfl
  have rest : (marketAsk.eval e.acct.data).id = (marketAt t.c e.key).marketId ∧
      (marketAsk.eval e.acct.data).mark = (marketAt t.c e.key).markPrice ∧
      band = (marketAt t.c e.key).imBps - (marketAt t.c e.key).mmBps := by
    rw [TradeLook.ask_eval] at band_ ⊢
    rw [market]
    refine ⟨rfl, rfl, ?_⟩
    have := band_.2.1
    exact this
  -- the side and the contracts of the maker
  have makers : ∃ side : UInt8, side ≤ 2 ∧
      (TradeOp23.row t.c t.maker.key (lineOf x (e, i))).makerSide = side ∧
      Impl.TradeFill.pick (held (x.acct 3).data (idAt e)).long SIDE_LONG.toUInt64
        (Impl.TradeFill.pick (held (x.acct 3).data (idAt e)).short SIDE_SHORT.toUInt64 SIDE_FLAT.toUInt64) =
          side.toUInt64 ∧
      contracts = UInt64.ofNat (position t.c t.maker.key e.key).natAbs := by
    have none (zero : held (x.acct 3).data (idAt e) = ⟨0, 0, 0, 0, 0, 0, 0⟩) : contracts = 0 := by
      rw [zero] at sum worth_
      have z : had = 0 := by
        have := (checkedAdd_exact sum).2.1
        rw [this]
        rfl
      rw [z] at worth_
      exact Except.ok.inj (worth_.symm.trans (TakeoverRuns.worth_nothing _))
    rcases maker_holds s sane keys he with ⟨l, -, legs, holds, kind⟩ | ⟨legs, zero⟩
    · have row_side : (TradeOp23.row t.c t.maker.key (lineOf x (e, i))).makerSide = l.side := by
        unfold TradeOp23.row lineOf
        dsimp only
        rw [legs]
      have pos : position t.c t.maker.key e.key = if l.side = SIDE_LONG then
          (Positions.contracts l (marketAt t.c e.key) : Int) else if l.side = SIDE_SHORT then
          -(Positions.contracts l (marketAt t.c e.key) : Int) else 0 := by
        unfold position
        rw [legs]
        simp
      have units := TradeLook.units_of kind
      refine ⟨l.side, ?_, row_side, ?_, ?_⟩
      · rcases kind.side with h | h | h <;> rw [h] <;> decide
      · rw [holds]
        rcases kind.side with h | h | h
        · have zero := kind.flat.mp h
          unfold positionOf
          rw [h, zero, Proofs.TradeFill.pick_eq, Proofs.TradeFill.pick_eq]
          simp [SIDE_FLAT, SIDE_LONG, SIDE_SHORT]
        · have some : l.rawBasis ≠ 0 := fun zero => by
            have := kind.flat.mpr zero
            rw [h] at this
            exact absurd this (by decide)
          unfold positionOf
          rw [h, Proofs.TradeFill.pick_eq]
          simp [some, SIDE_LONG]
        · have some : l.rawBasis ≠ 0 := fun zero => by
            have := kind.flat.mpr zero
            rw [h] at this
            exact absurd this (by decide)
          unfold positionOf
          rw [h, Proofs.TradeFill.pick_eq, Proofs.TradeFill.pick_eq]
          simp [some, SIDE_LONG, SIDE_SHORT]
      · have abs : (position t.c t.maker.key e.key).natAbs =
            if l.side = SIDE_FLAT then 0 else Positions.contracts l (marketAt t.c e.key) := by
          rw [pos]
          rcases kind.side with h | h | h <;> rw [h] <;> simp [SIDE_FLAT, SIDE_LONG, SIDE_SHORT]
        rw [abs]
        by_cases flat : l.side = SIDE_FLAT
        · rw [ite_eq_left flat]
          have zero := kind.flat.mp flat
          have had0 : had = 0 := by
            rw [(checkedAdd_exact sum).2.1, holds, units, zero]
          rw [had0] at worth_
          exact Except.ok.inj (worth_.symm.trans (TakeoverRuns.worth_nothing _))
        · rw [ite_eq_right flat]
          have hadIs : had = l.rawBasis := by rw [(checkedAdd_exact sum).2.1, holds, units]
          have side := TradeLook.side_of e.acct.data (market ▸ kind) flat
          dsimp only at side
          rw [holds, side, hadIs] at worth_
          have := Proofs.TradeFill.worth_ok worth_
          rw [market]
          refine UInt64.toNat_inj.mp ?_
          have value : TradeSides.worth (sideUnits l (Rec.Market.readBytes e.acct.data)).toNat
              (sideContracts l (Rec.Market.readBytes e.acct.data)).toNat l.rawBasis.toNat =
              Positions.contracts l (Rec.Market.readBytes e.acct.data) := by
            unfold TradeSides.worth Positions.contracts
            simp only [UInt64.le_iff_toNat_le]
          rw [this, value, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
          rw [← value, ← this]
          exact contracts.toNat_lt
    · have pos : position t.c t.maker.key e.key = 0 := by
        unfold position
        rw [legs]
        rfl
      refine ⟨SIDE_FLAT, by decide, ?_, ?_, ?_⟩
      · unfold TradeOp23.row lineOf
        dsimp only
        rw [legs]
      · rw [zero]
        decide
      · rw [none zero, pos]
        rfl
  obtain ⟨side, small, sideIs, picked, told⟩ := makers
  refine ⟨?_, sideIs ▸ small⟩
  unfold rowOf
  rw [sideIs]
  have buys : Impl.TradeFill.pick (call.legOf x i).buys.toUInt64 1 0 =
      (if (lineOf x (e, i)).flag2 then (1 : UInt8) else 0).toUInt64 := by
    change _ = (if decide ((call.legOf x i).buys ≠ 0) then (1 : UInt8) else 0).toUInt64
    rw [Proofs.TradeFill.pick_eq]
    by_cases h : (call.legOf x i).buys = 0
    · rw [h]
      decide
    · have : (call.legOf x i).buys.toUInt64 ≠ 0 := fun z => h (by
        have := congrArg UInt64.toNat z
        rw [UInt8.toNat_toUInt64] at this
        exact UInt8.toNat_inj.mp this)
      simp [h, this]
  unfold TradeOp23.row lineOf at *
  dsimp only
  rw [Row.mk.injEq]
  refine ⟨?_, rest.1, rfl, rest.2.1, rest.2.2, told⟩
  rw [buys, old, picked]

/-! ### The call -/

/-- The data of the call is the request. -/
theorem data_is (t : Call) (sane : Sane t.c t.pid t.dex.key) (count : 7 ≤ t.metas.length)
    {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}
    (before : call.before (seen t count) t.c.slot = .ok b) :
    (call.callData b t.c.slot).data.toList = (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).bytes := by
  have s := seen_of t sane count before
  have keys : (seen t count).key 1 = t.taker.key ∧ (seen t count).key 3 = t.maker.key := ⟨rfl, rfl⟩
  have good : Good ((seen t count).acct 3).data := by
    rw [s.from_.acct 3, keys.2]
    exact TradeBridge.good_of sane s.records.2
  obtain ⟨a, -, -, -, -, -, fold, few⟩ := (OfferCall.Join.before_iff ..).mp before
  have rows : ∀ p ∈ (seen t count).rest.zipIdx, call.traded (seen t count) p.2 = true → ∀ r,
      (offerCalc (call.legOf (seen t count) p.2).buys (call.legOf (seen t count) p.2).qty
        (call.legOf (seen t count) p.2).limit t.c.slot (marketAsk.eval p.1.acct.data)
        (held ((seen t count).acct 3).data (idAt p.1))).eval = .ok r →
      r = rowOf (TradeOp23.row t.c t.maker.key (lineOf (seen t count) p)) ∧
        (TradeOp23.row t.c t.maker.key (lineOf (seen t count) p)).makerSide ≤ 2 := fun p hp _ r made =>
    row_is s sane keys (List.fst_mem_of_mem_zipIdx hp) made
  obtain ⟨read, offers, all⟩ := offers_are (seen t count) good t.c.slot
    (fun p => rowOf (TradeOp23.row t.c t.maker.key (lineOf (seen t count) p))) _ _ _ rfl
    (fun p hp traded r made => (rows p hp traded r made).1) fold
  let asks := t.orders.map (TradeOp23.row t.c t.maker.key)
  have ordersAre := orders_are t count
  have offersAre : b.offers = asks.map fun a => call.asks.offerWords (rowOf a) := by
    rw [offers]
    simp only [asks, ordersAre, List.map_map, List.nil_append]
    rfl
  have length : asks.length ≤ 8 := by
    have := few
    rw [offersAre, List.length_map] at this
    exact this
  have sides : ∀ a ∈ asks, a.makerSide ≤ 2 := by
    intro a ha
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
    rw [ordersAre] at ho
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    obtain ⟨hp, traded⟩ := List.mem_filter.mp hp
    obtain ⟨r, made⟩ := all p hp traded
    exact (rows p hp traded r made).2
  have data := TradeRequest.request_bytes t.c.slot asks offersAre length sides
  have number : b.read.seq + 1 = TradeOp23.number t.c t.ctx.key := by
    rw [s.read.number, s.from_.acct 5]
    rfl
  rw [data, number]
  rfl

theorem askedOnce : TradeOp23.AskedOnce := by
  intro t ⟨ok, sane⟩
  obtain ⟨count, b, c₂, out, before, -, ⟨made, calls, is⟩, -⟩ := ran t ok
  refine ⟨made, calls, ?_⟩
  rw [data_is t sane count before] at is
  exact is

end Percolator.Core.Proofs.TradeWithMatcherAsked

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherAsked."
