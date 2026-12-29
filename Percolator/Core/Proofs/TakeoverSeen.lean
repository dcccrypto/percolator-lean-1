import Percolator.Core.Proofs.TakeoverRecords

/-! # What an accepted takeover did to the two positions, in the words of the sentences -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit positionAt lacks)
open Percolator.Core.Impl.TradeFill (Book Position Purse)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith positionOf read purseOf Stored)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)
open Percolator.Core.Proofs.TradeSides (Moved worth)

attribute [local irreducible] TradeDone.read TradeDone.purseOf positionAt marketAt portfolioAt

/-- The numbers of the records before and after. `s` is the side of the position that is taken over, `s'` the same side
    afterwards; `took` units left the loser and `added` came to the taker. -/
structure Seen (h : Hit) (s s' : Impl.Settle.Side) (qty took added fee : UInt64) : Prop where
  some : h.x.side ≠ SIDE_FLAT
  moved : Moved s s' h.x.rawBasis qty qty took added
  few : qty.toNat ≤ added.toNat ∧ added.toNat ≤ took.toNat
  isQty : qty.toNat = h.qty
  held : h.held = worth s.units.toNat s.contracts.toNat h.x.rawBasis.toNat
  left : contracts h.x' h.m' = worth s'.units.toNat s'.contracts.toNat (h.x.rawBasis.toNat - took.toNat)
  had : contracts h.y h.m = worth s.units.toNat s.contracts.toNat h.y.rawBasis.toNat
  got : contracts h.y' h.m' = worth s'.units.toNat s'.contracts.toNat (h.y.rawBasis.toNat + added.toNat)
  rawX : h.x'.rawBasis.toNat + took.toNat = h.x.rawBasis.toNat
  rawY : h.y'.rawBasis.toNat = h.y.rawBasis.toNat + added.toNat
  /-- Both positions together are a part of their side. -/
  both : h.y.rawBasis.toNat + h.x.rawBasis.toNat ≤ s.units.toNat
  tidyX : Tidy h.x'
  tidyY : Tidy h.y'
  sideX : h.x'.side = if h.x'.rawBasis = 0 then SIDE_FLAT else h.x.side
  sideY : h.y'.side = h.x.side
  /-- The taker held nothing here, or a position on the same side. -/
  before : h.y.side = SIDE_FLAT ∨ h.y.side = h.x.side

theorem raw_side {l : Rec.Leg} {y : Position} (n : Now l y) (one : y.long = 0 ∨ y.short = 0) :
    (y.long ≠ 0 → l.side = SIDE_LONG ∧ l.rawBasis = y.long) ∧
      (y.short ≠ 0 → l.side = SIDE_SHORT ∧ l.rawBasis = y.short) := by
  have side := n.side
  have raw := n.numbers.1
  constructor
  · intro a
    rw [ite_eq_left a] at side
    rw [one.resolve_left a, UInt64.add_zero] at raw
    exact ⟨side, raw⟩
  · intro b
    have a := one.resolve_right b
    rw [ite_eq_right (fun h => h a), ite_eq_left b] at side
    rw [a, UInt64.zero_add] at raw
    exact ⟨side, raw⟩

theorem marginNat_none (t : Impl.Settle.Terms) (s : Impl.Settle.Side) (bps : UInt64) :
    Settle.marginNat t s 0 bps = 0 := by
  unfold Settle.marginNat
  rw [ite_eq_left rfl]

/-- What a side is worth to a record on it, in either market. -/
theorem contracts_on {l : Rec.Leg} {m : Rec.Market} {s : Impl.Settle.Side} (raw : l.rawBasis = 0 ∨
    (sideUnits l m = s.units ∧ sideContracts l m = s.contracts)) :
    contracts l m = worth s.units.toNat s.contracts.toNat l.rawBasis.toNat := by
  rw [contracts_is]
  rcases raw with z | ⟨a, b⟩
  · rw [z, show (0 : UInt64).toNat = 0 from rfl, TakeoverPiece.worth_zero, TakeoverPiece.worth_zero]
  · rw [a, b]

/-- Both positions are parts of the side on which both stand. -/
theorem parts_of {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (side : UInt8)
    (on : side = SIDE_LONG ∨ side = SIDE_SHORT) (hx : h.x.side = side) (hy : h.y.side = SIDE_FLAT ∨ h.y.side = side)
    (ty : Tidy h.y) : h.y.rawBasis.toNat + h.x.rawBasis.toNat ≤
      (if side = SIDE_LONG then h.m.rawBasisLong else h.m.rawBasisShort).toNat := by
  have sums := sane.1 [h.taker, h.loser] (by simpa using done.two.symm) (fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact done.records.2.1
    · rw [List.mem_singleton.mp hp]
      exact done.records.1) h.market done.records.2.2
  have one (p : Pubkey) (is : PortfolioOf h.before h.pid h.dex p) (k : UInt8) (ne : k ≠ SIDE_FLAT) :
      (((positions h.before p).filter (·.market = h.market)).map (Positions.units k)).sum =
        Positions.units k (positionAt h.before p h.market) := by
    change ((legsIn h.before p h.market).map (Positions.units k)).sum = _
    unfold positionAt
    rcases TradeDone.one_record (k := h.market) sane is with e | ⟨l, e, -, -⟩
    · rw [e]
      have : Positions.units k noPosition = 0 := by
        unfold Positions.units
        rw [ite_eq_right (fun e => ne (e.symm.trans rfl))]
      exact this.symm
    · rw [e]
      simp
  have units (k : UInt8) (e : side = k) (ne : k ≠ SIDE_FLAT) :
      heldIn h.before [h.taker, h.loser] h.market (Positions.units k) = h.y.rawBasis.toNat + h.x.rawBasis.toNat := by
    unfold heldIn
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [one _ done.records.2.1 k ne, one _ done.records.1 k ne]
    change Positions.units k h.y + Positions.units k h.x = _
    unfold Positions.units
    rw [ite_eq_left (hx.trans e)]
    rcases hy with f | f
    · rw [ite_eq_right (fun g => ne (g.symm.trans f)), ty.empty.mp f]
      rfl
    · rw [ite_eq_left (f.trans e)]
  rcases on with e | e
  · rw [ite_eq_left e, ← units _ e (by decide)]
    exact sums.1
  · rw [ite_eq_right (by rw [e]; decide), ← units _ e (by decide)]
    exact sums.2.1

theorem seen {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains : UInt64} {o : Output}
    {b : Between} (op : Opened h gains o b) :
    Now h.x' o.x ∧ Now h.y' o.y ∧ Amounts h b ∧ ∃ s s' took added, Seen h s s' b.qty took added b.fee ∧
      b.fee.toNat = min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
        (h.x.lockedMm.toNat * took.toNat / h.x.rawBasis.toNat) := by
  have tx : Tidy h.x := tidy sane done.records.1 _
  have ty : Tidy h.y := tidy sane done.records.2.1 _
  have ex : read h.before h.loser h.market = positionOf h.x := read_is _ _ _
  have ey : read h.before h.taker h.market = positionOf h.y := read_is _ _ _
  obtain ⟨one, -, -, -, ⟨s', took, added, hand, moved, few1, few2, fee⟩, loser, taker⟩ := op.facts
  have same := op.steps.sameSide
  have ux := units_of tx
  have uy := units_of ty
  unfold inputOf at one hand moved fee loser taker same
  dsimp only at one hand moved fee loser taker same
  rw [ex] at one hand moved fee loser same
  rw [ey] at hand taker same
  rw [ux] at moved fee
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  have some : h.x.side ≠ SIDE_FLAT := fun e => by
    apply one
    unfold positionOf
    simp only [e, d.1, d.2.1, ite_false]
  have am := amounts op tx some
  have raw : h.x.rawBasis ≠ 0 := fun e => some (tx.empty.mpr e)
  -- both positions afterwards: only the lock was filled up
  have ox := loser.same
  have oy := taker.same
  have px := hand.placed b.x (by simp)
  have py := hand.placed b.y (by simp)
  have empty (y z : Position) (e : z = { y with lock := z.lock }) (le : z.lock.toNat ≤ y.mm.toNat)
      (mm : y.mm.toNat = Settle.marginNat { termsOf h.m with feeBps := 0 }.toTerms
        (TradeFill.sideOf o.m y.long y.short) (y.long + y.short) (termsOf h.m).mmBps)
      (im : y.im.toNat = Settle.marginNat { termsOf h.m with feeBps := 0 }.toTerms
        (TradeFill.sideOf o.m y.long y.short) (y.long + y.short) (termsOf h.m).imBps) :
      z.long + z.short = 0 → z.mm = 0 ∧ z.im = 0 ∧ z.lock = 0 := fun none_ => by
    have e1 : z.long = y.long := by rw [e]
    have e2 : z.short = y.short := by rw [e]
    have e3 : z.mm = y.mm := by rw [e]
    have e4 : z.im = y.im := by rw [e]
    rw [e1, e2] at none_
    rw [none_, marginNat_none] at mm im
    exact ⟨e3.trans (UInt64.toNat_inj.mp mm), e4.trans (UInt64.toNat_inj.mp im), UInt64.toNat_inj.mp (by
      rw [show (0 : UInt64).toNat = 0 from rfl]
      omega)⟩
  have marketAfter : h.m' = marketWith h.m o.m := op.market.2
  have xl : o.x.long = b.x.long ∧ o.x.short = b.x.short := by rw [ox]; exact ⟨rfl, rfl⟩
  have yl : o.y.long = b.y.long ∧ o.y.short = b.y.short := by rw [oy]; exact ⟨rfl, rfl⟩
  have enough := moved.enough
  have feeIs : b.fee.toNat = min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
      (h.x.lockedMm.toNat * took.toNat / h.x.rawBasis.toNat) := by
    rw [am.qty]
    exact fee
  have sub := Settle.sub_toNat enough
  have takesSome : 0 < added.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp op.facts.qty.2.2
    rw [show (0 : UInt64).toNat = 0 from rfl] at this
    omega
  by_cases l : h.x.side = SIDE_LONG
  · have pos : (positionOf h.x).long = h.x.rawBasis ∧ (positionOf h.x).short = 0 := by
      unfold positionOf
      simp only [l, d.2.2.2, ite_true, ite_false, and_self]
    have flatY : (positionOf h.y).short = 0 := same.1.resolve_left (by rw [pos.1]; exact raw)
    have hy : h.y.side = SIDE_FLAT ∨ h.y.side = SIDE_LONG := by
      rcases ty.side with e | e | e
      · exact .inl e
      · exact .inr e
      · refine .inl (ty.empty.mpr ?_)
        unfold positionOf at flatY
        simpa only [e, ite_true] using flatY
    have longY : (positionOf h.y).long = h.y.rawBasis := by rw [← uy, flatY, UInt64.add_zero]
    have sides := hand.sides
    rw [ite_eq_left (by dsimp only; rw [pos.1]; exact raw)] at sides
    dsimp only at sides
    obtain ⟨m1, m2, x1, x2, y1, y2⟩ := sides
    rw [pos.1] at x1
    rw [longY] at y1
    have at_ : sideAt (bookOf h.m) (positionOf h.x) = (bookOf h.m).long := by
      unfold sideAt
      rw [ite_eq_left (by rw [pos.1]; exact raw)]
    rw [at_] at moved
    have both := parts_of done sane SIDE_LONG (.inl rfl) l hy ty
    rw [ite_eq_left rfl] at both
    have top := (bookOf h.m).long.units.toNat_lt
    have both' : h.y.rawBasis.toNat + h.x.rawBasis.toNat ≤ (bookOf h.m).long.units.toNat := both
    have sum := Settle.add_toNat (a := h.y.rawBasis) (b := added) (by omega)
    have nx : Now h.x' o.x := now op.loser.here (.inr (xl.2.trans x2)) (empty _ _ ox loser.lock.2.1 px.2.1 px.2.2)
    have ny : Now h.y' o.y := now op.taker.here (.inr (yl.2.trans y2)) (empty _ _ oy taker.lock.2.1 py.2.1 py.2.2)
    have rx : h.x'.rawBasis = h.x.rawBasis - took := by rw [nx.numbers.1, xl.1, xl.2, x1, x2, UInt64.add_zero]
    have ry : h.y'.rawBasis = h.y.rawBasis + added := by rw [ny.numbers.1, yl.1, yl.2, y1, y2, UInt64.add_zero]
    have someY : h.y'.rawBasis ≠ 0 := fun e => by
      rw [ry] at e
      rw [e, show (0 : UInt64).toNat = 0 from rfl] at sum
      omega
    have onLong {q : Rec.Leg} (e : q.side = SIDE_LONG) : sideUnits q h.m' = s'.units ∧
        sideContracts q h.m' = s'.contracts := by
      unfold sideUnits sideContracts
      rw [marketAfter, e]
      exact ⟨by rw [← m1]; rfl, by rw [← m1]; rfl⟩
    have wasLong {q : Rec.Leg} (e : q.side = SIDE_LONG) : sideUnits q h.m = (bookOf h.m).long.units ∧
        sideContracts q h.m = (bookOf h.m).long.contracts := by
      unfold sideUnits sideContracts
      rw [e]
      exact ⟨rfl, rfl⟩
    have sX : h.x'.rawBasis ≠ 0 → h.x'.side = SIDE_LONG := fun e =>
      ((raw_side nx (.inr (xl.2.trans x2))).1 (by rw [xl.1, x1, ← rx]; exact e)).1
    have sY : h.y'.side = SIDE_LONG :=
      ((raw_side ny (.inr (yl.2.trans y2))).1 (by rw [yl.1, y1, ← ry]; exact someY)).1
    refine ⟨nx, ny, am, (bookOf h.m).long, s', took, added, ⟨some, moved, ⟨few1, few2⟩, am.qty.symm, ?_, ?_, ?_, ?_,
      ?_, ?_, both', nx.tidy, ny.tidy, ?_, sY.trans l.symm, ?_⟩, feeIs⟩
    · exact contracts_on (.inr (wasLong l))
    · rw [contracts_on (s := s') ((Classical.em (h.x'.rawBasis = 0)).imp_right fun e =>
        onLong (sX e)), rx, sub]
    · exact contracts_on (hy.imp ty.empty.mp fun e => wasLong e)
    · rw [contracts_on (s := s') (.inr (onLong sY)), ry, sum]
    · rw [rx, sub]
      omega
    · rw [ry, sum]
    · split
      · rename_i e
        exact nx.tidy.empty.mpr e
      · rename_i e
        exact (sX e).trans l.symm
    · rw [l]
      exact hy
  · have sh : h.x.side = SIDE_SHORT := (tx.side.resolve_left some).resolve_left l
    have pos : (positionOf h.x).long = 0 ∧ (positionOf h.x).short = h.x.rawBasis := by
      unfold positionOf
      simp only [sh, d.2.2.1, ite_true, ite_false, and_self]
    have flatY : (positionOf h.y).long = 0 := same.2.resolve_left (by rw [pos.2]; exact raw)
    have hy : h.y.side = SIDE_FLAT ∨ h.y.side = SIDE_SHORT := by
      rcases ty.side with e | e | e
      · exact .inl e
      · refine .inl (ty.empty.mpr ?_)
        unfold positionOf at flatY
        simpa only [e, ite_true] using flatY
      · exact .inr e
    have shortY : (positionOf h.y).short = h.y.rawBasis := by rw [← uy, flatY, UInt64.zero_add]
    have sides := hand.sides
    rw [ite_eq_right (by dsimp only; rw [pos.1]; exact fun e => e rfl)] at sides
    dsimp only at sides
    obtain ⟨m1, m2, x1, x2, y1, y2⟩ := sides
    rw [pos.2] at x1
    rw [shortY] at y1
    have at_ : sideAt (bookOf h.m) (positionOf h.x) = (bookOf h.m).short := by
      unfold sideAt
      rw [ite_eq_right (by rw [pos.1]; exact fun e => e rfl)]
    rw [at_] at moved
    have both := parts_of done sane SIDE_SHORT (.inr rfl) sh hy ty
    rw [ite_eq_right d.2.2.1] at both
    have top := (bookOf h.m).short.units.toNat_lt
    have both' : h.y.rawBasis.toNat + h.x.rawBasis.toNat ≤ (bookOf h.m).short.units.toNat := both
    have sum := Settle.add_toNat (a := h.y.rawBasis) (b := added) (by omega)
    have nx : Now h.x' o.x := now op.loser.here (.inl (xl.1.trans x2)) (empty _ _ ox loser.lock.2.1 px.2.1 px.2.2)
    have ny : Now h.y' o.y := now op.taker.here (.inl (yl.1.trans y2)) (empty _ _ oy taker.lock.2.1 py.2.1 py.2.2)
    have rx : h.x'.rawBasis = h.x.rawBasis - took := by rw [nx.numbers.1, xl.1, xl.2, x1, x2, UInt64.zero_add]
    have ry : h.y'.rawBasis = h.y.rawBasis + added := by rw [ny.numbers.1, yl.1, yl.2, y1, y2, UInt64.zero_add]
    have someY : h.y'.rawBasis ≠ 0 := fun e => by
      rw [ry] at e
      rw [e, show (0 : UInt64).toNat = 0 from rfl] at sum
      omega
    have onShort {q : Rec.Leg} (e : q.side = SIDE_SHORT) : sideUnits q h.m' = s'.units ∧
        sideContracts q h.m' = s'.contracts := by
      unfold sideUnits sideContracts
      rw [marketAfter, e]
      exact ⟨by rw [← m1]; rfl, by rw [← m1]; rfl⟩
    have wasShort {q : Rec.Leg} (e : q.side = SIDE_SHORT) : sideUnits q h.m = (bookOf h.m).short.units ∧
        sideContracts q h.m = (bookOf h.m).short.contracts := by
      unfold sideUnits sideContracts
      rw [e]
      exact ⟨rfl, rfl⟩
    have sX : h.x'.rawBasis ≠ 0 → h.x'.side = SIDE_SHORT := fun e =>
      ((raw_side nx (.inl (xl.1.trans x2))).2 (by rw [xl.2, x1, ← rx]; exact e)).1
    have sY : h.y'.side = SIDE_SHORT :=
      ((raw_side ny (.inl (yl.1.trans y2))).2 (by rw [yl.2, y1, ← ry]; exact someY)).1
    refine ⟨nx, ny, am, (bookOf h.m).short, s', took, added, ⟨some, moved, ⟨few1, few2⟩, am.qty.symm, ?_, ?_, ?_, ?_,
      ?_, ?_, both', nx.tidy, ny.tidy, ?_, sY.trans sh.symm, ?_⟩, feeIs⟩
    · exact contracts_on (.inr (wasShort sh))
    · rw [contracts_on (s := s') ((Classical.em (h.x'.rawBasis = 0)).imp_right fun e =>
        onShort (sX e)), rx, sub]
    · exact contracts_on (hy.imp ty.empty.mp fun e => wasShort e)
    · rw [contracts_on (s := s') (.inr (onShort sY)), ry, sum]
    · rw [rx, sub]
      omega
    · rw [ry, sum]
    · split
      · rename_i e
        exact nx.tidy.empty.mpr e
      · rename_i e
        exact (sX e).trans sh.symm
    · rw [sh]
      exact hy

end Percolator.Core.Proofs.TakeoverDone
