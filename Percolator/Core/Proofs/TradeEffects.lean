import Percolator.Core.Proofs.PortfolioAmounts
import Percolator.Core.Proofs.TradeBatch
import Percolator.Core.Proofs.TradeCredit
import Percolator.Core.Proofs.TradeMoney
import Percolator.Core.Proofs.TradeSides
import Percolator.Core.Proofs.Share

/-!
# What an accepted fill did (on the calculation)

Each theorem starts from `fill` succeeding and speaks of its results only. Whoever relates the program to the
calculation supplies that the accounts after the call hold these results, and gets the sentences.
-/
namespace Percolator.Core.Proofs.TradeEffects

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle
open Percolator.Core.Impl (TradeBook.book)
open Percolator.Core.Impl.TradeMoney (Split split Split.charged Split.takenOff Money)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeBook (bookBoth_ok payGains_iff pays)
open Percolator.Core.Proofs.TradeStep (feeOf priceDiff)
open Percolator.Core.Proofs.TradeMoney (split_ok)
open Percolator.Core.Proofs.TradeSides (Moved move_ok)
open Percolator.Core.Proofs.TradeSides renaming worth → shareOf
open Percolator.Core.Proofs.TradeFill (Filled Placed fill_ok)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TradeWorks (lossOf)
open Percolator.Core.Proofs.TradePurse
open Percolator.Core.Proofs.TradeBatch (Fits)
open Percolator.Core.Proofs.TradeBook (payGains_iff)
open Percolator.Core.Proofs.Portfolio (collect_flows payGains_exact)
open Percolator.Core.Proofs.TradeCredit (gainOf book_trader booked_owed)
open Percolator.Core.Proofs.CreditSafe

/-! ### Positions and open interest (2, 7) -/

/-- The contracts that `units` of a side are worth. -/
def heldOf (s : Side) (units : UInt64) : Nat := shareOf s.units.toNat s.contracts.toNat units.toNat

/-- A position in contracts: positive is long, negative is short. -/
def position (m : Book) (a : Position) : Int := (heldOf m.long a.long : Int) - heldOf m.short a.short

/-- What a sound market says of its sides and of two positions in them. -/
structure Sound (m : Book) (a b : Position) : Prop where
  cut : m.long.contracts ≤ m.long.units ∧ m.short.contracts ≤ m.short.units
  oneSide : (a.long = 0 ∨ a.short = 0) ∧ (b.long = 0 ∨ b.short = 0)
  within : a.long.toNat + b.long.toNat ≤ m.long.units.toNat ∧ a.short.toNat + b.short.toNat ≤ m.short.units.toNat

/-- No liquidation has cut a side. -/
def Uncut (m : Book) : Prop := m.long.contracts = m.long.units ∧ m.short.contracts = m.short.units

theorem heldOf_zero (s : Side) : heldOf s 0 = 0 := by
  unfold heldOf shareOf
  split
  · rfl
  · rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div]

theorem adds_nothing {s s' : Side} {had held removes taken added : UInt64}
    (h : (move s had held removes 0).eval = .ok (s', taken, added)) : added = 0 := by
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨added', h1, _, -, _, -, _, -, _, -, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  rw [Scalar.eval_ite, decide_eq_true (Or.inl trivial)] at h1
  exact (Except.ok.inj h1).symm

/-- One trader `u` adds on the side `s` while the other, who has `had` there, takes off. -/
private structure Side2 (s s' : Side) (u had removes adds taken added : UInt64) : Prop where
  moved : Moved s s' had removes adds taken added
  room : u.toNat + had.toNat ≤ s.units.toNat
  none : adds = 0 → added = 0

private theorem Side2.sum {s s' : Side} {u had removes adds taken added : UInt64}
    (h : Side2 s s' u had removes adds taken added) :
    (u + added).toNat = u.toNat + added.toNat ∧ (had - taken).toNat = had.toNat - taken.toNat := by
  have e := h.moved.units
  have t := h.moved.enough
  have small := h.moved.small
  have r := h.room
  have top : MAX_RAW.toNat < 2 ^ 63 := by decide
  rw [UInt64.le_iff_toNat_le] at small
  exact ⟨add_toNat (by omega), sub_toNat t⟩

/-- One trader's change: what they add on one side and take off the other, each rounded at most once. -/
private theorem change {t s t' s' : Side} {u had mine held : UInt64} {removesT addsT takenT addedT : UInt64}
    {removesS addsS takenS addedS : UInt64}
    -- the trader adds on side `t` (where the other trader has `had`) and takes off side `s` (where they have `held`)
    (add : Side2 t t' u had removesT addsT takenT addedT)
    (off : Side2 s s' mine held removesS addsS takenS addedS)
    (one : u = 0 ∨ held = 0) (most : removesS.toNat ≤ shareOf s.units.toNat s.contracts.toNat held.toNat)
    (turn : 0 < addsT.toNat → removesS.toNat = shareOf s.units.toNat s.contracts.toNat held.toNat) :
    ∃ e : Int, (heldOf t' (u + addedT) : Int) - heldOf s' (held - takenS) =
        (heldOf t u : Int) - heldOf s held + addsT.toNat + removesS.toNat + e ∧ -1 ≤ e ∧ e ≤ 1 ∧
      (t.contracts = t.units → s.contracts = s.units → e = 0) := by
  have su := add.sum.1
  have ss := off.sum.2
  have a := add.moved.adder u.toNat add.room
  have r := off.moved.remover
  dsimp only at a r
  unfold heldOf
  rw [su, ss]
  refine ⟨((shareOf t'.units.toNat t'.contracts.toNat (u.toNat + addedT.toNat) : Int) -
        shareOf t.units.toNat t.contracts.toNat u.toNat - addsT.toNat) +
      (shareOf s.units.toNat s.contracts.toNat held.toNat - shareOf s'.units.toNat s'.contracts.toNat
        (held.toNat - takenS.toNat) - removesS.toNat), by omega, ?_⟩
  have zero (x : Side) : shareOf x.units.toNat x.contracts.toNat 0 = 0 := by
    have := heldOf_zero x
    exact this
  have z : (0 : UInt64).toNat = 0 := rfl
  have both : -1 ≤ (((shareOf t'.units.toNat t'.contracts.toNat (u.toNat + addedT.toNat) : Int) -
          shareOf t.units.toNat t.contracts.toNat u.toNat - addsT.toNat) +
        (shareOf s.units.toNat s.contracts.toNat held.toNat - shareOf s'.units.toNat s'.contracts.toNat
          (held.toNat - takenS.toNat) - removesS.toNat)) ∧
      (((shareOf t'.units.toNat t'.contracts.toNat (u.toNat + addedT.toNat) : Int) -
          shareOf t.units.toNat t.contracts.toNat u.toNat - addsT.toNat) +
        (shareOf s.units.toNat s.contracts.toNat held.toNat - shareOf s'.units.toNat s'.contracts.toNat
          (held.toNat - takenS.toNat) - removesS.toNat)) ≤ 1 := by
    rcases one with rfl | rfl
    · by_cases adds : addsT = 0
      · have none := add.none adds
        subst none adds
        simp only [z, Nat.add_zero, zero] at a r ⊢
        omega
      have whole := turn (Nat.pos_of_ne_zero fun e => adds (UInt64.toNat_inj.mp e))
      have gone := off.moved.all whole
      have left : held.toNat - takenS.toNat = 0 := by
        rw [gone]
        exact Nat.sub_self _
      simp only [z, left, Nat.zero_add, zero] at a r ⊢
      omega
    · have r0 : removesS.toNat = 0 := by
        rw [z, zero] at most
        omega
      simp only [z, Nat.zero_sub, Nat.zero_add, zero, r0] at a r ⊢
      omega
  refine ⟨both.1, both.2, fun ut us => ?_⟩
  obtain ⟨t1, -, t3⟩ := add.moved.uncut ut
  obtain ⟨s1, s2, -⟩ := off.moved.uncut us
  have te := add.moved.units
  have se := off.moved.units
  have exact_ (U C x : Nat) (h : U ≤ C) : shareOf U C x = x := ite_eq_left h
  have utn := congrArg UInt64.toNat ut
  have usn := congrArg UInt64.toNat us
  have t1n := congrArg UInt64.toNat t1
  have s1n := congrArg UInt64.toNat s1
  have added := congrArg UInt64.toNat t3
  have taken := congrArg UInt64.toNat s2
  rw [exact_ _ _ _ (by omega), exact_ _ _ _ (by omega), exact_ _ _ _ (by omega), exact_ _ _ _ (by omega), added, taken]
  have := off.moved.enough
  have : takenS.toNat ≤ held.toNat := this
  have : removesS.toNat ≤ held.toNat := by omega
  omega

/-- The parts of the split, for both traders. -/
theorem split_parts (qty short long : UInt64) (buyer : Bool) : let s := split qty short long
    (s.charged buyer).toNat + (s.takenOff buyer).toNat = qty.toNat ∧
    (s.takenOff buyer).toNat ≤ (if buyer then short else long).toNat ∧
    (0 < (s.charged buyer).toNat → (s.takenOff buyer).toNat = (if buyer then short else long).toNat) := by
  intro s
  obtain ⟨c, o, sum⟩ := split_ok qty short long
  have takes : s.buyerTakes = decide (s.closes < long) := rfl
  have opens : s.opens = qty - s.closes - s.over := rfl
  replace c : s.closes.toNat = min qty.toNat (min short.toNat long.toNat) := c
  replace o : s.over.toNat = min (qty.toNat - s.closes.toNat) (max short.toNat long.toNat - s.closes.toNat) := o
  replace sum : s.closes.toNat + s.over.toNat + s.opens.toNat = qty.toNat := sum
  have q := qty.toNat_lt
  have charged : (s.charged buyer).toNat = s.opens.toNat + if buyer = s.buyerTakes then s.over.toNat else 0 := by
    unfold Split.charged
    split
    · rw [add_toNat (by omega)]
    · rw [UInt64.add_zero, Nat.add_zero]
  have off : (s.takenOff buyer).toNat = s.closes.toNat + if buyer = s.buyerTakes then 0 else s.over.toNat := by
    unfold Split.takenOff
    split
    · rw [UInt64.add_zero, Nat.add_zero]
    · rw [add_toNat (by omega)]
  rw [charged, off, takes]
  by_cases lt : s.closes < long
  · have l := UInt64.lt_iff_toNat_lt.mp lt
    rw [decide_eq_true lt]
    cases buyer <;> simp only [reduceCtorEq, ite_false, ite_true] <;> omega
  · have l : long.toNat ≤ s.closes.toNat := Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr lt)
    rw [decide_eq_false lt]
    cases buyer <;> simp only [reduceCtorEq, ite_false, ite_true] <;> omega

/-- What one trader takes off and what the other adds differ by what both closed and what was opened (7). -/
private theorem split_cross (qty short long : UInt64) (buyer : Bool) : let s := split qty short long
    (s.takenOff (!buyer)).toNat + s.opens.toNat = s.closes.toNat + (s.charged buyer).toNat := by
  intro s
  obtain ⟨-, -, sum⟩ := split_ok qty short long
  replace sum : s.closes.toNat + s.over.toNat + s.opens.toNat = qty.toNat := sum
  have q := qty.toNat_lt
  unfold Split.charged Split.takenOff
  cases buyer <;> cases s.buyerTakes <;>
    simp only [Bool.not_true, Bool.not_false, reduceCtorEq, ite_false, ite_true, UInt64.add_zero] <;>
    (try rw [add_toNat (a := s.closes) (b := s.over) (by omega)]) <;>
    (try rw [add_toNat (a := s.opens) (b := s.over) (by omega)]) <;> omega

/-- **Positions move by the quantity** (2), at most 1 off in a cut market, and **open interest** changes by what was
    opened minus what both sides closed (7). -/
theorem moves {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    ∃ closes opens : Nat, closes + opens ≤ o.qty.toNat ∧
      closes = min o.qty.toNat (min (heldOf m.short a.short) (heldOf m.long b.long)) ∧
      opens = o.qty.toNat - closes -
        min (o.qty.toNat - closes) (max (heldOf m.short a.short) (heldOf m.long b.long) - closes) ∧
      m'.long.contracts.toNat + closes = m.long.contracts.toNat + opens ∧
      m'.short.contracts.toNat + closes = m.short.contracts.toNat + opens ∧
      ∃ e f : Int, position m' a' = position m a + o.qty.toNat + e ∧ position m' b' = position m b - o.qty.toNat + f ∧
        -1 ≤ e ∧ e ≤ 1 ∧ -1 ≤ f ∧ f ≤ 1 ∧ (Uncut m → e = 0 ∧ f = 0) := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, -, mvL, mvS, -, -, -, -,
    pa, pb, -⟩ := (fill_ok h).parts
  obtain ⟨c, ov, sum⟩ := split_ok o.qty heldShort heldLong
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  dsimp only at bt bf c ov sum
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have movedL : Moved m.long m'.long b.long ((split o.qty heldShort heldLong).takenOff false)
      ((split o.qty heldShort heldLong).charged true) sold bought :=
    move_ok sound.cut.1 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.1; omega)) hl
      (UInt64.le_iff_toNat_le.mpr bf.2.1) mvL
  have movedS : Moved m.short m'.short a.short ((split o.qty heldShort heldLong).takenOff true)
      ((split o.qty heldShort heldLong).charged false) covered shorted :=
    move_ok sound.cut.2 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.2; omega)) hs
      (UInt64.le_iff_toNat_le.mpr bt.2.1) mvS
  have none (s s' : Side) (had held removes adds taken added : UInt64)
      (h : (move s had held removes adds).eval = .ok (s', taken, added)) (z : adds = 0) : added = 0 := by
    subst z
    exact adds_nothing h
  -- the buyer adds long and takes off short; the seller the other way round
  have buyerL : Side2 m.long m'.long a.long b.long _ _ sold bought :=
    ⟨movedL, sound.within.1, none _ _ _ _ _ _ _ _ mvL⟩
  have buyerS : Side2 m.short m'.short b.short a.short _ _ covered shorted :=
    ⟨movedS, by have := sound.within.2; omega, none _ _ _ _ _ _ _ _ mvS⟩
  obtain ⟨e, buyer, e1, e2, eu⟩ := change (held := a.short) buyerL buyerS
    (sound.oneSide.1.symm.imp_right id |>.symm) (by rw [← hs]; exact bt.2.1)
    (fun x => by
      rw [← hs]
      exact bt.2.2 x)
  obtain ⟨f, seller, f1, f2, fu⟩ := change (t := m.short) (s := m.long) (u := b.short) (held := b.long)
    (t' := m'.short) (s' := m'.long) (had := a.short) (mine := a.long)
    (addsT := (split o.qty heldShort heldLong).charged false) (addedT := shorted) (takenT := covered)
    (removesT := (split o.qty heldShort heldLong).takenOff true)
    (removesS := (split o.qty heldShort heldLong).takenOff false) (takenS := sold) (addedS := bought)
    (addsS := (split o.qty heldShort heldLong).charged true)
    ⟨movedS, by have := sound.within.2; omega, none _ _ _ _ _ _ _ _ mvS⟩
    ⟨movedL, by have := sound.within.1; omega, none _ _ _ _ _ _ _ _ mvL⟩
    sound.oneSide.2.symm (by rw [← hl]; exact bf.2.1)
    (fun x => by
      rw [← hl]
      exact bf.2.2 x)
  have longs := movedL.contracts
  have shorts := movedS.contracts
  refine ⟨(split o.qty heldShort heldLong).closes.toNat, (split o.qty heldShort heldLong).opens.toNat, by omega,
    by rw [c, hs, hl]; rfl, ?_, ?_, ?_, e, -f, ?_, ?_, e1, e2, by omega, by omega, fun u => ?_⟩
  · have ov' : (split o.qty heldShort heldLong).over.toNat =
        min (o.qty.toNat - (split o.qty heldShort heldLong).closes.toNat)
          (max heldShort.toNat heldLong.toNat - (split o.qty heldShort heldLong).closes.toNat) := ov
    have hs' : heldOf m.short a.short = heldShort.toNat := by unfold heldOf; exact hs.symm
    have hl' : heldOf m.long b.long = heldLong.toNat := by unfold heldOf; exact hl.symm
    rw [hs', hl']
    have opens : (split o.qty heldShort heldLong).opens.toNat = o.qty.toNat -
        (split o.qty heldShort heldLong).closes.toNat - (split o.qty heldShort heldLong).over.toNat := by omega
    rw [opens, ov']
  · have := split_cross o.qty heldShort heldLong true
    simp only [Bool.not_true] at this
    omega
  · have := split_cross o.qty heldShort heldLong false
    simp only [Bool.not_false] at this
    omega
  · have := bt.1
    unfold position
    rw [pa.units.1, pa.units.2]
    omega
  · have := bf.1
    unfold position
    rw [pb.units.1, pb.units.2]
    omega
  · exact ⟨eu u.1 u.2, by rw [fu u.2 u.1]; rfl⟩

/-- How the two sides of the market moved: each had one of the two take off and the other add. -/
theorem sides_moved {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    (∃ removes adds taken added : UInt64, Moved m.long m'.long b.long removes adds taken added) ∧
    ∃ removes adds taken added : UInt64, Moved m.short m'.short a.short removes adds taken added := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, -, mvL, mvS, -, -, -, -,
    -, -, -⟩ := (fill_ok h).parts
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  exact ⟨⟨_, _, _, _, move_ok sound.cut.1 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.1; omega)) hl
      (UInt64.le_iff_toNat_le.mpr bf.2.1) mvL⟩,
    _, _, _, _, move_ok sound.cut.2 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.2; omega)) hs
      (UInt64.le_iff_toNat_le.mpr bt.2.1) mvS⟩

/-- Each of the two stands on at most one side afterwards. -/
theorem one_side_after {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    (a'.long = 0 ∨ a'.short = 0) ∧ (b'.long = 0 ∨ b'.short = 0) := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, -, mvL, mvS, -, -, -, -,
    pa, pb, -⟩ := (fill_ok h).parts
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have movedL : Moved m.long m'.long b.long ((split o.qty heldShort heldLong).takenOff false)
      ((split o.qty heldShort heldLong).charged true) sold bought :=
    move_ok sound.cut.1 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.1; omega)) hl
      (UInt64.le_iff_toNat_le.mpr bf.2.1) mvL
  have movedS : Moved m.short m'.short a.short ((split o.qty heldShort heldLong).takenOff true)
      ((split o.qty heldShort heldLong).charged false) covered shorted :=
    move_ok sound.cut.2 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.2; omega)) hs
      (UInt64.le_iff_toNat_le.mpr bt.2.1) mvS
  have zero (x : UInt64) (e : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp e
  have nothing (x : UInt64) (le : x.toNat ≤ (0 : UInt64).toNat) : (0 : UInt64) - x = 0 := by
    have : x = 0 := zero x (Nat.le_zero.mp le)
    rw [this]
    rfl
  have adds_none {s s' : Side} {had held removes adds taken added : UInt64}
      (h : (move s had held removes adds).eval = .ok (s', taken, added)) (z : adds = 0) : added = 0 := by
    subst z
    exact adds_nothing h
  constructor
  · rw [pa.units.1, pa.units.2]
    rcases sound.oneSide.1 with l | s
    · by_cases adds : (split o.qty heldShort heldLong).charged true = 0
      · exact .inl (by rw [l, adds_none mvL adds]; rfl)
      · have whole := bt.2.2 (Nat.pos_of_ne_zero fun e => adds (zero _ e))
        have gone := movedS.all (by rw [whole]; exact hs)
        exact .inr (by rw [gone]; exact UInt64.sub_self _)
    · refine .inr ?_
      have enough := movedS.enough
      rw [s] at enough ⊢
      exact nothing _ enough
  · rw [pb.units.1, pb.units.2]
    rcases sound.oneSide.2 with l | s
    · refine .inl ?_
      have enough := movedL.enough
      rw [l] at enough ⊢
      exact nothing _ enough
    · by_cases adds : (split o.qty heldShort heldLong).charged false = 0
      · exact .inr (by rw [s, adds_none mvS adds]; rfl)
      · have whole := bf.2.2 (Nat.pos_of_ne_zero fun e => adds (zero _ e))
        have gone := movedL.all (by rw [whole]; exact hl)
        exact .inl (by rw [gone]; exact UInt64.sub_self _)

/-! ### The money (3) -/

/-- The position of a trader as `book` sees it: the value index of the side on which they stand. -/
def indexOf (m : Book) (a : Position) : UInt64 := pick a.long m.long.k m.short.k

/-- What one fill did to the money of one trader, who stood at `a` and stands at `a'`: what the price did is `gain` or
    `loss`, and everything is in the position, in the tally as freed money, or was a debt. -/
def Kept (a a' : Position) (n : Tally) (gain loss : Nat) : Prop :=
  n.freed.toNat + a'.lock.toNat + a'.unpaid.toNat + loss = a.lock.toNat + n.debt.toNat + gain

/-- **A fill makes and loses no money** (3): for each trader it books what the price did since the last settling, and
    the buyer first. -/
theorem fill_money {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    ∃ (p1 : Pool) (x : Trader) (debt : UInt64),
      (TradeBook.book (indexOf m a) m.pool (asTrader a)).eval = .ok (p1, x, debt) ∧
      Kept a a' ta (gainOf (indexOf m a) m.pool (asTrader a)) (lossOf (indexOf m a) m.pool (asTrader a)) ∧
      Kept b b' tb (gainOf (indexOf m b) p1 (asTrader b)) (lossOf (indexOf m b) p1 (asTrader b)) := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, -, -, -, -, -, -, h10, -, -, -, -, -, -,
    pa, pb, -⟩ := (fill_ok h).parts
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  obtain ⟨p1, p2, a1, b1, h1, h2, paid⟩ := bookBoth_credit h10
  have ka := book_trader h1
  have kb := book_trader h2
  have both : x.cash.toNat + x.unpaid.toNat = a1.cash.toNat + a1.unpaid.toNat ∧
      y.cash.toNat + y.unpaid.toNat = b1.cash.toNat + b1.unpaid.toNat := by
    rcases paid with ⟨u, v, c, d⟩ | ⟨rfl, rfl, -⟩
    · rw [u, v]
      exact ⟨by simpa using c, by simpa using d⟩
    · exact ⟨rfl, rfl⟩
  have fa := pa.freed
  have fb := pb.freed
  have ua := pa.unpaid
  have ub := pb.unpaid
  have ca : (asTrader a).cash = a.lock := rfl
  have cb : (asTrader b).cash = b.lock := rfl
  rw [ca] at ka
  rw [cb] at kb
  refine ⟨p1, a1, ta.debt, h1, ?_, ?_⟩ <;> unfold Kept
  · rw [ua]
    omega
  · rw [ub]
    omega

/-- **What a fill costs** (3): each side the price difference and its own fee; the fees go to the market. -/
theorem fill_cost {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    ∃ s : Split, s = split o.qty (heldOf m.short a.short).toUInt64 (heldOf m.long b.long).toUInt64 ∧
      let price := pick o.price o.price t.mark
      (ta.pays.toNat : Int) - ta.gets.toNat = priceDiff t o.qty price + feeOf t (s.charged true) ∧
      (tb.pays.toNat : Int) - tb.gets.toNat = -priceDiff t o.qty price + feeOf t (s.charged false) ∧
      m'.fees.toNat = m.fees.toNat + feeOf t (s.charged true) + feeOf t (s.charged false) := by
  obtain ⟨heldShort, heldLong, -, -, z, -, -, -, -, hs, hl, -, -, -, -, -, -, -, paid, fees, -, -, -, -, gb, pb, -,
    gs, ps, -⟩ := (fill_ok h).parts
  have es : (heldOf m.short a.short).toUInt64 = heldShort := by
    unfold heldOf
    rw [← hs]
    exact UInt64.ofNat_toNat
  have el : (heldOf m.long b.long).toUInt64 = heldLong := by
    unfold heldOf
    rw [← hl]
    exact UInt64.ofNat_toNat
  refine ⟨_, by rw [es, el], ?_⟩
  intro price
  rw [gb, pb, gs, ps, fees]
  exact ⟨paid.buyer, paid.seller, paid.fees⟩

/-- After all fills, the free money is settled and fills up locks: nothing is lost on the way. -/
theorem purse_money {p p1 p2 : Purse} {l : List TradePurse.Fill} (w : Fits p l) (start : p.sum = ⟨0, 0, 0, 0, false⟩)
    (h1 : (addAll p l).eval = .ok p1) (h2 : p1.settled.eval = .ok p2) :
    let r := (topAll p2 (l.map (·.new))).1
    r.free.toNat + r.locked.toNat + total l (·.tally.pays) + total l (·.tally.debt) + total l (·.old.lock) =
      p.free.toNat + p.locked.toNat + total l (·.tally.freed) + total l (·.tally.gets) + total l (·.new.lock) := by
  intro r
  have s := (addAll_iff w.within).mp h1
  obtain ⟨-, -, -, e, money⟩ := settled_iff.mp h2
  have locked : p2.locked = p1.locked := by rw [e]
  have f := congrArg UInt64.toNat s.free
  have d := s.debt
  have fr := s.freed
  have g := s.gets
  have pa := s.pays
  have lo := s.locked
  rw [start] at d fr g pa
  simp only [UInt64.toNat_zero, Nat.zero_add] at d fr g pa
  have room := w.money
  have short : ∀ x ∈ l.map (·.new), x.lock ≤ x.mm := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact w.short y hy
  have l2 := congrArg UInt64.toNat locked
  have top := (topAll_ok (p := p2) short (by omega)).2.2.1
  change r.free.toNat + r.locked.toNat = _ at top
  omega

/-- **What a trade does to a trader's money** (3): cash and unpaid gains change by what the price did and by what the
    trade cost, over all markets together. Cash is free and locked money. -/
theorem trade_money {p p1 p2 : Purse} {l : List (TradePurse.Fill × Nat × Nat)} (w : Fits p (l.map (·.1)))
    (start : p.sum = ⟨0, 0, 0, 0, false⟩) (h1 : (addAll p (l.map (·.1))).eval = .ok p1)
    (h2 : p1.settled.eval = .ok p2) (kept : ∀ x ∈ l, Kept x.1.old x.1.new x.1.tally x.2.1 x.2.2) :
    let r := (topAll p2 (l.map (·.1.new))).1
    r.free.toNat + r.locked.toNat + total (l.map (·.1)) (·.new.unpaid) + total (l.map (·.1)) (·.tally.pays) +
        (l.map (·.2.2)).sum =
      p.free.toNat + p.locked.toNat + total (l.map (·.1)) (·.tally.gets) + (l.map (·.2.1)).sum := by
  intro r
  have e : r = (topAll p2 ((l.map (·.1)).map (·.new))).1 := by
    simp only [r, List.map_map, Function.comp_def]
  have m := purse_money w start h1 h2
  dsimp only at m
  rw [← e] at m
  have sum : total (l.map (·.1)) (·.tally.freed) + total (l.map (·.1)) (·.new.lock) +
        total (l.map (·.1)) (·.new.unpaid) + (l.map (·.2.2)).sum =
      total (l.map (·.1)) (·.old.lock) + total (l.map (·.1)) (·.tally.debt) + (l.map (·.2.1)).sum := by
    clear m w h1 e r
    induction l with
    | nil => rfl
    | cons x l ih =>
      have head : Kept x.1.old x.1.new x.1.tally x.2.1 x.2.2 := kept x List.mem_cons_self
      have rest := ih fun y hy => kept y (List.mem_cons_of_mem _ hy)
      unfold Kept at head
      simp only [List.map_cons, total_cons, List.sum_cons]
      omega
  omega

/-! ### Only what fits (1), and more needs all (4) -/

/-- **What an accepted fill proves of the order and the market** (1): something is traded, opening
    needs an active market, the price is near the mark unless both only close, and who opens stays within the limits. -/
theorem fill_fits {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    ∃ short long : UInt64, short.toNat = heldOf m.short a.short ∧ long.toNat = heldOf m.long b.long ∧
      let s := split o.qty short long
      let price := pick o.price o.price t.mark
      0 < o.qty ∧
      (s.closes = o.qty ∨ (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat) ≤
        t.mark.toNat * (t.imBps - t.mmBps).toNat / BPS_DEN.toNat) ∧
      (s.opens = 0 ∨ t.active = true) ∧
      (s.opens = 0 ∨ (m'.long.contracts ≤ t.maxContracts ∧ m'.short.contracts ≤ t.maxContracts ∧
        m'.long.contracts ≤ MAX_OI ∧ m'.short.contracts ≤ MAX_OI ∧
        Settle.ceilDiv (max m'.long.contracts.toNat m'.short.contracts.toNat * t.mark.toNat) POS_SCALE.toNat ≤
          MAX_MKT_NOTIONAL.toNat)) := by
  obtain ⟨heldShort, heldLong, -, -, -, -, -, -, -, hs, hl, qty, near, active, -, -, -, -, -, -, -, limits, -⟩ :=
    (fill_ok h).parts
  exact ⟨heldShort, heldLong, hs, hl, qty, near.imp_right Nat.not_lt.mp, active, limits⟩

/-- **What opens finds a contract** (1): contracts are added only on a side that has some, or that is empty. -/
theorem opens_alive {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) {short long : UInt64}
    (hs : short.toNat = heldOf m.short a.short) (hl : long.toNat = heldOf m.long b.long)
    (some : (split o.qty short long).opens ≠ 0) :
    (m.long.contracts = 0 → m.long.units = 0) ∧ (m.short.contracts = 0 → m.short.units = 0) := by
  obtain ⟨heldShort, heldLong, _, _, _, _, _, _, _, hs', hl', -, -, -, -, -, mvL, mvS, -⟩ := (fill_ok h).parts
  obtain rfl : heldShort = short := UInt64.toNat_inj.mp (hs'.trans hs.symm)
  obtain rfl : heldLong = long := UInt64.toNat_inj.mp (hl'.trans hl.symm)
  have each (buyer : Bool) : (split o.qty heldShort heldLong).charged buyer ≠ 0 := fun e => some <| by
    obtain ⟨-, -, sum⟩ := split_ok o.qty heldShort heldLong
    have q := o.qty.toNat_lt
    have z : (0 : UInt64).toNat = 0 := rfl
    refine UInt64.toNat_inj.mp ?_
    replace e := congrArg UInt64.toNat e
    unfold Split.charged at e
    split at e
    · rw [add_toNat (by omega)] at e
      omega
    · rw [UInt64.add_zero] at e
      exact e
  have adds {s s' : Side} {had held removes adds taken added : UInt64}
      (h : (move s had held removes adds).eval = .ok (s', taken, added)) (n : adds ≠ 0) (none : s.contracts = 0) :
      s.units = 0 := by
    simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
    obtain ⟨added', h1, -⟩ := h
    rw [Scalar.eval_ite] at h1
    split at h1
    · next same => exact ((of_decide_eq_true same).resolve_left n).trans none
    · have pos := (LeanSVM.Verify.DslArith.mulDivFloor_exact h1).1
      rw [none] at pos
      exact absurd pos (Nat.lt_irrefl 0)
  exact ⟨adds mvL (each true), adds mvS (each false)⟩

/-- **More needs all** (4): a trade in which a trader needs initial margin or pays more than they get works only if the
    handler said their prices are young and every maintenance lock is full; and for who needs initial margin, free and
    locked money with the credit cover the initial margin of all positions. -/
theorem more_needs_all {p : Purse} {young : Bool} {credit : UInt64} (h : (p.check young credit).eval = .ok ())
    (more : p.sum.needsInitial = true ∨ p.sum.gets.toNat < p.sum.pays.toNat) :
    young = true ∧ p.locked = p.allMm ∧
      (p.sum.needsInitial = true → p.allIm.toNat ≤ p.free.toNat + p.locked.toNat + credit.toNat) :=
  let c := (check_iff.mp h).2 more
  ⟨c.1, c.2⟩

/-! ### Only reduce never turns a position around (1) -/

/-- **Only reduce** (1): a buyer who is short at least the quantity ends without a long, and a seller who is long at
    least the quantity ends without a short. -/
theorem only_reduce {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    (o.qty.toNat ≤ heldOf m.short a.short → a'.long = 0) ∧ (o.qty.toNat ≤ heldOf m.long b.long → b'.short = 0) := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, pos, -, -, -, -, mvL, mvS, -, -,
    -, -, pa, pb,
    -⟩ := (fill_ok h).parts
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have q : 0 < o.qty.toNat := UInt64.lt_iff_toNat_lt.mp pos
  have nothing {x : UInt64} (some : o.qty.toNat ≤ x.toNat) {buyer : Bool}
      (parts : ((split o.qty heldShort heldLong).charged buyer).toNat +
          ((split o.qty heldShort heldLong).takenOff buyer).toNat = o.qty.toNat)
      (whole : 0 < ((split o.qty heldShort heldLong).charged buyer).toNat →
        ((split o.qty heldShort heldLong).takenOff buyer).toNat = x.toNat) :
      (split o.qty heldShort heldLong).charged buyer = 0 := by
    refine UInt64.toNat_inj.mp (show _ = 0 from ?_)
    omega
  constructor
  · intro some
    have z : (split o.qty heldShort heldLong).charged true = 0 := nothing (hs ▸ some) bt.1 bt.2.2
    rw [z] at mvL
    have none := adds_nothing mvL
    have flat : a.long = 0 := sound.oneSide.1.resolve_right fun e => by
      rw [e, heldOf_zero] at some
      omega
    rw [pa.units.1, none, flat]
    rfl
  · intro some
    have z : (split o.qty heldShort heldLong).charged false = 0 := nothing (hl ▸ some) bf.1 bf.2.2
    rw [z] at mvS
    have none := adds_nothing mvS
    have flat : b.short = 0 := sound.oneSide.2.resolve_left fun e => by
      rw [e, heldOf_zero] at some
      omega
    rw [pb.units.2, none, flat]
    rfl

/-! ### Settled, gains both or none, and each market pays only its own winners (5, 6, 9) -/

/-- One booking: what is owed beyond the cash is the debt, and the market's money grows by what the trader's cash
    shrinks, and by the debt, which the trader pays from free money. -/
theorem book_pool {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (TradeBook.book k p x).eval = .ok (p', x', debt)) :
    debt.toNat = lossOf k p x - x.cash.toNat ∧
    x'.cash.toNat + p'.cash.toNat + p'.insurance.toNat = x.cash.toNat + p.cash.toNat + p.insurance.toNat + debt.toNat
    := by
  have kept := (book_trader h).2
  simp only [TradeBook.book, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, -, -, f1, f2, h3, h4, rfl, rfl⟩ := settle_split h1
  have a1 := add_toNat (a := x.unpaid) (b := got) f2
  have m1 := least_toNat lost (x.unpaid + got)
  have s1 := sub_toNat (a := lost) (b := least lost (x.unpaid + got)) (by omega)
  have m2 := least_toNat (lost - least lost (x.unpaid + got)) x.cash
  have s2 := sub_toNat (a := lost - least lost (x.unpaid + got))
    (b := least (lost - least lost (x.unpaid + got)) x.cash) (by omega)
  have s3 := sub_toNat (a := x.cash) (b := least (lost - least lost (x.unpaid + got)) x.cash) (by omega)
  obtain ⟨c1, -⟩ := collect_flows h4
  obtain ⟨c2, -⟩ := collect_flows h2
  have q1 := c1.cash
  have q2 := c1.insurance
  have q3 := c2.cash
  have q4 := c2.insurance
  dsimp only at q1 q2 q3 q4 kept ⊢
  refine ⟨by omega, by omega⟩

private theorem pay_pool {inPart : Bool} {t : Terms} {p p' : Pool} {x x' : Trader} (h : (payGains inPart t p x).eval = .ok (p', x')) :
    x'.cash.toNat + p'.cash.toNat + p'.insurance.toNat = x.cash.toNat + p.cash.toNat + p.insurance.toNat ∧
    p'.owed.toNat + x.unpaid.toNat = p.owed.toNat + x'.unpaid.toNat := by
  have m := (Proofs.Settle.payGains_ok h).1
  have money := m.money
  exact ⟨by omega, m.owed⟩

/-- One booking and both payments, for both traders. -/
private theorem book_both {t : Terms} {kA kB : UInt64} {p p' : Pool} {a b a' b' : Trader} {debtA debtB : UInt64}
    (h : (Impl.TradeBook.bookBoth t kA kB p a b).eval = .ok (p', a', b', debtA, debtB)) :
    a'.cash.toNat + b'.cash.toNat + p'.cash.toNat + p'.insurance.toNat =
      a.cash.toNat + b.cash.toNat + p.cash.toNat + p.insurance.toNat + debtA.toNat + debtB.toNat ∧
    p'.owed.toNat + a.unpaid.toNat + b.unpaid.toNat = p.owed.toNat + a'.unpaid.toNat + b'.unpaid.toNat := by
  obtain ⟨p1, p2, p3, a1, b1, h1, h2, h3, h4⟩ := bookBoth_ok h
  have m1 := (book_pool h1).2
  have m2 := (book_pool h2).2
  have m3 := pay_pool h3
  have m4 := pay_pool h4
  have o1 := book_owed h1
  have o2 := book_owed h2
  exact ⟨by omega, by omega⟩

/-- Insurance stays with the market, only lent: insurance and lent insurance keep their sum, the pool and lent
    insurance are never both nonzero, and no more is lent than `bps` of the sum (as far as a field holds it),
    unless it was lent before. -/
structure Lent (bps : Nat) (p p' : Pool) : Prop where
  total : p'.insurance.toNat + p'.lent.toNat = p.insurance.toNat + p.lent.toNat
  one : p.cash = 0 ∨ p.lent = 0 → p'.cash = 0 ∨ p'.lent = 0
  most : p'.lent.toNat ≤ max p.lent.toNat (min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) * bps / 10000)

theorem Lent.refl (bps : Nat) (p : Pool) : Lent bps p p := ⟨rfl, id, Nat.le_max_left _ _⟩

theorem Lent.trans {bps : Nat} {p q r : Pool} (a : Lent bps p q) (b : Lent bps q r) : Lent bps p r := by
  refine ⟨b.total.trans a.total, fun h => b.one (a.one h), Nat.le_trans b.most ?_⟩
  rw [a.total]
  exact Nat.max_le.mpr ⟨a.most, Nat.le_max_right _ _⟩

private theorem zero_iff (u : UInt64) : u = 0 ↔ u.toNat = 0 :=
  ⟨fun h => h ▸ rfl, fun h => UInt64.toNat_inj.mp h⟩

private theorem collect_lent {bps : Nat} {p p' : Pool} {money : UInt64} (h : (collect p money).eval = .ok p') :
    Lent bps p p' := by
  have f := (collect_flows h).1
  have c := f.cash
  have i := f.insurance
  have l := f.lent
  refine ⟨by omega, fun one => ?_, Nat.le_trans (by omega) (Nat.le_max_left _ _)⟩
  simp only [zero_iff] at one ⊢
  omega

private theorem pay_lent {inPart : Bool} {t : Terms} {p p' : Pool} {x x' : Trader} (h : (payGains inPart t p x).eval = .ok (p', x')) :
    Lent t.lendBps.toNat p p' := by
  obtain ⟨limit, funds, paid, l1, l2, l3, l4, l5, -, l7⟩ :=
    (Percolator.Core.Proofs.TradeBook.payGains_iff ..).mp h
  simp only [Prod.mk.injEq] at l7
  obtain ⟨rfl, -⟩ := l7
  have cap := ((bpsFloor_eval_ok_iff ..).mp l1).2.2
  have back := Percolator.Core.Proofs.TradeBook.backing_toNat p
  have m := least_toNat paid p.cash
  have lend := sub_toNat (a := paid) (b := least paid p.cash) (by omega)
  have cash := sub_toNat (a := p.cash) (b := least paid p.cash) (by omega)
  have ins := sub_toNat (a := p.insurance) (b := paid - least paid p.cash) (by omega)
  have f := funds.toNat_lt
  have c0 := p.cash.toNat_lt
  have only : paid.toNat ≤ funds.toNat := by
    have pays := Proofs.Settle.payable_toNat inPart t.active p funds x.unpaid
    rw [← l3] at pays
    split at pays
    · rename_i can
      omega
    split at pays <;> omega
  have scaled : limit.toNat ≤ min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 := by
    rw [cap]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  have grown := add_toNat (a := p.lent) (b := paid - least paid p.cash) (by
    have := limit.toNat_lt
    have := p.lent.toNat_lt
    omega)
  refine ⟨?_, fun one => ?_, ?_⟩
  · change (p.insurance - (paid - least paid p.cash)).toNat + (p.lent + (paid - least paid p.cash)).toNat = _
    omega
  · change p.cash - least paid p.cash = 0 ∨ p.lent + (paid - least paid p.cash) = 0
    simp only [zero_iff] at one ⊢
    omega
  · change (p.lent + (paid - least paid p.cash)).toNat ≤ _
    omega

private theorem book_lent {bps : Nat} {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (Impl.TradeBook.book k p x).eval = .ok (p', x', debt)) : Lent bps p p' := by
  simp only [TradeBook.book, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, -, -, -, -, -, h4, -, -⟩ := settle_split h1
  have first : Lent bps p p1 := by
    have c := collect_lent (bps := bps) h4
    exact ⟨c.total, c.one, c.most⟩
  exact first.trans (collect_lent h2)

/-- A fill only lends insurance, within the market's limit. -/
theorem fill_lent {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) : Lent t.lendBps.toNat m.pool m'.pool := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, -, -, -, -, -, -, h10, -⟩ :=
    (fill_ok h).parts
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  obtain ⟨p1, p2, p3, a1, b1, h1, h2, h3, h4⟩ := Percolator.Core.Proofs.TradeBook.bookBoth_ok h10
  exact (book_lent h1).trans ((book_lent h2).trans ((pay_lent h3).trans (pay_lent h4)))

/-- What the market owes changes by what the two traders' unpaid gains in it change. -/
theorem fill_owed {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    m'.pool.owed.toNat + a.unpaid.toNat + b.unpaid.toNat =
      m.pool.owed.toNat + a'.unpaid.toNat + b'.unpaid.toNat := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, -, -, -, -, -, -, h10, -, -, -, -, -, -,
    pa, pb, -⟩ := (fill_ok h).parts
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  have owed := (book_both h10).2
  have ua := pa.unpaid
  have ub := pb.unpaid
  have ca : (asTrader a).unpaid = a.unpaid := rfl
  have cb : (asTrader b).unpaid = b.unpaid := rfl
  rw [ca, cb] at owed
  rw [ua, ub]
  omega

/-- A side keeps its share of units for a contract. -/
theorem fill_shared {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b)
    (long : Proofs.Share.Shared m.long.contracts.toNat m.long.units.toNat)
    (short : Proofs.Share.Shared m.short.contracts.toNat m.short.units.toNat) :
    Proofs.Share.Shared m'.long.contracts.toNat m'.long.units.toNat ∧
      Proofs.Share.Shared m'.short.contracts.toNat m'.short.units.toNat := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, -, mvL, mvS, -, -, -, -,
    -, -, -⟩ := (fill_ok h).parts
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have down (s : Side) (u held : UInt64)
      (w : held.toNat = Percolator.Core.Proofs.TradeSides.worth s.units.toNat s.contracts.toNat u.toNat) :
      held.toNat = Proofs.Portfolio.contractsDown s u := by
    rw [w]
    unfold Percolator.Core.Proofs.TradeSides.worth Proofs.Portfolio.contractsDown
    simp only [UInt64.le_iff_toNat_le]
  have wl := sound.within.1
  have ws := sound.within.2
  exact ⟨(Proofs.Share.move_keeps_share mvL long (by omega) (down _ _ _ hl)
      (UInt64.le_iff_toNat_le.mp (UInt64.le_iff_toNat_le.mpr bf.2.1))).1,
    (Proofs.Share.move_keeps_share mvS short (by omega) (down _ _ _ hs)
      (UInt64.le_iff_toNat_le.mp (UInt64.le_iff_toNat_le.mpr bt.2.1))).1⟩

/-- **Gains: both or none** (6). After the booking the market has paid both traders' gains in it in full, or neither;
    what it owes is what its traders have not been paid. -/
theorem fill_gains {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    ∃ (p1 : Pool) (x : Trader) (debt : UInt64),
      (TradeBook.book (indexOf m a) m.pool (asTrader a)).eval = .ok (p1, x, debt) ∧
      ((a'.unpaid = 0 ∧ b'.unpaid = 0) ∨
        (a'.unpaid.toNat = gainOf (indexOf m a) m.pool (asTrader a) ∧
          b'.unpaid.toNat = gainOf (indexOf m b) p1 (asTrader b))) ∧
      m'.pool.owed.toNat + a.unpaid.toNat + b.unpaid.toNat =
        m.pool.owed.toNat + a'.unpaid.toNat + b'.unpaid.toNat := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, -, -, -, -, -, -, h10, -, -, -, -, -, -,
    pa, pb, -⟩ := (fill_ok h).parts
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  have owed := (book_both h10).2
  obtain ⟨p1, p2, a1, b1, h1, h2, paid⟩ := bookBoth_credit h10
  refine ⟨p1, a1, ta.debt, h1, ?_, ?_⟩
  · rw [pa.unpaid, pb.unpaid]
    rcases paid with ⟨u, v, -⟩ | ⟨rfl, rfl, -⟩
    · exact .inl ⟨u, v⟩
    · exact .inr ⟨(book_trader h1).1, (book_trader h2).1⟩
  · rw [pa.unpaid, pb.unpaid]
    exact owed

/-- **No trade with a hidden loss** (5): the debt that the purse has to pay from free money is the loss that the
    position's own lock does not cover, and the position comes out settled: at the side's value index, with margins at
    the mark, and locked no more than the maintenance margin. -/
theorem fill_settled {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    ∃ (p1 : Pool) (x : Trader) (debt : UInt64),
      (TradeBook.book (indexOf m a) m.pool (asTrader a)).eval = .ok (p1, x, debt) ∧
      ta.debt.toNat = lossOf (indexOf m a) m.pool (asTrader a) - a.lock.toNat ∧
      tb.debt.toNat = lossOf (indexOf m b) p1 (asTrader b) - b.lock.toNat ∧
      a'.entryK = (Percolator.Core.Proofs.TradeFill.sideOf m' a'.long a'.short).k ∧
      b'.entryK = (Percolator.Core.Proofs.TradeFill.sideOf m' b'.long b'.short).k ∧
      a'.lock.toNat ≤ a'.mm.toNat ∧ b'.lock.toNat ≤ b'.mm.toNat := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, -, -, -, -, -, -, h10, -, -, -, -, -, -,
    pa, pb, -⟩ := (fill_ok h).parts
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  obtain ⟨p1, p2, a1, b1, h1, h2, -⟩ := bookBoth_credit h10
  refine ⟨p1, a1, ta.debt, h1, (book_pool h1).1, (book_pool h2).1, ?_, ?_, ?_, ?_⟩
  · rw [pa.units.1, pa.units.2]
    exact pa.entryK
  · rw [pb.units.1, pb.units.2]
    exact pb.entryK
  · have := pa.lock
    omega
  · have := pb.lock
    omega

/-- The money in a fill: the market's two pots and its fees, and what the two traders have locked, freed, gained and
    owed. -/
def Conserved (m m' : Book) (a b a' b' : Position) (ta tb : Tally) : Prop :=
  m'.pool.cash.toNat + m'.pool.insurance.toNat + m'.fees.toNat +
      a'.lock.toNat + ta.freed.toNat + ta.gets.toNat + b'.lock.toNat + tb.freed.toNat + tb.gets.toNat =
    m.pool.cash.toNat + m.pool.insurance.toNat + m.fees.toNat +
      a.lock.toNat + ta.debt.toNat + ta.pays.toNat + b.lock.toNat + tb.debt.toNat + tb.pays.toNat

/-- **The money is there** (9): a fill moves money between the two traders and the market and makes none. -/
theorem fill_conserves {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) : Conserved m m' a b a' b' ta tb := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, -, -, -, -, -, -, h10, -, -, paid, fees, -,
    -, pa, pb, gb, ps, -, gs, ss, -⟩ :=
    (fill_ok h).parts
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  have money := (book_both h10).1
  have ca : (asTrader a).cash = a.lock := rfl
  have cb : (asTrader b).cash = b.lock := rfl
  rw [ca, cb] at money
  have fa := pa.freed
  have fb := pb.freed
  have made := Percolator.Core.Proofs.TradeMoney.nothing_made paid
  unfold Conserved
  rw [fees, gb, ps, gs, ss]
  omega

/-- Over a whole trade, with any number of markets: what the two traders' free and locked money and the markets' pots
    and fees hold together stays the same. -/
theorem trade_conserves {l : List (Book × Book × (Position × Position × Tally) × (Position × Position × Tally))}
    {p q ra rb : Nat}
    (mine : ra + (l.map fun f => f.2.2.1.2.2.pays.toNat + f.2.2.1.2.2.debt.toNat + f.2.2.1.1.lock.toNat).sum =
      p + (l.map fun f => f.2.2.1.2.2.freed.toNat + f.2.2.1.2.2.gets.toNat + f.2.2.1.2.1.lock.toNat).sum)
    (other : rb + (l.map fun f => f.2.2.2.2.2.pays.toNat + f.2.2.2.2.2.debt.toNat + f.2.2.2.1.lock.toNat).sum =
      q + (l.map fun f => f.2.2.2.2.2.freed.toNat + f.2.2.2.2.2.gets.toNat + f.2.2.2.2.1.lock.toNat).sum)
    (each : ∀ f ∈ l, Conserved f.1 f.2.1 f.2.2.1.1 f.2.2.2.1 f.2.2.1.2.1 f.2.2.2.2.1 f.2.2.1.2.2 f.2.2.2.2.2) :
    ra + rb + (l.map fun f => f.2.1.pool.cash.toNat + f.2.1.pool.insurance.toNat + f.2.1.fees.toNat).sum =
      p + q + (l.map fun f => f.1.pool.cash.toNat + f.1.pool.insurance.toNat + f.1.fees.toNat).sum := by
  induction l generalizing p q ra rb with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at mine other ⊢
    omega
  | cons f l ih =>
    have head := each f List.mem_cons_self
    unfold Conserved at head
    simp only [List.map_cons, List.sum_cons] at mine other ⊢
    have := ih (p := p + (f.2.2.1.2.2.freed.toNat + f.2.2.1.2.2.gets.toNat + f.2.2.1.2.1.lock.toNat))
      (q := q + (f.2.2.2.2.2.freed.toNat + f.2.2.2.2.2.gets.toNat + f.2.2.2.2.1.lock.toNat))
      (ra := ra + (f.2.2.1.2.2.pays.toNat + f.2.2.1.2.2.debt.toNat + f.2.2.1.1.lock.toNat))
      (rb := rb + (f.2.2.2.2.2.pays.toNat + f.2.2.2.2.2.debt.toNat + f.2.2.2.1.lock.toNat))
      (by omega) (by omega) fun g hg => each g (List.mem_cons_of_mem _ hg)
    omega
/-- What a fill does to the premium's three words. -/
theorem fill_premium {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally} (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    ∃ s : Split, s = split o.qty (heldOf m.short a.short).toUInt64 (heldOf m.long b.long).toUInt64 ∧
      (¬Proofs.TradeFill.Moves t s →
        m'.premium = m.premium ∧ m'.premiumSlot = m.premiumSlot ∧ m'.fundingOwed = m.fundingOwed) ∧
      (Proofs.TradeFill.Moves t s → m'.premiumSlot = slot ∧ m'.fundingOwed = Proofs.TradeFill.owedNow t slot m ∧
        (t.premTop.toNat ≤ 1000000000000 → (pick o.price o.price t.mark).toNat ≤ 10 ^ 12 → t.mark.toNat ≤ 10 ^ 12 →
          s.over.toNat + s.opens.toNat ≤ 10 ^ 13 →
          (PREM_ZERO.toNat ≤ (Proofs.TradeFill.start t slot m s.opens
              (Impl.Settle.greatest m'.long.contracts m'.short.contracts)).toNat + PREM_FULL.toNat ∧
            (Proofs.TradeFill.start t slot m s.opens
              (Impl.Settle.greatest m'.long.contracts m'.short.contracts)).toNat ≤ PREM_ZERO.toNat + PREM_FULL.toNat) →
          s.over.toNat + s.opens.toNat ≠ 0 →
          Percolator.Core.Proofs.TradeStep.Pulled t (s.over + s.opens)
            (Impl.Settle.greatest m'.long.contracts m'.short.contracts) (pick o.price o.price t.mark)
            (Proofs.TradeFill.start t slot m s.opens (Impl.Settle.greatest m'.long.contracts m'.short.contracts))
            m'.premium)) := by
  obtain ⟨heldShort, heldLong, -, -, z, -, -, -, -, hs, hl, -, -, -, -, -, -, -, paid, -, prem, -⟩ :=
    (fill_ok h).parts
  have es : (heldOf m.short a.short).toUInt64 = heldShort := by
    unfold heldOf
    rw [← hs]
    exact UInt64.ofNat_toNat
  have el : (heldOf m.long b.long).toUInt64 = heldLong := by
    unfold heldOf
    rw [← hl]
    exact UInt64.ofNat_toNat
  refine ⟨_, by rw [es, el], fun still => ?_, fun moves => ?_⟩
  · have a := prem.premium
    have b := prem.since
    have c := prem.owed
    rw [ite_eq_right still] at a b c
    exact ⟨a, b, c⟩
  · have a := prem.premium
    have b := prem.since
    have c := prem.owed
    rw [ite_eq_left moves] at a b c
    refine ⟨b, c, fun a1 a2 a3 a4 a5 a6 => ?_⟩
    rw [a]
    exact paid.moves a1 a2 a3 a4 a5 a6

/-- Who needs initial margin: who pays a fee, and who pays for a price outside the band. -/
theorem fill_needs {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    ∃ s : Split, s = split o.qty (heldOf m.short a.short).toUInt64 (heldOf m.long b.long).toUInt64 ∧
      let price := pick o.price o.price t.mark
      ta.needsInitial = (s.charged true != 0 ||
        (decide (Percolator.Core.Proofs.TradeFill.Far t price) && decide (ta.gets < ta.pays))) ∧
      tb.needsInitial = (s.charged false != 0 ||
        (decide (Percolator.Core.Proofs.TradeFill.Far t price) && decide (tb.gets < tb.pays))) := by
  obtain ⟨heldShort, heldLong, -, -, z, -, -, -, -, hs, hl, -, -, -, -, -, -, -, -, -, -, -, -, -, ga, pa, na,
    gb, pb, nb⟩ := (fill_ok h).parts
  have es : (heldOf m.short a.short).toUInt64 = heldShort := by
    unfold heldOf
    rw [← hs]
    exact UInt64.ofNat_toNat
  have el : (heldOf m.long b.long).toUInt64 = heldLong := by
    unfold heldOf
    rw [← hl]
    exact UInt64.ofNat_toNat
  refine ⟨_, by rw [es, el], ?_⟩
  intro price
  rw [ga, pa, na, gb, pb, nb]
  exact ⟨rfl, rfl⟩

/-- Each position comes out with its side's value index and with margins at the mark. -/
theorem fill_placed {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) : ∀ y ∈ [a', b'],
    y.entryK = (Percolator.Core.Proofs.TradeFill.sideOf m' y.long y.short).k ∧
    y.mm.toNat = Percolator.Core.Proofs.Settle.marginNat t.toTerms
      (Percolator.Core.Proofs.TradeFill.sideOf m' y.long y.short) (y.long + y.short) t.mmBps ∧
    y.im.toNat = Percolator.Core.Proofs.Settle.marginNat t.toTerms
      (Percolator.Core.Proofs.TradeFill.sideOf m' y.long y.short) (y.long + y.short) t.imBps := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, -, -, -, -, -, -, -, -, -, -, -, -, -,
    pa, pb, -⟩ := (fill_ok h).parts
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · have units := pa.units
    rw [units.1, units.2]
    exact ⟨pa.entryK, pa.mm, pa.im⟩
  · rw [List.mem_singleton.mp hw]
    have units := pb.units
    rw [units.1, units.2]
    exact ⟨pb.entryK, pb.mm, pb.im⟩

/-! ### The market's counts (11) -/

/-- 1 for a position with units, 0 for one without. -/
def hasUnits (a : Position) : Nat := if a.long + a.short = 0 then 0 else 1

/-- **The market's counts follow the two positions** (11): the count of positions with units and the unit totals of both
    sides change by exactly what the two traders' positions change. A flat position is not counted. -/
theorem fill_counts {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    m'.openLegs.toNat + hasUnits a + hasUnits b = m.openLegs.toNat + hasUnits a' + hasUnits b' ∧
    m'.long.units.toNat + a.long.toNat + b.long.toNat = m.long.units.toNat + a'.long.toNat + b'.long.toNat ∧
    m'.short.units.toNat + a.short.toNat + b.short.toNat = m.short.units.toNat + a'.short.toNat + b'.short.toNat := by
  simp only [fill, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨heldShort, h1, heldLong, h2, _, -, maxGap, -, _, -, _, -, ⟨pool, x, y, debtA, debtB⟩, -,
    ⟨long, sold, bought⟩, h11, ⟨short, covered, shorted⟩, h12, value, -, _, -, z, -, fewer, h16, openLegs, h17,
    ⟨a1, fa⟩, h18, ⟨b1, fb⟩, h19, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, ⟨rfl, -⟩, rfl, -⟩ := h
  have pa := (Percolator.Core.Proofs.TradeFill.place_ok h18).units
  have pb := (Percolator.Core.Proofs.TradeFill.place_ok h19).units
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have movedL : Moved m.long long b.long ((split o.qty heldShort heldLong).takenOff false)
      ((split o.qty heldShort heldLong).charged true) sold bought :=
    move_ok sound.cut.1 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.1; omega))
      (Percolator.Core.Proofs.TradeFill.worth_ok h2) (UInt64.le_iff_toNat_le.mpr bf.2.1) h11
  have movedS : Moved m.short short a.short ((split o.qty heldShort heldLong).takenOff true)
      ((split o.qty heldShort heldLong).charged false) covered shorted :=
    move_ok sound.cut.2 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.2; omega))
      (Percolator.Core.Proofs.TradeFill.worth_ok h1) (UInt64.le_iff_toNat_le.mpr bt.2.1) h12
  have ul := movedL.units
  have us := movedS.units
  have el : sold.toNat ≤ b.long.toNat := movedL.enough
  have es : covered.toNat ≤ a.short.toNat := movedS.enough
  have sl : long.units.toNat ≤ MAX_RAW.toNat := UInt64.le_iff_toNat_le.mp movedL.small
  have ss : short.units.toNat ≤ MAX_RAW.toNat := UInt64.le_iff_toNat_le.mp movedS.small
  have top : MAX_RAW.toNat < 2 ^ 62 := by decide
  have wl := sound.within.1
  have ws := sound.within.2
  have n1 : (a.long + bought).toNat = a.long.toNat + bought.toNat := add_toNat (by omega)
  have n2 : (b.short + shorted).toNat = b.short.toNat + shorted.toNat := add_toNat (by omega)
  have n3 : (b.long - sold).toNat = b.long.toNat - sold.toNat := sub_toNat el
  have n4 : (a.short - covered).toNat = a.short.toNat - covered.toNat := sub_toNat es
  refine ⟨?_, ?_, ?_⟩
  · have count (u : UInt64) : (if u = 0 then (0 : UInt64) else 1).toNat = if u = 0 then 0 else 1 := by
      split <;> rfl
    have small (u : UInt64) : (if u = 0 then 0 else 1 : Nat) ≤ 1 := by split <;> omega
    dsimp only at h16 h17
    obtain ⟨le, -, e1⟩ := checkedSub_exact h16
    have e2 := (checkedAdd_exact h17).2.2
    have two (u v : UInt64) : ((if u = 0 then (0 : UInt64) else 1) + (if v = 0 then 0 else 1)).toNat =
        (if u = 0 then 0 else 1) + (if v = 0 then 0 else 1) := by
      have := small u
      have := small v
      rw [add_toNat (by rw [count, count]; omega), count, count]
    unfold hasUnits
    rw [pa.1, pa.2, pb.1, pb.2]
    rw [two] at e1 e2
    have le' := UInt64.le_iff_toNat_le.mp le
    rw [two] at le'
    dsimp only
    omega
  · rw [pa.1, pb.1]
    dsimp only
    omega
  · rw [pa.2, pb.2]
    dsimp only
    omega

end Percolator.Core.Proofs.TradeEffects
