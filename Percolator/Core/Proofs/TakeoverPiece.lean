import Percolator.Core.Proofs.TakeoverHelps
import Percolator.Core.Proofs.TradeReduces

/-! # What an accepted piece does to the position that is taken over -/
namespace Percolator.Core.Proofs.TakeoverPiece

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (Side)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeSides Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.Takeover Percolator.Core.Proofs.TakeoverHelps

/-- `taken` in plain words. -/
theorem taken_ok {asks need smallest qty : UInt64} (h : (taken asks need smallest).eval = .ok qty) :
    qty.toNat = min asks.toNat need.toNat ∧
      (qty = need ∨ (smallest.toNat ≤ qty.toNat ∧ smallest.toNat ≤ (need - qty).toNat / 2)) := by
  simp only [taken, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure] at h
  obtain ⟨_, ok, rfl⟩ := h
  refine ⟨least_toNat _ _, ?_⟩
  · simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_div,
      show (2 : UInt64).toNat = 2 from rfl] using ok

/-- `needed` in plain words: everything, or at least enough and the smallest piece, and more than that is left. -/
theorem needed_ok {t : Terms} {feeBps held short smallest need : UInt64} {s : Side}
    (h : (needed t feeBps s held short smallest).eval = .ok need) : need = held ∨
      ∃ enough, (enoughFor t feeBps s short).eval = .ok enough ∧ enough.toNat ≤ need.toNat ∧
        smallest.toNat ≤ need.toNat ∧ smallest.toNat + need.toNat < held.toNat := by
  simp only [needed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨enough, h1, rfl⟩ := h
  split
  · exact .inl rfl
  · rename_i more
    rw [UInt64.le_iff_toNat_le, excess_toNat] at more
    have := greatest_toNat smallest enough
    exact .inr ⟨enough, h1, by omega, by omega, by omega⟩

/-- **What an accepted piece does.** `s` is the side before and `s'` after; `mm` is the margin before. -/
theorem piece_ok {t : Terms} {feeBps had held asks lock mm smallest need qty fee took added : UInt64} {s s' : Side}
    (hC : s.contracts ≤ s.units) (hHad : had ≤ s.units)
    (hHeld : held.toNat = TradeSides.worth s.units.toNat s.contracts.toNat had.toNat) (few : held.toNat ≤ 10 ^ 13)
    (mark : 0 < t.mark.toNat ∧ t.mark.toNat ≤ 10 ^ 12) (bps : t.mmBps.toNat ≤ 10 ^ 4)
    (hmm : mm.toNat = marginNat t.toTerms s had t.mmBps) (short : lock.toNat < mm.toNat)
    (h1 : (smallestPiece t feeBps s).eval = .ok smallest)
    (h2 : (needed t feeBps s held (mm - lock) smallest).eval = .ok need)
    (h3 : (taken asks need smallest).eval = .ok qty)
    (h4 : (feeFor t feeBps s had held lock qty).eval = .ok fee)
    (h5 : (move s had held qty qty).eval = .ok (s', took, added)) :
    qty ≤ held ∧ fee.toNat ≤ lock.toNat ∧ (had - took = 0 ∨
      (marginNat t.toTerms s' (had - took) t.mmBps + fee.toNat < mm.toNat ∧
        (qty = need → marginNat t.toTerms s' (had - took) t.mmBps + fee.toNat ≤ lock.toNat) ∧
        ∀ more, (more + roundingNat t.mark.toNat (decide (s.contracts < s.units))) * 10 ^ 4 ≤
            valueUp t.mark.toNat qty.toNat * (t.mmBps.toNat - feeBps.toNat) →
          marginNat t.toTerms s' (had - took) t.mmBps + fee.toNat + more < mm.toNat)) := by
  obtain ⟨a1, a2⟩ := taken_ok h3
  have b := needed_ok h2
  have le : qty ≤ held := by
    rw [UInt64.le_iff_toNat_le]
    rcases b with rfl | ⟨_, -, -, -, b⟩ <;> omega
  have m := TradeSides.move_ok hC hHad hHeld le h5
  obtain ⟨units, u1, pos, u2⟩ := feeFor_ok h4
  -- the fee fits in the lock
  have feeFits : fee.toNat ≤ lock.toNat := by
    have : units.toNat ≤ had.toNat := by
      by_cases e : qty = held
      · rw [ite_eq_left e] at u1
        rw [u1]
        exact Nat.le_refl _
      · rw [ite_eq_right e] at u1
        simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Prod.mk.injEq] at h5
        obtain ⟨_, -, _, c, -, -, -, -, -, -, -, rfl, -⟩ := h5
        rw [Scalar.eval_ite, decide_eq_false e] at c
        rw [Except.ok.inj (u1.symm.trans c)]
        exact m.enough
    have : lock.toNat * units.toNat / had.toNat ≤ lock.toNat :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm had.toNat]; exact Nat.mul_le_mul_left _ this)
    omega
  refine ⟨le, feeFits, ?_⟩
  by_cases whole : qty = held
  · left
    rw [m.all (by rw [whole, hHeld])]
    exact UInt64.sub_self _
  right
  have less : qty.toNat < held.toNat :=
    Nat.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mp le) fun e => whole (UInt64.toNat_inj.mp e)
  have left_ := sub_toNat (UInt64.le_iff_toNat_le.mp le)
  -- neither the piece nor the rest is too small
  have parts : smallest.toNat ≤ qty.toNat ∧ (1 ≤ smallest.toNat → smallest.toNat + qty.toNat < held.toNat) := by
    rcases a2 with e | ⟨p1, p2⟩
    · subst e
      rcases b with e | ⟨_, -, -, b1, b2⟩
      · exact absurd e whole
      · exact ⟨b1, fun _ => b2⟩
    · have most_ : need.toNat ≤ held.toNat := by
        rcases b with e | ⟨_, -, -, -, b⟩
        · exact Nat.le_of_eq (congrArg UInt64.toNat e)
        · omega
      have := sub_toNat (a := need) (b := qty) (by omega)
      exact ⟨p1, fun _ => by omega⟩
  have small := smallestPiece_ok mark.1 mark.2 h1 (by omega)
  have rest := parts.2 small.some
  -- what is left is worth at least the smallest piece
  have r1 := m.remover.1
  have r2 := contracts_left hC m
  have r3 := (contractsNat_worth s' (had - took)).2
  have r4 := (contractsNat_worth s had).1
  have r5 := sub_toNat m.enough
  rw [r5] at r3
  rw [← hHeld] at r1 r4
  have r6 : (if s.contracts < s.units then 2 else 0) ≤ 2 := by split <;> decide
  have one := small.some
  have some : had - took ≠ 0 := fun e => by
    rw [← r5, e] at r1
    have : TradeSides.worth s'.units.toNat s'.contracts.toNat (0 : UInt64).toNat = 0 := by
      unfold TradeSides.worth
      split
      · rfl
      · rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div]
    omega
  have byValue := small.byValue (contractsNat s' (had - took)) (by omega) (by omega)
  have hFee : fee.toNat ≤ valueFee t.mark.toNat feeBps.toNat qty.toNat := by
    unfold valueFee
    omega
  refine ⟨?_, ?_, fun extra big => ?_⟩
  · rw [hmm]
    have := piece_helps (short := 0) hC m bps (Nat.le_of_lt small.more) some
      (by rw [Nat.zero_add]; exact small.helps _ parts.1 (by omega)) byValue hFee
    omega
  · intro e
    subst e
    rcases b with e | ⟨enough, b0, b1, -, -⟩
    · exact absurd e whole
    · have := piece_helps hC m bps (Nat.le_of_lt small.more) some
        (enoughFor_ok mark.1 mark.2 small.more b0 b1 (by omega)) byValue hFee
      rw [← hmm, sub_toNat (Nat.le_of_lt short)] at this
      omega
  · rw [hmm]
    exact piece_helps hC m bps (Nat.le_of_lt small.more) some big byValue hFee

/-! ### The takeover itself -/

open Percolator.Core.Impl.TradeFill (Book Position Purse Tally Order fillTaker fill pick topUp)
open Percolator.Core.Impl.TradeMoney (split Split)
open Percolator.Core.Proofs.TradeMoney (split_ok)
open Percolator.Core.Proofs.TradeFill (sideOf Placed fill_ok fillTaker_eq pick_eq)
open Percolator.Core.Proofs.TradeReduces (asTrader)

/-- If one of the two holds the quantity and the other nothing, all of it is handed over. -/
theorem split_over {qty short long : UInt64} (some : 0 < qty)
    (h : (short = 0 ∧ qty ≤ long) ∨ (long = 0 ∧ qty ≤ short)) : let s := split qty short long
    let buyer := decide (short = 0)
    s.takenOff (!buyer) = qty ∧ s.charged buyer = qty ∧ s.takenOff buyer = 0 ∧ s.charged (!buyer) = 0 ∧
      s.opens = 0 := by
  obtain ⟨c, o, w⟩ := split_ok qty short long
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [UInt64.lt_iff_toNat_lt, z] at some
  simp only [UInt64.le_iff_toNat_le] at h
  dsimp only at c o w ⊢
  have e : (split qty short long).buyerTakes = decide (short = 0) := by
    change decide ((split qty short long).closes < long) = _
    rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, c]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [z]
      exact ⟨fun _ => rfl, fun _ => by omega⟩
    · rw [z]
      refine ⟨fun h => by omega, fun e => ?_⟩
      rw [e, z] at h
      omega
  generalize split qty short long = s at *
  have closes : s.closes = 0 := UInt64.toNat_inj.mp (by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
  have opens : s.opens = 0 := UInt64.toNat_inj.mp (by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
  have over : s.over = qty := UInt64.toNat_inj.mp (by
    rw [closes, opens] at w
    omega)
  unfold Split.takenOff Split.charged
  rw [e, closes, opens, over]
  cases decide (short = 0) <;> simp

/-- The side on which `x` stands. -/
def sideAt (m : Book) (x : Position) : Side := if x.long ≠ 0 then m.long else m.short

/-- What the hand-over does to the one who hands over: one `move` on his side, and a new margin. Nothing is settled, so
    his lock stays, up to the new margin. -/
structure HandedOver (t : Terms) (m : Book) (x x' : Position) (qty : UInt64) (tally : Tally) : Prop where
  parts : ∃ held s' took added, 0 < qty ∧ qty ≤ held ∧
    held.toNat = TradeSides.worth (sideAt m x).units.toNat (sideAt m x).contracts.toNat (x.long + x.short).toNat ∧
    (move (sideAt m x) (x.long + x.short) held qty qty).eval = .ok (s', took, added) ∧
    x'.long + x'.short = x.long + x.short - took ∧
    x'.mm.toNat = marginNat t.toTerms s' (x.long + x.short - took) t.mmBps
  lock : x'.lock.toNat = min x.lock.toNat x'.mm.toNat
  tally : tally.debt = 0 ∧ tally.freed.toNat + x'.lock.toNat = x.lock.toNat

theorem adds_none {s s' : Side} {had held removes took added : UInt64}
    (h : (move s had held removes 0).eval = .ok (s', took, added)) : added = 0 := by
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨_, a, _, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  rw [Scalar.eval_ite] at a
  simp only [true_or, decide_true, ↓reduceIte] at a
  exact (Except.ok.inj a).symm

/-- A margin does not depend on the other side. -/
theorem margin_side {t : Impl.Settle.Terms} {m : Book} {long short bps : UInt64} :
    marginNat t (sideOf m long short) (long + short) bps =
      marginNat t (if long ≠ 0 then m.long else m.short) (long + short) bps := by
  unfold sideOf
  simp only [pick_eq]
  by_cases l : long = 0
  · by_cases s : short = 0
    · simp [l, s, marginNat]
    · simp [l, s]
  · simp [l]

theorem worth_zero (u c : Nat) : TradeSides.worth u c 0 = 0 := by
  unfold TradeSides.worth
  split <;> simp

theorem handed_over {t : Terms} {qty : UInt64} {m m' : Book} {x y x' y' : Position} {tx ty : Tally}
    (one : (x.long = 0) ≠ (x.short = 0))
    (qx : Quiet t.toTerms (sideAt m x).k m.pool (asTrader x))
    (qy : Quiet t.toTerms (sideAt m y).k m.pool (asTrader y))
    (same : (x.long = 0 ∨ y.short = 0) ∧ (x.short = 0 ∨ y.long = 0))
    (whole : ∀ held : UInt64, held.toNat = TradeSides.worth (sideAt m x).units.toNat (sideAt m x).contracts.toNat
      (x.long + x.short).toNat → qty ≤ held)
    (h : (fillTaker (x.long != 0) t ⟨qty, 0⟩ 0 m y x).eval = .ok (m', (y', ty), (x', tx))) :
    HandedOver t m x x' qty tx := by
  have index (z : Position) : pick z.long m.long.k m.short.k = (sideAt m z).k := by
    rw [pick_eq]
    unfold sideAt
    by_cases c : z.long = 0 <;> simp [c]
  simp only [fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨m1, a, b⟩, h, rfl, h2, h3⟩ := h
  by_cases l : x.long = 0
  · have sh : x.short ≠ 0 := fun e => one (by rw [l, e])
    have side : sideAt m x = m.short := by unfold sideAt; simp [l]
    simp only [l, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h h2 h3
    subst h2
    subst h3
    obtain ⟨heldShort, heldLong, u, v, z, sold, bought, covered, shorted, hs, hl, some, -, -, -, booked, ml, ms,
      -, -, -, -, pa, -, -, -, -, -, -, -⟩ := (fill_ok h).parts
    have le : qty ≤ heldShort := whole _ (by rw [side, l, UInt64.zero_add]; exact hs)
    have none_ : heldLong = 0 := UInt64.toNat_inj.mp (by rw [hl, same.2.resolve_left sh]; exact worth_zero _ _)
    obtain ⟨e1, e2, e3, e4, -⟩ := split_over some (.inr ⟨none_, le⟩)
    have no : decide (heldShort = 0) = false := decide_eq_false fun e => by
      rw [e, UInt64.le_iff_toNat_le] at le
      rw [UInt64.lt_iff_toNat_lt] at some
      exact absurd (Nat.lt_of_lt_of_le some le) (Nat.lt_irrefl _)
    rw [no] at e1 e2 e3 e4
    simp only [Bool.not_false] at e1 e2 e3 e4
    simp only [] at ml ms booked
    rw [e1, e2] at ms
    rw [e3, e4] at ml
    obtain rfl := adds_none ml
    rw [index, index] at booked
    obtain ⟨-, rfl, -, d, -⟩ := bookBoth_quiet qx qy booked
    rw [l, UInt64.zero_add] at pa
    have mm := pa.mm
    rw [margin_side] at mm
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, UInt64.zero_add] at mm
    refine ⟨⟨heldShort, m1.short, covered, shorted, some, le, ?_, ?_, ?_, ?_⟩, ?_, d, pa.freed⟩
    · rw [side, l, UInt64.zero_add]
      exact hs
    · rw [side, l, UInt64.zero_add]
      exact ms
    · rw [pa.units.1, pa.units.2, l, UInt64.zero_add, UInt64.zero_add]
    · rw [l, UInt64.zero_add]
      exact mm
    · rw [pa.lock]
      exact congrArg (Nat.min · _) (Nat.min_self _)
  · have sh : x.short = 0 := Classical.byContradiction fun e => one (by rw [eq_false l, eq_false e])
    have side : sideAt m x = m.long := by unfold sideAt; simp [l]
    have yes : (x.long != 0) = true := bne_iff_ne.mpr l
    simp only [yes, ↓reduceIte] at h h2 h3
    subst h2
    subst h3
    obtain ⟨heldShort, heldLong, u, v, z, sold, bought, covered, shorted, hs, hl, some, -, -, -, booked, ml, ms,
      -, -, -, -, -, pb, -, -, -, -, -, -⟩ := (fill_ok h).parts
    have le : qty ≤ heldLong := whole _ (by rw [side, sh, UInt64.add_zero]; exact hl)
    have none_ : heldShort = 0 := UInt64.toNat_inj.mp (by rw [hs, same.1.resolve_left l]; exact worth_zero _ _)
    obtain ⟨e1, e2, e3, e4, -⟩ := split_over some (.inl ⟨none_, le⟩)
    rw [decide_eq_true none_] at e1 e2 e3 e4
    simp only [Bool.not_true] at e1 e2 e3 e4
    simp only [] at ml ms booked
    rw [e1, e2] at ml
    rw [e3, e4] at ms
    obtain rfl := adds_none ms
    rw [index, index] at booked
    obtain ⟨-, -, rfl, -, d⟩ := bookBoth_quiet qy qx booked
    rw [sh, UInt64.add_zero] at pb
    have mm := pb.mm
    rw [margin_side, UInt64.add_zero] at mm
    refine ⟨⟨heldLong, m1.long, sold, bought, some, le, ?_, ?_, ?_, ?_⟩, ?_, d, pb.freed⟩
    · rw [side, sh, UInt64.add_zero]
      exact hl
    · rw [side, sh, UInt64.add_zero]
      exact ml
    · rw [pb.units.1, pb.units.2, sh, UInt64.add_zero, UInt64.add_zero]
    · rw [sh, UInt64.add_zero, mm]
      by_cases c : x.long - sold = 0
      · simp only [c, marginNat, ↓reduceIte]
      · simp only [c, ne_eq, not_false_eq_true, ↓reduceIte]
    · rw [pb.lock]
      exact congrArg (Nat.min · _) (Nat.min_self _)

/-- A position that was brought up to date in this slot: nothing is left to settle, and its margin is the one that the
    market demands now. -/
structure UpToDate (t : Terms) (m : Book) (x : Position) : Prop where
  quiet : Quiet t.toTerms (sideAt m x).k m.pool (asTrader x)
  mm : x.mm.toNat = marginNat t.toTerms (sideAt m x) (x.long + x.short) t.mmBps
  im : x.im.toNat = marginNat t.toTerms (sideAt m x) (x.long + x.short) t.imBps

theorem canCarry_iff {q : Purse} {credit : UInt64} : (canCarry q credit).eval = .ok () ↔
    q.free.toNat + q.locked.toNat < 2 ^ 64 ∧ q.locked = q.allMm ∧
      q.allIm.toNat ≤ q.free.toNat + q.locked.toNat + credit.toNat := by
  simp only [canCarry, Scalar.eval_ok_bind, Scalar.eval_ok_require, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    excess_toNat]
  constructor
  · rintro ⟨money, h, _, full, enough⟩
    obtain ⟨fits, -, e⟩ := checkedAdd_exact h
    exact ⟨fits, full, by omega⟩
  · rintro ⟨fits, full, enough⟩
    have e := add_toNat fits
    exact ⟨_, (checkedAdd_eval_ok_iff ..).mpr ⟨fits, rfl, e⟩, (), full, by omega⟩

theorem topUp_ok (p : Purse) (x : Position) : let r := (topUp p x).2
    r.long = x.long ∧ r.short = x.short ∧ r.mm = x.mm ∧
      (x.lock ≤ x.mm → x.lock.toNat ≤ r.lock.toNat ∧ r.lock.toNat ≤ r.mm.toNat) := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  rw [UInt64.le_iff_toNat_le] at h
  have a := least_toNat (x.mm - x.lock) p.free
  rw [sub_toNat h] at a
  have := x.mm.toNat_lt
  dsimp only [topUp]
  rw [add_toNat (by omega)]
  omega

/-- **Every takeover leaves the position closer to a full lock**, also where a side was cut and a contract is rounded:
    either it is gone, or less is missing than before. If the taker asks for everything needed, nothing is
    missing. If something still is, then less by what the value of the piece brings, but for the rounding. -/
theorem takeOver_helps {t : Terms} {feeBps asks gains : UInt64} {young : Bool} {m m' : Book} {x y x' y' : Position}
    {p q p' q' : Purse} {other : UInt64} (limits : TradeReduces.InLimits t m) (mark : 0 < t.mark)
    (one : (x.long = 0) ≠ (x.short = 0)) (part : x.long + x.short ≤ (sideAt m x).units)
    (hx : UpToDate t m x) (hy : Quiet t.toTerms (sideAt m y).k m.pool (asTrader y))
    (h : (takeOver t feeBps asks gains young other m x y p q).eval = .ok (m', (x', p'), (y', q'))) :
    x'.long + x'.short = 0 ∨ (x'.lock.toNat ≤ x'.mm.toNat ∧
      x'.mm.toNat - x'.lock.toNat < x.mm.toNat - x.lock.toNat ∧
      let s : Side := ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩
      ∀ held smallest need, (Impl.TradeFill.worth s (x.long + x.short)).eval = .ok held →
        (smallestPiece t feeBps s).eval = .ok smallest →
        (needed t feeBps s held (x.mm - x.lock) smallest).eval = .ok need → (need ≤ asks → x'.lock = x'.mm) ∧
          (x'.lock < x'.mm → ∀ qty more, (taken asks need smallest).eval = .ok qty →
            (more + roundingNat t.mark.toNat (decide (s.contracts < s.units))) * 10 ^ 4 ≤
              valueUp t.mark.toNat qty.toNat * (t.mmBps.toNat - feeBps.toNat) →
            x'.mm.toNat - x'.lock.toNat + more < x.mm.toNat - x.lock.toNat)) := by
  have sides : (sideAt m x).contracts.toNat ≤ (sideAt m x).units.toNat ∧ (sideAt m x).contracts.toNat ≤ 10 ^ 13 := by
    unfold sideAt
    split
    · exact ⟨limits.long.1, limits.long.2.2.1⟩
    · exact ⟨limits.short.1, limits.short.2.2.1⟩
  have side : (⟨0, pick x.long m.long.contracts m.short.contracts, pick x.long m.long.units m.short.units⟩ : Side) =
      ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩ := by
    unfold sideAt
    simp only [pick_eq]
    by_cases c : x.long = 0 <;> simp [c]
  simp only [takeOver, side, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨_, -, may, h1, _, isAllowed, _, same, held, h2, _, -, smallest, h3, need, h4, qty, h5, fee, h6,
    ⟨m1, ⟨y1, ty⟩, x1, tx⟩,
    h7, _, -, _, -, p2, -, _, -, q2, -, _, -, _, -, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨-, ⟨rfl, -⟩, -⟩ := h
  have short : x.lock.toNat < x.mm.toNat := by
    simp only [allowed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h1
    obtain ⟨_, -, _, -, _, -, rfl⟩ := h1
    rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at isAllowed
    exact isAllowed.1
  obtain ⟨⟨held', s', took, added, some, le, worth_, moved, units, mm⟩, lock, -⟩ := handed_over
    (t := { t with feeBps := 0 }) (x := { x with lock := x.lock - fee }) one
    ⟨hx.quiet.booked, hx.quiet.owed, hx.quiet.waits⟩ hy (by simpa using same) (fun n e => by
      rw [UInt64.toNat_inj.mp (e.trans (TradeFill.worth_ok h2).symm)]
      refine UInt64.le_iff_toNat_le.mpr ((taken_ok h5).1 ▸ Nat.le_trans (Nat.min_le_right _ _) ?_)
      rcases needed_ok h4 with rfl | ⟨_, -, -, -, b⟩ <;> omega) h7
  have worth_' := TradeFill.worth_ok h2
  have : held' = held := UInt64.toNat_inj.mp (worth_.trans worth_'.symm)
  subst this
  have hC : (sideAt m x).contracts ≤ (sideAt m x).units := UInt64.le_iff_toNat_le.mpr sides.1
  have few : held'.toNat ≤ 10 ^ 13 := by
    refine Nat.le_trans ?_ sides.2
    rw [worth_']
    have part := UInt64.le_iff_toNat_le.mp part
    unfold TradeSides.worth
    split
    · exact Nat.le_trans part (by assumption)
    · refine Nat.div_le_of_le_mul ?_
      exact Nat.mul_le_mul_right _ part
  obtain ⟨-, fits, piece⟩ := piece_ok (s := sideAt m x) hC part worth_' few
    ⟨UInt64.lt_iff_toNat_lt.mp mark, limits.mark⟩ limits.bps.1 hx.mm short h3 h4 h5 h6 moved
  obtain ⟨u1, u2, u3, top⟩ := topUp_ok p2 x1
  rw [u1, u2, u3]
  rcases piece with gone | ⟨helps, full, brings⟩
  · exact .inl (units.trans gone)
  refine .inr ?_
  have e : (x.lock - fee).toNat = x.lock.toNat - fee.toNat := sub_toNat fits
  dsimp only at lock mm helps full brings
  rw [e] at lock
  rw [← mm] at helps full brings
  have top := top (UInt64.le_iff_toNat_le.mpr (by omega))
  rw [u3] at top
  refine ⟨top.2, by omega, fun n1 n2 n3 e1 e2 e3 => ?_⟩
  obtain rfl := Except.ok.inj (h2.symm.trans e1)
  obtain rfl := Except.ok.inj (h3.symm.trans e2)
  obtain rfl := Except.ok.inj (h4.symm.trans e3)
  refine ⟨fun all => UInt64.toNat_inj.mp ?_, fun lacks n4 more e4 big => ?_⟩
  · rw [UInt64.le_iff_toNat_le] at all
    have := full (UInt64.toNat_inj.mp ((taken_ok h5).1.trans (Nat.min_eq_right all)))
    omega
  · obtain rfl := Except.ok.inj (h5.symm.trans e4)
    have := brings more big
    rw [UInt64.lt_iff_toNat_lt] at lacks
    omega

end Percolator.Core.Proofs.TakeoverPiece
