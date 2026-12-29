import Percolator.Core.Proofs.TakeoverOpened

/-! # The words of a takeover are the numbers of the calculation -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit positionAt Hit.number)
open Percolator.Core.Impl.TradeFill (Book Position Purse)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith positionOf read purseOf Stored one_record contracts_eq)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)

theorem read_is (c : Chain) (p k : Pubkey) : read c p k = positionOf (positionAt c p k) := by
  unfold TradeDone.read positionAt
  cases legsIn c p k <;> rfl

/-- What `Sane` says of the position of `p` in market `k`, whether there is one or not. -/
structure Tidy (l : Rec.Leg) : Prop where
  side : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT
  empty : l.side = SIDE_FLAT ↔ l.rawBasis = 0

theorem tidy {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) (k : Pubkey) :
    Tidy (positionAt c p k) := by
  unfold positionAt
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, -⟩
  · rw [e]
    exact ⟨.inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · rw [e]
    have rules := (sane.2.1 p is).2.2.2 l mem
    exact ⟨rules.2.2.2.1, rules.2.2.2.2.1⟩

theorem units_of {l : Rec.Leg} (t : Tidy l) : (positionOf l).long + (positionOf l).short = l.rawBasis := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  unfold positionOf
  rcases t.side with s | s | s
  · simp only [s, d.1, d.2.1, ite_false, t.empty.mp s]
    rfl
  · simp only [s, d.2.2.2, ite_true, ite_false, UInt64.add_zero]
  · simp only [s, d.2.2.1, ite_true, ite_false, UInt64.zero_add]

/-- The side of a position with units, as the calculation picks it. -/
theorem side_of {l : Rec.Leg} (t : Tidy l) (some : l.side ≠ SIDE_FLAT) (m : Rec.Market) :
    (sideAt (bookOf m) (positionOf l)).contracts = sideContracts l m ∧
      (sideAt (bookOf m) (positionOf l)).units = sideUnits l m := by
  have d : SIDE_SHORT ≠ SIDE_LONG := by decide
  have units : l.rawBasis ≠ 0 := fun e => some (t.empty.mpr e)
  unfold sideAt positionOf bookOf sideContracts sideUnits
  rcases t.side with s | s | s
  · exact absurd s some
  · simp [s, units]
  · simp [s, d]

theorem contracts_is {l : Rec.Leg} (m : Rec.Market) : contracts l m =
    TradeSides.worth (sideUnits l m).toNat (sideContracts l m).toNat l.rawBasis.toNat := by
  unfold contracts TradeSides.worth
  simp only [UInt64.le_iff_toNat_le]

theorem number_ok {n : Scalar UInt64} {v : UInt64} (h : n.eval = .ok v) : Hit.number n = v.toNat := by
  unfold Hit.number
  rw [h]

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf positionAt marketAt portfolioAt

/-- The amounts in words are the ones of the calculation. -/
structure Amounts (h : Hit) (b : Between) : Prop where
  held : h.held = b.held.toNat
  smallest : h.smallest = b.smallest.toNat
  needed : h.needed = b.need.toNat
  qty : h.qty = b.qty.toNat

/-- The words of `Hit` are the numbers that the calculation finds. -/
theorem words_of {h : Hit} {held smallest need : UInt64}
    (h1 : (Impl.TradeFill.worth h.side h.x.rawBasis).eval = .ok held)
    (h2 : (Impl.Takeover.smallestPiece (termsOf h.m) h.m.liqFeeBps h.side).eval = .ok smallest)
    (h3 : (Impl.Takeover.needed (termsOf h.m) h.m.liqFeeBps h.side held (h.x.cachedMm - h.x.lockedMm) smallest).eval =
      .ok need) : h.held = held.toNat ∧ h.smallest = smallest.toNat ∧ h.needed = need.toNat := by
  have held_ : h.held = held.toNat := (contracts_is h.m).trans (TradeFill.worth_ok h1).symm
  have smallest_ : h.smallest = smallest.toNat := number_ok h2
  refine ⟨held_, smallest_, ?_⟩
  simp only [Impl.Takeover.needed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h3
  obtain ⟨enough, h1, h2⟩ := h3
  have enough_ : h.enough = enough.toNat := number_ok h1
  have g := Settle.greatest_toNat smallest enough
  have x := Settle.excess_toNat held (Impl.Settle.greatest smallest enough)
  unfold Hit.needed
  dsimp only
  rw [held_, smallest_, enough_, ← h2]
  by_cases c : Impl.Settle.excess held (Impl.Settle.greatest smallest enough) ≤ smallest
  · rw [ite_eq_left c, ite_eq_left (by rw [UInt64.le_iff_toNat_le] at c; omega)]
  · rw [ite_eq_right c, ite_eq_right (by rw [UInt64.le_iff_toNat_le] at c; omega), g]

theorem amounts {h : Hit} {gains : UInt64} {o : Output} {b : Between} (op : Opened h gains o b)
    (t : Tidy h.x) (some : h.x.side ≠ SIDE_FLAT) : Amounts h b := by
  have e : read h.before h.loser h.market = positionOf h.x := read_is _ _ _
  have s := op.steps
  obtain ⟨sc, su⟩ := side_of t some h.m
  have side : (inputOf h gains).side = h.side := by
    unfold Input.side inputOf Hit.side
    dsimp only
    rw [e, sc, su]
  have held := s.held.1
  have need := s.need
  have smallest := s.smallest
  rw [side] at held need smallest
  unfold inputOf at held need
  dsimp only at held need
  rw [e] at held need
  rw [units_of t] at held
  obtain ⟨a, b_, c⟩ := words_of held smallest need
  exact ⟨a, b_, c, by
    unfold Hit.qty
    rw [c]
    exact op.facts.qty.1.symm⟩

/-- A record afterwards, from what is stored, also if nothing is left of it. -/
structure Now (l : Rec.Leg) (y : Position) : Prop where
  tidy : Tidy l
  side : l.side = if y.long ≠ 0 then SIDE_LONG else if y.short ≠ 0 then SIDE_SHORT else SIDE_FLAT
  numbers : l.rawBasis = y.long + y.short ∧ l.posPnl = y.unpaid ∧ l.cachedMm = y.mm ∧ l.cachedIm = y.im ∧
    l.lockedMm = y.lock

theorem now {c : Chain} {p k : Pubkey} {id : UInt64} {y : Position} (stored : Stored c p k id y)
    (one : y.long = 0 ∨ y.short = 0) (none_ : y.long + y.short = 0 → y.mm = 0 ∧ y.im = 0 ∧ y.lock = 0) :
    Now (positionAt c p k) y := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  unfold Stored at stored
  unfold positionAt
  split at stored
  · rename_i gone
    obtain ⟨g1, g2, g3⟩ := gone
    have z : y.long + y.short = 0 := by rw [g1, g2]; rfl
    obtain ⟨m0, i0, l0⟩ := none_ z
    rw [stored]
    refine ⟨⟨.inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩, ?_, ?_⟩
    · simp only [g1, g2, ne_eq, not_true_eq_false, ite_false]
      rfl
    · rw [z, g3, m0, i0, l0]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨l, e, holds⟩ := stored
    rw [e]
    dsimp only [List.headD_cons]
    have side := holds.side
    obtain ⟨raw, -, pnl, cmm, cim, lock⟩ := holds.numbers
    refine ⟨?_, side, raw, pnl, cmm, cim, lock⟩
    by_cases a : y.long = 0
    · by_cases b : y.short = 0
      · simp only [a, b, ne_eq, not_true_eq_false, ite_false] at side raw
        exact ⟨.inl side, ⟨fun _ => raw, fun _ => side⟩⟩
      · simp only [a, b, ne_eq, not_true_eq_false, not_false_eq_true, ite_false, ite_true, UInt64.zero_add] at side raw
        exact ⟨.inr (.inr side), ⟨fun h => absurd (h.symm.trans side) d.2.1, fun h => absurd (raw.symm.trans h) b⟩⟩
    · have b := one.resolve_left a
      simp only [a, b, ne_eq, not_false_eq_true, ite_true, UInt64.add_zero] at side raw
      exact ⟨.inr (.inl side), ⟨fun h => absurd (h.symm.trans side) d.1, fun h => absurd (raw.symm.trans h) a⟩⟩

end Percolator.Core.Proofs.TakeoverDone
