import Percolator.Core.Proofs.TakeoverDone
import Percolator.Core.Proofs.TradeSentences

/-! # From the records to the numbers of a takeover

What `Sane` and `UpToDate` say of the records is what the theorems about the calculation ask of its numbers. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Book Position Purse)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith positionOf read purseOf one_record)
open Percolator.Core.Proofs.TradeReduces (InLimits asTrader)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)

theorem limits_of {m : Rec.Market} (ok : Limits m) : InLimits (termsOf m) (bookOf m) := by
  obtain ⟨-, oL, oS, cL, cS, rL, rS, value, ⟨-, order, -⟩, im, -, lend, minimum, -, price, -⟩ := ok
  simp only [UInt64.le_iff_toNat_le] at oL oS cL cS order im minimum price
  have e1 : MAX_OI.toNat = 10 ^ 13 := rfl
  have e2 : MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat = 10 ^ 23 := rfl
  have e3 : BPS_DEN.toNat = 10 ^ 4 := rfl
  have e4 : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := rfl
  have e5 : MAX_PRICE.toNat = 10 ^ 12 := rfl
  have e6 : m.maxFrontBps.toUInt64.toNat = m.maxFrontBps.toNat := rfl
  have l := Nat.mul_le_mul_right m.markPrice.toNat (Nat.le_max_left m.oiLong.toNat m.oiShort.toNat)
  have s := Nat.mul_le_mul_right m.markPrice.toNat (Nat.le_max_right m.oiLong.toNat m.oiShort.toNat)
  rw [e2] at value
  refine ⟨⟨?_, ?_, ?_⟩, UInt64.le_iff_toNat_le.mpr order, ?_, ?_, ⟨cL, rL, ?_, ?_⟩, cS, rS, ?_, ?_⟩ <;>
    dsimp only [termsOf, bookOf] <;> omega

/-- The numbers of one up to date position. -/
structure Numbers (t : Impl.TradeStep.Terms) (b : Book) (x : Position) : Prop where
  now : TakeoverPiece.UpToDate t b x
  oneSide : x.long = 0 ∨ x.short = 0
  part : x.long + x.short ≤ (sideAt b x).units
  lock : x.lock ≤ x.mm

theorem numbers {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (isM : MarketOf c pid dex k) (up : UpToDate c p) :
    Numbers (termsOf (marketAt c k)) (bookOf (marketAt c k)) (read c p k) := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  have z : (0 : UInt64).toNat = 0 := rfl
  have nothing (s : Impl.Settle.Side) (t : Impl.Settle.Terms) (bps : UInt64) : Settle.marginNat t s 0 bps = 0 := by
    unfold Settle.marginNat
    rw [ite_eq_left rfl]
  unfold TradeDone.read
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, here⟩
  · rw [e]
    exact ⟨⟨⟨.inl rfl, Nat.zero_le _, .inl rfl⟩, (nothing _ _ _).symm, (nothing _ _ _).symm⟩, .inl rfl,
      UInt64.le_iff_toNat_le.mpr (Nat.zero_le _), UInt64.le_refl _⟩
  rw [e]
  dsimp only
  have sums := sane.1 [p] (by simp) (fun q hq => List.mem_singleton.mp hq ▸ is) k isM
  have mine : (positions c p).filter (·.market = k) = [l] := e
  simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, mine] at sums
  obtain ⟨sL, sS, owed, -⟩ := sums
  have rules := (sane.2.1 p is).2.2.2 l mem
  have flat := rules.2.2.2.1
  have empty := rules.2.2.2.2.1
  obtain ⟨gain, lock⟩ := up.2.1 l mem
  have settled := up.1 l mem
  rw [here] at gain settled
  have waits : l.posPnl = 0 ∨ Takeover.CannotPay (termsOf (marketAt c k)).toTerms (bookOf (marketAt c k)).pool := by
    refine Classical.or_iff_not_imp_left.mpr fun some => ?_
    unfold Takeover.CannotPay
    by_cases active : (marketAt c k).status = STATUS_ACTIVE
    · right
      rw [TradeBook.backing_toNat]
      refine Nat.lt_of_not_le fun enough => some (UInt64.toNat_inj.mp ?_)
      exact (ite_eq_right (fun c => c active) |>.trans (ite_eq_left enough)).symm.trans gain
    · exact .inl (beq_eq_false_iff_ne.mpr active)
  rcases flat with side | side | side
  · have raw := empty.mp side
    have zero := (sane.2.1 p is).1
    have x : (positionOf l).long = 0 ∧ (positionOf l).short = 0 := by
      unfold positionOf
      simp only [side, d.1, d.2.1, ite_false, and_self]
    have none_ : l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0 := by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
      exact zero.2.2.2 j (List.mem_range.mp hj) (.inr side)
    refine ⟨⟨⟨.inl ?_, owed, waits⟩, ?_, ?_⟩, .inl x.1, ?_, lock⟩
    · unfold asTrader
      rw [x.1, x.2]
      rfl
    · rw [x.1, x.2]
      exact (congrArg UInt64.toNat none_.2.1).trans (nothing _ _ _).symm
    · rw [x.1, x.2]
      exact (congrArg UInt64.toNat none_.2.2).trans (nothing _ _ _).symm
    · rw [x.1, x.2]
      exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  all_goals
    have some : l.rawBasis ≠ 0 := fun h => by
      have := empty.mpr h
      rw [side] at this
      first | exact d.1 this.symm | exact d.2.1 this.symm
    have notFlat : l.side ≠ SIDE_FLAT := fun h => some (empty.mp h)
    obtain ⟨entry, hmm, him⟩ := settled notFlat
    have x : (positionOf l).long + (positionOf l).short = l.rawBasis ∧
        ((positionOf l).long = 0 ∨ (positionOf l).short = 0) := by
      unfold positionOf
      simp only [side, d.2.2.1, d.2.2.2, ite_true, ite_false, UInt64.add_zero, UInt64.zero_add, true_and]
      first | exact .inr trivial | exact .inl trivial
    have at_ : sideAt (bookOf (marketAt c k)) (positionOf l) =
        ⟨index (marketAt c k) l.side, sideContracts l (marketAt c k), sideUnits l (marketAt c k)⟩ := by
      unfold sideAt positionOf bookOf index sideContracts sideUnits
      simp [side, d.2.2.1, some]
    have units : l.rawBasis.toNat ≤ (sideUnits l (marketAt c k)).toNat := by
      unfold sideUnits
      simp only [units, side, d.2.2.1, d.2.2.2, ite_true, ite_false] at sL sS
      simp only [side, d.2.2.1, beq_self_eq_true, ite_true, beq_iff_eq, ite_false]
      assumption
    have held : l.rawBasis.toNat = 0 ∨ (sideUnits l (marketAt c k)).toNat ≠ 0 := by
      have : l.rawBasis.toNat ≠ 0 := fun h => some (UInt64.toNat_inj.mp h)
      exact .inr (by omega)
    have margin (bps : UInt64) : Settle.marginNat (termsOf (marketAt c k)).toTerms
        (sideAt (bookOf (marketAt c k)) (positionOf l)) ((positionOf l).long + (positionOf l).short) bps =
          marginNeeded l (marketAt c k) bps := by
      rw [← PortfolioLegs.margin_same (slot := 0) held, x.1, at_]
      rfl
    refine ⟨⟨⟨.inr ?_, owed, waits⟩, ?_, ?_⟩, x.2, ?_, lock⟩
    · rw [at_]
      exact entry
    · rw [margin]
      exact hmm
    · rw [margin]
      exact him
    · rw [x.1, at_]
      exact UInt64.le_iff_toNat_le.mpr units

end Percolator.Core.Proofs.TakeoverDone
