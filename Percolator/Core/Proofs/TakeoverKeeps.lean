import Percolator.Core.Proofs.TakeoverFine

/-!
# What a takeover does to its market

It is a hand-over at the mark without a fee, between two positions that are settled. So the market keeps its contracts,
its money and its premium average; only the units of one side and the count of open positions change.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith read purseOf one_record)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TradeEffects (Sound heldOf)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)

/-- **The market keeps its contracts, its money, its premium average and its fees.** -/
structure MarketKept (m m' : Book) : Prop where
  long : m'.long.contracts = m.long.contracts
  short : m'.short.contracts = m.short.contracts
  pool : m'.pool = m.pool
  premium : m'.premium = m.premium
  since : m'.premiumSlot = m.premiumSlot
  owed : m'.fundingOwed = m.fundingOwed
  fees : m'.fees = m.fees
  /-- Each side keeps at least as many units as contracts, and no more than a side may have. -/
  cut : m'.long.contracts ≤ m'.long.units ∧ m'.short.contracts ≤ m'.short.units
  small : m'.long.units ≤ MAX_RAW ∧ m'.short.units ≤ MAX_RAW

/-- The same from the calculation alone. -/
theorem kept_of {i : Input} {o : Output} {b : Between} (limits : Proofs.TradeReduces.InLimits i.t i.m)
    (part : i.x.long + i.x.short ≤ (TakeoverPiece.sideAt i.m i.x).units) (facts : TakeoverMoney.Facts i o b) :
    MarketKept i.m o.m := by
  obtain ⟨s', took, added, hand, -⟩ := facts.hand
  have sides : (TakeoverPiece.sideAt i.m i.x).contracts.toNat ≤ (TakeoverPiece.sideAt i.m i.x).units.toNat := by
    unfold TakeoverPiece.sideAt
    split
    · exact limits.long.1
    · exact limits.short.1
  have moved := Proofs.TradeSides.move_ok (UInt64.le_iff_toNat_le.mpr sides) part facts.held facts.qty.2.1 hand.moved
  have same : s'.contracts = (TakeoverPiece.sideAt i.m i.x).contracts := by
    have := moved.contracts
    exact UInt64.toNat_inj.mp (by
      change s'.contracts.toNat + b.qty.toNat = (TakeoverPiece.sideAt i.m i.x).contracts.toNat + b.qty.toNat at this
      omega)
  have long : i.m.long.contracts ≤ i.m.long.units ∧ i.m.long.units ≤ MAX_RAW :=
    ⟨UInt64.le_iff_toNat_le.mpr limits.long.1, limits.long.2.1⟩
  have short : i.m.short.contracts ≤ i.m.short.units ∧ i.m.short.units ≤ MAX_RAW :=
    ⟨UInt64.le_iff_toNat_le.mpr limits.short.1, limits.short.2.1⟩
  have sides := hand.sides
  by_cases c : i.x.long = 0
  · have at_ : TakeoverPiece.sideAt i.m i.x = i.m.short := by
      unfold TakeoverPiece.sideAt
      simp [c]
    rw [ite_eq_right (show ¬ ({ i.x with lock := i.x.lock - b.fee } : Position).long ≠ 0 from fun ne => ne c)] at sides
    obtain ⟨es, el, -⟩ := sides
    rw [at_] at same
    refine ⟨by rw [el], by rw [es, same], hand.pool.1, hand.pool.2.2.1, hand.pool.2.2.2.1,
      hand.pool.2.2.2.2, hand.pool.2.1,
      ⟨by rw [el]; exact long.1, by rw [es]; exact moved.less⟩,
      ⟨by rw [el]; exact long.2, by rw [es]; exact moved.small⟩⟩
  · have at_ : TakeoverPiece.sideAt i.m i.x = i.m.long := by
      unfold TakeoverPiece.sideAt
      simp [c]
    rw [ite_eq_left (show ({ i.x with lock := i.x.lock - b.fee } : Position).long ≠ 0 from c)] at sides
    obtain ⟨el, es, -⟩ := sides
    rw [at_] at same
    refine ⟨by rw [el, same], by rw [es], hand.pool.1, hand.pool.2.2.1, hand.pool.2.2.2.1,
      hand.pool.2.2.2.2, hand.pool.2.1,
      ⟨by rw [el]; exact moved.less, by rw [es]; exact short.1⟩,
      ⟨by rw [el]; exact moved.small, by rw [es]; exact short.2⟩⟩

/-- **The takeover leaves its market's contracts, money, premium average and fees.** -/
theorem market_kept {h : Hit} (_done : Done h) (_sane : Sane h.before h.pid h.dex) {gains : UInt64}
    {o : Output} {b : Between} (f : Filled h gains o b) : MarketKept (bookOf h.m) o.m := by
  have all := f.fine
  exact kept_of all.limits all.loser.part (f.facts)

/-- So the market keeps everything but the units of its sides and the count of open positions. -/
theorem marketWith_kept {r : Rec.Market} {b : Book} (kept : MarketKept (bookOf r) b) :
    marketWith r b =
      { r with
        rawBasisLong := b.long.units
        rawBasisShort := b.short.units
        activeLegs := b.openLegs } := by
  unfold marketWith
  rw [kept.long, kept.short, kept.pool, kept.premium, kept.since, kept.owed, kept.fees]
  rfl

end Percolator.Core.Proofs.TakeoverDone
