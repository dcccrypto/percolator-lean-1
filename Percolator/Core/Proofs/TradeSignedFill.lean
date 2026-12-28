import Percolator.Core.Impl.Trade
import Percolator.Core.Proofs.TradeSums
import Percolator.Core.Proofs.TradeMoney

/-!
# One traded market of Op 11

`step_ok`: if the program fills an order, the order's conditions hold, and the fill is the one of the calculation
(`TradeBatch.Offer.run`, the buyer taking).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedFill

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core.Impl
open Percolator.Core.Impl.TradeFill hiding Order
open Percolator.Core.Impl.TradeRecords (St Filled Stepped termsOf bookOf)
open Percolator.Core.Impl.Trade (fillCalc stepCalc Order)
open Percolator.Core.Proofs.TradeBatch (Offer Result)
open Percolator.Core.Proofs.TradeSums (resultOf Added tally_ok)

/-- The fill as the calculation takes it: `x` is the buyer's position, `y` the seller's. -/
def offerOf (price size slot : UInt64) (w : TradeRecords.Market) (x y : Position) : Offer :=
  ⟨termsOf w, ⟨size, price⟩, slot, bookOf w, true, x, y⟩

structure FilledWell (buyerOnly sellerOnly size price slot : UInt64) (w : TradeRecords.Market) (x y : Position)
    (v : Filled) : Prop where
  /-- The market has a price, and it is active (0) or winds down (1). -/
  market : w.mark ≠ 0 ∧ (w.word0 >>> 32) &&& 0xFF ≤ 1
  price_le : price ≤ MAX_PRICE
  buyer : ∃ held, (worth (bookOf w).short x.short).eval = .ok held ∧ (buyerOnly = 0 ∨ size ≤ held)
  seller : ∃ held, (worth (bookOf w).long y.long).eval = .ok held ∧ (sellerOnly = 0 ∨ size ≤ held)
  run : (offerOf price size slot w x y).run.eval = .ok (resultOf v)

theorem fillCalc_ok {buyerOnly sellerOnly size price slot : UInt64} {w : TradeRecords.Market} {x y : Position}
    {v : Filled} (h : (fillCalc buyerOnly sellerOnly size price slot w x y).eval = .ok v) :
    FilledWell buyerOnly sellerOnly size price slot w x y v := by
  simp only [fillCalc, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨_, h1, _, h2, short, h3, long, h4, _, h5, _, h6, ⟨m, ⟨a, n⟩, b, k⟩, h7, rfl⟩ := h
  refine ⟨h1, h2, ⟨short, h3, h5⟩, ⟨long, h4, h6⟩, ?_⟩
  simp only [offerOf, Offer.run, TradeFill.fillTaker_eq, ite_true, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, ⟨_, h7, rfl⟩, rfl⟩

/-- **One traded market**: the fill is good, and its tallies are added to the sums. -/
theorem step_ok {s : St} {o : Order} {w : TradeRecords.Market} {x y : Position} {r : Stepped}
    (h : (stepCalc s o w x y).eval = .ok r) :
    FilledWell o.buyerOnly.toUInt64 o.sellerOnly.toUInt64 o.qty o.price s.slot w x y r.filled ∧
      Added s r.next [r.filled] := by
  simp only [stepCalc, Scalar.eval_ok_bind] at h
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨rfl, added⟩ := tally_ok h2
  exact ⟨fillCalc_ok h1, added⟩

end Percolator.Core.Proofs.TradeSignedFill
