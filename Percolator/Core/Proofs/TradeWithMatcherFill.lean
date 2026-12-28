import Percolator.Core.Impl.TradeWithMatcher
import Percolator.Core.Proofs.TradeSums

/-!
# One traded market of Op 23

`step_ok`: if the program fills a quote, the quote is within the taker's order, and the fill is the one of the
calculation (`TradeBatch.Offer.run`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherFill

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core.Impl
open Percolator.Core.Impl.TradeFill hiding Order
open Percolator.Core.Impl.TradeRecords (St Filled Stepped termsOf bookOf)
open Percolator.Core.Impl.TradeWithMatcher (accept fillCalc stepCalc Order Quote)
open Percolator.Core.Proofs.TradeBatch (Offer Result)
open Percolator.Core.Proofs.TradeSums (resultOf Added tally_ok)

/-- The quote is within the order. `had` is what the taker holds on the other side. -/
structure Accepted (buys onlyReduce : UInt64) (most limit price size had : UInt64) : Prop where
  some : 0 < size ∧ size ≤ most
  real : 0 < price ∧ price ≤ MAX_PRICE
  within : if buys ≠ 0 then price ≤ limit else limit ≤ price
  reduces : onlyReduce = 0 ∨ size ≤ had

theorem accept_ok {buys onlyReduce most limit price size had : UInt64}
    (h : (accept buys onlyReduce most limit price size had).eval = .ok ()) :
    Accepted buys onlyReduce most limit price size had := by
  simp only [accept, Scalar.eval_ok_bind, Scalar.eval_ok_require, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne] at h
  obtain ⟨_, h1, _, h2, _, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, h4⟩
  simp only [TradeFill.pick_eq] at h3
  by_cases b : buys = 0 <;> simp only [b, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] at h3 ⊢
  all_goals
    refine Decidable.byContradiction fun worse => ?_
    simp [worse] at h3

/-- The fill as the calculation takes it: `x` is the taker's position, `y` the maker's. -/
def offerOf (buys price size slot : UInt64) (w : TradeRecords.Market) (x y : Position) : Offer :=
  ⟨termsOf w, ⟨size, price⟩, slot, bookOf w, buys != 0, x, y⟩

structure FilledWell (buys onlyReduce most limit price size slot : UInt64) (w : TradeRecords.Market) (x y : Position)
    (v : Filled) : Prop where
  /-- The market has a price, and it is active (0) or winds down (1). -/
  market : w.mark ≠ 0 ∧ (w.word0 >>> 32) &&& 0xFF ≤ 1
  order : ∃ had, (worth ⟨pick buys w.kS w.kL, pick buys w.cS w.cL, pick buys w.uS w.uL⟩
    (pick buys x.short x.long)).eval = .ok had ∧ Accepted buys onlyReduce most limit price size had
  run : (offerOf buys price size slot w x y).run.eval = .ok (resultOf v)

theorem fillCalc_ok {buys onlyReduce most limit price size slot : UInt64} {w : TradeRecords.Market} {x y : Position}
    {v : Filled}
    (h : (fillCalc buys onlyReduce most limit price size slot w x y).eval = .ok v) :
    FilledWell buys onlyReduce most limit price size slot w x y v := by
  simp only [fillCalc, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq] at h
  obtain ⟨_, h1, had, h2, _, h3, ⟨m, ⟨a, n⟩, b, k⟩, h4, rfl⟩ := h
  refine ⟨h1, ⟨had, h2, accept_ok h3⟩, ?_⟩
  simp only [Offer.run, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, h4, rfl⟩

/-- **One traded market**: the fill is good, and its tallies are added to the sums. -/
theorem step_ok {s : St} {o : Order} {q : Quote} {w : TradeRecords.Market} {x y : Position} {r : Stepped}
    (h : (stepCalc s o q w x y).eval = .ok r) :
    FilledWell o.buys.toUInt64 o.onlyReduce.toUInt64 o.qty o.limit q.price q.size s.slot w x y
      r.filled ∧
      Added s r.next [r.filled] := by
  simp only [stepCalc, Scalar.eval_ok_bind] at h
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨rfl, added⟩ := tally_ok h2
  exact ⟨fillCalc_ok h1, added⟩

end Percolator.Core.Proofs.TradeWithMatcherFill
