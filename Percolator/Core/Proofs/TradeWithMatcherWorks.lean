import Percolator.Core.Proofs.AfterWorks
import Percolator.Core.Proofs.TradeWithMatcherAfter
import Percolator.Core.Proofs.TradeWithMatcherStep

/-!
# One traded market of Op 23 succeeds

The other direction of `TradeWithMatcherFill.step_ok`: `well` and `step` are what `AfterWorks.after_works` asks of an
operation.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherWorks

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Impl.TradeFill (Position pick worth)
open Percolator.Core.Impl.TradeRecords (Filled St)
open Percolator.Core.Impl.TradeWithMatcher (accept fillCalc stepCalc Order Quote)
open Percolator.Core.Proofs.TradeBatch (Offer)
open Percolator.Core.Proofs.TradeWithMatcherFill
open Percolator.Core.Proofs.TradeWithMatcherAfter (Good offer)
open Percolator.Core.Proofs.PassWorks (Fits)

theorem accept_works {buys onlyReduce most limit price size had : UInt64}
    (h : Accepted buys onlyReduce most limit price size had) :
    (accept buys onlyReduce most limit price size had).eval = .ok () := by
  simp only [accept, Scalar.eval_ok_bind, Scalar.eval_ok_require, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne]
  refine ⟨(), h.some, (), h.real, (), ?_, h.reduces⟩
  have within := h.within
  simp only [TradeFill.pick_eq]
  by_cases b : buys = 0
  · rw [ite_eq_right fun no => no b] at within
    simp [b, within]
  · rw [ite_eq_left b] at within
    simp [b, within]

theorem fillCalc_works {buys onlyReduce most limit price size slot : UInt64} {w : Impl.TradeRecords.Market}
    {x y : Position}
    {v : Filled} (h : FilledWell buys onlyReduce most limit price size slot w x y v) :
    (fillCalc buys onlyReduce most limit price size slot w x y).eval = .ok v := by
  obtain ⟨market, ⟨had, worth_, accepted⟩, run⟩ := h
  simp only [Offer.run, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at run
  obtain ⟨⟨m, ⟨a, n⟩, b, k⟩, filled, is⟩ := run
  obtain ⟨m', a', b', n', k'⟩ := v
  simp only [TradeSums.resultOf, TradeBatch.Result.mk.injEq] at is
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := is
  simp only [fillCalc, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq]
  exact ⟨(), market, had, worth_, (), accept_works accepted, _, filled, rfl⟩

/-- A good fill whose sums fit is done. -/
theorem step (s : St) (g : Unit) (o : Order) (q : Quote) (w : Impl.TradeRecords.Market) (x y : Position) (v : Filled)
    (good : Good s.slot o q w x y v) (fits : Fits s [v]) :
    ∃ r, (Impl.TradeWithMatcher.call.perAnswer.step s g o q w x y).eval = .ok r := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := fits
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at a1 a2 a3 a4 a5 a6 a7
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at a8 a9
  have word : ((if v.n.needsInitial then (1 : UInt64) else 0) + (if v.k.needsInitial then 65536 else 0)).toNat =
      TradeSums.ofBool v.n.needsInitial + 65536 * TradeSums.ofBool v.k.needsInitial := by
    cases v.n.needsInitial <;> cases v.k.needsInitial <;> rfl
  have room : Percolator.Core.Impl.TradeWithMatcher.Room s v :=
    ⟨a1, a2, a3, a4, by rw [word]; omega, a6, a7, a8, a9⟩
  refine ⟨⟨v, Impl.TradeWithMatcher.summed s v⟩, ?_⟩
  change (stepCalc s o q w x y).eval = _
  simp only [stepCalc, Scalar.eval_ok_bind]
  exact ⟨v, fillCalc_works good, (Percolator.Core.Impl.TradeWithMatcher.tally_eval s v).1 room⟩

end Percolator.Core.Proofs.TradeWithMatcherWorks

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherWorks."
