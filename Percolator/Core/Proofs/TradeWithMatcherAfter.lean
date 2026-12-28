import Percolator.Core.Proofs.TradeAfter
import Percolator.Core.Proofs.TradeFirstPass
import Percolator.Core.Proofs.TradeWithMatcherFill

/-!
# Op 23 is one of the two trades

`isTrade` and `runs`: what `TradeAfter.after_ok` asks of an operation, for Op 23.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherAfter

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Impl.TradeWithMatcher (call Quote)
open Percolator.Core.Proofs.TradeWithMatcherFill (FilledWell offerOf step_ok)

/-- What Op 23 knows of a fill: it is within the taker's order. -/
def Good (slot : UInt64) (o : Impl.TradeWithMatcher.Order) (q : Quote) (w : Impl.TradeRecords.Market) (x y : Position)
    (v : Impl.TradeRecords.Filled) : Prop :=
  FilledWell o.buys.toUInt64 o.onlyReduce.toUInt64 o.qty o.limit q.price q.size slot w x y v

/-- The fill as the calculation takes it. -/
def offer (slot : UInt64) (o : Impl.TradeWithMatcher.Order) (q : Quote) (w : Impl.TradeRecords.Market)
    (x y : Position) :
    TradeBatch.Offer := offerOf o.buys.toUInt64 q.price q.size slot w x y

theorem isTrade : TradeFolds.IsTrade call 1 3 Good where
  taker := rfl
  maker := rfl
  position := rfl
  row := rfl
  step _ _ _ _ _ _ _ _ ok := step_ok ok
  marketWords _ := rfl
  takerWords _ := rfl
  makerWords _ := rfl

theorem atEnd : call.atEnd = Impl.TradeRecords.atEnd := rfl

theorem runs (slot : UInt64) : TradeAfter.Runs (Good slot) (offer slot) where
  sides _ _ _ _ _ := ⟨rfl, rfl⟩
  run _ _ _ _ _ _ good := good.run

/-! ### The first pass -/

theorem isLook : TradeFirstPass.IsLook call 1 3 true where
  taker := rfl
  maker := rfl
  position := rfl
  row := rfl
  start _ _ := rfl
  look s r l m p q s' ok := by
    change ((Impl.TradeWithMatcher.lookCalc r.capT r.capM l.qty s.slot s.counts m p q >>= fun v =>
      Pure.pure { s with counts := v }) : Scalar Impl.TradeRecords.St).eval =
        .ok s' at ok
    rw [Scalar.eval_ok_bind] at ok
    obtain ⟨v, look, ok⟩ := ok
    rw [Scalar.eval_ok_pure] at ok
    subst ok
    simp only [Impl.TradeWithMatcher.lookCalc, Scalar.eval_ok_bind] at look
    obtain ⟨_, maker, look⟩ := look
    by_cases none : l.qty = 0
    · rw [ite_eq_left (beq_iff_eq.mpr none)] at look
      simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at look
      obtain ⟨_, taker, rfl⟩ := look
      exact ⟨rfl, fun _ => ⟨taker, maker⟩, fun _ => maker⟩
    · rw [ite_eq_right fun h => none (beq_iff_eq.mp h), Scalar.eval_ok_pure] at look
      subst look
      exact ⟨rfl, fun h => absurd h none, fun _ => maker⟩

end Percolator.Core.Proofs.TradeWithMatcherAfter
