import Percolator.Core.Proofs.TradeAfter
import Percolator.Core.Proofs.TradeFirstPass
import Percolator.Core.Proofs.TradeSignedFill

/-!
# Op 11 is one of the two trades

`isTrade` and `runs`: what `TradeAfter.after_ok` asks of an operation, for Op 11.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedAfter

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Impl.Trade (call Order)
open Percolator.Core.Proofs.TradeSignedFill (FilledWell offerOf step_ok)

/-- What Op 11 knows of a fill: it is the one that both signed. -/
def Good (slot : UInt64) (o : Order) (_ : Unit) (w : Impl.TradeRecords.Market) (x y : Position)
    (v : Impl.TradeRecords.Filled) : Prop :=
  FilledWell o.buyerOnly.toUInt64 o.sellerOnly.toUInt64 o.qty o.price slot w x y v

/-- The fill as the calculation takes it. -/
def offer (slot : UInt64) (o : Order) (_ : Unit) (w : Impl.TradeRecords.Market) (x y : Position) : TradeBatch.Offer :=
  offerOf o.price o.qty slot w x y

theorem isTrade : TradeFolds.IsTrade call 1 2 Good where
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

theorem isLook : TradeFirstPass.IsLook call 1 2 false where
  taker := rfl
  maker := rfl
  position := rfl
  row := rfl
  start _ _ := rfl
  look s r l m p q s' ok := by
    change ((Impl.Trade.lookCalc r.capT r.capM l.qty s.slot s.counts m p q >>= fun v =>
      Pure.pure { s with counts := v }) : Scalar Impl.TradeRecords.St).eval =
        .ok s' at ok
    rw [Scalar.eval_ok_bind] at ok
    obtain ⟨v, look, ok⟩ := ok
    rw [Scalar.eval_ok_pure] at ok
    subst ok
    simp only [Impl.Trade.lookCalc] at look
    by_cases none : l.qty = 0
    · rw [ite_eq_left (beq_iff_eq.mpr none)] at look
      simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at look
      obtain ⟨_, taker, _, maker, rfl⟩ := look
      exact ⟨rfl, fun _ => ⟨taker, maker⟩, fun no => nomatch no⟩
    · rw [ite_eq_right fun h => none (beq_iff_eq.mp h), Scalar.eval_ok_pure] at look
      subst look
      exact ⟨rfl, fun h => absurd h none, fun no => nomatch no⟩

end Percolator.Core.Proofs.TradeSignedAfter
