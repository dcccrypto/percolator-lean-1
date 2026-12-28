import Percolator.Core.Proofs.TakeoverNumbers
import Percolator.Core.Proofs.TakeoverOpened
import Percolator.Core.Proofs.TradeSentence11

/-!
# The one fill inside an accepted takeover

`TakeoverDone.Done` says that `takeOver` succeeds on the numbers of the records, and `TakeoverSteps` takes that apart.
Here the hand-over is restated as a fill between a buyer and a seller, next to what was written. Every obligation is
proved from this.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps steps_iff)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith read purseOf Stored SameAccount otherCredit)

end Percolator.Core.Proofs.TakeoverDone

namespace Percolator.Core.Audit.TakeoverText.Hit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Proofs.TradeDone (termsOf read)
variable (h : Hit)
/-- The loser's position before, as the calculation reads it, and the taker's. -/
def pos : Position := read h.before h.loser h.market
def tpos : Position := read h.before h.taker h.market
/-- Who is the buyer of the fill: the taker of a long position, the loser of a short one. -/
def buyer : Pubkey := if h.pos.long = 0 then h.loser else h.taker
def seller : Pubkey := if h.pos.long = 0 then h.taker else h.loser
/-- The position that the fill starts from: the fee has left the loser's lock. -/
def start (fee : UInt64) (p : Pubkey) : Position :=
  if p = h.loser then { h.pos with lock := h.pos.lock - fee } else h.tpos
def fillTerms : Percolator.Core.Impl.TradeStep.Terms := { termsOf h.m with feeBps := 0 }
end Percolator.Core.Audit.TakeoverText.Hit

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps steps_iff)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith read purseOf Stored SameAccount otherCredit)

/-- **`Opened`, and the hand-over as a fill** between the buyer and the seller. -/
structure Filled (h : Hit) (gains : UInt64) (o : Output) (b : Between) : Prop
    extends Opened h gains o b where
  run : (fill h.fillTerms ⟨b.qty, 0⟩ 0 (bookOf h.m) (h.start b.fee h.buyer) (h.start b.fee h.seller)).eval =
    .ok (o.m, (if h.pos.long = 0 then b.x else b.y, if h.pos.long = 0 then b.tx else b.ty),
      (if h.pos.long = 0 then b.y else b.x, if h.pos.long = 0 then b.ty else b.tx))

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf TradeDone.termsOf TradeDone.bookOf

theorem filled {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    ∃ gains o b, Filled h gains o b := by
  obtain ⟨gains, o, b, opened_⟩ := opened done sane
  refine ⟨gains, o, b, opened_, ?_⟩
  obtain ⟨m', x', p', y', q'⟩ := o
  have s := opened_.steps
  have fill_ := s.fill
  have ne : h.taker ≠ h.loser := done.two.symm
  have pos : TradeDone.read h.before h.loser h.market = h.pos := by simp only [Hit.pos]
  have tpos : TradeDone.read h.before h.taker h.market = h.tpos := by simp only [Hit.tpos]
  unfold inputOf at fill_
  rw [pos, tpos] at fill_
  simp only [TradeFill.fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at fill_
  obtain ⟨⟨m2, ⟨a, ta⟩, c, tc⟩, fill_, e1, e2, e3⟩ := fill_
  subst e1
  by_cases long : h.pos.long = 0
  all_goals
    simp only [long, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true,
      Prod.mk.injEq] at fill_ e2 e3
    obtain ⟨rfl, rfl⟩ := e2
    obtain ⟨rfl, rfl⟩ := e3
    simp only [Hit.buyer, Hit.seller, Hit.start, Hit.fillTerms, long, ↓reduceIte, ne]
    exact fill_

end Percolator.Core.Proofs.TakeoverDone
