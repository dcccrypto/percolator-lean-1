import Percolator.Core.Audit.TradeWords
import Percolator.Core.Impl.Takeover

/-! # The words of a takeover

One successful call, and what was asked, needed and taken, read from the chain. The sentences about the takeover are
written with these words. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.TakeoverText
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (legsIn)

/-- One takeover: `taker` asks for `asks` contracts of the position that `loser` has in `market`. -/
structure Hit where
  (before after : Chain) (pid dex market loser taker : Pubkey) (asks : UInt64)

/-- The position of `p` in market `k`, empty if it has none. -/
def positionAt (c : Chain) (p k : Pubkey) : Rec.Leg := (legsIn c p k).headD noPosition
/-- Money that a lock lacks. -/
def lacks (l : Rec.Leg) : Nat := l.cachedMm.toNat - l.lockedMm.toNat
def cash (h : Rec.Portfolio) : Nat := h.capital.toNat + h.totalLockedMm.toNat

namespace Hit
variable (h : Hit)
def m : Rec.Market := marketAt h.before h.market
def m' : Rec.Market := marketAt h.after h.market
/-- The position that is taken over, and the taker's in the same market. -/
def x : Rec.Leg := positionAt h.before h.loser h.market
def x' : Rec.Leg := positionAt h.after h.loser h.market
def y : Rec.Leg := positionAt h.before h.taker h.market
def y' : Rec.Leg := positionAt h.after h.taker h.market
/-- Contracts of the position before, and how many units of it are gone. -/
def held : Nat := contracts h.x h.m
def gone : Nat := h.x.rawBasis.toNat - h.x'.rawBasis.toNat

/-! ### How much is taken

The two numbers `smallest` and `enough` come from the program's own calculation. -/

def terms : TradeStep.Terms := {
  mark := h.m.markPrice, imBps := h.m.imBps, mmBps := h.m.mmBps, minMargin := h.m.minMm, lendBps := 0, active := true
  feeBps := 0, maxContracts := 0, premTop := 0, premSpeed := 0, lastSlot := 0, premium := false }
def side : Settle.Side := ⟨0, sideContracts h.x h.m, sideUnits h.x h.m⟩
def number (n : Query.Scalar UInt64) : Nat := match n.eval with
  | .ok n => n.toNat
  | .error _ => most
/-- **The smallest piece.** The market's settings say what it is worth in dollars. -/
def smallest : Nat := number (Takeover.smallestPiece h.terms h.m.liqFeeBps h.side)
/-- The contracts that fill the lock and pay the fee: what the lock lacks and the rounding, divided by the
    `mmBps - liqFeeBps` that each dollar taken brings. -/
def enough : Nat := number (Takeover.enoughFor h.terms h.m.liqFeeBps h.side (h.x.cachedMm - h.x.lockedMm))
/-- The contracts that pay for the rounding of one piece alone: a few of the smallest units;
    on a side that was cut, also
    what two of them are worth. -/
def spare : Nat := number (Takeover.enoughFor h.terms h.m.liqFeeBps h.side 0)
/-- **What is needed**: enough, but not less than the smallest piece; the whole position if no more than that is
    left. -/
def needed : Nat := let n := max h.smallest h.enough; if h.held - n ≤ h.smallest then h.held else n
/-- **What is taken**: what the taker asks for, but never more than needed. -/
def qty : Nat := min h.asks.toNat h.needed

open Classical in
/-- The unpaid gains of `p` that hold off a takeover: in full, in every active market with a young price. -/
noncomputable def gains (p : Pubkey) : Nat := ((positions h.before p).map fun l =>
  let m := marketAt h.before l.market
  if m.status = STATUS_ACTIVE ∧ Young h.before m then l.posPnl.toNat else 0).sum
end Hit

end Percolator.Core.Audit.TakeoverText
