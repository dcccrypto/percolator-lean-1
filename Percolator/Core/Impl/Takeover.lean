import Percolator.Core.Impl.TradeFill

/-!
# A takeover, without accounts and pointers

Whoever finds a position whose lock is not full may take it over, or a part of it, at the mark, and gets a fee. That is
a hand-over (`fill`): the taker gets the contracts, and the fee comes out of the lock of the position. Both portfolios
are up to date before, so a portfolio with a lock that is not full has no free money. All quantities are contracts.
-/
namespace Percolator.Core.Impl.Takeover

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle (Side most least greatest excess shareUp plus)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeFill

/-- Contracts that are worth at least `money` at the mark. -/
@[inline] def contractsFor (mark money : UInt64) : Scalar UInt64 := shareUp money POS_SCALE mark

/-- Money that covers every rounding of one piece: on a side that was cut, also the price of two contracts. -/
@[inline] def rounding (mark : UInt64) (s : Side) : UInt64 :=
  if s.units ≤ s.contracts then 6 else 6 + 2 * (mark / POS_SCALE)

/-- Contracts whose margin falls by at least `short` more than their fee, and by the rounding on top: each lowers the
    margin by `mmBps` of its value and costs `feeBps` of it. -/
@[inline] def enoughFor (t : Terms) (feeBps : UInt64) (s : Side) (short : UInt64) : Scalar UInt64 := do
  let money ← checkedAdd short (rounding t.mark s)
  let value ← shareUp money BPS_DEN (excess t.mmBps feeBps)
  contractsFor t.mark value

/-- **The smallest piece** that may be taken, and a rest must be larger. Its margin comes from its value, not from the
    market's minimum, and taking it lowers the margin by more than its fee.
    The second part grows as `mmBps - feeBps` shrinks. At 100,000 dollars per coin, on a side that was cut, it is worth
    about 5 dollars if the two are 400 apart, 20 dollars at 100, and 330 dollars at 6. If they are equal there is no
    such piece (`most`), and a position can only be taken whole. -/
@[inline] def smallestPiece (t : Terms) (feeBps : UInt64) (s : Side) : Scalar UInt64 := do
  let value ← shareUp t.minMargin BPS_DEN t.mmBps
  let priced ← contractsFor t.mark value
  let helps ← enoughFor t feeBps s 0
  return if t.mmBps ≤ feeBps then most else greatest 1 (greatest priced helps)

/-- How many of the `held` contracts must go until the lock, which lacks `short`, is full again and the fee is paid.
    All of them must go if the rest would be too small. -/
@[inline] def needed (t : Terms) (feeBps : UInt64) (s : Side) (held short smallest : UInt64) : Scalar UInt64 := do
  let enough ← enoughFor t feeBps s short
  let enough := greatest smallest enough
  return if excess held enough ≤ smallest then held else enough

/-- What is taken: what the taker `asks` for, but never more than needed. If more is needed after that, neither the
    piece nor half of what is still needed may be too small: then the next pieces never take more than that. -/
@[inline] def taken (asks needed smallest : UInt64) : Scalar UInt64 := do
  let qty := least asks needed
  Scalar.require (qty = needed || (smallest ≤ qty && smallest ≤ (needed - qty) / 2)) PErr.invalidParams
  return qty

/-- The fee: `feeBps` of the value taken, but no larger share of the lock than the share of the position's `had` units
    that goes. Everything is rounded down, so that taking a position in pieces never costs more fee. -/
@[inline] def feeFor (t : Terms) (feeBps : UInt64) (s : Side) (had held lock qty : UInt64) : Scalar UInt64 := do
  let value ← mulDivFloor qty t.mark POS_SCALE
  let fee ← bpsFloor value feeBps
  let units ← Scalar.ite (qty = held) (Scalar.pure had) (mulDivCeil qty s.units s.contracts)
  let share ← mulDivFloor lock units had
  return least fee share

/-- **The floor.** Unpaid gains in other markets protect a position only down to this part of its margin `mm`: three
    fifths. -/
@[inline] def floorOf (mm : UInt64) : Scalar UInt64 := mulDivFloor mm 3 5

/-- Who can be taken over: whose lock is not full, and either his money and the unpaid `gains` that count do not cover
    all his margins, or this position alone is below the floor. -/
@[inline] def allowed (p : Purse) (x : Position) (gains : UInt64) : Scalar Bool := do
  let all ← checkedAdd p.free p.locked
  let reach ← checkedAdd p.free x.lock
  let own := reach + least x.unpaid (most - reach)
  let limit ← floorOf x.mm
  return x.lock < x.mm && (all + least gains (most - all) < p.allMm || own < limit)

/-- The taker needs what somebody who opens a position needs: all locks are full, and money and `credit` cover the
    initial margins. -/
@[inline] def canCarry (q : Purse) (credit : UInt64) : Scalar Unit := do
  let money ← checkedAdd q.free q.locked
  Scalar.require (q.locked = q.allMm) PErr.insufficientMargin
  Scalar.require (excess q.allIm money ≤ credit) PErr.insufficientMargin

/-- One takeover. `x` with purse `p` loses contracts, `y` with purse `q` takes them and gets the fee. `young`: every
    active market where the taker has a position has a young price; so has this market. `other`: the taker's credit in
    all other markets. -/
@[inline] def takeOver (t : Terms) (feeBps asks gains : UInt64) (young : Bool) (other : UInt64) (m : Book)
    (x y : Position) (p q : Purse) : Scalar (Book × (Position × Purse) × (Position × Purse)) := do
  Scalar.require young PErr.oracleStale
  Scalar.require (← allowed p x gains) PErr.positionHealthy
  -- The taker holds nothing on the opposite side.
  Scalar.require ((x.long = 0 || y.short = 0) && (x.short = 0 || y.long = 0)) PErr.invalidParams
  let long := x.long != 0
  let side : Side := ⟨0, pick x.long m.long.contracts m.short.contracts, pick x.long m.long.units m.short.units⟩
  let held ← worth side (x.long + x.short)
  Scalar.require (0 < held) PErr.invalidParams
  let smallest ← smallestPiece t feeBps side
  let qty ← taken asks (← needed t feeBps side held (x.mm - x.lock) smallest) smallest
  let fee ← feeFor t feeBps side (x.long + x.short) held x.lock qty
  -- The fee leaves the lock first. The hand-over itself is at the mark and free.
  let paid := { x with lock := x.lock - fee }
  let (m, taker, loser) ← fillTaker long { t with feeBps := 0 } ⟨qty, 0⟩ 0 m y paid
  let gets ← checkedAdd taker.2.gets fee
  let p ← (← p.add x loser.1 loser.2).settled
  let q ← (← q.add y taker.1 { taker.2 with gets }).settled
  let (p, x) := topUp p loser.1
  let (q, y) := topUp q taker.1
  let credit ← Settle.credit t.toTerms m.pool y.unpaid
  canCarry q (plus other credit)
  return (m, (x, p), (y, q))

end Percolator.Core.Impl.Takeover
