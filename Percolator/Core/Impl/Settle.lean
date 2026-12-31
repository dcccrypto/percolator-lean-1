import Percolator.Layout
import LeanSVM.Verify.DslArithU128Core

/-!
# Settling one position, without accounts and pointers

`refresh` books what the price did to one position since it was last settled, pays the trader's gains if the market
can pay them, and sets the margins again. It does not know who asks for it: refresh, trade and liquidation all start
with it. The handler checks the accounts, reads the numbers, and writes them back.

A liquidation that finds nobody to take over the position cuts the other side of the market: its traders keep their
`units`, but all units of that side together stand for fewer contracts than before.
-/
namespace Percolator.Core.Impl.Settle

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator

/-- Numbers of the market that settling only reads. -/
structure Terms where
  (mark imBps mmBps minMargin lendBps : UInt64)
  /-- False once the market winds down. Gains then wait for the final payout. -/
  active : Bool

/-- The side of the market on which the position is: its price and funding counter, the contracts that are open,
    and the units that all its traders hold. Never cut: as many units as contracts. -/
structure Side where
  (k contracts units : UInt64)

/-- Money of the market that settling can move. -/
structure Pool where
  /-- Losses waiting for winners, and cross-margin buffer. -/
  (cash crossMarginBuffer : UInt64)
  /-- Gains owed to traders and not yet paid. -/
  owed : UInt64
  /-- Cross-margin buffer lent to pay winners early. -/
  lent : UInt64

/-- One trader's numbers. `cash` is the free money plus the margin locked for this market. -/
structure Trader where
  (cash units entryK unpaid : UInt64)
  /-- Initial and maintenance margin of this position. -/
  (im mm : UInt64)

/-- The largest number. Amounts that do not fit are cut to it, so that nobody can block a position by its size. -/
@[inline] def most : UInt64 := 0xFFFFFFFFFFFFFFFF
@[inline] def least (a b : UInt64) : UInt64 := if a ≤ b then a else b
@[inline] def greatest (a b : UInt64) : UInt64 := if a ≤ b then b else a
/-- `a - b`, or 0 if `b` is larger. -/
@[inline] def excess (a b : UInt64) : UInt64 := if b ≤ a then a - b else 0

/-- `a * b / d`, rounded down, or `most`. -/
@[inline] def shareDown (a b d : UInt64) : Scalar UInt64 :=
  Scalar.ite (d ≤ mulHi64 a b) (Scalar.pure most) (mulDivFloor a b d)
/-- `a * b / d`, rounded up, or `most`. -/
@[inline] def shareUp (a b d : UInt64) : Scalar UInt64 := do
  let q ← shareDown a b d
  return if q = most || q * d = a * b then q else q + 1

/-- Money paid by a loser first repays the cross-margin buffer and then waits in the pool for winners. -/
@[inline] def collect (p : Pool) (money : UInt64) : Scalar Pool := do
  let repaid := least money p.lent
  let crossMarginBuffer ← checkedAdd p.crossMarginBuffer repaid
  let cash ← checkedAdd p.cash (money - repaid)
  return { p with cash, crossMarginBuffer, lent := p.lent - repaid }

/-- Book the position's gain or loss up to counter `k`. A loss uses up unpaid gains, then cash. The third result is
    the part of the loss that the trader cannot pay. -/
@[inline] def settle (k : UInt64) (p : Pool) (x : Trader) : Scalar (Pool × Trader × UInt64) := do
  let won ← shareDown x.units (excess k x.entryK) (POS_SCALE * K_SCALE)
  let lost ← shareUp x.units (excess x.entryK k) (POS_SCALE * K_SCALE)
  let won := least won (most - greatest p.owed x.unpaid)
  let gains := x.unpaid + won
  let fromGains := least lost gains
  let fromCash := least (lost - fromGains) x.cash
  let owed ← checkedSub (p.owed + won) fromGains
  let p ← collect { p with owed } fromCash
  return (p, { x with cash := x.cash - fromCash, entryK := k, unpaid := gains - fromGains },
          lost - fromGains - fromCash)

/-- What the pool can pay winners: the money that losers paid, and cross-margin buffer that may still be lent, up to the
    market's limit. -/
@[inline] def poolFunds (t : Terms) (p : Pool) : Scalar UInt64 := do
  let all := p.crossMarginBuffer + least p.lent (most - p.crossMarginBuffer)
  let limit ← bpsFloor all t.lendBps
  checkedAdd p.cash (least p.crossMarginBuffer (excess limit p.lent))

/-- `a + b`, or `most`. -/
@[inline] def plus (a b : UInt64) : UInt64 := a + least b (most - a)

/-- What an unpaid gain counts towards initial margins: of everything that the market owes it can pay `funds` now, and
    each gain counts in that share. A market that is not active counts nothing. -/
@[inline] def credit (t : Terms) (p : Pool) (unpaid : UInt64) : Scalar UInt64 := do
  let money ← poolFunds t p
  Scalar.ite (!t.active || p.owed = 0) (Scalar.pure 0) (shareDown unpaid (least money p.owed) p.owed)

/-- What is paid now of the unpaid gain `unpaid`, where `money` is what `poolFunds` gives. All of it if the market can
    pay everything it owes. Otherwise, with `inPart`, what the pool holds beyond what the market owes to others; no
    cross-margin buffer is lent for a part. A market that is not active pays nothing. -/
@[inline] def payable (inPart active : Bool) (p : Pool) (money unpaid : UInt64) : UInt64 :=
  if !active then 0
  else if p.owed ≤ money then unpaid
  else if inPart then excess p.cash (excess p.owed unpaid)
  else 0

/-- Pay what is payable of the trader's gain. Cross-margin buffer may be lent to pay in full, up to the market's limit.
    -/
@[inline] def payGains (inPart : Bool) (t : Terms) (p : Pool) (x : Trader) : Scalar (Pool × Trader) := do
  let money ← poolFunds t p
  let paid := payable inPart t.active p money x.unpaid
  let fromPool := least paid p.cash
  let lent := paid - fromPool
  let crossMarginBuffer ← checkedSub p.crossMarginBuffer lent
  let owed ← checkedSub p.owed paid
  let cash ← checkedAdd x.cash paid
  return ({ p with owed, cash := p.cash - fromPool, crossMarginBuffer, lent := p.lent + lent },
          { x with cash, unpaid := x.unpaid - paid })

/-- `bps` of the value of `contracts` at the mark, both rounded up. -/
@[inline] def shareOfValue (mark contracts bps : UInt64) : Scalar UInt64 := do
  let value ← mulDivCeil contracts mark POS_SCALE
  bpsCeil value bps

/-- Contracts that `units` of this side stand for, rounded up. -/
@[inline] def contractsOf (s : Side) (units : UInt64) : Scalar UInt64 :=
  Scalar.ite (s.units ≤ s.contracts) (Scalar.pure units) (mulDivCeil units s.contracts s.units)

/-- Margin at the rate `bps`: at least the market's minimum. On a cut side a little more, for rounding losses. -/
@[inline] def marginFor (t : Terms) (s : Side) (units contracts bps : UInt64) : Scalar UInt64 := do
  let share ← shareOfValue t.mark contracts bps
  let extra := if s.units ≤ s.contracts || contracts = 0 then 0 else (contracts - 1) / 2_000_000 + 1
  let margin ← checkedAdd share extra
  return if units = 0 then 0 else greatest margin t.minMargin

/-- Set both margins for the position as it is now. Of `cash`, `least mm cash` is locked for this position. -/
@[inline] def setMargins (t : Terms) (s : Side) (x : Trader) : Scalar Trader := do
  let contracts ← contractsOf s x.units
  let mm ← marginFor t s x.units contracts t.mmBps
  let im ← marginFor t s x.units contracts t.imBps
  return { x with mm, im }

/-- Bring one position up to date. The third result is the part of a loss that the trader cannot pay; whoever calls
    this decides what then happens. -/
@[inline] def refresh (t : Terms) (s : Side) (p : Pool) (x : Trader) : Scalar (Pool × Trader × UInt64) := do
  let (p, x, unpayable) ← settle s.k p x
  let (p, x) ← payGains true t p x
  let x ← setMargins t s x
  return (p, x, unpayable)

end Percolator.Core.Impl.Settle
