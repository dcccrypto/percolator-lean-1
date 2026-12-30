import Percolator.Core.Impl.Settle

/-!
# Bringing a whole portfolio up to date, without accounts and pointers

1. Every position is settled against its own unpaid gain and its own locked money only. What is left of a loss is its
   `debt`. Money that no position needs any more, and gains that are paid now, become free.
2. All free money then pays the debts, in the order of the list. So no gain comes too late to help.
3. A position whose debt is still not paid is broke. The refresh is refused then. The other call closes exactly these
   positions, and is refused if there are none.
4. If free money is left, it fills the locks up to the maintenance margin.
-/
namespace Percolator.Core.Impl.Portfolio

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator.Core.Impl.Settle

/-- The market has a price (`mark` is not 0), and it is at most `maxAge` slots old. -/
@[inline] def young (mark slot last maxAge : UInt64) : Bool := mark != 0 && excess slot last ≤ maxAge

/-- What only closing needs to know about the market. -/
structure Rest where
  /-- The other side: contracts that are open and units that its traders hold. -/
  (contracts units : UInt64)
  /-- Money of the market for bad debt. -/
  buffer : UInt64
  openPositions : UInt64
  /-- The price is young enough, or the market winds down. -/
  mayClose : Bool

/-- One position with its market. `trader.cash` is only the money locked for this position, and `debt` the part of its
    loss that is still to be paid. -/
structure Position where
  (terms : Terms) (side : Side) (pool : Pool) (rest : Rest) (trader : Trader) (debt : UInt64)

/-- The trader's free money, and the sum of all debts, or `most` if it does not fit. -/
structure Purse where
  (free debt : UInt64)

/-- `a + b`, or `most` if it does not fit. -/
@[inline] def capped (a b : UInt64) : UInt64 := a + least b (most - a)

@[inline] def settleOne (w : Purse) (q : Position) : Scalar (Purse × Position) := do
  let (p, x, debt) ← settle q.side.k q.pool q.trader
  let x ← setMargins q.terms q.side x
  let lock := least x.cash x.mm
  let (p, paid) ← payGains true q.terms p { x with cash := 0 }
  let free ← checkedAdd w.free (x.cash - lock)
  let free ← checkedAdd free paid.cash
  return (⟨free, capped w.debt debt⟩, { q with pool := p, trader := { paid with cash := lock }, debt })

@[inline] def settleAll : Purse → List Position → Scalar (Purse × List Position)
  | w, [] => Scalar.pure (w, [])
  | w, q :: rest => do
    let (w, q) ← settleOne w q
    let (w, rest) ← settleAll w rest
    return (w, q :: rest)

/-- Pay as much of the debt as the free money can. The market gets it. -/
@[inline] def payOne (free : UInt64) (q : Position) : Scalar (UInt64 × Position) := do
  let paid := least free q.debt
  let pool ← collect q.pool paid
  return (free - paid, { q with pool, debt := q.debt - paid })

@[inline] def payAll : UInt64 → List Position → Scalar (UInt64 × List Position)
  | free, [] => Scalar.pure (free, [])
  | free, q :: rest => do
    let (free, q) ← payOne free q
    let (free, rest) ← payAll free rest
    return (free, q :: rest)

/-- Too few contracts for so many units: less than one thousandth, or none at all. -/
@[inline] def cutTooFar (contracts units : UInt64) : Bool :=
  if contracts = 0 then units ≠ 0 else contracts * 1000 < units

/-- After a closing a side is cut too far: both sides lose the few contracts that are left. `had` counts the contracts
    of the closed position's side before the closing: a side that had none cannot be cut. -/
@[inline] def wipes (had contracts units otherUnits : UInt64) : Bool :=
  had ≠ 0 && (cutTooFar contracts units || (contracts ≠ 0 && cutTooFar contracts otherUnits))

/-- Close a broke position. The buffer pays what it can of the debt; the rest is missing in the market. If the buffer is
    empty then, the market winds down, and the other side keeps its contracts. Otherwise the market stays active, and
    the other side gives up as many contracts and keeps its units. If a side is cut too far, no contract is left on
    either side; anybody can clear the units then (`ClearPosition`). -/
@[inline] def close (q : Position) : Scalar Position := do
  Scalar.require (q.rest.mayClose = true) PErr.oracleStale
  let fromBuffer := least q.debt q.rest.buffer
  let buffer := q.rest.buffer - fromBuffer
  let pool ← collect q.pool fromBuffer
  let closed ← Scalar.ite (q.side.units ≤ q.side.contracts) (Scalar.pure q.trader.units)
    (mulDivFloor q.trader.units q.side.contracts q.side.units)
  let left ← checkedSub q.side.contracts closed
  let units ← checkedSub q.side.units q.trader.units
  let openPositions ← checkedSub q.rest.openPositions 1
  let active := q.terms.active && buffer ≠ 0
  let contracts := if active && wipes q.side.contracts left units q.rest.units then 0 else left
  return { q with
    terms := { q.terms with active }, side := { q.side with contracts, units }, pool
    -- in an active market both sides have the same contracts
    rest := { q.rest with contracts := if active then contracts else q.rest.contracts, buffer, openPositions }
    trader := ⟨0, 0, 0, 0, 0, 0⟩, debt := q.debt - fromBuffer }

@[inline] def closeBroke : List Position → Scalar (List Position)
  | [] => Scalar.pure []
  | q :: rest => do
    let q ← Scalar.ite (q.debt = 0) (Scalar.pure q) (close q)
    let rest ← closeBroke rest
    return q :: rest

/-- Fill the locks up to the maintenance margin, one position after the other, as far as the free money goes. -/
@[inline] def fillLocks : UInt64 → List Position → UInt64 × List Position
  | free, [] => (free, [])
  | free, q :: rest =>
    let more := least free (excess q.trader.mm q.trader.cash)
    let (left, rest) := fillLocks (free - more) rest
    (left, { q with trader := { q.trader with cash := q.trader.cash + more } } :: rest)

/-- Bring the whole portfolio up to date, or refuse if a position is broke. -/
@[inline] def refreshAll (free : UInt64) (l : List Position) : Scalar (UInt64 × List Position) := do
  let (w, l) ← settleAll ⟨free, 0⟩ l
  Scalar.require (w.debt ≤ w.free ∧ w.debt ≠ most) PErr.insufficientMargin
  let (free, l) ← payAll w.free l
  return fillLocks free l

/-- Bring the whole portfolio up to date and close every broke position, or refuse if there is none. No free money is
    left to fill locks. -/
@[inline] def closeAll (free : UInt64) (l : List Position) : Scalar (UInt64 × List Position) := do
  let (w, l) ← settleAll ⟨free, 0⟩ l
  Scalar.require (w.free < w.debt) PErr.positionHealthy
  let (free, l) ← payAll w.free l
  let l ← closeBroke l
  return (free, l)

/-! ### The same, one position after the other

The program first adds up `free` and `debt` over all positions (`settleAll`), and then does everything for one position
before it goes to the next. `free` pays the debts. `spare`, the free money that no debt needs, fills the locks. -/

/-- Settle, pay the debt, fill the lock. The first two results are what is left of `free` and `spare`. -/
@[inline] def settleAndPayOne (free spare : UInt64) (q : Position) : Scalar (UInt64 × UInt64 × Position) := do
  let (_, q) ← settleOne ⟨0, 0⟩ q
  let (free, q) ← payOne free q
  let more := least spare (excess q.trader.mm q.trader.cash)
  return (free, spare - more, { q with trader := { q.trader with cash := q.trader.cash + more } })

end Percolator.Core.Impl.Portfolio
