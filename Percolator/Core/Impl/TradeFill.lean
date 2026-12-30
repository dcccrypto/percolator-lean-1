import Percolator.Core.Impl.Funding
import Percolator.Core.Impl.TradeBook
import Percolator.Core.Impl.TradeMoney
import Percolator.Core.Impl.TradeSides

/-!
# One fill, whole, without accounts and pointers

`fill` books both traders in one market, splits the quantity, moves both sides of the market and sets the margins. It
does not see their other markets: what it means for a trader's free money comes out as a `Tally`. A `Purse` adds up the
tallies of all fills, and after the last one it is settled and checked once. The handler checks the accounts and that
both portfolios are up to date in their other markets, reads the numbers, and writes them back.
-/
namespace Percolator.Core.Impl.TradeFill

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (Side Pool least greatest excess setMargins plus)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (split Split.charged Split.takenOff pay)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Impl.TradeBook (bookBoth)

/-- `x` if `b` is not 0, otherwise `y`. Its own function, because the certifier cannot follow two such choices on the
    same number (lean-svm #214). -/
@[noinline] def pick (b x y : UInt64) : UInt64 := if b != 0 then x else y

/-- What the traders agreed on. Price 0 means the mark price. -/
structure Order where
  (qty price : UInt64)

/-- Numbers of the market that a fill changes. `openLegs` counts the positions with units. -/
structure Book where
  (long short : Side)
  pool : Pool
  (openLegs fees premium premiumSlot fundingOwed : UInt64)

/-- A trader's position in this market. -/
structure Position where
  /-- Units on each side. At most one of the two is not 0. -/
  (long short : UInt64)
  /-- `lock` is the money locked for this position. -/
  (entryK unpaid mm im lock : UInt64)

/-- What one fill does to a trader's free money. Tallies are only added up, so the order of the fills cannot
    matter. -/
structure Tally where
  /-- The part of the booked loss that the position's own lock does not cover. -/
  debt : UInt64
  /-- Gains that the market pays, and money that is no longer locked. -/
  freed : UInt64
  /-- Price difference and fee. -/
  (gets pays : UInt64)
  /-- The trader needs initial margin: they open or take over contracts, or they pay a price outside the band around
      the mark (only two traders who both only close can trade out there). -/
  needsInitial : Bool

/-- A trader over all markets: free money, locked money, both margins of all positions, and the tallies so far. -/
structure Purse where
  (free locked allMm allIm : UInt64)
  sum : Tally

/-- Contracts that `units` of a side are worth, rounded down. -/
@[inline] def worth (s : Side) (units : UInt64) : Scalar UInt64 :=
  Scalar.ite (s.units ≤ s.contracts) (Scalar.pure units) (mulDivFloor units s.contracts s.units)

/-- The position after the fill, with `long` or `short` units. `money` is what is left of its lock, and the gain that
    the market paid. As much of the lock stays as the maintenance margin needs; the second result is the rest. -/
@[inline] def place (t : Terms) (b : Book) (lock money unpaid long short : UInt64) :
    Scalar (Position × UInt64) := do
  let side : Side := ⟨pick long b.long.k (pick short b.short.k 0), pick long b.long.contracts b.short.contracts,
    pick long b.long.units b.short.units⟩
  let y ← setMargins t.toTerms side ⟨0, long + short, 0, 0, 0, 0⟩
  let lock := least (least lock money) y.mm
  return ({ long, short, entryK := side.k, unpaid, mm := y.mm, im := y.im, lock }, money - lock)

/-- The buyer `a` buys from the seller `b`, in one market. -/
@[inline] def fill (t : Terms) (o : Order) (slot : UInt64) (m : Book) (a b : Position) :
    Scalar (Book × (Position × Tally) × (Position × Tally)) := do
  let price := pick o.price o.price t.mark
  let heldShort ← worth m.short a.short
  let heldLong ← worth m.long b.long
  Scalar.require (0 < o.qty) PErr.invalidParams
  let s := split o.qty heldShort heldLong
  let maxGap ← bpsFloor t.mark (t.imBps - t.mmBps)
  let near : Bool := excess price t.mark + excess t.mark price ≤ maxGap
  Scalar.require (s.closes = o.qty || near) PErr.execPriceClamp
  Scalar.require (s.opens = 0 || t.active) PErr.invalidStatus
  -- Both losses are booked first, then both gains.
  let (pool, x, y, debtA, debtB) ← bookBoth t.toTerms (pick a.long m.long.k m.short.k) (pick b.long m.long.k m.short.k)
    m.pool ⟨a.lock, a.long + a.short, a.entryK, a.unpaid, 0, 0⟩ ⟨b.lock, b.long + b.short, b.entryK, b.unpaid, 0, 0⟩
  let (long, sold, bought) ← move m.long b.long heldLong (s.takenOff false) (s.charged true)
  let (short, covered, shorted) ← move m.short a.short heldShort (s.takenOff true) (s.charged false)
  let contracts := greatest long.contracts short.contracts
  let value ← mulDivCeil contracts t.mark POS_SCALE
  Scalar.require (s.opens = 0 || (contracts ≤ t.maxContracts && contracts ≤ MAX_OI && value ≤ MAX_MKT_NOTIONAL))
    PErr.oiLimitExceeded
  let z ← pay t s o.qty price contracts m.fees
    (Funding.thinned (Funding.premiumAt t.premSpeed m.premium m.premiumSlot slot) s.opens contracts)
  -- only a fill that opens or hands over moves the premium, and only where there is a fee. What the old premium added
  -- up to is written down first; a market where nobody held a unit owes nothing.
  let change : UInt64 := if s.over + s.opens != 0 && t.feeBps != 0 then 1 else 0
  let owed := pick (m.long.units ||| m.short.units)
    (Funding.owedAt t.premSpeed m.premium m.premiumSlot m.fundingOwed t.lastSlot slot) PREM_ZERO
  let count (n : UInt64) : UInt64 := if n = 0 then 0 else 1
  let fewer ← checkedSub m.openLegs (count (a.long + a.short) + count (b.long + b.short))
  let openLegs ← checkedAdd fewer
    (count (a.long + bought + (a.short - covered)) + count (b.long - sold + (b.short + shorted)))
  let m : Book :=
    { long, short, pool, openLegs, fees := z.fees, premium := pick change z.premium m.premium
      premiumSlot := pick change slot m.premiumSlot, fundingOwed := pick change owed m.fundingOwed }
  let (a, freedA) ← place t m a.lock x.cash x.unpaid (a.long + bought) (a.short - covered)
  let (b, freedB) ← place t m b.lock y.cash y.unpaid (b.long - sold) (b.short + shorted)
  let needsA := s.charged true != 0 || !(near || z.buyerPays ≤ z.buyerGets)
  let needsB := s.charged false != 0 || !(near || z.sellerPays ≤ z.sellerGets)
  return (m, (a, ⟨debtA, freedA, z.buyerGets, z.buyerPays, needsA⟩),
    (b, ⟨debtB, freedB, z.sellerGets, z.sellerPays, needsB⟩))

/-- `x` if `b` is not 0, otherwise `y`. Number by number, because the compiler cannot yet choose between two whole
    records. -/
@[inline] def pickPosition (b : UInt64) (x y : Position) : Position :=
  ⟨pick b x.long y.long, pick b x.short y.short, pick b x.entryK y.entryK, pick b x.unpaid y.unpaid, pick b x.mm y.mm,
    pick b x.im y.im, pick b x.lock y.lock⟩

@[inline] def pickTally (b : UInt64) (x y : Tally) : Tally :=
  ⟨pick b x.debt y.debt, pick b x.freed y.freed, pick b x.gets y.gets, pick b x.pays y.pays,
    (b != 0 && x.needsInitial) || (b == 0 && y.needsInitial)⟩

/-- Op 23: the same fill seen from the taker `x` and the LP `y`. The taker buys if `buys`. -/
@[inline] def fillTaker (buys : Bool) (t : Terms) (o : Order) (slot : UInt64) (m : Book) (x y : Position) :
    Scalar (Book × (Position × Tally) × (Position × Tally)) := do
  let taker : UInt64 := if buys then 1 else 0
  let (m, (a, n), (b, k)) ← fill t o slot m (pickPosition taker x y) (pickPosition taker y x)
  return (m, (pickPosition taker a b, pickTally taker n k), (pickPosition taker b a, pickTally taker k n))

/-- Add one fill to the purse. The position was `x` and is now `y`. -/
@[inline] def Purse.add (p : Purse) (x y : Position) (n : Tally) : Scalar Purse := do
  let locked ← checkedAdd (p.locked - x.lock) y.lock
  let allMm ← checkedAdd (p.allMm - x.mm) y.mm
  let allIm ← checkedAdd (p.allIm - x.im) y.im
  let debt ← checkedAdd p.sum.debt n.debt
  let freed ← checkedAdd p.sum.freed n.freed
  let gets ← checkedAdd p.sum.gets n.gets
  let pays ← checkedAdd p.sum.pays n.pays
  let need := p.sum.needsInitial || n.needsInitial
  return { free := p.free, locked, allMm, allIm, sum := ⟨debt, freed, gets, pays, need⟩ }

/-- After all fills: the free money. Who cannot pay all his losses from what he had before cannot trade. -/
@[inline] def Purse.settled (p : Purse) : Scalar Purse := do
  let free ← checkedSub p.free p.sum.debt PErr.insufficientMargin
  let free ← checkedAdd free p.sum.freed
  let free ← checkedAdd free p.sum.gets
  let free ← checkedSub free p.sum.pays PErr.insufficientFunds
  return { p with free }

/-- Fill up the lock of one traded position from free money. -/
@[inline] def topUp (p : Purse) (x : Position) : Purse × Position :=
  let more := least (x.mm - x.lock) p.free
  ({ p with free := p.free - more, locked := p.locked + more }, { x with lock := x.lock + more })

/-- **At the mark one can always get out.** Who pays for the trade needs a young price in every active market
    where they have a position, and full maintenance locks. Who `needsInitial` (added contracts, or paid a
    price outside the band) needs money for the initial margin of all positions too. A close inside the band
    costs at most `im - mm` of what it closes and frees `im` of it, so it does not leave anybody shorter of
    initial margin (`close_in_band`: but for rounding dust, a rest at the minimum margin, and cut sides).
    Towards the initial margin unpaid gains count as `credit` says (`Settle.credit`, added up over all
    positions); they never count for a loss or a maintenance margin. -/
@[inline] def Purse.check (p : Purse) (young : Bool) (credit : UInt64) : Scalar Unit := do
  let free := !(p.sum.needsInitial || p.sum.gets < p.sum.pays)
  let money ← checkedAdd p.free p.locked
  Scalar.require (free || young) PErr.oracleStale
  -- one condition per `require`: the certifier refuses them as one
  Scalar.require (free || p.locked = p.allMm) PErr.insufficientMargin
  Scalar.require (!p.sum.needsInitial || excess p.allIm money ≤ credit) PErr.insufficientMargin

end Percolator.Core.Impl.TradeFill
