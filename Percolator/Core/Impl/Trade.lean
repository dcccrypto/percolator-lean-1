import Percolator.Core.Impl.TradeRecords

/-!
# Op 11: a trade between two signers

A buyer and a seller trade at sizes and prices that both signed. It is Op 23 (`TradeWithMatcher`) without a matcher
and without a request: the sizes and prices are in the instruction data. Each holds at most 8 positions, so one call
gives each of them at most 8 markets with a position; all markets of both are passed, up to 16
(`MAX_PASSED_MARKETS`).

Accounts: the dex, the buyer's portfolio, the seller's portfolio, the buyer (signs), the seller (signs), then the
markets in ascending order of their numbers. Passed are all markets that are traded or in which either holds a
position. Data: `[11]`, then per passed market `[buyer only reduces, seller only reduces, quantity, price]` (18 bytes).
Quantity 0: the market is only looked at. Price 0: the mark.

The call runs in this order.

1. Checks on the accounts (`reads`).
2. First pass over the markets (`lookCalc`): records are up to date in the markets that are not traded; which markets
   lack a young price is noted.
3. Second pass, over the traded markets: the checks of the order, then the fill (`fillCalc`, by `TradeFill.fill`).
4. At the end, as in Op 23 (`TradeRecords.atEnd`): each side's free money is settled, locks are filled up, and each
   side is checked once. Who needs initial margin needs a young price in every active market of theirs.

"Taker" and "maker" in the shared parts are here the buyer and the seller.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.Trade

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.OfferCall Percolator
open LeanSVM.Verify.PassedWalk (View)
open Percolator.Core.Impl.TradeFill (Position Book pick)
open Percolator.Core.Impl.TradeRecords

/-- One market's order in the instruction data. `qty` 0: the market is not traded. -/
structure Order where
  (buyerOnly sellerOnly : UInt8)
  (qty price : UInt64)

/-! One market's 18 bytes of the instruction data; the quantity and the price are at `LegAt`. -/
abbrev OrderAt.buyerOnly : UInt64 := 0
abbrev OrderAt.sellerOnly : UInt64 := 1

def order : View 18 Order := do
  return ⟨← View.u8 OrderAt.buyerOnly, ← View.u8 OrderAt.sellerOnly, ← View.u64 LegAt.qty, ← View.u64 LegAt.price⟩

/-! ### The checks on the accounts -/

def reads : Reads 5 1 96 (Rec.Market.size.toNat) 18 Read MarketAsk Position Order where
  max := MAX_PASSED_MARKETS
  takerAll := true
  makerAll := true
  specs := [(0, dexSpec), (1, portfolioSpec), (2, portfolioSpec)]
  distinct := [(1, 2)]
  read := do
    -- both sign, each owns their own portfolio, and they are not one person
    Query.check (← Query.signer 3) Err.missingRequiredSignature
    Query.check (← Query.signer 4) Err.missingRequiredSignature
    Query.check (!(← Query.same (.account 3) (.account 4))) Err.invalidArgument
    Query.check (← Query.same (.field 1 Rec.Portfolio.dexOff) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 2 Rec.Portfolio.dexOff) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 1 Rec.Portfolio.ownerOff) (.account 3)) Err.illegalOwner
    Query.check (← Query.same (.field 2 Rec.Portfolio.ownerOff) (.account 4)) Err.illegalOwner
    return ⟨← Query.word 1 Rec.Portfolio.capitalOff, ← Query.word 2 Rec.Portfolio.capitalOff, 0⟩
  market := marketSpec
  backRefs := [(Rec.Market.dexOff, 0)]
  taker := holdings 1
  maker := holdings 2
  row := marketAsk
  position := position
  legFirst := 1
  leg := order
  size o := o.qty

/-! ### The first pass -/

/-- One market, `p` the buyer's position and `q` the seller's. Returns the new `counts`, `credT` and `credM`. A traded
market gets its credit after the fill. -/
@[inline] def lookCalc (capT capM qty slot counts credT credM : UInt64) (m : MarketAsk) (p q : Position) :
    Scalar (UInt64 × UInt64 × UInt64) := do
  let stale := staleOf m slot
  let inT := pick (p.long ||| p.short ||| qty) 1 0
  let inM := pick (q.long ||| q.short ||| qty) 1 0
  let counts := counts ||| ((stale &&& inT) <<< 32) ||| ((stale &&& inM) <<< 33)
  if qty == 0 then
    upToDate m p capT
    upToDate m q capM
    let t ← creditOf m p.unpaid
    let k ← creditOf m q.unpaid
    return (counts, ← checkedAdd credT t, ← checkedAdd credM k)
  else return (counts, credT, credM)

/-- Nothing is asked and no one is called. -/
def asks : Asks 5 1 0 Read MarketAsk Position Order Unit Unit St Unit :=
  .nobody (fun _ slot => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, slot, 0, 0⟩)
    fun s a o m p q => do
      let (counts, credT, credM) ← lookCalc a.capT a.capM o.qty s.slot s.counts s.credT s.credM m p q
      return { s with counts, credT, credM }

/-! ### The second pass: one traded market -/

/-- The checks of one order and the fill. `x` is the buyer's position, `y` the seller's. "Only reduces": that side holds
the whole quantity on the other side. That an active market needs a young price, unless both only close, is checked at
the end: who opens or takes over contracts needs initial margin, and then every market of theirs needs a young price. -/
@[inline] def fillCalc (buyerOnly sellerOnly size price slot : UInt64) (w : TradeRecords.Market) (x y : Position) :
    Scalar Filled := do
  let t := termsOf w
  let m := bookOf w
  Scalar.require (t.mark != 0 && ((w.word0 >>> 32) &&& 0xFF) ≤ 1) Err.invalidAccountData
  Scalar.require (price ≤ MAX_PRICE) Err.invalidInstructionData
  let heldShort ← TradeFill.worth m.short x.short
  let heldLong ← TradeFill.worth m.long y.long
  Scalar.require (buyerOnly == 0 || size ≤ heldShort) Err.invalidArgument
  Scalar.require (sellerOnly == 0 || size ≤ heldLong) Err.invalidArgument
  let (m, (a, n), (b, k)) ← TradeFill.fill t ⟨size, price⟩ slot m x y
  let creditA ← Settle.credit t.toTerms m.pool a.unpaid
  let creditB ← Settle.credit t.toTerms m.pool b.unpaid
  return ⟨m, a, b, n, k, creditA, creditB⟩

def stepCalc (s : St) (o : Order) (w : TradeRecords.Market) (x y : Position) : Scalar Stepped := do
  tally s (← fillCalc o.buyerOnly.toUInt64 o.sellerOnly.toUInt64 o.qty o.price s.slot w x y)

def perAnswer : PerAnswer 96 (Rec.Market.size.toNat) TradeRecords.Market Position Order Unit Unit St Stepped where
  row := TradeRecords.market
  position := position
  step s _ o _ w x y := stepCalc s o w x y
  next v := v.next
  marketWords v := bookWords v.filled.book
  takerWords v := positionWords v.filled.a
  makerWords v := positionWords v.filled.b

/-- The whole operation. -/
def call : OfferCall 5 1 0 96 (Rec.Market.size.toNat) 18 Read MarketAsk Position Order Unit Unit St Unit Stepped
    (Top St) Sums Held
    TradeRecords.Market Position :=
  ⟨reads, asks, perAnswer, atEnd⟩

end Percolator.Core.Impl.Trade
