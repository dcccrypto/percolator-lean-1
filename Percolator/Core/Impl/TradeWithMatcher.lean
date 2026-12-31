import Percolator.Core.Impl.TradeRecords
import Percolator.Core.Impl.Keys
import Percolator.MatcherRequest
import LeanSVM.Verify.OfferCall
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.PassedWalkCommand

/-!
# Op 23: trade with a matcher

A taker trades in up to 8 markets at once against a maker who is priced by the maker's own program, the matcher.
What the taker asks for is in the instruction data, one `Order` per market passed; an order of quantity 0 only looks
at its market. Up to 16 markets are passed (`MAX_PASSED_MARKETS`). The matcher's account has room for 8 answers: a
call that trades a ninth market is refused with `InvalidArgument`, before the matcher is asked.

Accounts: the dex, the taker's portfolio, the taker (signs), the maker's portfolio, the matcher program,
  the matcher's
account for this maker, the instructions sysvar,
  then the markets in ascending order of their numbers. Passed are all
markets that are traded or in which the taker or the maker holds a position.

The call runs in this order.

1. Checks on the accounts (`reads`).
2. First pass over the markets (`lookCalc`): records are up to date in the markets that are not traded,
  and the maker's
   also in the traded ones; which markets lack a young price is noted. For a traded market the offer to the matcher is
   written (`offerCalc`).
3. The matcher is asked, once, for a price and a size per traded market (`asks`).
4. Second pass: each quote is checked against the order and filled (`stepCalc`, by `TradeFill.fill`).
5. At the end (`atEnd`): each side's free money is settled, locks are filled up, and each side is checked once
   (`TradeFill.Purse.check`).

The compiled program is in `Compiled/Trade.lean`.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TradeWithMatcher

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.OfferCall Percolator
open LeanSVM.Verify.PassedWalk (View Table)
open Percolator.Core.Impl.TradeFill (Position Book Tally pick)

export Percolator.Core.Impl.TradeRecords (Read St Held Sums Top holdings MarketAsk marketAsk Market market
  MAX_PASSED_MARKETS LegAt.qty LegAt.price
  positionOf position sideOf isActive upToDate creditOf staleOf Filled Stepped tally positionWords bookWords
  settled topUp check atEnd termsOf bookOf portfolioSpec dexSpec marketSpec)

/-- One market's order in the instruction data. `qty` 0: the market is not traded. -/
structure Order where
  (onlyReduce buys : UInt8)
  (qty limit : UInt64)

/-- One answer of the matcher. -/
structure Quote where
  (price size : UInt64)

/-! One market's 18 bytes of the instruction data. -/
abbrev OrderAt.onlyReduce : UInt64 := 0
abbrev OrderAt.buys : UInt64 := 1

def order : View 18 Order := do
  return ⟨← View.u8 OrderAt.onlyReduce, ← View.u8 OrderAt.buys, ← View.u64 LegAt.qty, ← View.u64 LegAt.price⟩

/-! ### The checks on the accounts -/

def reads : Reads 7 1 96 (Rec.Market.size.toNat) 18 Read MarketAsk Position Order where
  max := MAX_PASSED_MARKETS
  takerAll := true
  makerAll := true
  specs := [(0, dexSpec), (1, portfolioSpec), (3, portfolioSpec),
            (5, { writable := true, minSize := UInt64.ofNat MatcherAnswerAt.size })]
  distinct := [(1, 3)]
  read := do
    -- the taker signs; both portfolios belong to this dex; the taker owns one and not the other
    Query.check (← Query.signer 2) Err.missingRequiredSignature
    Query.check (← Query.same (.field 1 Rec.Portfolio.dexOff) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 3 Rec.Portfolio.dexOff) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 1 Rec.Portfolio.ownerOff) (.account 2)) Err.illegalOwner
    Query.check (!(← Query.same (.field 3 Rec.Portfolio.ownerOff) (.account 2))) Err.invalidArgument
    -- the maker has set this matcher account, and it belongs to the matcher program passed
    let w0 ← Query.word 3 Rec.Portfolio.matcherCtxOff
    let w1 ← Query.word 3 (Rec.Portfolio.matcherCtxOff + 8)
    let w2 ← Query.word 3 (Rec.Portfolio.matcherCtxOff + 16)
    let w3 ← Query.word 3 (Rec.Portfolio.matcherCtxOff + 24)
    Query.check (!((w0 ||| w1 ||| w2 ||| w3) == 0)) Err.invalidArgument
    Query.check (← Query.same (.field 3 Rec.Portfolio.matcherCtxOff) (.account 5)) Err.invalidArgument
    Query.check (← Query.same (.owner 5) (.account 4)) Err.illegalOwner
    Query.requireLamports 5
    -- no token program as matcher: otherwise a token account could be passed as its account
    requireNotTokenProgram 4
    requireInstructionsSysvar 6
    return ⟨← Query.word 1 Rec.Portfolio.capitalOff, ← Query.word 3 Rec.Portfolio.capitalOff,
      ← Query.word 5 (UInt64.ofNat MatcherAnswerAt.number)⟩
  market := marketSpec
  backRefs := [(Rec.Market.dexOff, 0)]
  taker := holdings 1
  maker := holdings 3
  row := marketAsk
  position := position
  legFirst := 1
  leg := order
  size o := o.qty

/-! ### The first pass -/

/-- One market, `p` the taker's position and `q` the maker's. `qty` is what the taker asks for here. Returns the new
`counts`, `credT` and `credM`. A traded market gets its credit after the fill. -/
@[inline] def lookCalc (capT capM qty slot counts credT credM : UInt64) (m : MarketAsk) (p q : Position) :
    Scalar (UInt64 × UInt64 × UInt64) := do
  upToDate m q capM
  let stale := staleOf m slot
  let inT := pick (p.long ||| p.short ||| qty) 1 0
  let inM := pick (q.long ||| q.short ||| qty) 1 0
  let counts := counts ||| ((stale &&& inT) <<< 32) ||| ((stale &&& inM) <<< 33)
  if qty == 0 then
    upToDate m p capT
    let t ← creditOf m p.unpaid
    let k ← creditOf m q.unpaid
    return (counts, ← checkedAdd credT t, ← checkedAdd credM k)
  else return (counts, credT, credM)

/-- One traded market of the request: the six words of a `MatcherAsk` (`Percolator.MatcherRequest`), which is what
matchers read. `flags` holds its `takerBuys`, `oldPrice` and `makerSide`, a byte each. -/
structure Row where
  (flags marketId qty mark bandBps makerContracts : UInt64)

/-- The row for a market in which the taker asks for `qty`, `q` the maker's position: `takerBuys`, `oldPrice` (the
market is not active or its price not young), the maker's side and contracts, the
market's number and mark, and the band around it. Not the limit: Core does not pass it on, but a matcher can read it
in the instructions sysvar. -/
@[inline] def offerCalc (buys : UInt8) (qty limit slot : UInt64) (m : MarketAsk) (q : Position) : Scalar Row := do
  Scalar.require (limit != 0) Err.invalidInstructionData
  let side := sideOf m q
  let had ← checkedAdd q.long q.short
  -- rounded down, as the fill counts them
  let contracts ← TradeFill.worth side had
  let old : UInt64 := if isActive m.word0 && Portfolio.young m.mark slot m.lastSlot m.maxStale then 0 else 1
  let makerSide := pick q.long SIDE_LONG.toUInt64 (pick q.short SIDE_SHORT.toUInt64 SIDE_FLAT.toUInt64)
  let band ← checkedSub m.imBps m.mmBps
  return ⟨MatcherRequest.flagsWord (pick buys.toUInt64 1 0) old makerSide, m.id, qty, m.mark, band, contracts⟩

/-- The request to the matcher is a `MatcherRequest` (`Percolator.MatcherRequest`): the head, with the number of rows
and the request's number, then one `Row` per traded market. The matcher answers in its own account: `MRET`, status 0,
the request's number, then price and quantity for each row (`MatcherAnswerAt`). -/
def asks : Asks 7 1 16 Read MarketAsk Position Order Quote Unit St Row where
  start _ slot := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, slot, 0, 0⟩
  look s a o m p q := do
    let (counts, credT, credM) ← lookCalc a.capT a.capM o.qty s.slot s.counts s.credT s.credM m p q
    return { s with counts, credT, credM }
  offer s _ o m _ q := offerCalc o.buys o.qty o.limit s.slot m q
  offerWords o := .put MatcherAt.takerBuys o.flags <| .put MatcherAt.marketId o.marketId <|
    .put MatcherAt.qty o.qty <| .put MatcherAt.mark o.mark <| .put MatcherAt.bandBps o.bandBps <|
    .put MatcherAt.makerContracts o.makerContracts .nil
  headSize := MatcherHead.size.toNat
  offerSize := MatcherAt.size.toNat
  head a _ count := .put 0 (MatcherRequest.headWord count) <| .put MatcherHead.number (a.seq + 1) .nil
  program := 4
  accounts := [(5, true), (3, false), (6, false)]
  answerSpecs := [(5, { writable := true, minSize := UInt64.ofNat MatcherAnswerAt.size })]
  answer a := do
    -- an account without lamports would be gone when the transaction ends
    Query.requireLamports 5
    -- one word: the marker `MRET` and status 0
    Query.check ((← Query.word 5 0) == MAGIC_MRET.toUInt64) Err.invalidAccountData
    Query.check ((← Query.word 5 (UInt64.ofNat MatcherAnswerAt.number)) == a.seq + 1) Err.invalidAccountData
  answers := 5
  answerFirst := MatcherAnswerAt.price 0
  record := do return ⟨← View.u64 0, ← View.u64 8⟩  -- price, quantity

/-! ### The second pass: one traded market -/

/-- The quote is for no more than the taker asked for and no worse than the limit, and "only reduce" holds: `had` is
what the taker has on the other side. -/
@[inline] def accept (buys onlyReduce : UInt64) (most limit price size had : UInt64) : Scalar Unit := do
  Scalar.require (0 < size && size ≤ most) Err.invalidAccountData
  Scalar.require (0 < price && price ≤ MAX_PRICE) Err.invalidAccountData
  Scalar.require (pick buys (pick (if price ≤ limit then 1 else 0) 1 0)
    (pick (if limit ≤ price then 1 else 0) 1 0) != 0) Err.invalidArgument
  Scalar.require (onlyReduce == 0 || size ≤ had) Err.invalidArgument

/-- The quote `price`, `size` is checked and filled. `x` is the taker's position, `y` the maker's. -/
@[inline] def fillCalc (buys onlyReduce most limit price size slot : UInt64) (w : Market) (x y : Position) :
    Scalar Filled := do
  let t := termsOf w
  let m := bookOf w
  Scalar.require (t.mark != 0 && ((w.word0 >>> 32) &&& 0xFF) ≤ 1) Err.invalidAccountData
  let other : Settle.Side :=
    ⟨pick buys m.short.k m.long.k, pick buys m.short.contracts m.long.contracts,
      pick buys m.short.units m.long.units⟩
  let had ← TradeFill.worth other (pick buys x.short x.long)
  accept buys onlyReduce most limit price size had
  let (m, (a, n), (b, k)) ← TradeFill.fillTaker (buys != 0) t ⟨size, price⟩ slot m x y
  let creditA ← Settle.credit t.toTerms m.pool a.unpaid
  let creditB ← Settle.credit t.toTerms m.pool b.unpaid
  return ⟨m, a, b, n, k, creditA, creditB⟩

/-- One traded market: the fill, then `tally`. -/
def stepCalc (s : St) (o : Order) (q : Quote) (w : Market) (x y : Position) : Scalar Stepped := do
  tally s (← fillCalc o.buys.toUInt64 o.onlyReduce.toUInt64 o.qty o.limit q.price q.size s.slot w x y)

def perAnswer : PerAnswer 96 (Rec.Market.size.toNat) Market Position Order Quote Unit St Stepped where
  row := market
  position := position
  step s _ o q w x y := stepCalc s o q w x y
  next v := v.next
  marketWords v := bookWords v.filled.book
  takerWords v := positionWords v.filled.a
  makerWords v := positionWords v.filled.b


/-- The whole operation. -/
def call : OfferCall 7 1 16 96 (Rec.Market.size.toNat) 18 Read MarketAsk Position Order Quote Unit St Row Stepped
    (Top St) Sums Held Market
    Position :=
  ⟨reads, asks, perAnswer, atEnd⟩

end Percolator.Core.Impl.TradeWithMatcher
