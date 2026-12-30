import LeanSVM.Math
import LeanSVM.Verify.PassedWalk
import LeanSVM.Verify.StepLoop
import Percolator.LimitBook.Impl.Quote
import Percolator.LimitBook.Impl.Fill

/-!
# The quote of the book, as compiled

`answerRow` reads row `j` and stores what `answerQ` in `Impl/Quote.lean` stores, or fails with its error. This is the
theorem `quote_refines` in `Proofs/QuoteLoop.lean`. `best` keeps the best order as one number (`score`).
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.PassedWalk Percolator

/-- The price at which the order at `ord` trades at this mark, if its kind is ready. 0 means not. -/
@[noinline] def priceAt (ord : Ptr) (mark band now : UInt64) : SolanaM UInt64 := do
  let kind ← loadU8 ord 1
  let buys := (← loadU8 ord 2) != 0
  let fired := ((← loadU8 ord 3) &&& FIRED) != 0
  let limit ← loadU64 ord 16
  let trigger ← loadU64 ord 24
  let param ← loadU64 ord 48
  if kind == LIMIT then
    if limit == 0 then return 0
    let better := ((← loadU8 ord 3) &&& BETTER_PRICE) != 0
    if better then
      if buys then return (if mark <= limit then mark else limit)
      else return (if mark <= limit then limit else mark)
    else return limit
  else if kind == STOP || kind == TAKE then
    let below := (kind == STOP) != buys
    let met := if below then mark <= trigger else trigger <= mark
    if !(fired || met) then return 0
    let widest ← mulDiv64 mark band 10000
    let asked ← mulDiv64 mark param 10000
    return marketPriceOf buys mark limit (if asked <= widest then asked else widest)
  else if kind == TRAILING then
    if trigger == 0 || param == 0 then return 0
    let step ← mulDiv64Ceil trigger param 10000
    let met :=
      if buys then trigger <= mark && step <= mark - trigger
      else step < trigger && mark <= trigger - step
    if !(fired || met) then return 0
    return marketPriceOf buys mark limit 0
  else if kind == TWAP then
    if trigger == 0 then return 0
    let last ← loadU64 ord 56
    if !(last == 0 || (last <= now && param <= now - last)) then return 0
    return marketPriceOf buys mark limit 0
  else return 0

/-- The most order `ord` gives to this row, 0 if it gives nothing. -/
@[noinline] def capFor (ord item : Ptr) : SolanaM UInt64 := do
  let remaining ← loadU64 ord 32
  let kind ← loadU8 ord 1
  let cap ← if kind == TWAP then
      let slice ← loadU64 ord 24
      pure (if slice <= remaining then slice else remaining)
    else pure remaining
  let flags ← loadU8 ord 3
  let held ← loadU64 item MatcherAt.makerContracts
  let capped := if (flags &&& REDUCE_ONLY) != 0 then (if cap <= held then cap else held) else cap
  let asked ← loadU64 item MatcherAt.qty
  if (flags &&& ALL_OR_NOTHING) != 0 && !(cap <= asked && capped == cap) then return 0
  if kind == TWAP && asked < capped then return 0
  return capped

/-- 0 if the order at `ord` cannot answer the row; else its price. -/
@[noinline] def gate (ord item : Ptr) (now : UInt64) : SolanaM UInt64 := do
  if (← loadU8 ord 0) == 0 then return 0
  if (← loadU64 ord 8) != (← loadU64 item MatcherAt.marketId) then return 0
  if (← loadU64 ord 32) == 0 then return 0
  let expiry ← loadU64 ord 40
  if !(expiry == 0 || now <= expiry) then return 0
  let takerBuys := (← loadU8 item MatcherAt.takerBuys) != 0
  let buys := (← loadU8 ord 2) != 0
  if buys == takerBuys then return 0
  let flags ← loadU8 ord 3
  if (flags &&& REDUCE_ONLY) != 0 then
    let side ← loadU8 item MatcherAt.makerSide
    if side != (if buys then SIDE_SHORT else SIDE_LONG) then return 0
  if (← loadU8 item MatcherAt.oldPrice) != 0 then return 0
  let mark ← loadU64 item MatcherAt.mark
  let limit ← loadU64 ord 16
  if (flags &&& POST_ONLY) != 0 then
    if limit == 0 then return 0
    if !(if buys then limit <= mark else mark <= limit) then return 0
  let price ← priceAt ord mark (← loadU64 item MatcherAt.bandBps) now
  if price == 0 || price > MAX_PRICE then return 0
  let widest ← mulDiv64 mark (← loadU64 item MatcherAt.bandBps) 10000
  let away := if mark <= price then price - mark else mark - price
  if away > widest then return 0
  if (← capFor ord item) == 0 then return 0
  return price

/-- One number for price and slot: the bigger the better. 0 is no order. -/
@[noinline] def score (takerBuys : UInt8) (price i : UInt64) : UInt64 :=
  if price == 0 then 0
  else (if takerBuys != 0 then MAX_PRICE - price else price) * 16 + (8 - i) + 1

@[noinline] def bigger (a b : UInt64) : UInt64 := if a < b then b else a

def best (d item : Ptr) (now : UInt64) (takerBuys : UInt8) (i found : UInt64) : SolanaM UInt64 := do
  if h : i < 8 then
    let price ← gate (d + orderAt i) item now
    best d item now takerBuys (i + 1) (bigger found (score takerBuys price i))
  else return found
termination_by 8 - i.toNat
decreasing_by
  have small : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp h
  rw [StepLoop.next_toNat h]
  omega

/-- Fill order `i` and store the answer at `quote`. The price is found again: five arguments at most. -/
@[noinline] def fillAt (d item quote : Ptr) (now i : UInt64) : SolanaM Unit := do
  let price ← gate (d + orderAt i) item now
  let ord := d + orderAt i
  let capped ← capFor ord item
  let asked ← loadU64 item MatcherAt.qty
  let qty := if asked <= capped then asked else capped
  let held ← loadU64 item MatcherAt.makerContracts
  let remaining ← loadU64 ord 32
  let kind ← loadU8 ord 1
  let flags ← loadU8 ord 3
  let market ← loadU64 ord 8
  -- the fill that closes the whole position uses up an order "only reduce"
  let left := if qty == held && (flags &&& REDUCE_ONLY) != 0 then 0 else remaining - qty
  let head ← loadU64 ord 0
  let link ← loadU8 ord 4
  let j := link.toUInt64
  let other := d + orderAt (if j < 8 then j else i)
  let otherHead ← loadU64 other 0
  let otherMarket ← loadU64 other 8
  let otherLeft ← loadU64 other 32
  let otherFlags ← loadU8 other 3
  let linked := j < 8 && j != i && (← loadU8 other 0) != 0 && otherMarket == market
  let rest := if qty == held && (otherFlags &&& REDUCE_ONLY) != 0 then 0
    else otherLeft - (if qty <= otherLeft then qty else otherLeft)
  let fires := left != 0 && (kind == STOP || kind == TAKE || kind == TRAILING)
  let head := if fires then setByte head 3 (flags ||| FIRED) else head
  let head := if left == 0 then setByte (setByte head 0 0) 4 NONE else head
  let head := if linked && rest == 0 then setByte head 4 NONE else head
  storeU64 ord 0 head
  storeU64 ord 32 left
  if kind == TWAP then storeU64 ord 56 now
  if linked then
    let otherHead :=
      if rest == 0 then setByte (setByte otherHead 0 0) 4 NONE
      else if left == 0 then setByte otherHead 4 NONE else otherHead
    storeU64 other 0 otherHead
    storeU64 other 32 rest
  storeU64 quote 0 price
  storeU64 quote 8 qty

@[noinline] def answerRow (d ix : Ptr) (now j : UInt64) : SolanaM Unit := do
  let item := ix + MatcherHead.size + j * MatcherAt.size
  let takerBuys ← loadU8 item MatcherAt.takerBuys
  SolanaM.require (takerBuys <= 1 && (← loadU64 item MatcherAt.qty) > 0 && (← loadU64 item MatcherAt.mark) > 0)
    Percolator.PErr.invalidParams
  let found ← best d item now takerBuys 0 0
  SolanaM.require (found != 0) noMatchingOrder
  let i := 8 - ((found - 1) &&& 15)
  SolanaM.require (i < 8) Percolator.PErr.invalidParams
  fillAt d item (d + 16 + j * 16) now i

end Percolator.LimitBook
