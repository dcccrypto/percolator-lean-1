import Percolator.LimitBook.Impl.Fill
import Percolator.MatcherRequest

/-!
# The quote of the book, for one row of `MatcherRequest`

`gateQ` asks one order, `bestE` takes the best of the eight, `answerQ` fills it.
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator

/-- The most this order gives to the row, 0 if it gives nothing. -/
def capQ (r : Order) (a : MatcherRow) : UInt64 :=
  let cap := capOf r
  let capped := if (r.flags &&& REDUCE_ONLY) != 0 then (if cap <= a.makerContracts then cap else a.makerContracts)
    else cap
  if (r.flags &&& ALL_OR_NOTHING) != 0 && !(cap <= a.qty && capped == cap) then 0
  else if r.kind == TWAP && a.qty < capped then 0
  else capped

/-- What can be seen without a price. -/
def openQ (slot time : UInt64) (r : Order) (a : MatcherRow) : Bool :=
  r.active != 0 && r.market == a.marketId && r.remaining != 0 &&
  (r.expiry == 0 ||
    (if (r.flags &&& EXPIRY_UNIX) != 0 then (time >>> 63) == 0 && time <= r.expiry else slot <= r.expiry)) &&
  (r.buys != 0) != (a.takerBuys != 0) &&
  ((r.flags &&& REDUCE_ONLY) == 0 ||
    (a.makerSide == (if r.buys != 0 then SIDE_SHORT else SIDE_LONG))) &&
  a.oldPrice == 0 &&
  ((r.flags &&& POST_ONLY) == 0 ||
    (r.limit != 0 && (if r.buys != 0 then r.limit <= a.mark else a.mark <= r.limit)))

/-- The price, if order `r` can answer row `a`; else 0. -/
def gateQ (slot time : UInt64) (r : Order) (a : MatcherRow) : Except UInt64 UInt64 :=
  if !openQ slot time r a then .ok 0 else do
    let price ← priceE slot r a.mark a.bandBps
    if price == 0 || price > MAX_PRICE then return 0
    let widest ← mulDivE a.mark a.bandBps 10000
    if (if a.mark <= price then price - a.mark else a.mark - price) > widest then return 0
    if capQ r a == 0 then return 0
    return price

/-- A price is better for the taker: lower when the taker buys, higher when the taker sells. -/
def BetterU (takerBuys : UInt8) (p q : UInt64) : Prop := if takerBuys ≠ 0 then p < q else q < p

instance (b : UInt8) (p q : UInt64) : Decidable (BetterU b p q) := by
  unfold BetterU; infer_instance

/-- Look at one more slot. An equal price keeps the earlier slot; price 0 is no offer. -/
@[inline] def pick (takerBuys : UInt8) (best : Nat × UInt64) (i : Nat) (p : UInt64) : Nat × UInt64 :=
  if p ≠ 0 ∧ (best.2 = 0 ∨ BetterU takerBuys p best.2) then (i, p) else best

/-- The best of the first `n` slots: its number and price. Price 0 means none. -/
def bestE (takerBuys : UInt8) (price : Nat → Except UInt64 UInt64) : Nat → Except UInt64 (Nat × UInt64)
  | 0 => .ok (0, 0)
  | n + 1 => do
    let best ← bestE takerBuys price n
    return pick takerBuys best n (← price n)

/-- Row `a` is answered by the best order of the book, into the quote at `quoteAt`. -/
def answerQ (slot time : UInt64) (a : MatcherRow) (quoteAt : UInt64) (book : ByteArray) : Except UInt64 ByteArray :=
  if !(a.takerBuys <= 1 && a.qty > 0 && a.mark > 0) then .error PErr.invalidParams else do
    let order := fun n => Order.readBytesAt book (orderAt (UInt64.ofNat n))
    let best ← bestE a.takerBuys (fun n => gateQ slot time (order n) a) 8
    if best.2 == 0 then .error noMatchingOrder else
      let i := UInt64.ofNat best.1
      let r := order best.1
      let j := r.link.toUInt64
      let k := if j < 8 then j else i
      let capped := capQ r a
      let taken := if a.qty <= capped then a.qty else capped
      let f := filledBy slot best.2 r taken (Order.readBytesAt book (orderAt k)) (j < 8 && j != i)
      return DslLifecycle.applyWordsBytes book (f.words (orderAt i) (orderAt k) quoteAt)

end Percolator.LimitBook
