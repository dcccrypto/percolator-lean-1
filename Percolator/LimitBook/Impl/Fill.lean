import LeanSVM.Program
import Percolator.LimitBook.Impl.Records

/-!
# The price of an order and what a fill stores
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator

/-- The mark moved against the maker by `slip`, but not past the maker's limit if the mark is inside it. 0 means no
price. -/
@[noinline] def marketPriceOf (buys : Bool) (mark limit slip : UInt64) : UInt64 :=
  let raw :=
    if buys then (if mark + slip < mark then 0xFFFFFFFFFFFFFFFF else mark + slip)
    else if slip < mark then mark - slip else 1
  if limit == 0 then raw
  else if buys then (if raw <= limit then raw else if mark <= limit then limit else 0)
  else (if limit <= raw then raw else if limit <= mark then limit else 0)

/-- `a * b / d`, or the overflow error. -/
def mulDivE (a b d : UInt64) : Except UInt64 UInt64 :=
  if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat))
  else .error Err.arithmeticOverflow

/-- `a * b / 10000` rounded up, or the overflow error. -/
def stepE (a b : UInt64) : Except UInt64 UInt64 :=
  if (a.toNat * b.toNat + 9999) / 10000 < 2 ^ 64 then .ok (UInt64.ofNat ((a.toNat * b.toNat + 9999) / 10000))
  else .error Err.arithmeticOverflow

/-- The most that one fill takes: a TWAP order gives one slice. -/
def capOf (r : Order) : UInt64 :=
  if r.kind == TWAP then (if r.trigger <= r.remaining then r.trigger else r.remaining) else r.remaining

/-- The price at which order `r` trades at mark `mark` and band `band`, if its kind is ready. 0 means not. -/
def priceE (now : UInt64) (r : Order) (mark band : UInt64) : Except UInt64 UInt64 :=
  let buys := r.buys != 0
  let fired := (r.flags &&& FIRED) != 0
  if r.kind == LIMIT then
    .ok (if r.limit == 0 then 0
      else if (r.flags &&& BETTER_PRICE) != 0 then
        (if buys then (if mark <= r.limit then mark else r.limit)
         else (if mark <= r.limit then r.limit else mark))
      else r.limit)
  else if r.kind == STOP || r.kind == TAKE then
    let below := (r.kind == STOP) != buys
    let met := if below then mark <= r.trigger else r.trigger <= mark
    if !(fired || met) then .ok 0
    else do
      let widest ← mulDivE mark band 10000
      let asked ← mulDivE mark r.param 10000
      return marketPriceOf buys mark r.limit (if asked <= widest then asked else widest)
  else if r.kind == TRAILING then
    if r.trigger == 0 || r.param == 0 then .ok 0
    else do
      let step ← stepE r.trigger r.param
      let met :=
        if buys then r.trigger <= mark && step <= mark - r.trigger
        else step < r.trigger && mark <= r.trigger - step
      return if fired || met then marketPriceOf buys mark r.limit 0 else 0
  else if r.kind == TWAP then
    .ok (if r.trigger == 0 then 0
      else if r.lastFill == 0 || (r.lastFill <= now && r.param <= now - r.lastFill) then
        marketPriceOf buys mark r.limit 0
      else 0)
  else .ok 0

/-- The order, its linked order and the answer after a fill. -/
structure Filled where
  self : Order
  other : Order
  /-- Whether `other` gave up as much, and so is stored. -/
  linked : Bool
  price : UInt64
  qty : UInt64

/-- The order as a fill of `qty` meets it. If that closes the owner's whole position of `held`, an order "only reduce"
has no more than `qty`, so nothing of it is left. -/
def cutTo (r : Order) (qty held : UInt64) : Order :=
  { r with remaining := if r.flags &&& REDUCE_ONLY ≠ 0 ∧ qty = held ∧ qty < r.remaining then qty else r.remaining }

/-- Fill `r` at `price`. `t` is the order that `r` names; it counts only if `separate`, another one of the eight. -/
def filledBy (now price : UInt64) (r : Order) (asked : UInt64) (t : Order) (separate : Bool) : Filled :=
  let qty := if asked <= capOf r then asked else capOf r
  let left := r.remaining - qty
  let linked := separate && t.active != 0 && t.market == r.market
  let rest := t.remaining - (if qty <= t.remaining then qty else t.remaining)
  let fires := left != 0 && (r.kind == STOP || r.kind == TAKE || r.kind == TRAILING)
  { self := { r with
      active := if left == 0 then 0 else r.active
      flags := if fires then r.flags ||| FIRED else r.flags
      link := if left == 0 || (linked && rest == 0) then NONE else r.link
      remaining := left
      lastFill := if r.kind == TWAP then now else r.lastFill }
    other := { t with
      active := if rest == 0 then 0 else t.active
      link := if rest == 0 || left == 0 then NONE else t.link
      remaining := rest }
    linked := linked
    price := price
    qty := qty }

/-! ## On the bytes of the book -/

/-- The first eight bytes of an order. -/
def headOf (r : Order) : UInt64 :=
  r.active.toUInt64 ||| r.kind.toUInt64 <<< 8 ||| r.buys.toUInt64 <<< 16 ||| r.flags.toUInt64 <<< 24 |||
  r.link.toUInt64 <<< 32 ||| r.reserved1.toUInt64 <<< 40 ||| r.reserved2.toUInt64 <<< 48 |||
  r.reserved3.toUInt64 <<< 56

/-- What a fill stores: order `i` at `at_`, its linked order at `kAt`, the answer at `quoteAt`. -/
def Filled.words (f : Filled) (at_ kAt quoteAt : UInt64) : List (UInt64 × UInt64) :=
  [(at_, headOf f.self), (at_ + 32, f.self.remaining)] ++
  (if f.self.kind == TWAP then [(at_ + 56, f.self.lastFill)] else []) ++
  (if f.linked then [(kAt, headOf f.other), (kAt + 32, f.other.remaining)] else []) ++
  [(quoteAt, f.price), (quoteAt + 8, f.qty)]

end Percolator.LimitBook
