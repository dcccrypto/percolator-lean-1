import LeanSVM.Math
import Percolator.LimitBook.Impl.Records
import Percolator.MatcherRequest

/-!
# The words of the Limit order book's promises

The orders of a book, the price of an order, and which order answers a row of Percolator's request. No program.
-/
set_option autoImplicit false

namespace Percolator.LimitBook.Audit
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.LimitBook

/-- The eight orders of a book, by slot. -/
abbrev Orders := Nat → Order

structure Book where
  head  : Head
  order : Orders
  quote : Nat → Quote

def view (data : ByteArray) : Book :=
  ⟨Head.readBytesAt data 0, fun i => Order.readBytesAt data (256 + 80 * UInt64.ofNat i),
   fun j => Quote.readBytesAt data (16 + 16 * UInt64.ofNat j)⟩

def empty : Order := Order.readBytesAt ByteArray.empty 0

def set (s : Orders) (i : Nat) (o : Order) : Orders := fun k => if k = i then o else s k

/-- Basis points of the mark, rounded down: the widest move that the market allows, or an order's slippage. -/
def bps (mark b : UInt64) : Nat := mark.toNat * b.toNat / 10000

/-- The price of a market order: the mark, moved against the maker by the slippage, but not past the maker's limit
if the mark itself is inside the limit. 0 means: no price. -/
def marketPrice (buys : Bool) (mark limit : UInt64) (slip : Nat) : Nat :=
  let raw := if buys then mark.toNat + slip else if slip < mark.toNat then mark.toNat - slip else 1
  if limit = 0 then raw
  else if buys then (if raw ≤ limit.toNat then raw else if mark ≤ limit then limit.toNat else 0)
  else (if limit.toNat ≤ raw then raw else if limit ≤ mark then limit.toNat else 0)

/-- Has a stop, take-profit or trailing order been triggered by this price, now or before? The first fill marks the
order (`FIRED`), however small: the price condition was met then, and what is left trades at later prices, also if the
price goes back. A price that met the condition while nobody filled is not remembered. -/
def Triggered (r : Order) (mark : UInt64) : Prop :=
  r.flags &&& FIRED ≠ 0 ∨
  if r.kind = STOP then (if r.buys ≠ 0 then r.trigger ≤ mark else mark ≤ r.trigger)
  else if r.kind = TAKE then (if r.buys ≠ 0 then mark ≤ r.trigger else r.trigger ≤ mark)
  else
    let step := (r.trigger.toNat * r.param.toNat + 9999) / 10000
    if r.buys ≠ 0 then r.trigger.toNat + step ≤ mark.toNat
    else step < r.trigger.toNat ∧ mark.toNat ≤ r.trigger.toNat - step

/-- The price at which order `r` trades at mark `mark` and band `band`, if its kind is ready. -/
def Price (now : UInt64) (r : Order) (mark band : UInt64) (p : Nat) : Prop :=
  let buys := r.buys ≠ 0
  let widest := bps mark band
  if r.kind = LIMIT then
    r.limit ≠ 0 ∧ p = if r.flags &&& BETTER_PRICE ≠ 0 then
      (if buys then min mark r.limit else max mark r.limit).toNat else r.limit.toNat
  else if r.kind = STOP ∨ r.kind = TAKE then
    Triggered r mark ∧ p = marketPrice buys mark r.limit (min (bps mark r.param) widest)
  else if r.kind = TRAILING then
    r.trigger ≠ 0 ∧ r.param ≠ 0 ∧ Triggered r mark ∧ p = marketPrice buys mark r.limit 0
  else
    r.kind = TWAP ∧ r.trigger ≠ 0 ∧ (r.lastFill = 0 ∨ r.lastFill.toNat + r.param.toNat ≤ now.toNat) ∧
    p = marketPrice buys mark r.limit 0

/-- The most that one fill may take: a TWAP order gives one slice. -/
def cap (r : Order) : UInt64 := if r.kind = TWAP then min r.trigger r.remaining else r.remaining

/-- The orders after `q` of order `i` is filled. A linked order of the same market gives up as much. -/
def filled (now : UInt64) (s : Orders) (i : Nat) (q : UInt64) : Orders :=
  let r := s i
  let left := r.remaining - q
  let fires := left ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING)
  let r' : Order :=
    { r with remaining := left, flags := if fires then r.flags ||| FIRED else r.flags,
             active := if left = 0 then 0 else r.active, link := if left = 0 then NONE else r.link,
             lastFill := if r.kind = TWAP then now else r.lastFill }
  let s := set s i r'
  let j := r.link.toNat
  if j < 8 ∧ j ≠ i ∧ (s j).active ≠ 0 ∧ (s j).market = r.market then
    let other := s j
    let rest := other.remaining - min q other.remaining
    if rest = 0 then
      set (set s j { other with remaining := 0, active := 0, link := NONE }) i { r' with link := NONE }
    else set s j { other with remaining := rest, link := if left = 0 then NONE else other.link }
  else s

/-- The order as a fill of `q` meets it. If that closes the owner's whole position of `held`, an order "only reduce"
has no more than `q`, so the fill uses it up. -/
def closed (r : Order) (q held : UInt64) : Order :=
  { r with remaining := if r.flags &&& REDUCE_ONLY ≠ 0 ∧ q = held ∧ q < r.remaining then q else r.remaining }

/-- `closed` for order `i` and for the live order of the same market that it names. -/
def shrunk (s : Orders) (i : Nat) (q held : UInt64) : Orders := fun k =>
  let j := (s i).link.toNat
  if k = i ∨ (k = j ∧ j < 8 ∧ (s j).active ≠ 0 ∧ (s j).market = (s i).market) then closed (s k) q held else s k

/-! ### One row of the request -/

/-- The position is on the other side of the order. -/
def Closes (r : Order) (a : MatcherRow) : Prop :=
  a.makerSide = (if r.buys ≠ 0 then SIDE_SHORT else SIDE_LONG) ∧ 0 < a.makerContracts

/-- The most order `r` gives to row `a`. -/
def mostFor (r : Order) (a : MatcherRow) : UInt64 :=
  if r.flags &&& REDUCE_ONLY ≠ 0 then min (cap r) a.makerContracts else cap r

/-- Order `r` can answer row `a` at price `p`. -/
def CanAnswer (now : UInt64) (r : Order) (a : MatcherRow) (p : Nat) : Prop :=
  r.active ≠ 0 ∧ r.market = a.marketId ∧ r.remaining ≠ 0 ∧ (r.expiry = 0 ∨ now ≤ r.expiry) ∧
  (r.buys ≠ 0) ≠ (a.takerBuys ≠ 0) ∧
  (r.flags &&& REDUCE_ONLY ≠ 0 → Closes r a) ∧
  a.oldPrice = 0 ∧
  (r.flags &&& POST_ONLY ≠ 0 → r.limit ≠ 0 ∧ (if r.buys ≠ 0 then r.limit ≤ a.mark else a.mark ≤ r.limit)) ∧
  Price now r a.mark a.bandBps p ∧ 0 < p ∧ p ≤ MAX_PRICE.toNat ∧
  (p - a.mark.toNat) + (a.mark.toNat - p) ≤ bps a.mark a.bandBps ∧
  -- all-or-nothing is taken whole, and not at all if the position is smaller
  (r.flags &&& ALL_OR_NOTHING ≠ 0 → cap r ≤ a.qty ∧ mostFor r a = cap r) ∧
  -- a TWAP slice is taken whole; with "only reduce" the slice is the smaller of slice and position
  (r.kind = TWAP → mostFor r a ≤ a.qty)

/-- `p` is better for the taker than `q`. -/
def Better (takerBuys : UInt8) (p q : Nat) : Prop := if takerBuys ≠ 0 then p < q else q < p

/-- One row: the best order answers it, the earliest slot at equal price, and nothing else does. -/
def Answer (now : UInt64) (s : Orders) (a : MatcherRow) (q : Quote) (s' : Orders) : Prop :=
  a.takerBuys ≤ 1 ∧ 0 < a.qty ∧ 0 < a.mark ∧
  ∃ i < 8, CanAnswer now (s i) a q.price.toNat ∧
    (∀ k < 8, ∀ p, CanAnswer now (s k) a p → ¬ Better a.takerBuys p q.price.toNat ∧ (p = q.price.toNat → i ≤ k)) ∧
    q.qty = min a.qty (mostFor (s i) a) ∧ q.qty ≠ 0 ∧
    s' = filled now (shrunk s i q.qty a.makerContracts) i q.qty

/-- The rows one after the other. -/
def Answers (now : UInt64) : Orders → List MatcherRow → List Quote → Orders → Prop
  | s, [], [], s' => s' = s
  | s, a :: rows, q :: quotes, s' => ∃ mid, Answer now s a q mid ∧ Answers now mid rows quotes s'
  | _, _, _, _ => False

end Percolator.LimitBook.Audit
