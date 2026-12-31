import LeanSVM.Math
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Svm.AccountsMacro
import Percolator.LimitBook
import Percolator.Matchers.Audit.LimitBookTerms

/-!
# Promises of the Limit order book

Spoken of `Percolator.LimitBook.entry`, the program's six operations.

1. A book is set up only with the signatures of the book account and of its owner, on an empty account of this
   program, naming a real DEX of a Percolator program. It starts with no orders.
2. Only the owner places and cancels. The owner can always cancel one order or all.
3. Placing writes exactly the order asked for, breaks the old link of that slot and ties the new one both ways.
4. My orders are used up only by a trade of my portfolio. A quote is given only while the transaction runs, at top
   level, `TradeWithMatcher` of the Percolator program named at `InitBook`, naming this DEX, this book and, as the
   maker's, a portfolio of the book's owner that names this book. The taker can be anybody.
   PRICE: a program that calls `TradeWithMatcher` itself cannot trade with a book. This does NOT show who called
   this program directly: that Percolator's Core is the only program that can do so inside that instruction is read
   in Core's code, not proved.
5. A quote never gives a worse price than the order's limit and never takes more than the order has, over all
   quotes together. This holds whatever the request says. The taker's own limit is not in the request: Core does not
   pass it on, but a matcher can read it in the instructions sysvar, where the taker's instruction stands. Core still
   refuses every quote that is worse than it.
6. Expiry and TWAP interval are checked against Solana's clock. Trigger and the price of an order without a limit
   hold for the mark and the band IN THE REQUEST. They are as good as what Percolator's Core writes there.
7. A TWAP order is taken only by a row that takes the whole slice, so nobody can restart its waiting time with a
   small fill. An all-or-nothing order is taken whole.
8. Each row is answered by ONE order: of all that can, the one with the best price for the taker, at equal prices the
   lowest slot. The rest of the row is not taken from a second order, so a large row may be filled in part and the taker
   asks again. A linked order loses as much as was filled. Nothing else changes. With equal sizes the partner is gone
   after a full fill; with unequal sizes the rest of the larger one stays live, without a link (12 overrides 8).
   WARNING: a small order at the best price gives a small fill, although a bigger order behind it could have filled
   everything.
9. Without the owner's signature no order appears, grows or changes its terms; only a trailing order's watermark
   moves, and only towards a better price. Anybody may move it, with a fresh price; a price of 0 is no price.
10. Links are always mutual. Owner, Percolator program and DEX of a book never change.
11. A book cannot be paused: nobody can stop quotes of a book, the owner stops an order by cancelling it.
12. An order marked "only reduce" trades only against the owner's position in that market, and at most as much.
    A fill of exactly that position uses up the order that gave it, if marked, and the order linked to that one, if
    marked (also when the filled order is not): nothing of them stays for a position opened later. Other marked orders
    stay, and so does every order when the position is closed outside this book, by the owner or by a liquidation.
    WARNING: the position is what Core writes in the request. The book cannot check it.
13. No order is quoted when Core's request says that the price is old or the market winds down (`oldPrice`).
    A side that a liquidation has cut does not stop a quote: there a fill is at most one smallest unit off
    (Core's `Trade` page, sentence 2).

Limits of the statements:
- In a history (`Reached`, `HistoryPath`) the data of the instructions account may change to anything between two
  entries (`lean-svm#197`). So the history sentences cover quotes with every content of that account.
- That the instructions account says what runs is Solana's work; lean-svm's model does not tie it to the call.
- An owner's signature that another program passes on counts as the owner's signature: a called instruction is an
  entry of the history with its own signers (`EntryStep`). This program calling itself is not covered.
-/

set_option autoImplicit false

namespace Percolator.LimitBook.Audit
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.LimitBook

def IsBook (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid 896 Head.marker

/-! ### Calls -/

accounts InitAcc := book, owner, percolator, dex
accounts OwnerAcc := book, owner
accounts QuotingAcc := book, portfolio, sysvar
accounts CrankAcc := book, market

svm_call Init accounts InitAcc entry entry opcode 0
svm_call Place accounts OwnerAcc entry entry opcode 1
svm_call Quoting accounts QuotingAcc entry entry opcode 2
svm_call Cancel accounts OwnerAcc entry entry opcode 3
svm_call CancelAll accounts OwnerAcc entry entry opcode 4
svm_call Crank accounts CrankAcc entry entry opcode 5

/-! ### Init -/

def Init.Allowed (d : Init) : Prop :=
  d.metas.length = InitAcc.count ∧ d.Distinct ∧ d.book.signed ∧ d.owner.signed ∧ d.book.writable ∧
  IsRecord d.book.old d.pid 896 0 ∧
  IsRecord d.dex.old d.percolator.key Rec.Dex.size Rec.Dex.marker

def Init.Effect (d : Init) : Prop :=
  let b := view d.book.new.data
  byteArrayReadU32 d.book.new.data 0 = Head.marker ∧
  b.head = { Head.readBytesAt ByteArray.empty 0 with
             owner := d.owner.key, percolatorProg := d.percolator.key, dex := d.dex.key } ∧
  (∀ i < 8, b.order i = empty) ∧ (∀ j < 8, b.quote j = Quote.readBytesAt ByteArray.empty 0)

/-! ### Common words of the owner's three calls -/

/-- The book's owner signs, and the account is a book. -/
def ByOwner (pid : Pubkey) (acc owner : AttemptAccount ByteArray) : Prop :=
  owner.signed ∧ acc.writable ∧ IsBook acc.old pid ∧ (view acc.old.data).head.owner = owner.key

/-- The other order of a linked pair, if `i` has one that links back. -/
def linkedBack (s : Orders) (i : Nat) : Option Nat :=
  let j := (s i).link.toNat
  if (s i).active ≠ 0 ∧ j < 8 ∧ j ≠ i ∧ (s j).active ≠ 0 ∧ (s j).link.toNat = i then some j else none

/-- Slot `i` emptied. An order that was linked to it loses its link and nothing else. -/
def removed (s : Orders) (i : Nat) : Orders :=
  let s' := match linkedBack s i with
    | some j => set s j { s j with link := NONE }
    | none => s
  set s' i empty

/-- Only the orders change. -/
def OnlyOrders (old new : ByteArray) (s : Orders) : Prop :=
  byteArrayReadU32 new 0 = byteArrayReadU32 old 0 ∧ (view new).head = (view old).head ∧
    (∀ j < 8, (view new).quote j = (view old).quote j) ∧
    ∀ i < 8, (view new).order i = s i

/-! ### Cancel -/

def Cancel.slot (d : Cancel) : Nat := (byteArrayRead d.ix 1).toNat
def Cancel.Allowed (d : Cancel) : Prop :=
  d.metas.length = OwnerAcc.count ∧ d.Distinct ∧ 2 ≤ d.ix.size ∧ ByOwner d.pid d.book d.owner ∧ d.slot < 8
def Cancel.Effect (d : Cancel) : Prop :=
  OnlyOrders d.book.old.data d.book.new.data (removed (view d.book.old.data).order d.slot)

def CancelAll.Allowed (d : CancelAll) : Prop := d.metas.length = OwnerAcc.count ∧ d.Distinct ∧
    ByOwner d.pid d.book d.owner
def CancelAll.Effect (d : CancelAll) : Prop :=
  OnlyOrders d.book.old.data d.book.new.data (fun _ => empty)

/-! ### Place -/

def Place.req (d : Place) : Request := Request.readBytes d.ix

/-- The numbers that each kind of order needs. -/
def GoodParams (r : Request) : Prop :=
  0 < r.market ∧ 0 < r.qty ∧ r.limit ≤ MAX_PRICE ∧ r.kind ≤ TWAP ∧
  (r.kind = LIMIT → 0 < r.limit) ∧
  (r.kind = STOP ∨ r.kind = TAKE → 0 < r.trigger ∧ r.trigger ≤ MAX_PRICE ∧ r.param ≤ BPS_DEN) ∧
  (r.kind = TRAILING → 0 < r.trigger ∧ r.trigger ≤ MAX_PRICE ∧ 0 < r.param ∧ r.param ≤ 5000) ∧
  (r.kind = TWAP → 0 < r.trigger)

/-- A link names another slot with an order for the same market that is free or already linked to this slot. -/
def GoodLink (s : Orders) (r : Request) : Prop :=
  r.link ≠ NONE →
    r.link.toNat < 8 ∧ r.link.toNat ≠ r.slot.toNat ∧ (s r.link.toNat).active ≠ 0 ∧
    (s r.link.toNat).market = r.market ∧
    ((s r.link.toNat).link = NONE ∨ (s r.link.toNat).link.toNat = r.slot.toNat)

def Place.order (r : Request) : Order :=
  { empty with active := 1, kind := r.kind, buys := if r.buys ≠ 0 then 1 else 0, flags := r.flags &&& 0x0F,
               link := r.link, market := r.market, limit := r.limit, trigger := r.trigger, remaining := r.qty,
               expiry := r.expiry, param := r.param }

def Place.Allowed (d : Place) : Prop :=
  d.metas.length = OwnerAcc.count ∧ d.Distinct ∧ 54 ≤ d.ix.size ∧ ByOwner d.pid d.book d.owner ∧
    d.req.slot.toNat < 8 ∧ GoodParams d.req ∧
  GoodLink (view d.book.old.data).order d.req

def Place.Effect (d : Place) : Prop :=
  let r := d.req
  let s := set (removed (view d.book.old.data).order r.slot.toNat) r.slot.toNat (Place.order r)
  let s' := if r.link = NONE then s else set s r.link.toNat { s r.link.toNat with link := r.slot }
  OnlyOrders d.book.old.data d.book.new.data s'

/-! ### Crank -/

def Crank.slot (d : Crank) : Nat := (byteArrayRead d.ix 1).toNat
def Crank.mkt (d : Crank) : Rec.Market := Rec.Market.readBytes d.market.old.data

def Crank.Allowed (d : Crank) : Prop :=
  let h := (view d.book.old.data).head
  let o := (view d.book.old.data).order d.slot
  let m := d.mkt
  d.metas.length = CrankAcc.count ∧ d.Distinct ∧ 2 ≤ d.ix.size ∧ d.book.writable ∧ IsBook d.book.old d.pid ∧
  IsRecord d.market.old h.percolatorProg Rec.Market.size Rec.Market.marker ∧ m.dex = h.dex ∧ m.status = STATUS_ACTIVE ∧
  -- there is a price, and it is fresh
  m.markPrice ≠ 0 ∧ m.lastOracleSlot ≤ d.c.slot ∧ d.c.slot - m.lastOracleSlot ≤ m.maxStaleness ∧
  d.slot < 8 ∧ o.active ≠ 0 ∧ o.kind = TRAILING ∧ o.market = m.marketId ∧ o.flags &&& FIRED = 0

/-- A buy follows the lowest price seen, a sell the highest. -/
def followed (o : Order) (mark : UInt64) : UInt64 :=
  if o.buys ≠ 0 then min o.trigger mark else max o.trigger mark

def Crank.Effect (d : Crank) : Prop :=
  let s := (view d.book.old.data).order
  OnlyOrders d.book.old.data d.book.new.data
    (set s d.slot { s d.slot with trigger := followed (s d.slot) d.mkt.markPrice })

/-! ### Quote -/

def Quoting.count (d : Quoting) : Nat := (byteArrayRead d.ix MatcherHead.count.toNat).toNat
def Quoting.number (d : Quoting) : UInt64 := byteArrayReadU64 d.ix MatcherHead.number.toNat
/-- The rows that Percolator asks. -/
def Quoting.rows (d : Quoting) : List MatcherRow := (List.range d.count).map (MatcherRequest.row d.ix)

/-- What the instructions account says about the transaction's running TOP-LEVEL instruction: the program is
`prog`, it is `TradeWithMatcher`, and it names `dex`, the maker's `portfolio` and `bookKey` at accounts 0, 3 and 5. -/
def CallerIs (sys : ByteArray) (prog dex portfolio bookKey : Pubkey) : Prop :=
  6 ≤ sys.size ∧
  let count := (byteArrayReadU16 sys 0).toNat
  let cur := (byteArrayReadU16 sys (sys.size - 2)).toNat
  cur < count ∧ 2 + cur * 2 + 2 ≤ sys.size ∧
  let start := (byteArrayReadU16 sys (2 + cur * 2)).toNat
  start + 2 ≤ sys.size ∧
  let n := (byteArrayReadU16 sys start).toNat
  8 ≤ n ∧ n ≤ 64 ∧ start + 37 + n * 33 ≤ sys.size ∧
  byteArrayReadPubkey sys (start + 3) = dex ∧ byteArrayReadPubkey sys (start + 102) = portfolio ∧
  byteArrayReadPubkey sys (start + 168) = bookKey ∧ byteArrayReadPubkey sys (start + 2 + n * 33) = prog ∧
  1 ≤ (byteArrayReadU16 sys (start + 34 + n * 33)).toNat ∧
  byteArrayRead sys (start + 36 + n * 33) = IxOp.tradeWithMatcher

def instructionsAccount : Pubkey :=
  ⟨0x66d17b1817d5a706, 0xc0c2fd5504d4da35, 0xa57556218fc624c1, 0x000000085fcbbadb⟩

/-- Who may ask: Percolator, in a trade against the owner's portfolio that names this book. -/
def Quoting.FromPercolator (d : Quoting) : Prop :=
  let h := (view d.book.old.data).head
  let p := Rec.Portfolio.readBytes d.portfolio.old.data
  IsRecord d.portfolio.old h.percolatorProg Rec.Portfolio.accountSize Rec.Portfolio.marker ∧
  p.dex = h.dex ∧ p.owner = h.owner ∧ p.matcherCtx = d.book.key ∧
  d.sysvar.key = instructionsAccount ∧
  CallerIs d.sysvar.old.data h.percolatorProg h.dex d.portfolio.key d.book.key

def Quoting.Allowed (d : Quoting) : Prop :=
  d.metas.length = QuotingAcc.count ∧ d.Distinct ∧ 1 ≤ d.count ∧ d.count ≤ 8 ∧ 16 + d.count * 48 ≤ d.ix.size ∧
  d.book.writable ∧ IsBook d.book.old d.pid ∧ d.FromPercolator ∧
  ∃ quotes s', Answers d.c.slot (view d.book.old.data).order d.rows quotes s'

def Quoting.Effect (d : Quoting) : Prop :=
  let old := view d.book.old.data
  let new := view d.book.new.data
  ∃ quotes s', Answers d.c.slot old.order d.rows quotes s' ∧
    byteArrayReadU32 d.book.new.data 0 = Head.marker ∧
    new.head = { old.head with status := 0, seq := d.number } ∧ (∀ i < 8, new.order i = s' i) ∧
    (∀ j < d.count, quotes[j]? = some (new.quote j)) ∧ (∀ j < 8, d.count ≤ j → new.quote j = old.quote j)

/-! ### The sentences -/

/-- Nothing but the six calls: data that does not start with 0 to 5 is refused. Empty data has no first byte:
`EmptyRefused` speaks of it. -/
def OnlySixCalls : Prop := ∀ (op : UInt8) (d : Attempt entry op 0), 6 ≤ op.toNat → ¬ d.ok

/-- A call that succeeds has instruction data: an empty instruction is refused, whatever the accounts and the signers
are. -/
def EmptyRefused : Prop := ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey),
  AgaveTxBounds c ms sg ix → Ran entry c ms sg ix pid c' → 0 < ix.size

/-- A call with any other number of accounts is refused. -/
def AccountCounts : Prop :=
  Init.ExactlyThisManyAccounts ∧ Place.ExactlyThisManyAccounts ∧ Quoting.ExactlyThisManyAccounts ∧
  Cancel.ExactlyThisManyAccounts ∧ CancelAll.ExactlyThisManyAccounts ∧ Crank.ExactlyThisManyAccounts

/-- Success means allowed, allowed means success, and success has exactly this effect on the book and no effect on
any other account. -/
def OnlyIf : Prop :=
  (∀ d : Init, d.ok → d.Allowed) ∧ (∀ d : Place, d.ok → d.Allowed) ∧ (∀ d : Quoting, d.ok → d.Allowed) ∧
  (∀ d : Cancel, d.ok → d.Allowed) ∧ (∀ d : CancelAll, d.ok → d.Allowed) ∧ (∀ d : Crank, d.ok → d.Allowed)

def Effects : Prop :=
  (∀ d : Init, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key]) ∧
  (∀ d : Place, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key]) ∧
  (∀ d : Quoting, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key]) ∧
  (∀ d : Cancel, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key]) ∧
  (∀ d : CancelAll, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key]) ∧
  (∀ d : Crank, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key])

/-- The owner can always cancel: `Allowed` of the two cancel calls says nothing about the orders. -/
def Works : Prop :=
  (∀ d : Init, d.Allowed → d.ok) ∧ (∀ d : Cancel, d.Allowed → d.ok) ∧ (∀ d : CancelAll, d.Allowed → d.ok) ∧
  (∀ d : Place, d.Allowed → d.ok) ∧ (∀ d : Crank, d.Allowed → d.ok)

/-- A quote that is allowed goes through, if the book comes from the program and each row's band is one that
Percolator sends: within its limit. -/
def QuoteWorks : Prop := ∀ (dep : Deployment) (d : Quoting), Reached entry dep d.c → d.pid = dep.progId →
  (∀ a ∈ d.rows, a.bandBps ≤ BPS_DEN) → d.Allowed → d.ok

/-- The answer is what Percolator accepts: the number asked for, and for every row a price that is not 0 and a
quantity from 1 to the one asked. -/
def QuoteGoodAnswer : Prop := ∀ d : Quoting, d.ok →
  MatcherRequest.GoodAnswer d.book.new.data d.number d.count (MatcherRequest.row d.ix)

/-- The sentences are not about nothing: a book that the program made (`InitBook`, `PlaceOrder`) quotes a size. -/
def SomeQuote : Prop := ∃ (dep : Deployment) (d : Quoting), Reached entry dep d.c ∧ d.pid = dep.progId ∧
  (∀ a ∈ d.rows, a.bandBps ≤ BPS_DEN) ∧ d.Allowed ∧ d.ok ∧ ∃ j < d.count, 0 < ((view d.book.new.data).quote j).qty

/-! ### The maker's price and size, whatever the request says

A quote uses up the order at once: the trade of the same Percolator instruction happens, or the whole transaction
fails and nothing is used up. That is read in Percolator's code, not proved here. -/

/-- What the quote `d` took from slot `i`, if row `j` was answered by slot `slot j`. -/
def taken (d : Quoting) (slot : Nat → Nat) (i : Nat) : Nat :=
  (((List.range d.count).filter (slot · = i)).map fun j => ((view d.book.new.data).quote j).qty.toNat).sum

/-- Row `j` was answered by order `slot j`: each quoted price is within that order's limit, and what is taken from
an order comes off it. -/
def Attributes (d : Quoting) (slot : Nat → Nat) : Prop :=
  let old := (view d.book.old.data).order
  let new := view d.book.new.data
  (∀ j < d.count, slot j < 8 ∧ let r := old (slot j); let q := new.quote j
    r.active ≠ 0 ∧ 0 < q.qty ∧ (r.limit ≠ 0 → if r.buys ≠ 0 then q.price ≤ r.limit else r.limit ≤ q.price)) ∧
  ∀ i < 8, taken d slot i + (new.order i).remaining.toNat ≤ (old i).remaining.toNat

def LimitAndSize : Prop := ∀ d : Quoting, d.ok → ∃ slot, Attributes d slot

/-- Links are mutual: a linked order names a different live order of the same market that names it back. So a fill
of a linked order can only cut its partner. -/
def LinksAreMutual : Prop := ∀ (dep : Deployment) (c : Chain), Reached entry dep c → ∀ k : Pubkey,
  IsBook (c.acctOrEmpty k) dep.progId → let s := (view (c.acctOrEmpty k).data).order
  ∀ i < 8, (s i).active ≠ 0 → (s i).link ≠ NONE →
    (s i).link.toNat < 8 ∧ (s i).link.toNat ≠ i ∧ (s (s i).link.toNat).active ≠ 0 ∧
    (s (s i).link.toNat).link.toNat = i ∧ (s (s i).link.toNat).market = (s i).market

/-- A book stays a book, of the same owner, Percolator program and DEX. -/
def OwnerStays : Prop := ∀ (dep : Deployment) (c c' : Chain) history, Reached entry dep c →
  HistoryPath (EntryStep dep) c history c' → ∀ k : Pubkey, IsBook (c.acctOrEmpty k) dep.progId →
  let h := (view (c.acctOrEmpty k).data).head
  let h' := (view (c'.acctOrEmpty k).data).head
  IsBook (c'.acctOrEmpty k) dep.progId ∧ h'.owner = h.owner ∧ h'.percolatorProg = h.percolatorProg ∧ h'.dex = h.dex

/-- One entry that the key `who` did not sign. -/
def Unsigned (dep : Deployment) (who : Pubkey) (c : Chain) (e : TxEntry) (c' : Chain) : Prop :=
  EntryStep dep c e c' ∧ ∀ metas sg ix calls, e = .ours metas sg ix calls → who ∉ sg

/-- Without the owner's signature no order appears, grows or changes its terms. -/
def NeverGrows : Prop := ∀ (dep : Deployment) (c c' : Chain) (k : Pubkey) history, Reached entry dep c →
  IsBook (c.acctOrEmpty k) dep.progId →
  HistoryPath (Unsigned dep (view (c.acctOrEmpty k).data).head.owner) c history c' →
  ∀ i < 8, let r := (view (c.acctOrEmpty k).data).order i
  let r' := (view (c'.acctOrEmpty k).data).order i
  r'.remaining ≤ r.remaining ∧ (r'.active ≠ 0 → r.active ≠ 0) ∧ r'.kind = r.kind ∧ r'.buys = r.buys ∧
  r'.market = r.market ∧ r'.limit = r.limit ∧ r'.expiry = r.expiry ∧ r'.param = r.param ∧
  r'.flags &&& 0x0F = r.flags &&& 0x0F ∧ (r.flags &&& FIRED ≠ 0 → r'.flags &&& FIRED ≠ 0) ∧
  -- only a trailing order's watermark moves, and only towards a better price
  (if r.kind = TRAILING then (if r.buys ≠ 0 then r'.trigger ≤ r.trigger else r.trigger ≤ r'.trigger)
    else r'.trigger = r.trigger)

/-- Quotes of the book `k`, one after the other, with anything in between that the key `who` did not sign. -/
def QuoteRow (dep : Deployment) (who k : Pubkey) : Chain → List (Quoting × (Nat → Nat)) → Chain → Prop
  | c, [], c' => ∃ between, HistoryPath (Unsigned dep who) c between c'
  | c, (d, slot) :: rest, c' =>
      (∃ between, HistoryPath (Unsigned dep who) c between d.c) ∧ Stepped dep d ∧ d.book.key = k ∧
      Attributes d slot ∧ QuoteRow dep who k d.committed rest c'

/-- All quotes together take no more from an order than it had, until the owner signs again. -/
def NeverBeyondSize : Prop := ∀ (dep : Deployment) (c c' : Chain) (k : Pubkey) quotes, Reached entry dep c →
  IsBook (c.acctOrEmpty k) dep.progId →
  QuoteRow dep (view (c.acctOrEmpty k).data).head.owner k c quotes c' → ∀ i < 8,
  (quotes.map fun f => taken f.1 f.2 i).sum + ((view (c'.acctOrEmpty k).data).order i).remaining.toNat ≤
    ((view (c.acctOrEmpty k).data).order i).remaining.toNat

/-- A fill of exactly the owner's position uses up the order that gave it, if it is marked "only reduce", and its
linked order, if that one is marked, whether or not the first is, however much was left of them (item 12). -/
def DoneWhenClosed : Prop := ∀ (now : UInt64) (s s' : Orders) (a : MatcherRow) (q : Quote), Answer now s a q s' →
  q.qty = a.makerContracts → ∃ i < 8, CanAnswer now (s i) a q.price.toNat ∧
    (∀ k < 8, ∀ p, CanAnswer now (s k) a p → ¬ Better a.takerBuys p q.price.toNat ∧ (p = q.price.toNat → i ≤ k)) ∧
    q.qty = min a.qty (mostFor (s i) a) ∧
    ((s i).flags &&& REDUCE_ONLY ≠ 0 → (s' i).active = 0) ∧
    let j := (s i).link.toNat
    (j < 8 → j ≠ i → (s j).market = (s i).market → (s j).flags &&& REDUCE_ONLY ≠ 0 → (s' j).active = 0)

/-- For the time, mark and band in the request: an order without a limit price trades within its slippage of the
mark and within the market's band.
Trailing and TWAP orders trade at the mark. -/
def MarketOrderPrice : Prop := ∀ (now : UInt64) (r : Order) (a : MatcherRow) (p : Nat), 0 < a.mark →
  CanAnswer now r a p → r.limit = 0 →
  let off := (p - a.mark.toNat) + (a.mark.toNat - p)
  off ≤ bps a.mark a.bandBps ∧
  if r.kind = STOP ∨ r.kind = TAKE then off ≤ bps a.mark r.param else off = 0

end Percolator.LimitBook.Audit
