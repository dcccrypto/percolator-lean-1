import Percolator.Matchers.Audit.MatcherTrade
import Percolator.Matchers.Audit.LimitBook

/-!
# A trade against a limit order book goes through

If the maker's limit book holds a fitting order, your limit allows the price and both of you can afford it, your trade
goes through.

The trade is Core's Op 23 (`TradeWithMatcher`). What a successful one does is said for every matcher
(`Core/Audit/TradeOp23`), and what the book answers is said on its own page (`Matchers/Audit/LimitBook`). This page
says that the two fit: the call succeeds.

ASSUMED about Solana, two things:
* The instructions account says which instruction runs: here, this `TradeWithMatcher` with these accounts
  (`ListsThisCall`). The book reads it, and refuses every caller but Core. The model does not tie that account to the
  running call.
* A call of the book that would succeed does succeed (`MatcherAnswersIfRuns`). Compute and call depth are not counted.

WARNING: this is for a call that is its own top-level instruction. A program that calls Core cannot trade with a book.
-/
set_option autoImplicit false

namespace Percolator.LimitBook.Audit.Trade
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.TradeOp23
open Percolator.Core.Audit.TradeText
open Percolator.Matchers.Audit.MatcherTrade

/-- The wiring of a trade with a book: what every matcher needs, and that this one is a deployed limit book. -/
structure BookWired (dep : Deployment) (t : TradeOp23.Call) (vault : Pubkey) : Prop extends
    Wired LimitBook.entry t vault where
  /-- The chain is one that the book's program can be in, and the matcher named is that program. -/
  reached : Reached LimitBook.entry dep t.c
  matcher : t.matcher.key = dep.progId

/-- **The book is this maker's**: it is a book, it was set up for this Core and this DEX, and its owner owns the
maker's portfolio. (That the portfolio names this book is part of `Allowed`.) -/
def MakersBook (dep : Deployment) (t : TradeOp23.Call) : Prop :=
  let account := t.c.acctOrEmpty t.ctx.key
  let head := (view account.data).head
  IsBook account dep.progId ∧ head.percolatorProg = t.pid ∧ head.dex = t.dex.key ∧ head.owner = t.maker.before.owner

/-- ASSUMED about Solana: the instructions account says that this call runs. -/
def ListsThisCall (t : TradeOp23.Call) : Prop :=
  CallerIs (t.c.acctOrEmpty t.instructions.key).data t.pid t.dex.key t.maker.key t.ctx.key

/-- The request as the book reads it: one row for each traded market. -/
def rows (t : TradeOp23.Call) : List MatcherRow :=
  (List.range t.orders.length).map
    (MatcherRequest.row ⟨(request t.c t.maker.key t.ctx.key t.orders).bytes.toArray⟩)

/-- **There is an order**: the book's orders answer every traded market, with `quotes`. -/
def OrdersAnswer (t : TradeOp23.Call) (quotes : List LimitBook.Quote) : Prop :=
  quotes ≠ [] ∧ ∃ after,
    Answers t.c.slot t.c.unixTimestamp (view (t.c.acctOrEmpty t.ctx.key).data).order (rows t) quotes after

/-- The book's quotes as offers. -/
def offers (quotes : List LimitBook.Quote) : List Offer := quotes.map fun q => ⟨q.price, q.qty⟩

/-- **The trade goes through.** `Allowed` is what Core asks of every call of Op 23; `CanTrade`: both can afford the
fills. -/
def TradeGoesThrough : Prop :=
  ∀ (dep : Deployment) (t : TradeOp23.Call) (vault : Pubkey) (quotes : List LimitBook.Quote),
    t.Allowed → BookWired dep t vault → ListsThisCall t → MatcherAnswersIfRuns LimitBook.entry t →
    MakersBook dep t → OrdersAnswer t quotes → LimitsAllow t (offers quotes) →
    CanTrade t.c t.taker.key t.maker.key (fillsOf t (offers quotes)) → t.ok

/-- The sentence is about something: one trade that meets everything it asks. -/
def TradeGoesThroughNV : Prop :=
  ∃ (dep : Deployment) (t : TradeOp23.Call) (vault : Pubkey) (quotes : List LimitBook.Quote),
    t.Allowed ∧ BookWired dep t vault ∧ ListsThisCall t ∧ MatcherAnswersIfRuns LimitBook.entry t ∧
    MakersBook dep t ∧ OrdersAnswer t quotes ∧ LimitsAllow t (offers quotes) ∧
    CanTrade t.c t.taker.key t.maker.key (fillsOf t (offers quotes))

end Percolator.LimitBook.Audit.Trade
