import Percolator.Matchers.Audit.MatcherTrade
import Percolator.Matchers.Audit.PropAmm

/-!
# A trade against a PropAMM goes through

If the maker's PropAMM can quote every market you ask for, your limit allows the price and both of you can afford it,
your trade goes through.

The trade is Core's Op 23 (`TradeWithMatcher`), and the maker's portfolio names the PropAMM context (part of
`Allowed`). What the context quotes is said on the PropAMM's own page (`Matchers/Audit/PropAmm`, `Quote.Allowed` and
`Quote.price`). This page says that the two fit: the call succeeds.

ASSUMED about Solana: a call of the PropAMM that would succeed does succeed (`MatcherAnswersIfRuns`). Compute and call
depth are not counted.
-/
set_option autoImplicit false

namespace Percolator.PropAmm.Audit.Trade
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.TradeOp23
open Percolator.Core.Audit.TradeText
open Percolator.Matchers.Audit.MatcherTrade

/-- `d` is the question that the trade `t` puts to the context: Core's request, with the accounts that Core gives. -/
def Asks (t : TradeOp23.Call) (d : PropAmm.Audit.Quote) : Prop :=
  d.c = t.c ∧ d.pid = t.matcher.key ∧ d.sg = [] ∧
  d.ix = ⟨(request t.c t.maker.key t.ctx.key t.orders).bytes.toArray⟩ ∧
  d.metas = metasOf (given t.ctx.key t.maker.key t.instructions.key)

/-- **The context can quote**, and these are its quotes: the PropAMM's own instruction on this question is allowed, and
each quote is the price and size that its page gives. -/
def ContextQuotes (t : TradeOp23.Call) (quotes : List Offer) : Prop :=
  ∃ d : PropAmm.Audit.Quote, Asks t d ∧ d.Allowed ∧ quotes.length = d.count ∧
    ∀ j q, quotes[j]? = some q → q.qty = d.filled (d.ask j) ∧
      ∃ real age, Noted d.context.old.data d.now (d.ask j).marketId real age ∧
        q.price.toNat = d.price (d.ask j) real age

/-- **The trade goes through.** `Allowed` is what Core asks of every call of Op 23; `CanTrade`: both can afford the
fills. -/
def TradeGoesThrough : Prop :=
  ∀ (t : TradeOp23.Call) (vault : Pubkey) (quotes : List Offer),
    t.Allowed → Wired PropAmm.entry t vault → MatcherAnswersIfRuns PropAmm.entry t →
    ContextQuotes t quotes → LimitsAllow t quotes →
    CanTrade t.c t.taker.key t.maker.key (fillsOf t quotes) → t.ok

/-- The sentence is about something: one trade that meets everything it asks. -/
def TradeGoesThroughNV : Prop :=
  ∃ (t : TradeOp23.Call) (vault : Pubkey) (quotes : List Offer),
    t.Allowed ∧ Wired PropAmm.entry t vault ∧ MatcherAnswersIfRuns PropAmm.entry t ∧ ContextQuotes t quotes ∧
    LimitsAllow t quotes ∧ CanTrade t.c t.taker.key t.maker.key (fillsOf t quotes)

end Percolator.PropAmm.Audit.Trade
