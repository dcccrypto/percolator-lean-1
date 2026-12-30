import Percolator.Matchers.Audit.PropAmm
import Percolator.Matchers.Audit.LimitBook

/-!
# Percolator.Matchers.Audit.MatchersAll

Audit bundle of the two companion matchers: the sentences of the PropAMM (`Percolator.Matchers.Audit.PropAmm`) and of the
Limit order book (`Percolator.Matchers.Audit.LimitBook`). Zero transitive imports of `Percolator.Core.*`.
-/
namespace Percolator.Matchers.Audit

open Percolator.PropAmm.Audit in
/-- Every sentence of the PropAMM. -/
def PropAmmPromises : Prop :=
  OnlyFourCalls ∧ EmptyRefused ∧ InitExactlyWhenAllowed ∧ InitEffect ∧ SomeInitSucceeds ∧
  UpdateExactlyWhenAllowed ∧ UpdateEffect ∧
  UpdateLeavesQuotable ∧ SomeUpdateSucceeds ∧ QuoteExactlyWhenAllowed ∧ QuoteEffect ∧ QuoteGood ∧ QuoteGoodAnswer ∧
  SomeQuoteSucceeds ∧ NoteExactlyWhenAllowed ∧ NoteEffect ∧ SomeTradeAfterANote ∧ OlderIsNeverCheaper ∧
  TakerPaysAtMostTheWidestDistance ∧
  OwnerStays ∧ OnlyNotesWritePrices ∧ NotedTimesOnlyMoveForward

open Percolator.LimitBook.Audit in
/-- Every sentence of the Limit order book. -/
def LimitBookPromises : Prop :=
  OnlySixCalls ∧ EmptyRefused ∧ AccountCounts ∧ OnlyIf ∧ Effects ∧ Works ∧ QuoteWorks ∧ QuoteGoodAnswer ∧ SomeQuote ∧
  LimitAndSize ∧ LinksAreMutual ∧ OwnerStays ∧ NeverGrows ∧ NeverBeyondSize ∧ DoneWhenClosed ∧
  MarketOrderPrice

/-- Master security bundle across both companion matchers. -/
def MatchersAllPromises : Prop :=
  PropAmmPromises ∧ LimitBookPromises

end Percolator.Matchers.Audit
