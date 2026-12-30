import LeanSVM.Verify.Hygiene
import Percolator.Matchers.Audit.MatchersAll
import Percolator.Matchers.Proofs.PropAmmHistory
import Percolator.Matchers.Proofs.PropAmmExample
import Percolator.Matchers.Proofs.PropAmmUpdate
import Percolator.Matchers.Proofs.PropAmmForCore
import Percolator.Matchers.Proofs.LimitPromises
import Percolator.Matchers.Proofs.LimitHistory
import Percolator.Matchers.Proofs.LimitSentences
import Percolator.Matchers.Proofs.LimitOwner
import Percolator.Matchers.Proofs.LimitLinks
import Percolator.Matchers.Proofs.LimitExample
import Percolator.Matchers.Proofs.LimitExampleCancel
import Percolator.Matchers.Proofs.LimitExampleLinked

/-!
# Percolator.Matchers.Proofs.MatchersAll

Proof bundle: every sentence of the PropAMM and of the Limit order book.

Runs `LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers."` and verifies zero
transitive imports of `Percolator.Core.*` / `PercolatorCore.*`.
-/
namespace Percolator.Matchers.Proofs

open Percolator.Matchers.Audit

open Percolator.PropAmm.Proofs in
/-- The sentences of the PropAMM. -/
theorem propAmm_complete : PropAmmPromises :=
  ⟨onlyFourCalls, emptyRefused, initExactlyWhenAllowed, initEffect, someInitSucceeds, exactlyWhenAllowed, effect,
    updateLeavesQuotable, someUpdateSucceeds, quoteExactlyWhenAllowed, quoteEffect, quoteGood, quoteGoodAnswer,
    someQuoteSucceeds, noteExactlyWhenAllowed, noteEffect, Example.someTradeAfterANote, olderIsNeverCheaper,
    takerPaysAtMostTheWidestDistance,
    ownerStays, onlyNotesWritePrices, notedTimesOnlyMoveForward⟩

open Percolator.LimitBook.Proofs in
/-- The sentences of the Limit order book. -/
theorem limitBook_complete : LimitBookPromises :=
  ⟨onlySixCalls, emptyRefused, accountCounts, onlyIf, effects, works, quoteWorks, quoteGoodAnswer, Example.someQuote,
    limitAndSize, linksAreMutual, ownerStays, neverGrows, neverBeyondSize, doneWhenClosed,
    marketOrderPrice⟩

/-- All of it together. -/
theorem matchers_all_complete : MatchersAllPromises :=
  ⟨propAmm_complete, limitBook_complete⟩

-- Listed: statements whose witnesses are fixed in ways the check cannot follow (lean-svm#223).
-- `limitBook_complete`: `answers`, `s'` are fixed by `Answers`, a recursion over the rows; `slot` by `∀ j < d.count`
--   in `Attributes`.
-- `matchers_all_complete`: the same three binders, through `LimitBookPromises` inside the bundle.
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers."
  (reviewed := [`Percolator.Matchers.Proofs.limitBook_complete, `Percolator.Matchers.Proofs.matchers_all_complete])

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let bad := env.header.moduleNames.filter fun n =>
    let s := n.toString
    s.startsWith "Percolator.Core" || s.startsWith "PercolatorCore"
  if !bad.isEmpty then
    throwError "Core import leak detected: {bad}"
  IO.println "[Zero-Core-Leak Audit PASSED] 0 Percolator.Core / PercolatorCore modules imported."

end Percolator.Matchers.Proofs
