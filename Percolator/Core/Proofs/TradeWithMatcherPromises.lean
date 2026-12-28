import Percolator.Core.Proofs.TradeWithMatcherCallWorks
import Percolator.Core.Proofs.TradeWithMatcherAsked
import Percolator.Core.Proofs.TradeWithMatcherPage

/-!
# Everything that `Audit/TradeOp23` promises of Op 23
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherPromises

open Percolator.Core.Audit

theorem promises : TradeOp23.Promises :=
  ⟨TradeWithMatcherPage.onlyIf, TradeWithMatcherPage.whatItDoes, TradeWithMatcherAsked.askedOnce,
    TradeWithMatcherPage.onlyGoodAnswers, TradeWithMatcherCallWorks.answeredTradesWork⟩

end Percolator.Core.Proofs.TradeWithMatcherPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherPromises."
