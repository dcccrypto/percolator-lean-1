import Percolator.LimitMatcher.Proofs.Witness

/-!
# Percolator.LimitMatcher.Proofs.LimitMatcher

`audit_complete`: all 10 promises of `Percolator.LimitMatcher.Audit.AllPromises` and their 10
witnesses.
-/
namespace Percolator.LimitMatcher.Proofs

open Percolator.LimitMatcher.Audit

theorem audit_complete : Percolator.LimitMatcher.Audit.AllPromises :=
  ⟨bookEditsOwnerOnly_proved, bookEditsOwnerOnlyNV_proved,
   bookEditsRejectNonOwner_proved, bookEditsRejectNonOwnerNV_proved,
   initBookFreshAndSigned_proved, initBookFreshAndSignedNV_proved,
   initBookRejectsHijack_proved, initBookRejectsHijackNV_proved,
   fillOrdersOwnPortfolioOnly_proved, fillOrdersOwnPortfolioOnlyNV_proved,
   fillOrdersRejectsForeign_proved, fillOrdersRejectsForeignNV_proved,
   crankTrailingFreshActiveOnly_proved, crankTrailingFreshActiveOnlyNV_proved,
   crankTrailingRejectsStale_proved, crankTrailingRejectsStaleNV_proved,
   neverTouchesForeignAccounts_proved, neverTouchesForeignAccountsNV_proved,
   rejectsUnknownOpcode_proved, rejectsUnknownOpcodeNV_proved⟩

end Percolator.LimitMatcher.Proofs
