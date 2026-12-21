import Percolator.LimitMatcher.Impl.LimitMatcher
import Percolator.LimitMatcher.Audit.LimitMatcher
import Percolator.LimitMatcher.Proofs.LimitMatcher
import Percolator.LimitMatcher.Abi.Cases
import Percolator.AuditChecker
import LeanSVM.Verify.Hygiene

/-!
# Percolator.LimitMatcher.Check

Enforces the `#247` audit-surface rules on `Percolator.LimitMatcher` and runs
`LeanSVM.Verify.Hygiene.auditNamespace` on `Percolator.LimitMatcher.Audit.` and
`Percolator.LimitMatcher.Proofs.`.
-/

#core_audit_check Percolator.LimitMatcher

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.LimitMatcher.Audit." (allowEmpty := true)
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.LimitMatcher.Proofs."
#print axioms Percolator.LimitMatcher.Proofs.audit_complete
