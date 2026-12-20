import Percolator.Reward.Impl.RewardModule
import Percolator.Reward.Audit.Reward
import Percolator.Reward.Clearing
import Percolator.Reward.Proofs.Reward
import Percolator.Reward.Abi.Cases
import Percolator.AuditChecker
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Reward.Check

Enforces the `#247` audit-surface rules on `Percolator.Reward` and runs
`LeanSVM.Verify.Hygiene.auditNamespace` on `Percolator.Reward.Audit.` and
`Percolator.Reward.Proofs.`.
-/

#core_audit_check Percolator.Reward

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Audit." (allowEmpty := true)
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs."
