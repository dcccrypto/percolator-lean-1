import Percolator.Core.Proofs.HistoryOps
/-- The rule, for every history: `StaysSane` in Percolator/Core/Audit/Headline.lean. This line compiles only if the proof does. -/
theorem the_vault_rule : Percolator.Core.Audit.Headline.StaysSane := Percolator.Core.Proofs.Never.staysSane
#print axioms the_vault_rule
