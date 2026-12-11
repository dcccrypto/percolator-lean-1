import Percolator.Verify.TypedAuditIndex
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.TypedProofBAndD
import Percolator.Verify.TypedModuleMathAndIns
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedRewardModuleSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedCompanionSuite
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedPnlSolvent
import Percolator.Verify.TypedWindDownAndLiveness
import Percolator.Verify.TypedWindDownTrace
import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedLiqId
import Percolator.Verify.TypedLiqEnv4
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedTradeWire2
import Percolator.Verify.TypedTradeWire3
import Percolator.Verify.TypedComposition
import Percolator.Verify.TypedInsSlippageAndNoSat
import Percolator.Verify.TypedInsCpiNonVacuity
import Percolator.Verify.TypedCensorshipBounds
import Percolator.Verify.TypedFrozenAndGenesis
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedGenesisReachable
import Percolator.Verify.TypedCompanionStrengthened
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedVaultAmmRewards
import Percolator.Verify.TypedGovernanceSpecs
import Percolator.Verify.TypedIncentivesSpecs
import LeanSVM.Verify.Hygiene

/-!
# Typed Core proof hygiene

Run LeanSVM's pinned audit on the source theorems and the facade. The audit includes
private declarations and checks both statement hygiene and transitive kernel axioms.
The trailing dot on each prefix delimits the namespace.

`TypedKernelSpecs.lean` declares its theorems in `Percolator.Core.Kernels.Specs`.
The suite checks both the requested module-name prefix and that declaration namespace.
-/

namespace Percolator.Verify.TypedHygieneCheck

open Lean Elab Command

/-- Attach source locations to the names printed by LeanSVM's audit. Its existential
findings use the user name, while its axiom findings use the environment name. -/
private def locateFindings (nsPrefix report : String) : MetaM String := do
  let env ← getEnv
  let mut declarations : Std.HashMap String Name := {}
  for (name, info) in env.constants do
    let userName := (privateToUserName? name).getD name
    if userName.toString.startsWith nsPrefix then
      if let .thmInfo _ := info then
        declarations := declarations.insert name.toString name
        declarations := declarations.insert userName.toString name

  let mut lines := #[]
  for line in report.splitOn "\n" do
    let theoremName := (line.splitOn ": ").head!
    let mut diagnostic := line
    if let some name := declarations[theoremName]? then
      if let some ranges ← findDeclarationRanges? name then
        let moduleName := (← findModuleOf? name).getD env.mainModule
        let file := moduleName.toString.replace "." "/"
        diagnostic := s!"{file}.lean:{ranges.selectionRange.pos.line}: {line}"
    lines := lines.push diagnostic
  return String.intercalate "\n" lines.toList

-- Log each failed audit as a build error and continue so all namespaces are checked.
#eval show CommandElabM Unit from liftTermElabM do
  for nsPrefix in [
    "Percolator.Core.Kernels.Specs.",
    "Percolator.Verify.KernelSpecs.",
    "Percolator.Verify.TypedTradeAndLiqSpecs.",
    "Percolator.Verify.TypedChainComposition.",
    "Percolator.Verify.TypedChainSums.",
    "Percolator.Verify.TypedCompanionFixes.",
    "Percolator.Verify.TypedAdlSafety.",
    "Percolator.Verify.TypedProofBAndD.",
    "Percolator.Verify.TypedInsuranceSpecs.",
    "Percolator.Verify.TypedModuleMathAndIns.",
    "Percolator.Verify.TypedSimpleSpecs.",
    "Percolator.Verify.TypedVaultSpecs.",
    "Percolator.Verify.TypedEwmaAndOcoSpecs.",
    "Percolator.Verify.TypedMatcherSpecs.",
    "Percolator.Verify.TypedRewardModuleSpecs.",
    "Percolator.Verify.TypedOracleAmmSpecs.",
    "Percolator.Verify.TypedOracleAdapterSpecs.",
    "Percolator.Verify.TypedCompanionSuite.",
    "Percolator.Verify.TypedKernelInvPfl.",
    "Percolator.Verify.TypedCommitAndSplBridge.",
    "Percolator.Verify.TypedPnlSolvent.",
    "Percolator.Verify.TypedWindDownAndLiveness.",
    "Percolator.Verify.TypedWindDownTrace.",
    "Percolator.Verify.TypedOutageExit.",
    "Percolator.Verify.TypedLiqPhases.",
    "Percolator.Verify.TypedLiqMode1.",
    "Percolator.Verify.TypedLiqId.",
    "Percolator.Verify.TypedLiqEnv4.",
    "Percolator.Verify.TypedLiqMeta.",
    "Percolator.Verify.TypedSimpleWire.",
    "Percolator.Verify.TypedVaultWire.",
    "Percolator.Verify.TypedTradeWire1.",
    "Percolator.Verify.TypedTradeWire2.",
    "Percolator.Verify.TypedTradeWire3.",
    "Percolator.Verify.TypedRefreshLegsWire.",
    "Percolator.Verify.TypedUpdateOraclesWire.",
    "Percolator.Verify.TypedTradeFreshWire.",
    "Percolator.Verify.TypedComposition.",
    "Percolator.Verify.TypedInsSlippageAndNoSat.",
    "Percolator.Verify.TypedInsCpiNonVacuity.",
    "Percolator.Verify.TypedCensorshipBounds.",
    "Percolator.Verify.TypedFrozenAndGenesis.",
    "Percolator.Verify.TypedGeneralLiveness.",
    "Percolator.Verify.TypedGenesisReachable.",
    "Percolator.Verify.TypedCompanionStrengthened.",
    "Percolator.Verify.TypedMultiMarketOutageExit.",
    "Percolator.Verify.TypedCoreExactRules.",
    "Percolator.Verify.TypedVaultAmmRewards.",
    "Percolator.Verify.TypedGovernanceSpecs.",
    "Percolator.Verify.TypedIncentivesSpecs.",
    "Percolator.Verify.PureKernels.",
    "Percolator.Verify.PureTradeCore.",
    "Percolator.Verify.PureLiquidateAndWindDown.",
    "Percolator.Verify.PureChainInvariants.",
    "Percolator.Verify.TypedAuditIndex."
  ] do
    try
      LeanSVM.Verify.Hygiene.auditNamespace nsPrefix
    catch ex =>
      let report ← ex.toMessageData.toString
      let located ← locateFindings nsPrefix report
      logError m!"{nsPrefix}\n{located}"

end Percolator.Verify.TypedHygieneCheck
