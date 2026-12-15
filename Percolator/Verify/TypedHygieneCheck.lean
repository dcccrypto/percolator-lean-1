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
import Percolator.Verify.TypedInsCpiNonVacuity
import Percolator.Verify.AbstractCensorshipBounds
import Percolator.Verify.TypedFrozenAndGenesis
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedGenesisReachable
import Percolator.Verify.AbstractCompanionOco
import Percolator.Verify.AbstractCompanionLimitRetrace
import Percolator.Verify.AbstractCompanionEwmaCrank
import Percolator.Verify.AbstractCompanionEwmaState
import Percolator.Verify.AbstractCompanionMatchers
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedVaultAmmRewards
import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedGovernanceSpecs
import Percolator.Verify.TypedIncentivesSpecs
import Percolator.Verify.TypedIncentivesGenesisSpecs
import Percolator.Verify.TypedMigrationBounty
import Percolator.Verify.TypedVaultExitLiveness
import Percolator.Verify.TypedInsExitLiveness
import Percolator.Verify.TypedIncentivesNotice
import Percolator.Verify.TypedMarketCreateRules
import Percolator.Verify.TypedPortfolioSumsSV
import Percolator.Verify.TypedPortfolioSumsT1
import Percolator.Verify.TypedPortfolioSumsT2
import Percolator.Verify.TypedUnwindStutter
import Percolator.Verify.TypedRewardExitLiveness
import Percolator.Verify.TypedWithdrawQueueNi
import Percolator.Verify.TypedReduceOnlyAdmission
import Percolator.Verify.TypedReduceOnlyForwardPrefix
import Percolator.Verify.TypedReduceOnlyForwardStep
import Percolator.Verify.TypedReduceOnlyForward
import Percolator.Verify.TypedWithdrawQueueNiAgave
import Percolator.Verify.TypedPortfolioSumsTrace
import Percolator.Verify.TypedLiqChainCommit
import Percolator.Verify.TypedLiquidationExists
import Percolator.Verify.TypedLiqForwardHelpers
import Percolator.Verify.TypedLiqMode1Helpers
import Percolator.Verify.TypedLiqMode1StackFrame
import Percolator.Verify.TypedLiqMode1Exists
import Percolator.Verify.TypedLiqMode1Chain
import Percolator.Verify.TypedMarketSumsSV
import Percolator.Verify.TypedMarketSumsT2
import Percolator.Verify.TypedMarketSumsT1
import Percolator.Verify.TypedMarketSumsT3
import Percolator.Verify.TypedMarketSumsT4
import Percolator.Verify.TypedMarketSumsTrace
import Percolator.Verify.TypedMarketSumsTransport
import Percolator.Verify.TypedGovCpiDisjoint
import Percolator.Verify.TypedGenesisFlatExit
import Percolator.Verify.TypedVaultAmmExit
import Percolator.Verify.TypedWindDownComplete
import Percolator.Verify.TypedWindDownMulti
import Percolator.Verify.TypedCoreOwnerScopedNi
import Percolator.Verify.TypedPortfolioSumsT3
import Percolator.Verify.AbstractMultiDexIsolation
import Percolator.Verify.TypedBufferExitLiveness
import Percolator.Verify.TypedVetoComposition
import Percolator.Verify.TypedLiqAdlExports
import Percolator.Verify.TypedSequentialShortfall
import Percolator.Verify.TypedRewardClaimExists
import Percolator.Verify.TypedRewardClaimTail
import Percolator.Verify.TypedRewardTraceInv
import Percolator.Verify.TypedRewardCompiledTrace
import Percolator.Verify.TypedRewardFullTrace
import Percolator.Verify.TypedRewardAccountDbTrace
import Percolator.Verify.AbstractTokenOwnerPin
import Percolator.Verify.TypedRewardAccountDbClosure
import Percolator.Verify.TypedRewardAccountDbComplete
import Percolator.Verify.AbstractRewardAccountDbWitness
import Percolator.Verify.TypedRewardAccountDbLiveness
import Percolator.Verify.TypedRewardAccountDbClosureFinal
import Percolator.Verify.TypedRewardAccountDbOpPres
import Percolator.Verify.TypedInsCpiForward
import Percolator.Verify.TypedInsWithdrawExists
import Percolator.Verify.TypedInsRequestCloseExists
import Percolator.Verify.TypedInsWithdrawPayment
import Percolator.Verify.AbstractInsWithdrawMinPayout
import Percolator.Verify.TypedCoreCpiDischarge
import Percolator.Verify.TypedVaultCpiDischarge
import Percolator.Verify.TypedInsCoreLiveOpsLaw
import Percolator.Verify.TypedBufferNavAndBounty
import Percolator.Verify.TypedVaultWithdrawExists
import Percolator.Verify.TypedVaultWithdrawCpi
import Percolator.Verify.TypedVaultWithdrawFinal
import Percolator.Verify.TypedDustRouting
import Percolator.Verify.TypedVaultWithdrawFull
import Percolator.Verify.TypedVaultWithdrawSpotSafety
import Percolator.Verify.TypedVaultSpotAlignedSufficiency
import Percolator.Verify.TypedToken2022Guard
import Percolator.Verify.AbstractToken2022VaultBase
import Percolator.Verify.AbstractToken2022VaultOps
import Percolator.Verify.AbstractToken2022OpLiqFee
import Percolator.Verify.TypedToken2022Vault
import Percolator.Verify.AbstractToken2022Scope
import Percolator.Verify.AbstractToken2022Simple
import Percolator.Verify.AbstractToken2022Lifecycle
import Percolator.Verify.AbstractToken2022Vault
import Percolator.Verify.AbstractToken2022Dmp
import Percolator.Verify.AbstractToken2022Trade
import Percolator.Verify.AbstractToken2022LiqFee
import Percolator.Verify.AbstractToken2022LiqTail
import Percolator.Verify.AbstractToken2022Chain
import Percolator.Verify.AbstractToken2022Witness
import Percolator.Verify.TypedToken2022InitFixture
import Percolator.Verify.TypedEntrypointDispatch
import Percolator.Verify.TypedLiqMultiLegExists
import Percolator.Verify.TypedReduceOnlyOffMark
import Percolator.Verify.TypedWindDownLosingLeg
import Percolator.Verify.TypedLiqMultiLegMode1
import Percolator.Verify.TypedWindDownLosingComplete
import Percolator.Verify.TypedWindDownClearClaim
import Percolator.Verify.TypedLiveRefresh
import Percolator.Verify.TypedResolveFrontedDebt
import Percolator.Verify.TypedReduceOnlyMultiLegDispatch
import Percolator.Verify.TypedCorePoolHistoryProjection
import Percolator.Verify.AbstractLiqBankruptcyFee
import Percolator.Verify.TypedOpenOwnerScopedNi
import Percolator.Verify.TypedOpenOwnerScopedHistory
import Percolator.Verify.TypedVaultOpenTrailGeneral
import Percolator.Verify.TypedCloseAccountExists
import Percolator.Verify.TypedWithdrawOpenMultiLeg
import Percolator.Verify.TypedRewardSettleAndTrace
import Percolator.Verify.TypedCorePoolNavComplete
import Percolator.Verify.TypedLiqMultiLegComplete
import Percolator.Verify.TypedCoreLiveOpsDischarge
import Percolator.Verify.AbstractVaultDepositCpi
import Percolator.Verify.AbstractVaultDepositWitness
import Percolator.Verify.AbstractVaultCancelUnlockedGuard
import Percolator.Verify.TypedShareLedgerInsWithdraw
import Percolator.Verify.TypedShareLedgerVaultDeposit
import Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
import Percolator.Verify.TypedShareLedgerVaultTrace
import LeanSVM.Verify.Hygiene
import Percolator.Verify.TypedLiqSolventPnl
import Percolator.Verify.TypedLiqSelected
import Percolator.Verify.TypedLiqPositiveFixture
import Percolator.Verify.TypedLiqLiveSelected
import Percolator.Verify.AbstractLiqLiveWitness
import Percolator.Verify.TypedAuthenticPoolWitness
import Percolator.Verify.TypedCertifiedCore
import Percolator.Verify.TypedCertifiedElfNonVacuity
import Percolator.Verify.TypedCertifiedEvilMatcher
import Percolator.Verify.TypedCertifiedEwmaOracle
import Percolator.Verify.TypedCertifiedGovernanceModule
import Percolator.Verify.TypedCertifiedIncentivesModule
import Percolator.Verify.TypedCertifiedInsuranceModule
import Percolator.Verify.TypedCertifiedLimitMatcher
import Percolator.Verify.TypedCertifiedMatcher
import Percolator.Verify.TypedCertifiedOracleAdapter
import Percolator.Verify.TypedCertifiedOracleAmmMatcher
import Percolator.Verify.TypedCertifiedPercolatorVault
import Percolator.Verify.TypedCertifiedRewardModule
import Percolator.Verify.TypedCertifiedIndex
import Percolator.Verify.AbstractClearDeadLegWitness
import Percolator.Verify.AbstractGenesisNonFlatExits
import Percolator.Verify.TypedIncClaimWitness
import Percolator.Verify.AbstractIncSafetyWitness
import Percolator.Verify.TypedInsDelayedExitAuthExec
import Percolator.Verify.AbstractPoolDelayedExitGenesis
import Percolator.Verify.TypedBufDelayedExitWitness
import Percolator.Verify.AbstractInsDelayedExitWitness
import Percolator.Verify.AbstractInsResolvedExitWitness
import Percolator.Verify.AbstractLiqSameMktWitness
import Percolator.Verify.AbstractLiqSlotFeeBound
import Percolator.Verify.AbstractOp23CloseShortCor
import Percolator.Verify.TypedOp23LpGrowWitness
import Percolator.Verify.TypedOp23SettledCloseLongCor
import Percolator.Verify.TypedOp23SettledCloseShortCor
import Percolator.Verify.TypedOp23SettledWitness
import Percolator.Verify.AbstractOpenStepDelta
import Percolator.Verify.AbstractOpenStepIndexedDelta
import Percolator.Verify.AbstractOracleFieldFrameFinal
import Percolator.Verify.TypedResolveDebtWitness
import Percolator.Verify.TypedRewardOpenWitnessFull
import Percolator.Verify.AbstractVaultQueueLiveWitness
import Percolator.Verify.AbstractWindDownFlatWitness
import Percolator.Verify.AbstractWinnerFrontedWitness
import Percolator.Verify.AbstractWinnerFrontedMultiLegWitness
import Percolator.Verify.AbstractWinnerFrontedShortWitness
import Percolator.Verify.AbstractWinnerDeferredChain
import Percolator.Verify.AbstractWinnerDeferredWitness
import Percolator.Verify.AbstractWinnerMode4Chain
import Percolator.Verify.AbstractWinnerMode4Witness
import Percolator.Verify.AbstractWinnerPayoutWitness
import Percolator.Verify.AbstractWinnerPayoutGeneral
import Percolator.Verify.TypedResolveWinnerClaim
import Percolator.Verify.TypedResolveWinnerGenesisWitness
import Percolator.Verify.AbstractCoreProofDemo
import Percolator.Verify.AbstractCoreExecWitness
import Percolator.Verify.AbstractCorePoolDemo
import Percolator.Verify.AbstractCore14Demo
import Percolator.Verify.AbstractCoreMaintDemo
import Percolator.Verify.AbstractCoreTradeDemo
import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.AbstractCompLpDemo
import Percolator.Verify.AbstractComp6Demo
import Percolator.Verify.AbstractBufferShortfall
import Percolator.Verify.AbstractBufferShortfallCoexist
import Percolator.Verify.AbstractInsSlippageAndNoSat
import Percolator.Verify.AbstractLiveWinnerOpenSeq
import Percolator.Verify.AbstractResolveAndRewardWitnesses
import Percolator.Verify.AbstractInsAndVaultDelayedExit
import Percolator.Verify.AbstractLiveWinnerHaircut
import Percolator.Verify.AbstractInsPoolWitnesses
import Percolator.Verify.AbstractMode4BothImDispatch
import Percolator.Verify.AbstractWindDownReachablePlan
import Percolator.Verify.AbstractVaultWitnessPack
import Percolator.Verify.AbstractTradeLiqDispatch
import Percolator.Verify.TypedVaultLpPosPnlWitness
import Percolator.Verify.TypedVaultLpRequestWitness
import Percolator.Verify.AbstractVaultOpenDelayedFinal
import Percolator.Verify.AbstractGovToIncApplyWitness
import Percolator.Verify.AbstractGovUnlockCpiPre
import Percolator.Verify.AbstractGovUnlockCpiPost
import Percolator.Verify.AbstractGovUnlockStep
import Percolator.Verify.AbstractGovVaultOpsA
import Percolator.Verify.AbstractGovVaultOp3
import Percolator.Verify.AbstractGovVaultOp4
import Percolator.Verify.AbstractGovVaultOp6
import Percolator.Verify.AbstractGovVaultClose
import Percolator.Verify.AbstractGovVaultCloseB
import Percolator.Verify.AbstractGovSafetyTrace
import Percolator.Verify.AbstractGovPropAuthBase
import Percolator.Verify.AbstractGovPropAuthClose
import Percolator.Verify.AbstractGovPropAuthCloseB
import Percolator.Verify.AbstractGovPropAuthOp3
import Percolator.Verify.AbstractGovPropAuthOp4
import Percolator.Verify.AbstractGovPropAuthOp5
import Percolator.Verify.AbstractGovPropAuthOp10
import Percolator.Verify.AbstractGovPropAuthTrace
import Percolator.Verify.AbstractGovIncApplyTgt
import Percolator.Verify.AbstractGovIncApplyAuth
import Percolator.Verify.AbstractGovSafetyWitness
import Percolator.Verify.AbstractVaultLpWdFlatRun
import Percolator.Verify.AbstractSameSlotPool

/-!
# Typed Core proof hygiene

Run LeanSVM's pinned audit on the source theorems and the facade. The audit includes
private declarations and checks both statement hygiene and transitive kernel axioms.
The trailing dot on each prefix delimits the namespace.

`TypedKernelSpecs.lean` declares its theorems in `Percolator.Core.Kernels.Specs` and
`TypedKernelInvMkt.lean` in `Percolator.Core.Kernels.Specs.InvMkt`; all other proof modules
live under `Percolator.Verify.*`. Auditing `"Percolator.Core.Kernels.Specs."` and
`"Percolator.Verify."` dynamically covers every theorem across every imported module.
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

/-- Split the theorems under `Percolator.Verify.` into `k` bins of audit prefixes.
A theorem `Percolator.Verify.C.…` belongs to the group `Percolator.Verify.C.`; a theorem
directly under `Percolator.Verify.` is its own group. Every theorem matched by the single prefix
`Percolator.Verify.` therefore matches exactly one prefix of exactly one bin. Returns the bins and
the number of theorems the single prefix matches. -/
private def verifyBins (k : Nat) : MetaM (Array (List String) × Nat) := do
  let env := (← getEnv).setExporting false
  let mut counts : Std.HashMap String Nat := {}
  let mut total := 0
  for (name, info) in env.constants do
    if let .thmInfo _ := info then
      let userName := (privateToUserName? name).getD name
      if userName.toString.startsWith "Percolator.Verify." then
        total := total + 1
        let comps := userName.components
        let key := if comps.length > 3
          then String.intercalate "." ((comps.take 3).map toString) ++ "."
          else userName.toString
        counts := counts.insert key (counts.getD key 0 + 1)
  let groups := counts.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)
  let mut bins : Array (List String) := Array.replicate k []
  let mut load : Array Nat := Array.replicate k 0
  for (key, n) in groups do
    let mut best := 0
    for i in [1:k] do
      if load[i]! < load[best]! then best := i
    bins := bins.modify best (key :: ·)
    load := load.modify best (· + n)
  return (bins.filter (!·.isEmpty), total)

/-- Run one bin's audit on its own thread; capture the audit's `[… PASSED]` lines. -/
private def auditBin (prefixes : List String) (cctx : Core.Context) (cst : Core.State) :
    BaseIO (Task (Except IO.Error String)) :=
  IO.asTask (prio := .dedicated) do
    let (out, _) ← IO.FS.withIsolatedStreams (isolateStderr := false) do
      (LeanSVM.Verify.Hygiene.auditNamespaces prefixes).toIO cctx cst
    return out

/-- Audit `Percolator.Verify.` in `k` parallel shards. The pinned audit is run unchanged on a
partition of the same theorem set; the shard counts are summed and must equal the single-prefix
count, then the one summary line the sequential audit prints is printed. If any shard fails, the
sequential audit is re-run so the failure report is the unchanged one. -/
private def auditVerifyParallel (k : Nat) : MetaM Unit := do
  let (bins, total) ← verifyBins k
  if total == 0 then
    throwError "Statement hygiene audit: 0 theorems matched prefix `Percolator.Verify.`"
  let cctx ← readThe Core.Context
  let cst ← getThe Core.State
  let tasks ← bins.mapM fun ps => auditBin ps cctx cst
  let mut checked := 0
  let mut failures : Array String := #[]
  for t in tasks do
    match ← IO.wait t with
    | .ok out =>
      for line in out.splitOn "\n" do
        if line.startsWith "[Hygiene & Axiom Audit PASSED] " then
          checked := checked + ((line.splitOn " theorems under").head!.splitOn " ").getLast!.toNat!
    | .error e => failures := failures.push (toString e)
  unless failures.isEmpty do
    -- A shard stops at its first failing prefix. Re-run the sequential audit so the build log
    -- carries the complete, unchanged report; fall back to the shard errors if it somehow passes.
    LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify."
    throwError (String.intercalate "\n" failures.toList)
  if checked != total then
    throwError s!"parallel hygiene audit covered {checked} of {total} theorems under `Percolator.Verify.`"
  IO.println (s!"[Hygiene & Axiom Audit PASSED] {total} theorems under `Percolator.Verify.`: " ++
    "0 unconstrained existentials, strictly [propext, Classical.choice, Quot.sound].")

-- Log each failed audit as a build error and continue so all namespaces are checked.
#eval show CommandElabM Unit from liftTermElabM do
  let shards := ((← IO.getEnv "PERCOLATOR_HYGIENE_SHARDS").bind String.toNat?).getD 8
  for nsPrefix in [
    "Percolator.Core.Kernels.Specs.",
    "Percolator.Verify."
  ] do
    try
      if nsPrefix == "Percolator.Verify." && shards > 1 then
        auditVerifyParallel shards
      else
        LeanSVM.Verify.Hygiene.auditNamespace nsPrefix
    catch ex =>
      let report ← ex.toMessageData.toString
      let located ← locateFindings nsPrefix report
      logError m!"{nsPrefix}\n{located}"

end Percolator.Verify.TypedHygieneCheck
