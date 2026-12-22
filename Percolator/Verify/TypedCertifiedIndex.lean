import Percolator.Verify.TypedCertifiedCore
import Percolator.Verify.TypedCertifiedPercolatorVault
import Percolator.Verify.TypedCertifiedInsuranceModule
import Percolator.Verify.TypedCertifiedRewardModule
import Percolator.Verify.TypedCertifiedGovernanceModule
import Percolator.Verify.TypedCertifiedIncentivesModule
import Percolator.Verify.TypedCertifiedOracleAdapter
import Percolator.Verify.TypedCertifiedOracleAmmMatcher
import Percolator.Verify.TypedCertifiedEwmaOracle
import Percolator.Verify.TypedCertifiedMatcher
import Percolator.Verify.TypedCertifiedLimitMatcher
import Percolator.Verify.TypedCertifiedEvilMatcher

/-!
Reproducible certified-artifact index across all 12 `TypedCertified*` leaves (Issue #169, M2).
Collects the pinned `(entry, expectedSize, expectedDigest, abiMode, elfFile)` metadata for
the 11 production ELF targets and `EvilMatcher`, and proves structural uniqueness and leaf
constant parity inside the Lean kernel.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedIndex

/-- Runtime admissibility ABI mode used by a certified ELF leaf. -/
inductive CertifiedAbiMode
  | cursorScratch
  | directAbi
  deriving DecidableEq, Repr

/-- Enumeration of all 12 certified ELF composition targets. -/
inductive CertifiedTarget
  | core
  | percolatorVault
  | insuranceModule
  | rewardModule
  | governanceModule
  | incentivesModule
  | oracleAdapter
  | oracleAmmMatcher
  | ewmaOracle
  | matcher
  | limitMatcher
  | evilMatcher
  deriving DecidableEq, Repr

/-- Ordered list of all 12 certified ELF targets. -/
def CertifiedTarget.all : List CertifiedTarget :=
  [.core, .percolatorVault, .insuranceModule, .rewardModule, .governanceModule, .incentivesModule,
    .oracleAdapter, .oracleAmmMatcher, .ewmaOracle, .matcher, .limitMatcher, .evilMatcher]

/-- Fully-qualified Lean entrypoint declaration name for each certified target. -/
def CertifiedTarget.entry : CertifiedTarget → String
  | .core => "Percolator.Core.entrypoint"
  | .percolatorVault => "Percolator.PercolatorVault.entrypoint"
  | .insuranceModule => "Percolator.InsuranceModule.entrypoint"
  | .rewardModule => "Percolator.RewardModule.entrypoint"
  | .governanceModule => "Percolator.GovernanceModule.entrypoint"
  | .incentivesModule => "Percolator.IncentivesModule.entrypoint"
  | .oracleAdapter => "Percolator.OracleAdapter.entrypoint"
  | .oracleAmmMatcher => "Percolator.OracleAmmMatcher.entrypoint"
  | .ewmaOracle => "Percolator.EwmaOracle.entrypoint"
  | .matcher => "Percolator.Matcher.entrypoint"
  | .limitMatcher => "Percolator.LimitMatcher.entrypoint"
  | .evilMatcher => "Percolator.EvilMatcher.entrypoint"

/-- Pinned ELF byte size (`expectedElfSize`) for each certified target. -/
def CertifiedTarget.expectedSize : CertifiedTarget → Nat
  | .core => 133304
  | .percolatorVault => 74128
  | .insuranceModule => 29184
  | .rewardModule => 37896
  | .governanceModule => 27840
  | .incentivesModule => 38760
  | .oracleAdapter => 25032
  | .oracleAmmMatcher => 35688
  | .ewmaOracle => 27360
  | .matcher => 12096
  | .limitMatcher => 22320
  | .evilMatcher => 1776

/-- Pinned lowercase FIPS 180-4 SHA-256 hex digest (`expectedSha256Hex`) for each target. -/
def CertifiedTarget.expectedDigest : CertifiedTarget → String
  | .core => "836a06295b7e594bc42a698042225678756dc589ea35fac0eedfe640f551f4b4"
  | .percolatorVault => "18894f03d2378f4bfee31ac354d5fd18aa41497c48c3363a6866d0d1fb94334a"
  | .insuranceModule => "25d400b18368aaf509f124fd218b5bb421ac19b370efacaa0e9255ed780627c5"
  | .rewardModule => "9b7524afa2109befa7b70498023dff5744762b36bd63cd69d1475d9af08f4c8a"
  | .governanceModule => "134481025f37937cacb2a05371addc1204cbbf719206834b74a52a7fbe82e667"
  | .incentivesModule => "477182ff5fbb1841283dc8f9ecd0dd4845242af07f9f540667a20c65adb70561"
  | .oracleAdapter => "de4f3ee09a929fd57ae4181b1d57826694dd56b7b185d367f42ca1164956970d"
  | .oracleAmmMatcher => "0778a6a7720023d9ee0dafdce98eb563f93c1e87178a86da812c8b22f79a7628"
  | .ewmaOracle => "d6247893d2476e67401984ea513e724fca808c72ebed0cd45e5268b34bc99252"
  | .matcher => "1276ed50d540fe9787d531bd7796716fb91d4c0e344687519c11f518512e5d32"
  | .limitMatcher => "c0b6871499a24281c2b66a9cb895ad0175f88b36e6bc1b2e0e23fd9e27dd585d"
  | .evilMatcher => "eb1d09e5c2952fee6efdcf7cb5dfe5c937464148d4311fa5566f36c38469d3c1"

/-- Certified runtime admissibility ABI mode for each target. -/
def CertifiedTarget.abiMode : CertifiedTarget → CertifiedAbiMode
  | .evilMatcher => .directAbi
  | _ => .cursorScratch

/-- Compiled sBPF ELF filename emitted by `scripts/build-and-test.sh` for each target. -/
def CertifiedTarget.elfFile : CertifiedTarget → String
  | .core => "percolator.so"
  | .percolatorVault => "percolator_vault.so"
  | .insuranceModule => "insurance_module.so"
  | .rewardModule => "reward_module.so"
  | .governanceModule => "governance_module.so"
  | .incentivesModule => "incentives_module.so"
  | .oracleAdapter => "oracle_adapter.so"
  | .oracleAmmMatcher => "oracle_amm_matcher.so"
  | .ewmaOracle => "ewma_oracle.so"
  | .matcher => "matcher.so"
  | .limitMatcher => "limit_matcher.so"
  | .evilMatcher => "evil_matcher.so"

/-- Exact count of certified ELF targets in `CertifiedTarget.all`. -/
theorem certifiedTarget_count : CertifiedTarget.all.length = 12 := rfl

/-- `CertifiedTarget.all` covers every constructor of `CertifiedTarget`. -/
theorem certifiedTarget_all_complete (t : CertifiedTarget) : t ∈ CertifiedTarget.all := by
  cases t
  all_goals decide

/-- All 12 certified targets appear at most once in `CertifiedTarget.all`. -/
theorem certifiedTarget_all_nodup : CertifiedTarget.all.Nodup := by
  decide

/-- All 12 certified target digests are pairwise distinct. -/
theorem certifiedTarget_digests_nodup :
    (CertifiedTarget.all.map CertifiedTarget.expectedDigest).Nodup := by
  decide

/-- All 12 certified entrypoint symbols are pairwise distinct. -/
theorem certifiedTarget_entries_nodup :
    (CertifiedTarget.all.map CertifiedTarget.entry).Nodup := by
  decide

/-- All 12 compiled ELF filenames are pairwise distinct. -/
theorem certifiedTarget_elfFiles_nodup :
    (CertifiedTarget.all.map CertifiedTarget.elfFile).Nodup := by
  decide

/-- Every certified target pins a nonzero ELF size and a 64-character SHA-256 hex digest. -/
theorem certifiedTarget_metadata_wellformed :
    ∀ t ∈ CertifiedTarget.all, 0 < t.expectedSize ∧ t.expectedDigest.length = 64 := by
  decide

/-- Every `expectedSize` in the index agrees definitionally with its `TypedCertified*` leaf. -/
theorem certifiedTarget_leaf_size_parity :
    CertifiedTarget.core.expectedSize = TypedCertifiedCore.expectedElfSize ∧
    CertifiedTarget.percolatorVault.expectedSize = TypedCertifiedPercolatorVault.expectedElfSize ∧
    CertifiedTarget.insuranceModule.expectedSize = TypedCertifiedInsuranceModule.expectedElfSize ∧
    CertifiedTarget.rewardModule.expectedSize = TypedCertifiedRewardModule.expectedElfSize ∧
    CertifiedTarget.governanceModule.expectedSize = TypedCertifiedGovernanceModule.expectedElfSize ∧
    CertifiedTarget.incentivesModule.expectedSize = TypedCertifiedIncentivesModule.expectedElfSize ∧
    CertifiedTarget.oracleAdapter.expectedSize = TypedCertifiedOracleAdapter.expectedElfSize ∧
    CertifiedTarget.oracleAmmMatcher.expectedSize = TypedCertifiedOracleAmmMatcher.expectedElfSize ∧
    CertifiedTarget.ewmaOracle.expectedSize = TypedCertifiedEwmaOracle.expectedElfSize ∧
    CertifiedTarget.matcher.expectedSize = TypedCertifiedMatcher.expectedElfSize ∧
    CertifiedTarget.limitMatcher.expectedSize = TypedCertifiedLimitMatcher.expectedElfSize ∧
    CertifiedTarget.evilMatcher.expectedSize = TypedCertifiedEvilMatcher.expectedElfSize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every `expectedDigest` in the index agrees definitionally with its `TypedCertified*` leaf. -/
theorem certifiedTarget_leaf_digest_parity :
    CertifiedTarget.core.expectedDigest = TypedCertifiedCore.expectedSha256Hex ∧
    CertifiedTarget.percolatorVault.expectedDigest = TypedCertifiedPercolatorVault.expectedSha256Hex ∧
    CertifiedTarget.insuranceModule.expectedDigest = TypedCertifiedInsuranceModule.expectedSha256Hex ∧
    CertifiedTarget.rewardModule.expectedDigest = TypedCertifiedRewardModule.expectedSha256Hex ∧
    CertifiedTarget.governanceModule.expectedDigest = TypedCertifiedGovernanceModule.expectedSha256Hex ∧
    CertifiedTarget.incentivesModule.expectedDigest = TypedCertifiedIncentivesModule.expectedSha256Hex ∧
    CertifiedTarget.oracleAdapter.expectedDigest = TypedCertifiedOracleAdapter.expectedSha256Hex ∧
    CertifiedTarget.oracleAmmMatcher.expectedDigest = TypedCertifiedOracleAmmMatcher.expectedSha256Hex ∧
    CertifiedTarget.ewmaOracle.expectedDigest = TypedCertifiedEwmaOracle.expectedSha256Hex ∧
    CertifiedTarget.matcher.expectedDigest = TypedCertifiedMatcher.expectedSha256Hex ∧
    CertifiedTarget.limitMatcher.expectedDigest = TypedCertifiedLimitMatcher.expectedSha256Hex ∧
    CertifiedTarget.evilMatcher.expectedDigest = TypedCertifiedEvilMatcher.expectedSha256Hex :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Verify.TypedCertifiedIndex
#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Verify.TypedCertifiedIndex."
