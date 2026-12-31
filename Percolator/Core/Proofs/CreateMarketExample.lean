import LeanSVM.Verify.CpiInvokeAuto
import Percolator.Core.Abi.Fixtures
import Percolator.Core.Proofs.CreateMarketSane

/-! A market that can be created, and the limits of its rules from both sides. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CreateMarket
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Abi
open Percolator.Core.Audit.CreateMarket Percolator.Core.Impl.CreateMarket

def exampleTerms : Terms where
  imBps := 1000
  mmBps := 500
  liqFeeBps := 50
  tradeFeeBps := 5
  maxMoveBps := 80
  maxOi := 1_000_000
  maxStaleness := MAX_STALENESS
  minMm := 1
  fundingCfg := 0
  maxFrontBps := 5000
  rewardRecipient := abiWOwnerKey
  crossMarginBufferAuth := abiWOwnerKey
  bankruptcyBufferAuth := Pubkey.zero
  rentTo := abiWOwnerKey
  minBankruptcyBufferBps := 100

def dataOf (t : Terms) : ByteArray :=
  ⟨⟨IxOp.createMarket :: [t.imBps, t.mmBps, t.liqFeeBps, t.tradeFeeBps, t.maxMoveBps, t.maxOi, t.maxStaleness,
    t.minMm, t.fundingCfg, t.maxFrontBps].flatMap u64ToLeBytes ++
    [t.rewardRecipient, t.crossMarginBufferAuth, t.bankruptcyBufferAuth,
        t.rentTo].flatMap pubkeyToBytes ++ u64ToLeBytes t.minBankruptcyBufferBps⟩⟩

/-- The dex gives the number 7. -/
def exampleDex : ChainAcct :=
  ⟨abiDexKey, abiVaultPid, 1, ⟨⟨[0x50, 0x44, 0x45, 0x58, 255, 6, 0, 0] ++ pubkeyToBytes abiWMintKey ++
    pubkeyToBytes abiVaultKey ++ u64ToLeBytes 7⟩⟩, false⟩

/-- An account that the creator made for the market. -/
def exampleMarket : ChainAcct := ⟨abiWMktKey, abiVaultPid, 1, ⟨⟨List.replicate Rec.Market.size.toNat 0⟩⟩, false⟩

/-- Somebody creates a market with these rules. -/
def exampleOf (t : Terms) : Call where
  c := WitnessAuto.mkChain 1 [exampleDex, exampleMarket, abiMintAcct]
  pid := abiVaultPid
  sg := [abiWMktKey]
  ix := dataOf t
  metas := [⟨abiDexKey, true⟩, ⟨abiWMktKey, true⟩, ⟨abiWMintKey, false⟩, ⟨abiWOwnerKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := ⟨by decide, by decide +kernel, by
    have size : (dataOf t).size = 217 := rfl
    rw [size]
    decide +kernel⟩
  opcode := ⟨by
    change 0 < 217
    decide, rfl⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

instance (t : Terms) : Decidable (Sound t) := by
  unfold Sound Audit.CoversFiveMoves
  infer_instance

theorem example_allowed : (exampleOf exampleTerms).Allowed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  case refine_2 =>
    unfold Attempt.Distinct
    decide +kernel
  case refine_4 => exact show metaIsWritable (exampleOf exampleTerms).metas abiDexKey = true by decide +kernel
  case refine_5 => exact show metaIsWritable (exampleOf exampleTerms).metas abiWMktKey = true by decide +kernel
  case refine_6 => exact List.mem_singleton.mpr rfl
  all_goals decide +kernel

/-- One slot more than the limit of `maxStaleness` is refused. -/
theorem too_long : ¬ (exampleOf { exampleTerms with maxStaleness := MAX_STALENESS + 1 }).ok := by
  rw [works]
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, rules⟩
  exact absurd rules (by decide +kernel)

/-- A maintenance margin of 461 is the least for steps of 0.8% and a fee of 0.5%; 460 is refused. -/
theorem least_margin : Sound { exampleTerms with mmBps := 461 } ∧
    ¬ Sound { exampleTerms with mmBps := 460 } := by
  decide +kernel

/-- There an initial margin of 584 is the least: 500, one step of 80, and 5% of that step. 583 is refused. -/
theorem least_initial : Sound { exampleTerms with imBps := 584 } ∧ ¬ Sound { exampleTerms with imBps := 583 } := by
  decide +kernel

theorem exists_ : Example := ⟨_, (works _).mpr example_allowed⟩

theorem promises : Promises := ⟨⟨works, exactlyFour⟩, exactlyAsAsked, marginCoversFiveMoves,
  nothingElseChanges, exists_⟩

end Percolator.Core.Proofs.CreateMarket
