import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Abi.Fixtures

/-! # A payout from each pot, all of the reward, and the same calls without the signature -/
set_option autoImplicit false

namespace Percolator.Core.Audit.PotPayout
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open Percolator Percolator.Core Percolator.Core.Abi Percolator.Core.Audit Percolator.Core.Impl.PotPayout

/-- A market with 500,000 in each pot; the same key holds all three. -/
def exampleMarket : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50] ++ List.replicate 12 0 ++ pubkeyToBytes abiDexKey ++
    List.replicate 32 0 ++ pubkeyToBytes abiWOwnerKey ++ pubkeyToBytes abiWOwnerKey ++ pubkeyToBytes abiWOwnerKey ++
    List.replicate 192 0 ++ u64ToLeBytes 500_000 ++ List.replicate 16 0 ++ u64ToLeBytes 500_000 ++
    u64ToLeBytes 500_000 ++ List.replicate 32 0 ++
    u64ToLeBytes 0 ++ u64ToLeBytes PREM_ZERO ++ List.replicate 16 0⟩⟩, false⟩

/-- A dex in the form without sums. -/
def exampleDex : ChainAcct :=
  ⟨abiDexKey, abiVaultPid, 1, ⟨⟨[0x50, 0x44, 0x45, 0x58, 255, 6, 0, 0] ++ pubkeyToBytes abiWMintKey ++
    pubkeyToBytes abiVaultKey ++ List.replicate 8 0⟩⟩, false⟩

def exampleAccounts : List ChainAcct := [exampleDex, exampleMarket, openVaultAcct, openDestAcct, abiMintAcct]

def exampleMetas : List TxAccMeta :=
  [⟨abiDexKey, false⟩, ⟨abiWMktKey, true⟩, ⟨abiWOwnerKey, false⟩, ⟨abiWDestKey, true⟩, ⟨abiWMintKey, false⟩,
    ⟨abiVaultKey, true⟩, ⟨splTokenProgId, false⟩]

/-- What the examples ask for: 40,000 from any pot, or 0, which means all, from the reward pot. -/
inductive Asks : Pot → UInt64 → Prop where
  | part (pot : Pot) : Asks pot 40_000
  | all : Asks .reward 0

/-- The key holder asks for `asked`. -/
def example_ (pot : Pot) (asked : UInt64) (asks : Asks pot asked) (signed : Bool) : Call pot where
  c := WitnessAuto.mkChain 1 exampleAccounts
  pid := abiVaultPid
  sg := if signed then [abiWOwnerKey] else []
  ix := amountIx pot.op asked
  metas := exampleMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 7
  fits := by
    cases signed
    all_goals
      rcases asks with ⟨_ | _ | _⟩ | _
      all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by rcases asks with ⟨_ | _ | _⟩ | _ <;> decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem example_allowed {pot : Pot} {asked : UInt64} (asks : Asks pot asked) :
    (example_ pot asked asks true).Allowed := by
  rcases asks with ⟨_ | _ | _⟩ | _
  all_goals
    unfold Call.Allowed Attempt.Distinct IsRecord Countable
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    all_goals
      first
        | decide +kernel
        | exact List.mem_singleton_self _
        | (intro h; cases h; done)
        | (intro _; refine ⟨?_, ?_⟩ <;> decide +kernel)
        | (change metaIsWritable _ _ = true
           decide +kernel)

theorem example_ready {pot : Pot} {asked : UInt64} (asks : Asks pot asked) :
    (example_ pot asked asks true).TokensReady := by
  rcases asks with ⟨_ | _ | _⟩ | _
  all_goals
    refine ⟨?_, show ed25519IsOffCurve abiVaultKey = true by decide +kernel, by decide +kernel⟩
    constructor
    all_goals decide +kernel

theorem example_setup {pot : Pot} {asked : UInt64} (asks : Asks pot asked) :
    LocalTxSetup (example_ pot asked asks true).c (example_ pot asked asks true).metas
    (example_ pot asked asks true).sg (example_ pot asked asks true).ix (example_ pot asked asks true).pid := by
  rcases asks with ⟨_ | _ | _⟩ | _
  all_goals exact ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem shown {pot : Pot} {asked : UInt64} (asks : Asks pot asked) :
    Shown (example_ pot asked asks true) (example_ pot asked asks false) := by
  have ok := works pot _ (example_allowed asks) (example_ready asks) (example_setup asks)
  refine ⟨example_allowed asks, example_ready asks, ?_, by cases pot <;> rfl, ok, rfl, rfl, rfl, rfl, rfl,
    fun h => ?_⟩
  · rcases asks with ⟨_ | _ | _⟩ | _
    all_goals
      unfold FundedTransfer
      decide +kernel
  · have allowed := allowedOfOk pot _ h
    exact absurd allowed.2.2.2.2.2.2.2.2.2.2.1 List.not_mem_nil

theorem promisesNV : PromisesNV :=
  ⟨fun pot => ⟨_, _, shown (.part pot), by cases pot <;> decide +kernel⟩, _, _, shown .all, by decide +kernel⟩

end Percolator.Core.Audit.PotPayout
