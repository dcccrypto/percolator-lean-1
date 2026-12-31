import Percolator.Core.Proofs.WithdrawMoney
import Percolator.Core.Abi.Fixtures
import Percolator.Core.Proofs.WithdrawSane

/-! Two withdrawals that work, and all promises of `Audit/WithdrawCollateral.lean` together. -/
namespace Percolator.Core.Proofs.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Abi
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Withdraw

/-- The dex: its vault has bump 255, and the token has 6 decimals. -/
def exampleDex : ChainAcct :=
  ⟨abiDexKey, abiVaultPid, 1, ⟨⟨[0x50, 0x44, 0x45, 0x58, 255, 6, 0, 0] ++ pubkeyToBytes abiWMintKey ++
    pubkeyToBytes abiVaultKey ++ List.replicate 8 0⟩⟩, false⟩

/-- 300,000 of free money. If `isOpen`, also one long position of one contract, with 280,000 locked for it. -/
def examplePortfolio (isOpen : Bool) : ChainAcct :=
  ⟨abiWPflKey, abiVaultPid, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F, 0, 0, 0, 0] ++ pubkeyToBytes abiDexKey ++
    pubkeyToBytes abiWOwnerKey ++ List.replicate 32 0 ++ u64ToLeBytes 300_000 ++
    (if isOpen then
      u64ToLeBytes 280_000 ++ u64ToLeBytes 280_000 ++ u64ToLeBytes 500_000 ++
      -- the position: its place is taken, long, its market
      [1, SIDE_LONG] ++ List.replicate 14 0 ++ pubkeyToBytes abiWMktKey ++
      -- units, value index, unpaid gain, both margins, lock
      u64ToLeBytes 1_000_000 ++ u64ToLeBytes 1_000_000 ++ u64ToLeBytes 0 ++ u64ToLeBytes 280_000 ++
      u64ToLeBytes 500_000 ++ u64ToLeBytes 280_000 ++ List.replicate 672 0
    else List.replicate 792 0)⟩⟩, false⟩

/-- An active market with one contract on each side, at a price of $1, 50% initial and 28% maintenance margin. -/
def exampleMarket : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, STATUS_ACTIVE] ++ List.replicate 11 0 ++
    pubkeyToBytes abiDexKey ++ List.replicate 160 0 ++ u64ToLeBytes 5000 ++ u64ToLeBytes 2800 ++
    List.replicate 40 0 ++ u64ToLeBytes 100 ++ List.replicate 8 0 ++
    -- the price, its slot, the premium average, and the value index of both sides
    u64ToLeBytes 1_000_000 ++ u64ToLeBytes 1 ++ u64ToLeBytes PREM_ZERO ++ u64ToLeBytes 1_000_000 ++
    u64ToLeBytes 1_000_000 ++
    -- contracts and units, long and short, and two positions
    u64ToLeBytes 1_000_000 ++ u64ToLeBytes 1_000_000 ++ u64ToLeBytes 1_000_000 ++ u64ToLeBytes 1_000_000 ++
    u64ToLeBytes 2 ++ List.replicate 80 0 ++
    -- the slot of the premium, and no funding owed
    u64ToLeBytes 0 ++ u64ToLeBytes PREM_ZERO ++ List.replicate 16 0⟩⟩, false⟩

/-- 300,000 of free money, alone or with an open position. -/
def exampleChain (isOpen : Bool) : Chain :=
  WitnessAuto.mkChain 1 ([exampleDex, examplePortfolio isOpen, openVaultAcct, openDestAcct, abiMintAcct] ++
    if isOpen then [exampleMarket] else [])

/-- The owner takes out 40,000. -/
def example_ (isOpen : Bool) : Call where
  c := exampleChain isOpen
  pid := abiVaultPid
  sg := [abiWOwnerKey]
  ix := ⟨⟨IxOp.withdrawCollateral :: u64ToLeBytes 40_000⟩⟩
  metas := [⟨abiDexKey, false⟩, ⟨abiWPflKey, true⟩, ⟨abiWOwnerKey, false⟩, ⟨abiWDestKey, true⟩, ⟨abiWMintKey, false⟩,
    ⟨abiVaultKey, true⟩, ⟨splTokenProgId, false⟩] ++ if isOpen then [⟨abiWMktKey, false⟩] else []
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by
    cases isOpen
    all_goals decide
  fits := by
    cases isOpen
    all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem example_tokens (isOpen : Bool) : (example_ isOpen).TokensReady := by
  refine ⟨?_, ?_, ?_⟩
  · cases isOpen
    all_goals
      constructor
      all_goals decide +kernel
  · cases isOpen
    all_goals exact show ed25519IsOffCurve abiVaultKey = true by decide +kernel
  · cases isOpen
    all_goals decide +kernel

theorem example_funded (isOpen : Bool) :
    FundedTransfer (example_ isOpen).vault.old (example_ isOpen).dest.old (example_ isOpen).amount := by
  unfold FundedTransfer
  cases isOpen
  all_goals decide +kernel

theorem example_writable (isOpen : Bool) : ∀ k ∈ [abiWPflKey, abiWDestKey, abiVaultKey],
    metaIsWritable (example_ isOpen).metas k = true := by
  cases isOpen
  all_goals decide +kernel

theorem example_basic (isOpen : Bool) : (example_ isOpen).Basic := by
  have w := example_writable isOpen
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, List.mem_singleton.mpr ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  case refine_3 =>
    cases isOpen
    all_goals exact w _ (.head _)
  case refine_4 =>
    cases isOpen
    all_goals exact w _ (.tail _ (.head _))
  case refine_5 =>
    cases isOpen
    all_goals exact w _ (.tail _ (.tail _ (.head _)))
  all_goals
    cases isOpen
    all_goals decide +kernel

theorem example_flat : (example_ false).positions = [] := by decide +kernel

theorem example_allowed : (example_ true).Allowed := by
  refine ⟨example_basic true, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · unfold Settled
    decide +kernel
  · unfold Priced Young
    decide +kernel
  · have only : ∀ l ∈ (example_ true).positions, l.market = abiWMktKey ∧ l.cachedMm ≤ l.lockedMm ∧
        ValueFits l (marketAt (example_ true).c l.market) := by
      unfold ValueFits
      decide +kernel
    intro l hl
    obtain ⟨is, full, fits⟩ := only l hl
    refine ⟨?_, full, fits⟩
    rw [is]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, (example_ true).metas.take 7, ⟨abiWMktKey, false⟩, [], rfl, ?_, rfl, ?_⟩
    all_goals decide +kernel

theorem examples : Examples :=
  ⟨⟨example_ false, example_basic false, example_tokens false, example_funded false, example_flat, by decide +kernel,
      worksWithoutPositions _ (example_basic false) (example_tokens false) example_flat (by decide +kernel)⟩,
    ⟨example_ true, example_allowed, example_tokens true, example_funded true, by decide +kernel, by decide +kernel,
      works _ example_allowed (example_tokens true)⟩⟩

end Percolator.Core.Proofs.Withdraw
