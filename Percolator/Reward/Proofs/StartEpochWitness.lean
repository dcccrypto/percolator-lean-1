import LeanSVM.Verify.WitnessAuto
import Percolator.Reward.Proofs.StartEpochWorks

/-!
# Percolator.Reward.Proofs.StartEpochWitness

Op 1 `StartEpoch`: an epoch is opened from the rollover of a market that is gone.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Reward Percolator.Reward.Records Percolator.Reward.Audit.StartEpoch

abbrev wPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev wConfig : Pubkey := ⟨10, 11, 12, 13⟩
/-- A key on the curve: the new record signs. -/
abbrev wEpoch : Pubkey := ⟨22, 21, 22, 23⟩
abbrev wDex : Pubkey := ⟨30, 31, 32, 33⟩
abbrev wMarket : Pubkey := ⟨40, 41, 42, 43⟩
/-- The reward authority of `wConfig`: the address of `["rewm", wConfig]` at bump 253, the first off the curve. -/
abbrev wAuthority : Pubkey :=
  ⟨10653506233550282813, 9284902548692422460, 9200712524847378019, 12734492362015448453⟩
abbrev wQuoteMint : Pubkey := ⟨60, 61, 62, 63⟩
abbrev wDexVault : Pubkey := ⟨70, 71, 72, 73⟩
abbrev wQuoteVault : Pubkey := ⟨80, 81, 82, 83⟩
abbrev wCore : Pubkey := ⟨90, 91, 92, 93⟩

/-- A reward with no epoch running and 500 rolled over: 100 slots, batches from 1, one token per quote. -/
def configData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [253, 0, 6, 6] ++ pubkeyToBytes wCore ++ pubkeyToBytes wDex ++
    pubkeyToBytes wMarket ++ pubkeyToBytes wQuoteMint ++ pubkeyToBytes wQuoteVault ++ List.replicate 128 0 ++
    u64ToLeBytes 100 ++ u64ToLeBytes 1 ++ u64ToLeBytes 1000000 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++
    u64ToLeBytes 500 ++ List.replicate 16 0 ++ u64ToLeBytes 1⟩⟩

def vaultData : ByteArray :=
  ⟨⟨pubkeyToBytes wQuoteMint ++ pubkeyToBytes wAuthority ++ u64ToLeBytes 500 ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0⟩⟩

/-- The market account is gone: the system owns it again. -/
def chain : Chain :=
  WitnessAuto.mkChain 60
    [⟨wConfig, wPid, 1000, configData, false⟩, ⟨wEpoch, wPid, 1000, ⟨⟨List.replicate 96 0⟩⟩, false⟩,
     ⟨wDex, wCore, 1000, ByteArray.empty, false⟩, ⟨wMarket, Pubkey.zero, 0, ByteArray.empty, false⟩,
     ⟨wAuthority, Pubkey.zero, 0, ByteArray.empty, false⟩, ⟨wQuoteMint, splTokenProgId, 1000, ByteArray.empty, false⟩,
     ⟨wDexVault, splTokenProgId, 1000, ByteArray.empty, false⟩,
     ⟨wQuoteVault, splTokenProgId, 1000, vaultData, false⟩]

def metas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨wEpoch, true⟩, ⟨wDex, true⟩, ⟨wMarket, true⟩, ⟨wAuthority, false⟩, ⟨wQuoteMint, false⟩,
    ⟨wDexVault, true⟩, ⟨wQuoteVault, true⟩, ⟨splTokenProgId, false⟩, ⟨wCore, false⟩]

def startIx : ByteArray := ⟨⟨[1]⟩⟩

theorem fits : AgaveTxBounds chain metas [wEpoch] startIx := by
  unfold AgaveTxBounds
  decide +kernel

def attempt : Call :=
  { c := chain, pid := wPid, sg := [wEpoch], ix := startIx, metas := metas, cpi := defaultCpiHandler, linked := []
    returns := fun _ _ => none, enough := by decide +kernel, fits, opcode := by decide +kernel
    policy := defaultCpiHandler_satisfies_cpiPolicyNested wPid, unlinked := unlinked_nil }

/-- The epoch opens, with all of the rollover, no call, and the first epoch number. -/
theorem opens : attempt.ok ∧ attempt.claim = 0 ∧ attempt.over ∧ attempt.pot = 500 ∧ attempt.virtBids = 500 := by
  have hRest : attempt.claim = 0 ∧ attempt.over ∧ attempt.pot = 500 ∧ attempt.virtBids = 500 := by
    decide +kernel
  refine ⟨works attempt ?_ (fun h => absurd hRest.1 h) (fun h => absurd hRest.1 h), hRest⟩
  exact ⟨by decide, by change (metas.map TxAccMeta.key).Nodup; decide,
    ⟨by change metaIsWritable metas wConfig = true; decide,
     by change metaIsWritable metas wEpoch = true; decide,
     by change metaIsWritable metas wQuoteVault = true; decide⟩,
    by change wEpoch ∈ [wEpoch]; decide,
    ⟨⟨by decide, by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, Or.inl (by decide +kernel), by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩⟩

end Percolator.Reward.Proofs.StartEpoch
