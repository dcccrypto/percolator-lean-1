import Percolator.Reward.Abi.Fixtures
import Percolator.Reward.Proofs.Common

/-!
# Percolator.Reward.Proofs.Witness

One concrete transaction per promise, run on the deployed dispatch and decided by the kernel:
a `ClaimQuote` by the receipt's bidder, the same claim unsigned (fails) and signed (succeeds),
a `SubmitBid` into the open epoch, and a `SettleEpoch` at its end slot.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

private theorem claimSetup (sg : List Pubkey) : LocalTxSetup (claimChain) claimMetas sg claimIx rwPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem settleSetup : LocalTxSetup (settleChain 100) settleMetas [] settleIx rwPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem bidSetup : LocalTxSetup (bidChain 200) bidMetas [bidderKey, recKey] (bidIx 100) rwPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem claimQuoteOwnerOnlyNV_proved : ClaimQuoteOwnerOnlyNV :=
  ⟨claimChain, rwPid, claimMetas, [bidderKey], claimIx, claimSetup _, by decide, by decide,
    by decide +kernel⟩

theorem claimQuoteRejectsUnauthorizedNV_proved : ClaimQuoteRejectsUnauthorizedNV :=
  ⟨claimChain, rwPid, ⟨cfgKey, true⟩, ⟨epochKey, true⟩, ⟨recKey, true⟩, ⟨bidderKey, true⟩, claimMetas.drop 4,
    claimIx, claimSetup _, claimSetup _, by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem submitBidOpenEpochOnlyNV_proved : SubmitBidOpenEpochOnlyNV :=
  ⟨bidChain 200, rwPid, bidMetas, [bidderKey, recKey], bidIx 100, bidSetup, by decide, by decide,
    by decide +kernel⟩

theorem settleEpochAfterEndOnlyNV_proved : SettleEpochAfterEndOnlyNV :=
  ⟨settleChain 100, rwPid, settleMetas, [], settleIx, settleSetup, by decide, by decide, by decide +kernel⟩

private theorem settleSetup99 : LocalTxSetup (settleChain 99) settleMetas [] settleIx rwPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem bidSetupUnsigned : LocalTxSetup (bidChain 200) bidMetas [recKey] (bidIx 100) rwPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem submitBidRejectsUnsignedOrClosedNV_proved : SubmitBidRejectsUnsignedOrClosedNV :=
  ⟨bidChain 200, rwPid, ⟨cfgKey, false⟩, ⟨epochKey, true⟩, ⟨recKey, true⟩, ⟨bidderKey, false⟩, bidMetas.drop 4,
    [recKey], bidIx 100, bidSetupUnsigned, bidSetup, by decide, by decide, by decide, by decide +kernel,
    by decide +kernel⟩

theorem settleEpochRejectsEarlyNV_proved : SettleEpochRejectsEarlyNV :=
  ⟨settleChain 99, rwPid, ⟨cfgKey, true⟩, ⟨epochKey, true⟩, settleMetas.drop 2, [], settleIx, settleSetup99,
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩, by decide, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Percolator.Reward.Proofs
