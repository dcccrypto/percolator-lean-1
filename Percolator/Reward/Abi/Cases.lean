import Percolator.Reward.Abi.Fixtures

/-!
# Percolator.Reward.Abi.Cases

`#guard` cases: the deployed `Percolator.RewardModule.dispatch` on concrete transactions
(default SPL token model).
-/
namespace Percolator.Reward.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.RewardModule Percolator.Reward.Audit

-- ClaimQuote (Op 4)
#guard rewardOk (claimChain) rwPid claimMetas [bidderKey] claimIx defaultCpiHandler
#guard !rewardOk (claimChain) rwPid claimMetas [] claimIx defaultCpiHandler
#guard !rewardOk (claimChain otherKey) rwPid claimMetas [bidderKey] claimIx defaultCpiHandler
-- SettleEpoch (Op 3): at the end slot it settles, one slot earlier it does not
#guard rewardOk (settleChain 100) rwPid settleMetas [] settleIx defaultCpiHandler
#guard !rewardOk (settleChain 99) rwPid settleMetas [] settleIx defaultCpiHandler
-- SubmitBid (Op 2): before the end slot it is accepted, at the end slot it is not
#guard rewardOk (bidChain 200) rwPid bidMetas [bidderKey, recKey] (bidIx 100) defaultCpiHandler
#guard !rewardOk (bidChain 300) rwPid bidMetas [bidderKey, recKey] (bidIx 100) defaultCpiHandler
#guard !rewardOk (bidChain 200) rwPid bidMetas [recKey] (bidIx 100) defaultCpiHandler

end Percolator.Reward.Abi
