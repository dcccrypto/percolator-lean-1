import Percolator.Reward.Proofs.Claim
import Percolator.Reward.Proofs.Bid
import Percolator.Reward.Proofs.Settle
import Percolator.Reward.Proofs.Witness

/-!
# Percolator.Reward.Proofs.Reward

`audit_complete`: every promise in `Percolator.Reward.Audit.AllPromises`, each with its witness.
-/
namespace Percolator.Reward.Proofs

theorem audit_complete : Percolator.Reward.Audit.AllPromises :=
  ⟨claimQuoteOwnerOnly_proved, claimQuoteOwnerOnlyNV_proved,
    claimQuoteRejectsUnauthorized_proved, claimQuoteRejectsUnauthorizedNV_proved,
    submitBidOpenEpochOnly_proved, submitBidOpenEpochOnlyNV_proved,
    settleEpochAfterEndOnly_proved, settleEpochAfterEndOnlyNV_proved,
    submitBidRejectsUnsignedOrClosed_proved, submitBidRejectsUnsignedOrClosedNV_proved,
    settleEpochRejectsEarly_proved, settleEpochRejectsEarlyNV_proved⟩

end Percolator.Reward.Proofs
