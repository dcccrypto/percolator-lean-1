import LeanSVM.Verify.Hygiene
import Percolator.Governance.Audit.Governance
import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.Example
import Percolator.Governance.Proofs.ExampleVeto
import Percolator.Governance.Proofs.HistoryVault

/-!
# Proof of `Audit/Governance.lean`
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.Governance.Abi Percolator.Governance.Audit
open Percolator.Governance.Proofs.Example

def unlockCall : UnlockCoins := call 2 8 unlockPassChain unlockMs [abiOwnerKey] (unlockVoteIx 200) (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def vetoCall : Veto := call 9 4 vetoPassChain vetoMs [] vetoProposalIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def closeEscrowCall : CloseEscrow := call 6 2 (emptyEscrowChain 0 100) closeEscrowMs [abiOwnerKey] closeVoteEscrowIx
  (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def closeRecordCall : CloseRecord := call 7 3 (recordChain (openProposal 1) 100) closeVoteMs [abiOwnerKey]
  closeVoteRecordIx (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def closeProposalCall : CloseProposal := call 8 3 (endedProposalChain 0 1 150) closePropMs [] closeProposalIx
  (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem unlock_ok : unlockCall.ok := by
  refine Lock.unlock_works _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_
  rotate_right
  · constructor
    all_goals decide +kernel
  all_goals reads!

theorem veto_ok : vetoCall.ok := by
  refine (Decide.veto_whoCan _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals reads!

theorem closeEscrow_ok : closeEscrowCall.ok := by
  refine (Close.escrow_whoCan _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals reads!

theorem closeRecord_ok : closeRecordCall.ok := by
  refine (Vote.record_whoCan _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals reads!

theorem closeProposal_ok : closeProposalCall.ok := by
  refine (Close.proposal_whoCan _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals reads!

theorem lockPromisesNV : LockPromisesNV := ⟨⟨lockCall, lock_ok⟩, unlockCall, unlock_ok⟩

theorem decidePromisesNV : DecidePromisesNV := ⟨⟨passCall, pass_ok⟩, vetoCall, veto_ok⟩

theorem votePromisesNV : VotePromisesNV := ⟨⟨voteCall, vote_ok⟩, closeRecordCall, closeRecord_ok⟩

theorem closePromisesNV : ClosePromisesNV :=
  ⟨⟨closeEscrowCall, closeEscrow_ok⟩, closeProposalCall, closeProposal_ok⟩

theorem audit_complete : AllPromises := by
  unfold AllPromises
  exact ⟨⟨OpenRealm.whoCan, OpenRealm.effect⟩, openRealmPromisesNV,
    ⟨Lock.lock_effect, Lock.lock_works, Lock.unlock_effect, Lock.unlock_works⟩, lockPromisesNV,
    ⟨Propose.whoCan, Propose.effect⟩, proposePromisesNV,
    ⟨Vote.vote_onlyIf, Vote.vote_works, Vote.vote_effect, Vote.record_whoCan, Vote.record_effect⟩, votePromisesNV,
    ⟨Decide.finalize_whoCan, Decide.finalize_effect, Decide.veto_whoCan, Decide.veto_effect,
      Decide.veto_largerShare⟩, decidePromisesNV,
    ⟨Close.escrow_whoCan, Close.escrow_effect, Close.proposal_whoCan, Close.proposal_effect⟩, closePromisesNV,
    History.historyPromises, historyPromisesNV⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Audit." (allowEmpty := true)
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."
#print axioms audit_complete

end Percolator.Governance.Proofs
