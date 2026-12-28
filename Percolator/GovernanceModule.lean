/-
  Percolator.GovernanceModule
  Standalone, reusable, coin-weighted `50% + 1` voting program with a non-custodial vote escrow
  (`governance_module.so`).

  Physical program-ID isolation: this program holds ZERO mint authority and ZERO treasury custody. Its only
  token CPI is SPL `TransferChecked` between a voter and the escrow vault (`LockVoteCoins`/`UnlockVoteCoins`).
  `CastVote` calls the System program to make the record of the vote. No other instruction makes a call. Consumers
  such as `IncentivesModule` read a finalized `GovProposal` account read-only and never call into this program.

  As compiled: each entry below checks the number of accounts and runs the handler of `Governance/Impl` that it names.
  `dispatch` picks the entry by the first byte (`governance_rows`, and `initRealmRow` to `voteRow`, in
  `Proofs/ChecksInsideGovernance.lean`).

  Instructions (first instruction byte):
    0 `InitGovRealm`      opens a realm: a `mint` without freeze authority, the single `escrowVault` that only this
                          program can move coins out of, and `votingPeriodSlots > 0`
    1 `LockVoteCoins`     voter-signed `TransferChecked` into the escrow vault, credits an owner-bound `VoteEscrow`
    2 `UnlockVoteCoins`   `escrow.owner`-signed exit once `nowSlot >= escrow.unlockSlot` (PDA-signed transfer out of
                          the pinned vault into any distinct initialized token account of the realm mint)
    3 `CreateProposal`    snapshots the live mint supply and opens a bounded voting window
    4 `CastVote`          one vote per `(proposal, voter)` while `nowSlot < votingEndSlot`: makes the `VoteRecord`,
                          whose rent the voter pays, and extends the coin lock
    5 `FinalizeProposal`  permissionless, through the bounded post-vote finalization window, needs a strict coin
                          majority
    6 `CloseVoteEscrow`   owner-signed close of an empty and unlocked escrow, its rent goes to the owner
    7 `CloseVoteRecord`   voter-signed close of a `VoteRecord` once nobody can vote any more, its rent goes to the
                          voter
    8 `CloseProposal`     permissionless close of a proposal that can no longer pass, or of a veto
    9 `VetoProposal`      permissionless instant veto with `50%+1` and `+ ε` over the original proposal

  Record uniqueness: a `VoteRecord` lives at the canonical program address derived from
  `["govr", proposal.key, voter.key]`, so a voter cannot present a second fresh record for the same proposal.
  Every voted coin stays locked until `votingEndSlot`, when `CastVote` is already closed, so coins cannot be
  withdrawn, moved to another wallet and voted again on the same proposal, and a one-slot loan cannot vote.

  Full-reserve escrow: every lock and unlock of a realm moves coins through the one token account pinned in
  `GovRealm.escrowVault`, whose mint has no freeze authority, so the sum of all `VoteEscrow.amount` of a realm is
  backed by a single vault that nobody can freeze.
-/
import LeanSVM.Verify.DispatchRows
import Percolator.Governance.Impl.Close
import Percolator.Governance.Impl.Decide
import Percolator.Governance.Impl.Lock
import Percolator.Governance.Impl.OpenRealm
import Percolator.Governance.Impl.Propose
import Percolator.Governance.Impl.Vote

namespace Percolator.GovernanceModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Verify
open LeanSVM.Verify.DslGenericEntry

/-! ### Handlers -/

/-- Op 0 (`InitGovRealm`), see `OpenRealm.handler`. -/
def handleInitGovRealm (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly OpenRealm.count
    (fun i => Handler.entryPda OpenRealm.vaultAuthority OpenRealm.handler GErr.aliased (input := i))
    Err.invalidArgument input)

/-- Op 1 (`LockVoteCoins`), see `lockHandler`. -/
def handleLockVoteCoins (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly LockCoins.count
    (fun i => Handler.entry lockHandler getClockSlot GErr.aliased (input := i)) Err.invalidArgument input)

/-- Op 2 (`UnlockVoteCoins`), see `unlockHandler`. -/
def handleUnlockVoteCoins (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly UnlockCoins.count
    (fun i => Handler.entry unlockHandler getClockSlot GErr.aliased (input := i)) Err.invalidArgument input)

/-- Op 3 (`CreateProposal`), see `proposeHandler`. -/
def handleCreateProposal (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Propose.count
    (fun i => Handler.entry proposeHandler getClockSlot GErr.aliased (input := i)) Err.invalidArgument input)

/-- Op 4 (`CastVote`), see `voteHandler` and `voteRecord`. -/
def handleCastVote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Vote.count
    (fun i => Handler.createEntry voteRecord voteHandler GErr.aliased (input := i)) Err.invalidArgument input)

/-- Op 5 (`FinalizeProposal`), see `finalizeHandler`. -/
def handleFinalizeProposal (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Finalize.count
    (fun i => Handler.entry finalizeHandler getClockSlot GErr.aliased (input := i)) Err.invalidArgument input)

/-- Op 6 (`CloseVoteEscrow`), see `closeEscrowHandler`. -/
def handleCloseVoteEscrow (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly CloseEscrow.count
    (fun i => Handler.entry closeEscrowHandler getClockSlot GErr.aliased (input := i)) Err.invalidArgument input)

/-- Op 7 (`CloseVoteRecord`), see `closeRecordHandler`. -/
def handleCloseVoteRecord (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly CloseRecord.count
    (fun i => Handler.entry closeRecordHandler getClockSlot GErr.aliased (input := i)) Err.invalidArgument input)

/-- Op 8 (`CloseProposal`), see `closeProposalHandler`. -/
def handleCloseProposal (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly CloseProposal.count
    (fun i => Handler.entry closeProposalHandler getClockSlot GErr.aliased (input := i)) Err.invalidArgument input)

/-- Op 9 (`VetoProposal`), see `vetoHandler`. -/
def handleVetoProposal (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Veto.count
    (fun i => Handler.entry vetoHandler getClockSlot GErr.aliased (input := i)) Err.invalidArgument input)

/-- One handler per opcode, the first byte of the data. -/
def rows : LeanSVM.Verify.CheckedDispatch.OpcodeRows :=
  [(0, handleInitGovRealm), (1, handleLockVoteCoins), (2, handleUnlockVoteCoins), (3, handleCreateProposal),
    (4, handleCastVote), (5, handleFinalizeProposal), (6, handleCloseVoteEscrow), (7, handleCloseVoteRecord),
    (8, handleCloseProposal), (9, handleVetoProposal)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (LeanSVM.Verify.CheckedDispatch.dispatchRows rows GErr.badOp input)

end Percolator.GovernanceModule
