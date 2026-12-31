import LeanSVM.Verify.PromiseSyntax
import Percolator.Governance.Audit.Propose

/-!
# Ops 5 and 9: FinalizeProposal and VetoProposal

The votes decide, and anyone can send the instruction that writes the decision down. `passed` is 0 for an open
proposal, 1 for one that passed, and 2 for one that passed and was vetoed afterwards. Data of both: only the op.
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

svm_call Finalize accounts GovernanceModule.Finalize entry dispatch opcode 5
  records proposal : GovProposal, realm : GovRealm
svm_call Veto accounts GovernanceModule.Veto entry dispatch opcode 9
  records veto : GovProposal, proposal : GovProposal, realm : GovRealm

/-- The number of coins that a majority is counted of: the larger of the supply when the proposal was opened and the
supply now. Burning coins does not lower it, and minting coins raises it. -/
def coins (p : GovProposal) (mint : ChainAcct) : Nat := max p.snapshotSupply.toNat mint.splSupply.toNat

/-- The decision about `p` can be written down until one voting period after its vote ended. It need not wait for the
end of the vote, because votes are never taken back. -/
def InTime (p : GovProposal) (r : GovRealm) (slot : UInt64) : Prop :=
  p.votingEndSlot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 ∧
  slot.toNat < p.votingEndSlot.toNat + r.votingPeriodSlots.toNat

/-! ### A proposal passes -/

/-- What the program asks. More than half of all coins voted yes. A veto does not pass here: only `VetoProposal`
decides about it. Nobody has to sign. -/
structure Finalize.Allowed (d : Finalize) : Prop where
  accounts : d.metas.length = 3 ∧ d.Distinct
  proposal : d.proposal.writable ∧ IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC
  realm : IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC ∧ d.proposal.before.realm = d.realm.key
  mint : d.realm.before.mint = d.mint.key ∧ 82 ≤ d.mint.old.data.size
  undecided : d.proposal.before.passed = 0 ∧ d.proposal.before.actionKind ≠ VETO
  time : InTime d.proposal.before d.realm.before d.c.slot
  majority : coins d.proposal.before d.mint.old < 2 * d.proposal.before.yesVotes.toNat

/-- 1. A proposal passes exactly when this holds. -/
def Finalize.WhoCan : Prop := ∀ d : Finalize, d.ok ↔ d.Allowed

/-- 2. The proposal is marked as passed. Nothing else changes, also not in the proposal, and no other program is
called. -/
def Finalize.Effect : Prop := ∀ d : Finalize, d.ok →
  d.proposal.after = { d.proposal.before with passed := 1 } ∧
  d.proposal.OnlyDataChanges ∧ d.OnlyChanges [d.proposal.key] ∧ d.calls = []

/-! ### A veto cancels a proposal that passed -/

/-- Enough votes for a veto `v` against `p`. More than half of all coins. And, unless it is all coins, a larger share of
them than the share that `p` had: the yes votes of `p` over the supply when `p` was opened. So coins that were burned
after that do not raise the share that a veto needs. Coins burned while the veto runs still count for it (`coins`).
If the supply is not below what it was then, this is: more votes than `p` got, or all coins. -/
def Veto.Enough (p v : GovProposal) (mint : ChainAcct) : Prop :=
  0 < coins v mint ∧ coins v mint < 2 * v.yesVotes.toNat ∧ 0 < p.snapshotSupply ∧
  (p.yesVotes.toNat * min (coins v mint) p.snapshotSupply.toNat < v.yesVotes.toNat * p.snapshotSupply.toNat ∨
    coins v mint ≤ v.yesVotes.toNat)

/-- What the program asks. The veto names the proposal by its address and by its number, because an address can get
another proposal after a close. A realm never gives the same number twice (`OneProposalPerNumber`). The votes must be
`Veto.Enough`. Nobody has to sign. -/
structure Veto.Allowed (d : Veto) : Prop where
  accounts : d.metas.length = 4 ∧ d.Distinct
  veto : d.veto.writable ∧ IsRecord d.veto.old d.pid GovProposal.size GOV_PROP_MAGIC
  proposal : d.proposal.writable ∧ IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC
  realm : IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC ∧
    d.veto.before.realm = d.realm.key ∧ d.proposal.before.realm = d.realm.key
  mint : d.realm.before.mint = d.mint.key ∧ 82 ≤ d.mint.old.data.size
  names : d.veto.before.targetKey = d.proposal.key ∧ d.veto.before.newValue = d.proposal.before.proposalId
  undecided : d.veto.before.passed = 0 ∧ d.veto.before.actionKind = VETO
  passed : d.proposal.before.passed = 1 ∧ d.proposal.before.actionKind ≠ VETO
  time : InTime d.veto.before d.realm.before d.c.slot
  majority : Veto.Enough d.proposal.before d.veto.before d.mint.old

/-- 3. A veto cancels a proposal exactly when this holds. -/
def Veto.WhoCan : Prop := ∀ d : Veto, d.ok ↔ d.Allowed

/-- 4. The proposal is marked as vetoed, and the veto as passed. Nothing else changes, also not in the two, and no
other program is called. -/
def Veto.Effect : Prop := ∀ d : Veto, d.ok →
  d.veto.after = { d.veto.before with passed := 1 } ∧
  d.proposal.after = { d.proposal.before with passed := 2 } ∧
  d.veto.OnlyDataChanges ∧ d.proposal.OnlyDataChanges ∧ d.OnlyChanges [d.veto.key, d.proposal.key] ∧ d.calls = []

/-- 5. Whoever has more than half of all coins, and a larger share of them than the target had, has enough votes for a
veto, however many coins were burned before the veto was opened. -/
def Veto.LargerShareIsEnough : Prop := ∀ (p v : GovProposal) (mint : ChainAcct),
  0 < coins v mint → coins v mint < 2 * v.yesVotes.toNat →
  p.yesVotes.toNat * coins v mint < v.yesVotes.toNat * p.snapshotSupply.toNat → Veto.Enough p v mint

def DecidePromises : Prop :=
  Finalize.WhoCan ∧ Finalize.Effect ∧ Veto.WhoCan ∧ Veto.Effect ∧ Veto.LargerShareIsEnough

/-- A proposal that passes and one that is vetoed exist. -/
def DecidePromisesNV : Prop := (∃ d : Finalize, d.ok) ∧ ∃ d : Veto, d.ok

end Percolator.Governance.Audit
