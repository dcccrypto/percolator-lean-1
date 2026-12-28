import Percolator.Governance.Impl.Propose

/-!
# Decide a proposal (Ops 5 and 10)

Anyone can ask for the decision; the votes were given before. Op 5 marks a proposal as passed. Op 9 marks one that
passed as vetoed.
-/
set_option autoImplicit false

namespace Percolator.GovernanceModule
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

/-- The first eight bytes of a proposal, `word`, with a new `passed`. -/
@[inline] def withPassed (word : UInt64) (passed : UInt8) : UInt64 :=
  (word &&& ~~~((0xFF : UInt64) <<< 32)) ||| passed.toUInt64 <<< 32

/-- A writable proposal of this program. -/
@[inline] def openProposalSpec {ι : Type} : AccountSpec ι where
  writable := true
  owner := .program
  minSize := GovProposal.size
  exactSize := some GovProposal.size
  tag := some (GovProposal.magicOff, GOV_PROP_MAGIC)
  errTag := GErr.badMagic

/-- What decides about a proposal: its votes, the two supplies, and the last slot. -/
structure Ballot where
  first    : UInt64
  number   : UInt64
  endSlot  : UInt64
  period   : UInt64
  yes      : UInt64
  recorded : UInt64
  current  : UInt64

/-- An open proposal of the realm, and the mint of the realm. -/
@[inline] def ballot {n : Nat} (proposal realm mint : Fin n) : Query (Fin n) 1 Ballot := do
  Query.check (← Query.same (.field proposal GovProposal.realmOff) (.account realm)) GErr.realmMismatch
  Query.check (← Query.same (.field realm GovRealm.mintOff) (.account mint)) GErr.mintMismatch
  Query.check ((← Query.byte proposal GovProposal.passedOff) == 0) GErr.alreadyPassed
  return ⟨← Query.word proposal GovProposal.magicOff, ← Query.word proposal GovProposal.proposalIdOff,
    ← Query.word proposal GovProposal.votingEndSlotOff, ← Query.word realm GovRealm.votingPeriodSlotsOff,
    ← Query.word proposal GovProposal.yesVotesOff, ← Query.word proposal GovProposal.snapshotSupplyOff,
    ← Query.word mint 36⟩

/-- It is still in its time: up to one voting period after the vote ended. -/
@[inline] def Ballot.inTime (b : Ballot) (slot : UInt64) : Scalar Unit := do
  let last ← Scalar.add b.endSlot b.period
  Scalar.require (slot < last) GErr.votingClosed

/-! ### Op 5 `FinalizeProposal` -/

accounts Finalize := proposal, realm, mint

open Finalize in
/-- Op 5. Data: `[5]`. Nobody has to sign. -/
@[inline] def finalizeHandler (_now : UInt64) : Handler 1 (Fin count) 1 Ballot Unit where
  targets := fun _ => proposal
  specs := [(proposal, openProposalSpec), (realm, realmSpec), (mint, { minSize := 82 })]
  errAlias := GErr.aliased
  read := do
    Query.check ((← Query.byte proposal GovProposal.actionKindOff) != VETO) GErr.badParams
    ballot proposal realm mint
  compute := fun b slot => do
    b.inTime slot
    Scalar.require (strictMajority b.yes b.recorded b.current) GErr.noMajority
  fields := fun _ b _ _ => Writes.put GovProposal.magicOff (withPassed b.first 1) Writes.nil
  event := fun b _ _ => ⟨5, b.number, b.yes, b.recorded, b.current⟩

/-! ### Op 9 `VetoProposal` -/

accounts Veto := veto, proposal, realm, mint

structure Vetoed where
  ballot : Ballot
  first  : UInt64
  number : UInt64
  yes    : UInt64
  /-- The supply when the proposal was opened. -/
  supply : UInt64

open Veto in
/-- Op 9. Data: `[9]`. The veto names the proposal by its address and its number. Nobody has to sign. -/
@[inline] def vetoHandler (_now : UInt64) : Handler 2 (Fin count) 1 Vetoed Unit where
  targets := DslBranch.vec2 veto proposal
  specs := [(veto, openProposalSpec), (proposal, openProposalSpec), (realm, realmSpec), (mint, { minSize := 82 })]
  distinct := [(veto, proposal)]
  errAlias := GErr.aliased
  read := do
    Query.check ((← Query.byte veto GovProposal.actionKindOff) == VETO) GErr.badParams
    let b ← ballot veto realm mint
    Query.check (← Query.same (.field proposal GovProposal.realmOff) (.account realm)) GErr.realmMismatch
    Query.check (← Query.same (.field veto GovProposal.targetKeyOff) (.account proposal)) GErr.badParams
    let number ← Query.word proposal GovProposal.proposalIdOff
    Query.check ((← Query.word veto GovProposal.newValueOff) == number) GErr.badParams
    Query.check ((← Query.byte proposal GovProposal.actionKindOff) != VETO) GErr.badParams
    Query.check ((← Query.byte proposal GovProposal.passedOff) == 1) GErr.badParams
    return ⟨b, ← Query.word proposal GovProposal.magicOff, number, ← Query.word proposal GovProposal.yesVotesOff,
      ← Query.word proposal GovProposal.snapshotSupplyOff⟩
  compute := fun v slot => do
    v.ballot.inTime slot
    -- with coins burned since the proposal was opened, its votes count as the same share of those that are left
    let counted := maxU64 v.ballot.recorded v.ballot.current
    let bar ← Scalar.ite (counted < v.supply) (Scalar.mulDiv v.yes counted v.supply) (Scalar.pure v.yes)
    Scalar.require (strictVetoMajority v.ballot.yes v.ballot.recorded v.ballot.current bar) GErr.noMajority
  fields := fun i v _ _ => DslBranch.vec2
    (Writes.put GovProposal.magicOff (withPassed v.ballot.first 1) Writes.nil)
    (Writes.put GovProposal.magicOff (withPassed v.first 2) Writes.nil) i
  event := fun v _ _ => ⟨10, v.number, v.ballot.number, v.ballot.yes, v.yes⟩

end Percolator.GovernanceModule
