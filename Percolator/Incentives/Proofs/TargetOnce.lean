import LeanSVM.Svm.WitnessKit
import Percolator.Governance.Proofs.History
import Percolator.Incentives.Proofs.Schedule
import Percolator.Incentives.Proofs.TargetsKept

/-!
# Percolator.Incentives.Proofs.TargetOnce

One proposal adds a target of a distributor at most once, ever, with a governance program that keeps
`GovernanceKeeps`. Percolator's Governance keeps it.

From the first `AddTarget` on, `Held` stays true: the proposal is there, passed or vetoed, and no other account is a
proposal with its number. While it is not vetoed, the target is there too. So at a second `AddTarget` the proposal is
vetoed, which it refuses, or the target is in the way.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-! ### What is needed of a governance program

The page's `ProposalUsedOnce` is for Percolator's Governance. The argument needs only these two rules of the
governance program (`oneTarget_of_keeps`); they are Governance's `OneProposalPerNumber` and `WhatPassedStays`. -/

def IsGovProposal (c : Chain) (gov k : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty k) gov GovProposal.size PROPOSAL

def govProposalAt (c : Chain) (k : Pubkey) : GovProposal := GovProposal.readBytes (c.acctOrEmpty k).data

/-- `b` is the proposal `a` at a later time. Only the votes and `passed` can differ: the votes only grow, and `passed`
goes only from open (0) to passed (1) to vetoed (2). A veto is never vetoed. -/
structure SameProposal (a b : GovProposal) : Prop where
  same : b = { a with passed := b.passed, yesVotes := b.yesVotes, pad := b.pad }
  votes : a.yesVotes ≤ b.yesVotes
  passed : b.passed = a.passed ∨ (a.passed = 0 ∧ b.passed = 1) ∨
    (a.passed ≤ 1 ∧ b.passed = 2 ∧ a.actionKind ≠ Percolator.GovernanceModule.VETO)

/-- What the governance program `gov` keeps from `c` to the later `c'`. -/
structure GovernanceKeeps (gov : Pubkey) (c c' : Chain) : Prop where
  /-- A realm never gives a number twice. -/
  oneProposalPerNumber : ∀ k k' : Pubkey, IsGovProposal c gov k → IsGovProposal c' gov k' →
    (govProposalAt c k).realm = (govProposalAt c' k').realm →
    (govProposalAt c k).proposalId = (govProposalAt c' k').proposalId →
    k = k' ∧ SameProposal (govProposalAt c k) (govProposalAt c' k')
  /-- A proposal that passed is there for ever, also after a veto. So a vetoed proposal is never passed again. -/
  whatPassedStays : ∀ k : Pubkey, IsGovProposal c gov k → (govProposalAt c k).passed ≠ 0 →
    (govProposalAt c k).actionKind ≠ Percolator.GovernanceModule.VETO →
    IsGovProposal c' gov k ∧ SameProposal (govProposalAt c k) (govProposalAt c' k)

/-- One instruction, or a row of strangers' ones, across which `gov` keeps its two rules from first to last. -/
def GovernedStep (dep : Deployment) (gov : Pubkey) (c : Chain) (e : TxEntry) (c' : Chain) : Prop :=
  (EntryStep dep c e c' ∨ Strangers dep c c') ∧ GovernanceKeeps gov c c'

/-- Percolator's Governance keeps this over its own history. -/
def PercolatorGovernanceKeeps : Prop := ∀ (dep : Deployment) (c c' : Chain),
  Percolator.Governance.Audit.OnChain dep c → Percolator.Governance.Audit.Leads dep c c' →
  GovernanceKeeps dep.progId c c'

theorem percolatorGovernanceKeeps : PercolatorGovernanceKeeps := by
  intro dep c c' reached leads
  have numbers := Percolator.Governance.Proofs.History.oneProposalPerNumber dep c c'
  have stays := Percolator.Governance.Proofs.History.whatPassedStays dep c c'
  have same : ∀ a b : Pubkey, Percolator.Governance.Audit.Continues
      (Percolator.Governance.Audit.proposalAt c a) (Percolator.Governance.Audit.proposalAt c' b) →
      SameProposal (govProposalAt c a) (govProposalAt c' b) := by
    intro a b ⟨eq, votes, passed⟩
    refine ⟨?_, votes, passed⟩
    have magic := congrArg Percolator.GovernanceModule.GovProposal.magic eq
    have kind := congrArg Percolator.GovernanceModule.GovProposal.actionKind eq
    have target := congrArg Percolator.GovernanceModule.GovProposal.targetKind eq
    have realm := congrArg Percolator.GovernanceModule.GovProposal.realm eq
    have number := congrArg Percolator.GovernanceModule.GovProposal.proposalId eq
    have key := congrArg Percolator.GovernanceModule.GovProposal.targetKey eq
    have receipts := congrArg Percolator.GovernanceModule.GovProposal.receiptProgram eq
    have value := congrArg Percolator.GovernanceModule.GovProposal.newValue eq
    have ends := congrArg Percolator.GovernanceModule.GovProposal.votingEndSlot eq
    have supply := congrArg Percolator.GovernanceModule.GovProposal.snapshotSupply eq
    change (govProposalAt c' b).magic = (govProposalAt c a).magic at magic
    change (govProposalAt c' b).actionKind = (govProposalAt c a).actionKind at kind
    change (govProposalAt c' b).targetKind = (govProposalAt c a).targetKind at target
    change (govProposalAt c' b).realm = (govProposalAt c a).realm at realm
    change (govProposalAt c' b).proposalId = (govProposalAt c a).proposalId at number
    change (govProposalAt c' b).targetKey = (govProposalAt c a).targetKey at key
    change (govProposalAt c' b).receiptProgram = (govProposalAt c a).receiptProgram at receipts
    change (govProposalAt c' b).newValue = (govProposalAt c a).newValue at value
    change (govProposalAt c' b).votingEndSlot = (govProposalAt c a).votingEndSlot at ends
    change (govProposalAt c' b).snapshotSupply = (govProposalAt c a).snapshotSupply at supply
    cases now : govProposalAt c' b
    rw [now] at magic kind target realm number key receipts value ends supply
    simp only at magic kind target realm number key receipts value ends supply
    subst magic kind target realm number key receipts value ends supply
    rfl
  refine ⟨fun k k' is is' realm number => ?_, fun k is passed kind => ?_⟩
  · obtain ⟨one, continues⟩ := numbers k k' reached leads is is' realm number
    exact ⟨one, same k k' continues⟩
  · obtain ⟨there, continues⟩ := stays k reached leads is passed kind
    exact ⟨there, same k k continues⟩

/-- The proposal that added the target: whose it is, its number, the key it names and the distributor. -/
structure Added where
  cfg : Pubkey
  gov : Pubkey
  realm : Pubkey
  number : UInt64
  named : Pubkey
  prop : Pubkey
  target : Pubkey

/-- `m` is the number of a passed proposal that is the one of `a`, or adds no target. -/
def Added.Safe (a : Added) (c : Chain) (m : UInt64) : Prop :=
  ∃ w : Pubkey, IsGovProposal c a.gov w ∧ (govProposalAt c w).passed ≠ 0 ∧
    (govProposalAt c w).actionKind ≠ Percolator.GovernanceModule.VETO ∧ (govProposalAt c w).realm = a.realm ∧
    (govProposalAt c w).proposalId = m ∧ (w = a.prop ∨ (govProposalAt c w).actionKind ≠ ADD_TARGET)

/-- The data of the target of `a`: what it waits for cannot be vetoed as a new target, unless by `a`'s proposal. -/
def Added.Target (a : Added) (c : Chain) (data : ByteArray) : Prop :=
  let t := IncentiveTarget.readBytes data
  t.cfg = a.cfg ∧ t.targetKey = a.named ∧ (t.pendingActivateEpoch = 0 ∨ a.Safe c t.pendingPropId)

structure Held (a : Added) (pid : Pubkey) (c : Chain) : Prop where
  config : IsRecord (c.acctOrEmpty a.cfg) pid IncentiveConfig.size CONFIG
  gov : (configAt c a.cfg).govProgram = a.gov
  realm : (configAt c a.cfg).govRealm = a.realm
  prop : IsGovProposal c a.gov a.prop
  propRealm : (govProposalAt c a.prop).realm = a.realm
  number : (govProposalAt c a.prop).proposalId = a.number
  named : (govProposalAt c a.prop).targetKey = a.named
  kind : (govProposalAt c a.prop).actionKind = ADD_TARGET
  decided : (govProposalAt c a.prop).passed = 1 ∨ (govProposalAt c a.prop).passed = 2
  only : ∀ k : Pubkey, IsGovProposal c a.gov k → (govProposalAt c k).realm = a.realm →
    (govProposalAt c k).proposalId = a.number → k = a.prop
  target : (govProposalAt c a.prop).passed = 2 ∨
    (TargetIn c pid a.target ∧ a.Target c (c.acctOrEmpty a.target).data)

theorem add_not_veto : ADD_TARGET ≠ Percolator.GovernanceModule.VETO := by decide
theorem weight_not_veto : SET_WEIGHT ≠ Percolator.GovernanceModule.VETO := by decide
theorem weight_not_add : SET_WEIGHT ≠ ADD_TARGET := by decide

/-- A passed proposal stays, so a number that was safe stays safe. -/
theorem Added.Safe.keep {a : Added} {c c' : Chain} {m : UInt64} (keeps : GovernanceKeeps a.gov c c')
    (safe : a.Safe c m) : a.Safe c' m := by
  obtain ⟨w, is, passed, kind, realm, number, which⟩ := safe
  obtain ⟨is', same⟩ := keeps.whatPassedStays w is passed kind
  have fields := same.same
  refine ⟨w, is', ?_, ?_, ?_, ?_, ?_⟩
  · rcases same.passed with h | ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
      exact passed
    · rw [h]
      decide
    · rw [h]
      decide
  all_goals rw [fields]
  · exact kind
  · exact realm
  · exact number
  · exact which

theorem Added.Target.keep {a : Added} {c c' : Chain} {data : ByteArray} (keeps : GovernanceKeeps a.gov c c')
    (target : a.Target c data) : a.Target c' data :=
  ⟨target.1, target.2.1, target.2.2.imp_right fun safe => safe.keep keeps⟩

/-- Where the step of this program or of another one leaves a target that was not vetoed. -/
theorem held_target (a : Added) (dep : Deployment) (same : dep.entrypoint = entry)
    (notSystem : dep.progId ≠ systemProgId) (c c' : Chain) (e : TxEntry) (step : EntryStep dep c e c')
    (keeps : GovernanceKeeps a.gov c c') (held : Held a dep.progId c)
    (open_ : (govProposalAt c a.prop).passed = 1) (there : TargetIn c dep.progId a.target)
    (fits : a.Target c (c.acctOrEmpty a.target).data) :
    TargetIn c' dep.progId a.target ∧ a.Target c (c'.acctOrEmpty a.target).data := by
  have not_veto : ¬VetoesTarget a.target e := by
    intro ⟨ms, sg, ix, calls, is, byte, third⟩
    subst is
    refine ours_cases_at (P := fun b _ => b = c → False) same step
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl
    case refine_12 =>
      intro d metas data program ok at_
      have allowed := vetoAdd_onlyIf d ok
      obtain ⟨-, length, -, vetoed, pending, -, -, -, -, -, -⟩ := allowed
      obtain ⟨-, -, owner, size, live, magic, realm, passed, kind, -, -⟩ := vetoed
      obtain ⟨-, -, mine, soon, number, -⟩ := pending
      have key : d.target.key = a.target := by
        subst metas
        rw [List.getElem?_eq_getElem (show 2 < d.metas.length by omega)] at third
        exact Option.some.inj third
      have data_ : d.target.before = IncentiveTarget.readBytes (c.acctOrEmpty a.target).data := by
        show IncentiveTarget.readBytes (d.c.acctOrEmpty d.target.key).data = _
        rw [at_, key]
      have config : d.cfg.key = a.cfg := by rw [← mine, data_]; exact fits.1
      have before : d.cfg.before = configAt c a.cfg := by
        show IncentiveConfig.readBytes (d.c.acctOrEmpty d.cfg.key).data = _
        rw [at_, config]
        rfl
      have prop : d.prop.before = govProposalAt c d.prop.key := by
        show GovProposal.readBytes (d.c.acctOrEmpty d.prop.key).data = _
        rw [at_]
        rfl
      have old : d.prop.old = c.acctOrEmpty d.prop.key := by
        show d.c.acctOrEmpty d.prop.key = _
        rw [at_]
      rw [before, held.gov, old] at owner
      rw [old] at size live
      rw [prop] at magic realm passed kind number
      rw [before, held.realm] at realm
      have waits : (IncentiveTarget.readBytes (c.acctOrEmpty a.target).data).pendingActivateEpoch ≠ 0 := by
        intro zero
        rw [← data_] at zero
        rw [zero] at soon
        exact Nat.not_lt_zero _ soon
      obtain ⟨w, isW, passedW, kindW, realmW, numberW, which⟩ := fits.2.2.resolve_left waits
      have isV : IsGovProposal c a.gov d.prop.key := ⟨live, owner, size, magic⟩
      have passedV : (govProposalAt c d.prop.key).passed ≠ 0 := by rw [passed]; decide
      have kindV : (govProposalAt c d.prop.key).actionKind ≠ Percolator.GovernanceModule.VETO := by
        rw [kind]
        exact add_not_veto
      obtain ⟨isW', sameW⟩ := keeps.whatPassedStays w isW passedW kindW
      have equal : d.prop.key = w := by
        refine (keeps.oneProposalPerNumber d.prop.key w isV isW' ?_ ?_).1
        · rw [realm, sameW.same]
          exact realmW.symm
        · rw [sameW.same, ← number, data_]
          exact numberW.symm
      subst equal
      rcases which with one | other
      · rw [one, open_] at passed
        exact absurd passed (by decide)
      · exact other kind
    all_goals
      intro d _ data _ _ _
      have := d.opcode.2
      rw [data, byte] at this
      exact absurd this (by decide)
  refine step_lives (Q := a.Target c) dep same notSystem c c' e step a.target not_veto ?_ ?_ ?_ there fits
  · intro d at_ program ok key was
    have allowed := applyWeight_onlyIf d ok
    obtain ⟨-, -, -, -, -, -, -, -, -, ⟨owner, size, live, magic, realm, passed, -⟩, -, -, -, -, -, -, -, kind, -,
      -, -, mine, -⟩ := allowed
    obtain ⟨-, -, -, after, -⟩ := applyWeight_weight d ok
    have old : d.target.before = IncentiveTarget.readBytes d.target.old.data := rfl
    have config : d.cfg.key = a.cfg := by rw [← mine, old]; exact was.1
    have before : d.cfg.before = configAt c a.cfg := by
      show IncentiveConfig.readBytes (d.c.acctOrEmpty d.cfg.key).data = _
      rw [at_, config]
      rfl
    have prop : d.prop.before = govProposalAt c d.prop.key := by
      show GovProposal.readBytes (d.c.acctOrEmpty d.prop.key).data = _
      rw [at_]
      rfl
    have account : d.prop.old = c.acctOrEmpty d.prop.key := by
      show d.c.acctOrEmpty d.prop.key = _
      rw [at_]
    rw [before, held.gov, account] at owner
    rw [account] at size live
    rw [prop] at magic realm passed kind
    rw [before, held.realm] at realm
    change a.Target c d.target.new.data
    have new : d.target.after = IncentiveTarget.readBytes d.target.new.data := rfl
    unfold Added.Target
    rw [← new]
    refine ⟨?_, ?_, Or.inr ⟨d.prop.key, ⟨live, owner, size, magic⟩, ?_, ?_, realm, ?_, Or.inr ?_⟩⟩
    · rw [after]
      exact was.1
    · rw [after]
      exact was.2.1
    · rw [passed]
      decide
    · rw [kind]
      exact weight_not_veto
    · rw [after]
      exact congrArg GovProposal.proposalId prop.symm
    · rw [kind]
      exact weight_not_add
  · intro d _ _ ok _ was
    obtain ⟨after, -⟩ := vetoWeight_effect d ok
    change a.Target c d.target.new.data
    have new : d.target.after = IncentiveTarget.readBytes d.target.new.data := rfl
    have old : d.target.before = IncentiveTarget.readBytes d.target.old.data := rfl
    unfold Added.Target
    rw [← new, after, old]
    exact ⟨was.1, was.2.1, Or.inl rfl⟩
  · intro d _ _ ok _ was
    have settles := openPool_settles d ok
    change a.Target c d.target.new.data
    have new : d.target.after = IncentiveTarget.readBytes d.target.new.data := rfl
    have old : d.target.before = IncentiveTarget.readBytes d.target.old.data := rfl
    unfold Added.Target
    rw [← new]
    by_cases due : d.Due
    · rw [(settles.1 due).1, old]
      exact ⟨was.1, was.2.1, Or.inl rfl⟩
    · rw [(settles.2.1 due).1, old]
      exact was

theorem held_step (a : Added) (dep : Deployment) (c c' : Chain) (e : TxEntry) (reached : Reached entry dep c)
    (step : EntryStep dep c e c') (keeps : GovernanceKeeps a.gov c c') (held : Held a dep.progId c) :
    Held a dep.progId c' := by
  have passed : (govProposalAt c a.prop).passed ≠ 0 := by
    rcases held.decided with h | h <;> rw [h] <;> decide
  have kind : (govProposalAt c a.prop).actionKind ≠ Percolator.GovernanceModule.VETO := by
    rw [held.kind]
    exact add_not_veto
  obtain ⟨prop, same⟩ := keeps.whatPassedStays a.prop held.prop passed kind
  have fields := same.same
  have fixed := scheduleFixed dep c c' [e] a.cfg reached (.entry step (.nil _)) held.config
  have later : (govProposalAt c' a.prop).passed = (govProposalAt c a.prop).passed ∨
      (govProposalAt c' a.prop).passed = 2 := by
    rcases same.passed with h | ⟨zero, -⟩ | ⟨-, two, -⟩
    · exact .inl h
    · exact absurd zero passed
    · exact .inr two
  refine ⟨fixed.1, ?_, ?_, prop, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fixed.2]
    exact held.gov
  · rw [fixed.2]
    exact held.realm
  · rw [fields]
    exact held.propRealm
  · rw [fields]
    exact held.number
  · rw [fields]
    exact held.named
  · rw [fields]
    exact held.kind
  · rcases later with h | h
    · rw [h]
      exact held.decided
    · exact .inr h
  · intro k is realm number
    refine (keeps.oneProposalPerNumber a.prop k held.prop is ?_ ?_).1.symm
    · rw [realm]
      exact held.propRealm
    · rw [number]
      exact held.number
  · rcases held.decided with open_ | vetoed
    · rcases later with h | h
      · obtain ⟨there, fits⟩ := held.target.resolve_left (by rw [open_]; decide)
        have kept := held_target a dep reached.1 reached.2.1 c c' e step keeps held open_ there fits
        exact .inr ⟨kept.1, kept.2.keep keeps⟩
      · exact .inl h
    · rcases later with h | h
      · exact .inl (h.trans vetoed)
      · exact .inl h

/-- What passes time or removes empty accounts leaves every account that is there. -/
theorem held_same (a : Added) (pid : Pubkey) (c c' : Chain)
    (same : ∀ k, (c.acctOrEmpty k).lamports ≠ 0 → c'.acctOrEmpty k = c.acctOrEmpty k)
    (back : ∀ k, (c'.acctOrEmpty k).lamports ≠ 0 → c'.acctOrEmpty k = c.acctOrEmpty k)
    (held : Held a pid c) : Held a pid c' := by
  have prop := same _ held.prop.1
  have config := same _ held.config.1
  have props : govProposalAt c' a.prop = govProposalAt c a.prop := by unfold govProposalAt; rw [prop]
  have configs : configAt c' a.cfg = configAt c a.cfg := by unfold configAt; rw [config]
  have safe : ∀ m, a.Safe c m → a.Safe c' m := by
    intro m ⟨w, is, rest⟩
    have there := same w is.1
    refine ⟨w, ?_⟩
    unfold IsGovProposal govProposalAt at *
    rw [there]
    exact ⟨is, rest⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [config]
    exact held.config
  · rw [configs]
    exact held.gov
  · rw [configs]
    exact held.realm
  · unfold IsGovProposal
    rw [prop]
    exact held.prop
  · rw [props]
    exact held.propRealm
  · rw [props]
    exact held.number
  · rw [props]
    exact held.named
  · rw [props]
    exact held.kind
  · rw [props]
    exact held.decided
  · intro k is realm number
    have there := back k is.1
    unfold IsGovProposal at is
    unfold govProposalAt at realm number
    rw [there] at is realm number
    exact held.only k is realm number
  · rw [props]
    refine held.target.imp_right fun ⟨there, fits⟩ => ?_
    unfold TargetIn at there ⊢
    rw [same _ there.1]
    exact ⟨there, fits.1, fits.2.1, fits.2.2.imp_right (safe _)⟩

theorem Strangers.path {dep : Deployment} {c c' : Chain} (run : Strangers dep c c') :
    ∃ seen, HistoryPath (EntryStep dep) c seen c' := by
  induction run with
  | nil => exact ⟨_, .nil _⟩
  | step run _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .entry run rest⟩

/-- Strangers leave the program's accounts as they are, except that lamports can come in. -/
theorem Strangers.keeps {dep : Deployment} {c c' : Chain} (run : Strangers dep c c') {k : Pubkey} {x : ChainAcct}
    (had : c.accts k = some x) (owned : x.owner = dep.progId) :
    ∃ more, x.lamports.toNat ≤ more.toNat ∧ c'.accts k = some { x with lamports := more } := by
  induction run generalizing x with
  | nil => exact ⟨x.lamports, Nat.le_refl _, had⟩
  | step run _ ih =>
    cases run with
    | other notOurs rules _ =>
      obtain ⟨m, le, has⟩ := rules.ownerRule k x had (by rw [owned]; exact notOurs.symm)
      obtain ⟨m', le', has'⟩ := ih has owned
      exact ⟨m', Nat.le_trans le le', has'⟩

theorem Strangers.record {dep : Deployment} {c c' : Chain} (run : Strangers dep c c') {k : Pubkey} {size : UInt64}
    {marker : UInt32} (is : IsRecord (c.acctOrEmpty k) dep.progId size marker) :
    IsRecord (c'.acctOrEmpty k) dep.progId size marker ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  obtain ⟨live, owned, sized, marked⟩ := is
  cases had : c.accts k with
  | none => exact absurd (by simp [Chain.acctOrEmpty, had]) live
  | some x =>
    have old : c.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, had]
    rw [old] at live owned sized marked ⊢
    obtain ⟨more, le, has⟩ := run.keeps had owned
    have new : c'.acctOrEmpty k = { x with lamports := more } := by simp only [Chain.acctOrEmpty, has]
    rw [new]
    refine ⟨⟨fun zero => live (UInt64.toNat_inj.mp ?_), owned, sized, marked⟩, rfl⟩
    change more = 0 at zero
    rw [zero] at le
    exact Nat.le_zero.mp le

theorem held_strangers (a : Added) (dep : Deployment) (c c' : Chain) (run : Strangers dep c c')
    (keeps : GovernanceKeeps a.gov c c') (held : Held a dep.progId c) : Held a dep.progId c' := by
  have passed : (govProposalAt c a.prop).passed ≠ 0 := by
    rcases held.decided with h | h <;> rw [h] <;> decide
  have kind : (govProposalAt c a.prop).actionKind ≠ Percolator.GovernanceModule.VETO := by
    rw [held.kind]
    exact add_not_veto
  obtain ⟨prop, same⟩ := keeps.whatPassedStays a.prop held.prop passed kind
  have fields := same.same
  have config := run.record held.config
  have configs : configAt c' a.cfg = configAt c a.cfg := by unfold configAt; rw [config.2]
  have later : (govProposalAt c' a.prop).passed = (govProposalAt c a.prop).passed ∨
      (govProposalAt c' a.prop).passed = 2 := by
    rcases same.passed with h | ⟨zero, -⟩ | ⟨-, two, -⟩
    · exact .inl h
    · exact absurd zero passed
    · exact .inr two
  refine ⟨config.1, ?_, ?_, prop, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [configs]
    exact held.gov
  · rw [configs]
    exact held.realm
  · rw [fields]
    exact held.propRealm
  · rw [fields]
    exact held.number
  · rw [fields]
    exact held.named
  · rw [fields]
    exact held.kind
  · rcases later with h | h
    · rw [h]
      exact held.decided
    · exact .inr h
  · intro k is realm number
    refine (keeps.oneProposalPerNumber a.prop k held.prop is ?_ ?_).1.symm
    · rw [realm]
      exact held.propRealm
    · rw [number]
      exact held.number
  · rcases held.decided with open_ | vetoed
    · rcases later with h | h
      · obtain ⟨there, fits⟩ := held.target.resolve_left (by rw [open_]; decide)
        have target := run.record (k := a.target) there
        refine .inr ⟨target.1, ?_⟩
        have kept : a.Target c (c'.acctOrEmpty a.target).data := target.2 ▸ fits
        exact kept.keep keeps
      · exact .inl h
    · rcases later with h | h
      · exact .inl (h.trans vetoed)
      · exact .inl h

theorem held_history (a : Added) (dep : Deployment) (c c' : Chain) (history : List TxEntry)
    (path : HistoryPath (GovernedStep dep a.gov) c history c') (reached : Reached entry dep c)
    (held : Held a dep.progId c) : Held a dep.progId c' := by
  induction path with
  | nil => exact held
  | entry step _ ih =>
    rcases step with ⟨one | row, keeps⟩
    · exact ih (reached_after reached (.entry one (.nil _))) (held_step a dep _ _ _ reached one keeps held)
    · obtain ⟨_, way⟩ := row.path
      exact ih (reached_after reached way) (held_strangers a dep _ _ row keeps held)
  | @reap b _ _ _ ih =>
    have kept : ∀ k, (b.acctOrEmpty k).lamports ≠ 0 →
        (reapZeroLamportAccounts b).acctOrEmpty k = b.acctOrEmpty k := by
      intro k live
      cases had : b.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, had]) live
      | some x =>
        have old : b.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, had]
        have still := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ live⟩
        rw [old]
        simp only [Chain.acctOrEmpty, still]
    refine ih (reached_after reached (.reap (.nil _))) (held_same a _ _ _ kept (fun k live => ?_) held)
    cases had : (reapZeroLamportAccounts b).accts k with
    | none => exact absurd (by simp [Chain.acctOrEmpty, had]) live
    | some x =>
      obtain ⟨was, -⟩ := reapZeroLamportAccounts_accts_some.mp had
      simp only [Chain.acctOrEmpty, had, was]
  | @time b d _ _ slot accts _ ih =>
    have same : ∀ k, d.acctOrEmpty k = b.acctOrEmpty k := fun k => by simp only [Chain.acctOrEmpty, accts]
    exact ih (reached_after reached (.time slot accts (.nil _)))
      (held_same a _ _ _ (fun k _ => same k) (fun k _ => same k) held)

/-- The distributor, the proposal and the target of an `AddTarget`. -/
def addedBy (d : AddTarget) : Added :=
  ⟨d.cfg.key, d.cfg.before.govProgram, d.cfg.before.govRealm, d.prop.before.proposalId, d.prop.before.targetKey,
    d.prop.key, d.target.key⟩

/-- What an `AddTarget` leaves. -/
theorem added_held {dep : Deployment} {d₁ : AddTarget} (reached : Reached entry dep d₁.c) (stepped₁ : Stepped dep d₁)
    (first : GovernanceKeeps d₁.cfg.before.govProgram d₁.c d₁.committed) :
    Held (addedBy d₁) dep.progId d₁.committed ∧ TargetIn d₁.committed dep.progId d₁.target.key ∧
    (targetAt d₁.committed d₁.target.key).cfg = d₁.cfg.key ∧
    (targetAt d₁.committed d₁.target.key).activeWeight = 0 ∧
    (targetAt d₁.committed d₁.target.key).pendingPropId = d₁.prop.before.proposalId := by
  obtain ⟨cpi, linked, returns, policy, unlinked, ok₁, after, -⟩ := stepped_ran reached.1 stepped₁
  have allowed₁ := addTarget_onlyIf _ ok₁
  obtain ⟨new, survives, marker, mine, named, -, -, idle, -, soon, waits, -⟩ := addTarget_effect _ ok₁
  obtain ⟨-, -, -, -, -, -, -, -, config, ⟨owner, size, live, magic, realm, passed, -⟩, kind, rewarded₁, at₁, -⟩ :=
    allowed₁
  let a : Added := ⟨d₁.cfg.key, d₁.cfg.before.govProgram, d₁.cfg.before.govRealm, d₁.prop.before.proposalId,
    d₁.prop.before.targetKey, d₁.prop.key, d₁.target.key⟩
  have isProp : IsGovProposal d₁.c a.gov a.prop := ⟨live, owner, size, magic⟩
  have passed_ : (govProposalAt d₁.c a.prop).passed ≠ 0 := by
    change d₁.prop.before.passed ≠ 0
    change d₁.prop.before.passed = PASSED at passed
    rw [passed]
    decide
  have kind_ : (govProposalAt d₁.c a.prop).actionKind ≠ Percolator.GovernanceModule.VETO := by
    change d₁.prop.before.actionKind ≠ _
    change d₁.prop.before.actionKind = ADD_TARGET at kind
    rw [kind]
    exact add_not_veto
  obtain ⟨prop, same⟩ := first.whatPassedStays a.prop isProp passed_ kind_
  have fields := same.same
  replace config : IsRecord (d₁.c.acctOrEmpty a.cfg) dep.progId IncentiveConfig.size CONFIG := stepped₁.1 ▸ config
  have fixed := scheduleFixed dep d₁.c d₁.committed [_] a.cfg reached (.entry stepped₁.2 (.nil _)) config
  have there : TargetIn d₁.committed dep.progId a.target := by
    have made := rec_new ok₁ new survives marker
    rw [after] at made
    exact ⟨made.2, stepped₁.1 ▸ made.1⟩
  have data : (d₁.committed.acctOrEmpty a.target).data =
      (AddTarget.target (withCallees d₁ cpi linked returns policy unlinked)).new.data := by
    rw [← after]
    exact congrArg (·.data) ((withCallees d₁ cpi linked returns policy unlinked).after_survivor ok₁ survives).symm
  have safe : a.Safe d₁.committed d₁.prop.before.proposalId := by
    refine ⟨a.prop, prop, ?_, ?_, ?_, ?_, .inl rfl⟩
    · rcases same.passed with h | ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [h]
        exact passed_
      · rw [h]
        decide
      · rw [h]
        decide
    · rw [fields]
      exact kind_
    · rw [fields]
      exact realm
    · rw [fields]
      rfl
  have start : Held a dep.progId d₁.committed := by
    refine ⟨fixed.1, ?_, ?_, prop, ?_, ?_, ?_, ?_, ?_, ?_, .inr ⟨there, ?_⟩⟩
    · rw [fixed.2]
      rfl
    · rw [fixed.2]
      rfl
    · rw [fields]
      exact realm
    · rw [fields]
      rfl
    · rw [fields]
      rfl
    · rw [fields]
      exact kind
    · rcases same.passed with h | ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [h]
        exact .inl passed
      · exact .inl h
      · exact .inr h
    · intro k is realm' number'
      refine (first.oneProposalPerNumber a.prop k isProp is ?_ ?_).1.symm
      · rw [realm']
        exact realm
      · rw [number']
        rfl
    · rw [data]
      exact ⟨mine, named.trans rewarded₁, .inr (waits ▸ safe)⟩
  refine ⟨start, there, ?_, ?_, ?_⟩
  all_goals
    unfold targetAt
    rw [show d₁.target.key = a.target from rfl, data]
  · exact mine
  · exact idle
  · exact waits

/-- With any governance program that keeps the two rules. -/
theorem oneTarget_of_keeps : ∀ (dep : Deployment) (d₁ d₂ : AddTarget) (between : List TxEntry),
    Reached entry dep d₁.c → Stepped dep d₁ → Stepped dep d₂ →
    GovernanceKeeps d₁.cfg.before.govProgram d₁.c d₁.committed →
    HistoryPath (GovernedStep dep d₁.cfg.before.govProgram) d₁.committed between d₂.c →
    d₁.cfg.key = d₂.cfg.key → d₁.prop.before.proposalId = d₂.prop.before.proposalId → False := by
  intro dep d₁ d₂ between reached stepped₁ stepped₂ first path sameCfg sameNumber
  obtain ⟨cpi, linked, returns, policy, unlinked, ok₁, -, -⟩ := stepped_ran reached.1 stepped₁
  obtain ⟨cpi', linked', returns', policy', unlinked', ok₂, -, -⟩ := stepped_ran reached.1 stepped₂
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rewarded₁, at₁, -⟩ := addTarget_onlyIf _ ok₁
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨-, -, -, -, realm₂, passed₂, -⟩, -, rewarded₂, at₂, unused, -⟩ :=
    addTarget_onlyIf _ ok₂
  let a : Added := ⟨d₁.cfg.key, d₁.cfg.before.govProgram, d₁.cfg.before.govRealm, d₁.prop.before.proposalId,
    d₁.prop.before.targetKey, d₁.prop.key, d₁.target.key⟩
  have next : Reached entry dep d₁.committed := reached_after reached (.entry stepped₁.2 (.nil _))
  have start : Held a dep.progId d₁.committed := (added_held reached stepped₁ first).1
  have held := held_history a dep _ _ between path next start
  have before : d₂.cfg.before = configAt d₂.c a.cfg := by
    show IncentiveConfig.readBytes (d₂.c.acctOrEmpty d₂.cfg.key).data = _
    rw [← sameCfg]
    rfl
  have isProp₂ : IsGovProposal d₂.c a.gov d₂.prop.key := by
    obtain ⟨-, -, -, -, -, -, -, -, -, ⟨owner₂, size₂, live₂, magic₂, -⟩, -⟩ := addTarget_onlyIf _ ok₂
    change d₂.prop.old.owner = d₂.cfg.before.govProgram at owner₂
    rw [before, held.gov] at owner₂
    exact ⟨live₂, owner₂, size₂, magic₂⟩
  change d₂.prop.before.realm = d₂.cfg.before.govRealm at realm₂
  rw [before, held.realm] at realm₂
  have one : d₂.prop.key = a.prop := held.only _ isProp₂ realm₂ sameNumber.symm
  change d₂.prop.before.passed = PASSED at passed₂
  have now : d₂.prop.before = govProposalAt d₂.c a.prop := by rw [← one]; rfl
  rw [now] at passed₂
  obtain ⟨still, -⟩ := held.target.resolve_left (by rw [passed₂]; decide)
  have key : d₂.target.key = a.target := by
    change AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d₁.cfg.key ++ pubkeyToBytes d₁.rewarded.key)
      d₁.pid d₁.target.key at at₁
    change AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d₂.cfg.key ++ pubkeyToBytes d₂.rewarded.key)
      d₂.pid d₂.target.key at at₂
    change d₁.rewarded.key = d₁.prop.before.targetKey at rewarded₁
    change d₂.rewarded.key = d₂.prop.before.targetKey at rewarded₂
    rw [now, held.named] at rewarded₂
    rw [← sameCfg, rewarded₂, show a.named = d₁.rewarded.key from rewarded₁.symm, stepped₂.1, ← stepped₁.1] at at₂
    exact AtCanonical.unique at₂ at₁
  rw [← key] at still
  have owner' : (d₂.c.acctOrEmpty d₂.target.key).owner = systemProgId := unused.1
  exact reached.2.1 (still.2.1.symm.trans owner')

/-! ### With Percolator's Governance -/

/-- Governance keeps its two rules across `path`, whose steps it sees. -/
theorem keepsAlong (gov : Deployment) {c c' : Chain} (onChain : Percolator.Governance.Audit.OnChain gov c)
    {seen : List TxEntry} (path : HistoryPath (EntryStep gov) c seen c') : GovernanceKeeps gov.progId c c' :=
  percolatorGovernanceKeeps gov c c' onChain ⟨seen, path⟩

theorem onChain_after {gov : Deployment} {c c' : Chain} (onChain : Percolator.Governance.Audit.OnChain gov c)
    {seen : List TxEntry} (path : HistoryPath (EntryStep gov) c seen c') :
    Percolator.Governance.Audit.OnChain gov c' := by
  obtain ⟨⟨entry, ne, c₀, history, fresh, before⟩, other⟩ := onChain
  exact ⟨⟨entry, ne, c₀, _, fresh, path_append before path⟩, other⟩

theorem JoinedStep.governanceSees {inc gov : Deployment} {c c' : Chain} {e : TxEntry}
    (step : JoinedStep inc gov c e c') : ∃ seen, HistoryPath (EntryStep gov) c seen c' := by
  cases step with
  | incentives _ forGov => exact forGov.path
  | governance run _ => exact ⟨_, .entry run (.nil _)⟩
  | third _ forGov => exact forGov.path

/-- A joined history is a history of this program across whose steps Governance keeps its rules. -/
theorem governed (inc gov : Deployment) {c c' : Chain} {between : List TxEntry}
    (path : HistoryPath (JoinedStep inc gov) c between c') (onChain : Percolator.Governance.Audit.OnChain gov c) :
    HistoryPath (GovernedStep inc gov.progId) c between c' := by
  induction path with
  | nil => exact .nil _
  | entry step _ ih =>
    obtain ⟨_, way⟩ := step.governanceSees
    refine .entry ⟨?_, keepsAlong gov onChain way⟩ (ih (onChain_after onChain way))
    cases step with
    | incentives run _ => exact .inl run
    | governance _ forInc => exact .inr forInc
    | third forInc _ => exact .inr forInc
  | reap _ ih => exact .reap (ih (onChain_after onChain (.reap (.nil _))))
  | time slot accts _ ih => exact .time slot accts (ih (onChain_after onChain (.time slot accts (.nil _))))

/-- A path of both programs is a path of each. -/
theorem joinedSees {inc gov : Deployment} {c c' : Chain} {es : List TxEntry}
    (path : HistoryPath (JoinedStep inc gov) c es c') :
    (∃ seen, HistoryPath (EntryStep inc) c seen c') ∧ ∃ seen, HistoryPath (EntryStep gov) c seen c' := by
  induction path with
  | nil => exact ⟨⟨_, .nil _⟩, ⟨_, .nil _⟩⟩
  | entry step _ ih =>
    obtain ⟨⟨_, i⟩, ⟨_, g⟩⟩ := ih
    obtain ⟨_, gs⟩ := step.governanceSees
    refine ⟨?_, ⟨_, path_append gs g⟩⟩
    cases step with
    | incentives run _ => exact ⟨_, .entry run i⟩
    | governance _ forInc =>
      obtain ⟨_, p⟩ := forInc.path
      exact ⟨_, path_append p i⟩
    | third forInc _ =>
      obtain ⟨_, p⟩ := forInc.path
      exact ⟨_, path_append p i⟩
  | reap _ ih =>
    obtain ⟨⟨_, i⟩, ⟨_, g⟩⟩ := ih
    exact ⟨⟨_, .reap i⟩, ⟨_, .reap g⟩⟩
  | time slot accts _ ih =>
    obtain ⟨⟨_, i⟩, ⟨_, g⟩⟩ := ih
    exact ⟨⟨_, .time slot accts i⟩, ⟨_, .time slot accts g⟩⟩

/-! ### A step that pays or makes an account, as strangers see it -/

/-- One instruction of `q` that spends System accounts and gives new ones to itself is, for another program, a
System instruction and then one of `q`. -/
theorem strangers_of_creation (dep : Deployment) (q : Pubkey) (c c' : Chain) (other : q ≠ dep.progId)
    (notSystem : dep.progId ≠ systemProgId) (qSystem : q ≠ systemProgId) (qToken : q ≠ splTokenProgId)
    (clock : c' = { c with accts := c'.accts, keysConsistent := c'.keysConsistent })
    (changes : ∀ k, c'.accts k = c.accts k ∨
      ((c.acctOrEmpty k).owner = q ∧ (c'.acctOrEmpty k).owner = q) ∨
      ((c.acctOrEmpty k).owner = systemProgId ∧
        ((c'.acctOrEmpty k).owner = systemProgId ∨ (c'.acctOrEmpty k).owner = q))) :
    Strangers dep c c' := by
  let blank : ChainAcct → ChainAcct := fun x => { x with data := LeanSVM.Svm.WitnessKit.mkZeroBytes x.data.size }
  let accts : Pubkey → Option ChainAcct := fun k =>
    if (c'.acctOrEmpty k).owner = q ∧ (c.acctOrEmpty k).owner ≠ q then (c'.accts k).map blank
    else if (c.acctOrEmpty k).owner = q then c.accts k else c'.accts k
  have keys : ∀ k a, accts k = some a → a.key = k := by
    intro k a has
    simp only [accts] at has
    split at has
    · obtain ⟨x, was, rfl⟩ := Option.map_eq_some_iff.mp has
      exact c'.keysConsistent k x was
    split at has
    · exact c.keysConsistent k a has
    · exact c'.keysConsistent k a has
  let mid : Chain := { c with accts, keysConsistent := keys }
  have of : ∀ (d : Chain) k a, d.accts k = some a → d.acctOrEmpty k = a := fun d k a h => by
    simp only [Chain.acctOrEmpty, h]
  have first : AgaveExternalIxStep systemProgId dep.isOffCurve dep.isProgPda dep.userSigns c mid := by
    refine ⟨Nat.le_refl _, fun k a had foreign => ?_, fun target k b ne before has owned i inside => ?_,
      fun token => absurd token (by decide)⟩
    · refine ⟨a.lamports, Nat.le_refl _, ?_⟩
      show accts k = some a
      have was := of c k a had
      by_cases mine : a.owner = q
      · simp only [accts, was, mine, ne_eq, not_true_eq_false, and_false, ite_false, ite_true]
        exact had
      · rcases changes k with same | ⟨h, -⟩ | ⟨h, -⟩
        · have new : c'.acctOrEmpty k = a := by rw [← was]; unfold Chain.acctOrEmpty; rw [same]
          simp only [accts, was, new, mine, false_and, ite_false]
          exact same.trans had
        · exact absurd (was ▸ h) mine
        · exact absurd (was ▸ h) foreign
    · change accts k = some b at has
      simp only [accts] at has
      split at has
      · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp has
        exact LeanSVM.Svm.WitnessKit.byteArrayRead_mkZeroBytes _ _
      rename_i notNew
      split at has
      · rcases before with none_ | ⟨y, was, not_⟩
        · exact nomatch none_.symm.trans has
        · exact absurd (Option.some.inj (was.symm.trans has) ▸ owned) not_
      · rename_i notMine
        have new := of c' k b has
        rcases changes k with same | ⟨h, -⟩ | ⟨-, h | h⟩
        · rw [same] at has
          rcases before with none_ | ⟨y, was, not_⟩
          · exact nomatch none_.symm.trans has
          · exact absurd (Option.some.inj (was.symm.trans has) ▸ owned) not_
        · exact absurd h notMine
        · exact absurd (owned.symm.trans (new ▸ h)) ne
        · exact absurd ⟨h, notMine⟩ notNew
  have second : AgaveExternalIxStep q dep.isOffCurve dep.isProgPda dep.userSigns mid c' := by
    refine ⟨Nat.le_of_eq (congrArg (fun x : Chain => x.slot.toNat) clock).symm, fun k a had foreign => ?_,
      fun target k b ne before has owned i _ => ?_, fun token => absurd token qToken⟩
    · refine ⟨a.lamports, Nat.le_refl _, ?_⟩
      change accts k = some a at had
      show c'.accts k = some a
      simp only [accts] at had
      split at had
      · rename_i new
        obtain ⟨x, was, rfl⟩ := Option.map_eq_some_iff.mp had
        exact absurd (of c' k x was ▸ new.1) foreign
      split at had
      · rename_i mine
        exact absurd (of c k a had ▸ mine) foreign
      · exact had
    · exfalso
      have same : accts k = some b := by
        have new := of c' k b has
        simp only [accts, new, owned, ne, false_and, ite_false]
        split
        · rename_i mine
          rcases changes k with same | ⟨-, h⟩ | ⟨h, -⟩
          · exact same.symm.trans has
          · exact absurd (owned.symm.trans (new ▸ h)) ne
          · exact absurd (mine.symm.trans h) qSystem
        · exact has
      rcases before with none_ | ⟨y, was, not_⟩
      · exact nomatch none_.symm.trans same
      · exact not_ (Option.some.inj (was.symm.trans same) ▸ owned)
  refine .step (c' := mid) (.other notSystem.symm first rfl) (.step (.other other second ?_) (.nil _))
  exact clock

#print axioms percolatorGovernanceKeeps
#print axioms oneTarget_of_keeps

end Percolator.Incentives
