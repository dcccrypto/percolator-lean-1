import Percolator.Incentives.Proofs.Twice
import Percolator.Incentives.Proofs.UsedOnce

/-!
# Percolator.Incentives.Proofs.AddedKept

`AddedUntilStart`: until an added target starts, only its own veto touches its record. `Held` of `TargetOnce` says that
the number which the target waits for is the number of the proposal that added it and of no other.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

theorem governed_path {dep : Deployment} {gov : Pubkey} {c c' : Chain} {history : List TxEntry}
    (path : HistoryPath (GovernedStep dep gov) c history c') : ∃ seen, HistoryPath (EntryStep dep) c seen c' := by
  induction path with
  | nil => exact ⟨_, .nil _⟩
  | entry step _ ih =>
    obtain ⟨_, rest⟩ := ih
    rcases step with ⟨one | row, -⟩
    · exact ⟨_, .entry one rest⟩
    · obtain ⟨_, way⟩ := row.path
      exact ⟨_, path_append way rest⟩
  | reap _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .reap rest⟩
  | time slot accts _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .time slot accts rest⟩

/-- The number of the epoch does not fall. -/
theorem epoch_grows {dep : Deployment} {c c' : Chain} {history : List TxEntry} {cfg : Pubkey}
    (reached : Reached entry dep c) (path : HistoryPath (EntryStep dep) c history c')
    (record : IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG) :
    epochAt (configAt c cfg) c.slot ≤ epochAt (configAt c' cfg) c'.slot := by
  have fixed := (scheduleFixed dep c c' history cfg reached path record).2
  have genesis : (configAt c' cfg).genesisSlot = (configAt c cfg).genesisSlot :=
    (congrArg IncentiveConfig.genesisSlot fixed :)
  have len : (configAt c' cfg).epochLenSlots = (configAt c cfg).epochLenSlots :=
    (congrArg IncentiveConfig.epochLenSlots fixed :)
  unfold epochAt
  rw [genesis, len]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (path_slot path) _)

/-- One instruction of the program or of another one leaves the record of a target that has not started. -/
theorem added_step (a : Added) (dep : Deployment) (c c' : Chain) (e : TxEntry) (reached : Reached entry dep c)
    (step : EntryStep dep c e c') (held : Held a dep.progId c) (there : TargetIn c dep.progId a.target)
    (mine : (targetAt c a.target).cfg = a.cfg) (idle : (targetAt c a.target).activeWeight = 0)
    (number : (targetAt c a.target).pendingPropId = a.number) (kept : ¬VetoesTarget a.target e)
    (soon : epochAt (configAt c a.cfg) c.slot < (targetAt c a.target).pendingActivateEpoch.toNat) :
    TargetIn c' dep.progId a.target ∧ targetAt c' a.target = targetAt c a.target := by
  refine step_lives (Q := fun data => IncentiveTarget.readBytes data = targetAt c a.target) dep reached.1 reached.2.1
    c c' e step a.target kept ?_ ?_ ?_ there rfl
  · intro d at_ _ ok _ was
    exfalso
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, of, -, -, -, -, begun⟩ :=
      applyWeight_onlyIf d ok
    have old : d.target.before = targetAt c a.target := was
    have config : d.cfg.key = a.cfg := by rw [← of, old]; exact mine
    have before : d.cfg.before = configAt c a.cfg := by
      show IncentiveConfig.readBytes (d.c.acctOrEmpty d.cfg.key).data = _
      rw [at_, config]
      rfl
    rw [old, before, at_, idle] at begun
    rcases begun with some_ | begun
    · exact absurd some_ (by decide)
    · exact Nat.not_lt.mpr begun soon
  · intro d at_ _ ok _ was
    exfalso
    obtain ⟨-, -, -, ⟨-, -, owner, size, live, magic, realm, -, kind, -, -⟩, ⟨-, -, of, -, same, -⟩, -⟩ :=
      vetoWeight_onlyIf d ok
    have old : d.target.before = targetAt c a.target := was
    have config : d.cfg.key = a.cfg := by rw [← of, old]; exact mine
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
    rw [prop] at magic realm kind same
    rw [before, held.realm] at realm
    rw [old, number] at same
    have one : d.prop.key = a.prop := held.only _ ⟨live, owner, size, magic⟩ realm same.symm
    rw [one, held.kind] at kind
    exact weight_not_add kind.symm
  · intro d at_ _ ok _ was
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, of, -, -, -, -, now, -⟩ := openPool_onlyIf d ok
    have old : d.target.before = targetAt c a.target := was
    have config : d.cfg.key = a.cfg := by rw [← of, old]; exact mine
    have before : d.cfg.before = configAt c a.cfg := by
      show IncentiveConfig.readBytes (d.c.acctOrEmpty d.cfg.key).data = _
      rw [at_, config]
      rfl
    have early : ¬d.Due := by
      intro ⟨_, due⟩
      rw [now, old, before, at_] at due
      exact Nat.not_lt.mpr due soon
    exact ((openPool_settles d ok).2.1 early).1.trans was

theorem added_kept (a : Added) (dep : Deployment) (c c' : Chain) (history : List TxEntry)
    (path : HistoryPath (GovernedStep dep a.gov) c history c') (reached : Reached entry dep c)
    (held : Held a dep.progId c) (there : TargetIn c dep.progId a.target)
    (mine : (targetAt c a.target).cfg = a.cfg) (idle : (targetAt c a.target).activeWeight = 0)
    (number : (targetAt c a.target).pendingPropId = a.number) (kept : ∀ e ∈ history, ¬VetoesTarget a.target e)
    (soon : epochAt (configAt c' a.cfg) c'.slot < (targetAt c a.target).pendingActivateEpoch.toNat) :
    TargetIn c' dep.progId a.target ∧ targetAt c' a.target = targetAt c a.target := by
  induction path with
  | nil => exact ⟨there, rfl⟩
  | @entry b b' _ e _ step rest ih =>
    have next : Held a dep.progId b' ∧ Reached entry dep b' ∧ TargetIn b' dep.progId a.target ∧
        targetAt b' a.target = targetAt b a.target := by
      obtain ⟨_, whole⟩ := governed_path (.entry step rest)
      have early := Nat.lt_of_le_of_lt (epoch_grows reached whole held.config) soon
      rcases step with ⟨one | row, keeps⟩
      · exact ⟨held_step a dep _ _ _ reached one keeps held, reached_after reached (.entry one (.nil _)),
          added_step a dep b b' e reached one held there mine idle number (kept e List.mem_cons_self) early⟩
      · obtain ⟨_, way⟩ := row.path
        have target := row.record there
        exact ⟨held_strangers a dep _ _ row keeps held, reached_after reached way, target.1,
          congrArg IncentiveTarget.readBytes target.2⟩
    obtain ⟨held', reached', there', same⟩ := next
    rw [← same] at mine idle number soon ⊢
    exact ih reached' held' there' mine idle number (fun x listed => kept x (List.mem_cons_of_mem _ listed)) soon
  | @reap b _ _ _ ih =>
    have live : ∀ k, (b.acctOrEmpty k).lamports ≠ 0 →
        (reapZeroLamportAccounts b).acctOrEmpty k = b.acctOrEmpty k := by
      intro k live
      cases had : b.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, had]) live
      | some x =>
        have old : b.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, had]
        have still := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ live⟩
        rw [old]
        simp only [Chain.acctOrEmpty, still]
    have back : ∀ k, ((reapZeroLamportAccounts b).acctOrEmpty k).lamports ≠ 0 →
        (reapZeroLamportAccounts b).acctOrEmpty k = b.acctOrEmpty k := by
      intro k live
      cases had : (reapZeroLamportAccounts b).accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, had]) live
      | some x =>
        obtain ⟨was, -⟩ := reapZeroLamportAccounts_accts_some.mp had
        simp only [Chain.acctOrEmpty, had, was]
    have account := live _ there.1
    have same : targetAt (reapZeroLamportAccounts b) a.target = targetAt b a.target := by
      unfold targetAt
      rw [account]
    have there' : TargetIn (reapZeroLamportAccounts b) dep.progId a.target := by
      unfold TargetIn
      rw [account]
      exact there
    rw [← same] at mine idle number soon ⊢
    exact ih (reached_after reached (.reap (.nil _))) (held_same a _ _ _ live back held) there' mine idle number kept
      soon
  | @time b d _ _ slot accts _ ih =>
    have all : ∀ k, d.acctOrEmpty k = b.acctOrEmpty k := fun k => by simp only [Chain.acctOrEmpty, accts]
    have same : targetAt d a.target = targetAt b a.target := by
      unfold targetAt
      rw [all]
    have there' : TargetIn d dep.progId a.target := by
      unfold TargetIn
      rw [all]
      exact there
    rw [← same] at mine idle number soon ⊢
    exact ih (reached_after reached (.time slot accts (.nil _)))
      (held_same a _ _ _ (fun k _ => all k) (fun k _ => all k) held) there' mine idle number kept soon

theorem addedUntilStart : AddedUntilStart := by
  intro inc gov d c' between reached onChain joined names path kept
  have stepped : Stepped inc d := by
    obtain ⟨program, step⟩ := joined
    cases step with
    | incentives one _ => exact ⟨program, one⟩
  obtain ⟨_, gone⟩ := (joinedSees (.entry joined.2 (.nil _))).2
  have first : GovernanceKeeps d.cfg.before.govProgram d.c d.committed := by
    rw [names]
    exact keepsAlong gov onChain gone
  have way : HistoryPath (GovernedStep inc (addedBy d).gov) d.committed between c' := by
    change HistoryPath (GovernedStep inc d.cfg.before.govProgram) _ _ _
    rw [names]
    exact governed inc gov path (onChain_after onChain gone)
  obtain ⟨held, there, mine, idle, number⟩ := added_held reached stepped first
  intro added soon
  obtain ⟨still, same⟩ := added_kept (addedBy d) inc _ _ between way
    (reached_after reached (.entry stepped.2 (.nil _))) held there mine idle number kept soon
  exact ⟨still, same, idle, number⟩

#print axioms addedUntilStart

end Percolator.Incentives
