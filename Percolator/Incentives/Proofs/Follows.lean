import Percolator.Incentives.Audit.Calls
import Percolator.Incentives.Proofs.Calls
import Percolator.Incentives.Proofs.Epoch
import Percolator.Incentives.Proofs.EpochStep
import Percolator.Incentives.Proofs.PastEpoch

/-!
# Percolator.Incentives.Proofs.Follows

Sentences that are not on a page, because they follow from sentences that are. Each theorem `…_of` here takes those
sentences as its premises. Two also use what holds in every reached chain: that a record stays a record is said of an
instruction `d` that a transaction runs on a reached chain (`Reached`, `Stepped`), and `runningEpochAtItsRate_of` takes
from `EpochInv` that a pool's distributor is a config.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-! ### One op applies and one vetoes each kind of proposal -/

def OneOpPerKind : Prop :=
  (∀ d : ApplyRate, d.ok → d.prop.before.actionKind = SET_RATE) ∧
  (∀ d : ApplyWeight, d.ok → d.prop.before.actionKind = SET_WEIGHT) ∧
  (∀ d : AddTarget, d.ok → d.prop.before.actionKind = ADD_TARGET) ∧
  (∀ d : VetoRate, d.ok → d.prop.before.actionKind = SET_RATE) ∧
  (∀ d : VetoWeight, d.ok → d.prop.before.actionKind = SET_WEIGHT) ∧
  (∀ d : VetoAdd, d.ok → d.prop.before.actionKind = ADD_TARGET)

theorem oneOpPerKind_of (rate : ∀ d : ApplyRate, d.ok → d.Allowed) (weight : ∀ d : ApplyWeight, d.ok → d.Allowed)
    (add : ∀ d : AddTarget, d.ok → d.Allowed) (vetoRate : VetoRate.WhoCan) (vetoWeight : VetoWeight.WhoCan)
    (vetoAdd : VetoAdd.WhoCan) : OneOpPerKind := by
  refine ⟨fun d h => ?_, fun d h => ?_, fun d h => ?_, fun d h => ?_, fun d h => ?_, fun d h => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kind, _⟩ := rate d h
    exact kind
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kind, _⟩ := weight d h
    exact kind
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, kind, _⟩ := add d h
    exact kind
  · obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, kind, _⟩, _⟩ := (vetoRate d).mp h
    exact kind
  · obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, kind, _⟩, _⟩ := (vetoWeight d).mp h
    exact kind
  · obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, kind, _⟩, _⟩ := (vetoAdd d).mp h
    exact kind

theorem oneOpPerKind : OneOpPerKind :=
  oneOpPerKind_of applyRate_onlyIf applyWeight_onlyIf addTarget_onlyIf vetoRate_whoCan vetoWeight_whoCan
    vetoAdd_whoCan

/-! ### A later proposal replaces, an older one never -/

def ApplyRate.NeverOlder : Prop := ∀ d : ApplyRate, d.ok →
  d.cfg.before.pendingMintPropId ≤ d.cfg.after.pendingMintPropId

def ApplyRate.Replaces : Prop := ∀ d : ApplyRate, d.ok →
  epochAt d.cfg.before d.c.slot < d.cfg.before.pendingMintActivateEpoch.toNat →
  d.cfg.after.activeMintBps = d.cfg.before.activeMintBps ∧
  d.cfg.after.pendingMintPropId = d.prop.before.proposalId

def ApplyWeight.NeverOlder : Prop := ∀ d : ApplyWeight, d.ok →
  d.target.before.pendingPropId ≤ d.target.after.pendingPropId

def ApplyWeight.Replaces : Prop := ∀ d : ApplyWeight, d.ok →
  epochAt d.cfg.before d.c.slot < d.target.before.pendingActivateEpoch.toNat →
  d.target.after.activeWeight = d.target.before.activeWeight ∧
  d.target.after.pendingPropId = d.prop.before.proposalId

theorem applyRate_neverOlder_of (only : ∀ d : ApplyRate, d.ok → d.Allowed) (rate : ApplyRate.Rate) :
    ApplyRate.NeverOlder := fun d h => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, newer⟩ := only d h
  obtain ⟨_, _, _, after, _⟩ := rate d h
  rw [after]
  exact newer

theorem applyRate_replaces_of (rate : ApplyRate.Rate) : ApplyRate.Replaces := fun d h pending => by
  obtain ⟨active, _, _, after, _⟩ := rate d h
  refine ⟨?_, by rw [after]⟩
  rw [active]
  unfold inForce
  exact ite_eq_right fun later => Nat.not_le.mpr pending later.2

theorem applyWeight_neverOlder_of (only : ∀ d : ApplyWeight, d.ok → d.Allowed) (weight : ApplyWeight.Weight) :
    ApplyWeight.NeverOlder := fun d h => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, newer, _⟩ := only d h
  obtain ⟨_, _, _, after, _⟩ := weight d h
  rw [after]
  exact newer

theorem applyWeight_replaces_of (weight : ApplyWeight.Weight) : ApplyWeight.Replaces := fun d h pending => by
  obtain ⟨active, _, _, after, _⟩ := weight d h
  refine ⟨?_, by rw [after]⟩
  rw [active]
  unfold inForce
  exact ite_eq_right fun later => Nat.not_le.mpr pending later.2

theorem applyRate_neverOlder : ApplyRate.NeverOlder := applyRate_neverOlder_of applyRate_onlyIf applyRate_rate
theorem applyRate_replaces : ApplyRate.Replaces := applyRate_replaces_of applyRate_rate
theorem applyWeight_neverOlder : ApplyWeight.NeverOlder :=
  applyWeight_neverOlder_of applyWeight_onlyIf applyWeight_weight
theorem applyWeight_replaces : ApplyWeight.Replaces := applyWeight_replaces_of applyWeight_weight

/-! ### A record stays a record

`ScheduleFixed`, `TargetClosedOnlyByVeto` and `PoolsKept` say so over histories. So this is said of the instructions of
a history: of one that no history reaches nothing is said. -/

section
variable {op : UInt8} {n : Nat} {dep : Deployment} {d : Attempt entry op n}

private theorem tagged (ok : d.ok) {k : Pubkey} {size : UInt64} {tag : UInt32}
    (live : (d.after.acctOrEmpty k).lamports ≠ 0)
    (stays : IsRecord (d.committed.acctOrEmpty k) dep.progId size tag) :
    byteArrayReadU32 (d.after.acctOrEmpty k).data 0 = tag := by
  rw [d.after_survivor ok live]
  exact stays.2.2.2

private theorem live_of {R : Type} {a : AttemptAccount R} (only : a.OnlyDataChanges) : a.new.lamports ≠ 0 := by
  rw [only.2.1]
  exact only.1

theorem config_stays (fixed : ScheduleFixed) (reached : Reached entry dep d.c) (step : Stepped dep d) (ok : d.ok)
    {cfg : AttemptAccount IncentiveConfig}
    (record : IsRecord (d.c.acctOrEmpty cfg.key) d.pid IncentiveConfig.size CONFIG)
    (only : cfg.OnlyDataChanges) (same : cfg.new = d.after.acctOrEmpty cfg.key) :
    byteArrayReadU32 cfg.new.data 0 = CONFIG := by
  have kept := (fixed dep d.c d.committed _ cfg.key reached (.entry step.2 (.nil _)) (step.1 ▸ record)).1
  rw [same]
  exact tagged ok (same ▸ live_of only) kept

theorem pool_stays (kept : PoolsKept) (reached : Reached entry dep d.c) (step : Stepped dep d) (ok : d.ok)
    {pool : AttemptAccount EpochPool} (record : IsRecord (d.c.acctOrEmpty pool.key) d.pid EpochPool.size POOL)
    (only : pool.OnlyDataChanges) (same : pool.new = d.after.acctOrEmpty pool.key) :
    byteArrayReadU32 pool.new.data 0 = POOL := by
  have stays := (kept dep d.c d.committed _ pool.key reached (.entry step.2 (.nil _)) (step.1 ▸ record)).1
  rw [same]
  exact tagged ok (same ▸ live_of only) stays

theorem target_stays (closed : TargetClosedOnlyByVeto) (reached : Reached entry dep d.c) (step : Stepped dep d)
    (ok : d.ok) (not_veto : op ≠ 11) {target : AttemptAccount IncentiveTarget}
    (record : IsRecord (d.c.acctOrEmpty target.key) d.pid IncentiveTarget.size TARGET)
    (only : target.OnlyDataChanges) (same : target.new = d.after.acctOrEmpty target.key) :
    byteArrayReadU32 target.new.data 0 = TARGET := by
  have stays := closed dep d.c d.committed _ target.key reached (.entry step.2 (.nil _)) (step.1 ▸ record)
    (fun e listed veto => by
      cases List.mem_singleton.mp listed
      obtain ⟨_, _, _, _, is, eleven, _⟩ := veto
      cases is
      exact not_veto (d.opcode.2.symm.trans eleven))
  rw [same]
  exact tagged ok (same ▸ live_of only) stays

end

theorem applyRate_keeps_of (fixed : ScheduleFixed) (only : ∀ d : ApplyRate, d.ok → d.Allowed)
    (effect : ApplyRate.Rate)
    {dep : Deployment} (d : ApplyRate) (reached : Reached entry dep d.c) (step : Stepped dep d) (ok : d.ok) :
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
  obtain ⟨_, _, _, _, _, _, _, _, record, _⟩ := only d ok
  obtain ⟨_, _, _, _, data, _⟩ := effect d ok
  exact config_stays fixed reached step ok record data rfl

theorem applyWeight_keeps_of (fixed : ScheduleFixed) (closed : TargetClosedOnlyByVeto)
    (only : ∀ d : ApplyWeight, d.ok → d.Allowed) (effect : ApplyWeight.Weight)
    {dep : Deployment} (d : ApplyWeight) (reached : Reached entry dep d.c) (step : Stepped dep d) (ok : d.ok) :
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG ∧ byteArrayReadU32 d.target.new.data 0 = TARGET := by
  obtain ⟨_, _, _, _, _, _, _, _, record, _, _, _, _, _, _, _, _, _, _, _, held, _⟩ := only d ok
  obtain ⟨_, _, _, _, _, _, data, targetData, _⟩ := effect d ok
  exact ⟨config_stays fixed reached step ok record data rfl,
    target_stays closed reached step ok (by decide) held targetData rfl⟩

theorem addTarget_keeps_of (fixed : ScheduleFixed) (only : ∀ d : AddTarget, d.ok → d.Allowed)
    (effect : AddTarget.Effect)
    {dep : Deployment} (d : AddTarget) (reached : Reached entry dep d.c) (step : Stepped dep d) (ok : d.ok) :
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
  obtain ⟨_, _, _, _, _, _, _, _, record, _⟩ := only d ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, data, _⟩ := effect d ok
  exact config_stays fixed reached step ok record data rfl

theorem vetoRate_keeps_of (fixed : ScheduleFixed) (who : VetoRate.WhoCan) (effect : VetoRate.Effect)
    {dep : Deployment} (d : VetoRate) (reached : Reached entry dep d.c) (step : Stepped dep d) (ok : d.ok) :
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
  obtain ⟨_, _, _, ⟨_, record, _⟩, _⟩ := (who d).mp ok
  obtain ⟨_, data, _⟩ := effect d ok
  exact config_stays fixed reached step ok record data rfl

theorem vetoWeight_keeps_of (fixed : ScheduleFixed) (closed : TargetClosedOnlyByVeto)
    (who : VetoWeight.WhoCan) (effect : VetoWeight.Effect)
    {dep : Deployment} (d : VetoWeight) (reached : Reached entry dep d.c) (step : Stepped dep d) (ok : d.ok) :
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG ∧ byteArrayReadU32 d.target.new.data 0 = TARGET := by
  obtain ⟨_, _, _, ⟨_, record, _⟩, ⟨_, held, _⟩, _⟩ := (who d).mp ok
  obtain ⟨_, _, _, data, targetData, _⟩ := effect d ok
  exact ⟨config_stays fixed reached step ok record data rfl,
    target_stays closed reached step ok (by decide) held targetData rfl⟩

theorem vetoAdd_keeps_of (fixed : ScheduleFixed) (who : VetoAdd.WhoCan) (effect : VetoAdd.Effect)
    {dep : Deployment} (d : VetoAdd) (reached : Reached entry dep d.c) (step : Stepped dep d) (ok : d.ok) :
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
  obtain ⟨_, _, _, ⟨_, record, _⟩, _⟩ := (who d).mp ok
  obtain ⟨_, _, _, _, _, _, data, _⟩ := effect d ok
  exact config_stays fixed reached step ok record data rfl

theorem claim_poolStays_of (kept : PoolsKept) (only : Claim.OnlyIf) (effect : Claim.Effect)
    {dep : Deployment} (d : Claim) (reached : Reached entry dep d.c) (step : Stepped dep d) (ok : d.ok) :
    byteArrayReadU32 d.pool.new.data 0 = POOL := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, record, _⟩, _⟩ := only d ok
  obtain ⟨_, _, _, _, data, _⟩ := effect d ok
  exact pool_stays kept reached step ok record data rfl

theorem submit_poolStays_of (kept : PoolsKept) (who : Submit.WhoCan) (effect : Submit.Scores)
    {dep : Deployment} (d : Submit) (reached : Reached entry dep d.c) (step : Stepped dep d) (ok : d.ok) :
    byteArrayReadU32 d.pool.new.data 0 = POOL := by
  obtain ⟨_, _, _, _, _, _, ⟨_, record, _⟩, _⟩ := (who d).mp ok
  obtain ⟨_, _, data, _⟩ := effect d ok
  exact pool_stays kept reached step ok record data rfl

/-! ### The running epoch and the reserve -/

/-- That a pool's distributor is active is not a sentence, but a fact about reached chains (`EpochInv`). -/
theorem runningEpochAtItsRate_of (past : PastEpochAtItsRate) : RunningEpochAtItsRate := by
  intro dep c cfg epoch pools reached nodup here running
  cases pools with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons first rest =>
    obtain ⟨pool, mine, -⟩ := here first List.mem_cons_self
    have active := ((epochInv_of_reached dep c reached).pool first pool.2).config
    rw [show (poolAt c first).cfg = cfg from mine] at active
    exact past dep c c [] cfg epoch _ reached (.nil _)
      ⟨(epochInv_of_reached dep c reached).alive cfg (.inl (.inl active)), active⟩ running nodup here

theorem weightsWithinWhole_of (reserve : ReserveExact) : WeightsWithinWhole :=
  fun dep c cfg targets reached nodup record mine =>
    have all := reserve dep c cfg reached record
    ⟨all.2.1 targets ⟨nodup, mine⟩, all.1⟩

theorem reserveHeld_of (reserve : ReserveExact) : ReserveHeld := fun dep c cfg reached record => by
  obtain ⟨targets, ⟨nodup, mine⟩, sum⟩ := (reserve dep c cfg reached record).2.2
  exact ⟨targets, nodup, mine, sum⟩

/-! ### Which programs the claim calls -/

theorem claimCalls_of (effect : Claim.Effect) (only : Claim.OnlyIf) : ∀ d : Claim, d.ok → ∃ mint, d.calls = [mint] ∧
    mint.Is splTokenProgId [(d.mint.key, true, false), (d.dest.key, true, false), (d.auth.key, false, true)]
      (7 :: u64ToLeBytes (UInt64.ofNat d.payout)) ∧
    d.pool.before.totalMinted.toNat + d.payout ≤ d.pool.before.epochMintCap.toNat := fun d h => by
  obtain ⟨_, _, _, _, _, ⟨mint, one, is⟩, _⟩ := effect d h
  obtain ⟨⟨_, _, _, _, _, _, _, _, token, _⟩, _, _, _, _, cap⟩ := only d h
  exact ⟨mint, one, token ▸ is, cap⟩

end Percolator.Incentives

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.oneOpPerKind_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.applyRate_neverOlder_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.applyRate_replaces_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.applyWeight_neverOlder_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.applyWeight_replaces_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.applyRate_keeps_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.applyWeight_keeps_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.addTarget_keeps_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.vetoRate_keeps_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.vetoWeight_keeps_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.vetoAdd_keeps_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.claim_poolStays_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.submit_poolStays_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.runningEpochAtItsRate_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.weightsWithinWhole_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.reserveHeld_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.claimCalls_of"
