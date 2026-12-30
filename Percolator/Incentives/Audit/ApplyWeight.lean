import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.ApplyWeight

The promises of op 12: anybody can apply a passed proposal for a new weight of a target, once, before it expires. The
payer pays for the mark that stops a second apply.

A proposal reserves nothing when it passes. When two passed proposals need the same room below 100%, the one that is
applied first gets it, so the caller picks, not the vote. The other can be applied only if room is freed before it
expires. Voters avoid this by passing a reduction first and waiting until its weight has left the reserve.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call ApplyWeight accounts WeightApplyAcc entry entry opcode 12 records cfg : IncentiveConfig, prop : GovProposal,
  applied : AppliedProposal, target : IncentiveTarget

/-- A proposal never replaces one with a higher number (the last line but one of `Allowed`): the voters' later word stands. The
number stays when the weight takes force. A veto sets it to 0 again, so an older passed proposal can be applied after
the veto of a newer one. An equal number that is not 0 is the same proposal, which the mark stops; 0 stands both for
nothing pending and for the realm's first proposal. A later passed proposal replaces one that is still pending, which
then never takes force.

One plan is not replaced (the last line): that of a target without a weight in force. It has to start first, or be
vetoed. So whoever added a target cannot take the realm's veto away with a second vote (`AddedUntilStart` in
Percolator/Incentives/Audit/History.lean). A target that was cut to 0 waits in the same way for its next weight. -/
def ApplyWeight.Allowed (d : ApplyWeight) : Prop :=
  let c := d.cfg.before
  let p := d.prop.before
  let t := d.target.before
  let now := epochAt c d.c.slot
  let held := reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch
  let held' := reserved (inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch now) p.newValue
    (UInt64.ofNat (now + c.activationDelayEpochs.toNat))
  d.Distinct ∧ d.metas.length = 6 ∧ d.ix.size = 1 ∧ d.sys.key = systemProgId ∧ d.cfg.writable ∧ d.applied.writable ∧
  d.payer.signed ∧ d.payer.writable ∧ IsRecord d.cfg.old d.pid IncentiveConfig.size CONFIG ∧
  Passed d.cfg d.prop d.c.slot ∧
  AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.prop.key) d.pid d.applied.key ∧
  Unused d.applied ∧
  1 ≤ c.activationDelayEpochs.toNat ∧ 0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ d.c.slot.toNat ∧
  applyDeadline c p < 2 ^ 64 ∧ now + c.activationDelayEpochs.toNat < 2 ^ 64 ∧
  p.actionKind = SET_WEIGHT ∧ p.newValue.toNat ≤ FULL ∧ d.target.writable ∧
  IsRecord d.target.old d.pid IncentiveTarget.size TARGET ∧ t.cfg = d.cfg.key ∧ d.target.key = p.targetKey ∧
  held ≤ c.weightReserve.toNat ∧ c.weightReserve.toNat - held + held' ≤ FULL ∧ t.pendingPropId ≤ p.proposalId ∧
  (0 < t.activeWeight.toNat ∨ t.pendingActivateEpoch.toNat ≤ now)

def ApplyWeight.OnlyIf : Prop := ∀ d : ApplyWeight, d.ok → d.Allowed
/-- That the payer can pay the rent is asked here only: a success shows that they paid. -/
def ApplyWeight.Works : Prop := ∀ d : ApplyWeight, d.applied.old.executable = false →
  d.payer.old.executable = false → UsualRent d.c.rent →
  CanPay d.payer (missing d.c.rent d.applied AppliedProposal.size) → d.Allowed → d.ok

/-- The mark is what stops a second apply: it was unused, it stays, and it can be closed only when the proposal has
expired. -/
def ApplyWeight.Marks : Prop := ∀ d : ApplyWeight, d.ok →
  New d.c.rent d.pid AppliedProposal.size d.applied ∧ d.applied.Survives ∧
  byteArrayReadU32 d.applied.new.data 0 = MARKER ∧ d.applied.after.cfg = d.cfg.key ∧
  d.applied.after.proposalKey = d.prop.key ∧ d.applied.after.proposalId = d.prop.before.proposalId ∧
  d.applied.after.closeSlot.toNat = applyDeadline d.cfg.before d.prop.before ∧
  d.applied.after.payer = d.payer.key

/-- A new weight takes force `activationDelayEpochs ≥ 1` epochs from now, and the reserve follows it. The record may
then give another weight for the previous epoch than was in force in it. Nothing reads that: a pool takes the weight of
its own epoch when it opens. -/
def ApplyWeight.Weight : Prop := ∀ d : ApplyWeight, d.ok →
  let c := d.cfg.before
  let t := d.target.before
  let t' := d.target.after
  let now := epochAt c d.c.slot
  t'.activeWeight = inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch now ∧
  t'.pendingWeight = d.prop.before.newValue ∧ t'.pendingActivateEpoch.toNat = now + c.activationDelayEpochs.toNat ∧
  t' = { t with activeWeight := t'.activeWeight, pendingWeight := t'.pendingWeight,
                pendingActivateEpoch := t'.pendingActivateEpoch, pendingPropId := d.prop.before.proposalId } ∧
  d.cfg.after.weightReserve.toNat + reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch =
    c.weightReserve.toNat + reserved t'.activeWeight t'.pendingWeight t'.pendingActivateEpoch ∧
  d.cfg.after = { c with weightReserve := d.cfg.after.weightReserve } ∧
  d.cfg.OnlyDataChanges ∧ d.target.OnlyDataChanges ∧
  Paid d.payer (missing d.c.rent d.applied AppliedProposal.size) ∧
  d.OnlyChanges [d.cfg.key, d.applied.key, d.payer.key, d.target.key]

end Percolator.Incentives
