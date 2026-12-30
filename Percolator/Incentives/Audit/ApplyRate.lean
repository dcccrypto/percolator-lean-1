import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.ApplyRate

The promises of op 4: anybody can apply a passed proposal for a new rate, once, before it expires. The payer pays
for the mark that stops a second apply.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call ApplyRate accounts RateApplyAcc entry entry opcode 4 records cfg : IncentiveConfig, prop : GovProposal,
  applied : AppliedProposal

/-- A proposal never replaces one with a higher number (the last line of `Allowed`): the voters' later word stands.
The number stays when the value takes force. A veto sets it to 0 again, so an older passed proposal can be applied after
the veto of a newer one. An equal number that is not 0 is the same proposal, which the mark stops; 0 stands both for
nothing pending and for the realm's first proposal. A later passed proposal replaces one that is still pending, which
then never takes force. -/
def ApplyRate.Allowed (d : ApplyRate) : Prop :=
  let c := d.cfg.before
  let p := d.prop.before
  d.Distinct ∧ d.metas.length = 5 ∧ d.ix.size = 1 ∧ d.sys.key = systemProgId ∧ d.cfg.writable ∧ d.applied.writable ∧
  d.payer.signed ∧ d.payer.writable ∧ IsRecord d.cfg.old d.pid IncentiveConfig.size CONFIG ∧
  Passed d.cfg d.prop d.c.slot ∧
  AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.prop.key) d.pid d.applied.key ∧
  Unused d.applied ∧
  1 ≤ c.activationDelayEpochs.toNat ∧ 0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ d.c.slot.toNat ∧
  applyDeadline c p < 2 ^ 64 ∧ epochAt c d.c.slot + c.activationDelayEpochs.toNat < 2 ^ 64 ∧
  p.actionKind = SET_RATE ∧ p.newValue.toNat ≤ FULL ∧ c.pendingMintPropId ≤ p.proposalId

def ApplyRate.OnlyIf : Prop := ∀ d : ApplyRate, d.ok → d.Allowed
/-- That the payer can pay the rent is asked here only: a success shows that they paid. -/
def ApplyRate.Works : Prop := ∀ d : ApplyRate, d.applied.old.executable = false → d.payer.old.executable = false →
  UsualRent d.c.rent → CanPay d.payer (missing d.c.rent d.applied AppliedProposal.size) → d.Allowed → d.ok

/-- The mark is what stops a second apply: it was unused, it stays, and it can be closed only when the proposal has
expired. -/
def ApplyRate.Marks : Prop := ∀ d : ApplyRate, d.ok →
  New d.c.rent d.pid AppliedProposal.size d.applied ∧ d.applied.Survives ∧
  byteArrayReadU32 d.applied.new.data 0 = MARKER ∧ d.applied.after.cfg = d.cfg.key ∧
  d.applied.after.proposalKey = d.prop.key ∧ d.applied.after.proposalId = d.prop.before.proposalId ∧
  d.applied.after.closeSlot.toNat = applyDeadline d.cfg.before d.prop.before ∧
  d.applied.after.payer = d.payer.key

/-- A new rate takes force `activationDelayEpochs ≥ 2` epochs from now, never in a running epoch. The record may then
give another rate for the previous epoch than was in force in it. Nothing reads that: a pool takes the rate of its own
epoch when it opens. -/
def ApplyRate.Rate : Prop := ∀ d : ApplyRate, d.ok →
  let c := d.cfg.before
  let now := epochAt c d.c.slot
  let c' := d.cfg.after
  c'.activeMintBps = inForce c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch now ∧
  c'.pendingMintBps = d.prop.before.newValue ∧
  c'.pendingMintActivateEpoch.toNat = now + c.activationDelayEpochs.toNat ∧
  c' = { c with activeMintBps := c'.activeMintBps, pendingMintBps := c'.pendingMintBps,
                pendingMintActivateEpoch := c'.pendingMintActivateEpoch,
                pendingMintPropId := d.prop.before.proposalId } ∧
  d.cfg.OnlyDataChanges ∧ Paid d.payer (missing d.c.rent d.applied AppliedProposal.size) ∧
  d.OnlyChanges [d.cfg.key, d.applied.key, d.payer.key]

end Percolator.Incentives
