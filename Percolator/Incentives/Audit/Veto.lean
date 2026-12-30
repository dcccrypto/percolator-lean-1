import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.Veto

The promises of ops 8, 10 and 11: what a vetoed proposal cancels.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call VetoRate accounts VetoRateAcc entry entry opcode 8 records cfg : IncentiveConfig, prop : GovProposal
svm_call VetoWeight accounts VetoWeightAcc entry entry opcode 10 records cfg : IncentiveConfig, prop : GovProposal,
  target : IncentiveTarget
svm_call VetoAdd accounts VetoAddAcc entry entry opcode 11 records cfg : IncentiveConfig, prop : GovProposal,
  target : IncentiveTarget

/-! ### Ops 8, 10, 11: a vetoed proposal cancels what is still pending

Each kind of proposal that can be passed (rate, weight, new target) has one op that applies it and one that vetoes it.

One op per kind of change. Matched by proposal id. That is enough because Governance uses an id once in a realm and
never changes a proposal's kind (`OneProposalPerNumber`), and a passed one keeps its realm and id
(`WhatPassedStays`). Of another governance program nothing of this is promised. -/

/-- The config is this program's, and the proposal is a vetoed one of its realm, of kind `kind`. -/
def Vetoed (cfg : AttemptAccount IncentiveConfig) (prop : AttemptAccount GovProposal) (pid : Pubkey) (slot : UInt64)
    (kind : UInt8) : Prop :=
  let c := cfg.before
  let p := prop.before
  cfg.writable ∧ IsRecord cfg.old pid IncentiveConfig.size CONFIG ∧
  prop.old.owner = c.govProgram ∧ prop.old.data.size = GovProposal.size.toNat ∧ prop.old.lamports ≠ 0 ∧
  p.magic = PROPOSAL ∧ p.realm = c.govRealm ∧ p.passed = VETOED ∧ p.actionKind = kind ∧
  0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ slot.toNat

/-- The target's change from this proposal has not started. -/
def StillPending (cfg : AttemptAccount IncentiveConfig) (prop : AttemptAccount GovProposal)
    (target : AttemptAccount IncentiveTarget) (pid : Pubkey) (slot : UInt64) : Prop :=
  let t := target.before
  target.writable ∧ IsRecord target.old pid IncentiveTarget.size TARGET ∧ t.cfg = cfg.key ∧
  epochAt cfg.before slot < t.pendingActivateEpoch.toNat ∧ t.pendingPropId = prop.before.proposalId ∧
  reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch ≤ cfg.before.weightReserve.toNat

def VetoRate.Allowed (d : VetoRate) : Prop :=
  d.Distinct ∧ d.metas.length = 2 ∧ d.ix.size = 1 ∧ Vetoed d.cfg d.prop d.pid d.c.slot SET_RATE ∧
  epochAt d.cfg.before d.c.slot < d.cfg.before.pendingMintActivateEpoch.toNat ∧
  d.cfg.before.pendingMintPropId = d.prop.before.proposalId

def VetoRate.WhoCan : Prop := ∀ d : VetoRate, d.ok ↔ d.Allowed

def VetoRate.Effect : Prop := ∀ d : VetoRate, d.ok →
  d.cfg.after = { d.cfg.before with pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0 } ∧
  d.cfg.OnlyDataChanges ∧ d.OnlyChanges [d.cfg.key]

def VetoWeight.Allowed (d : VetoWeight) : Prop :=
  d.Distinct ∧ d.metas.length = 3 ∧ d.ix.size = 1 ∧ Vetoed d.cfg d.prop d.pid d.c.slot SET_WEIGHT ∧
  StillPending d.cfg d.prop d.target d.pid d.c.slot ∧ d.target.key = d.prop.before.targetKey

def VetoWeight.WhoCan : Prop := ∀ d : VetoWeight, d.ok ↔ d.Allowed

def VetoWeight.Effect : Prop := ∀ d : VetoWeight, d.ok →
  let c := d.cfg.before
  let t := d.target.before
  let held := reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch
  d.target.after = { t with pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } ∧
  d.cfg.after.weightReserve.toNat + held = c.weightReserve.toNat + t.activeWeight.toNat ∧
  d.cfg.after = { c with weightReserve := d.cfg.after.weightReserve } ∧
  d.cfg.OnlyDataChanges ∧ d.target.OnlyDataChanges ∧ d.OnlyChanges [d.cfg.key, d.target.key]

/-- The record of an added target is named by its fields: the config, the key the proposal names, the number of the
proposal that added it, and that it has never had a weight in force. No later proposal changes the target before its
start, so until then this veto is there (`AddedUntilStart` in Percolator/Incentives/Audit/History.lean). -/
def VetoAdd.Allowed (d : VetoAdd) : Prop :=
  let t := d.target.before
  d.Distinct ∧ d.metas.length = 4 ∧ d.ix.size = 1 ∧ Vetoed d.cfg d.prop d.pid d.c.slot ADD_TARGET ∧
  StillPending d.cfg d.prop d.target d.pid d.c.slot ∧ t.targetKey = d.prop.before.targetKey ∧
  t.activeWeight = 0 ∧ 0 < d.cfg.before.targetCount.toNat ∧ d.payer.key = t.payer ∧ d.payer.writable ∧
  d.payer.old.lamports.toNat + d.target.old.lamports.toNat < 2 ^ 64

def VetoAdd.WhoCan : Prop := ∀ d : VetoAdd, d.ok ↔ d.Allowed

def VetoAdd.Effect : Prop := ∀ d : VetoAdd, d.ok →
  let c := d.cfg.before
  let t := d.target.before
  let held := reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch
  d.target.Closed ∧ d.payer.new.lamports.toNat = d.payer.old.lamports.toNat + d.target.old.lamports.toNat ∧
  d.payer.new = { d.payer.old with lamports := d.payer.new.lamports } ∧
  d.cfg.after.targetCount.toNat + 1 = c.targetCount.toNat ∧
  d.cfg.after.weightReserve.toNat + held = c.weightReserve.toNat ∧
  d.cfg.after = { c with targetCount := d.cfg.after.targetCount, weightReserve := d.cfg.after.weightReserve } ∧
  d.cfg.OnlyDataChanges ∧ d.OnlyChanges [d.cfg.key, d.target.key, d.payer.key]

end Percolator.Incentives
