import Percolator.Incentives.Impl.ApplyRate

/-!
# Percolator.Incentives.Impl.ApplyWeight

Op 12 (`ApplyGovProposal`, a new weight) as one declared handler. Accounts `cfg (W), prop, applied (W), payer (S, W),
sys, target (W)`, data `[12]`. It sets the weight that takes force after the delay, keeps the reserve of the config,
and creates the mark of the proposal at `["inca", cfg, prop]`.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

accounts WeightApplyAcc := cfg, prop, applied, payer, sys, target

structure ApplyWeightView where
  genesis : UInt64
  len : UInt64
  delay : UInt64
  active : UInt64
  pending : UInt64
  activate : UInt64
  reserve : UInt64
  votingEnd : UInt64
  value : UInt64
  id : UInt64
  cfgKey : Pubkey
  propKey : Pubkey
  payerKey : Pubkey

structure ApplyWeightOut where
  deadline : UInt64
  inForce : UInt64
  activate : UInt64
  reserve : UInt64

/-- The mark of an applied proposal, which the payer pays for. -/
@[inline] def weightMark : CreateCall (Fin WeightApplyAcc.count) ApplyWeightView ApplyWeightOut where
  address := { tag := 0x61636E69, seed1 := .account WeightApplyAcc.cfg, seed2 := .account WeightApplyAcc.prop,
               account := WeightApplyAcc.applied }
  payer := WeightApplyAcc.payer
  system := WeightApplyAcc.sys
  size := AppliedProposal.size
  contents := fun v _ out _ => AppliedProposal.init
    { cfg := v.cfgKey, proposalKey := v.propKey, proposalId := v.id, closeSlot := out.deadline, payer := v.payerKey }

open WeightApplyAcc in
@[inline] def applyWeight (_ : UInt64) :
    Handler 2 (Fin WeightApplyAcc.count) 1 ApplyWeightView ApplyWeightOut where
  targets := fun i => if i = 0 then cfg else target
  specs := [(cfg, IncentiveConfig.account { writable := true }), (prop, proposalSpec),
    (applied, { writable := true }), (payer, { signer := true, writable := true }),
    (target, IncentiveTarget.account { writable := true })]
  distinct := [(cfg, target)]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (.owner prop) (IncentiveConfig.q.govProgram cfg)) notOwner
    check ((← lamports prop) != 0) notOwner
    check (← same (GovProposal.q.realm prop) (IncentiveConfig.q.govRealm cfg)) notOwner
    check ((← GovProposal.q.passed prop) == 1) refused
    check ((← GovProposal.q.actionKind prop) == 1) refused
    check (← same (IncentiveTarget.q.cfg target) (.account cfg)) notOwner
    check (← same (GovProposal.q.targetKey prop) (.account target)) refused
    check ((← IncentiveTarget.q.pendingPropId target) <= (← GovProposal.q.proposalId prop)) refused
    return ⟨← IncentiveConfig.q.genesisSlot cfg, ← IncentiveConfig.q.epochLenSlots cfg,
      ← IncentiveConfig.q.activationDelayEpochs cfg, ← IncentiveTarget.q.activeWeight target,
      ← IncentiveTarget.q.pendingWeight target, ← IncentiveTarget.q.pendingActivateEpoch target,
      ← IncentiveConfig.q.weightReserve cfg, ← GovProposal.q.votingEndSlot prop, ← GovProposal.q.newValue prop,
      ← GovProposal.q.proposalId prop, ← readKey cfg, ← readKey prop, ← readKey payer⟩
  compute := fun v slot => do
    Scalar.require (1 <= v.delay) refused
    Scalar.require (0 < v.len) refused
    Scalar.require (v.genesis <= slot) tooEarly
    let epochs ← Scalar.add v.delay 2
    let span ← Scalar.mulDiv epochs v.len 1
    let deadline ← Scalar.add v.votingEnd span
    Scalar.require (slot < deadline) refused
    let now := (slot - v.genesis) / v.len
    let activate ← startEpoch now v.delay
    Scalar.require (v.value <= 10000) refused
    -- the first weight waits untouched: a veto of the proposal that added the target finds it
    Scalar.require (v.active != 0 || v.activate <= now) refused
    let effective := inEffect v.active v.pending v.activate now
    let old := taken v.active v.pending v.activate
    Scalar.require (old <= v.reserve) refused
    let free ← Scalar.sub v.reserve old
    let reserve ← Scalar.add free (taken effective v.value activate)
    Scalar.require (reserve <= 10000) refused
    return ⟨deadline, effective, activate, reserve⟩
  fields := fun i v _ out => if i = 0 then IncentiveConfig.set [.weightReserve out.reserve]
    else IncentiveTarget.set
      [.activeWeight out.inForce, .pendingWeight v.value, .pendingActivateEpoch out.activate, .pendingPropId v.id]
  event := fun v slot out => ⟨12, v.id, slot, out.activate, 0⟩

end Percolator.Incentives
