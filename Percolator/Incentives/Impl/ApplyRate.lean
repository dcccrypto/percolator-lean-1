import Percolator.Incentives.Impl.OpenPool
import Percolator.Incentives.Impl.Veto

/-!
# Percolator.Incentives.Impl.ApplyRate

Op 4 (`ApplyGovProposal`, a new rate) as one declared handler. Accounts `cfg (W), prop, applied (W), payer (S, W),
sys`, data `[4]`. It sets the rate that takes force after the delay and creates the mark of the proposal at
`["inca", cfg, prop]`.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

accounts RateApplyAcc := cfg, prop, applied, payer, sys

structure ApplyRateView where
  genesis : UInt64
  len : UInt64
  delay : UInt64
  active : UInt64
  pending : UInt64
  activate : UInt64
  votingEnd : UInt64
  value : UInt64
  id : UInt64
  cfgKey : Pubkey
  propKey : Pubkey
  payerKey : Pubkey

structure ApplyRateOut where
  deadline : UInt64
  inForce : UInt64
  activate : UInt64

/-- The mark of an applied proposal, which the payer pays for. -/
@[inline] def rateMark : CreateCall (Fin RateApplyAcc.count) ApplyRateView ApplyRateOut where
  address := { tag := 0x61636E69, seed1 := .account RateApplyAcc.cfg, seed2 := .account RateApplyAcc.prop,
               account := RateApplyAcc.applied }
  payer := RateApplyAcc.payer
  system := RateApplyAcc.sys
  size := AppliedProposal.size
  contents := fun v _ out _ => AppliedProposal.init
    { cfg := v.cfgKey, proposalKey := v.propKey, proposalId := v.id, closeSlot := out.deadline, payer := v.payerKey }

open RateApplyAcc in
@[inline] def applyRate (_ : UInt64) : Handler 1 (Fin RateApplyAcc.count) 1 ApplyRateView ApplyRateOut where
  targets := fun _ => cfg
  specs := [(cfg, IncentiveConfig.account { writable := true }), (prop, proposalSpec),
    (applied, { writable := true }), (payer, { signer := true, writable := true })]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (.owner prop) (IncentiveConfig.q.govProgram cfg)) notOwner
    check ((← lamports prop) != 0) notOwner
    check (← same (GovProposal.q.realm prop) (IncentiveConfig.q.govRealm cfg)) notOwner
    check ((← GovProposal.q.passed prop) == 1) refused
    check ((← GovProposal.q.actionKind prop) == 2) refused
    check ((← IncentiveConfig.q.pendingMintPropId cfg) <= (← GovProposal.q.proposalId prop)) refused
    return ⟨← IncentiveConfig.q.genesisSlot cfg, ← IncentiveConfig.q.epochLenSlots cfg,
      ← IncentiveConfig.q.activationDelayEpochs cfg, ← IncentiveConfig.q.activeMintBps cfg,
      ← IncentiveConfig.q.pendingMintBps cfg, ← IncentiveConfig.q.pendingMintActivateEpoch cfg,
      ← GovProposal.q.votingEndSlot prop, ← GovProposal.q.newValue prop, ← GovProposal.q.proposalId prop,
      ← readKey cfg, ← readKey prop, ← readKey payer⟩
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
    return ⟨deadline, inEffect v.active v.pending v.activate now, activate⟩
  fields := fun _ v _ out => IncentiveConfig.set
    [.activeMintBps out.inForce, .pendingMintBps v.value, .pendingMintActivateEpoch out.activate,
      .pendingMintPropId v.id]
  event := fun v slot out => ⟨4, v.id, slot, out.activate, 0⟩

end Percolator.Incentives
