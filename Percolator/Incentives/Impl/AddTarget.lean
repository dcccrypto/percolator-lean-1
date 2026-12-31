import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TypedRecordForm
import Percolator.Incentives.Impl.Errors
import Percolator.Incentives.Impl.OpenPool
import Percolator.Incentives.Impl.Veto

/-!
# Percolator.Incentives.Impl.AddTarget

Op 9 applies a passed proposal for a new target. Accounts `cfg (W), prop, payer (S, W), sys, target (W), rewarded`,
data `[9]`. The key of `rewarded` is the proposal's target key. The target's record is its own mark: it is at the one
address of the config and that key, and it is created only while the address is unused.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

accounts AddAcc := cfg, prop, payer, sys, target, rewarded

structure AddTargetView where
  genesis : UInt64
  len : UInt64
  delay : UInt64
  count : UInt64
  maxTargets : UInt64
  reserve : UInt64
  votingEnd : UInt64
  value : UInt64
  id : UInt64
  kind : UInt8
  targetKey : Pubkey
  receiptProgram : Pubkey
  cfgKey : Pubkey
  payerKey : Pubkey

structure AddTargetOut where
  activate : UInt64
  count : UInt64
  reserve : UInt64

/-- The target that the payer pays for. -/
@[inline] def addedTarget : CreateCall (Fin AddAcc.count) AddTargetView AddTargetOut where
  address := { tag := 0x74636E69, seed1 := .account AddAcc.cfg, seed2 := .account AddAcc.rewarded,
               account := AddAcc.target }
  payer := AddAcc.payer
  system := AddAcc.sys
  size := IncentiveTarget.size
  contents := fun v _ out _ => IncentiveTarget.init
    { targetKind := v.kind, reservedHead := 0, reservedHead2 := 0, cfg := v.cfgKey, targetKey := v.targetKey,
      receiptProgram := v.receiptProgram, activeWeight := 0, pendingWeight := v.value,
      pendingActivateEpoch := out.activate, pendingPropId := v.id, payer := v.payerKey }

open AddAcc in
@[inline] def addTarget (_ : UInt64) : Handler 1 (Fin AddAcc.count) 1 AddTargetView AddTargetOut where
  targets := fun _ => cfg
  specs := [(cfg, IncentiveConfig.account { writable := true }), (prop, proposalSpec),
    (payer, { signer := true, writable := true }), (target, { writable := true })]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (.owner prop) (IncentiveConfig.q.govProgram cfg)) notOwner
    check ((← lamports prop) != 0) notOwner
    check (← same (GovProposal.q.realm prop) (IncentiveConfig.q.govRealm cfg)) notOwner
    check ((← GovProposal.q.passed prop) == 1) refused
    check ((← GovProposal.q.actionKind prop) == 0) refused
    check (← same (GovProposal.q.targetKey prop) (.account rewarded)) refused
    return ⟨← IncentiveConfig.q.genesisSlot cfg, ← IncentiveConfig.q.epochLenSlots cfg,
      ← IncentiveConfig.q.activationDelayEpochs cfg, ← IncentiveConfig.q.targetCount cfg,
      ← IncentiveConfig.q.maxTargets cfg, ← IncentiveConfig.q.weightReserve cfg,
      ← GovProposal.q.votingEndSlot prop, ← GovProposal.q.newValue prop, ← GovProposal.q.proposalId prop,
      ← GovProposal.q.targetKind prop, ← readKey rewarded, ← pubkeyField prop 80, ← readKey cfg,
      ← readKey payer⟩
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
    Scalar.require (v.value <= 10000 && v.kind <= 2) refused
    Scalar.require (v.count < v.maxTargets && v.maxTargets <= 1024) refused
    let count ← Scalar.add v.count 1
    let reserve ← Scalar.add v.reserve v.value
    Scalar.require (reserve <= 10000) refused
    return ⟨activate, count, reserve⟩
  fields := fun _ _ _ out => IncentiveConfig.set [.targetCount out.count, .weightReserve out.reserve]
  event := fun v slot out => ⟨9, v.id, slot, out.activate, 0⟩

end Percolator.Incentives
