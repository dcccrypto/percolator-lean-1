import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TypedRecordForm
import Percolator.Incentives.Impl.Errors

/-!
# Percolator.Incentives.Impl.OpenPool

Op 1 (`InitEpochPool`) as one declared handler. Accounts `cfg (W), target (W), pool (W), payer (S, W), sys`, data
`[1, epoch : u64]`. It creates the pool of the current epoch at `["incp", target, epoch]`, with its cap. A planned
weight that has taken force becomes the target's weight, and what it no longer holds goes back to the reserve.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

accounts PoolAcc := cfg, target, pool, payer, sys

structure PoolView where
  genesis : UInt64
  len : UInt64
  initMint : UInt64
  ramp : UInt64
  terminal : UInt64
  bps : UInt64
  nextBps : UInt64
  bpsFrom : UInt64
  weight : UInt64
  nextWeight : UInt64
  weightFrom : UInt64
  epoch : UInt64
  reserve : UInt64
  cfgKey : Pubkey
  targetKey : Pubkey

/-- The value in force at `epoch`: `pending` once its activation epoch is reached. -/
@[inline] def inEffect (active pending activate epoch : UInt64) : UInt64 :=
  if activate != 0 && activate <= epoch then pending else active

/-- The epoch at whose start a change applied in the epoch `now` takes force. The three applies ask here. -/
@[inline] def startEpoch (now delay : UInt64) : Scalar UInt64 := Scalar.add now delay

/-- What a weight pair takes of the reserve. -/
@[inline] def taken (active pending activate : UInt64) : UInt64 :=
  if activate != 0 && active < pending then pending else active

structure PoolPlan where
  cap : UInt64
  reserve : UInt64
  weight : UInt64
  nextWeight : UInt64
  weightFrom : UInt64

/-- `min(terminal, init + epoch * ramp)`, without overflow when `init <= terminal`. -/
@[inline] def baseMint (init ramp terminal epoch : UInt64) : UInt64 :=
  if ramp == 0 then init else if (terminal - init) / ramp < epoch then terminal else init + epoch * ramp

/-- The pool that the payer pays for. -/
@[inline] def newPool : CreateCall (Fin PoolAcc.count) PoolView PoolPlan where
  address := { tag := 0x70636E69, seed1 := .account PoolAcc.target, seed2 := .u64Ix 1, account := PoolAcc.pool }
  payer := PoolAcc.payer
  system := PoolAcc.sys
  size := EpochPool.size
  contents := fun v _ out _ => EpochPool.init
    { cfg := v.cfgKey, epoch := v.epoch, epochMintCap := out.cap, totalScore := 0, totalMinted := 0,
      target := v.targetKey }

open PoolAcc in
@[inline] def openPool (_ : UInt64) : Handler 2 (Fin PoolAcc.count) 9 PoolView PoolPlan where
  targets := fun i => if i = 0 then cfg else target
  specs := [(cfg, IncentiveConfig.account { writable := true }),
    (target, IncentiveTarget.account { writable := true }), (pool, { writable := true }),
    (payer, { signer := true, writable := true })]
  distinct := [(cfg, target)]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 9) Err.invalidInstructionData
    check (← same (IncentiveTarget.q.cfg target) (.account cfg)) notOwner
    return ⟨← IncentiveConfig.q.genesisSlot cfg, ← IncentiveConfig.q.epochLenSlots cfg,
      ← IncentiveConfig.q.initEpochMint cfg, ← IncentiveConfig.q.rampStep cfg,
      ← IncentiveConfig.q.terminalEpochMint cfg, ← IncentiveConfig.q.activeMintBps cfg,
      ← IncentiveConfig.q.pendingMintBps cfg, ← IncentiveConfig.q.pendingMintActivateEpoch cfg,
      ← IncentiveTarget.q.activeWeight target, ← IncentiveTarget.q.pendingWeight target,
      ← IncentiveTarget.q.pendingActivateEpoch target, ← arg 1,
      ← IncentiveConfig.q.weightReserve cfg, ← readKey cfg, ← readKey target⟩
  compute := fun v slot => do
    Scalar.require (0 < v.len) refused
    Scalar.require (v.genesis <= slot) tooEarly
    Scalar.require (v.epoch == (slot - v.genesis) / v.len) refused
    let bps := inEffect v.bps v.nextBps v.bpsFrom v.epoch
    let weight := inEffect v.weight v.nextWeight v.weightFrom v.epoch
    Scalar.require (v.initMint <= v.terminal && bps <= 10000) refused
    let due := v.weightFrom != 0 && v.weightFrom <= v.epoch
    -- a cut to nothing is opened once, so that its share comes back
    Scalar.require ((0 < weight || due) && weight <= 10000) refused
    let budget ← Scalar.mulDiv (baseMint v.initMint v.ramp v.terminal v.epoch) bps 10000
    let cap ← Scalar.mulDiv budget weight 10000
    let freed := if due then taken v.weight v.nextWeight v.weightFrom - weight else 0
    let reserve ← Scalar.sub v.reserve freed
    return ⟨cap, reserve, weight, if due then 0 else v.nextWeight, if due then 0 else v.weightFrom⟩
  fields := fun i _ _ out => if i = 0 then IncentiveConfig.set [.weightReserve out.reserve]
    else IncentiveTarget.set
      [.activeWeight out.weight, .pendingWeight out.nextWeight, .pendingActivateEpoch out.weightFrom]
  event := fun v slot out => ⟨1, v.epoch, slot, out.cap, 0⟩

end Percolator.Incentives
