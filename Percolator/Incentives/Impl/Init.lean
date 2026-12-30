import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TypedRecordForm
import Percolator.Incentives.Impl.Errors
import Percolator.Incentives.Records

/-!
# Percolator.Incentives.Impl.Init

Op 0 makes a config that is being built. Accounts `cfg (S, W), mint, auth`. The client has made `cfg` with the System
program, and it signs. `auth` is the one address of `("incm", cfg)`, which must be the only one that can mint.
Data `[0, initMint, ramp, terminal, epochLen, delay, maxTargets : u64, govProgram, govRealm : 32]`.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

accounts InitAcc := cfg, mint, auth

/-- The one address that may mint. -/
def initAuthority : PdaCheck (Fin InitAcc.count) where
  tag     := 0x6D636E69
  seed1   := .account InitAcc.cfg
  account := InitAcc.auth

structure InitView where
  initMint : UInt64
  ramp : UInt64
  terminal : UInt64
  len : UInt64
  delay : UInt64
  maxTargets : UInt64
  govProgram : Pubkey
  govRealm : Pubkey
  mintKey : Pubkey

/-- A new config: this program's, of the record's size, all zero in its first word. -/
@[inline] def freshSpec {ι : Type} : AccountSpec ι :=
  { writable := true, signer := true, owner := .program, minSize := 208, exactSize := some 208, tag := some (0, 0) }

open InitAcc in
@[inline] def init (_ : UInt64) : Handler 1 (Fin InitAcc.count) 113 InitView Unit where
  targets := fun _ => cfg
  specs := [(cfg, freshSpec), (mint, { minSize := 82, exactSize := some 82 })]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 113) Err.invalidInstructionData
    check (← keyEqConst (.owner mint) splTokenProgId) notOwner
    check ((← byte mint 45) == 1) refused
    check ((← tag mint 46) == 0) refused
    check ((← tag mint 0) == 1) refused
    check (← same (.field mint 4) (.account auth)) refused
    return ⟨← arg 1, ← arg 9, ← arg 17, ← arg 25, ← arg 33, ← arg 41, ← argPubkey 49, ← argPubkey 81, ← readKey mint⟩
  compute := fun v _ => do
    Scalar.require (0 < v.initMint && v.initMint <= v.terminal) refused
    Scalar.require (2 <= v.len && 2 <= v.delay) refused
    Scalar.require (1 <= v.maxTargets && v.maxTargets <= 1024) refused
  fields := fun _ v _ _ =>
    (IncentiveConfig.set
      [.mint v.mintKey, .govProgram v.govProgram, .govRealm v.govRealm, .initEpochMint v.initMint, .rampStep v.ramp,
        .terminalEpochMint v.terminal, .epochLenSlots v.len, .genesisSlot 0, .activationDelayEpochs v.delay,
        .maxTargets v.maxTargets, .activeMintBps 10000, .pendingMintBps 0, .pendingMintActivateEpoch 0,
        .targetCount 0, .pendingMintPropId 0, .weightReserve 0]).put 0 0x142434E49
  event := fun v slot _ => ⟨0, v.initMint, slot, v.len, 0⟩

end Percolator.Incentives
