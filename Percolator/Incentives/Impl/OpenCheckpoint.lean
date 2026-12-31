import Percolator.Incentives.VaultReceipt
import Percolator.BufferPools.Impl.Records
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TypedRecordForm
import Percolator.Incentives.Impl.Errors

/-!
# Percolator.Incentives.Impl.OpenCheckpoint

Op 13 opens the checkpoint of a receipt. Accounts `cfg, target, chk (W), receipt, owner (S, W), sys`, data `[13]`.
The receipt belongs to another program: its layout is the one of a vault receipt (kind 0) or of a cross-margin buffer or
bankruptcy buffer receipt (1, 2).
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

accounts OpenChkAcc := cfg, target, chk, receipt, owner, sys

structure OpenChkView where
  cfgKey : Pubkey
  targetKey : Pubkey
  receiptKey : Pubkey
  ownerKey : Pubkey

/-- The checkpoint that the receipt's owner pays for. -/
@[inline] def newCheckpoint : CreateCall (Fin OpenChkAcc.count) OpenChkView Unit where
  address := { tag := 0x63636E69, seed1 := .account OpenChkAcc.cfg, seed2 := .account OpenChkAcc.receipt,
               account := OpenChkAcc.chk }
  payer := OpenChkAcc.owner
  system := OpenChkAcc.sys
  size := ReceiptCheckpoint.size
  contents := fun v _ _ _ => ReceiptCheckpoint.init
    { hasClaimed := 0, reservedHead := 0, reservedHead2 := 0, cfg := v.cfgKey, target := v.targetKey,
      receiptKey := v.receiptKey, owner := v.ownerKey, lastEpoch := 0, lastCountedSlot := 0, epochScore := 0 }

/-- The config, the target and the receipt belong together, and the signer is the receipt's owner. -/
@[inline] def receiptFits {ι : Type} {l : Nat} (cfg target receipt signer : ι) : Query ι l Unit := do
  check (← same (IncentiveTarget.q.cfg target) (.account cfg)) notOwner
  let kind ← IncentiveTarget.q.targetKind target
  check (kind <= 2) refused
  check (← same (.owner receipt) (IncentiveTarget.q.receiptProgram target)) notOwner
  check ((← lamports receipt) != 0) notOwner
  let len ← size receipt
  check (len == (if kind == 0 then VaultReceipt.size else BufferPoolsModule.Rec.Receipt.size)) badMagic
  let magic ← tag receipt 0
  check (magic == (if kind == 0 then VaultReceipt.marker else BufferPoolsModule.Rec.Receipt.marker)) badMagic
  let vaultTarget ← same (.field receipt VaultReceipt.vaultOff) (IncentiveTarget.q.targetKey target)
  let otherTarget ← same (.field receipt BufferPoolsModule.Rec.Receipt.poolOff) (IncentiveTarget.q.targetKey target)
  check (if kind == 0 then vaultTarget else otherTarget) refused
  let vaultOwner ← same (.field receipt VaultReceipt.ownerOff) (.account signer)
  let otherOwner ← same (.field receipt BufferPoolsModule.Rec.Receipt.ownerOff) (.account signer)
  check (if kind == 0 then vaultOwner else otherOwner) notOwner

open OpenChkAcc in
@[inline] def openCheckpoint (_ : UInt64) : Handler 0 (Fin OpenChkAcc.count) 1 OpenChkView Unit where
  targets := nofun
  specs := [(cfg, IncentiveConfig.account {}), (target, IncentiveTarget.account {}), (chk, { writable := true }),
    (receipt, { minSize := 128 }), (owner, { signer := true, writable := true })]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    receiptFits cfg target receipt owner
    return ⟨← readKey cfg, ← readKey target, ← readKey receipt, ← readKey owner⟩
  compute := fun _ _ => pure ()
  fields := nofun
  event := fun _ slot _ => ⟨13, slot, 0, 0, 0⟩

end Percolator.Incentives
