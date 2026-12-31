import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import Percolator.Incentives.Impl.OpenCheckpoint

/-!
# Percolator.Incentives.Impl.Submit

Op 2 (`SubmitReceipt`) as one declared handler. Accounts `cfg, target, pool (W), chk (W), receipt, owner (S)`, data
`[2, forfeit : u8]`. It adds the slots of the pool's epoch that are not counted yet, weighted by the receipt's shares,
to the checkpoint and to the pool.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPubkeyQuery

accounts SubmitAcc := cfg, target, pool, chk, receipt, owner

structure SubmitView where
  genesis : UInt64
  len : UInt64
  epoch : UInt64
  cap : UInt64
  total : UInt64
  claimed : UInt8
  sameOwner : Bool
  lastEpoch : UInt64
  seen : UInt64
  score : UInt64
  kind : UInt8
  vaultShares : UInt64
  otherShares : UInt64
  queued : UInt64
  start : UInt64
  forfeit : UInt8
  ownerKey : Pubkey

structure SubmitOut where
  total : UInt64
  score : UInt64
  counted : UInt64

/-- `b - a`, or 0 if `b` is before `a`. -/
@[inline] def since (a b : UInt64) : UInt64 := if a <= b then b - a else 0

@[inline] def later (a b : UInt64) : UInt64 := if a <= b then b else a

@[inline] def earlier (a b : UInt64) : UInt64 := if a <= b then a else b

-- One read serves both kinds of receipt for these two words.
example : VaultReceipt.pendingWithdrawSharesOff = BufferPoolsModule.Rec.Receipt.pendingWithdrawSharesOff ∧
    VaultReceipt.startSlotOff = BufferPoolsModule.Rec.Receipt.startSlotOff := by decide

open SubmitAcc in
@[inline] def submit (_ : UInt64) : Handler 2 (Fin SubmitAcc.count) 2 SubmitView SubmitOut where
  targets := fun i => if i = 0 then pool else chk
  specs := [(cfg, IncentiveConfig.account {}), (target, IncentiveTarget.account {}),
    (pool, EpochPool.account { writable := true }), (chk, ReceiptCheckpoint.account { writable := true }),
    (receipt, { minSize := 128 }), (owner, { signer := true })]
  distinct := [(pool, chk)]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 2) Err.invalidInstructionData
    receiptFits cfg target receipt owner
    check (← same (EpochPool.q.cfg pool) (.account cfg)) notOwner
    check (← same (EpochPool.q.target pool) (.account target)) notOwner
    check (← same (ReceiptCheckpoint.q.cfg chk) (.account cfg)) notOwner
    check (← same (ReceiptCheckpoint.q.target chk) (.account target)) notOwner
    check (← same (ReceiptCheckpoint.q.receiptKey chk) (.account receipt)) notOwner
    let sameOwner ← same (ReceiptCheckpoint.q.owner chk) (.account owner)
    return ⟨← IncentiveConfig.q.genesisSlot cfg, ← IncentiveConfig.q.epochLenSlots cfg,
      ← EpochPool.q.epoch pool, ← EpochPool.q.epochMintCap pool, ← EpochPool.q.totalScore pool,
      ← ReceiptCheckpoint.q.hasClaimed chk, sameOwner, ← ReceiptCheckpoint.q.lastEpoch chk,
      ← ReceiptCheckpoint.q.lastCountedSlot chk, ← ReceiptCheckpoint.q.epochScore chk,
      ← IncentiveTarget.q.targetKind target, ← word receipt VaultReceipt.sharesOff,
      ← word receipt BufferPoolsModule.Rec.Receipt.sharesOff, ← word receipt VaultReceipt.pendingWithdrawSharesOff,
      ← word receipt VaultReceipt.startSlotOff, ← argByteAt 1, ← readKey owner⟩
  compute := fun v slot => do
    Scalar.require (0 < v.len && 0 < v.cap) refused
    let span ← Scalar.mulDiv v.epoch v.len 1
    let start ← Scalar.add v.genesis span
    let end_ ← Scalar.add start v.len
    let open_ ← Scalar.add end_ (v.len >>> 1)
    Scalar.require (slot < open_) refused
    Scalar.require (v.lastEpoch <= v.epoch) refused
    let from_ := later (later v.start start) v.seen
    let to_ := earlier slot end_
    let shares := if v.kind == 0 then v.vaultShares else v.otherShares
    let added ← Scalar.mulDiv (since v.queued shares) (since from_ to_) v.len
    let total ← Scalar.add v.total added
    let fresh := v.lastEpoch < v.epoch
    Scalar.require (fresh || (v.claimed == 0 && v.sameOwner)) refused
    Scalar.require (!fresh || v.claimed != 0 || v.score == 0 || (v.sameOwner && v.forfeit == 1)) refused
    let score ← Scalar.add (if fresh then 0 else v.score) added
    return ⟨total, score, if 0 < added then to_ else v.seen⟩
  fields := fun i v _ out =>
    if i = 0 then EpochPool.set [.totalScore out.total]
    else ReceiptCheckpoint.set [.header 0 0 0, .owner v.ownerKey, .lastEpoch v.epoch,
      .lastCountedSlot out.counted, .epochScore out.score]
  event := fun v slot out => ⟨2, v.epoch, slot, out.score, 0⟩

end Percolator.Incentives
