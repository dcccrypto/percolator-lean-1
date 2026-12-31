import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.Submit

The promises of op 2 (`SubmitReceipt`): the owner of a receipt adds the slots of an epoch that are not counted yet.

A receipt never changes its owner, except by closing and reopening it: neither BufferPools nor Vault can give
one to another key. The checkpoint's stored owner leans on this.

For the owner of a receipt: an open withdrawal request does not stop the count. The shares that are not queued go on
earning.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call Submit accounts SubmitAcc entry entry opcode 2 records cfg : IncentiveConfig, target : IncentiveTarget,
  pool : EpochPool, chk : ReceiptCheckpoint

/-! ### Op 2: score a receipt

Data: `[2, forfeit : u8]`. -/

def Submit.paper (d : Submit) : Receipt := receiptOf d.target.before.targetKind d.receipt.old.data

/-- The last slot already counted for this checkpoint. -/
def Submit.seen (d : Submit) : Nat := d.chk.before.lastCountedSlot.toNat
/-- The submission counts the slots `[from, to)`. -/
def Submit.«from» (d : Submit) : Nat :=
  max (max d.paper.start (epochStart d.cfg.before d.pool.before.epoch.toNat)) d.seen
def Submit.«to» (d : Submit) : Nat :=
  min d.c.slot.toNat (epochStart d.cfg.before (d.pool.before.epoch.toNat + 1))
/-- What it adds. Queued shares earn nothing; the other shares earn also while a request is open. -/
def Submit.added (d : Submit) : Nat :=
  (d.paper.shares - d.paper.queued) * (d.to - d.from) / d.cfg.before.epochLenSlots.toNat

/-- The three records and the receipt belong together. -/
def Submit.Matching (d : Submit) : Prop :=
  ReceiptFits d.cfg d.target d.receipt.old.owner d.receipt.old.lamports d.receipt.old.data d.owner.key d.pid ∧
  IsRecord d.pool.old d.pid EpochPool.size POOL ∧ d.pool.before.cfg = d.cfg.key ∧
  d.pool.before.target = d.target.key

/-- The checkpoint is this receipt's and may take this epoch. -/
def Submit.CheckpointReady (d : Submit) : Prop :=
  let k := d.chk.before
  IsRecord d.chk.old d.pid ReceiptCheckpoint.size CHECKPOINT ∧
  k.cfg = d.cfg.key ∧ k.target = d.target.key ∧ k.receiptKey = d.receipt.key ∧
  k.lastEpoch ≤ d.pool.before.epoch ∧
  (k.lastEpoch = d.pool.before.epoch → k.hasClaimed = 0 ∧ k.owner = d.owner.key ∧
    k.epochScore.toNat + d.added < 2 ^ 64) ∧
  (k.lastEpoch < d.pool.before.epoch → k.hasClaimed = 0 → k.epochScore ≠ 0 →
    k.owner = d.owner.key ∧ byteArrayRead d.ix 1 = 1)

def Submit.Allowed (d : Submit) : Prop :=
  d.Distinct ∧ d.metas.length = 6 ∧ d.ix.size = 2 ∧ d.pool.writable ∧ d.chk.writable ∧ d.owner.signed ∧
  d.Matching ∧ d.CheckpointReady ∧
  0 < d.cfg.before.epochLenSlots.toNat ∧ 0 < d.pool.before.epochMintCap.toNat ∧
  claimOpen d.cfg.before d.pool.before.epoch.toNat < 2 ^ 64 ∧
  d.c.slot.toNat < claimOpen d.cfg.before d.pool.before.epoch.toNat ∧
  d.pool.before.totalScore.toNat + d.added < 2 ^ 64

def Submit.WhoCan : Prop := ∀ d : Submit, d.ok ↔ d.Allowed

/-- The first submission for an epoch starts the checkpoint's score anew. -/
def Submit.fresh (d : Submit) : Prop := d.chk.before.lastEpoch < d.pool.before.epoch
instance (d : Submit) : Decidable d.fresh := inferInstanceAs (Decidable (_ < _))

def Submit.Scores : Prop := ∀ d : Submit, d.ok →
  d.pool.after.totalScore.toNat = d.pool.before.totalScore.toNat + d.added ∧
  d.pool.after = { d.pool.before with totalScore := d.pool.after.totalScore } ∧ d.pool.OnlyDataChanges ∧
  byteArrayReadU32 d.chk.new.data 0 = CHECKPOINT ∧ d.chk.after.cfg = d.cfg.key ∧
  d.chk.after.target = d.target.key ∧ d.chk.after.receiptKey = d.receipt.key ∧ d.chk.after.owner = d.owner.key ∧
  d.chk.after.lastEpoch = d.pool.before.epoch ∧ d.chk.after.hasClaimed = 0 ∧
  d.chk.after.epochScore.toNat = (if d.fresh then 0 else d.chk.before.epochScore.toNat) + d.added ∧
  d.chk.after.lastCountedSlot.toNat = (if 0 < d.added then d.to else d.seen) ∧
  d.chk.OnlyDataChanges ∧ d.OnlyChanges [d.pool.key, d.chk.key]

end Percolator.Incentives
