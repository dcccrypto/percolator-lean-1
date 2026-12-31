import LeanSVM.Verify.PromiseSyntax
import Percolator.BufferPoolsModule
import Percolator.Records

/-!
# Cross-margin buffer Op 4 `RequestWithdraw` and Op 5 `CancelWithdraw`

In a pool with a waiting time you request shares first, and withdraw them when the time is over (`BufferPoolsWithdraw`).
Until then you can cancel. In both, "only the data of the receipt changes" is about the fields of the record: bytes 4 to
7 belong to no field and are not compared.
-/

namespace Percolator.BufferPools.Audit
open LeanSVM LeanSVM.Verify Percolator.BufferPoolsModule
open Percolator.BufferPoolsModule.Rec (Pool Receipt)

/-- The market `m` is the one that the pool `p` was made for: not closed, and not replaced by a new one at the same
    address. It has the pool's DEX and number: each DEX counts its own markets. -/
def IsMarketOf (p : Pool) (m : AttemptAccount Percolator.Rec.Market) : Prop :=
  m.old.owner = p.percolatorProg ∧ Percolator.Rec.Market.size.toNat ≤ m.old.data.size ∧
  byteArrayReadU32 m.old.data 0 = Percolator.Rec.Market.marker ∧ m.before.marketId = p.marketId ∧ m.before.dex = p.dex

/-- The money behind the pool: the market's cross-margin buffer with the part that is lent out (at most the largest
    number of 64 bits), or its bankruptcy buffer. -/
def moneyBehind (p : Pool) (m : Percolator.Rec.Market) : Nat :=
  if p.poolKind = 0 then min (m.crossMarginBuffer.toNat + m.crossMarginLent.toNat) (2 ^ 64 - 1) else
      m.bankruptcyBuffer.toNat

svm_call Request accounts BufferPoolsModule.Request entry BufferPoolsModule.dispatch opcode 4
  records pool : Pool, receipt : Receipt, mkt : Percolator.Rec.Market

namespace Request
variable (d : Request)
def amount : UInt64 := byteArrayReadU64 d.ix 1
/-- What the requested shares are worth now, rounded down. -/
def worth : Nat := d.amount.toNat * moneyBehind d.pool.before d.mkt.before / d.pool.before.totalShares.toNat

/-- The call is well formed: four different accounts, the owner signed, and their writable receipt, its pool and the
    address of the pool's market belong together. -/
def WellFormed : Prop :=
  d.metas.length = 4 ∧ 9 ≤ d.ix.size ∧ d.Distinct ∧ d.owner.signed ∧ d.receipt.writable ∧
  IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧ d.receipt.before.pool = d.pool.key ∧
  d.receipt.before.owner = d.owner.key ∧
  IsRecord d.pool.old d.pid Pool.size Pool.marker ∧ d.pool.before.market = d.mkt.key

/-- Who may request, and when. The market is there. At least one share is asked for, at most what the receipt holds, and
    the shares are worth something. The pool has a waiting time, and no other request is open: whoever wants to change a
    request cancels it first. The limit and the slot fit in 64 bits. The price, the state of the market and other
    people's requests do not matter. -/
def Allowed : Prop :=
  d.WellFormed ∧ IsMarketOf d.pool.before d.mkt ∧
  0 < d.amount ∧ d.amount ≤ d.receipt.before.shares ∧ d.pool.before.totalShares ≠ 0 ∧ 0 < d.worth ∧
  d.pool.before.withdrawDelaySlots ≠ 0 ∧ d.receipt.before.pendingWithdrawShares = 0 ∧
  d.worth < 2 ^ 64 ∧ d.c.slot.toNat + d.pool.before.withdrawDelaySlots.toNat < 2 ^ 64
end Request

/-- 1. A request succeeds exactly when it is allowed. So only the owner can request, and nothing else can stop them. -/
def Request.OnlyAndAlwaysIfAllowed : Prop := Request.ExactlyThisManyAccounts ∧ ∀ d : Request, d.ok ↔ d.Allowed

/-- 2. The receipt holds the request, the slot at which the waiting time ends, and as a limit what the shares
    are worth now. The withdrawal pays at most the limit: gains after the request go to the others, while losses until
    the withdrawal are still yours. Everything else in the receipt stays, also the shares.
    WARNING: "the others" are whoever holds shares when you withdraw, also somebody who deposits just before and so
    takes part of what you leave. -/
def Request.IsQueued : Prop := ∀ d : Request, d.ok →
  let new := d.receipt.after
  new = { d.receipt.before with
    pendingWithdrawShares := d.amount
    withdrawUnlockSlot := new.withdrawUnlockSlot, exitCapPayout := new.exitCapPayout } ∧
  new.withdrawUnlockSlot.toNat = d.c.slot.toNat + d.pool.before.withdrawDelaySlots.toNat ∧
  new.exitCapPayout.toNat = d.worth

/-- 3. Nothing else changes: no money moves, no program is called, and of the receipt only the data changes. It is still
    a receipt. -/
def Request.NothingElse : Prop := ∀ d : Request, d.ok →
  d.OnlyChanges [d.receipt.key] ∧ d.receipt.OnlyDataChanges ∧
  IsRecord d.receipt.new d.pid Receipt.size Receipt.marker ∧ d.calls = []

/-- 4. There are examples that work, for a cross-margin buffer pool with money lent out and for a bankruptcy buffer
    pool. -/
def Request.SomeCallSucceeds : Prop :=
  (∃ d : Request, d.ok ∧ d.pool.before.poolKind = 0 ∧ d.mkt.before.crossMarginLent ≠ 0) ∧
  ∃ d : Request, d.ok ∧ d.pool.before.poolKind = 1

def Request.Promises : Prop := OnlyAndAlwaysIfAllowed ∧ IsQueued ∧ NothingElse ∧ SomeCallSucceeds

/-! ### Cancel -/

svm_call Cancel accounts BufferPoolsModule.Cancel entry BufferPoolsModule.dispatch opcode 5 records receipt : Receipt

/-- Who may cancel, and when: exactly two different accounts, a writable receipt of this program, its owner signed, and
    there is a request. No market, no pool, no price and no waiting time is asked for. -/
def Cancel.Allowed (d : Cancel) : Prop :=
  d.metas.length = 2 ∧ d.Distinct ∧
  IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧ d.receipt.writable ∧
  d.receipt.before.owner = d.owner.key ∧ d.owner.signed ∧
  d.receipt.before.pendingWithdrawShares ≠ 0

/-- 1. A cancellation succeeds exactly when it is allowed. So nobody else can cancel for you, and nothing can stop
    you. -/
def Cancel.OnlyAndAlwaysIfAllowed : Prop := Cancel.ExactlyThisManyAccounts ∧ ∀ d : Cancel, d.ok ↔ d.Allowed

/-- 2. The request is gone, and a new one has to wait the full time again. `startSlot` becomes now: whoever cancels
    loses the reward time that was not claimed yet, so collect from the Incentives program first. Shares, pool, owner and
    the slot of the last deposit stay. -/
def Cancel.RequestIsGone : Prop := ∀ d : Cancel, d.ok → d.receipt.after = { d.receipt.before with
  pendingWithdrawShares := 0, withdrawUnlockSlot := 0, exitCapPayout := 0
  startSlot := d.c.slot }

/-- 3. Nothing else changes: no money moves, no program is called, and of the receipt only the data changes. It is still
    a receipt. -/
def Cancel.NothingElse : Prop := ∀ d : Cancel, d.ok →
  d.OnlyChanges [d.receipt.key] ∧ d.receipt.OnlyDataChanges ∧
  IsRecord d.receipt.new d.pid Receipt.size Receipt.marker ∧ d.calls = []

/-- 4. There is an example that works, of a receipt with shares. -/
def Cancel.SomeCallSucceeds : Prop := ∃ d : Cancel, d.ok ∧ d.receipt.before.shares ≠ 0

def Cancel.Promises : Prop := OnlyAndAlwaysIfAllowed ∧ RequestIsGone ∧ NothingElse ∧ SomeCallSucceeds
end Percolator.BufferPools.Audit
