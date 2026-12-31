import Percolator.BufferPools.Audit.BufferPoolsRequest

/-!
# Cross-margin buffer Op 6 `Forfeit`

You give up shares that are worth nothing. In a pool with a waiting time, shares can be requested exactly when they
cannot be forfeited, so also while all cross-margin buffer is lent out (`request_or_forfeit` in
`Proofs/ForfeitPromises.lean`). That nobody is stuck is sentence 6 of `BufferPoolsWithdraw`.
-/

namespace Percolator.BufferPools.Audit
open LeanSVM LeanSVM.Verify Percolator.BufferPoolsModule
open Percolator.BufferPoolsModule.Rec (Pool Receipt)

svm_call Forfeit accounts BufferPoolsModule.Forfeit entry BufferPoolsModule.dispatch opcode 6
  records pool : Pool, receipt : Receipt, mkt : Percolator.Rec.Market

namespace Forfeit
variable (d : Forfeit)
open Classical in
/-- What all shares of the receipt are worth, measured as `RequestWithdraw` does it: their part of the pool's money,
    rounded down, with what the market has lent out. 0 when the pool's market is gone or replaced. -/
noncomputable def worth : Nat := if IsMarketOf d.pool.before d.mkt then
  d.receipt.before.shares.toNat * moneyBehind d.pool.before d.mkt.before / d.pool.before.totalShares.toNat else 0

/-- The call is well formed: four different accounts, the owner signed, and their writable receipt, its writable pool
    and the address of the pool's market belong together. -/
def WellFormed : Prop :=
  d.metas.length = 4 ∧ d.Distinct ∧ d.owner.signed ∧ d.receipt.writable ∧ d.pool.writable ∧
  IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧ d.receipt.before.pool = d.pool.key ∧
  d.receipt.before.owner = d.owner.key ∧
  IsRecord d.pool.old d.pid Pool.size Pool.marker ∧ d.pool.before.market = d.mkt.key

/-- Who may give shares up, and when: only the owner, and only shares that are worth nothing. The pool's market is gone
    or replaced, or their part of the pool's money is less than one unit. No waiting time is asked for. -/
def Allowed : Prop :=
  d.WellFormed ∧ 0 < d.receipt.before.shares ∧ d.receipt.before.shares ≤ d.pool.before.totalShares ∧ d.worth = 0
end Forfeit

/-- 1. A Forfeit succeeds exactly when it is allowed. So a market that is gone, or was created anew, also on another
    DEX, never locks a receipt: it is worth 0 to the old shares, the owner forfeits them, `CloseReceipt` then pays the
    receipt's SOL back to the owner. (`Withdraw` refuses such a market.) -/
def Forfeit.OnlyAndAlwaysIfAllowed : Prop := Forfeit.ExactlyThisManyAccounts ∧ ∀ d : Forfeit, d.ok ↔ d.Allowed

/-- 2. All shares of the receipt are gone, and so is an open request. The receipt can be closed. Nothing is paid.
    In a live market you lose less than one unit for all your shares together, and what stays in the pool is at most
    one unit for each share that is left. So if only the 1,000 locked first shares are left, at most 1,000 units stay
    with them (`little_is_lost` in `Proofs/ForfeitPromises.lean`). -/
def Forfeit.ReceiptIsEmpty : Prop := ∀ d : Forfeit, d.ok → d.receipt.after = { d.receipt.before with
  shares := 0, minShares := 0, pendingWithdrawShares := 0, withdrawUnlockSlot := 0, exitCapPayout := 0 }

/-- 3. The pool has exactly these shares fewer, and nothing else in it changes. So nobody else's part gets smaller. -/
def Forfeit.PoolHasFewer : Prop := ∀ d : Forfeit, d.ok →
  d.pool.after = { d.pool.before with totalShares := d.pool.after.totalShares } ∧
  d.pool.after.totalShares.toNat + d.receipt.before.shares.toNat = d.pool.before.totalShares.toNat

/-- 4. Nothing else changes: no money moves, no program is called, and of the pool and the receipt only the data
    changes. They are still a pool and a receipt. Bytes that no field names are not compared. -/
def Forfeit.NothingElse : Prop := ∀ d : Forfeit, d.ok →
  d.OnlyChanges [d.pool.key, d.receipt.key] ∧ d.pool.OnlyDataChanges ∧ d.receipt.OnlyDataChanges ∧
  IsRecord d.pool.new d.pid Pool.size Pool.marker ∧ IsRecord d.receipt.new d.pid Receipt.size Receipt.marker ∧
  d.calls = []

/-- 5. There are examples that work: with a market that is gone, and with a market that has no cross-margin buffer left.
    -/
def Forfeit.SomeCallSucceeds : Prop := (∃ d : Forfeit, d.ok ∧ d.c.accts d.mkt.key = none) ∧
  ∃ d : Forfeit, d.ok ∧ IsMarketOf d.pool.before d.mkt

def Forfeit.Promises : Prop :=
  OnlyAndAlwaysIfAllowed ∧ ReceiptIsEmpty ∧ PoolHasFewer ∧ NothingElse ∧ SomeCallSucceeds
end Percolator.BufferPools.Audit
