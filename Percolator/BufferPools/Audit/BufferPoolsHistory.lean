import LeanSVM.Verify.PromiseHistory
import Percolator.BufferPoolsModule

/-!
# Cross-margin buffer: over any history

Any sequence of whole transactions, of this and of other programs, and the passing of time. The program starts on a
chain where it owns no account.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Audit
open LeanSVM LeanSVM.Verify Percolator.BufferPoolsModule
open Percolator.BufferPoolsModule.Rec (Pool Receipt)

def IsPool (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid Pool.size Pool.marker
def IsReceipt (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid Receipt.size Receipt.marker
def poolAt (c : Chain) (k : Pubkey) : Pool := Pool.readBytes (c.acctOrEmpty k).data
def receiptAt (c : Chain) (k : Pubkey) : Receipt := Receipt.readBytes (c.acctOrEmpty k).data

/-- 1. All receipts of a pool together never hold more than its shares, less the 1000 that the first deposit locks. No
    receipt requests more than it holds, so together they do not either. So whoever leaves, enough shares are there for
    all others. -/
def SharesAreCovered : Prop := ∀ (dep : Deployment) (c : Chain) (pool : Pubkey) (receipts : List Pubkey),
  Reached dispatch dep c → IsPool c dep.progId pool → receipts.Nodup →
  (∀ k ∈ receipts, IsReceipt c dep.progId k ∧ (receiptAt c k).pool = pool) →
  let total := (poolAt c pool).totalShares.toNat
  let held := (receipts.map fun k => (receiptAt c k).shares.toNat).sum
  (held + 1000 ≤ total ∨ total = 0 ∧ held = 0) ∧
  ∀ k ∈ receipts, (receiptAt c k).pendingWithdrawShares ≤ (receiptAt c k).shares

/-- 2. As long as I sign no call of this program, my receipt is there, byte for byte, and has no less SOL. Signing is
    also: another program calls this one in a transaction that I signed, and passes my signature on. -/
def MyReceiptStaysMine : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  Reached dispatch dep c → HistoryPath (EntryStep dep) c history c' → IsReceipt c dep.progId k →
  (∀ accounts signers data calls, .ours accounts signers data calls ∈ history → (receiptAt c k).owner ∉ signers) →
  let old := c.acctOrEmpty k
  let new := c'.acctOrEmpty k
  IsReceipt c' dep.progId k ∧ new = { old with lamports := new.lamports } ∧ old.lamports ≤ new.lamports

/-- 3. A pool is never closed. Its kind, market, Core, mint and waiting times never change, only its number of shares.
    Once it has shares, it has at least 1000 for ever. -/
def PoolRulesStay : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  Reached dispatch dep c → HistoryPath (EntryStep dep) c history c' → IsPool c dep.progId k →
  let old := poolAt c k
  let new := poolAt c' k
  IsPool c' dep.progId k ∧ new = { old with totalShares := new.totalShares } ∧
  (old.totalShares ≠ 0 → 1000 ≤ new.totalShares)

/-- 4. There is such a history: a pool with a receipt that holds shares. -/
def SomeHistory : Prop := ∃ (dep : Deployment) (c : Chain) (pool receipt : Pubkey), Reached dispatch dep c ∧
  IsPool c dep.progId pool ∧ IsReceipt c dep.progId receipt ∧ (receiptAt c receipt).pool = pool ∧
  (receiptAt c receipt).shares ≠ 0

def HistoryPromises : Prop := SharesAreCovered ∧ MyReceiptStaysMine ∧ PoolRulesStay ∧ SomeHistory
end Percolator.BufferPools.Audit
