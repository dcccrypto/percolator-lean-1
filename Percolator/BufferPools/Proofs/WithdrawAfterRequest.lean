import Percolator.BufferPools.Proofs.RequestPromises
import Percolator.BufferPools.Proofs.WithdrawExamples

/-!
# Percolator.BufferPools.Proofs.WithdrawAfterRequest

Op 2 and Op 8 `Withdraw`: a request leads out. It follows from 1 and from what a request writes.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.WithdrawAfterRequest

open LeanSVM LeanSVM.Verify
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec Percolator.BufferPools.Audit
open Percolator.BufferPools.Abi Percolator.Core.Abi
open WithdrawExamples

/-- `w` comes after the request `r`: the same receipt, as `r` left it, and the waiting time of the pool is over. -/
def Follows {kind : PoolKind} (w : Audit.Withdraw kind) (r : Request) : Prop :=
  let wait := r.pool.before.withdrawDelaySlots
  (w.pid, w.pool.key, w.receipt.key) = (r.pid, r.pool.key, r.receipt.key) ∧ w.receipt.before = r.receipt.after ∧
  w.pool.before.withdrawDelaySlots = wait ∧ r.c.slot.toNat + wait.toNat ≤ w.c.slot.toNat

/-- Whoever requested shares can withdraw them, all or a part, when the waiting time is over (and the time after the
last deposit, if that is longer), for any least up to the payout. -/
theorem leadsOut : ∀ {kind : PoolKind} (r : Request) (w : Audit.Withdraw kind), r.ok → Follows w r →
    w.WellFormed → w.MarketLives → w.CoreAccepts → 0 < w.shares → w.shares ≤ r.amount.toNat →
    w.receipt.before.shares.toNat ≤ w.total →
    (w.pool.before.cooldownSlots ≠ 0 →
      w.receipt.before.lastDepositSlot.toNat + w.pool.before.cooldownSlots.toNat ≤ w.c.slot.toNat) →
    0 < w.least → w.least ≤ w.payout → w.ok := fun {kind} r w asked follows formed lives accepts some_ few held cool
    least enough => by
  obtain ⟨_, _, _, le, _, _, waits, _⟩ := (RequestPromises.only_and_always.2 r).mp asked
  obtain ⟨queued, unlock, _⟩ := RequestPromises.is_queued r asked
  obtain ⟨_, same, wait, over⟩ := follows
  have requested : w.receipt.before.pendingWithdrawShares = r.amount := by
    rw [same, queued]
  have shares : w.receipt.before.shares = r.receipt.before.shares := by
    rw [same, queued]
  refine WithdrawPromises.works_if w ⟨formed, lives, ⟨some_, ?_, held, cool, fun _ => ⟨?_, ?_⟩⟩, least, enough⟩ accepts
  · rw [shares]
    exact Nat.le_trans few (UInt64.le_iff_toNat_le.mp le)
  · unfold Audit.Withdraw.requested
    rw [requested]
    exact few
  · rw [UInt64.le_iff_toNat_le, same, unlock]
    exact over

/-! ### The request before the second example of `WithdrawExamples` -/

/-- The same receipt before the request. -/
def noRequest : ChainAcct :=
  ⟨poolsReceiptKey, poolsPid, 1_500_000, LeanSVM.Svm.WitnessKit.patchFieldList Receipt.size.toNat
    [(0, u32ToLeBytes Receipt.marker), (Receipt.sharesOff.toNat, u64ToLeBytes 1_000),
     (Receipt.poolOff.toNat, pubkeyToBytes (address .crossMarginBuffer true).1),
     (Receipt.ownerOff.toNat, pubkeyToBytes poolsOwnerKey),
     (Receipt.lastDepositSlotOff.toNat, u64ToLeBytes 20)], false⟩

/-- At slot 50 the owner requests 400 shares. 2,000 are lent out, and count here. -/
def request : Request where
  c := mkPoolsChain 50 [poolAccount .crossMarginBuffer true 2_000, noRequest, mkSysAcct poolsOwnerKey 500_000,
    marketAccount (address .crossMarginBuffer true).1 2_000]
  pid := poolsPid
  sg := [poolsOwnerKey]
  ix := ⟨(4 :: u64ToLeBytes 400).toArray⟩
  metas := [⟨(address .crossMarginBuffer true).1, false⟩, ⟨poolsReceiptKey, true⟩, ⟨poolsOwnerKey, false⟩, ⟨abiWMktKey,
      false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem requested : request.ok := by
  refine (RequestPromises.only_and_always.2 request).mpr ?_
  unfold Request.Allowed Request.WellFormed Attempt.Distinct IsRecord IsMarketOf
  refine ⟨⟨rfl, by decide +kernel, by decide +kernel, .head _, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  decide +kernel

theorem follows : Follows (attempt .crossMarginBuffer true false) request := by
  obtain ⟨queued, unlock, limit⟩ := RequestPromises.is_queued request requested
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have unlock' : request.receipt.after.withdrawUnlockSlot = 150 :=
    UInt64.toNat_inj.mp (unlock.trans (by decide +kernel))
  have limit' : request.receipt.after.exitCapPayout = 2_400 :=
    UInt64.toNat_inj.mp (limit.trans (by decide +kernel))
  rw [queued, unlock', limit']
  decide +kernel

theorem example_ : ∃ (r : Request) (w : Audit.Withdraw .crossMarginBuffer), r.ok ∧ Follows w r ∧ w.CoreAccepts ∧ w.ok :=
  ⟨request, attempt .crossMarginBuffer true false, requested, follows, accepts .., works ..⟩

end Percolator.BufferPools.Proofs.WithdrawAfterRequest

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.WithdrawAfterRequest."
