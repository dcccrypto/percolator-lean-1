import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.Hygiene
import Percolator.BufferPools.Audit.BufferPoolsAll
import Percolator.BufferPools.Proofs.CancelPromises
import Percolator.BufferPools.Proofs.ClosePromises
import Percolator.BufferPools.Proofs.ExitExamples
import Percolator.BufferPools.Proofs.InitPoolPromises
import Percolator.BufferPools.Proofs.Program
import Percolator.BufferPools.Proofs.WithdrawPromises

/-!
# Since when the shares of a receipt earn

The Incentives program pays a receipt for its shares that are not requested, for every slot since `startSlot`. So an
instruction that adds such shares, or that makes a receipt, must set `startSlot` to the present slot. It holds for every
instruction of this program, and follows from the promises of its operations.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.EarningPromises

open LeanSVM LeanSVM.Verify
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec Percolator.BufferPools.Audit

/-- The shares that earn: those that are not requested. -/
def earning (r : Receipt) : Nat := r.shares.toNat - r.pendingWithdrawShares.toNat

/-- The account holds a receipt of this program: its owner, size and mark. -/
def HoldsReceipt (a : ChainAcct) (pid : Pubkey) : Prop :=
  a.owner = pid ∧ a.data.size = Receipt.size.toNat ∧ byteArrayReadU32 a.data 0 = Receipt.marker

/-- Every receipt that is there after the call, also one that the call does not name, was there before, in the same
    pool, with the same start and no more shares earning, or else its time starts now. -/
def NobodyEarnsForEarlierTime {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop :=
  ∀ k,
    let old := d.c.acctOrEmpty k
    let new := d.after.acctOrEmpty k
    let was := Receipt.readBytes old.data
    let is_ := Receipt.readBytes new.data
    IsRecord new d.pid Receipt.size Receipt.marker →
    (HoldsReceipt old d.pid →
      is_.pool = was.pool ∧ (is_.startSlot = d.c.slot ∨ is_.startSlot = was.startSlot ∧ earning is_ ≤ earning was)) ∧
    (¬ HoldsReceipt old d.pid → is_.startSlot = d.c.slot)

/-- Every instruction, whoever sends it and with whatever accounts. -/
def NobodyEarnsEarlier : Prop := ∀ (op : UInt8) (d : Attempt BufferPoolsModule.dispatch op 0), d.ok →
  NobodyEarnsForEarlierTime d

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)

/-- What `NobodyEarnsForEarlierTime` says of one address. -/
def Fair (k : Pubkey) : Prop :=
  let old := d.c.acctOrEmpty k
  let new := d.after.acctOrEmpty k
  let was := Receipt.readBytes old.data
  let is_ := Receipt.readBytes new.data
  IsRecord new d.pid Receipt.size Receipt.marker →
  (HoldsReceipt old d.pid →
    is_.pool = was.pool ∧ (is_.startSlot = d.c.slot ∨ is_.startSlot = was.startSlot ∧ earning is_ ≤ earning was)) ∧
  (¬ HoldsReceipt old d.pid → is_.startSlot = d.c.slot)

/-- An account whose data and owner the call left. -/
theorem fair_kept {k : Pubkey} (data : (d.after.acctOrEmpty k).data = (d.c.acctOrEmpty k).data)
    (owner : (d.after.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner) : Fair d k := by
  intro record
  have held : HoldsReceipt (d.c.acctOrEmpty k) d.pid := by
    unfold HoldsReceipt
    rw [← data, ← owner]
    exact record.2
  refine ⟨fun _ => ?_, fun none_ => absurd held none_⟩
  rw [data]
  exact ⟨rfl, .inr ⟨rfl, Nat.le_refl _⟩⟩

/-- An account that the instruction does not name. -/
theorem fair_outside (ok : d.ok) {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (out : k ∉ keys) :
    Fair d k := by
  have same := d.after_of_onlyChanges ok only out
  exact fair_kept d (congrArg ChainAcct.data same) (congrArg ChainAcct.owner same)

/-- An account of which only the lamports changed. -/
theorem fair_paid (ok : d.ok) {k : Pubkey} {lamports : UInt64}
    (paid : d.committed.acctOrEmpty k = { d.c.acctOrEmpty k with lamports }) : Fair d k := by
  intro record
  have same : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := d.after_survivor ok record.1
  exact fair_kept d (by rw [same, paid]) (by rw [same, paid]) record

/-- An account that a call may have written, and the handler did not. -/
theorem fair_called (ok : d.ok) {k : Pubkey} (kept : Untouched d.c d.committed d.pid k) : Fair d k := by
  unfold Untouched at kept
  dsimp only at kept
  split at kept
  · exact fair_paid d ok kept.1
  · intro record
    have same : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := d.after_survivor ok record.1
    rw [same] at record
    exact absurd ((kept record.2.1).symm.trans record.2.2.2) (by decide)

end

theorem cancel (d : Cancel) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  have promises := CancelPromises.cancel_promises
  obtain ⟨only, _, _⟩ := promises.2.2.1 d ok
  by_cases is_ : k = d.receipt.key
  · subst is_
    intro _
    have after : Receipt.readBytes (d.after.acctOrEmpty d.receipt.key).data = _ := promises.2.1 d ok
    have allowed := (promises.1.2 d).mp ok
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [after]
      exact ⟨rfl, .inl rfl⟩
    · rw [after]
  · exact fair_outside d ok only (by simpa using is_)

theorem request (d : Request) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  have promises := ExitExamples.request_promises
  obtain ⟨only, _⟩ := promises.2.2.1 d ok
  by_cases is_ : k = d.receipt.key
  · subst is_
    intro _
    have after := (promises.2.1 d ok).1
    change Receipt.readBytes (d.after.acctOrEmpty d.receipt.key).data = _ at after
    have none_ : d.receipt.before.pendingWithdrawShares = 0 := ((promises.1.2 d).mp ok).2.2.2.2.2.2.2.1
    refine ⟨fun _ => ?_, fun absent => ?_⟩
    · rw [after]
      refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
      change _ - d.amount.toNat ≤ _ - d.receipt.before.pendingWithdrawShares.toNat
      rw [none_]
      exact Nat.sub_le_sub_left (Nat.zero_le _) _
    · exact absurd ((promises.1.2 d).mp ok).1.2.2.2.2.2.1.2 absent
  · exact fair_outside d ok only (by simpa using is_)

theorem forfeit (d : Forfeit) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  have promises := ExitExamples.forfeit_promises
  obtain ⟨only, poolData, _, poolRecord, _⟩ := promises.2.2.2.1 d ok
  by_cases is_ : k = d.receipt.key
  · subst is_
    intro _
    have after := promises.2.1 d ok
    change Receipt.readBytes (d.after.acctOrEmpty d.receipt.key).data = _ at after
    have held := ((promises.1.2 d).mp ok).1.2.2.2.2.2.1.2
    refine ⟨fun _ => ?_, fun absent => absurd held absent⟩
    rw [after]
    refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
    change (0 : Nat) - _ ≤ _
    rw [Nat.zero_sub]
    exact Nat.zero_le _
  · by_cases pool : k = d.pool.key
    · subst pool
      intro record
      have size : d.pool.new.data.size = Pool.size.toNat := poolRecord.2.2.1
      exact absurd (record.2.2.1.symm.trans size) (by decide)
    · exact fair_outside d ok only (by simp [is_, pool])

theorem close (d : CloseReceipt) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  have promises := ClosePromises.close_promises
  obtain ⟨closed, paid, only, _⟩ := promises.2.1 d ok
  by_cases is_ : k = d.receipt.key
  · subst is_
    intro record
    have same : d.after.acctOrEmpty d.receipt.key = d.committed.acctOrEmpty d.receipt.key :=
      d.after_survivor ok record.1
    exact absurd (same ▸ record.1) (fun alive => alive closed.1)
  · by_cases owner : k = d.owner.key
    · subst owner
      exact fair_paid d ok paid
    · exact fair_outside d ok only (by simp [is_, owner])

theorem initPool {kind : PoolKind} (d : InitPoolCall kind) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  have promises := InitPoolPromises.promises
  obtain ⟨only, _, paid⟩ := promises.2.2.1 kind d ok
  by_cases pool : k = d.pool.key
  · subst pool
    intro record
    have size := (promises.2.1 kind d ok).2.1.2.2.1
    exact absurd (record.2.2.1.symm.trans size) (by decide)
  · by_cases payer : k = d.payer.key
    · subst payer
      exact fair_paid d ok paid.2
    · exact fair_outside d ok only (by simp [pool, payer])

theorem deposit (d : Deposit) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  by_cases receipt : k = d.receipt.key
  · subst receipt
    intro _
    have after : Receipt.readBytes (d.after.acctOrEmpty d.receipt.key).data = _ :=
      (DepositPromises.receipt_has_more d ok).1
    have allowed := ((DepositPromises.only_and_always.2 d).1 ok).1
    refine ⟨fun held => ?_, fun _ => ?_⟩
    · have same : d.receipt.before.pool = d.pool.key := by
        rcases allowed.2.2.2.2.2.1 with first | used
        · exact absurd (first.1.symm.trans held.2.2) (by decide)
        · exact used.2.1
      rw [after]
      exact ⟨same.symm, .inl rfl⟩
    · rw [after]
  · by_cases pool : k = d.pool.key
    · subst pool
      intro record
      have size : d.pool.new.data.size = Pool.size.toNat := (DepositPromises.pool_has_more d ok).2.2.2.2.2.1
      exact absurd (record.2.2.1.symm.trans size) (by decide)
    · exact fair_called d ok (DepositPromises.others d k ok pool receipt)

theorem withdraw {kind : PoolKind} (d : Withdraw kind) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  by_cases receipt : k = d.receipt.key
  · subst receipt
    intro _
    obtain ⟨fewer, _, _, plain, queued⟩ := WithdrawPromises.receiptHasFewer d ok
    have held := ((WithdrawPromises.onlyAndAlways.2 d).1 ok).1.2.2.2.2.1.2
    refine ⟨fun _ => ?_, fun absent => absurd held absent⟩
    change d.receipt.after.pool = d.receipt.before.pool ∧ (d.receipt.after.startSlot = d.c.slot ∨
      d.receipt.after.startSlot = d.receipt.before.startSlot ∧ earning d.receipt.after ≤ earning d.receipt.before)
    unfold earning
    by_cases waits : d.waits
    · obtain ⟨left, new, _⟩ := queued waits
      have left : d.receipt.after.pendingWithdrawShares.toNat + d.shares =
        d.receipt.before.pendingWithdrawShares.toNat := left
      refine ⟨by rw [new], .inr ⟨by rw [new], ?_⟩⟩
      omega
    · have new := plain waits
      have same : d.receipt.after.pendingWithdrawShares = d.receipt.before.pendingWithdrawShares := by rw [new]
      refine ⟨by rw [new], .inr ⟨by rw [new], ?_⟩⟩
      rw [same]
      omega
  · by_cases pool : k = d.pool.key
    · subst pool
      intro record
      have size : d.pool.new.data.size = Pool.size.toNat := (WithdrawPromises.poolHasFewer d ok).2.2.2.2.2.1
      exact absurd (record.2.2.1.symm.trans size) (by decide)
    · exact fair_called d ok ((WithdrawPromises.nothingElse d ok).2 k pool receipt)

/-- An attempt that passes this many accounts, as one of the operation. -/
def named {op : UInt8} (d : Attempt BufferPoolsModule.dispatch op 0) {n : Nat} (count : d.metas.length = n) :
    Attempt BufferPoolsModule.dispatch op n := { d with enough := Nat.le_of_eq count.symm }

theorem nobody_earns_earlier : NobodyEarnsEarlier := fun op d ok => by
  obtain ⟨st, post, mem, sp, slot, _, _, _, _, _, _, _, _, run, commit, _⟩ := d.ran ok
  have member := (Program.onlyListed d.c d.committed d.metas d.sg d.ix d.pid d.fits
    ⟨st, post, mem, sp, slot, run, commit⟩).2
  rw [d.opcode.2] at member
  simp only [opcodes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact initPool (kind := .crossMarginBuffer) (named d ((InitPoolPromises.promises.1.1 .crossMarginBuffer) d ok)) ok
  · exact deposit (named d (DepositPromises.only_and_always.1 d ok)) ok
  · exact withdraw (kind := .crossMarginBuffer) (named d ((WithdrawPromises.onlyAndAlways.1 .crossMarginBuffer) d ok))
      ok
  · exact close (named d (ClosePromises.close_promises.1.1 d ok)) ok
  · exact request (named d (ExitExamples.request_promises.1.1 d ok)) ok
  · exact cancel (named d (CancelPromises.cancel_promises.1.1 d ok)) ok
  · exact forfeit (named d (ExitExamples.forfeit_promises.1.1 d ok)) ok
  · exact initPool (kind := .bankruptcyBuffer) (named d ((InitPoolPromises.promises.1.1 .bankruptcyBuffer) d ok)) ok
  · exact withdraw (kind := .bankruptcyBuffer) (named d ((WithdrawPromises.onlyAndAlways.1 .bankruptcyBuffer) d ok)) ok

end Percolator.BufferPools.Proofs.EarningPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.EarningPromises."
