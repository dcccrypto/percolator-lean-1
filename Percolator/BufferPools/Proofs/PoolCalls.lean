import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.TransactionStepWhere
import Percolator.BufferPools.Proofs.EarningPromises

/-!
# What one instruction does to a pool, and what it signs with it

`on_pool`: an instruction of this program is a deposit into the pool `k`, a withdrawal from it, or it adds no share to
it. In the last case it makes no call that `k` signs, unless it creates another pool: then it changes only empty
accounts and lamports. From the promises of the nine operations.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.PoolCalls

open LeanSVM LeanSVM.Verify Percolator Percolator.BufferPoolsModule Percolator.BufferPools.Audit
open Percolator.BufferPoolsModule.Rec (Pool Receipt)
open Percolator.BufferPools.Proofs.EarningPromises (named)

def poolIn (c : Chain) (k : Pubkey) : Pool := Pool.readBytes (c.acctOrEmpty k).data

/-- The two attempts are the same run: only the number of accounts that the type asks for differs. -/
structure SameRun {entry entry' : Ptr → SolanaM Unit} {op op' : UInt8} {n n' : Nat} (e : Attempt entry op n)
    (d : Attempt entry' op' n') : Prop where
  chain : e.c = d.c
  pid : e.pid = d.pid
  signers : e.sg = d.sg
  calls : e.calls = d.calls
  committed : e.committed = d.committed
  cpi : e.cpi = d.cpi
  linked : e.linked = d.linked

/-- Every account that had data keeps it, and its owner. -/
def DataStays (c c' : Chain) : Prop := ∀ a, (c.acctOrEmpty a).data.size ≠ 0 →
  (c'.acctOrEmpty a).owner = (c.acctOrEmpty a).owner ∧ (c'.acctOrEmpty a).data = (c.acctOrEmpty a).data

inductive OnPool {op : UInt8} (d : Attempt dispatch op 0) (k : Pubkey) : Prop where
  | deposit (e : Deposit) (ok : e.ok) (same : SameRun e d) (pool : e.pool.key = k)
  | withdraw {kind : PoolKind} (e : Withdraw kind) (ok : e.ok) (same : SameRun e d) (pool : e.pool.key = k)
  | silent (fewer : (poolIn d.committed k).totalShares.toNat ≤ (poolIn d.c k).totalShares.toNat)
      (unsigned : ∀ call ∈ d.calls, ∀ writable, ¬ call.hasAccount k writable true)
  | newPool (same : DataStays d.c d.committed)

section
variable {op : UInt8} {d : Attempt dispatch op 0} {k : Pubkey}

private theorem same_shares (same : (d.committed.acctOrEmpty k).data = (d.c.acctOrEmpty k).data) :
    (poolIn d.committed k).totalShares.toNat ≤ (poolIn d.c k).totalShares.toNat := by
  unfold poolIn
  rw [same]
  exact Nat.le_refl _

private theorem no_calls (none : d.calls = []) :
    ∀ call ∈ d.calls, ∀ writable, ¬ call.hasAccount k writable true := by
  intro call made
  rw [none] at made
  cases made

/-- A receipt is no pool. -/
private theorem apart {c : Chain} {pid r : Pubkey} (is : IsRecord (c.acctOrEmpty k) pid Pool.size Pool.marker)
    (other : IsRecord (c.acctOrEmpty r) pid Receipt.size Receipt.marker) : k ≠ r := fun same => by
  subst same
  exact absurd (is.2.2.2.symm.trans other.2.2.2) (by decide)

/-- Who signs a declared call, read from the accounts that it names. -/
private theorem signer_named {call : CpiCall} {program : Pubkey} {accounts : List (Pubkey × Bool × Bool)}
    {data : List UInt8} (is : call.Is program accounts data) {writable : Bool}
    (has : call.hasAccount k writable true) : ∃ a ∈ accounts, a.1 = k ∧ a.2.2 = true := by
  unfold CpiCall.hasAccount at has
  rw [is.2.1] at has
  obtain ⟨a, listed, eq⟩ := List.mem_map.mp has
  obtain ⟨key, flags⟩ := Prod.mk.inj eq
  exact ⟨a, listed, pubkeyToBytes_injective key, congrArg Prod.snd flags⟩

end

private theorem initPool {op : UInt8} {k : Pubkey} {d : Attempt dispatch op 0} {kind : PoolKind}
    (e : InitPoolCall kind) (ok : e.ok) (same : SameRun e d) : OnPool d k := by
  obtain ⟨only, made, paid⟩ := InitPoolPromises.promises.2.2.1 kind e ok
  refine .newPool fun a some_ => ?_
  rw [← same.chain] at some_ ⊢
  rw [← same.committed]
  by_cases payer : a = e.payer.key
  · subst payer
    have after : e.committed.acctOrEmpty e.payer.key = _ := paid.2
    rw [after]
    exact ⟨rfl, rfl⟩
  · have pool : a ≠ e.pool.key := fun is => some_ (is ▸ made.1.2)
    rw [only a (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨payer, pool⟩)]
    exact ⟨rfl, rfl⟩

private theorem deposit {op : UInt8} {k : Pubkey} {d : Attempt dispatch op 0} (e : Deposit) (ok : e.ok)
    (same : SameRun e d) (is : IsRecord (d.c.acctOrEmpty k) d.pid Pool.size Pool.marker) (unsigned : k ∉ d.sg) :
    OnPool d k := by
  by_cases here : e.pool.key = k
  · exact .deposit e ok same here
  obtain ⟨-, made, calls, asked⟩ := DepositPromises.asks e ok
  have signed : e.owner.key ∈ d.sg := same.signers ▸ (DepositPromises.did e ok).1.1.2.2.2.1
  rw [← same.chain, ← same.pid] at is
  have receipt : k ≠ e.receipt.key := by
    obtain ⟨-, -, -, -, account, use, -⟩ := (DepositPromises.did e ok).1.1
    intro same_
    subst same_
    exact absurd (is.2.2.1.symm.trans account.2.2) (by decide)
  refine .silent (same_shares ?_) fun call listed writable has => ?_
  · rw [← same.chain, ← same.committed]
    exact congrArg (·.data) (DepositPromises.ours_stay (DepositPromises.others e k ok (Ne.symm here) receipt) is.2.1).1
  · rw [← same.calls, calls, List.mem_singleton] at listed
    subst listed
    obtain ⟨a, member, key, flag⟩ := signer_named asked has
    simp only [Deposit.asked, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Bool.noConfusion flag
      | exact unsigned (key ▸ signed)

private theorem withdraw {op : UInt8} {k : Pubkey} {d : Attempt dispatch op 0} {kind : PoolKind} (e : Withdraw kind)
    (ok : e.ok) (same : SameRun e d) (is : IsRecord (d.c.acctOrEmpty k) d.pid Pool.size Pool.marker) :
    OnPool d k := by
  by_cases here : e.pool.key = k
  · exact .withdraw e ok same here
  obtain ⟨made, calls, asked⟩ := WithdrawPromises.pays e ok
  rw [← same.chain, ← same.pid] at is
  have receipt : k ≠ e.receipt.key := apart is (WithdrawPromises.did e ok).1.1.2.2.2.2.1
  refine .silent (same_shares ?_) fun call listed writable has => ?_
  · rw [← same.chain, ← same.committed]
    exact congrArg (·.data) (DepositPromises.ours_stay
      ((WithdrawPromises.nothingElse e ok).2 k (Ne.symm here) receipt) is.2.1).1
  · rw [← same.calls, calls, List.mem_singleton] at listed
    subst listed
    obtain ⟨a, member, key, flag⟩ := signer_named asked has
    simp only [Withdraw.asked, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Bool.noConfusion flag
      | exact here key

private theorem forfeit {op : UInt8} {k : Pubkey} {d : Attempt dispatch op 0} (e : Forfeit) (ok : e.ok)
    (same : SameRun e d) (is : IsRecord (d.c.acctOrEmpty k) d.pid Pool.size Pool.marker) : OnPool d k := by
  have promises := ExitExamples.forfeit_promises
  obtain ⟨only, -, -, pool, -, none⟩ := promises.2.2.2.1 e ok
  refine .silent ?_ (no_calls (same.calls ▸ none))
  rw [← same.chain, ← same.pid] at is
  rw [← same.chain, ← same.committed]
  by_cases here : k = e.pool.key
  · subst here
    have stays : e.committed.acctOrEmpty e.pool.key = e.after.acctOrEmpty e.pool.key :=
      (e.after_survivor ok pool.1).symm
    unfold poolIn
    rw [stays]
    exact Nat.le_of_add_right_le (Nat.le_of_eq (promises.2.2.1 e ok).2)
  · have receipt : k ≠ e.receipt.key := apart is ((promises.1.2 e).mp ok).1.2.2.2.2.2.1
    unfold poolIn
    rw [only k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨here, receipt⟩)]
    exact Nat.le_refl _

private theorem close {op : UInt8} {k : Pubkey} {d : Attempt dispatch op 0} (e : CloseReceipt) (ok : e.ok)
    (same : SameRun e d) (is : IsRecord (d.c.acctOrEmpty k) d.pid Pool.size Pool.marker) : OnPool d k := by
  have promises := ClosePromises.close_promises
  obtain ⟨-, paid, only, none⟩ := promises.2.1 e ok
  refine .silent (same_shares ?_) (no_calls (same.calls ▸ none))
  rw [← same.chain, ← same.pid] at is
  rw [← same.chain, ← same.committed]
  have receipt : k ≠ e.receipt.key := apart is ((promises.1.2 e).mp ok).2.2.2.2.1
  by_cases owner : k = e.owner.key
  · subst owner
    exact congrArg (·.data) paid
  · rw [only k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨receipt, owner⟩)]

private theorem request {op : UInt8} {k : Pubkey} {d : Attempt dispatch op 0} (e : Request) (ok : e.ok)
    (same : SameRun e d) (is : IsRecord (d.c.acctOrEmpty k) d.pid Pool.size Pool.marker) : OnPool d k := by
  have promises := ExitExamples.request_promises
  obtain ⟨only, -, -, none⟩ := promises.2.2.1 e ok
  refine .silent (same_shares ?_) (no_calls (same.calls ▸ none))
  rw [← same.chain, ← same.pid] at is
  rw [← same.chain, ← same.committed]
  have receipt : k ≠ e.receipt.key := apart is ((promises.1.2 e).mp ok).1.2.2.2.2.2.1
  rw [only k fun m => receipt (List.mem_singleton.mp m)]

private theorem cancel {op : UInt8} {k : Pubkey} {d : Attempt dispatch op 0} (e : Cancel) (ok : e.ok)
    (same : SameRun e d) (is : IsRecord (d.c.acctOrEmpty k) d.pid Pool.size Pool.marker) : OnPool d k := by
  have promises := CancelPromises.cancel_promises
  obtain ⟨only, -, -, none⟩ := promises.2.2.1 e ok
  refine .silent (same_shares ?_) (no_calls (same.calls ▸ none))
  rw [← same.chain, ← same.pid] at is
  rw [← same.chain, ← same.committed]
  have receipt : k ≠ e.receipt.key := apart is ((promises.1.2 e).mp ok).2.2.1
  rw [only k fun m => receipt (List.mem_singleton.mp m)]

private theorem same_named {op : UInt8} (d : Attempt dispatch op 0) {n : Nat} (count : d.metas.length = n) :
    SameRun (named d count) d := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem on_pool {op : UInt8} (d : Attempt dispatch op 0) (ok : d.ok) {k : Pubkey}
    (is : IsRecord (d.c.acctOrEmpty k) d.pid Pool.size Pool.marker) (unsigned : k ∉ d.sg) : OnPool d k := by
  have ran : RanCalling (CheckedDispatch.dispatchRows BufferPoolsModule.rows PErr.invalidInstruction) d.c d.metas d.sg
      d.ix d.pid d.committed d.calls := dispatch_rows ▸ d.ran ok
  obtain ⟨-, handler, member, -⟩ := RanCalling.row d.fits ran (by decide)
  rw [d.opcode.2] at member
  simp only [BufferPoolsModule.rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact initPool (kind := .crossMarginBuffer) (named d ((InitPoolPromises.promises.1.1 .crossMarginBuffer) d ok)) ok
      (same_named d _)
  · exact deposit (named d (DepositPromises.only_and_always.1 d ok)) ok (same_named d _) is unsigned
  · exact withdraw (kind := .crossMarginBuffer) (named d ((WithdrawPromises.onlyAndAlways.1 .crossMarginBuffer) d ok))
      ok
      (same_named d _) is
  · exact close (named d (ClosePromises.close_promises.1.1 d ok)) ok (same_named d _) is
  · exact request (named d (ExitExamples.request_promises.1.1 d ok)) ok (same_named d _) is
  · exact cancel (named d (CancelPromises.cancel_promises.1.1 d ok)) ok (same_named d _) is
  · exact forfeit (named d (ExitExamples.forfeit_promises.1.1 d ok)) ok (same_named d _) is
  · exact initPool (kind := .bankruptcyBuffer) (named d ((InitPoolPromises.promises.1.1 .bankruptcyBuffer) d ok)) ok
      (same_named d _)
  · exact withdraw (kind := .bankruptcyBuffer) (named d ((WithdrawPromises.onlyAndAlways.1 .bankruptcyBuffer) d ok)) ok
      (same_named d _) is

/-- An instruction of this program in a history, as one attempt. -/
theorem attempt_of {dep : Deployment} {good : VerifyCpiHandler → List (List UInt8) → Prop} {c c' : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (program : dep.entrypoint = dispatch) (run : EntryStepWhere dep good c (.ours metas sg data calls) c') :
    ∃ (op : UInt8) (d : Attempt dispatch op 0), d.ok ∧ good d.cpi d.linked ∧ d.c = c ∧ d.pid = dep.progId ∧
      d.sg = sg ∧ d.calls = calls ∧ d.committed = c' := by
  have bounds := run.step.ran.1
  obtain ⟨cpi, linked, returns, post, holds, policy, -, -, unlinked, ok, recorded, after, accepted⟩ := run
  rw [program] at ok
  have ran : RanCalling (CheckedDispatch.dispatchRows BufferPoolsModule.rows PErr.invalidInstruction) c metas sg data
      dep.progId (commitIx c metas sg post) calls := by
    rw [← dispatch_rows]
    exact ⟨{ serializeTxWithCpi c metas sg data dep.progId cpi with
        linkedCalleeProgs := linked, cpiReturnDataHandler := returns }, post,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, ok, rfl, recorded⟩
  obtain ⟨long, -⟩ := RanCalling.row bounds ran (by decide)
  let d : Attempt dispatch (byteArrayRead data 0) 0 :=
    { c := c, pid := dep.progId, sg := sg, ix := data, metas := metas, cpi := cpi, linked := linked,
      returns := returns, enough := Nat.zero_le _, fits := bounds, opcode := ⟨long, rfl⟩,
      policy := policy, unlinked := unlinked }
  have done : dispatch ACC_MEM_LO d.start = .ok () post := ok
  refine ⟨_, d, ⟨post, ok, accepted⟩, holds, rfl, rfl, rfl, ?_, ?_⟩
  · unfold Attempt.calls
    rw [d.result_of_run done accepted]
    exact recorded
  · unfold Attempt.committed
    rw [d.result_of_run done accepted]
    exact after.symm

end Percolator.BufferPools.Proofs.PoolCalls

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.PoolCalls."
