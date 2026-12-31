import LeanSVM.Verify.PromiseHistory
import Percolator.BufferPools.Audit.BufferPoolsHistory
import Percolator.BufferPools.Proofs.EarningPromises

/-!
# What one instruction does to the pools and receipts

`at_ pid c k` is the record that account `k` holds for the program, if any. `Change` is all that one of the nine
instructions does to these records. It follows from the promises about the single instructions. The proofs over
histories (`Proofs/History.lean`) use `Change` and nothing else of the program.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.History
open LeanSVM LeanSVM.Verify Percolator.BufferPoolsModule Percolator.BufferPools.Audit
open Percolator.BufferPoolsModule.Rec (Pool Receipt)
open Percolator.BufferPools.Proofs.EarningPromises (named)

/-! ### Records -/

inductive Rec where
  | none
  | pool (P : Pool)
  | receipt (R : Receipt)

/-- An account of the program with this size and this marker. Lamports are not looked at. -/
def Is (pid : Pubkey) (size : UInt64) (tag : UInt32) (a : ChainAcct) : Prop :=
  a.owner = pid ∧ a.data.size = size.toNat ∧ byteArrayReadU32 a.data 0 = tag

instance (pid : Pubkey) (size : UInt64) (tag : UInt32) (a : ChainAcct) : Decidable (Is pid size tag a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def look (pid : Pubkey) (a : ChainAcct) : Rec :=
  if Is pid Pool.size Pool.marker a then .pool (Pool.readBytes a.data)
  else if Is pid Receipt.size Receipt.marker a then .receipt (Receipt.readBytes a.data)
  else .none

def at_ (pid : Pubkey) (c : Chain) (k : Pubkey) : Rec := look pid (c.acctOrEmpty k)

variable {pid : Pubkey} {a b : ChainAcct} {c c' : Chain} {k : Pubkey}

theorem Is.unique {s t : UInt64} {m n : UInt32} (x : Is pid s m a) (y : Is pid t n a) : m = n :=
  x.2.2.symm.trans y.2.2

theorem look_pool (is : Is pid Pool.size Pool.marker a) : look pid a = .pool (Pool.readBytes a.data) := by
  unfold look
  rw [ite_eq_left is]

theorem look_receipt (is : Is pid Receipt.size Receipt.marker a) :
    look pid a = .receipt (Receipt.readBytes a.data) := by
  unfold look
  rw [ite_eq_right (fun other => absurd (other.unique is) (by decide)), ite_eq_left is]

theorem look_none (no : ∀ s m, Is pid s m a → m ≠ Pool.marker ∧ m ≠ Receipt.marker) : look pid a = .none := by
  unfold look
  rw [ite_eq_right (fun is => (no _ _ is).1 rfl), ite_eq_right (fun is => (no _ _ is).2 rfl)]

theorem look_foreign (other : a.owner ≠ pid) : look pid a = .none := look_none fun _ _ is => absurd is.1 other

theorem look_unused (zero : byteArrayReadU32 a.data 0 = 0) : look pid a = .none :=
  look_none fun _ _ is => by
    rw [← is.2.2, zero]
    decide

theorem look_empty (empty : a.data.size = 0) : look pid a = .none := by
  unfold look
  rw [ite_eq_right fun is => absurd (empty.symm.trans is.2.1) (by decide),
    ite_eq_right fun is => absurd (empty.symm.trans is.2.1) (by decide)]

theorem of_pool {P : Pool} (seen : look pid a = .pool P) :
    Is pid Pool.size Pool.marker a ∧ P = Pool.readBytes a.data := by
  unfold look at seen
  split at seen
  · next is => exact ⟨is, (Rec.pool.inj seen).symm⟩
  · split at seen
    all_goals cases seen

theorem of_receipt {R : Receipt} (seen : look pid a = .receipt R) :
    Is pid Receipt.size Receipt.marker a ∧ R = Receipt.readBytes a.data := by
  unfold look at seen
  split at seen
  · cases seen
  · split at seen
    · next is => exact ⟨is, (Rec.receipt.inj seen).symm⟩
    · cases seen

/-! ### An account that an instruction leaves alone -/

/-- `b` is `a`, with no less SOL. -/
def Same (a b : ChainAcct) : Prop := b = { a with lamports := b.lamports } ∧ a.lamports ≤ b.lamports

theorem Same.of_eq (eq : b = a) : Same a b := by
  subst eq
  exact ⟨rfl, UInt64.le_refl _⟩

theorem Same.look (same : Same a b) : look pid b = look pid a := by
  rw [same.1]
  rfl

theorem Same.trans {d : ChainAcct} (first : Same a b) (then_ : Same b d) : Same a d :=
  ⟨then_.1.trans (by rw [first.1]), UInt64.le_trans first.2 then_.2⟩

theorem Same.live (same : Same a b) (live : a.lamports ≠ 0) : b.lamports ≠ 0 := fun zero => live <| by
  have least := UInt64.le_iff_toNat_le.mp same.2
  rw [zero] at least
  exact UInt64.toNat_inj.mp (Nat.le_zero.mp least)

/-- A record is the same. What was none does not become one. -/
def Kept (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  (at_ pid c k ≠ .none → Same (c.acctOrEmpty k) (c'.acctOrEmpty k)) ∧ (at_ pid c k = .none → at_ pid c' k = .none)

theorem Kept.of_same (same : Same (c.acctOrEmpty k) (c'.acctOrEmpty k)) : Kept pid c c' k :=
  ⟨fun _ => same, fun none_ => same.look.trans none_⟩

theorem Kept.of_eq (eq : c'.acctOrEmpty k = c.acctOrEmpty k) : Kept pid c c' k := .of_same (.of_eq eq)

theorem Kept.look (kept : Kept pid c c' k) : at_ pid c' k = at_ pid c k := by
  by_cases none_ : at_ pid c k = .none
  · exact (kept.2 none_).trans none_.symm
  · exact (kept.1 none_).look

/-- An account whose first bytes are zero is no record. -/
theorem look_blank (blank : ∀ i, i < 4 → i < a.data.size → byteArrayRead a.data i = 0) : look pid a = .none := by
  by_cases long : 4 ≤ a.data.size
  · refine look_unused ?_
    unfold byteArrayReadU32
    simp only [blank _ (by decide : 0 < 4) (by omega), blank _ (by decide : 0 + 1 < 4) (by omega),
      blank _ (by decide : 0 + 2 < 4) (by omega), blank _ (by decide : 0 + 3 < 4) (by omega)]
    decide
  · unfold look
    have small {size : UInt64} (large : 4 ≤ size.toNat) (is : a.data.size = size.toNat) : False := by omega
    rw [ite_eq_right fun is => small (by decide) is.2.1, ite_eq_right fun is => small (by decide) is.2.1]

/-! ### One instruction -/

def held : Rec → Nat
  | .receipt R => R.shares.toNat
  | _ => 0

/-- What is always true of a receipt `R` and its pool `P`: at most its own shares are requested, and only in a pool with
    a waiting time. -/
def Asked (P : Pool) (R : Receipt) : Prop :=
  R.pendingWithdrawShares ≤ R.shares ∧ (R.pendingWithdrawShares ≠ 0 → P.withdrawDelaySlots ≠ 0)

/-- A receipt of the pool `p`, or none. -/
def NoneOrOf (p : Pubkey) (r : Rec) : Prop := r = .none ∨ ∃ R, r = .receipt R ∧ R.pool = p

/-- A pool can sign with its own address, made of its kind, its market and its two waiting times. -/
def Signs (pid k : Pubkey) (P : Pool) : Prop := ∀ kind : PoolKind, P.poolKind = kind.byte →
  DslPdaExt.IsProgramAddress (u32ToLeBytes kind.tag ++ pubkeyToBytes P.market ++ u64ToLeBytes P.cooldownSlots ++
    u64ToLeBytes P.withdrawDelaySlots) P.bump pid k

theorem byte_inj {a b : PoolKind} (same : a.byte = b.byte) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd same (by decide)

inductive Change (pid : Pubkey) (signers : List Pubkey) (c c' : Chain) : Prop where
  | newPool {p : Pubkey} {P : Pool} (real : p ≠ Pubkey.zero) (free : at_ pid c p = .none)
      (now : at_ pid c' p = .pool P) (empty : P.totalShares = 0) (live : (c'.acctOrEmpty p).lamports ≠ 0)
      (rest : ∀ k, k ≠ p → Kept pid c c' k) (signs : Signs pid p P)
  /-- The receipt `r` of the pool `p` is made, changed or closed, and the number of shares follows. -/
  | receipt {p r : Pubkey} {P : Pool} {total : UInt64} (pool : at_ pid c p = .pool P)
      (now : at_ pid c' p = .pool { P with totalShares := total })
      (old : NoneOrOf p (at_ pid c r)) (new : NoneOrOf p (at_ pid c' r))
      (signed : ∀ R, at_ pid c r = .receipt R → R.owner ∈ signers)
      (asked : ∀ R, at_ pid c' r = .receipt R → Asked P R)
      (follows : P.totalShares = 0 ∧ held (at_ pid c' r) + 1000 ≤ total.toNat + held (at_ pid c r) ∨
        total.toNat + held (at_ pid c r) = P.totalShares.toNat + held (at_ pid c' r) ∧
        (P.totalShares = 0 → held (at_ pid c' r) ≤ held (at_ pid c r)))
      (live : (c'.acctOrEmpty p).lamports ≠ 0 ∧ (at_ pid c' r ≠ .none → (c'.acctOrEmpty r).lamports ≠ 0))
      (rest : ∀ k, k ≠ p → k ≠ r → Kept pid c c' k)

/-- What holds of the records in every chain that the program can be in. `shares p k` are the shares of the pool `p`
    that account `k` holds. -/
def sharesOf (pid : Pubkey) (c : Chain) (p k : Pubkey) : Nat :=
  match at_ pid c k with
  | .receipt R => if R.pool = p then R.shares.toNat else 0
  | _ => 0

structure Good (pid : Pubkey) (c : Chain) : Prop where
  live : ∀ k, at_ pid c k ≠ .none → (c.acctOrEmpty k).lamports ≠ 0
  home : ∀ k R, at_ pid c k = .receipt R → ∃ P, at_ pid c R.pool = .pool P ∧ Asked P R
  covered : ∀ p P, at_ pid c p = .pool P → ∀ keys : List Pubkey, keys.Nodup →
    (keys.map (sharesOf pid c p)).sum + 1000 ≤ P.totalShares.toNat ∨
    P.totalShares = 0 ∧ (keys.map (sharesOf pid c p)).sum = 0

/-! ### The nine instructions -/

section Attempt
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)

theorem committed_of (ok : d.ok) {size : UInt64} {tag : UInt32} (is : IsRecord (d.after.acctOrEmpty k) d.pid size tag) :
    d.committed.acctOrEmpty k = d.after.acctOrEmpty k := (d.after_survivor ok is.1).symm

theorem pool_now (ok : d.ok) (is : IsRecord (d.after.acctOrEmpty k) d.pid Pool.size Pool.marker) :
    at_ d.pid d.committed k = .pool (Pool.readBytes (d.after.acctOrEmpty k).data) ∧
      (d.committed.acctOrEmpty k).lamports ≠ 0 := by
  unfold at_
  rw [committed_of d ok is]
  exact ⟨look_pool is.2, is.1⟩

theorem receipt_now (ok : d.ok) (is : IsRecord (d.after.acctOrEmpty k) d.pid Receipt.size Receipt.marker) :
    at_ d.pid d.committed k = .receipt (Receipt.readBytes (d.after.acctOrEmpty k).data) ∧
      (d.committed.acctOrEmpty k).lamports ≠ 0 := by
  unfold at_
  rw [committed_of d ok is]
  exact ⟨look_receipt is.2, is.1⟩

theorem kept_out {keys : List Pubkey} (only : d.OnlyChanges keys) (out : k ∉ keys) : Kept d.pid d.c d.committed k :=
  .of_eq (only k out)

/-- An account that a call may have written, and the instruction itself did not. -/
theorem kept_called (ours : (d.c.acctOrEmpty k).owner = d.pid → Same (d.c.acctOrEmpty k) (d.committed.acctOrEmpty k))
    (given : (d.c.acctOrEmpty k).owner ≠ d.pid → (d.committed.acctOrEmpty k).owner = d.pid → ∀ i,
      i < (d.committed.acctOrEmpty k).data.size → i < 10240 → (d.committed.acctOrEmpty k).data.get! i = 0) :
    Kept d.pid d.c d.committed k := by
  by_cases mine : (d.c.acctOrEmpty k).owner = d.pid
  · exact .of_same (ours mine)
  refine ⟨fun there => absurd (look_foreign mine) there, fun _ => ?_⟩
  by_cases now : (d.committed.acctOrEmpty k).owner = d.pid
  · exact look_blank fun i few inside => given mine now i inside (by omega)
  · exact look_foreign now

end Attempt

/-- What `Change` needs of the chain before: every receipt has its pool. -/
abbrev Home (pid : Pubkey) (c : Chain) : Prop :=
  ∀ k R, at_ pid c k = .receipt R → ∃ P, at_ pid c R.pool = .pool P ∧ Asked P R

/-- The pool and the System program are different accounts of the call. -/
theorem initPool_real {kind : PoolKind} (d : InitPoolCall kind) (ok : d.ok) : d.pool.key ≠ Pubkey.zero := by
  obtain ⟨meets, made⟩ := InitPoolPromises.success d ok
  obtain ⟨count, distinct, -⟩ := (InitPoolPromises.meets_iff d).mp meets
  have few : (d.metas.map (·.key)).length = 7 := (List.length_map _).trans count
  intro same
  refine absurd ?_ (List.pairwise_iff_getElem.mp distinct 0 6 (few ▸ by decide) (few ▸ by decide) (by decide))
  simp only [List.getElem_map]
  exact same.trans made.system.symm

theorem initPool_step {kind : PoolKind} (d : InitPoolCall kind) (ok : d.ok) (notSystem : d.pid ≠ systemProgId) :
    Change d.pid d.sg d.c d.committed := by
  obtain ⟨_, is, bump, canon, new⟩ := InitPoolPromises.promises.2.1 kind d ok
  obtain ⟨only, made, paid⟩ := InitPoolPromises.promises.2.2.1 kind d ok
  have now := pool_now (k := d.pool.key) d ok is
  refine .newPool (p := d.pool.key) (initPool_real d ok)
    (look_foreign fun mine => notSystem (mine.symm.trans made.1.1)) now.1 (congrArg Pool.totalShares new) now.2
    (fun k other => ?_) fun other isKind => ?_
  rotate_left
  · change (d.pool.after).poolKind = other.byte at isKind
    change DslPdaExt.IsProgramAddress (u32ToLeBytes other.tag ++ pubkeyToBytes (d.pool.after).market ++
      u64ToLeBytes (d.pool.after).cooldownSlots ++ u64ToLeBytes (d.pool.after).withdrawDelaySlots)
      (d.pool.after).bump _ _
    rw [new] at isKind ⊢
    have same : other = kind := byte_inj (isKind.symm.trans (by cases kind <;> rfl))
    have spec := tryFindPda_some_spec _ _ (show tryFindPda d.seeds (pubkeyToBytes d.pid) = _ from canon)
    have seeds : d.seeds = u32ToLeBytes kind.tag ++ pubkeyToBytes d.mkt.key ++ u64ToLeBytes d.cooldown ++
        u64ToLeBytes d.delay := by
      cases kind
      all_goals rfl
    rw [same, ← seeds]
    exact ⟨spec.2.2.1.symm, spec.2.2.2.2.1⟩
  by_cases payer : k = d.payer.key
  · subst payer
    by_cases need : 0 < missing d.c.rent d.pool Pool.size
    · have wallet : d.payer.old.owner = systemProgId :=
        (InitPoolPromises.success d ok).2.created.payerSystem (Nat.lt_of_sub_pos need)
      have after : d.payer.committed.owner = systemProgId := (congrArg ChainAcct.owner paid.2).trans wallet
      exact ⟨fun there => absurd (look_foreign fun mine => notSystem (mine.symm.trans wallet)) there,
        fun _ => look_foreign fun mine => notSystem (mine.symm.trans after)⟩
    · refine .of_eq (paid.2.trans ?_)
      have all : d.payer.committed.lamports = d.payer.old.lamports := UInt64.toNat_inj.mp (by
        have := paid.1
        omega)
      rw [all]
      rfl
  · exact kept_out d only (by simp [other, payer])

/-- An instruction that writes the receipt `r` alone, and its pool stays. -/
theorem receipt_only {signers : List Pubkey} {r : Pubkey} {R : Receipt} (home : Home pid c)
    (live : ∀ k, at_ pid c k ≠ .none → (c.acctOrEmpty k).lamports ≠ 0) (was : at_ pid c r = .receipt R)
    (signed : R.owner ∈ signers) (new : at_ pid c' r = .none ∧ R.shares = 0 ∨ ∃ S, at_ pid c' r = .receipt S ∧
      S.pool = R.pool ∧ S.shares = R.shares ∧ ∀ P, at_ pid c R.pool = .pool P → Asked P S)
    (alive : at_ pid c' r ≠ .none → (c'.acctOrEmpty r).lamports ≠ 0)
    (rest : ∀ k, k ≠ r → Kept pid c c' k) : Change pid signers c c' := by
  obtain ⟨P, pool, _⟩ := home _ _ was
  have apart : R.pool ≠ r := fun same => by
    rw [same, was] at pool
    cases pool
  have poolKept := rest _ apart
  have there : at_ pid c R.pool ≠ .none := fun none_ => by
    rw [pool] at none_
    cases none_
  have equal : held (at_ pid c' r) = held (at_ pid c r) := by
    rcases new with ⟨now, zero⟩ | ⟨S, now, -, same, -⟩
    · rw [was, now]
      exact (congrArg UInt64.toNat zero).symm
    · rw [was, now]
      exact congrArg UInt64.toNat same
  refine .receipt (p := R.pool) (r := r) (total := P.totalShares) pool (poolKept.look.trans pool) (.inr ⟨_, was, rfl⟩)
    ?_ ?_ ?_ (.inr ⟨by rw [equal], fun _ => Nat.le_of_eq equal⟩)
    ⟨(poolKept.1 there).live (live _ there), alive⟩ fun k _ => rest k
  · rcases new with ⟨now, -⟩ | ⟨S, now, same, -⟩
    · exact .inl now
    · exact .inr ⟨S, now, same⟩
  · intro R' seen
    cases was.symm.trans seen
    exact signed
  · intro S' seen
    rcases new with ⟨now, -⟩ | ⟨S, now, -, -, asked⟩
    · cases now.symm.trans seen
    · cases now.symm.trans seen
      exact asked P pool

theorem cancel_step (d : Cancel) (ok : d.ok) (good : Good d.pid d.c) : Change d.pid d.sg d.c d.committed := by
  have promises := CancelPromises.cancel_promises
  obtain ⟨only, _, is, _⟩ := promises.2.2.1 d ok
  have allowed := (promises.1.2 d).mp ok
  have now := receipt_now (k := d.receipt.key) d ok is
  have after : Receipt.readBytes (d.after.acctOrEmpty d.receipt.key).data = _ := promises.2.1 d ok
  rw [after] at now
  exact receipt_only good.home good.live (look_receipt allowed.2.2.1.2) (allowed.2.2.2.2.1 ▸ allowed.2.2.2.2.2.1)
    (.inr ⟨_, now.1, rfl, rfl, fun _ _ => ⟨UInt64.zero_le, fun some_ => absurd rfl some_⟩⟩) (fun _ => now.2)
    fun k (other : k ≠ d.receipt.key) => kept_out d only (by simpa using other)

theorem request_step (d : Request) (ok : d.ok) (good : Good d.pid d.c) : Change d.pid d.sg d.c d.committed := by
  have promises := ExitExamples.request_promises
  obtain ⟨only, _, is, _⟩ := promises.2.2.1 d ok
  obtain ⟨⟨-, -, -, signed, -, record, home, owner, poolIs, -⟩, -, -, few, -, -, waits, -⟩ := (promises.1.2 d).mp ok
  have now := receipt_now (k := d.receipt.key) d ok is
  have after : Receipt.readBytes (d.after.acctOrEmpty d.receipt.key).data = _ := (promises.2.1 d ok).1
  rw [after] at now
  refine receipt_only good.home good.live (look_receipt record.2) (owner ▸ signed)
    (.inr ⟨_, now.1, rfl, rfl, fun P pool => ⟨few, fun _ => ?_⟩⟩) (fun _ => now.2)
    fun k (other : k ≠ d.receipt.key) => kept_out d only (by simpa using other)
  have same : at_ d.pid d.c d.receipt.before.pool = .pool d.pool.before := by
    rw [home]
    exact look_pool poolIs.2
  cases same.symm.trans pool
  exact waits

theorem close_step (d : CloseReceipt) (ok : d.ok) (good : Good d.pid d.c) : Change d.pid d.sg d.c d.committed := by
  have promises := ClosePromises.close_promises
  obtain ⟨closed, paid, only, _⟩ := promises.2.1 d ok
  obtain ⟨-, -, -, -, record, owner, signed, empty, fits⟩ := (promises.1.2 d).mp ok
  have gone : at_ d.pid d.committed d.receipt.key = .none := look_empty closed.2.1
  refine receipt_only good.home good.live (look_receipt record.2) (owner ▸ signed) (.inl ⟨gone, empty⟩)
    (fun there => absurd gone there) fun k (other : k ≠ d.receipt.key) => ?_
  by_cases payee : k = d.owner.key
  · subst payee
    have same : Same d.owner.old d.owner.committed := by
      refine ⟨by rw [paid], ?_⟩
      rw [paid]
      refine UInt64.le_iff_toNat_le.mpr ?_
      change _ ≤ (d.owner.old.lamports + d.receipt.old.lamports).toNat
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
      exact Nat.le_add_right _ _
    exact .of_same same
  · exact kept_out d only (by simp [other, payee])

theorem forfeit_step (d : Forfeit) (ok : d.ok) : Change d.pid d.sg d.c d.committed := by
  have promises := ExitExamples.forfeit_promises
  obtain ⟨only, _, _, poolIs, receiptIs, _⟩ := promises.2.2.2.1 d ok
  obtain ⟨⟨-, -, signed, -, -, record, home, owner, poolWas, -⟩, some_, few, -⟩ := (promises.1.2 d).mp ok
  have now := receipt_now (k := d.receipt.key) d ok receiptIs
  have poolNow := pool_now (k := d.pool.key) d ok poolIs
  have after : Receipt.readBytes (d.after.acctOrEmpty d.receipt.key).data = _ := promises.2.1 d ok
  have fewer := promises.2.2.1 d ok
  have poolAfter : Pool.readBytes (d.after.acctOrEmpty d.pool.key).data = _ := fewer.1
  rw [after] at now
  rw [poolAfter] at poolNow
  have was : at_ d.pid d.c d.receipt.key = .receipt d.receipt.before := look_receipt record.2
  refine .receipt (look_pool poolWas.2) poolNow.1 (.inr ⟨_, was, home⟩) (.inr ⟨_, now.1, home⟩) ?_ ?_ (.inr ?_)
    ⟨poolNow.2, fun _ => now.2⟩ fun k (notPool : k ≠ d.pool.key) (notReceipt : k ≠ d.receipt.key) =>
      kept_out d only (by simp [notPool, notReceipt])
  · intro R seen
    cases was.symm.trans seen
    exact owner ▸ signed
  · intro R seen
    cases now.1.symm.trans seen
    exact ⟨UInt64.zero_le, fun some_ => absurd rfl some_⟩
  · rw [was, now.1]
    exact ⟨fewer.2, fun _ => Nat.zero_le _⟩

theorem withdraw_step {kind : PoolKind} (d : Withdraw kind) (ok : d.ok) (good : Good d.pid d.c) :
    Change d.pid d.sg d.c d.committed := by
  obtain ⟨⟨-, -, -, signed, record, home, owner, poolWas, -⟩, -, ⟨-, most, inPool, -, due⟩, -⟩ :=
    (WithdrawPromises.did d ok).1
  obtain ⟨poolNew, fewer, _, poolIs⟩ := WithdrawPromises.poolHasFewer d ok
  obtain ⟨left, _, receiptIs, plain, queued⟩ := WithdrawPromises.receiptHasFewer d ok
  have now := receipt_now (k := d.receipt.key) d ok receiptIs
  have poolNow := pool_now (k := d.pool.key) d ok poolIs
  have poolAfter : Pool.readBytes (d.after.acctOrEmpty d.pool.key).data = _ := poolNew
  rw [poolAfter] at poolNow
  have was : at_ d.pid d.c d.receipt.key = .receipt d.receipt.before := look_receipt record.2
  have pool : at_ d.pid d.c d.pool.key = .pool d.pool.before := look_pool poolWas.2
  obtain ⟨P, there, few, waits⟩ := good.home _ _ was
  rw [home] at there
  cases pool.symm.trans there
  have facts : d.receipt.after.pool = d.receipt.before.pool ∧ Asked d.pool.before d.receipt.after := by
    by_cases slow : d.waits
    · obtain ⟨rest, new, _⟩ := queued slow
      have fits := UInt64.le_iff_toNat_le.mp few
      change _ + _ = d.receipt.before.pendingWithdrawShares.toNat at rest
      exact ⟨by rw [new], UInt64.le_iff_toNat_le.mpr (by omega), fun _ => slow⟩
    · have new := plain slow
      have same : d.receipt.after.pendingWithdrawShares = d.receipt.before.pendingWithdrawShares := by rw [new]
      have none_ : d.receipt.before.pendingWithdrawShares = 0 :=
        Classical.byContradiction fun some_ => slow (waits some_)
      refine ⟨by rw [new], ?_, fun some_ => absurd (same.trans none_) some_⟩
      rw [same, none_]
      exact UInt64.zero_le
  obtain ⟨_, _, kept⟩ := WithdrawPromises.ours_kept d ok
  refine .receipt pool poolNow.1 (.inr ⟨_, was, home⟩) (.inr ⟨_, now.1, facts.1.trans home⟩) ?_ ?_ (.inr ?_)
    ⟨poolNow.2, fun _ => now.2⟩ fun k notPool notReceipt => ?_
  · intro R seen
    cases was.symm.trans seen
    exact owner ▸ signed
  · intro R seen
    cases now.1.symm.trans seen
    exact facts.2
  · rw [was, now.1]
    change d.receipt.after.shares.toNat + d.shares = d.receipt.before.shares.toNat at left
    change d.pool.after.totalShares.toNat + d.shares = d.pool.before.totalShares.toNat at fewer
    change d.pool.after.totalShares.toNat + d.receipt.before.shares.toNat =
      d.pool.before.totalShares.toNat + d.receipt.after.shares.toNat ∧
      (_ → d.receipt.after.shares.toNat ≤ d.receipt.before.shares.toNat)
    exact ⟨by omega, fun _ => by omega⟩
  · have apart : ∀ i, k ≠ d.inputs.key ((WithdrawPromises.handler d).targets i) := fun i => match i with
      | 0 => notPool
      | 1 => notReceipt
    exact kept_called d (kept.others d apart) fun own ours i inside small => kept.given d apart own ours inside small

theorem deposit_step (d : Deposit) (ok : d.ok) (good : Good d.pid d.c) : Change d.pid d.sg d.c d.committed := by
  obtain ⟨⟨-, -, -, signed, account, use, ⟨poolWas, -⟩, -⟩, -, some_, -⟩ := (DepositPromises.did d ok).1
  obtain ⟨poolNew, total, _, poolIs⟩ := DepositPromises.pool_has_more d ok
  obtain ⟨new, more, _, receiptIs⟩ := DepositPromises.receipt_has_more d ok
  have now := receipt_now (k := d.receipt.key) d ok receiptIs
  have poolNow := pool_now (k := d.pool.key) d ok poolIs
  have poolAfter : Pool.readBytes (d.after.acctOrEmpty d.pool.key).data = _ := poolNew
  rw [poolAfter] at poolNow
  have pool : at_ d.pid d.c d.pool.key = .pool d.pool.before := look_pool poolWas.2
  -- the receipt before: none, or one of this pool and owner
  have was : (at_ d.pid d.c d.receipt.key = .none ∧ d.receipt.before.shares = 0 ∧
        d.receipt.before.pendingWithdrawShares = 0) ∨
      at_ d.pid d.c d.receipt.key = .receipt d.receipt.before ∧ d.receipt.before.pool = d.pool.key ∧
        d.receipt.before.owner = d.owner.key := by
    rcases use with first | used
    · exact .inl ⟨look_unused first.1, first.2.2.1, first.2.2.2.1⟩
    · exact .inr ⟨look_receipt ⟨account.2.1, account.2.2, used.1⟩, used.2⟩
  have was_held : held (at_ d.pid d.c d.receipt.key) = d.receipt.before.shares.toNat := by
    rcases was with ⟨none_, zero, -⟩ | ⟨there, -⟩
    · rw [none_, zero]
      rfl
    · rw [there]
      rfl
  have asked : Asked d.pool.before d.receipt.before := by
    rcases was with ⟨-, -, zero⟩ | ⟨there, home, -⟩
    · exact ⟨by
        rw [zero]
        exact UInt64.zero_le, fun some_ => absurd zero some_⟩
    · obtain ⟨P, seen, fine⟩ := good.home _ _ there
      rw [home] at seen
      cases pool.symm.trans seen
      exact fine
  obtain ⟨_, _, kept⟩ := DepositPromises.ours_kept d ok
  refine .receipt pool poolNow.1 ?_ (.inr ⟨_, now.1, congrArg Receipt.pool new⟩) ?_ ?_ ?_
    ⟨poolNow.2, fun _ => now.2⟩ fun k notPool notReceipt => ?_
  · rcases was with ⟨none_, -⟩ | ⟨there, home, -⟩
    · exact .inl none_
    · exact .inr ⟨_, there, home⟩
  · intro R seen
    rcases was with ⟨none_, -⟩ | ⟨there, -, owner⟩
    · cases none_.symm.trans seen
    · cases there.symm.trans seen
      exact owner ▸ signed
  · intro R seen
    cases now.1.symm.trans seen
    have same : d.receipt.after.pendingWithdrawShares = d.receipt.before.pendingWithdrawShares := by rw [new]
    change Asked d.pool.before d.receipt.after
    have fits := UInt64.le_iff_toNat_le.mp asked.1
    have grew : d.receipt.after.shares.toNat = _ := more
    refine ⟨?_, ?_⟩
    · rw [same]
      exact UInt64.le_iff_toNat_le.mpr (by omega)
    · rw [same]
      exact asked.2
  · rw [was_held, now.1]
    change _ ∧ d.receipt.after.shares.toNat + 1000 ≤ d.pool.after.totalShares.toNat + _ ∨
      d.pool.after.totalShares.toNat + _ = _ + d.receipt.after.shares.toNat ∧
        (_ → d.receipt.after.shares.toNat ≤ _)
    have more : d.receipt.after.shares.toNat = d.receipt.before.shares.toNat + d.minted := more
    have total : d.pool.after.totalShares.toNat = d.newTotal := total
    unfold Deposit.newTotal at total
    by_cases first : d.total = 0
    · refine .inl ⟨UInt64.toNat_inj.mp first, ?_⟩
      rw [ite_eq_left first] at total
      unfold Deposit.minted at more some_
      rw [ite_eq_left first] at more some_
      omega
    · rw [ite_eq_right first] at total
      unfold Deposit.total at total first
      exact .inr ⟨by omega, fun zero => absurd (congrArg UInt64.toNat zero) first⟩
  · have apart : ∀ i, k ≠ d.inputs.key ((BufferPoolsModule.deposit d.c.slot).targets i) := fun i => match i with
      | 0 => notPool
      | 1 => notReceipt
    exact kept_called d (kept.others d apart) fun own ours i inside small => kept.given d apart own ours inside small

theorem any_step {op : UInt8} (d : Attempt dispatch op 0) (ok : d.ok) (good : Good d.pid d.c)
    (notSystem : d.pid ≠ systemProgId) : Change d.pid d.sg d.c d.committed := by
  have ran : RanCalling (CheckedDispatch.dispatchRows BufferPoolsModule.rows PErr.invalidInstruction) d.c d.metas d.sg
      d.ix d.pid d.committed d.calls := dispatch_rows ▸ d.ran ok
  obtain ⟨-, handler, member, -⟩ := RanCalling.row d.fits ran (by decide)
  rw [d.opcode.2] at member
  simp only [BufferPoolsModule.rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact initPool_step (kind := .crossMarginBuffer) (named d ((InitPoolPromises.promises.1.1 .crossMarginBuffer) d ok))
      ok notSystem
  · exact deposit_step (named d (DepositPromises.only_and_always.1 d ok)) ok good
  · exact withdraw_step (kind := .crossMarginBuffer) (named d ((WithdrawPromises.onlyAndAlways.1 .crossMarginBuffer) d
      ok)) ok good
  · exact close_step (named d (ClosePromises.close_promises.1.1 d ok)) ok good
  · exact request_step (named d (ExitExamples.request_promises.1.1 d ok)) ok good
  · exact cancel_step (named d (CancelPromises.cancel_promises.1.1 d ok)) ok good
  · exact forfeit_step (named d (ExitExamples.forfeit_promises.1.1 d ok)) ok
  · exact initPool_step (kind := .bankruptcyBuffer) (named d ((InitPoolPromises.promises.1.1 .bankruptcyBuffer) d ok))
      ok notSystem
  · exact withdraw_step (kind := .bankruptcyBuffer) (named d ((WithdrawPromises.onlyAndAlways.1 .bankruptcyBuffer) d
      ok)) ok good

/-! ### Any entry of a history -/

/-- An instruction of the program in a history is one successful call of one of the nine operations. -/
theorem ours_step {dep : Deployment} {ms : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (program : dep.entrypoint = dispatch) (notSystem : dep.progId ≠ systemProgId)
    (good : Good dep.progId c) (step : EntryStep dep c (.ours ms signers data calls) c') :
    Change dep.progId signers c c' := by
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy _ bounds unlinked run recorded accepted =>
    rw [program] at run
    have ran : RanCalling (CheckedDispatch.dispatchRows BufferPoolsModule.rows PErr.invalidInstruction) c ms signers
        data
        dep.progId (commitIx c ms signers post) calls := by
      rw [← dispatch_rows]
      exact ⟨{ serializeTxWithCpi c ms signers data dep.progId cpi with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns }, post,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, run, rfl, recorded⟩
    obtain ⟨long, handler, member, -⟩ := RanCalling.row bounds ran (by decide)
    let d : Attempt dispatch (byteArrayRead data 0) 0 :=
      { c := c, pid := dep.progId, sg := signers, ix := data, metas := ms, cpi := cpi, linked := linked,
        returns := returns, enough := Nat.zero_le _, fits := bounds, opcode := ⟨long, rfl⟩,
        policy := policy, unlinked := unlinked }
    have ok : d.ok := ⟨post, run, accepted⟩
    have done : dispatch ACC_MEM_LO d.start = .ok () post := run
    have after : d.committed = commitIx c ms signers post := by
      unfold Attempt.committed
      rw [d.result_of_run done accepted]
    rw [← after]
    exact any_step d ok good notSystem

end Percolator.BufferPools.Proofs.History
