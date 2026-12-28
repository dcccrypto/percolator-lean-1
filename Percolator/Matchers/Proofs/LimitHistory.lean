import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TransactionStepCpi
import Percolator.Matchers.Proofs.LimitQuoteWorks

/-! # On a chain that comes from the program, every stored order is safe to fill -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract Percolator Percolator.LimitBook Percolator.LimitBook.Audit
open Percolator.Declared

/-- `P` holds for the data of every account of the program. -/
def Kept (P : ByteArray → Prop) (pid : Pubkey) (c : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.owner = pid → P a.data

/-- Every stored order of the data is safe to fill. -/
abbrev Safe (data : ByteArray) : Prop := SafeOrders (view data).order

/-! ### Each call keeps the orders safe -/

theorem empty_safe (o : Order) (none : o = empty) :
    o.kind = STOP ∨ o.kind = TAKE ∨ o.kind = TRAILING → o.param ≤ 10000 := by
  subst none
  decide

theorem removed_safe (s : Orders) (i : Nat) (safe : SafeOrders s) : SafeOrders (removed s i) := by
  intro n hn
  unfold removed Audit.set
  dsimp only
  split
  · exact empty_safe empty rfl
  split
  · next j link =>
    dsimp only
    split
    · next same => subst same; exact safe n hn
    · exact safe n hn
  · exact safe n hn

theorem set_safe (s : Orders) (i : Nat) (o : Order) (safe : SafeOrders s)
    (good : o.kind = STOP ∨ o.kind = TAKE ∨ o.kind = TRAILING → o.param ≤ 10000) : SafeOrders (Audit.set s i o) := by
  intro n hn
  unfold Audit.set
  split
  · exact good
  · exact safe n hn

theorem answers_safe (slot time : UInt64) : ∀ (rows : List MatcherRow) (answers : List LimitBook.Quote) (s s' : Orders),
    Answers slot time s rows answers s' → SafeOrders s → SafeOrders s'
  | [], [], _, _, same, safe => same ▸ safe
  | _ :: os, _ :: as, s, s', ⟨mid, ⟨_, _, _, i, small, _, _, _, _, after⟩, more⟩, safe =>
    answers_safe slot time os as mid s' more (after ▸ filled_safe slot s i _ safe small)
  | [], _ :: _, _, _, no, _ => no.elim
  | _ :: _, [], _, _, no, _ => no.elim

/-- What a successful call does to the one account that it changes. -/
theorem one_account {P : ByteArray → Prop} {pid key : Pubkey} {c c' : Chain} (system : pid ≠ systemProgId)
    (kept : Kept P pid c)
    (others : ∀ k, k ≠ key → c'.acctOrEmpty k = c.acctOrEmpty k)
    (book : P (c.acctOrEmpty key).data → P (c'.acctOrEmpty key).data)
    (owner : (c'.acctOrEmpty key).owner = (c.acctOrEmpty key).owner) : Kept P pid c' := by
  intro k a found owned
  have now : c'.acctOrEmpty k = a := by unfold Chain.acctOrEmpty; rw [found]
  have before : ∀ b, c.acctOrEmpty k = b → b.owner = pid → P b.data := by
    intro b was ownedB
    unfold Chain.acctOrEmpty at was
    cases get : c.accts k with
    | some x =>
      rw [get] at was
      exact kept k b (was ▸ get) ownedB
    | none =>
      rw [get] at was
      subst was
      exact absurd ownedB.symm system
  by_cases same : k = key
  · subst same
    rw [← now]
    refine book (before _ rfl ?_)
    rw [← owner, now]
    exact owned
  · exact before a ((others k same).symm.trans now) owned

/-- The same, in the words of the promises: only the data of `book` changes. -/
theorem kept_attempt {P : ByteArray → Prop} {op : UInt8} {n : Nat} (d : Attempt entry op n) {pid : Pubkey} (ok : d.ok)
    (system : pid ≠ systemProgId) (kept : Kept P pid d.c) (i : Fin n)
    (data : (d.account i (R := ByteArray) id).OnlyDataChanges)
    (only : d.OnlyChanges [d.key i])
    (book : P (d.account i (R := ByteArray) id).old.data → P (d.account i (R := ByteArray) id).new.data) :
    Kept P pid d.committed := by
  obtain ⟨live, new, -⟩ := data
  change d.after.acctOrEmpty (d.key i) = { d.c.acctOrEmpty (d.key i) with
    data := (d.after.acctOrEmpty (d.key i)).data } at new
  have stays : (d.after.acctOrEmpty (d.key i)).lamports ≠ 0 := by rw [new]; exact live
  have same := committed_after d ok _ stays
  refine one_account (key := d.key i) system kept (fun k ne => only k (by simpa using ne)) (fun safe => ?_) ?_
  · change P (d.c.acctOrEmpty (d.key i)).data → P (d.after.acctOrEmpty (d.key i)).data at book
    rw [same] at book
    exact book safe
  · rw [← same, new]

theorem of_orders (data : ByteArray) (s : Orders) (same : ∀ i < 8, (view data).order i = s i)
    (safe : SafeOrders s) : SafeOrders (view data).order := fun n hn => by
  rw [same n hn]
  exact safe n hn

theorem init_safe_book (d : Init) (effect : d.Effect) : SafeOrders (view d.book.new.data).order :=
  fun n hn => empty_safe _ (effect.2.2.1 n hn)

theorem place_safe_book (d : Place) (allowed : d.Allowed) (effect : d.Effect)
    (safe : SafeOrders (view d.book.old.data).order) : SafeOrders (view d.book.new.data).order := by
  obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, stops, trailing, -⟩, goodLink⟩ := allowed
  have placed : SafeOrders (Audit.set (removed (view d.book.old.data).order d.req.slot.toNat) d.req.slot.toNat
      (Place.order d.req)) := by
    refine set_safe _ _ _ (removed_safe _ _ safe) fun kinds => ?_
    change d.req.kind = STOP ∨ d.req.kind = TAKE ∨ d.req.kind = TRAILING at kinds
    change d.req.param ≤ 10000
    rcases kinds with k | k | k
    · exact (stops (.inl k)).2.2
    · exact (stops (.inr k)).2.2
    · exact UInt64.le_trans (trailing k).2.2.2 (by decide)
  refine of_orders _ _ effect.2.2.2 ?_
  split
  · exact placed
  · next linked => exact set_safe _ _ _ placed (fun kinds => placed _ (goodLink linked).1 kinds)

theorem quote_safe_book (d : Quoting) (effect : d.Effect) (safe : SafeOrders (view d.book.old.data).order) :
    SafeOrders (view d.book.new.data).order := by
  obtain ⟨answers, s', promised, -, -, orders, -⟩ := effect
  exact of_orders _ _ orders (answers_safe _ _ _ _ _ _ promised safe)

/-! ### Over a history -/

/-- A step of the program is one of the six calls, run on `c` and leaving `c'`. -/
def Call (c c' : Chain) (sg : List Pubkey) (pid : Pubkey) : Prop :=
  (∃ d : Init, d.ok ∧ d.c = c ∧ d.committed = c' ∧ d.sg = sg ∧ d.pid = pid) ∨
  (∃ d : Place, d.ok ∧ d.c = c ∧ d.committed = c' ∧ d.sg = sg ∧ d.pid = pid) ∨
  (∃ d : Quoting, d.ok ∧ d.c = c ∧ d.committed = c' ∧ d.sg = sg ∧ d.pid = pid) ∨
  (∃ d : Cancel, d.ok ∧ d.c = c ∧ d.committed = c' ∧ d.sg = sg ∧ d.pid = pid) ∨
  (∃ d : CancelAll, d.ok ∧ d.c = c ∧ d.committed = c' ∧ d.sg = sg ∧ d.pid = pid) ∨
  (∃ d : Crank, d.ok ∧ d.c = c ∧ d.committed = c' ∧ d.sg = sg ∧ d.pid = pid)

theorem step_call (dep : Deployment) (entryIs : dep.entrypoint = entry) (c c' : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall) (step : EntryStep dep c (.ours ms sg ix calls) c') :
    Call c c' sg dep.progId := by
  obtain ⟨bounds, ran⟩ := step.ranCalling
  rw [entryIs] at ran
  have ran : RanCalling (CheckedDispatch.dispatchRows rows PErr.invalidInstruction) c ms sg ix dep.progId c'
      calls := table ▸ ran
  obtain ⟨data, handler, member, -⟩ := RanCalling.row bounds ran Proofs.unique
  have attempt := Attempt.ofStep step data
  rw [entryIs] at attempt
  obtain ⟨a, cIs, pidIs, sgIs, ixIs, -, ok, done, -⟩ := attempt
  have op : byteArrayRead ix 0 = 0 ∨ byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2 ∨
      byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5 := by
    simpa [rows] using List.mem_map_of_mem (f := Prod.fst) member
  have again : ∀ (o : UInt8) (n : Nat), byteArrayRead ix 0 = o →
      (∀ d : Attempt entry o 0, d.ok → d.metas.length = n) →
      ∃ d : Attempt entry o n, d.ok ∧ d.c = c ∧ d.committed = c' ∧ d.sg = sg ∧ d.pid = dep.progId := by
    intro o n is exactly
    subst is
    exact ⟨⟨a.c, a.pid, a.sg, a.ix, a.metas, a.cpi, a.linked, a.returns, Nat.le_of_eq (exactly a ok).symm, a.fits,
      a.opcode, a.policy, a.unlinked⟩, ok, cIs, done, sgIs, pidIs⟩
  rcases op with h | h | h | h | h | h
  · exact .inl (again 0 _ h init_exactly)
  · exact .inr (.inl (again 1 _ h place_exactly))
  · exact .inr (.inr (.inl (again 2 _ h quoting_exactly)))
  · exact .inr (.inr (.inr (.inl (again 3 _ h cancel_exactly))))
  · exact .inr (.inr (.inr (.inr (.inl (again 4 _ h cancelAll_exactly)))))
  · exact .inr (.inr (.inr (.inr (.inr (again 5 _ h crank_exactly)))))

/-- What holds for zeroed data and is kept by every call holds on every chain that comes from the program. -/
theorem kept_reached {P : ByteArray → Prop} (zeros : ∀ data, (∀ i, byteArrayRead data i = 0) → P data)
    (call : ∀ (c c' : Chain) sg pid, pid ≠ systemProgId → Kept P pid c → Call c c' sg pid → Kept P pid c')
    (dep : Deployment) (c : Chain) (reached : Reached entry dep c) : Kept P dep.progId c := by
  obtain ⟨entryIs, system, c₀, history, fresh, path⟩ := reached
  have zeroed : ∀ a : ChainAcct, (∀ i, i < a.data.size → byteArrayRead a.data i = 0) → P a.data := by
    intro a inside
    refine zeros _ fun i => ?_
    by_cases small : i < a.data.size
    · exact inside i small
    · exact dite_eq_right small
  have step : ∀ (c c' : Chain) e, Kept P dep.progId c → EntryStep dep c e c' → Kept P dep.progId c' := by
    intro c c' e kept step
    cases e with
    | ours ms sg ix calls =>
      exact call c c' sg _ system kept (step_call dep entryIs c c' ms sg ix calls step)
    | other p =>
      cases step with
      | other notOurs rules sameClock =>
        intro k a found owned
        cases before : c.accts k with
        | none => exact zeroed a (rules.assignZeroInit dep.progId k a notOurs.symm (.inl before) found owned)
        | some b =>
          by_cases ours : b.owner = dep.progId
          · obtain ⟨lam, -, same⟩ := rules.ownerRule k b before (by rw [ours]; exact notOurs.symm)
            rw [found] at same
            cases same
            exact kept k b before ours
          · exact zeroed a
              (rules.assignZeroInit dep.progId k a notOurs.symm (.inr ⟨b, before, ours⟩) found owned)
  have start : Kept P dep.progId c₀ := by
    intro k a found owned
    refine absurd ?_ (fresh.unowned k)
    unfold Chain.acctOrEmpty
    rw [found]
    exact owned
  clear fresh
  induction path with
  | nil => exact start
  | entry first _ ih => exact ih (step _ _ _ start first)
  | reap _ ih =>
    refine ih fun k a found owned => ?_
    unfold reapZeroLamportAccounts at found
    dsimp only at found
    split at found
    · next b get =>
      split at found
      · cases found
      · cases found
        exact start k _ get owned
    · cases found
  | time _ accts _ ih => exact ih fun k a found => start k a (accts ▸ found)

theorem safe_zeros (data : ByteArray) (zeros : ∀ i, byteArrayRead data i = 0) : Safe data := by
  intro n hn kinds
  have kind : ((view data).order n).kind = 0 := zeros _
  rw [kind] at kinds
  exact absurd kinds (by decide)

theorem safe_call (c c' : Chain) (sg : List Pubkey) (pid : Pubkey) (system : pid ≠ systemProgId)
    (kept : Kept Safe pid c) (call : Call c c' sg pid) : Kept Safe pid c' := by
  rcases call with ⟨d, ok, cd, done, -, pd⟩ | ⟨d, ok, cd, done, -, pd⟩ |
    ⟨d, ok, cd, done, -, pd⟩ | ⟨d, ok, cd, done, -, pd⟩ | ⟨d, ok, cd, done, -, pd⟩ | ⟨d, ok, cd, done, -, pd⟩
  all_goals
    rw [← done, ← pd]
    rw [← cd, ← pd] at kept
    rw [← pd] at system
  · obtain ⟨-, effect, only, others⟩ := init_both d ok
    exact kept_attempt d ok system kept 0 only others (fun _ => init_safe_book d effect)
  · obtain ⟨allowed, effect, only, others⟩ := place_both d ok
    exact kept_attempt d ok system kept 0 only others (place_safe_book d allowed effect)
  · obtain ⟨-, effect, only, others⟩ := quote_both d ok
    exact kept_attempt d ok system kept 0 only others (quote_safe_book d effect)
  · obtain ⟨-, effect, only, others⟩ := cancel_both d ok
    exact kept_attempt d ok system kept 0 only others
      (fun safe => of_orders _ _ effect.2.2.2 (removed_safe _ _ safe))
  · obtain ⟨-, effect, only, others⟩ := cancelAll_both d ok
    exact kept_attempt d ok system kept 0 only others
      (fun _ => of_orders _ _ effect.2.2.2 (fun n _ => empty_safe _ rfl))
  · obtain ⟨allowed, effect, only, others⟩ := crank_both d ok
    refine kept_attempt d ok system kept 0 only others (fun safe => ?_)
    refine of_orders _ _ effect.2.2.2 (set_safe _ _ _ safe fun kinds => ?_)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, slot, -⟩ := (allowed : Audit.Crank.Allowed d)
    exact safe _ slot kinds

theorem quoteWorks : Audit.QuoteWorks := by
  intro dep d reached pidIs bounds allowed
  have copy := allowed
  obtain ⟨-, -, -, -, -, -, ⟨live, owned, -, -⟩, -⟩ := copy
  refine quote_allowed_ok d allowed ?_ bounds
  change SafeOrders (view (d.c.acctOrEmpty (d.key 0)).data).order
  change (d.c.acctOrEmpty (d.key 0)).lamports ≠ 0 at live
  change (d.c.acctOrEmpty (d.key 0)).owner = d.pid at owned
  cases get : d.c.accts (d.key 0) with
  | none => exact absurd (by simp [Chain.acctOrEmpty, get]) live
  | some a =>
    have is : d.c.acctOrEmpty (d.key 0) = a := by simp only [Chain.acctOrEmpty, get]
    rw [is] at owned ⊢
    exact kept_reached safe_zeros safe_call dep d.c reached _ a get (owned.trans pidIs)

end Percolator.LimitBook.Proofs
