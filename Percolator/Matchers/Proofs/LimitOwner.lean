import Percolator.Matchers.Proofs.LimitLinks

/-! # What the owner of a book can rely on over a history -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler Percolator Percolator.LimitBook Percolator.LimitBook.Audit
open Percolator.Declared

/-- `along` for a fact about the data of the book `k`. -/
theorem along_book {R : Chain → TxEntry → Chain → Prop} (pid k : Pubkey) (Q : ByteArray → Prop)
    (step : ∀ c e c', R c e c' → IsBook (c.acctOrEmpty k) pid → Q (c.acctOrEmpty k).data →
      IsBook (c'.acctOrEmpty k) pid ∧ Q (c'.acctOrEmpty k).data)
    {c c' : Chain} {es : List TxEntry} (path : HistoryPath R c es c') (book : IsBook (c.acctOrEmpty k) pid)
    (holds : Q (c.acctOrEmpty k).data) : IsBook (c'.acctOrEmpty k) pid ∧ Q (c'.acctOrEmpty k).data :=
  along_record pid k Q step path book holds

/-- The signers of an entry. -/
def signers : TxEntry → List Pubkey
  | .ours _ sg _ _ => sg
  | .other _ => []

theorem book_change (dep : Deployment) (entryIs : dep.entrypoint = entry) (c c' : Chain) (e : TxEntry) (k : Pubkey)
    (book : IsBook (c.acctOrEmpty k) dep.progId) (step : EntryStep dep c e c') :
    IsBook (c'.acctOrEmpty k) dep.progId ∧ Change (signers e) (c.acctOrEmpty k).data (c'.acctOrEmpty k).data := by
  obtain ⟨after, change⟩ := book_step dep entryIs c c' e k book step
  refine ⟨after, change _ (fun ms sg ix calls is => ?_) (fun p is => ?_)⟩
  · rw [is]; rfl
  · rw [is]; rfl

theorem ownerStays : Audit.OwnerStays := by
  intro dep c c' history reached path k book
  have kept := along_book dep.progId k
    (fun data => (view data).head.owner = (view (c.acctOrEmpty k).data).head.owner ∧
      (view data).head.percolatorProg = (view (c.acctOrEmpty k).data).head.percolatorProg ∧
      (view data).head.dex = (view (c.acctOrEmpty k).data).head.dex)
    (fun a e b step isBook same => by
      obtain ⟨after, change⟩ := book_change dep reached.1 a b e k isBook step
      obtain ⟨o, p, d⟩ := change.keys
      exact ⟨after, o.trans same.1, p.trans same.2.1, d.trans same.2.2⟩)
    path book ⟨rfl, rfl, rfl⟩
  exact ⟨kept.1, kept.2⟩

/-! ### Without the owner -/

/-- What can happen to an order without its owner. -/
def Grows (r r' : Order) : Prop :=
  r'.remaining ≤ r.remaining ∧ (r'.active ≠ 0 → r.active ≠ 0) ∧ r'.kind = r.kind ∧ r'.buys = r.buys ∧
  r'.market = r.market ∧ r'.limit = r.limit ∧ r'.expiry = r.expiry ∧ r'.param = r.param ∧
  r'.flags &&& USER_FLAGS = r.flags &&& USER_FLAGS ∧ (r.flags &&& FIRED ≠ 0 → r'.flags &&& FIRED ≠ 0) ∧
  (if r.kind = TRAILING then (if r.buys ≠ 0 then r'.trigger ≤ r.trigger else r.trigger ≤ r'.trigger)
    else r'.trigger = r.trigger)

theorem Grows.same_trigger {r r' : Order} (rem : r'.remaining ≤ r.remaining) (act : r'.active ≠ 0 → r.active ≠ 0)
    (kind : r'.kind = r.kind) (buys : r'.buys = r.buys) (market : r'.market = r.market) (limit : r'.limit = r.limit)
    (expiry : r'.expiry = r.expiry) (param : r'.param = r.param)
    (low : r'.flags &&& USER_FLAGS = r.flags &&& USER_FLAGS)
    (fired : r.flags &&& FIRED ≠ 0 → r'.flags &&& FIRED ≠ 0) (trigger : r'.trigger = r.trigger) : Grows r r' := by
  refine ⟨rem, act, kind, buys, market, limit, expiry, param, low, fired, ?_⟩
  split
  · split
    · exact trigger ▸ UInt64.le_refl _
    · exact trigger ▸ UInt64.le_refl _
  · exact trigger

theorem Grows.refl (r : Order) : Grows r r :=
  .same_trigger (UInt64.le_refl _) id rfl rfl rfl rfl rfl rfl rfl id rfl

theorem Grows.trans {a b c : Order} (one : Grows a b) (two : Grows b c) : Grows a c := by
  obtain ⟨r1, a1, k1, b1, m1, l1, e1, p1, f1, g1, t1⟩ := one
  obtain ⟨r2, a2, k2, b2, m2, l2, e2, p2, f2, g2, t2⟩ := two
  refine ⟨UInt64.le_trans r2 r1, fun h => a1 (a2 h), k2.trans k1, b2.trans b1, m2.trans m1, l2.trans l1,
    e2.trans e1, p2.trans p1, f2.trans f1, fun h => g2 (g1 h), ?_⟩
  rw [k1, b1] at t2
  by_cases trailing : a.kind = TRAILING
  · rw [ite_eq_left trailing] at t1 t2 ⊢
    by_cases buys : a.buys ≠ 0
    · rw [ite_eq_left buys] at t1 t2 ⊢
      exact UInt64.le_trans t2 t1
    · rw [ite_eq_right buys] at t1 t2 ⊢
      exact UInt64.le_trans t1 t2
  · rw [ite_eq_right trailing] at t1 t2 ⊢
    exact t2.trans t1

theorem min_le_left' (a b : UInt64) : min a b ≤ a := by
  show (if a ≤ b then a else b) ≤ a
  split
  · exact UInt64.le_refl _
  · next h => exact UInt64.le_of_lt (UInt64.not_le.mp h)

theorem le_max_left' (a b : UInt64) : a ≤ max a b := by
  show a ≤ (if a ≤ b then b else a)
  split
  · assumption
  · exact UInt64.le_refl _

/-- A call without the owner's signature only lets orders shrink. -/
theorem Change.grows {sg : List Pubkey} {old new : ByteArray} (change : Change sg old new)
    (unsigned : (view old).head.owner ∉ sg) : ∀ i < 8, Grows ((view old).order i) ((view new).order i) := by
  have owned : ∀ {op : UInt8} {n : Nat} (d : Attempt entry op n) (i j : Fin n),
      ByOwner d.pid (d.account i (R := ByteArray) id) (d.account j (R := ByteArray) id) →
      (d.account i (R := ByteArray) id).old.data = old → d.sg = sg → False := by
    intro op n d i j by_ olds signersIs
    obtain ⟨signed, -, -, is⟩ := by_
    rw [olds] at is
    exact unsigned (is ▸ signersIs ▸ signed)
  cases change with
  | same is => exact fun i _ => is ▸ Grows.refl _
  | place d allowed _ olds _ signersIs =>
    obtain ⟨-, -, -, byOwner, -⟩ := allowed
    exact (owned d _ _ byOwner olds signersIs).elim
  | cancel d allowed _ olds _ signersIs =>
    obtain ⟨-, -, -, byOwner, -⟩ := allowed
    exact (owned d _ _ byOwner olds signersIs).elim
  | cancelAll d allowed _ olds _ signersIs =>
    obtain ⟨-, -, byOwner⟩ := allowed
    exact (owned d _ _ byOwner olds signersIs).elim
  | quoted d effect olds news =>
    obtain ⟨answers, s', promised, -, -, orders, -⟩ := effect
    subst olds news
    obtain ⟨-, -, -, shrinks, -⟩ := answers_take _ _ _ _ _ _ promised
    intro i small
    rw [orders i small]
    obtain ⟨kind, buys, market, limit, expiry, param, trigger, rem, act, low, fired⟩ := shrinks i
    exact .same_trigger rem act kind buys market limit expiry param low fired trigger
  | crank d allowed effect olds news =>
    subst olds news
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, trailing, -⟩ := (allowed : Audit.Crank.Allowed d)
    intro i small
    rw [effect.2.2.2 i small]
    unfold Audit.set
    split
    · next is =>
      subst is
      refine ⟨UInt64.le_refl _, id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, ?_⟩
      rw [ite_eq_left trailing]
      split
      · next buys =>
        show followed _ _ ≤ _
        unfold followed
        rw [ite_eq_left buys]
        exact min_le_left' _ _
      · next buys =>
        show _ ≤ followed _ _
        unfold followed
        rw [ite_eq_right buys]
        exact le_max_left' _ _
    · exact Grows.refl _

/-- A history without the owner's signature keeps the book and its owner, and orders only shrink. -/
theorem unsigned_path (dep : Deployment) (entryIs : dep.entrypoint = entry) (who k : Pubkey) {c c' : Chain}
    {es : List TxEntry} (path : HistoryPath (Unsigned dep who) c es c') (book : IsBook (c.acctOrEmpty k) dep.progId)
    (owner : (view (c.acctOrEmpty k).data).head.owner = who) :
    IsBook (c'.acctOrEmpty k) dep.progId ∧ (view (c'.acctOrEmpty k).data).head.owner = who ∧
    ∀ i < 8, Grows ((view (c.acctOrEmpty k).data).order i) ((view (c'.acctOrEmpty k).data).order i) := by
  refine along_book dep.progId k (fun data => (view data).head.owner = who ∧
      ∀ i < 8, Grows ((view (c.acctOrEmpty k).data).order i) ((view data).order i))
    (fun a e b step isBook holds => ?_) path book ⟨owner, fun _ _ => Grows.refl _⟩
  obtain ⟨step, unsigned⟩ := step
  obtain ⟨after, change⟩ := book_change dep entryIs a b e k isBook step
  have notIn : (view (a.acctOrEmpty k).data).head.owner ∉ signers e := by
    rw [holds.1]
    cases e with
    | ours ms sg ix calls => exact unsigned ms sg ix calls rfl
    | other p => exact List.not_mem_nil
  exact ⟨after, change.keys.1.trans holds.1, fun i small => (holds.2 i small).trans (change.grows notIn i small)⟩

theorem neverGrows : Audit.NeverGrows := by
  intro dep c c' k history reached book path i small
  exact (unsigned_path dep reached.1 _ k path book rfl).2.2 i small

/-- What one fill of the row takes comes off the order, also if it is read on the chain after it. -/
theorem quote_taken (dep : Deployment) (entryIs : dep.entrypoint = entry) (k : Pubkey) (d : Quoting) (slot : Nat → Nat)
    (book : IsBook (d.c.acctOrEmpty k) dep.progId) (stepped : Stepped dep d) (key : d.book.key = k)
    (attributed : Attributes d slot) :
    IsBook (d.committed.acctOrEmpty k) dep.progId ∧
    (view (d.committed.acctOrEmpty k).data).head.owner = (view (d.c.acctOrEmpty k).data).head.owner ∧
    ∀ i < 8, taken d slot i + ((view (d.committed.acctOrEmpty k).data).order i).remaining.toNat ≤
      ((view (d.c.acctOrEmpty k).data).order i).remaining.toNat := by
  obtain ⟨-, step⟩ := stepped
  obtain ⟨after, change⟩ := book_change dep entryIs _ _ _ k book step
  refine ⟨after, change.keys.1, fun i small => ?_⟩
  have sums := attributed.2 i small
  have olds : d.book.old.data = (d.c.acctOrEmpty k).data := key ▸ rfl
  rw [olds] at sums
  have news : (d.committed.acctOrEmpty k).data = d.book.new.data ∨ d.committed = d.c ∧ d.after = d.c := by
    by_cases ok : d.ok
    · obtain ⟨-, -, only, others⟩ := quote_both d ok
      rcases on_key d ok 0 k only others with ⟨no, -⟩ | ⟨-, is, -⟩
      · exact absurd key.symm no
      · exact .inl (by rw [is])
    · unfold Attempt.after Attempt.committed
      cases ran : d.result with
      | some post => exact absurd (d.ok_iff_result.mpr ⟨post, ran⟩) ok
      | none => exact .inr ⟨rfl, rfl⟩
  rcases news with news | ⟨same, unchanged⟩
  · rw [news]
    exact sums
  · have new : d.book.new.data = (d.c.acctOrEmpty k).data := by
      change (d.after.acctOrEmpty d.book.key).data = _
      rw [unchanged, key]
    rw [new] at sums
    rw [same]
    exact sums

theorem neverBeyondSize : Audit.NeverBeyondSize := by
  intro dep c c' k fills reached book row
  have entryIs := reached.1
  generalize who : (view (c.acctOrEmpty k).data).head.owner = w at row
  clear reached
  induction fills generalizing c with
  | nil =>
    obtain ⟨between, path⟩ := row
    intro i small
    have := ((unsigned_path dep entryIs w k path book who).2.2 i small).1
    simpa using UInt64.le_iff_toNat_le.mp this
  | cons f rest ih =>
    obtain ⟨d, slot⟩ := f
    obtain ⟨⟨between, path⟩, stepped, key, attributed, more⟩ := row
    obtain ⟨there, owner, grows⟩ := unsigned_path dep entryIs w k path book who
    obtain ⟨after, same, sums⟩ := quote_taken dep entryIs k d slot there stepped key attributed
    intro i small
    have tail := ih d.committed after (same.trans owner) more i small
    have head := sums i small
    have first := UInt64.le_iff_toNat_le.mp (grows i small).1
    simp only [List.map_cons, List.sum_cons]
    omega

end Percolator.LimitBook.Proofs
