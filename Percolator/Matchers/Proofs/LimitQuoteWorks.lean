import Percolator.Matchers.Proofs.LimitQuote

/-! # The quote: what the promise allows succeeds -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract Percolator Percolator.LimitBook

/-- The one number of a stored order that a fill multiplies by is at most `BPS_DEN`. -/
def SafeOrders (s : Audit.Orders) : Prop :=
  ∀ i < 8, (s i).kind = STOP ∨ (s i).kind = TAKE ∨ (s i).kind = TRAILING → (s i).param ≤ 10000

/-! ### No step of the arithmetic overflows -/

theorem mulDivE_total (a b : UInt64) (small : b ≤ 10000) : ∃ v, mulDivE a b 10000 = .ok v := by
  have low : b.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp small
  have whole := a.toNat_lt
  have : a.toNat * b.toNat / (10000 : UInt64).toNat < 2 ^ 64 := by
    have bound : a.toNat * b.toNat ≤ a.toNat * 10000 := Nat.mul_le_mul_left _ low
    change a.toNat * b.toNat / 10000 < 2 ^ 64
    omega
  unfold mulDivE
  rw [ite_eq_left ⟨by decide, this⟩]
  exact ⟨_, rfl⟩

theorem stepE_total (a b : UInt64) (small : b ≤ 10000) : ∃ v, stepE a b = .ok v := by
  have low : b.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp small
  have whole := a.toNat_lt
  have bound : a.toNat * b.toNat ≤ a.toNat * 10000 := Nat.mul_le_mul_left _ low
  have : (a.toNat * b.toNat + 9999) / 10000 < 2 ^ 64 := by omega
  unfold stepE
  rw [ite_eq_left this]
  exact ⟨_, rfl⟩

theorem priceE_total (now : UInt64) (r : Order) (mark band : UInt64) (within : band ≤ 10000)
    (safe : r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING → r.param ≤ 10000) :
    ∃ v, priceE now r mark band = .ok v := by
  obtain ⟨widest, w⟩ := mulDivE_total mark band within
  unfold priceE
  dsimp only
  split
  · exact ⟨_, rfl⟩
  split
  · next kind =>
    have kinds : r.kind = STOP ∨ r.kind = TAKE := by simpa only [Bool.or_eq_true, beq_iff_eq] using kind
    obtain ⟨asked, m⟩ := mulDivE_total mark r.param (safe (kinds.imp_right .inl))
    split
    · split
      · exact ⟨_, rfl⟩
      · rw [w, m]; exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · rw [w, m]; exact ⟨_, rfl⟩
  split
  · next kind =>
    obtain ⟨step, m⟩ := stepE_total r.trigger r.param (safe (.inr (.inr (beq_iff_eq.mp kind))))
    split
    · exact ⟨_, rfl⟩
    · rw [m]; exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem gateQ_total (slot time : UInt64) (r : Order) (a : MatcherRow) (within : a.bandBps ≤ 10000)
    (safe : r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING → r.param ≤ 10000) : ∃ v, gateQ slot time r a = .ok v := by
  obtain ⟨widest, w⟩ := mulDivE_total a.mark a.bandBps within
  obtain ⟨price, p⟩ := priceE_total slot r a.mark a.bandBps within safe
  unfold gateQ
  simp only [p, w, Bind.bind, Except.bind, Pure.pure, Except.pure]
  repeat' split
  all_goals exact ⟨_, rfl⟩

/-! ### The eight slots -/

theorem bestE_total (takerBuys : UInt8) (price : Nat → Except UInt64 UInt64) : ∀ n,
    (∀ k < n, ∃ v, price k = .ok v) → ∃ best, bestE takerBuys price n = .ok best
  | 0, _ => ⟨_, rfl⟩
  | n + 1, all => by
    obtain ⟨best, first⟩ := bestE_total takerBuys price n fun k h => all k (Nat.lt_succ_of_lt h)
    obtain ⟨v, here⟩ := all n (Nat.lt_succ_self n)
    exact ⟨pick takerBuys best n v, by unfold bestE; rw [first, here]; rfl⟩

/-- A row succeeds on a book where the promise lets it be answered. -/
theorem answer_total (slot time : UInt64) (a : MatcherRow) (quoteAt : UInt64) (book : ByteArray) (s : Audit.Orders)
    (agree : ∀ n < 8, (Audit.view book).order n = s n) (safe : SafeOrders s) (within : a.bandBps ≤ 10000)
    (q : LimitBook.Quote) (mid : Audit.Orders) (allowed : Audit.Answer slot time s a q mid) :
    ∃ new, answerQ slot time a quoteAt book = .ok new := by
  obtain ⟨buys, asked, mark, i, small, can, -, -, -, -⟩ := allowed
  have good : (a.takerBuys <= 1 && a.qty > 0 && a.mark > 0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
    exact ⟨⟨buys, asked⟩, mark⟩
  have read : ∀ n < 8, Order.readBytesAt book (orderAt (UInt64.ofNat n)) = s n := fun n hn => agree n hn
  have gates : ∀ n < 8, ∃ v, gateQ slot time (Order.readBytesAt book (orderAt (UInt64.ofNat n))) a = .ok v :=
    fun n hn => by rw [read n hn]; exact gateQ_total slot time (s n) a within (safe n hn)
  obtain ⟨best, found⟩ := bestE_total a.takerBuys
    (fun n => gateQ slot time (Order.readBytesAt book (orderAt (UInt64.ofNat n))) a) 8 gates
  have some_ : best.2 ≠ 0 := by
    intro none
    obtain ⟨-, which⟩ := bestE_isBest _ _ _ _ found
    have zero := (which.resolve_right fun c => c.1 none).2 i small
    dsimp only at zero
    rw [read i small] at zero
    exact ((gateQ_iff zero _).mp can).2 rfl
  unfold answerQ
  simp only [good, Bool.not_true, Bool.false_eq_true, ↓reduceIte, found, Bind.bind, Except.bind]
  rw [ite_eq_right (fun c => some_ (beq_iff_eq.mp c))]
  exact ⟨_, rfl⟩

/-! ### The promise names one answer -/

theorem answer_one (slot time : UInt64) (s : Audit.Orders) (a : MatcherRow) (_safe : SafeOrders s)
    (_within : a.bandBps ≤ 10000) (p q : LimitBook.Quote) (s₁ s₂ : Audit.Orders)
    (one : Audit.Answer slot time s a p s₁) (two : Audit.Answer slot time s a q s₂) : p = q ∧ s₁ = s₂ := by
  obtain ⟨-, -, -, i, small, can, best, qty, -, after⟩ := one
  obtain ⟨-, -, -, k, small', can', best', qty', -, after'⟩ := two
  have first := best k small' _ can'
  have second := best' i small _ can
  have price : p.price.toNat = q.price.toNat := by
    have x := first.1
    have y := second.1
    unfold Audit.Better at x y
    split at x
    · next buys => rw [ite_eq_left buys] at y; omega
    · next sells => rw [ite_eq_right sells] at y; omega
  have same : i = k := Nat.le_antisymm (first.2 price.symm) (second.2 price)
  subst same
  have both : p = q := by
    have quantity : p.qty = q.qty := qty.trans qty'.symm
    have price := UInt64.toNat_inj.mp price
    cases p; cases q
    simp only [LimitBook.Quote.mk.injEq]
    exact ⟨price, quantity⟩
  subst both
  exact ⟨rfl, after.trans after'.symm⟩

/-- A fill changes no order's kind or parameter. -/
theorem filled_safe (now : UInt64) (s : Audit.Orders) (i : Nat) (q : UInt64) (safe : SafeOrders s) (_small : i < 8) :
    SafeOrders (Audit.filled now s i q) := by
  have kept : ∀ n, ((Audit.filled now s i q) n).kind = (s n).kind ∧
      ((Audit.filled now s i q) n).param = (s n).param := by
    intro n
    unfold Audit.filled Audit.set
    dsimp only
    repeat' split
    all_goals (by_cases at_i : n = i <;> by_cases at_j : n = (s i).link.toNat <;> simp_all)
  intro n hn kinds
  rw [(kept n).1] at kinds
  rw [(kept n).2]
  exact safe n hn kinds

/-! ### All rows -/

theorem fold_total (slot time : UInt64) (ix : ByteArray) : ∀ (count start : Nat) (book : ByteArray),
    start + count ≤ 8 → book.size = 896 → ∀ s : Audit.Orders, (∀ n < 8, (Audit.view book).order n = s n) →
    SafeOrders s → (∀ j ∈ List.range' start count, (MatcherRequest.row ix j).bandBps ≤ 10000) →
    ∀ (quotes : List LimitBook.Quote) (s' : Audit.Orders),
      Audit.Answers slot time s ((List.range' start count).map (MatcherRequest.row ix)) quotes s' →
    ∃ new, (List.range' start count).foldlM
      (fun t j => answerQ slot time (MatcherRequest.row ix j) (16 + 16 * UInt64.ofNat j) t) book = .ok new := by
  intro count
  induction count with
  | zero => exact fun _ book _ _ _ _ _ _ _ _ _ => ⟨book, rfl⟩
  | succ count ih =>
    intro start book inside size s agree safe band quotes s' promised
    rw [List.range'_succ, List.map_cons] at promised
    cases quotes with
    | nil => exact promised.elim
    | cons q rest =>
    obtain ⟨mid, one, more⟩ := promised
    have here := band start (by rw [List.range'_succ]; exact List.mem_cons_self)
    obtain ⟨next, ran⟩ := answer_total slot time _ (16 + 16 * UInt64.ofNat start) book s agree safe here q mid one
    obtain ⟨q', s1, first, nextSize, orders, -⟩ := answer_quote slot time _ book next start (by omega) size s agree ran
    obtain ⟨-, rfl⟩ := answer_one slot time s _ safe here q' q s1 mid first one
    have safeMid : SafeOrders s1 := by
      obtain ⟨-, -, -, i, small, -, -, -, -, rfl⟩ := one
      exact filled_safe slot s i _ safe small
    obtain ⟨new, all⟩ := ih (start + 1) next (by omega) nextSize s1 orders safeMid
      (fun j hj => band j (by rw [List.range'_succ]; exact List.mem_cons_of_mem _ hj)) rest s' more
    exact ⟨new, by rw [List.range'_succ, List.foldlM_cons, ran]; exact all⟩

/-! ### The call -/

/-- What the promise allows succeeds, on a book whose stored orders are safe and at bands of at most `BPS_DEN`. -/
theorem quote_allowed_ok (d : Audit.Quoting) (al : d.Allowed)
    (safe : SafeOrders (Audit.view d.book.old.data).order) (band : ∀ a ∈ d.rows, a.bandBps ≤ 10000) : d.ok := by
  obtain ⟨count, distinct, one, most, inside, writes, ⟨live, owned, size, tagged⟩,
    ⟨⟨lamports, owner, pflSize, pflTag⟩, dex, ownerIs, names, key2, callerIs⟩, answers, s', promised⟩ := al
  change (d.c.acctOrEmpty (d.key 0)).data.size = 896 at size
  have ixSmall : d.ix.size < 2 ^ 64 := by have := d.fits.2.2; omega
  have countIs : (countOf d.ix).toNat = d.count := UInt8.toNat_toUInt64 _
  have unique : ((d.metas.take 3).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  have specs := (quote_specs d.c.slot d.c.unixTimestamp d).mpr ⟨⟨writes, live, owned, size, tagged⟩, pflSize, pflTag⟩
  have read : (quoteHandler d.c.slot d.c.unixTimestamp).read.eval d.inputs =
      .ok (batchOf d.c.slot d.c.unixTimestamp d.ix) :=
    (quote_read d.c.slot d.c.unixTimestamp d.inputs (batchOf d.c.slot d.c.unixTimestamp d.ix)).mpr
      ⟨(count_ok d.ix ixSmall).mpr (by rw [countIs]; exact ⟨⟨one, most⟩, inside⟩),
        ⟨lamports, owner, dex, ownerIs, names⟩,
        (fromPercolator_eval d.inputs (data_small d 2)).mpr ⟨key2, callerIs⟩, rfl⟩
  obtain ⟨-, -, orders, -⟩ := start_view _ size tagged d.number
  have long : 64 ≤ d.ix.size := by omega
  have bands : ∀ j ∈ List.range' 0 d.count, (MatcherRequest.row d.ix j).bandBps ≤ 10000 := by
    intro j member
    exact band _ (by rw [rows_range]; exact List.mem_map.mpr ⟨j, member, rfl⟩)
  rw [rows_range] at promised
  obtain ⟨last, folded⟩ := fold_total d.c.slot d.c.unixTimestamp d.ix d.count 0 _ (by omega)
    (by rw [DslLifecycle.applyWordsBytes_size, size]) (Audit.view (d.c.acctOrEmpty (d.key 0)).data).order orders
    safe bands answers s' promised
  have result : (quoteLoop (0 : Fin 3) Batch.slot Batch.time Batch.count).result
      (batchOf d.c.slot d.c.unixTimestamp d.ix) d.ix
      (StepHandler.startTable (fun slot => quoteHandler slot d.c.unixTimestamp)
        (quoteLoop (0 : Fin 3) Batch.slot Batch.time Batch.count) d.inputs
        (batchOf d.c.slot d.c.unixTimestamp d.ix) d.c.slot (batchOf d.c.slot d.c.unixTimestamp d.ix)) = .ok last := by
    change (List.range (countOf d.ix).toNat).foldlM
      (fun t j => answerQ d.c.slot d.c.unixTimestamp (MatcherRequest.row d.ix j) (16 + 16 * UInt64.ofNat j) t)
      (DslLifecycle.applyWordsBytes (d.c.acctOrEmpty (d.key 0)).data (Head.set [.header 0, .seq d.number]).words) =
        .ok last
    rw [countIs, List.range_eq_range']
    exact folded
  obtain ⟨post, run, -, -, accepted⟩ := StepHandler.works_run (fun slot => quoteHandler slot d.c.unixTimestamp)
    (quoteLoop (0 : Fin 3) Batch.slot Batch.time Batch.count) (fun _ => quote_safe _ _) (fun _ => quote_bounded _ _)
    (quote_refines (0 : Fin 3) Batch.slot Batch.time Batch.count) (quote_checked _) d.c
    d.metas d.sg d.ix
    d.pid PErr.aliasedAccounts d.cpi d.linked d.returns d.fits d.enough unique long
    (batchOf d.c.slot d.c.unixTimestamp d.ix) (batchOf d.c.slot d.c.unixTimestamp d.ix) last
    specs (fun p listed => nomatch listed) read rfl result
  refine ⟨post, ?_, accepted⟩
  have routed : entry ACC_MEM_LO d.start = CheckedDispatch.exactly 3
      (Handler.entryTimed (fun now => quoteSteps now.unixTime now.slot) Handler.getClockNow PErr.aliasedAccounts)
      Err.invalidArgument ACC_MEM_LO d.start :=
    (congrFun (congrFun table ACC_MEM_LO) d.start).trans
      (Handler.dispatchRows_run d.fits d.opcode.1 (by rw [d.opcode.2]; exact quote_row) Proofs.unique)
  have three : d.metas.length = 3 := count
  rw [routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl (by decide), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact (Handler.entryTimed_start (fun now => quoteSteps now.unixTime now.slot) PErr.aliasedAccounts d.cpi d.linked
    d.returns d.fits d.enough unique).trans run

end Percolator.LimitBook.Proofs
