import Percolator.Matchers.Proofs.LimitExample

/-!
# A linked pair with a fired order, in a book that the program made

`InitBook`, `PlaceOrder` of a stop order, `PlaceOrder` of a limit order linked to it, and a `Quote` that takes 300 of
the 500 of the stop order. This is what `LinksAreMutual` and the `FIRED` part of `NeverGrows` assume. Also an order
without a limit price that can answer, for `MarketOrderPrice`.
-/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit
open Percolator.Declared

/-- Sell 500 of market 1 once the mark is at 1_100_000 or below, with 1 percent slippage and no limit price. -/
def stopData : ByteArray :=
  ⟨#[1, 0, STOP, 0, 0, 0xFF] ++ (u64ToLeBytes 1).toArray ++ (u64ToLeBytes 0).toArray ++
    (u64ToLeBytes 1100000).toArray ++ (u64ToLeBytes 500).toArray ++ (u64ToLeBytes 0).toArray ++
    (u64ToLeBytes 100).toArray⟩

/-- Sell 500 of market 1 at 1_000_000, in slot 1, linked to slot 0. -/
def linkedData : ByteArray :=
  ⟨#[1, 1, 0, 0, 0, 0] ++ (u64ToLeBytes 1).toArray ++ (u64ToLeBytes 1000000).toArray ++
    (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 500).toArray ++ (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 0).toArray⟩

def stopOrder : Order := Place.order (Request.readBytes stopData)
def linkedOrder : Order := Place.order (Request.readBytes linkedData)

/-- `PlaceOrder` of the owner on the chain `c`. -/
def placeAt (c : Chain) (data : ByteArray) (op : 0 < data.size ∧ byteArrayRead data 0 = 1)
    (fits : AgaveTxBounds c [⟨book, true⟩, ⟨owner, false⟩] [owner] data) : Place :=
  { c := c, pid := pid, sg := [owner], ix := data, metas := [⟨book, true⟩, ⟨owner, false⟩], cpi := defaultCpiHandler,
    linked := [], returns := fun _ _ => none, enough := Nat.le_refl 2, fits := fits, opcode := op,
    policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }

theorem place_small (data : ByteArray) (size : data.size = 54) :
    AgaveTxBounds (chain pid) [⟨book, true⟩, ⟨owner, false⟩] [owner] data :=
  bounds_of (by decide) (fun m hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide +kernel) (by
    have other : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs (chain pid)
        [⟨book, true⟩, ⟨owner, false⟩] [owner]) + 8 + 54 + 32 < 2 ^ 64 := by decide +kernel
    rw [size]
    exact other)

/-- What a successful `PlaceOrder` leaves: the accounts as before, and these orders in the book. -/
theorem placed (d : Place) (allowed : d.Allowed) (ours : d.pid = pid) (is : d.book.key = book)
    (new : d.book.new = d.after.acctOrEmpty book) (old : d.book.old = d.c.acctOrEmpty book) :
    Same d.c d.committed ∧ d.committed.acctOrEmpty book = d.book.new ∧ IsBook d.book.new pid ∧
      (view d.book.new.data).head = (view d.book.old.data).head ∧ d.Effect := by
  have ok : d.ok := works.2.2.2.1 _ allowed
  obtain ⟨effect, data, only⟩ := effects.2.1 _ ok
  obtain ⟨same, now_⟩ := same_after d ok d.book is new old data only
  obtain ⟨marker, head, _, _⟩ := effect
  obtain ⟨live, eq, size⟩ := data
  have was : IsBook d.book.old pid := ours ▸ allowed.2.2.2.1.2.2.1
  refine ⟨same, now_, ⟨?_, ?_, ?_, marker.trans was.2.2.2⟩, head, (effects.2.1 _ ok).1⟩
  · rw [eq]; exact live
  · rw [eq]; exact was.2.1
  · rw [size]; exact was.2.2.1

/-- A book of the program with a linked pair, one of which has fired. -/
theorem linkedAndFired : ∃ c : Chain, Reached entry dep c ∧ IsBook (c.acctOrEmpty book) dep.progId ∧
    let s := (view (c.acctOrEmpty book).data).order
    (s 0).active ≠ 0 ∧ (s 0).link ≠ NONE ∧ (s 0).flags &&& FIRED ≠ 0 := by
  -- `InitBook`
  have ok1 : initCall.ok := works.1 _ init_allowed
  obtain ⟨effect1, data1, only1⟩ := effects.1 _ ok1
  obtain ⟨same1, book1⟩ := same_after initCall ok1 initCall.book rfl rfl rfl data1 only1
  obtain ⟨marker1, head1, empty1, _⟩ := effect1
  have new1 : IsBook initCall.book.new pid := by
    obtain ⟨live, eq, size⟩ := data1
    refine ⟨?_, ?_, ?_, marker1⟩
    · rw [eq]; exact live
    · rw [eq]; rfl
    · rw [size]; exact List.length_replicate ..
  have head_is : (view initCall.book.new.data).head.owner = owner ∧
      (view initCall.book.new.data).head.percolatorProg = percolator ∧
      (view initCall.book.new.data).head.dex = dex := by
    rw [head1]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = initCall.committed := ⟨_, rfl⟩
  have step1 : EntryStep dep (chain pid) (.ours initCall.metas initCall.sg initCall.ix initCall.calls) c1 :=
    hc1.symm ▸ stepped initCall rfl ok1
  have same1' : Same (chain pid) c1 := hc1.symm ▸ same1
  have book1' : c1.acctOrEmpty book = initCall.book.new := hc1.symm ▸ book1
  have only1' : ∀ k, k ∉ [initCall.book.key] → c1.acctOrEmpty k = (chain pid).acctOrEmpty k :=
    fun k hk => hc1.symm ▸ only1 k hk
  -- the stop order
  let first : Place := placeAt c1 stopData (by decide)
    (bounds_same same1' (place_small stopData (by decide)))
  have old2 : first.book.old = initCall.book.new := book1'
  have allowed2 : first.Allowed := by
    refine ⟨rfl, by change [book, owner].Nodup; decide, by change 54 ≤ stopData.size; decide,
      ⟨?_, ?_, old2 ▸ new1, ?_⟩, ?_, ?_, ?_⟩
    · change owner ∈ [owner]; decide
    · change metaIsWritable [⟨book, true⟩, ⟨owner, false⟩] book = true; decide
    · rw [old2]; exact head_is.1
    · change (Request.readBytes stopData).slot.toNat < 8; decide +kernel
    · change GoodParams (Request.readBytes stopData); unfold GoodParams; decide +kernel
    · intro linked
      exact absurd (show (Request.readBytes stopData).link = NONE by decide +kernel) linked
  obtain ⟨same2, book2, new2, head2, effect2⟩ := placed first allowed2 rfl rfl rfl rfl
  have was : ∀ k < 8, (view first.book.old.data).order k = empty := fun k h => by
    rw [old2]; exact empty1 k h
  have one : ∀ k < 8, (view first.book.new.data).order k = if k = 0 then stopOrder else empty := by
    intro k small
    have slot : first.req.slot.toNat = 0 := by
      change (Request.readBytes stopData).slot.toNat = 0; decide +kernel
    have link : first.req.link = NONE := by
      change (Request.readBytes stopData).link = NONE; decide +kernel
    have none_ : linkedBack (view first.book.old.data).order 0 = none := by
      unfold linkedBack
      refine ite_eq_right fun c => c.1 ?_
      rw [was 0 (by decide)]
      decide +kernel
    rw [effect2.2.2.2 k small]
    simp only [link, ite_true, slot, Audit.set, removed, none_]
    by_cases zero : k = 0
    · simp only [zero, ite_true]
      rfl
    · simp only [zero, ite_false, was k small]
  have ok2 : first.ok := works.2.2.2.1 _ allowed2
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = first.committed := ⟨_, rfl⟩
  have step2 : EntryStep dep c1 (.ours first.metas first.sg first.ix first.calls) c2 :=
    hc2.symm ▸ stepped first rfl ok2
  have same2' : Same c1 c2 := hc2.symm ▸ same2
  have book2' : c2.acctOrEmpty book = first.book.new := hc2.symm ▸ book2
  have only2' : ∀ k, k ∉ [first.book.key] → c2.acctOrEmpty k = c1.acctOrEmpty k :=
    fun k hk => hc2.symm ▸ (effects.2.1 _ ok2).2.2 k hk
  -- the linked limit order
  let second : Place := placeAt c2 linkedData (by decide)
    (bounds_same same2' (bounds_same same1' (place_small linkedData (by decide))))
  have old3 : second.book.old = first.book.new := book2'
  have allowed3 : second.Allowed := by
    refine ⟨rfl, by change [book, owner].Nodup; decide, by change 54 ≤ linkedData.size; decide,
      ⟨?_, ?_, old3 ▸ new2, ?_⟩, ?_, ?_, ?_⟩
    · change owner ∈ [owner]; decide
    · change metaIsWritable [⟨book, true⟩, ⟨owner, false⟩] book = true; decide
    · rw [old3, head2, old2]; exact head_is.1
    · change (Request.readBytes linkedData).slot.toNat < 8; decide +kernel
    · change GoodParams (Request.readBytes linkedData); unfold GoodParams; decide +kernel
    · intro _
      have link : second.req.link.toNat = 0 := by
        change (Request.readBytes linkedData).link.toNat = 0; decide +kernel
      have at0 : (view second.book.old.data).order 0 = stopOrder := by
        rw [old3, one 0 (by decide)]
        rfl
      rw [link, at0]
      refine ⟨by decide, by change 0 ≠ (Request.readBytes linkedData).slot.toNat; decide +kernel,
        by decide +kernel, ?_, Or.inl (by decide +kernel)⟩
      change stopOrder.market = (Request.readBytes linkedData).market
      decide +kernel
  obtain ⟨same3, book3, new3, head3, effect3⟩ := placed second allowed3 rfl rfl rfl rfl
  have two : (view second.book.new.data).order 0 = { stopOrder with link := 1 } ∧
      (view second.book.new.data).order 1 = linkedOrder ∧
      ∀ k < 8, 2 ≤ k → (view second.book.new.data).order k = empty := by
    have slot : second.req.slot.toNat = 1 := by
      change (Request.readBytes linkedData).slot.toNat = 1; decide +kernel
    have slot' : second.req.slot = 1 := by
      change (Request.readBytes linkedData).slot = 1; decide +kernel
    have link : second.req.link = 0 := by
      change (Request.readBytes linkedData).link = 0; decide +kernel
    have before : ∀ k < 8, (view second.book.old.data).order k = if k = 0 then stopOrder else empty := by
      intro k small
      rw [old3]
      exact one k small
    have none_ : linkedBack (view second.book.old.data).order 1 = none := by
      unfold linkedBack
      refine ite_eq_right fun c => c.1 ?_
      rw [before 1 (by decide)]
      decide +kernel
    have no : second.req.link ≠ NONE := by rw [link]; decide
    have zero : second.req.link.toNat = 0 := by rw [link]; rfl
    refine ⟨?_, ?_, fun k small big => ?_⟩
    · rw [effect3.2.2.2 0 (by decide)]
      simp only [no, ite_false, slot, zero, Audit.set, removed, none_, ite_true, Nat.zero_ne_one]
      rw [before 0 (by decide), slot']
      rfl
    · rw [effect3.2.2.2 1 (by decide)]
      simp only [no, ite_false, slot, zero, Audit.set, removed, none_, ite_true, Nat.one_ne_zero]
      rfl
    · rw [effect3.2.2.2 k small]
      have a : k ≠ 0 := by omega
      have b : k ≠ 1 := by omega
      simp only [no, ite_false, slot, zero, Audit.set, removed, none_, a, b]
      rw [before k small]
      simp only [a, ite_false]
  have ok3 : second.ok := works.2.2.2.1 _ allowed3
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = second.committed := ⟨_, rfl⟩
  have step3 : EntryStep dep c2 (.ours second.metas second.sg second.ix second.calls) c3 :=
    hc3.symm ▸ stepped second rfl ok3
  have same3' : Same c2 c3 := hc3.symm ▸ same3
  have book3' : c3.acctOrEmpty book = second.book.new := hc3.symm ▸ book3
  have only3' : ∀ k, k ∉ [second.book.key] → c3.acctOrEmpty k = c2.acctOrEmpty k :=
    fun k hk => hc3.symm ▸ (effects.2.1 _ ok3).2.2 k hk
  -- the quote
  let quoteCall : Quoting :=
    { c := c3, pid := pid, sg := [], ix := quoteData,
      metas := [⟨book, true⟩, ⟨portfolio, false⟩, ⟨instructionsAccount, false⟩], cpi := defaultCpiHandler,
      linked := [], returns := fun _ _ => none, enough := Nat.le_refl 3
      fits := bounds_same same3' (bounds_same same2' (bounds_same same1' (bounds_of (by decide) (fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> decide +kernel) (by decide +kernel))))
      opcode := by decide
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _
      unlinked := unlinked_nil }
  have old4 : quoteCall.book.old = second.book.new := book3'
  have others : ∀ k, k ≠ book → quoteCall.c.acctOrEmpty k = (chain pid).acctOrEmpty k := fun k h => by
    have a : k ∉ [initCall.book.key] := fun m => h (List.mem_singleton.1 m)
    have b : k ∉ [first.book.key] := fun m => h (List.mem_singleton.1 m)
    have c : k ∉ [second.book.key] := fun m => h (List.mem_singleton.1 m)
    exact (only3' k c).trans ((only2' k b).trans (only1' k a))
  have pfl : quoteCall.portfolio.old = portfolioAcct := others portfolio (by decide)
  have sys : quoteCall.sysvar.old = sysvarAcct := others instructionsAccount (by decide)
  have rows : quoteCall.rows = [MatcherRequest.row quoteData 0] := rfl
  have band : ∀ a ∈ quoteCall.rows, a.bandBps ≤ BPS_DEN := by
    rw [rows]
    intro a ha
    rw [List.mem_singleton.1 ha]
    decide +kernel
  have at0 : (view quoteCall.book.old.data).order 0 = { stopOrder with link := 1 } := by
    rw [old4]; exact two.1
  have at1 : (view quoteCall.book.old.data).order 1 = linkedOrder := by
    rw [old4]; exact two.2.1
  have idle : ∀ k < 8, 2 ≤ k → ((view quoteCall.book.old.data).order k).active = 0 := fun k small big => by
    rw [old4, two.2.2 k small big]
    decide +kernel
  have can : CanAnswer quoteCall.c.slot { stopOrder with link := 1 } (MatcherRequest.row quoteData 0) 990000 := by
    unfold CanAnswer
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
      by decide +kernel, fun h => absurd (by decide +kernel) h, by decide +kernel,
      fun h => absurd (by decide +kernel) h, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
      fun h => absurd (by decide +kernel) h, fun h => absurd h (by decide +kernel)⟩
    unfold Price
    rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
    refine ⟨Or.inr ?_, by decide +kernel⟩
    rw [ite_eq_left (by decide +kernel), ite_eq_right (by decide +kernel)]
    decide +kernel
  have price0 : ∀ p, CanAnswer quoteCall.c.slot { stopOrder with link := 1 } (MatcherRequest.row quoteData 0) p →
      p = 990000 := by
    intro p other
    have price := other.2.2.2.2.2.2.2.2.1
    unfold Price at price
    rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)] at price
    exact price.2.trans (by decide +kernel)
  have price1 : ∀ p, CanAnswer quoteCall.c.slot linkedOrder (MatcherRequest.row quoteData 0) p → p = 1000000 := by
    intro p other
    have price := other.2.2.2.2.2.2.2.2.1
    unfold Price at price
    rw [ite_eq_left (by decide +kernel)] at price
    exact price.2.trans (by decide +kernel)
  have which : ∀ k < 8, ∀ p, CanAnswer quoteCall.c.slot ((view quoteCall.book.old.data).order k)
      (MatcherRequest.row quoteData 0) p → k = 0 ∧ p = 990000 ∨ k = 1 ∧ p = 1000000 := by
    intro k small p answers
    by_cases zero : k = 0
    · subst zero
      rw [at0] at answers
      exact Or.inl ⟨rfl, price0 p answers⟩
    by_cases single : k = 1
    · subst single
      rw [at1] at answers
      exact Or.inr ⟨rfl, price1 p answers⟩
    exact absurd (idle k small (by omega)) answers.1
  have takes : (MatcherRequest.row quoteData 0).takerBuys = 1 := by decide +kernel
  have most : min (MatcherRequest.row quoteData 0).qty
      (mostFor { stopOrder with link := 1 } (MatcherRequest.row quoteData 0)) = 300 := by decide +kernel
  have allowed4 : quoteCall.Allowed := by
    have book4 : IsBook quoteCall.book.old pid := old4 ▸ new3
    refine ⟨rfl, by change [book, portfolio, instructionsAccount].Nodup; decide,
      by change 1 ≤ 1; decide, by change 1 ≤ 8; decide, by change 16 + 1 * 48 ≤ quoteData.size; decide,
      ?_, book4, ?_, ?_⟩
    · change metaIsWritable [⟨book, true⟩, ⟨portfolio, false⟩, ⟨instructionsAccount, false⟩] book = true; decide
    · have h : (view quoteCall.book.old.data).head = (view initCall.book.new.data).head := by
        rw [old4, head3, old3, head2, old2]
      unfold Quoting.FromPercolator
      simp only [h, head_is.1, head_is.2.1, head_is.2.2, pfl, sys]
      refine ⟨⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
        by decide +kernel, by change _ = book; decide +kernel, rfl, ?_⟩
      change CallerIs sysvarAcct.data percolator dex portfolio book
      unfold CallerIs
      decide +kernel
    · refine ⟨[⟨990000, 300⟩], filled quoteCall.c.slot (view quoteCall.book.old.data).order 0 300, ?_⟩
      rw [rows]
      refine ⟨_, ⟨by decide +kernel, by decide +kernel, by decide +kernel, 0, by decide, ?_, ?_, ?_,
        by decide, rfl⟩, rfl⟩
      · rw [at0]
        exact can
      · intro k small p answers
        change ¬ Better (MatcherRequest.row quoteData 0).takerBuys p 990000 ∧ (p = 990000 → 0 ≤ k)
        refine ⟨?_, fun _ => Nat.zero_le _⟩
        unfold Better
        rw [takes, ite_eq_left (by decide)]
        rcases which k small p answers with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      · rw [at0]
        exact most.symm
  have history : HistoryPath (EntryStep dep) (chain systemProgId)
      [.other systemProgId, .ours initCall.metas initCall.sg initCall.ix initCall.calls,
        .ours first.metas first.sg first.ix first.calls, .ours second.metas second.sg second.ix second.calls]
      c3 :=
    .entry assigned (.entry step1 (.entry step2 (.entry step3 (.nil _))))
  have reached : Reached entry dep quoteCall.c := ⟨rfl, by decide, chain systemProgId, _, fresh, history⟩
  have ok4 : quoteCall.ok := quoteWorks dep quoteCall reached rfl band allowed4
  obtain ⟨effect4, data4, only4⟩ := effects.2.2.1 _ ok4
  obtain ⟨_, book5⟩ := same_after quoteCall ok4 quoteCall.book rfl rfl rfl data4 only4
  obtain ⟨quotes, s', answers, marker4, _, orders4, _⟩ := effect4
  have filled0 : s' 0 = (filled quoteCall.c.slot (view quoteCall.book.old.data).order 0 300) 0 := by
    rw [rows] at answers
    match quotes, answers with
    | [q], answers =>
      obtain ⟨mid, ⟨_, _, _, i, small, answered, best, qty, _, is⟩, rest⟩ := answers
      have last : s' = mid := rest
      have zero : i = 0 := by
        rcases which i small _ answered with ⟨h, _⟩ | ⟨h, price⟩
        · exact h
        refine absurd ?_ (best 0 (by decide) 990000 (at0 ▸ can)).1
        unfold Better
        rw [takes, price, ite_eq_left (by decide)]
        decide
      subst zero
      rw [at0, most] at qty
      rw [last, is, qty]
    | [], answers => exact answers.elim
    | _ :: _ :: _, answers =>
      obtain ⟨_, _, rest⟩ := answers
      exact rest.elim
  have end_ : (view (quoteCall.committed.acctOrEmpty book).data).order 0 = s' 0 := by
    rw [book5, orders4 0 (by decide)]
  refine ⟨quoteCall.committed, ⟨rfl, by decide, chain systemProgId, _, fresh,
    .entry assigned (.entry step1 (.entry step2 (.entry step3 (.entry (stepped quoteCall rfl ok4) (.nil _)))))⟩,
    ?_, ?_⟩
  · change IsBook (quoteCall.committed.acctOrEmpty book) pid
    rw [book5]
    obtain ⟨live, eq, size⟩ := data4
    have was : IsBook quoteCall.book.old pid := old4 ▸ new3
    refine ⟨?_, ?_, ?_, marker4⟩
    · rw [eq]; exact live
    · rw [eq]; exact was.2.1
    · rw [size]; exact was.2.2.1
  · dsimp only
    rw [end_, filled0]
    generalize (view quoteCall.book.old.data).order = s at at0 at1 ⊢
    generalize quoteCall.c.slot = now
    unfold filled
    have link : ({ stopOrder with link := 1 } : Order).link.toNat = 1 := rfl
    have other : linkedOrder.active ≠ 0 ∧ linkedOrder.market = stopOrder.market ∧
        linkedOrder.remaining - min 300 linkedOrder.remaining ≠ 0 := by decide +kernel
    simp only [at0, at1, link, Audit.set, Nat.one_ne_zero, ite_false]
    rw [ite_eq_left ⟨by decide, by decide, other.1, other.2.1⟩, ite_eq_right other.2.2]
    simp only [Audit.set, Nat.zero_ne_one, ite_false, ite_true]
    decide +kernel

/-- A stop order without a limit price that can answer a row: what `MarketOrderPrice` assumes. -/
theorem marketOrder : ∃ (r : Order) (a : MatcherRow) (p : Nat),
    0 < a.mark ∧ CanAnswer 10 r a p ∧ r.limit = 0 := by
  refine ⟨stopOrder, MatcherRequest.row quoteData 0, 990000, by decide +kernel, ?_, by decide +kernel⟩
  unfold CanAnswer
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
    by decide +kernel, fun h => absurd (by decide +kernel) h, by decide +kernel,
    fun h => absurd (by decide +kernel) h, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => absurd (by decide +kernel) h, fun h => absurd h (by decide +kernel)⟩
  unfold Price
  rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
  refine ⟨Or.inr ?_, by decide +kernel⟩
  rw [ite_eq_left (by decide +kernel), ite_eq_right (by decide +kernel)]
  decide +kernel

end Percolator.LimitBook.Proofs.Example

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.LimitBook.Proofs.Example."
