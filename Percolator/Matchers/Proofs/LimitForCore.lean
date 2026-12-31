import Percolator.Matchers.Proofs.LimitSentences

/-!
# The Limit order book answers every request of Percolator

`accepted` puts the quote's sentences together for one request: it goes through, and the answer is one that
Percolator takes. It is a theorem about the matcher's own instruction; how Percolator calls it is Percolator's side.

The book does not use the taker's limit: Core does not pass it on, though a matcher can read
it in the instructions sysvar. What it promises is a price inside the band of the request, so a limit at or beyond the
band's far edge is kept. `one_row` says what "there is a fitting order" means for one row.
-/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit

/-- **The account** is set up and ready: the book is one that the program made, can be written, and Percolator asks,
in a trade against the owner's portfolio that names this book. -/
def SetUp (dep : Deployment) (d : Quoting) : Prop :=
  Reached entry dep d.c ∧ d.pid = dep.progId ∧ d.metas.length = QuotingAcc.count ∧ d.Distinct ∧ d.book.writable ∧
  IsBook d.book.old d.pid ∧ d.FromPercolator

/-- The request has 1 to 8 rows, all there, every band at most 100%, and **for each row there is a fitting order**,
after the rows before it were filled (`Answers`). -/
def CoreRequest (d : Quoting) : Prop :=
  1 ≤ d.count ∧ d.count ≤ 8 ∧ 16 + d.count * 48 ≤ d.ix.size ∧ (∀ a ∈ d.rows, a.bandBps ≤ BPS_DEN) ∧
  ∃ quotes s', Answers d.c.slot d.c.unixTimestamp (view d.book.old.data).order d.rows quotes s'

/-- Each row's quote is the price at which some order could answer it. -/
theorem answered_row (slot time : UInt64) : ∀ (rows : List MatcherRow) (quotes : List LimitBook.Quote) (s s' : Orders),
    Answers slot time s rows quotes s' → ∀ (j : Nat) (a : MatcherRow) (q : LimitBook.Quote), rows[j]? = some a →
      quotes[j]? = some q → ∃ r : Order, CanAnswer slot time r a q.price.toNat
  | [], [], _, _, _, _, _, _, row, _ => nomatch row
  | _ :: rows, _ :: quotes, _, s', ⟨mid, one, more⟩, j, a', q', row, quoted => by
    cases j with
    | zero =>
      cases Option.some.inj row
      cases Option.some.inj quoted
      obtain ⟨-, -, -, i, -, can, -⟩ := one
      exact ⟨_, can⟩
    | succ j => exact answered_row slot time rows quotes mid s' more j a' q' row quoted
  | [], _ :: _, _, _, no, _, _, _, _, _ => no.elim
  | _ :: _, [], _, _, no, _, _, _, _, _ => no.elim

/-- **Percolator takes the answer.** For a ready book and such a request the quote succeeds; the answer is good
(number, no error, every price above 0 and every size from 1 to the one asked); every price is inside the band, so a
taker whose limit is at or beyond the band's edge gets it; and only the book changes. -/
theorem accepted (dep : Deployment) (d : Quoting) (ready : SetUp dep d) (asked : CoreRequest d) :
    d.ok ∧
    MatcherRequest.GoodAnswer d.book.new.data d.number d.count (MatcherRequest.row d.ix) ∧
    (∀ j < d.count,
      let a := MatcherRequest.row d.ix j
      let price := ((view d.book.new.data).quote j).price.toNat
      let edge := a.mark.toNat * a.bandBps.toNat / 10000
      ∀ limit : Nat, (a.takerBuys ≠ 0 → a.mark.toNat + edge ≤ limit → price ≤ limit) ∧
        (a.takerBuys = 0 → limit + edge ≤ a.mark.toNat → limit ≤ price)) ∧
    d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key] := by
  obtain ⟨reached, pid, metas, distinct, writable, isBook, caller⟩ := ready
  obtain ⟨some_, few, long, bands, answers⟩ := asked
  have ok : d.ok := quoteWorks dep d reached pid bands
    ⟨metas, distinct, some_, few, long, writable, isBook, caller, answers⟩
  obtain ⟨-, ⟨quotes, s', promised, -, -, -, told, -⟩, data, only⟩ := quote_both d ok
  refine ⟨ok, quoteGoodAnswer d ok, fun j small => ?_, data, only⟩
  have row : d.rows[j]? = Option.some (MatcherRequest.row d.ix j) := by
    unfold Audit.Quoting.rows
    rw [List.getElem?_map, List.getElem?_range small]
    rfl
  obtain ⟨_, can⟩ := answered_row d.c.slot d.c.unixTimestamp d.rows quotes _ s' promised j _ _ row (told j small)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, inBand, -⟩ := can
  unfold bps at inBand
  intro a price edge limit
  change (price - a.mark.toNat) + (a.mark.toNat - price) ≤ edge at inBand
  exact ⟨fun _ _ => by omega, fun _ _ => by omega⟩

/-- **The same in Percolator's words**, for the data that it sends: `r.bytes`. The answer is a good one for the number
and the rows of `r`. -/
theorem takes_request (dep : Deployment) (d : Quoting) (ready : SetUp dep d) (r : MatcherRequest)
    (sent : d.ix = ⟨r.bytes.toArray⟩) (some_ : 1 ≤ r.asks.length) (few : r.asks.length ≤ 8)
    (bands : ∀ a ∈ r.asks, a.bandBps ≤ BPS_DEN)
    (answers : ∃ quotes s',
      Answers d.c.slot d.c.unixTimestamp (view d.book.old.data).order (r.asks.map (·.asRow)) quotes s') :
    d.ok ∧ MatcherRequest.GoodAnswer d.book.new.data r.number r.asks.length
      (MatcherRequest.row ⟨r.bytes.toArray⟩) := by
  have count : d.count = r.asks.length := by
    unfold Audit.Quoting.count
    rw [sent, r.count_bytes, UInt8.toNat_ofNat_of_lt' (show r.asks.length < UInt8.size by
      simp only [UInt8.size]; omega)]
  have number : d.number = r.number := by
    unfold Audit.Quoting.number
    rw [sent, r.number_bytes]
  have rows : d.rows = r.asks.map (·.asRow) := by
    unfold Audit.Quoting.rows
    rw [count, sent, r.rows_bytes]
  have asked : CoreRequest d := by
    refine ⟨count ▸ some_, count ▸ few, ?_, ?_, rows ▸ answers⟩
    · rw [sent, r.size_bytes, count]
      omega
    · rw [rows]
      intro a h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      exact bands b hb
  obtain ⟨ok, good, -⟩ := accepted dep d ready asked
  rw [number, count, sent] at good
  exact ⟨ok, good⟩

theorem least_nat (P : Nat → Prop) (some_ : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, here⟩ := some_
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ m, m < n ∧ P m
    · obtain ⟨m, less, there⟩ := lower
      exact ih m less there
    · exact ⟨n, here, fun m there => Nat.le_of_not_lt fun less => lower ⟨m, less, there⟩⟩

/-- **For one row, "a fitting order is there" is enough**: if some order of the book can answer the row, then the row
has an answer (the best of them gives it). -/
theorem one_row (slot time : UInt64) (s : Orders) (a : MatcherRow) (side : a.takerBuys ≤ 1) (qty : 0 < a.qty)
    (mark : 0 < a.mark) (fits : ∃ i < 8, ∃ p, CanAnswer slot time (s i) a p) :
    ∃ q s', Answers slot time s [a] [q] s' := by
  classical
  -- the key that the best price has least: the price for a buyer, the distance from the largest price for a seller
  let key (p : Nat) : Nat := if a.takerBuys ≠ 0 then p else MAX_PRICE.toNat - p
  have some_key : ∃ v, ∃ i < 8, ∃ p, CanAnswer slot time (s i) a p ∧ key p = v := by
    obtain ⟨i, small, p, can⟩ := fits
    exact ⟨_, i, small, p, can, rfl⟩
  obtain ⟨_, ⟨j, jsmall, p, canJ, keyJ⟩, lowest⟩ := least_nat _ some_key
  obtain ⟨i, ⟨small, can⟩, first⟩ := least_nat (fun i => i < 8 ∧ CanAnswer slot time (s i) a p) ⟨j, jsmall, canJ⟩
  have most : ∀ {r p}, CanAnswer slot time r a p → p ≤ MAX_PRICE.toNat := fun h => h.2.2.2.2.2.2.2.2.2.2.1
  have bound := most can
  have word : (UInt64.ofNat p).toNat = p :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt bound MAX_PRICE.toNat_lt)
  have nonzero : ∀ x y : UInt64, x ≠ 0 → y ≠ 0 → min x y ≠ 0 := fun x y hx hy => by
    show (if x ≤ y then x else y) ≠ 0
    split <;> assumption
  have gives : mostFor (s i) a ≠ 0 := by
    obtain ⟨-, -, left, -, -, reduce, -, -, price, -, -, -, -, -⟩ := can
    have cap_ne : cap (s i) ≠ 0 := by
      unfold cap
      split
      · next twap =>
        refine nonzero _ _ ?_ left
        unfold Price at price
        dsimp only at price
        rw [twap] at price
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at price
        exact price.2.1
      · exact left
    unfold mostFor
    split
    · next only => exact nonzero _ _ cap_ne (UInt64.pos_iff_ne_zero.mp (reduce only).2)
    · exact cap_ne
  have size : min a.qty (mostFor (s i) a) ≠ 0 := nonzero _ _ (UInt64.pos_iff_ne_zero.mp qty) gives
  refine ⟨⟨UInt64.ofNat p, min a.qty (mostFor (s i) a)⟩, _, _, ⟨side, qty, mark, i, small, ?_, ?_, rfl, size, rfl⟩, rfl⟩
  · rw [word]; exact can
  intro k ksmall p' can'
  have lower : key p ≤ key p' := by
    rw [keyJ]
    exact lowest _ ⟨k, ksmall, p', can', rfl⟩
  have bound' := most can'
  rw [word]
  constructor
  · unfold Better
    simp only [key] at lower
    split <;> simp_all <;> omega
  · intro same
    subst same
    exact first k ⟨ksmall, can'⟩

end Percolator.LimitBook.Proofs
