import Percolator.LimitBook.Impl.Handlers
import Percolator.LimitBook.Proofs.QuoteProof

/-!
# The loop of the quote refines `answerQ`
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.PassedWalk LeanSVM.Verify.StepHandler Percolator
  LeanSVM.Verify.HandlerContract

/-! ## The best order as one number -/

/-- What the compiled search holds after it has found `b`. -/
def enc (takerBuys : UInt8) (b : Nat × UInt64) : UInt64 := score takerBuys b.2 (UInt64.ofNat b.1)

/-- The part of the number that says how good the price is. -/
def worth (takerBuys : UInt8) (p : UInt64) : Nat :=
  if takerBuys ≠ 0 then MAX_PRICE.toNat - p.toNat else p.toNat

theorem score_toNat (takerBuys : UInt8) (p i : UInt64) (some_ : p ≠ 0) (price : p ≤ MAX_PRICE) (slot : i.toNat < 8) :
    (score takerBuys p i).toNat = worth takerBuys p * 16 + (8 - i.toNat) + 1 := by
  have top : MAX_PRICE.toNat = 1000000000000 := rfl
  have le := UInt64.le_iff_toNat_le.mp price
  have eight : (8 : UInt64).toNat = 8 := rfl
  have sub8 : (8 - i).toNat = 8 - i.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), eight]
  have base : (if (takerBuys != 0) = true then MAX_PRICE - p else p).toNat = worth takerBuys p := by
    unfold worth
    by_cases buys : takerBuys = 0
    · simp [buys]
    · rw [ite_eq_left (bne_iff_ne.mpr buys), ite_eq_left buys, UInt64.toNat_sub_of_le _ _ price]
  have small : worth takerBuys p ≤ 1000000000000 := by
    unfold worth
    split <;> omega
  unfold score
  rw [ite_eq_right (show ¬(p == 0) = true by simpa using some_), UInt64.toNat_add, UInt64.toNat_add,
    UInt64.toNat_mul, sub8, base]
  simp only [UInt64.reduceToNat]
  omega

theorem score_zero (takerBuys : UInt8) (i : UInt64) : score takerBuys 0 i = 0 := by
  unfold score
  rfl

/-- What a search may hold after `n` slots. -/
def Kept (b : Nat × UInt64) (n : Nat) : Prop := b.2 = 0 ∨ (b.1 < n ∧ b.2 ≤ MAX_PRICE)

theorem small_slot (n : Nat) (h : n < 8) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (show n < 2 ^ 64 by omega)

/-- Keeping the bigger number is `pick`. -/
theorem bigger_pick (takerBuys : UInt8) (b : Nat × UInt64) (n : Nat) (p : UInt64) (few : n < 8)
    (kept : Kept b n) (price : p ≤ MAX_PRICE) :
    bigger (enc takerBuys b) (score takerBuys p (UInt64.ofNat n)) = enc takerBuys (pick takerBuys b n p) := by
  have nNat := small_slot n few
  unfold bigger pick enc
  by_cases none : p = 0
  · subst none
    rw [score_zero, ite_eq_right (c := (0 : UInt64) ≠ 0 ∧ _) fun c => c.1 rfl,
      ite_eq_right (UInt64.not_lt_zero)]
  have new := score_toNat takerBuys p (UInt64.ofNat n) none price (nNat.symm ▸ few)
  rw [nNat] at new
  by_cases empty : b.2 = 0
  · have old : score takerBuys b.2 (UInt64.ofNat b.1) = 0 := by rw [empty, score_zero]
    rw [old, ite_eq_left (c := p ≠ 0 ∧ _) ⟨none, .inl empty⟩, ite_eq_left]
    refine UInt64.lt_iff_toNat_lt.mpr ?_
    rw [new, UInt64.toNat_zero]
    omega
  obtain ⟨before, under⟩ := kept.resolve_left empty
  have bNat := small_slot b.1 (by omega)
  have old := score_toNat takerBuys b.2 (UInt64.ofNat b.1) empty under (by rw [bNat]; omega)
  rw [bNat] at old
  have better : BetterU takerBuys p b.2 ↔ worth takerBuys b.2 < worth takerBuys p := by
    have a := UInt64.le_iff_toNat_le.mp price
    have c := UInt64.le_iff_toNat_le.mp under
    unfold BetterU worth
    split <;> rw [UInt64.lt_iff_toNat_lt] <;> omega
  have compare : score takerBuys b.2 (UInt64.ofNat b.1) < score takerBuys p (UInt64.ofNat n) ↔
      BetterU takerBuys p b.2 := by
    rw [UInt64.lt_iff_toNat_lt, old, new, better]
    omega
  by_cases wins : BetterU takerBuys p b.2
  · rw [ite_eq_left (compare.mpr wins), ite_eq_left (c := p ≠ 0 ∧ _) ⟨none, .inr wins⟩]
  · rw [ite_eq_right (fun c => wins (compare.mp c)),
      ite_eq_right (c := p ≠ 0 ∧ _) fun c => wins (c.2.resolve_left empty)]

theorem pick_kept (takerBuys : UInt8) (b : Nat × UInt64) (n : Nat) (p : UInt64) (kept : Kept b n)
    (price : p ≤ MAX_PRICE) : Kept (pick takerBuys b n p) (n + 1) := by
  unfold pick
  split
  · exact .inr ⟨Nat.lt_succ_self n, price⟩
  · rcases kept with h | ⟨h, u⟩
    · exact .inl h
    · exact .inr ⟨Nat.lt_succ_of_lt h, u⟩

/-- The number names the slot. -/
theorem enc_slot (takerBuys : UInt8) (b : Nat × UInt64) (some_ : b.2 ≠ 0) (slot : b.1 < 8) (price : b.2 ≤ MAX_PRICE) :
    enc takerBuys b ≠ 0 ∧ 8 - ((enc takerBuys b - 1) &&& 15) = UInt64.ofNat b.1 := by
  have bNat := small_slot b.1 slot
  have value := score_toNat takerBuys b.2 (UInt64.ofNat b.1) some_ price (bNat.symm ▸ slot)
  rw [bNat] at value
  unfold enc
  refine ⟨fun c => by rw [c, UInt64.toNat_zero] at value; omega, ?_⟩
  have one : (1 : UInt64) ≤ score takerBuys b.2 (UInt64.ofNat b.1) := UInt64.le_iff_toNat_le.mpr (by
    rw [value]
    simp only [UInt64.reduceToNat]
    omega)
  have low : ((score takerBuys b.2 (UInt64.ofNat b.1) - 1) &&& 15).toNat = 8 - b.1 := by
    rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ one, value,
      show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [UInt64.reduceToNat]
    omega
  have eight : (8 : UInt64).toNat = 8 := rfl
  refine UInt64.toNat_inj.mp ?_
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [low, eight]; omega)), low, eight, bNat]
  omega

/-! ## The search -/

theorem gateQ_le {slot time : UInt64} {r : Order} {a : MatcherRow} {v : UInt64} (h : gateQ slot time r a = .ok v) :
    v ≤ MAX_PRICE := by
  by_cases zero : v = 0
  · subst zero; decide
  have can := (gateQ_iff h v.toNat).mpr ⟨rfl, zero⟩
  exact UInt64.le_iff_toNat_le.mpr can.2.2.2.2.2.2.2.2.2.2.1

theorem gateQ_priceE {slot time : UInt64} {r : Order} {a : MatcherRow} {p : UInt64}
    (h : gateQ slot time r a = .ok p) (some_ : p ≠ 0) : priceE slot r a.mark a.bandBps = .ok p := by
  unfold gateQ at h
  cases isOpen : openQ slot time r a
  · simp [isOpen] at h
    exact absurd h.symm some_
  simp only [isOpen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases priced : priceE slot r a.mark a.bandBps with
  | error e => rw [priced] at h; cases h
  | ok price =>
    rw [priced] at h
    change (if (price == 0 || decide (price > MAX_PRICE)) = true then _ else _) = _ at h
    split at h
    · exact absurd (Except.ok.inj h).symm some_
    cases wide : mulDivE a.mark a.bandBps 10000 with
    | error e => rw [wide] at h; cases h
    | ok widest =>
      rw [wide] at h
      change (if (if a.mark ≤ price then price - a.mark else a.mark - price) > widest then _ else _) = _ at h
      by_cases far : (if a.mark ≤ price then price - a.mark else a.mark - price) > widest
      · rw [ite_eq_left far] at h
        exact absurd (Except.ok.inj h).symm some_
      rw [ite_eq_right far] at h
      change (if (capQ r a == 0) = true then _ else _) = _ at h
      by_cases empty : (capQ r a == 0) = true
      · rw [ite_eq_left empty] at h
        exact absurd (Except.ok.inj h).symm some_
      rw [ite_eq_right empty] at h
      exact congrArg Except.ok (Except.ok.inj h)

theorem bestE_error (takerBuys : UInt8) (price : Nat → Except UInt64 UInt64) (n m : Nat) (e : UInt64) (le : n ≤ m)
    (h : bestE takerBuys price n = .error e) : bestE takerBuys price m = .error e := by
  induction le with
  | refl => exact h
  | step _ ih => rw [bestE, ih]; rfl

section one
variable {s : SvmState} {d item : Ptr} {book : ByteArray} {row : MatcherRow}

/-- What slot `n` of the book says to the row. -/
def says (slot time : UInt64) (book : ByteArray) (row : MatcherRow) (n : Nat) : Except UInt64 UInt64 :=
  gateQ slot time (Order.readBytesAt book (orderAt (UInt64.ofNat n))) row

theorem best_eval (m : Held s d book) (size : book.size = 896) (w : Loads s item row) (slot time : UInt64)
    (i : UInt64) (b : Nat × UInt64) (le : i.toNat ≤ 8)
    (found : bestE row.takerBuys (says slot time book row) i.toNat = .ok b) (kept : Kept b i.toNat) :
    best d item slot time row.takerBuys i (enc row.takerBuys b) s =
      match bestE row.takerBuys (says slot time book row) 8 with
      | .ok last => .ok (enc row.takerBuys last) s
      | .error e => .err e s := by
  have all : ∀ (left : Nat) (i : UInt64) (b : Nat × UInt64), i.toNat + left = 8 →
      bestE row.takerBuys (says slot time book row) i.toNat = .ok b → Kept b i.toNat →
      best d item slot time row.takerBuys i (enc row.takerBuys b) s =
        match bestE row.takerBuys (says slot time book row) 8 with
        | .ok last => .ok (enc row.takerBuys last) s
        | .error e => .err e s := by
    intro left
    induction left with
    | zero =>
      intro i b at8 found _
      have done : ¬ i < 8 := fun h => by
        have := UInt64.lt_iff_toNat_lt.mp h
        simp only [UInt64.reduceToNat] at this
        omega
      rw [Nat.add_zero] at at8
      rw [at8] at found
      rw [best, dite_eq_right done, found]
      rfl
    | succ left ih =>
      intro i b more found kept
      have below : i < 8 := UInt64.lt_iff_toNat_lt.mpr (by simp only [UInt64.reduceToNat]; omega)
      have few : i.toNat < 8 := by omega
      have next := StepLoop.next_toNat below
      have tried := gate_eval m size slot time i below w
      have here : says slot time book row i.toNat = gateQ slot time (Order.readBytesAt book (orderAt i)) row := by
        unfold says
        rw [UInt64.ofNat_toNat]
      rw [best, dite_eq_left below]
      simp only [Bind.bind, SolanaM.bind, tried]
      cases result : gateQ slot time (Order.readBytesAt book (orderAt i)) row with
      | error e =>
        have failed : bestE row.takerBuys (says slot time book row) (i.toNat + 1) = .error e := by
          rw [bestE, found, here, result]
          rfl
        rw [bestE_error _ _ _ 8 e (by omega) failed]
      | ok p =>
        have price := gateQ_le result
        have step : bestE row.takerBuys (says slot time book row) (i + 1).toNat = .ok (pick row.takerBuys b i.toNat p) := by
          rw [next, bestE, found, here, result]
          rfl
        have same := bigger_pick row.takerBuys b i.toNat p few kept price
        rw [UInt64.ofNat_toNat] at same
        dsimp only
        rw [same]
        exact ih (i + 1) _ (by omega) step (next ▸ pick_kept _ _ _ _ kept price)
  exact all (8 - i.toNat) i b (by omega) found kept

/-! ## The fill -/

theorem fillAt_eval (room : d.toNat + 896 < 2 ^ 64) (m : Held s d book) (size : book.size = 896)
    (w : Loads s item row) (slot time i quoteAt p : UInt64) (below : i < 8) (quoteIn : quoteAt.toNat + 16 ≤ 896)
    (gated : gateQ slot time (Order.readBytesAt book (orderAt i)) row = .ok p) (some_ : p ≠ 0) :
    let r := Order.readBytesAt book (orderAt i)
    let k := if r.link.toUInt64 < 8 then r.link.toUInt64 else i
    let capped := capQ r row
    let filled := filledBy slot p r (if row.qty <= capped then row.qty else capped)
      (Order.readBytesAt book (orderAt k)) (r.link.toUInt64 < 8 && r.link.toUInt64 != i)
    ∃ post, fillAt d item (d + quoteAt) slot i s = .ok () post ∧
      Stepped d book (DslLifecycle.applyWordsBytes book (filled.words (orderAt i) (orderAt k) quoteAt)) s post := by
  intro r k capped filled
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp below
  have o8 : ∀ j : UInt64, j.toNat < 80 → (orderAt i + j).toNat < book.size := fun j h => by
    rw [order_toNat i j below (by omega), size]
    omega
  have o64 : ∀ j : UInt64, j.toNat + 8 ≤ 80 → (orderAt i + j).toNat + 8 ≤ book.size := fun j h => by
    rw [order_toNat i j below (by omega), size]
    omega
  have can := (gateQ_iff gated p.toNat).mpr ⟨rfl, some_⟩
  have gives : capQ r row ≠ 0 := by
    obtain ⟨_, _, rem, _, _, reduce, _, _, price_, _, _, _, whole, slice⟩ := can
    exact (capQ_ne _ row).mpr ⟨mostFor_ne rem price_ reduce, whole, slice⟩
  have most : capped ≤ capOf r := by
    change capQ r row ≤ capOf r
    rw [capQ_value r row gives, capOf_eq]
    unfold Audit.mostFor
    split
    · change (if Audit.cap r ≤ row.makerContracts then Audit.cap r else row.makerContracts) ≤ Audit.cap r
      split
      · exact UInt64.le_refl _
      · next gt =>
        have : ¬ (Audit.cap r).toNat ≤ row.makerContracts.toNat := fun c => gt (UInt64.le_iff_toNat_le.mpr c)
        exact UInt64.le_iff_toNat_le.mpr (by omega)
    · exact UInt64.le_refl _
  have taken : (if (if row.qty <= capped then row.qty else capped) <= capOf r then
        (if row.qty <= capped then row.qty else capped) else capOf r) =
      (if row.qty <= capped then row.qty else capped) := by
    refine ite_eq_left ?_
    split
    · next le => exact UInt64.le_trans le most
    · exact most
  have done := finish room m size slot i quoteAt p (if row.qty <= capped then row.qty else capped)
    below quoteIn (r.kind == TWAP) rfl
  dsimp only at done
  rw [taken] at done
  have priced := priceAt_eval m size slot i below row row.qty
  rw [gateQ_priceE gated some_] at priced
  have capping := capFor_eval m size i below w
  have l1 := m.load8 (orderAt i) 1 (o8 1 (by decide))
  have l3 := m.load8 (orderAt i) 3 (o8 3 (by decide))
  have l8 := m.load64 (orderAt i) 8 (o64 8 (by decide))
  have l32 := m.load64 (orderAt i) 32 (o64 32 (by decide))
  obtain ⟨post, ran, stepped⟩ := done
  refine ⟨post, ?_, stepped⟩
  unfold fillAt
  refine (load_then w.mark).trans ?_
  refine (load_then w.bandBps).trans ?_
  refine (load_then priced).trans ?_
  refine (load_then capping).trans ?_
  refine (load_then w.qty).trans ?_
  refine (load_then l32).trans ?_
  refine (load_then l1).trans ?_
  refine (load_then l3).trans ?_
  refine (load_then l8).trans ?_
  exact ran

end one

/-! ## One row -/

theorem row_eq (ix : ByteArray) (j : Nat) (at_ : UInt64) (place : at_.toNat = 16 + 48 * j)
    (small : at_.toNat + 48 < 2 ^ 64) : MatcherRequest.row ix j = rowAt ix at_ := by
  have off : ∀ k : UInt64, k.toNat < 48 → (at_ + k).toNat = 16 + 48 * j + k.toNat := fun k h => by
    rw [u64_add_toNat_noWrap (by omega), place]
  unfold MatcherRequest.row rowAt
  simp only [MatcherHead.size, MatcherAt.size, off MatcherAt.takerBuys (by decide), off MatcherAt.oldPrice (by decide),
    off MatcherAt.makerSide (by decide), off MatcherAt.marketId (by decide),
    off MatcherAt.qty (by decide), off MatcherAt.mark (by decide), off MatcherAt.bandBps (by decide),
    off MatcherAt.makerContracts (by decide)]
  rfl

theorem answerRow_eval {s : SvmState} {d ix : Ptr} {book data : ByteArray} (room : d.toNat + 896 < 2 ^ 64)
    (m : Held s d book) (q : Held s ix data) (size : book.size = 896) (slot time j : UInt64) (few : j.toNat < 8)
    (inside : 16 + 48 * j.toNat + 48 ≤ data.size) :
    match answerQ slot time (MatcherRequest.row data j.toNat) (16 + 16 * j) book with
    | .ok next => ∃ post, answerRow d ix slot time j s = .ok () post ∧ Stepped d book next s post
    | .error e => answerRow d ix slot time j s = .err e s := by
  let at_ : UInt64 := 16 + 48 * j
  have atNat : at_.toNat = 16 + 48 * j.toNat := by
    simp only [at_, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
    omega
  have quoteNat : (16 + 16 * j : UInt64).toNat = 16 + 16 * j.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
    omega
  have w := loads q at_ (by omega)
  have rows := row_eq data j.toNat at_ atNat (by omega)
  have item : ix + MatcherHead.size + j * MatcherAt.size = ix + at_ := by
    simp only [at_, MatcherHead.size, MatcherAt.size, UInt64.add_assoc, UInt64.mul_comm]
  have quote : d + 16 + j * 16 = d + (16 + 16 * j) := by
    simp only [UInt64.add_assoc, UInt64.mul_comm]
  rw [rows]
  generalize rowdef : rowAt data at_ = row at w ⊢
  unfold answerQ
  have body : answerRow d ix slot time j s =
      if (row.takerBuys <= 1 && row.qty > 0 && row.mark > 0) = true then
        (do
          let found ← best d (ix + at_) slot time row.takerBuys 0 0
          SolanaM.require (found != 0) noMatchingOrder
          let i := 8 - ((found - 1) &&& 15)
          SolanaM.require (i < 8) Percolator.PErr.invalidParams
          fillAt d (ix + at_) (d + (16 + 16 * j)) slot i : SolanaM Unit) s
      else .err PErr.invalidParams s := by
    unfold answerRow
    simp only [item, quote, Bind.bind, SolanaM.bind, w.takerBuys, w.qty, w.mark, SolanaM.require]
    generalize (row.takerBuys <= 1 && row.qty > 0 && row.mark > 0 : Bool) = accept
    cases accept <;> rfl
  rw [body]
  cases accept : (row.takerBuys <= 1 && row.qty > 0 && row.mark > 0 : Bool)
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have searched := best_eval (d := d) (item := ix + at_) (row := row) m size w slot time 0 (0, 0) (by decide) rfl
    (.inl rfl)
  have start : enc row.takerBuys (0, 0) = 0 := score_zero _ _
  rw [start] at searched
  rw [show (fun n => gateQ slot time (Order.readBytesAt book (orderAt (UInt64.ofNat n))) row) =
      says slot time book row from rfl]
  simp only [Bind.bind]
  cases found : bestE row.takerBuys (says slot time book row) 8 with
  | error e =>
    rw [found] at searched
    dsimp only [Except.bind]
    simp only [SolanaM.bind, searched]
  | ok b =>
    rw [found] at searched
    dsimp only [Except.bind]
    obtain ⟨_, which⟩ := bestE_isBest _ _ _ _ found
    by_cases none : b.2 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr none)]
      have zero : enc row.takerBuys b = 0 := by rw [enc, none, score_zero]
      simp only [SolanaM.bind, searched, zero]
      rfl
    rw [ite_eq_right (fun c => none (beq_iff_eq.mp c))]
    obtain ⟨_, i8, gate, _⟩ := which.resolve_left fun c => none c.1
    have gated : gateQ slot time (Order.readBytesAt book (orderAt (UInt64.ofNat b.1))) row = .ok b.2 := gate
    obtain ⟨nonzero, slot'⟩ := enc_slot row.takerBuys b none i8 (gateQ_le gated)
    have below : UInt64.ofNat b.1 < 8 := UInt64.lt_iff_toNat_lt.mpr (by
      rw [small_slot b.1 i8]; exact i8)
    obtain ⟨post, ran, stepped⟩ := fillAt_eval (item := ix + at_) room m size w slot time (UInt64.ofNat b.1)
      (16 + 16 * j) b.2 below (by omega) gated none
    refine ⟨post, ?_, stepped⟩
    refine (load_then searched).trans ?_
    have yes : (enc row.takerBuys b != 0) = true := bne_iff_ne.mpr nonzero
    simp only [SolanaM.bind, SolanaM.require, yes, ↓reduceIte, SolanaM.pure, slot',
      decide_eq_true below, ran]

theorem quote_refines {n : Nat} {α : Type} (book : Fin n) (slot time count : α → UInt64) :
    (quoteLoop book slot time count).Refines := by
  intro a x p j valid below table s ready
  obtain ⟨sized, few, rows⟩ := valid
  have size : table.size = 896 := by
    have whole : table.size < 2 ^ 64 := by have := ready.room; omega
    have low := congrArg UInt64.toNat sized
    rw [← show table.size = (x.acct book).data.size from ready.size, UInt64.toNat_ofNat', Nat.mod_eq_of_lt whole] at low
    exact low
  have jc : j.toNat < (count a).toNat := UInt64.lt_iff_toNat_lt.mp below
  have j8 : j.toNat < 8 := by omega
  have m : Held s (AccountView.dataPtr (p.slot book)) table := ⟨ready.holds, Nat.le_of_lt ready.room⟩
  have q : Held s p.ix.ptr x.ix := ⟨ready.ix, ready.ixRoom⟩
  have room : (AccountView.dataPtr (p.slot book)).toNat + 896 < 2 ^ 64 := size ▸ ready.room
  have done := answerRow_eval (d := AccountView.dataPtr (p.slot book)) (ix := p.ix.ptr) room m q size
    (slot a) (time a) j j8 (by omega)
  change StepLoop.Runs _ (answerRow (AccountView.dataPtr (p.slot book)) p.ix.ptr (slot a) (time a) j) s
    ((answerQ (slot a) (time a) (MatcherRequest.row x.ix j.toNat) (16 + 16 * UInt64.ofNat j.toNat) table).map _)
  rw [UInt64.ofNat_toNat]
  unfold StepLoop.Runs
  cases result : answerQ (slot a) (time a) (MatcherRequest.row x.ix j.toNat) (16 + 16 * j) table with
  | error e =>
    rw [result] at done
    exact ⟨s, done⟩
  | ok next =>
    rw [result] at done
    exact done

end Percolator.LimitBook
