import Percolator.LimitBook.Proofs.QuoteBest
import Percolator.LimitBook.Proofs.FillAnswers

/-!
# The answer of the model is the promise's `Answer`
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator
open Percolator.LimitBook.Audit

theorem side_iff (x y : UInt8) : ((x != 0) != (y != 0)) = true ↔ (x ≠ 0) ≠ (y ≠ 0) := by
  have hx : (x ≠ 0) = ((x != 0) = true) := propext bne_iff_ne.symm
  have hy : (y ≠ 0) = ((y != 0) = true) := propext bne_iff_ne.symm
  rw [hx, hy]
  cases (x != 0) <;> cases (y != 0) <;> decide

theorem openQ_iff (slot time : UInt64) (r : Order) (a : MatcherRow) : openQ slot time r a = true ↔
    r.active ≠ 0 ∧ r.market = a.marketId ∧ r.remaining ≠ 0 ∧ NotExpired slot time r ∧
    (r.buys ≠ 0) ≠ (a.takerBuys ≠ 0) ∧
    (r.flags &&& REDUCE_ONLY ≠ 0 → a.makerSide = (if r.buys ≠ 0 then SIDE_SHORT else SIDE_LONG)) ∧
    a.oldPrice = 0 ∧
    (r.flags &&& POST_ONLY ≠ 0 → r.limit ≠ 0 ∧ (if r.buys ≠ 0 then r.limit ≤ a.mark else a.mark ≤ r.limit)) := by
  have only : ∀ (flag : UInt8) (b : Bool) (P : Prop), (b = true ↔ P) →
      (((flag == 0) || b) = true ↔ (flag ≠ 0 → P)) := by
    intro flag b P h
    rw [Bool.or_eq_true, beq_iff_eq, h]
    exact ⟨fun c n => c.resolve_left n, fun c => by
      by_cases z : flag = 0
      · exact .inl z
      · exact .inr (c z)⟩
  have held : (a.makerSide == (if r.buys != 0 then SIDE_SHORT else SIDE_LONG)) = true ↔
      a.makerSide = (if r.buys ≠ 0 then SIDE_SHORT else SIDE_LONG) := by
    by_cases buys : r.buys = 0 <;> simp [buys]
  have post : (r.limit != 0 && (if (r.buys != 0) = true then decide (r.limit ≤ a.mark)
        else decide (a.mark ≤ r.limit))) = true ↔
      r.limit ≠ 0 ∧ (if r.buys ≠ 0 then r.limit ≤ a.mark else a.mark ≤ r.limit) := by
    rw [Bool.and_eq_true, bne_iff_ne]
    refine and_congr Iff.rfl ?_
    by_cases buys : r.buys = 0 <;> simp [buys, bne_iff_ne]
  have top : (time >>> 63 == 0) = true ↔ time.toNat < 2 ^ 63 := by
    have := time.toNat_lt
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight,
      show (63 : UInt64).toNat % 64 = 63 by decide, Nat.shiftRight_eq_div_pow, UInt64.toNat_zero]
    omega
  have exp : (r.expiry == 0 ||
      (if (r.flags &&& EXPIRY_UNIX) != 0 then (time >>> 63) == 0 && time <= r.expiry else slot <= r.expiry)) = true ↔
      NotExpired slot time r := by
    unfold NotExpired
    rw [Bool.or_eq_true, beq_iff_eq]
    refine or_congr Iff.rfl ?_
    by_cases u : r.flags &&& EXPIRY_UNIX = 0
    · simp [u, decide_eq_true_eq]
    · rw [ite_eq_left (bne_iff_ne.mpr u), ite_eq_left u, Bool.and_eq_true, top, decide_eq_true_eq]
  unfold openQ
  simp only [Bool.and_eq_true, side_iff, exp, only _ _ _ held, only _ _ _ post, and_assoc]
  simp only [bne_iff_ne, beq_iff_eq]

/-- What `capQ` caps the order's amount to. -/
theorem capped_eq (r : Order) (a : MatcherRow) :
    (if (r.flags &&& REDUCE_ONLY) != 0 then (if capOf r <= a.makerContracts then capOf r else a.makerContracts)
      else capOf r) = mostFor r a := by
  unfold mostFor
  rw [capOf_eq]
  by_cases reduce : r.flags &&& REDUCE_ONLY = 0
  · simp [reduce]
  · rw [ite_eq_left (bne_iff_ne.mpr reduce), ite_eq_left reduce]
    rfl

/-- `capQ` is 0 exactly when the order gives nothing, else it is `capFor`. -/
theorem capQ_ne (r : Order) (a : MatcherRow) : capQ r a ≠ 0 ↔
    mostFor r a ≠ 0 ∧ (r.flags &&& ALL_OR_NOTHING ≠ 0 → cap r ≤ a.qty ∧ mostFor r a = cap r) ∧
      (r.kind = TWAP → mostFor r a ≤ a.qty) := by
  unfold capQ
  dsimp only
  rw [capped_eq, capOf_eq]
  have whole : ((r.flags &&& ALL_OR_NOTHING) != 0 && !(cap r <= a.qty && mostFor r a == cap r)) = true ↔
      ¬(r.flags &&& ALL_OR_NOTHING ≠ 0 → cap r ≤ a.qty ∧ mostFor r a = cap r) := by
    rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, Classical.not_imp]
  have slice : (r.kind == TWAP && a.qty < mostFor r a) = true ↔
      ¬(r.kind = TWAP → mostFor r a ≤ a.qty) := by
    rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Classical.not_imp]
    refine and_congr Iff.rfl ?_
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    omega
  split
  · next c => exact iff_of_false (fun h => h rfl) fun h => whole.mp c h.2.1
  · next c =>
    split
    · next d => exact iff_of_false (fun h => h rfl) fun h => slice.mp d h.2.2
    · next d =>
      exact ⟨fun h => ⟨h, Classical.not_not.mp (mt whole.mpr c), Classical.not_not.mp (mt slice.mpr d)⟩,
        fun h => h.1⟩

theorem capQ_value (r : Order) (a : MatcherRow) (some_ : capQ r a ≠ 0) : capQ r a = mostFor r a := by
  unfold capQ at some_ ⊢
  dsimp only at some_ ⊢
  rw [capped_eq] at some_ ⊢
  split at some_
  · exact absurd rfl some_
  split at some_
  · exact absurd rfl some_
  next c d => rw [ite_eq_right c, ite_eq_right d]

/-- An order whose price is ready gives at least 1, unless "only reduce" finds no position. -/
theorem mostFor_ne {now : UInt64} {r : Order} {a : MatcherRow} {p : Nat} (left : r.remaining ≠ 0)
    (price : Audit.Price now r a.mark a.bandBps p)
    (reduce : r.flags &&& REDUCE_ONLY ≠ 0 → Closes r a) : mostFor r a ≠ 0 := by
  have nonzero : cap r ≠ 0 := by
    unfold cap
    split
    · next twap =>
      have trigger : r.trigger ≠ 0 := by
        unfold Audit.Price at price
        have no1 : r.kind ≠ LIMIT := by rw [twap]; decide
        have no2 : ¬(r.kind = STOP ∨ r.kind = TAKE) := by rw [twap]; decide
        have no3 : r.kind ≠ TRAILING := by rw [twap]; decide
        simp only [ite_eq_right no1, ite_eq_right no2, ite_eq_right no3] at price
        exact price.2.1
      change (if r.trigger ≤ r.remaining then r.trigger else r.remaining) ≠ 0
      split
      · exact trigger
      · exact left
    · exact left
  unfold mostFor
  split
  · next flagged =>
    have held := (reduce flagged).2
    change (if cap r ≤ a.makerContracts then cap r else a.makerContracts) ≠ 0
    split
    · exact nonzero
    · intro c
      rw [c] at held
      exact UInt64.lt_irrefl _ held
  · exact nonzero

/-- The check of the model is the promise's `CanAnswer`. -/
theorem gateQ_iff {slot time : UInt64} {r : Order} {a : MatcherRow} {v : UInt64} (h : gateQ slot time r a = .ok v)
    (p : Nat) : CanAnswer slot time r a p ↔ v.toNat = p ∧ v ≠ 0 := by
  have opened := openQ_iff slot time r a
  have zero : ∀ x : UInt64, (x = 0) = (x.toNat = 0) := fun x => propext UInt64.toNat_inj.symm
  unfold gateQ at h
  cases isOpen : openQ slot time r a
  · simp only [isOpen, Bool.not_false, ↓reduceIte, Except.ok.injEq] at h
    subst h
    refine iff_of_false (fun c => ?_) (fun c => c.2 rfl)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, _⟩ := c
    rw [opened.mpr ⟨c1, c2, c3, c4, c5, fun f => (c6 f).1, c7, c8⟩] at isOpen
    cases isOpen
  simp only [isOpen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := opened.mp isOpen
  cases priced : priceE slot r a.mark a.bandBps with
  | error e => rw [priced] at h; cases h
  | ok price =>
  rw [priced] at h
  change (if (price == 0 || decide (price > MAX_PRICE)) = true then _ else _) = _ at h
  have inRange : ∀ p, 0 < p → p ≤ MAX_PRICE.toNat → Audit.Price slot r a.mark a.bandBps p → price.toNat = p :=
    fun p a b c => (price_iff priced p a b).mp c
  have out_ : (price == 0 || decide (price > MAX_PRICE)) = true → ¬CanAnswer slot time r a p := by
    intro out c
    have pos : 0 < p := c.2.2.2.2.2.2.2.2.2.1
    have most : p ≤ MAX_PRICE.toNat := c.2.2.2.2.2.2.2.2.2.2.1
    have same := inRange p pos most c.2.2.2.2.2.2.2.2.1
    rcases Bool.or_eq_true_iff.mp out with z | big
    · rw [beq_iff_eq.mp z, UInt64.toNat_zero] at same
      omega
    · have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true big)
      omega
  by_cases out : (price == 0 || decide (price > MAX_PRICE)) = true
  · rw [ite_eq_left out] at h
    injection h with h
    subst h
    exact iff_of_false (out_ out) (fun c => c.2 rfl)
  rw [ite_eq_right out] at h
  rw [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at out
  have positive : 0 < price.toNat := by
    have := out.1
    rw [ne_eq, zero] at this
    omega
  have bounded : price.toNat ≤ MAX_PRICE.toNat := by
    have : ¬ MAX_PRICE.toNat < price.toNat := fun c => out.2 (UInt64.lt_iff_toNat_lt.mpr c)
    omega
  have meets : Audit.Price slot r a.mark a.bandBps price.toNat := (price_iff priced _ positive bounded).mpr rfl
  have away : (if a.mark ≤ price then price - a.mark else a.mark - price).toNat =
      (price.toNat - a.mark.toNat) + (a.mark.toNat - price.toNat) := by
    split
    · next le =>
      have := UInt64.le_iff_toNat_le.mp le
      rw [UInt64.toNat_sub_of_le _ _ le]
      omega
    · next gt =>
      have : ¬ a.mark.toNat ≤ price.toNat := fun c => gt (UInt64.le_iff_toNat_le.mpr c)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega
  cases wide : mulDivE a.mark a.bandBps 10000 with
  | error e => rw [wide] at h; cases h
  | ok widest =>
  rw [wide] at h
  have widestNat := mulDivE_ok wide
  change (if (if a.mark ≤ price then price - a.mark else a.mark - price) > widest then _ else _) = _ at h
  by_cases far : (if a.mark ≤ price then price - a.mark else a.mark - price) > widest
  · rw [ite_eq_left far] at h
    injection h with h
    subst h
    refine iff_of_false (fun c => ?_) (fun c => c.2 rfl)
    have same := inRange p c.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.1
    have within := c.2.2.2.2.2.2.2.2.2.2.2.1
    have := UInt64.lt_iff_toNat_lt.mp far
    omega
  rw [ite_eq_right far] at h
  have within : (price.toNat - a.mark.toNat) + (a.mark.toNat - price.toNat) ≤ bps a.mark a.bandBps := by
    have : ¬ widest.toNat < (if a.mark ≤ price then price - a.mark else a.mark - price).toNat :=
      fun c => far (UInt64.lt_iff_toNat_lt.mpr c)
    omega
  change (if (capQ r a == 0) = true then _ else _) = _ at h
  by_cases none : capQ r a = 0
  · rw [ite_eq_left (beq_iff_eq.mpr none)] at h
    injection h with h
    subst h
    refine iff_of_false (fun c => ?_) (fun c => c.2 rfl)
    obtain ⟨_, _, rem, _, _, reduce, _, _, price_, _, _, _, whole, slice⟩ := c
    exact (capQ_ne r a).mpr ⟨mostFor_ne rem price_ reduce, whole, slice⟩ none
  rw [ite_eq_right (fun c => none (beq_iff_eq.mp c))] at h
  injection h with h
  subst h
  obtain ⟨given, whole, slice⟩ := (capQ_ne r a).mp none
  have closes : r.flags &&& REDUCE_ONLY ≠ 0 → Closes r a := by
    intro flagged
    refine ⟨c6 flagged, ?_⟩
    unfold mostFor at given
    rw [ite_eq_left flagged] at given
    change (if cap r ≤ a.makerContracts then cap r else a.makerContracts) ≠ 0 at given
    refine UInt64.lt_iff_toNat_lt.mpr ?_
    rw [UInt64.toNat_zero]
    refine Nat.pos_of_ne_zero fun c => given ?_
    split
    · next le =>
      have := UInt64.le_iff_toNat_le.mp le
      exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega)
    · exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact c)
  constructor
  · intro c
    have same := inRange p c.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.1
    refine ⟨same, ?_⟩
    rw [ne_eq, zero]
    omega
  · rintro ⟨rfl, _⟩
    exact ⟨c1, c2, c3, c4, c5, closes, c7, c8, meets, positive, bounded, within, whole, slice⟩

/-- One row. `s` is the orders as the promise has them so far. -/
theorem answer_quote (slot time : UInt64) (a : MatcherRow) (book new : ByteArray) (j : Nat) (small : j < 8)
    (size : book.size = 896) (s : Orders) (agree : ∀ n < 8, (view book).order n = s n)
    (ran : answerQ slot time a (16 + 16 * UInt64.ofNat j) book = .ok new) :
    ∃ q s', Answer slot time s a q s' ∧ new.size = 896 ∧ (∀ n < 8, (view new).order n = s' n) ∧
      (∀ n < 8, (view new).quote n = if n = j then q else (view book).quote n) ∧
      byteArrayReadU32 new 0 = byteArrayReadU32 book 0 ∧ (view new).head = (view book).head := by
  unfold answerQ at ran
  cases good : (a.takerBuys <= 1 && a.qty > 0 && a.mark > 0)
  · simp only [good, Bool.not_false, ↓reduceIte] at ran
    cases ran
  simp only [good, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
  have formed : a.takerBuys ≤ 1 ∧ 0 < a.qty ∧ 0 < a.mark := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] at good
    exact ⟨good.1.1, good.1.2, good.2⟩
  have asked := formed.2.1
  -- the eight orders, as the promise has them
  have at_ : ∀ n < 8, Order.readBytesAt book (orderAt (UInt64.ofNat n)) = s n := fun n hn => agree n hn
  cases found : bestE a.takerBuys (fun n => gateQ slot time (Order.readBytesAt book (orderAt (UInt64.ofNat n))) a) 8 with
  | error e => rw [found] at ran; cases ran
  | ok best =>
  obtain ⟨all, which⟩ := bestE_isBest _ _ _ _ found
  rw [found] at ran
  change (if (best.2 == 0) = true then _ else _) = _ at ran
  by_cases none : best.2 = 0
  · rw [ite_eq_left (beq_iff_eq.mpr none)] at ran; cases ran
  rw [ite_eq_right (fun c => none (beq_iff_eq.mp c))] at ran
  obtain ⟨_, i8, gate, least⟩ := which.resolve_left fun c => none c.1
  replace ran := Except.ok.inj ran
  have iNat : (UInt64.ofNat best.1).toNat = best.1 :=
    UInt64.toNat_ofNat_of_lt' (show best.1 < 2 ^ 64 by omega)
  have jNat : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (show j < 2 ^ 64 by omega)
  obtain ⟨i, idef⟩ : ∃ i, UInt64.ofNat best.1 = i := ⟨_, rfl⟩
  simp only [idef] at ran iNat
  rw [← iNat] at i8 gate least
  have gate : gateQ slot time (Order.readBytesAt book (orderAt i)) a = .ok best.2 := by
    change gateQ slot time (Order.readBytesAt book (orderAt (UInt64.ofNat i.toNat))) a = .ok best.2 at gate
    rw [UInt64.ofNat_toNat] at gate
    exact gate
  have i_lt : i < 8 := UInt64.lt_iff_toNat_lt.mpr i8
  have j_lt : UInt64.ofNat j < 8 := UInt64.lt_iff_toNat_lt.mpr (by rw [jNat]; exact small)
  have r_ : Order.readBytesAt book (orderAt i) = s i.toNat := by
    refine Eq.trans ?_ (agree _ i8)
    change _ = Order.readBytesAt book (orderAt (UInt64.ofNat _))
    rw [UInt64.ofNat_toNat]
  rw [r_] at ran gate
  generalize kdef : (if (s i.toNat).link.toUInt64 < 8 then (s i.toNat).link.toUInt64 else i) = k at ran
  have k_lt : k < 8 := by
    rw [← kdef]
    split
    · assumption
    · exact i_lt
  have kNat : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp k_lt
  have t_ : Order.readBytesAt book (orderAt k) = s k.toNat := by
    refine Eq.trans ?_ (agree _ kNat)
    change _ = Order.readBytesAt book (orderAt (UInt64.ofNat _))
    rw [UInt64.ofNat_toNat]
  rw [t_] at ran
  have eligible : CanAnswer slot time (s i.toNat) a best.2.toNat := (gateQ_iff gate _).mpr ⟨rfl, none⟩
  have gives : capQ (s i.toNat) a ≠ 0 := by
    obtain ⟨_, _, rem, _, _, reduce, _, _, price_, _, _, _, whole, slice⟩ := eligible
    exact (capQ_ne _ a).mpr ⟨mostFor_ne rem price_ reduce, whole, slice⟩
  have capValue := capQ_value _ a gives
  generalize odef : (if a.qty <= capQ (s i.toNat) a then a.qty else capQ (s i.toNat) a) = o at ran
  have apart : (decide ((s i.toNat).link.toUInt64 < 8) && (s i.toNat).link.toUInt64 != i) = true → k ≠ i := by
    intro c
    rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at c
    rw [← kdef, ite_eq_left c.1]
    exact c.2
  have view_ := filled_view book size i k (UInt64.ofNat j) i_lt k_lt j_lt slot best.2 o
    (decide ((s i.toNat).link.toUInt64 < 8) && (s i.toNat).link.toUInt64 != i) apart
  rw [r_, t_] at view_
  dsimp only at view_
  rw [ran] at view_
  obtain ⟨marker, head, quotes, orders⟩ := view_
  have same := filled_eq s i k i_lt slot best.2 o kdef.symm
  dsimp only at same
  generalize fdef : filledBy slot best.2 (s i.toNat) o (s k.toNat)
    ((s i.toNat).link.toUInt64 < 8 && (s i.toNat).link.toUInt64 != i) = f at ran quotes orders same
  have price_ : f.price = best.2 := by rw [← fdef]; rfl
  -- what the order gives is at most what it has
  have within : mostFor (s i.toNat) a ≤ cap (s i.toNat) := by
    unfold mostFor
    split
    · change (if cap (s i.toNat) ≤ a.makerContracts then cap (s i.toNat) else a.makerContracts) ≤ _
      split
      · exact UInt64.le_refl _
      · next gt =>
        have : ¬ (cap (s i.toNat)).toNat ≤ a.makerContracts.toNat := fun c => gt (UInt64.le_iff_toNat_le.mpr c)
        exact UInt64.le_iff_toNat_le.mpr (by omega)
    · exact UInt64.le_refl _
  have qty_ : f.qty = min a.qty (mostFor (s i.toNat) a) := by
    have o_ : o = min a.qty (mostFor (s i.toNat) a) := by
      rw [← odef, ← capValue]
      rfl
    have fq : f.qty = if o ≤ capOf (s i.toNat) then o else capOf (s i.toNat) := by rw [← fdef]; rfl
    have small_ : o ≤ capOf (s i.toNat) := by
      rw [o_, capOf_eq]
      refine UInt64.le_trans ?_ within
      change (if a.qty ≤ mostFor (s i.toNat) a then a.qty else mostFor (s i.toNat) a) ≤ _
      split
      · assumption
      · exact UInt64.le_refl _
    rw [fq, ite_eq_left small_, o_]
  have qtyNonzero : f.qty ≠ 0 := by
    rw [qty_]
    change (if a.qty ≤ mostFor (s i.toNat) a then a.qty else mostFor (s i.toNat) a) ≠ 0
    split
    · intro c
      rw [c] at asked
      exact UInt64.lt_irrefl _ asked
    · rw [← capValue]
      exact gives
  have newSize : new.size = 896 := by rw [← ran, DslLifecycle.applyWordsBytes_size, size]
  refine ⟨{ price := f.price, qty := f.qty }, filled slot s i.toNat f.qty, ?_, newSize, fun n hn => ?_,
    fun n hn => ?_, marker, head⟩
  · refine ⟨formed.1, formed.2.1, formed.2.2, i.toNat, i8, price_.symm ▸ eligible, fun m hm p c => ?_, qty_,
      qtyNonzero, rfl⟩
    obtain ⟨w, gate'⟩ := all m hm
    have asked_ : gateQ slot time (s m) a = .ok w := by
      rw [← at_ m hm]
      exact gate'
    obtain ⟨value, nonzero⟩ := (gateQ_iff asked_ p).mp c
    have beaten := least m hm w gate' nonzero
    have priceNat : (f.price).toNat = best.2.toNat := by rw [price_]
    change ¬Better a.takerBuys p f.price.toNat ∧ (p = f.price.toNat → i.toNat ≤ m)
    rw [priceNat, ← value]
    refine ⟨fun better => beaten.1 ?_, fun eq => beaten.2 (UInt64.toNat_inj.mp eq)⟩
    unfold Better at better
    unfold BetterU
    split at better <;> rename_i side
    · rw [ite_eq_left side]; exact UInt64.lt_iff_toNat_lt.mpr better
    · rw [ite_eq_right side]; exact UInt64.lt_iff_toNat_lt.mpr better
  · have at_ := orders n hn
    change Order.readBytesAt new (256 + 80 * UInt64.ofNat n) = _
    rw [at_, ← same n]
    split
    · rfl
    split
    · rfl
    exact agree n hn
  · have at_ := quotes n hn
    rw [jNat] at at_
    exact at_

/-- The rows of one request, one after the other. -/
theorem answers_from (slot time : UInt64) (ix : ByteArray) : ∀ (count start : Nat) (book new : ByteArray),
    start + count ≤ 8 → book.size = 896 → ∀ s : Orders, (∀ n < 8, (view book).order n = s n) →
    (List.range' start count).foldlM
      (fun t j => answerQ slot time (MatcherRequest.row ix j) (16 + 16 * UInt64.ofNat j) t) book = .ok new →
    ∃ quotes s', Answers slot time s ((List.range' start count).map (MatcherRequest.row ix)) quotes s' ∧
      (∀ n < 8, (view new).order n = s' n) ∧
      (∀ j < count, quotes[j]? = some ((view new).quote (start + j))) ∧
      (∀ j < 8, j < start ∨ start + count ≤ j → (view new).quote j = (view book).quote j) ∧
      byteArrayReadU32 new 0 = byteArrayReadU32 book 0 ∧ (view new).head = (view book).head ∧ new.size = 896 := by
  intro count
  induction count with
  | zero =>
    intro start book new _ size s agree ran
    injection ran with ran
    subst ran
    exact ⟨[], s, rfl, agree, fun j h => absurd h (by omega), fun _ _ _ => rfl, rfl, rfl, size⟩
  | succ count ih =>
    intro start book new inside size s agree ran
    rw [List.range'_succ, List.foldlM_cons] at ran
    cases one : answerQ slot time (MatcherRequest.row ix start) (16 + 16 * UInt64.ofNat start) book with
    | error e => rw [one] at ran; cases ran
    | ok mid =>
    rw [one] at ran
    obtain ⟨a, s1, first, midSize, orders, quotes, marker, head⟩ :=
      answer_quote slot time _ book mid start (by omega) size s agree one
    obtain ⟨rest, s', more, orders', quotes', kept, marker', head', size'⟩ :=
      ih (start + 1) mid new (by omega) midSize s1 orders ran
    refine ⟨a :: rest, s', ?_, orders', fun j hj => ?_, fun j hj away => ?_, marker'.trans marker,
      head'.trans head, size'⟩
    · rw [List.range'_succ, List.map_cons]
      exact ⟨s1, first, more⟩
    · cases j with
      | zero =>
        have here := kept start (by omega) (.inl (by omega))
        rw [quotes start (by omega), ite_eq_left rfl] at here
        rw [Nat.add_zero, here]
        rfl
      | succ j =>
        rw [List.getElem?_cons_succ, quotes' j (by omega), show start + 1 + j = start + (j + 1) by omega]
    · rw [kept j hj (by omega), quotes j hj, ite_eq_right (by omega)]

end Percolator.LimitBook
