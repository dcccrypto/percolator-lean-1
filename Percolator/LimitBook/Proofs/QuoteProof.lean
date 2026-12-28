import Percolator.LimitBook.Proofs.FillProof
import Percolator.LimitBook.QuoteStep
import Percolator.LimitBook.Proofs.QuoteSound

/-!
# The compiled quote does what `answerQ` says
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.PassedWalk LeanSVM.Verify.StepHandler Percolator
  LeanSVM.Verify.HandlerContract

/-- The row whose bytes start at `at_`. -/
def rowAt (ix : ByteArray) (at_ : UInt64) : MatcherRow :=
  ⟨byteArrayRead ix (at_ + MatcherAt.takerBuys).toNat, byteArrayRead ix (at_ + MatcherAt.oldPrice).toNat,
    byteArrayRead ix (at_ + MatcherAt.makerSide).toNat,
    byteArrayReadU64 ix (at_ + MatcherAt.marketId).toNat, byteArrayReadU64 ix (at_ + MatcherAt.qty).toNat,
    byteArrayReadU64 ix (at_ + MatcherAt.mark).toNat, byteArrayReadU64 ix (at_ + MatcherAt.bandBps).toNat,
    byteArrayReadU64 ix (at_ + MatcherAt.makerContracts).toNat⟩

/-- A row is loaded field by field. -/
structure Loads (s : SvmState) (item : Ptr) (row : MatcherRow) : Prop where
  takerBuys : loadU8 item MatcherAt.takerBuys s = .ok row.takerBuys s
  oldPrice : loadU8 item MatcherAt.oldPrice s = .ok row.oldPrice s
  makerSide : loadU8 item MatcherAt.makerSide s = .ok row.makerSide s
  marketId : loadU64 item MatcherAt.marketId s = .ok row.marketId s
  qty : loadU64 item MatcherAt.qty s = .ok row.qty s
  mark : loadU64 item MatcherAt.mark s = .ok row.mark s
  bandBps : loadU64 item MatcherAt.bandBps s = .ok row.bandBps s
  makerContracts : loadU64 item MatcherAt.makerContracts s = .ok row.makerContracts s

theorem loads {s : SvmState} {ix : Ptr} {data : ByteArray} (q : Held s ix data) (at_ : UInt64)
    (inside : at_.toNat + 48 ≤ data.size) : Loads s (ix + at_) (rowAt data at_) := by
  have room := q.room
  have word : ∀ k : UInt64, k.toNat + 8 ≤ 48 → (at_ + k).toNat + 8 ≤ data.size := fun k h => by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have byte : ∀ k : UInt64, k.toNat < 48 → (at_ + k).toNat < data.size := fun k h => by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  exact ⟨q.load8 _ _ (byte _ (by decide)), q.load8 _ _ (byte _ (by decide)),
    q.load8 _ _ (byte _ (by decide)), q.load64 _ _ (word _ (by decide)), q.load64 _ _ (word _ (by decide)),
    q.load64 _ _ (word _ (by decide)), q.load64 _ _ (word _ (by decide)), q.load64 _ _ (word _ (by decide))⟩

section one
variable {s : SvmState} {d item : Ptr} {book : ByteArray} {row : MatcherRow}

theorem priceAt_eval (m : Held s d book) (size : book.size = 896) (now i : UInt64) (below : i < 8)
    (row : MatcherRow) (_qty : UInt64) :
    priceAt (d + orderAt i) row.mark row.bandBps now s =
      match priceE now (Order.readBytesAt book (orderAt i)) row.mark row.bandBps with
      | .ok v => .ok v s
      | .error e => .err e s := by
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp below
  have o8 : ∀ k : UInt64, k.toNat < 80 → (orderAt i + k).toNat < book.size := fun k h => by
    rw [order_toNat i k below (by omega), size]
    omega
  have o64 : ∀ k : UInt64, k.toNat + 8 ≤ 80 → (orderAt i + k).toNat + 8 ≤ book.size := fun k h => by
    rw [order_toNat i k below (by omega), size]
    omega
  unfold priceAt
  simp only [Bind.bind, SolanaM.bind, Pure.pure, m.load8 (orderAt i) 1 (o8 1 (by decide)),
    m.load8 (orderAt i) 2 (o8 2 (by decide)), m.load8 (orderAt i) 3 (o8 3 (by decide)),
    m.load64 (orderAt i) 16 (o64 16 (by decide)), m.load64 (orderAt i) 24 (o64 24 (by decide)),
    m.load64 (orderAt i) 48 (o64 48 (by decide))]
  unfold priceE Order.readBytesAt
  dsimp only
  generalize byteArrayRead book (orderAt i + 1).toNat = kind
  generalize (byteArrayRead book (orderAt i + 2).toNat != 0) = buys
  generalize byteArrayReadU64 book (orderAt i + 16).toNat = limit
  generalize row.mark = mark
  generalize row.bandBps = band
  generalize byteArrayReadU64 book (orderAt i + 24).toNat = trigger
  generalize byteArrayReadU64 book (orderAt i + 48).toNat = param
  by_cases limitKind : (kind == LIMIT) = true
  · simp only [limitKind, ↓reduceIte]
    by_cases none : (limit == 0) = true
    · simp only [none, ↓reduceIte]
      rfl
    · simp only [none, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, m.load8 (orderAt i) 3 (o8 3 (by decide))]
      split
      all_goals
        cases buys
        all_goals rfl
  simp only [limitKind, Bool.false_eq_true, ↓reduceIte]
  by_cases stopKind : (kind == STOP || kind == TAKE) = true
  · simp only [stopKind, ↓reduceIte]
    generalize (byteArrayRead book (orderAt i + 3).toNat &&& FIRED != 0) = fired
    generalize ((kind == STOP) != buys) = under
    generalize (!(fired || decide (if under = true then mark ≤ trigger else trigger ≤ mark))) = waiting
    cases waiting
    · simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.bind, mulDiv_eval, Bind.bind, Except.bind]
      cases mulDivE mark band 10000 with
      | error e => rfl
      | ok widest =>
        dsimp only
        cases mulDivE mark param 10000 with
        | error e => rfl
        | ok asked => rfl
    · rfl
  simp only [stopKind, Bool.false_eq_true, ↓reduceIte]
  by_cases trailKind : (kind == TRAILING) = true
  · simp only [trailKind, ↓reduceIte]
    split
    · rfl
    · simp only [SolanaM.bind, ceil_eval, Bind.bind, Except.bind]
      cases stepE trigger param with
      | error e => rfl
      | ok step =>
        dsimp only
        generalize (byteArrayRead book (orderAt i + 3).toNat &&& FIRED != 0) = fired
        cases buys
        · simp only [Bool.false_eq_true, ↓reduceIte]
          generalize (decide (step < trigger) && decide (mark ≤ trigger - step)) = met
          cases fired
          all_goals cases met
          all_goals rfl
        · simp only [↓reduceIte]
          generalize (decide (trigger ≤ mark) && decide (step ≤ mark - trigger)) = met
          cases fired
          all_goals cases met
          all_goals rfl
  simp only [trailKind, Bool.false_eq_true, ↓reduceIte]
  by_cases twapKind : (kind == TWAP) = true
  · simp only [twapKind, ↓reduceIte]
    by_cases none : (trigger == 0) = true
    · simp only [none, ↓reduceIte]
      rfl
    · simp only [none, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, m.load64 (orderAt i) 56 (o64 56 (by decide))]
      generalize byteArrayReadU64 book (orderAt i + 56).toNat = last
      generalize (last == 0 || decide (last ≤ now) && decide (param ≤ now - last)) = due
      cases due
      all_goals rfl
  simp only [twapKind, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem capFor_eval (m : Held s d book) (size : book.size = 896) (i : UInt64) (below : i < 8)
    (w : Loads s item row) :
    capFor (d + orderAt i) item s = .ok (capQ (Order.readBytesAt book (orderAt i)) row) s := by
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp below
  have o8 : ∀ k : UInt64, k.toNat < 80 → (orderAt i + k).toNat < book.size := fun k h => by
    rw [order_toNat i k below (by omega), size]
    omega
  have o64 : ∀ k : UInt64, k.toNat + 8 ≤ 80 → (orderAt i + k).toNat + 8 ≤ book.size := fun k h => by
    rw [order_toNat i k below (by omega), size]
    omega
  unfold capFor capQ capOf Order.readBytesAt
  simp only [Bind.bind, SolanaM.bind, Pure.pure, m.load64 (orderAt i) 32 (o64 32 (by decide)),
    m.load8 (orderAt i) 1 (o8 1 (by decide))]
  generalize byteArrayReadU64 book (orderAt i + 32).toNat = remaining
  have slice := m.load64 (orderAt i) 24 (o64 24 (by decide))
  have flags := m.load8 (orderAt i) 3 (o8 3 (by decide))
  generalize byteArrayReadU64 book (orderAt i + 24).toNat = trigger at slice ⊢
  generalize byteArrayRead book (orderAt i + 3).toNat = f at flags ⊢
  cases twap : (byteArrayRead book (orderAt i + 1).toNat == TWAP)
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.pure, slice, flags, w.makerContracts, w.qty,
      Bool.false_and, Bool.true_and]
    repeat' split
    all_goals first | rfl | simp_all

theorem gate_eval (m : Held s d book) (size : book.size = 896) (slot time i : UInt64) (below : i < 8)
    (w : Loads s item row) :
    gate (d + orderAt i) item slot time s =
      match gateQ slot time (Order.readBytesAt book (orderAt i)) row with
      | .ok v => .ok v s
      | .error e => .err e s := by
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp below
  have o8 : ∀ k : UInt64, k.toNat < 80 → (orderAt i + k).toNat < book.size := fun k h => by
    rw [order_toNat i k below (by omega), size]
    omega
  have o64 : ∀ k : UInt64, k.toNat + 8 ≤ 80 → (orderAt i + k).toNat + 8 ≤ book.size := fun k h => by
    rw [order_toNat i k below (by omega), size]
    omega
  have price := priceAt_eval m size slot i below row row.qty
  have capped := capFor_eval m size i below w
  have l0 := m.load8 (orderAt i) 0 (o8 0 (by decide))
  have l2 := m.load8 (orderAt i) 2 (o8 2 (by decide))
  have l3 := m.load8 (orderAt i) 3 (o8 3 (by decide))
  have l8 := m.load64 (orderAt i) 8 (o64 8 (by decide))
  have l16 := m.load64 (orderAt i) 16 (o64 16 (by decide))
  have l32 := m.load64 (orderAt i) 32 (o64 32 (by decide))
  have l40 := m.load64 (orderAt i) 40 (o64 40 (by decide))
  have r0 : (Order.readBytesAt book (orderAt i)).active = byteArrayRead book (orderAt i + 0).toNat := by
    simp only [Order.readBytesAt, UInt64.add_zero]
  have r2 : (Order.readBytesAt book (orderAt i)).buys = byteArrayRead book (orderAt i + 2).toNat := rfl
  have r3 : (Order.readBytesAt book (orderAt i)).flags = byteArrayRead book (orderAt i + 3).toNat := rfl
  have r8 : (Order.readBytesAt book (orderAt i)).market = byteArrayReadU64 book (orderAt i + 8).toNat := rfl
  have r16 : (Order.readBytesAt book (orderAt i)).limit = byteArrayReadU64 book (orderAt i + 16).toNat := rfl
  have r32 : (Order.readBytesAt book (orderAt i)).remaining = byteArrayReadU64 book (orderAt i + 32).toNat := rfl
  have r40 : (Order.readBytesAt book (orderAt i)).expiry = byteArrayReadU64 book (orderAt i + 40).toNat := rfl
  generalize Order.readBytesAt book (orderAt i) = r at price capped r0 r2 r3 r8 r16 r32 r40 ⊢
  rw [← r0] at l0
  rw [← r2] at l2
  rw [← r3] at l3
  rw [← r8] at l8
  rw [← r16] at l16
  rw [← r32] at l32
  rw [← r40] at l40
  clear r0 r2 r3 r8 r16 r32 r40
  unfold gate gateQ
  simp only [Bind.bind, SolanaM.bind, Pure.pure, l0]
  by_cases c1 : (r.active == 0) = true
  · simp [openQ, bne, c1, SolanaM.pure]
  simp only [c1, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, l8, w.marketId, bne]
  rw [Bool.not_eq_true] at c1
  by_cases c2 : (r.market == row.marketId) = true
  case neg =>
    rw [Bool.not_eq_true] at c2
    simp [openQ, bne, c1, c2, SolanaM.pure]
  simp only [c2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, l32]
  by_cases c3 : (r.remaining == 0) = true
  · simp [openQ, bne, c1, c2, c3, SolanaM.pure]
  simp only [c3, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, l3, l40]
  rw [Bool.not_eq_true] at c3
  by_cases c4 : (r.expiry == 0 ||
      if (r.flags &&& EXPIRY_UNIX != 0) = true then time >>> 63 == 0 && decide (time ≤ r.expiry)
      else decide (slot ≤ r.expiry)) = true
  case neg =>
    rw [Bool.not_eq_true] at c4
    simp only [bne] at c4
    have closed : openQ slot time r row = false := by
      unfold openQ
      simp only [bne, c4, Bool.and_false, Bool.false_and]
    rw [closed]
    rw [c4]
    rfl
  simp only [bne] at c4
  simp only [c4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, w.takerBuys, l2]
  by_cases c5 : ((!(r.buys == 0)) == (!(row.takerBuys == 0))) = true
  · simp [openQ, bne, c1, c2, c3, c4, c5, SolanaM.pure]
  simp only [c5, Bool.false_eq_true, ↓reduceIte]
  rw [Bool.not_eq_true] at c5
  -- "only reduce": the maker's position is on the other side
  have side : ∀ next : SolanaM UInt64,
      (if (!(r.flags &&& REDUCE_ONLY == 0)) = true then
          SolanaM.bind (loadU8 item MatcherAt.makerSide) fun side =>
            if (!(side == if (!(r.buys == 0)) = true then SIDE_SHORT else SIDE_LONG)) = true then SolanaM.pure 0
            else next
        else next) s =
      if (r.flags &&& REDUCE_ONLY == 0 ||
          row.makerSide == if (!(r.buys == 0)) = true then SIDE_SHORT else SIDE_LONG) = true then next s
      else .ok 0 s := by
    intro next
    cases (r.flags &&& REDUCE_ONLY == 0)
    · simp only [Bool.not_false, ↓reduceIte, SolanaM.bind, w.makerSide, Bool.false_or]
      cases (row.makerSide == if (!(r.buys == 0)) = true then SIDE_SHORT else SIDE_LONG) <;> rfl
    · rfl
  have young : ∀ next : SolanaM UInt64,
      (SolanaM.bind (loadU8 item MatcherAt.oldPrice) fun old =>
        if (!(old == 0)) = true then SolanaM.pure 0 else next) s =
      if (row.oldPrice == 0) = true then next s else .ok 0 s := by
    intro next
    simp only [SolanaM.bind, w.oldPrice]
    cases (row.oldPrice == 0) <;> rfl
  refine (side _).trans ?_
  by_cases c6 : (r.flags &&& REDUCE_ONLY == 0 ||
      row.makerSide == if (!(r.buys == 0)) = true then SIDE_SHORT else SIDE_LONG) = true
  case neg =>
    rw [ite_eq_right c6]
    rw [Bool.not_eq_true] at c6
    have closed : openQ slot time r row = false := by
      unfold openQ
      simp only [bne, c1, c2, c3, c4, c5, c6, Bool.not_false, Bool.true_and, Bool.false_and]
    rw [closed]
    rfl
  rw [ite_eq_left c6]
  refine (young _).trans ?_
  by_cases c7 : (row.oldPrice == 0) = true
  case neg =>
    rw [ite_eq_right c7]
    rw [Bool.not_eq_true] at c7
    have closed : openQ slot time r row = false := by
      unfold openQ
      simp only [bne, c1, c2, c3, c4, c5, c6, c7, Bool.not_false, Bool.true_and, Bool.false_and]
    rw [closed]
    rfl
  rw [ite_eq_left c7]
  simp only [SolanaM.bind, w.mark, l16]
  have rest : (SolanaM.bind (loadU64 item MatcherAt.bandBps) fun band =>
      SolanaM.bind (priceAt (d + orderAt i) row.mark band slot) fun price =>
        if (price == 0 || decide (price > MAX_PRICE)) = true then SolanaM.pure 0
        else SolanaM.bind (loadU64 item MatcherAt.bandBps) fun band =>
          SolanaM.bind (mulDiv64 row.mark band 10000) fun widest =>
            if (if row.mark ≤ price then price - row.mark else row.mark - price) > widest then SolanaM.pure 0
            else SolanaM.bind (capFor (d + orderAt i) item) fun cap =>
              if (cap == 0) = true then SolanaM.pure 0 else SolanaM.pure price) s =
      match (priceE slot r row.mark row.bandBps).bind fun price =>
          if (price == 0 || decide (price > MAX_PRICE)) = true then Except.pure 0
          else (mulDivE row.mark row.bandBps 10000).bind fun widest =>
            if (if row.mark ≤ price then price - row.mark else row.mark - price) > widest then Except.pure 0
            else if (capQ r row == 0) = true then Except.pure 0 else Except.pure price with
      | .ok v => .ok v s
      | .error e => .err e s := by
    simp only [SolanaM.bind, w.bandBps, price]
    cases priceE slot r row.mark row.bandBps with
    | error e => rfl
    | ok p =>
      dsimp only [Except.bind]
      by_cases out : (p == 0 || decide (p > MAX_PRICE)) = true
      · rw [ite_eq_left out, ite_eq_left out]
        rfl
      rw [ite_eq_right out, ite_eq_right out]
      simp only [SolanaM.bind, w.bandBps, mulDiv_eval]
      cases mulDivE row.mark row.bandBps 10000 with
      | error e => rfl
      | ok widest =>
        dsimp only
        by_cases far : (if row.mark ≤ p then p - row.mark else row.mark - p) > widest
        · rw [ite_eq_left far, ite_eq_left far]
          rfl
        rw [ite_eq_right far, ite_eq_right far]
        simp only [SolanaM.bind, capped]
        cases (capQ r row == 0) <;> rfl
  have openIs : openQ slot time r row = (r.flags &&& POST_ONLY == 0 || !(r.limit == 0) &&
      if (!(r.buys == 0)) = true then decide (r.limit ≤ row.mark) else decide (row.mark ≤ r.limit)) := by
    unfold openQ
    simp only [bne, c1, c2, c3, c4, c5, c6, c7, Bool.not_false, Bool.and_true]
    rfl
  rw [openIs]
  by_cases post : (r.flags &&& POST_ONLY == 0) = true
  · rw [ite_eq_right (show ¬(!(r.flags &&& POST_ONLY == 0)) = true by rw [post]; decide), post]
    exact rest
  rw [Bool.not_eq_true] at post
  rw [ite_eq_left (show (!(r.flags &&& POST_ONLY == 0)) = true by rw [post]; rfl), post]
  simp only [Bool.false_or]
  by_cases zero : (r.limit == 0) = true
  · rw [ite_eq_left zero, zero]
    rfl
  rw [Bool.not_eq_true] at zero
  rw [ite_eq_right (show ¬(r.limit == 0) = true by rw [zero]; decide), zero]
  simp only [Bool.not_false, Bool.true_and]
  by_cases bad : (!if (!(r.buys == 0)) = true then decide (r.limit ≤ row.mark)
      else decide (row.mark ≤ r.limit)) = true
  · rw [ite_eq_left bad]
    rw [Bool.not_eq_true'] at bad
    rw [bad]
    rfl
  rw [ite_eq_right bad]
  rw [Bool.not_eq_true, Bool.not_eq_false'] at bad
  rw [bad]
  exact rest

end one

end Percolator.LimitBook
