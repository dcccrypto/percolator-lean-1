import Percolator.LimitBook.Impl.Fill
import Percolator.LimitBook.Proofs.RecordLemmas
import LeanSVM.Verify.HandlerCpiWriteback
import Percolator.LimitBook.Proofs.FillBytes
import LeanSVM.Verify.HandlerCpiValidate

/-!
# What the book holds after the stores of a fill
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.TypedRecord
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)

theorem byte_hit (a : ByteArray) (o k : Nat) (v : UInt64) (fit : o + 8 ≤ a.size) (small : k < 8) :
    byteArrayRead (patch a o (u64ToLeBytes v)) (o + k) = (v >>> UInt64.ofNat (8 * k)).toUInt8 := by
  have inside : o + k < a.size := by omega
  rw [patch_byte inside, ite_eq_left (Nat.le_add_right o k), show o + k - o = k by omega]
  match k, small with
  | 0, _ => simp [u64ToLeBytes]
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl

/-- The bytes of the word that holds them. -/
theorem headOf_byte (r : Order) :
    (headOf r >>> 0).toUInt8 = r.active ∧ (headOf r >>> 8).toUInt8 = r.kind ∧ (headOf r >>> 16).toUInt8 = r.buys ∧
    (headOf r >>> 24).toUInt8 = r.flags ∧ (headOf r >>> 32).toUInt8 = r.link ∧
    (headOf r >>> 40).toUInt8 = r.reserved1 ∧ (headOf r >>> 48).toUInt8 = r.reserved2 ∧
    (headOf r >>> 56).toUInt8 = r.reserved3 := by
  unfold headOf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
      UInt8.toBitVec_toUInt64, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod, UInt64.toNat_toBitVec,
      UInt64.reduceToNat, BitVec.reduceToNat, Nat.reduceMod, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp (disch := omega) only [decide_eq_true, decide_eq_false, BitVec.getLsbD_of_ge, Bool.true_and,
      Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false,
      Nat.zero_add, Nat.add_sub_cancel_left]

/-- The stores of a fill into the order at `base`. -/
def orderWords (base head remaining now : UInt64) (twap : Bool) : Contract.Words :=
  [(base, head), (base + 32, remaining)] ++ (if twap then [(base + 56, now)] else [])

/-- The order after those stores. -/
theorem order_written (data : ByteArray) (base remaining now : UInt64) (twap : Bool) (new : Order)
    (fit : base.toNat + 80 ≤ data.size) (small : data.size < 2 ^ 64) :
    Order.readBytesAt (applyWordsBytes data (orderWords base (headOf new) remaining now twap)) base =
      { Order.readBytesAt data base with
        active := new.active, kind := new.kind, buys := new.buys, flags := new.flags, link := new.link,
        reserved1 := new.reserved1, reserved2 := new.reserved2, reserved3 := new.reserved3,
        remaining := remaining,
        lastFill := if twap then now else (Order.readBytesAt data base).lastFill } := by
  have at_ : ∀ k : UInt64, k.toNat < 80 → (base + k).toNat = base.toNat + k.toNat := fun k h =>
    u64_add_toNat_noWrap (by omega)
  have a8 := at_ 8 (by decide)
  have a16 := at_ 16 (by decide)
  have a24 := at_ 24 (by decide)
  have a32 := at_ 32 (by decide)
  have a40 := at_ 40 (by decide)
  have a48 := at_ 48 (by decide)
  have a56 := at_ 56 (by decide)
  have a64 := at_ 64 (by decide)
  have a72 := at_ 72 (by decide)
  simp only [UInt64.reduceToNat] at a8 a16 a24 a32 a40 a48 a56 a64 a72
  -- the stores, as two patches and the rest
  have split : applyWordsBytes data (orderWords base (headOf new) remaining now twap) =
      applyWordsBytes (patch (patch data base.toNat (u64ToLeBytes (headOf new))) (base.toNat + 32)
        (u64ToLeBytes remaining)) (if twap then [(base + 56, now)] else []) := by
    rw [← a32]
    rfl
  have tail : ∀ j n : Nat, j + n ≤ base.toNat + 56 ∨ base.toNat + 64 ≤ j →
      Miss (if twap then [(base + 56, now)] else []) j n := by
    intro j n away w hw
    cases twap
    · exact absurd hw List.not_mem_nil
    · rw [List.mem_singleton.mp hw]
      change (base + 56).toNat + 8 ≤ j ∨ j + n ≤ (base + 56).toNat
      omega
  have headByte : ∀ k : Nat, k < 8 → byteArrayRead
      (applyWordsBytes data (orderWords base (headOf new) remaining now twap)) (base.toNat + k) =
      (headOf new >>> UInt64.ofNat (8 * k)).toUInt8 := by
    intro k hk
    rw [split, read8_miss _ _ _ (tail _ _ (by omega))]
    rw [show byteArrayRead (patch (patch data base.toNat (u64ToLeBytes (headOf new))) (base.toNat + 32)
        (u64ToLeBytes remaining)) (base.toNat + k) =
      byteArrayRead (patch data base.toNat (u64ToLeBytes (headOf new))) (base.toNat + k) from by
        have one := read8_miss (patch data base.toNat (u64ToLeBytes (headOf new))) [(base + 32, remaining)]
          (base.toNat + k) (fun w hw => by
            rw [List.mem_singleton.mp hw]
            change (base + 32).toNat + 8 ≤ _ ∨ _ ≤ (base + 32).toNat
            omega)
        rw [← a32]
        exact one]
    exact byte_hit _ _ _ _ (by omega) hk
  have far : ∀ k : Nat, 8 ≤ k → k + 8 ≤ 32 ∨ (40 ≤ k ∧ k + 8 ≤ 56) ∨ (64 ≤ k ∧ k + 8 ≤ 80) →
      byteArrayReadU64 (applyWordsBytes data (orderWords base (headOf new) remaining now twap)) (base.toNat + k) =
      byteArrayReadU64 data (base.toNat + k) := by
    intro k low away
    refine read64_miss _ _ _ fun w hw => ?_
    unfold orderWords at hw
    rcases List.mem_append.mp hw with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact .inl (show base.toNat + 8 ≤ base.toNat + k by omega)
      · change (base + 32).toNat + 8 ≤ _ ∨ _ ≤ (base + 32).toNat
        omega
    · have := tail (base.toNat + k) 8 (by omega) w h
      exact this
  have kept : byteArrayReadU64 (applyWordsBytes data (orderWords base (headOf new) remaining now twap))
      (base.toNat + 32) = remaining := by
    rw [split, read64_miss _ _ _ (tail _ _ (by omega))]
    exact LeanSVM.Verify.HandlerContract.Contract.byteArrayReadU64_patch_u64 (by rw [patch_size]; omega)
  have last : byteArrayReadU64 (applyWordsBytes data (orderWords base (headOf new) remaining now twap))
      (base.toNat + 56) = if twap then now else byteArrayReadU64 data (base.toNat + 56) := by
    cases twap
    · refine read64_miss _ _ _ fun w hw => ?_
      simp only [orderWords, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl
      · exact .inl (show base.toNat + 8 ≤ base.toNat + 56 by omega)
      · change (base + 32).toNat + 8 ≤ _ ∨ _ ≤ (base + 32).toNat
        omega
    · rw [split]
      simp only [↓reduceIte, DslLifecycle.applyWordsBytes]
      rw [a56]
      exact LeanSVM.Verify.HandlerContract.Contract.byteArrayReadU64_patch_u64 (by rw [patch_size, patch_size]; omega)
  have bytes := headOf_byte new
  have b0 := headByte 0 (by decide)
  have b1 := headByte 1 (by decide)
  have b2 := headByte 2 (by decide)
  have b3 := headByte 3 (by decide)
  have b4 := headByte 4 (by decide)
  have b5 := headByte 5 (by decide)
  have b6 := headByte 6 (by decide)
  have b7 := headByte 7 (by decide)
  simp only [Nat.reduceMul, UInt64.reduceOfNat, Nat.add_zero] at b0 b1 b2 b3 b4 b5 b6 b7
  rw [bytes.1] at b0
  rw [bytes.2.1] at b1
  rw [bytes.2.2.1] at b2
  rw [bytes.2.2.2.1] at b3
  rw [bytes.2.2.2.2.1] at b4
  rw [bytes.2.2.2.2.2.1] at b5
  rw [bytes.2.2.2.2.2.2.1] at b6
  rw [bytes.2.2.2.2.2.2.2] at b7
  have at1 := at_ 1 (by decide)
  have at2 := at_ 2 (by decide)
  have at3 := at_ 3 (by decide)
  have at4 := at_ 4 (by decide)
  have at5 := at_ 5 (by decide)
  have at6 := at_ 6 (by decide)
  have at7 := at_ 7 (by decide)
  simp only [UInt64.reduceToNat] at at1 at2 at3 at4 at5 at6 at7
  simp only [Order.readBytesAt, at1, at2, at3, at4, at5, at6, at7, a8, a16, a24, a32, a40, a48, a56,
    a64, a72, b0, b1, b2, b3, b4, b5, b6, b7, kept, last, far 8 (by decide) (by decide),
    far 16 (by decide) (by decide), far 24 (by decide) (by decide), far 40 (by decide) (by decide),
    far 48 (by decide) (by decide), far 64 (by decide) (by decide), far 72 (by decide) (by decide)]

/-- The stores into an order stay in its first 64 bytes. -/
theorem orderWords_miss (base head remaining now : UInt64) (twap : Bool) (fit : base.toNat + 80 < 2 ^ 64)
    (j n : Nat) (away : j + n ≤ base.toNat ∨ base.toNat + 64 ≤ j) :
    Miss (orderWords base head remaining now twap) j n := by
  have a32 : (base + 32).toNat = base.toNat + 32 := u64_add_toNat_noWrap (by
    rw [show (32 : UInt64).toNat = 32 from rfl]; omega)
  have a56 : (base + 56).toNat = base.toNat + 56 := u64_add_toNat_noWrap (by
    rw [show (56 : UInt64).toNat = 56 from rfl]; omega)
  intro w hw
  unfold orderWords at hw
  rcases List.mem_append.mp hw with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · change base.toNat + 8 ≤ j ∨ j + n ≤ base.toNat
      omega
    · change (base + 32).toNat + 8 ≤ j ∨ j + n ≤ (base + 32).toNat
      omega
  · cases twap
    · exact absurd h List.not_mem_nil
    · rw [List.mem_singleton.mp h]
      change (base + 56).toNat + 8 ≤ j ∨ j + n ≤ (base + 56).toNat
      omega

/-- The stores of the answer to offer `j`. -/
def quoteWords (at_ price qty : UInt64) : Contract.Words := [(at_, price), (at_ + 8, qty)]

theorem quoteWords_miss (at_ price qty : UInt64) (fit : at_.toNat + 16 < 2 ^ 64) (j n : Nat)
    (away : j + n ≤ at_.toNat ∨ at_.toNat + 16 ≤ j) : Miss (quoteWords at_ price qty) j n := by
  have a8 : (at_ + 8).toNat = at_.toNat + 8 := u64_add_toNat_noWrap (by
    rw [show (8 : UInt64).toNat = 8 from rfl]; omega)
  intro w hw
  simp only [quoteWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · change at_.toNat + 8 ≤ j ∨ j + n ≤ at_.toNat
    omega
  · change (at_ + 8).toNat + 8 ≤ j ∨ j + n ≤ (at_ + 8).toNat
    omega

/-- The answer after those stores. -/
theorem quote_written (data : ByteArray) (at_ price qty : UInt64) (fit : at_.toNat + 16 ≤ data.size)
    (small : data.size < 2 ^ 64) :
    Quote.readBytesAt (applyWordsBytes data (quoteWords at_ price qty)) at_ = { price := price, qty := qty } := by
  have a8 : (at_ + 8).toNat = at_.toNat + 8 := u64_add_toNat_noWrap (by
    rw [show (8 : UInt64).toNat = 8 from rfl]; omega)
  have first : byteArrayReadU64 (applyWordsBytes data (quoteWords at_ price qty)) at_.toNat = price := by
    change byteArrayReadU64 (patch (patch data at_.toNat (u64ToLeBytes price)) (at_ + 8).toNat (u64ToLeBytes qty))
      at_.toNat = price
    rw [a8, LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by rw [patch_size]; omega)
      (.inl (by omega))]
    exact Contract.byteArrayReadU64_patch_u64 (by omega)
  have second : byteArrayReadU64 (applyWordsBytes data (quoteWords at_ price qty)) (at_.toNat + 8) = qty := by
    change byteArrayReadU64 (patch (patch data at_.toNat (u64ToLeBytes price)) (at_ + 8).toNat (u64ToLeBytes qty))
      (at_.toNat + 8) = qty
    rw [a8]
    exact Contract.byteArrayReadU64_patch_u64 (by rw [patch_size]; omega)
  simp only [Quote.readBytesAt, a8, first, second]

theorem words_eq (f : Filled) (at_ kAt quoteAt now : UInt64)
    (kind : (f.self.kind == TWAP) = true → f.self.lastFill = now) :
    f.words at_ kAt quoteAt =
      orderWords at_ (headOf f.self) f.self.remaining now (f.self.kind == TWAP) ++
      (if f.linked then orderWords kAt (headOf f.other) f.other.remaining now false else []) ++
      quoteWords quoteAt f.price f.qty := by
  unfold Filled.words orderWords quoteWords
  cases h : (f.self.kind == TWAP)
  · simp
  · simp [kind h]

/-- The book after a fill: order `i`, the order linked to it and answer `j` changed. -/
theorem filled_view (data : ByteArray) (size : data.size = 896) (i k j : UInt64) (hi : i < 8) (hk : k < 8)
    (hj : j < 8) (now price asked held : UInt64) (separate : Bool) (apart : separate = true → k ≠ i) :
    let f := filledBy now price (cutTo (Order.readBytesAt data (orderAt i)) asked held) asked
      (cutTo (Order.readBytesAt data (orderAt k)) asked held) separate
    let new := applyWordsBytes data (f.words (orderAt i) (orderAt k) (16 + 16 * j))
    byteArrayReadU32 new 0 = byteArrayReadU32 data 0 ∧
    Head.readBytesAt new 0 = Head.readBytesAt data 0 ∧
    (∀ n < 8, Quote.readBytesAt new (16 + 16 * UInt64.ofNat n) =
      if n = j.toNat then { price := f.price, qty := f.qty }
      else Quote.readBytesAt data (16 + 16 * UInt64.ofNat n)) ∧
    ∀ n < 8, Order.readBytesAt new (256 + 80 * UInt64.ofNat n) =
      if n = i.toNat then f.self
      else if f.linked = true ∧ n = k.toNat then f.other
      else Order.readBytesAt data (256 + 80 * UInt64.ofNat n) := by
  intro f new
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have k8 : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hk
  have j8 : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hj
  have orderNat : ∀ n : UInt64, n.toNat < 8 → (orderAt n).toNat = 256 + 80 * n.toNat := fun n h => by
    unfold orderAt
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
    omega
  have quoteNat : ∀ n : UInt64, n.toNat < 8 → (16 + 16 * n).toNat = 16 + 16 * n.toNat := fun n h => by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
    omega
  have oi := orderNat i i8
  have ok := orderNat k k8
  have qj := quoteNat j j8
  have linkedApart : f.linked = true → k.toNat ≠ i.toNat := fun h eq => by
    have : separate = true := by
      change (separate && _ && _) = true at h
      simp only [Bool.and_eq_true] at h
      exact h.1.1
    exact apart this (UInt64.toNat_inj.mp eq)
  have twapSelf : (f.self.kind == TWAP) = true → f.self.lastFill = now := fun h => by
    change (if ((Order.readBytesAt data (orderAt i)).kind == TWAP) = true then now else _) = now
    exact ite_eq_left h
  let A := orderWords (orderAt i) (headOf f.self) f.self.remaining now (f.self.kind == TWAP)
  let B := if f.linked then orderWords (orderAt k) (headOf f.other) f.other.remaining now false else []
  let Q := quoteWords (16 + 16 * j) f.price f.qty
  have split : new = applyWordsBytes (applyWordsBytes (applyWordsBytes data A) B) Q := by
    change applyWordsBytes data (f.words _ _ _) = _
    rw [words_eq f _ _ _ now twapSelf, DslLifecycle.applyWordsBytes_append, DslLifecycle.applyWordsBytes_append]
  have missA : ∀ a n : Nat, a + n ≤ 256 + 80 * i.toNat ∨ 256 + 80 * i.toNat + 64 ≤ a → Miss A a n :=
    fun a n h => orderWords_miss _ _ _ _ _ (by omega) _ _ (by omega)
  have missB : ∀ a n : Nat, (f.linked = true → a + n ≤ 256 + 80 * k.toNat ∨ 256 + 80 * k.toNat + 64 ≤ a) →
      Miss B a n := fun a n h => by
    simp only [B]
    cases linked : f.linked
    · exact fun w hw => absurd hw List.not_mem_nil
    · exact orderWords_miss _ _ _ _ _ (by omega) _ _ (by have := h linked; omega)
  have missQ : ∀ a n : Nat, a + n ≤ 16 + 16 * j.toNat ∨ 16 + 16 * j.toNat + 16 ≤ a → Miss Q a n :=
    fun a n h => quoteWords_miss _ _ _ (by omega) _ _ (by omega)
  -- outside the order region, only the quote changes
  have low : ∀ a n : Nat, a + n ≤ 256 → a + n ≤ 16 + 16 * j.toNat ∨ 16 + 16 * j.toNat + 16 ≤ a →
      Miss A a n ∧ Miss B a n ∧ Miss Q a n := fun a n h away =>
    ⟨missA a n (by omega), missB a n (fun _ => by omega), missQ a n away⟩
  refine ⟨?_, ?_, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨a, b, q⟩ := low 0 4 (by omega) (by omega)
    rw [split, read32_miss _ _ _ q, read32_miss _ _ _ b, read32_miss _ _ _ a]
  · have w32 : byteArrayReadU32 new 4 = byteArrayReadU32 data 4 := by
      obtain ⟨a, b, q⟩ := low 4 4 (by omega) (by omega)
      rw [split, read32_miss _ _ _ q, read32_miss _ _ _ b, read32_miss _ _ _ a]
    have w64 : ∀ a : Nat, a = 8 ∨ a = 240 ∨ a = 248 → byteArrayReadU64 new a = byteArrayReadU64 data a := by
      intro x hx
      obtain ⟨a, b, q⟩ := low x 8 (by omega) (by omega)
      rw [split, read64_miss _ _ _ q, read64_miss _ _ _ b, read64_miss _ _ _ a]
    have key : ∀ a : Nat, a = 144 ∨ a = 176 ∨ a = 208 → byteArrayReadPubkey new a = byteArrayReadPubkey data a := by
      intro x hx
      obtain ⟨a, b, q⟩ := low x 32 (by omega) (by omega)
      rw [split, readPubkey_miss _ _ _ q, readPubkey_miss _ _ _ b, readPubkey_miss _ _ _ a]
    simp only [Head.readBytesAt, UInt64.zero_add, UInt64.reduceToNat, w32, w64 8 (by omega), w64 240 (by omega),
      w64 248 (by omega), key 144 (by omega), key 176 (by omega), key 208 (by omega)]
  · have nn : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (by change n < 2 ^ 64; omega)
    have qn := quoteNat (UInt64.ofNat n) (by omega)
    rw [nn] at qn
    by_cases same : n = j.toNat
    · have at_ : (16 + 16 * UInt64.ofNat n) = 16 + 16 * j := by rw [same, UInt64.ofNat_toNat]
      rw [ite_eq_left same, at_, split]
      exact quote_written _ _ _ _ (by simp only [DslLifecycle.applyWordsBytes_size]; omega)
        (by simp only [DslLifecycle.applyWordsBytes_size]; omega)
    · rw [ite_eq_right same, split,
        Quote.readBytesAt_outside _ _ _ (by rw [qn]; omega) (missQ _ _ (by rw [qn]; omega)),
        Quote.readBytesAt_outside _ _ _ (by rw [qn]; omega) (missB _ _ (fun _ => by rw [qn]; omega)),
        Quote.readBytesAt_outside _ _ _ (by rw [qn]; omega) (missA _ _ (by rw [qn]; omega))]
  · have nn : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (by change n < 2 ^ 64; omega)
    have on := orderNat (UInt64.ofNat n) (by omega)
    rw [nn] at on
    change Order.readBytesAt new (orderAt (UInt64.ofNat n)) = _
    rw [show (256 + 80 * UInt64.ofNat n) = orderAt (UInt64.ofNat n) from rfl, split,
      Order.readBytesAt_outside _ _ _ (by rw [on]; omega) (missQ _ _ (by rw [on]; omega))]
    have sizeA : (applyWordsBytes data A).size = 896 := by rw [DslLifecycle.applyWordsBytes_size, size]
    by_cases atI : n = i.toNat
    · have at_ : orderAt (UInt64.ofNat n) = orderAt i := by rw [atI, UInt64.ofNat_toNat]
      rw [ite_eq_left atI, at_, Order.readBytesAt_outside _ _ _ (by rw [oi]; omega)
        (missB _ _ (fun h => by have := linkedApart h; rw [oi]; omega))]
      exact order_written data (orderAt i) f.self.remaining now (f.self.kind == TWAP) f.self (by omega) (by omega)
        |>.trans (by
          change _ = f.self
          simp only [f, filledBy, cutTo]
          try split <;> rfl)
    rw [ite_eq_right atI]
    by_cases atK : f.linked = true ∧ n = k.toNat
    · have at_ : orderAt (UInt64.ofNat n) = orderAt k := by rw [atK.2, UInt64.ofNat_toNat]
      have apartK := linkedApart atK.1
      rw [ite_eq_left atK, at_]
      have whole : B = orderWords (orderAt k) (headOf f.other) f.other.remaining now false := by
        simp only [B, atK.1, ↓reduceIte]
      rw [whole, order_written _ (orderAt k) _ _ _ _ (by omega) (by omega),
        Order.readBytesAt_outside _ _ _ (by rw [ok]; omega) (missA _ _ (by rw [ok]; omega))]
      rfl
    · rw [ite_eq_right atK,
        Order.readBytesAt_outside _ _ _ (by rw [on]; omega) (missB _ _ (fun h => by
          have : n ≠ k.toNat := fun e => atK ⟨h, e⟩
          rw [on]; omega)),
        Order.readBytesAt_outside _ _ _ (by rw [on]; omega) (missA _ _ (by rw [on]; omega))]

end Percolator.LimitBook
