import Percolator.LimitBook.Proofs.FillBytes
import Percolator.LimitBook.Proofs.FillClose
import LeanSVM.Verify.StepHandler
import LeanSVM.Verify.TxForward

/-!
# The stores of one fill

What `fillAt` does after its checks: every read, then the stores.
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.PassedWalk LeanSVM.Verify.StepHandler Percolator
  LeanSVM.Verify.HandlerContract

/-- Memory `s` holds `data` at `d`. -/
structure Held (s : SvmState) (d : Ptr) (data : ByteArray) : Prop where
  holds : data = readByteArray s d data.size
  room : d.toNat + data.size ≤ 2 ^ 64

namespace Held
variable {s : SvmState} {d : Ptr} {data : ByteArray}

theorem load8 (m : Held s d data) (a b : UInt64) (h : (a + b).toNat < data.size) :
    loadU8 (d + a) b s = .ok (byteArrayRead data (a + b).toNat) s := by
  rw [(TxForward.fwd_loadU8 _ _ _).run, UInt64.add_assoc, View.byte (a + b).toNat m.holds h, UInt64.ofNat_toNat]
  rfl

theorem load64 (m : Held s d data) (a b : UInt64) (h : (a + b).toNat + 8 ≤ data.size) :
    loadU64 (d + a) b s = .ok (byteArrayReadU64 data (a + b).toNat) s := by
  rw [(TxForward.fwd_loadU64 _ _ _).run, UInt64.add_assoc, View.word (a + b) m.room m.holds h]

end Held

/-- Storing words at `d` is a step on the bytes there. -/
theorem stored {s : SvmState} {d : Ptr} {book : ByteArray} (m : Held s d book) (room : d.toNat + book.size < 2 ^ 64)
    (words : List (UInt64 × UInt64)) (fits : Contract.Fits book.size words) :
    Stepped d book (DslLifecycle.applyWordsBytes book words) s (Contract.writeWords d s words) := by
  have size : (DslLifecycle.applyWordsBytes book words).size = book.size := DslLifecycle.applyWordsBytes_size ..
  refine ⟨size, ?_, fun a _ outside => ?_, ?_⟩
  · rw [size]
    exact (DslCreateRecord.writeWords_read words s book room fits m.holds.symm).symm
  · exact DslCreateRecord.writeWords_outside room outside words s fits
  · clear fits size m room
    induction words generalizing s with
    | nil => rfl
    | cons w rest ih => exact ih

/-- Ceiling division touches no memory. -/
theorem order_toNat (i k : UInt64) (below : i < 8) (small : k.toNat ≤ 80) :
    (orderAt i + k).toNat = 256 + 80 * i.toNat + k.toNat := by
  have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp below
  unfold orderAt
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
  omega

section one
variable {s : SvmState} {d ix : Ptr} {book data : ByteArray}

theorem store_then (ptr off v : UInt64) {α : Type} (f : Unit → SolanaM α) (s : SvmState)
    (h : (ptr + off).toNat + 8 ≤ 2 ^ 64) : SolanaM.bind (storeU64 ptr off v) f s = f () (s.writeU64 (ptr + off) v) := by
  unfold SolanaM.bind
  rw [(TxForward.fwd_storeU64 ptr off v s h).run]

theorem load_then {α β : Type} {load : SolanaM α} {f : α → SolanaM β} {a : α} {s : SvmState} (h : load s = .ok a s) :
    (load >>= f) s = f a s := by
  change SolanaM.bind load f s = _
  unfold SolanaM.bind
  rw [h]

/-- The stores of one fill, whatever the values are. -/
theorem stores (d : Ptr) (s : SvmState) (at_ k quoteAt head left now otherHead rest price qty : UInt64)
    (twap linked : Bool) (bounds : ∀ x c : UInt64, (x = at_ ∧ (c = 0 ∨ c = 32 ∨ c = 56)) ∨
      (x = k ∧ (c = 0 ∨ c = 32)) ∨ (x = quoteAt ∧ (c = 0 ∨ c = 8)) → (d + x + c).toNat + 8 ≤ 2 ^ 64) :
    (do
      storeU64 (d + at_) 0 head
      storeU64 (d + at_) 32 left
      if twap then storeU64 (d + at_) 56 now
      if linked then
        storeU64 (d + k) 0 otherHead
        storeU64 (d + k) 32 rest
      storeU64 (d + quoteAt) 0 price
      storeU64 (d + quoteAt) 8 qty
      pure () : SolanaM Unit) s = .ok () (Contract.writeWords d s
        ([(at_, head), (at_ + 32, left)] ++ (if twap then [(at_ + 56, now)] else []) ++
          (if linked then [(k, otherHead), (k + 32, rest)] else []) ++ [(quoteAt, price), (quoteAt + 8, qty)])) := by
  have one : ∀ (x c v : UInt64) (t : SvmState), (d + x + c).toNat + 8 ≤ 2 ^ 64 →
      storeU64 (d + x) c v t = .ok () (t.writeU64 (d + x + c) v) := fun x c v t h =>
    (TxForward.fwd_storeU64 _ _ _ _ h).run
  have then_ : ∀ {β : Type} (x c v : UInt64) (f : Unit → SolanaM β) (t : SvmState), (d + x + c).toNat + 8 ≤ 2 ^ 64 →
      (storeU64 (d + x) c v >>= f) t = f () (t.writeU64 (d + x + c) v) := by
    intro β x c v f t h
    change SolanaM.bind (storeU64 (d + x) c v) f t = _
    unfold SolanaM.bind
    rw [one x c v t h]
  have a0 := bounds at_ 0 (.inl ⟨rfl, .inl rfl⟩)
  have a32 := bounds at_ 32 (.inl ⟨rfl, .inr (.inl rfl)⟩)
  have a56 := bounds at_ 56 (.inl ⟨rfl, .inr (.inr rfl)⟩)
  have k0 := bounds k 0 (.inr (.inl ⟨rfl, .inl rfl⟩))
  have k32 := bounds k 32 (.inr (.inl ⟨rfl, .inr rfl⟩))
  have q0 := bounds quoteAt 0 (.inr (.inr ⟨rfl, .inl rfl⟩))
  have q8 := bounds quoteAt 8 (.inr (.inr ⟨rfl, .inr rfl⟩))
  cases twap <;> cases linked
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil,
      Contract.writeWords]
    rw [then_ at_ 0 head _ _ a0]
    rw [then_ at_ 32 left _ _ a32]
    try rw [then_ at_ 56 now _ _ a56]
    try rw [then_ k 0 otherHead _ _ k0]
    try rw [then_ k 32 rest _ _ k32]
    rw [then_ quoteAt 0 price _ _ q0]
    rw [then_ quoteAt 8 qty _ _ q8]
    change SvmStep.ok () _ = _
    simp only [UInt64.add_zero, ← UInt64.add_assoc]

theorem head_read (_size : book.size = 896) (j : UInt64) (below : j < 8) :
    byteArrayReadU64 book (orderAt j).toNat = headOf (Order.readBytesAt book (orderAt j)) := by
  have at_ : ∀ k : UInt64, k.toNat < 80 → (orderAt j + k).toNat = (orderAt j).toNat + k.toNat := fun k h => by
    have := order_toNat j k below (by omega)
    have zero := order_toNat j 0 below (by decide)
    rw [UInt64.add_zero, UInt64.toNat_zero] at zero
    omega
  rw [read64_bytes, headOf_eq]
  simp only [Order.readBytesAt, at_ 1 (by decide), at_ 2 (by decide), at_ 3 (by decide),
    at_ 4 (by decide), at_ 5 (by decide), at_ 6 (by decide), at_ 7 (by decide)]
  rfl

/-- The most that one fill takes, as a fill computes it. -/
theorem cap_step {ord : Ptr} {s : SvmState} {slice : UInt64} (load : loadU64 ord 24 s = .ok slice s) (rem : UInt64)
    (next : UInt64 → SolanaM Unit) (twap : Bool) :
    (if twap = true then
        (loadU64 ord 24).bind fun sl => (SolanaM.pure (if sl ≤ rem then sl else rem)).bind next
      else (SolanaM.pure rem).bind next) s =
      next (if twap = true then (if slice ≤ rem then slice else rem) else rem) s := by
  cases twap
  · rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    change SolanaM.bind (loadU64 ord 24) _ s = _
    unfold SolanaM.bind
    rw [load]
    rfl

/-- The last part of a fill: every read, then the stores. -/
theorem finish (room : d.toNat + 896 < 2 ^ 64) (m : Held s d book) (size : book.size = 896) (now i quoteAt p : UInt64)
    (qty held : UInt64) (below : i < 8) (quoteIn : quoteAt.toNat + 16 ≤ 896) (twap : Bool)
    (isTwap : ((Order.readBytesAt book (orderAt i)).kind == TWAP) = twap)
    (small : qty ≤ capOf (Order.readBytesAt book (orderAt i))) :
    let r := Order.readBytesAt book (orderAt i)
    let k := if r.link.toUInt64 < 8 then r.link.toUInt64 else i
    let filled := filledBy now p (cutTo r qty held) qty (cutTo (Order.readBytesAt book (orderAt k)) qty held)
      (r.link.toUInt64 < 8 && r.link.toUInt64 != i)
    ∃ post, (do
        let ord := d + orderAt i
        let left := if qty == held && (r.flags &&& REDUCE_ONLY) != 0 then 0 else r.remaining - qty
        let head ← loadU64 ord 0
        let link ← loadU8 ord 4
        let j := link.toUInt64
        let other := d + orderAt (if j < 8 then j else i)
        let otherHead ← loadU64 other 0
        let otherMarket ← loadU64 other 8
        let otherLeft ← loadU64 other 32
        let otherFlags ← loadU8 other 3
        let linked := j < 8 && j != i && (← loadU8 other 0) != 0 && otherMarket == r.market
        let rest := if qty == held && (otherFlags &&& REDUCE_ONLY) != 0 then 0
          else otherLeft - (if qty <= otherLeft then qty else otherLeft)
        let fires := left != 0 && (r.kind == STOP || r.kind == TAKE || r.kind == TRAILING)
        let head := if fires then setByte head 3 (r.flags ||| FIRED) else head
        let head := if left == 0 then setByte (setByte head 0 0) 4 NONE else head
        let head := if linked && rest == 0 then setByte head 4 NONE else head
        storeU64 ord 0 head
        storeU64 ord 32 left
        if twap then storeU64 ord 56 now
        if linked then
          let otherHead :=
            if rest == 0 then setByte (setByte otherHead 0 0) 4 NONE
            else if left == 0 then setByte otherHead 4 NONE else otherHead
          storeU64 other 0 otherHead
          storeU64 other 32 rest
        storeU64 (d + quoteAt) 0 p
        storeU64 (d + quoteAt) 8 qty
        pure () : SolanaM Unit) s = .ok () post ∧
      Stepped d book (DslLifecycle.applyWordsBytes book (filled.words (orderAt i) (orderAt k) quoteAt)) s post := by
  intro r k filled
  have kBelow : k < 8 := by
    simp only [k]
    split
    · assumption
    · exact below
  have slot : ∀ j : UInt64, j < 8 → ∀ c : UInt64, c.toNat ≤ 56 → (orderAt j + c).toNat + 8 ≤ 896 := by
    intro j h c hc
    have : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp h
    rw [order_toNat j c h (by omega)]
    omega
  have base : ∀ j : UInt64, j < 8 → (orderAt j).toNat + 8 ≤ 896 := fun j h => by
    have := slot j h 0 (by decide)
    rwa [UInt64.add_zero] at this
  have q0 : quoteAt.toNat + 8 ≤ 896 := by omega
  have q8 : (quoteAt + 8).toNat + 8 ≤ 896 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have fits : Contract.Fits book.size (filled.words (orderAt i) (orderAt k) quoteAt) := by
    intro f h
    rw [size]
    simp only [Filled.words, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((h | h) | h) | h
    · rcases h with rfl | rfl
      exact base i below
      exact slot i below 32 (by decide)
    · split at h
      · rw [List.mem_singleton.mp h]
        exact slot i below 56 (by decide)
      · exact absurd h (List.not_mem_nil)
    · split at h
      · try simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        exact base k kBelow
        exact slot k kBelow 32 (by decide)
      · exact absurd h (List.not_mem_nil)
    · try simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      exact q0
      exact q8
  refine ⟨_, ?_, stored m (by rw [size]; exact room) _ fits⟩
  have here : ∀ x : UInt64, x.toNat + 8 ≤ 896 → (d + x).toNat + 8 ≤ 2 ^ 64 := fun x h => by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have read : ∀ j : UInt64, j < 8 →
      loadU64 (d + orderAt j) 0 s = .ok (headOf (Order.readBytesAt book (orderAt j))) s := fun j h => by
    have := m.load64 (orderAt j) 0 (by rw [UInt64.add_zero, size]; exact base j h)
    rwa [UInt64.add_zero, head_read size j h] at this
  have l4 : loadU8 (d + orderAt i) 4 s = .ok r.link s :=
    m.load8 (orderAt i) 4 (by rw [order_toNat i 4 below (by decide), size]; have : i.toNat < 8 :=
      UInt64.lt_iff_toNat_lt.mp below; rw [show (4 : UInt64).toNat = 4 from rfl]; omega)
  have k8 : loadU64 (d + orderAt k) 8 s = .ok (Order.readBytesAt book (orderAt k)).market s :=
    m.load64 (orderAt k) 8 (by rw [size]; exact slot k kBelow 8 (by decide))
  have k32 : loadU64 (d + orderAt k) 32 s = .ok (Order.readBytesAt book (orderAt k)).remaining s :=
    m.load64 (orderAt k) 32 (by rw [size]; exact slot k kBelow 32 (by decide))
  have k0 : loadU8 (d + orderAt k) 0 s = .ok (Order.readBytesAt book (orderAt k)).active s :=
    by
      have := m.load8 (orderAt k) 0 (by
        rw [order_toNat k 0 kBelow (by decide), size]
        have : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp kBelow
        rw [show (0 : UInt64).toNat = 0 from rfl]
        omega)
      rwa [UInt64.add_zero] at this
  have k3 : loadU8 (d + orderAt k) 3 s = .ok (Order.readBytesAt book (orderAt k)).flags s :=
    m.load8 (orderAt k) 3 (by
      rw [order_toNat k 3 kBelow (by decide), size]
      have : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp kBelow
      rw [show (3 : UInt64).toNat = 3 from rfl]
      omega)
  have w : ∀ (x c v : UInt64) (f : Unit → SolanaM Unit) (t : SvmState), (d + x + c).toNat + 8 ≤ 2 ^ 64 →
      SolanaM.bind (storeU64 (d + x) c v) f t = f () (t.writeU64 (d + x + c) v) := fun x c v f t h =>
    store_then _ _ _ _ _ h
  have at0 : ∀ j : UInt64, j < 8 → ∀ c : UInt64, c.toNat ≤ 56 → (d + orderAt j + c).toNat + 8 ≤ 2 ^ 64 := by
    intro j h c hc
    rw [UInt64.add_assoc]
    exact here _ (slot j h c hc)
  have atQ : (d + quoteAt + 0).toNat + 8 ≤ 2 ^ 64 := by
    rw [UInt64.add_zero]
    exact here _ q0
  have atQ8 : (d + quoteAt + 8).toNat + 8 ≤ 2 ^ 64 := by
    rw [UInt64.add_assoc]
    exact here _ q8
  refine (load_then (read i below)).trans ?_
  refine (load_then l4).trans ?_
  refine (load_then (read k kBelow)).trans ?_
  refine (load_then k8).trans ?_
  refine (load_then k32).trans ?_
  refine (load_then k3).trans ?_
  refine (load_then k0).trans ?_
  have bounds : ∀ x c : UInt64, (x = orderAt i ∧ (c = 0 ∨ c = 32 ∨ c = 56)) ∨
      (x = orderAt k ∧ (c = 0 ∨ c = 32)) ∨ (x = quoteAt ∧ (c = 0 ∨ c = 8)) → (d + x + c).toNat + 8 ≤ 2 ^ 64 := by
    rintro x c (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact at0 i below c (by rcases h with rfl | rfl | rfl <;> decide)
    · exact at0 k kBelow c (by rcases h with rfl | rfl <;> decide)
    · rcases h with rfl | rfl
      · exact atQ
      · exact atQ8
  refine (stores d s _ _ _ _ _ _ _ _ _ _ _ _ bounds).trans ?_
  refine congrArg (fun words => SvmStep.ok () (Contract.writeWords d s words)) ?_
  have same : (r.kind == TWAP) = twap := isTwap
  have low : qty ≤ capOf r := small
  simp only [filled, filledBy, Filled.words, cut_cap held low, cut_left held low, cut_rest, cut_active, cut_kind,
    cut_flags, cut_link, cut_market, same]
  generalize (if (qty == held && (r.flags &&& REDUCE_ONLY) != 0) = true then (0 : UInt64) else r.remaining - qty) = left
  generalize (if (qty == held && ((Order.readBytesAt book (orderAt k)).flags &&& REDUCE_ONLY) != 0) = true then
    (0 : UInt64) else (Order.readBytesAt book (orderAt k)).remaining -
      (if qty ≤ (Order.readBytesAt book (orderAt k)).remaining then qty
        else (Order.readBytesAt book (orderAt k)).remaining)) = rest
  cases linked : (decide (r.link.toUInt64 < 8) && r.link.toUInt64 != i &&
      (Order.readBytesAt book (orderAt k)).active != 0 && (Order.readBytesAt book (orderAt k)).market == r.market)
  all_goals
    cases empty : (left == 0)
  all_goals
    cases gone : (rest == 0)
  all_goals
    cases fires : (r.kind == STOP || r.kind == TAKE || r.kind == TRAILING)
  all_goals
    clear same isTwap
    cases twap
  all_goals
    have empty' := empty
    have gone' := gone
    simp only [beq_eq_false_iff_ne, beq_iff_eq] at empty' gone'
    simp [bne, empty, headOf_eq, setByte0, setByte3, setByte4, empty', gone']
  all_goals rfl

end one

end Percolator.LimitBook
