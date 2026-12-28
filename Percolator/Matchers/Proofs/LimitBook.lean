import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.TypedRecord
import Percolator.Matchers.Audit.LimitBook
import Percolator.LimitBook.Proofs.RecordLemmas
import Percolator.Matchers.Proofs.Declared

/-! # Proofs of the Limit order book's promises: ops 0, 3 and 4 -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBranch LeanSVM.Verify.HandlerContract Percolator Percolator.LimitBook
open Percolator.Declared

theorem orderAt_toNat (i : UInt64) (h : i < 8) : (orderAt i).toNat = 256 + 80 * i.toNat := by
  have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp h
  unfold orderAt
  rw [UInt64.toNat_add, UInt64.toNat_mul]
  simp
  omega

/-! ### What the partner query reads -/

/-- The order at byte `base` of a book. -/
abbrev at_ (data : ByteArray) (base : UInt64) : Order := Order.readBytesAt data base

/-- What `partner slot` returns on the book `data`. -/
def partnerOf (data : ByteArray) (slot : UInt64) : Partner :=
  let o := at_ data (orderAt slot)
  let j := o.link.toUInt64
  let q := at_ data (orderAt j)
  if o.active != 0 then
    if j < 8 && j != slot then
      if q.active != 0 && q.link.toUInt64 == slot then
        ⟨true, orderAt j, q.active, q.kind, q.buys, q.flags, q.reserved1, q.reserved2, q.reserved3⟩
      else noPartner
    else noPartner
  else noPartner

theorem branch_eval {ι : Type} {l : Nat} {α : Type} (c : Bool) (a b : Query ι l α) (x : Inputs ι) :
    (Query.branch c a b).eval x = if c then a.eval x else b.eval x := by cases c <;> rfl

theorem bind_eval {ι : Type} {l : Nat} {α β : Type} (q : Query ι l α) (f : α → Query ι l β) (x : Inputs ι)
    (v : α) (h : q.eval x = .ok v) : (q >>= f).eval x = (f v).eval x := by
  change (q.eval x >>= fun a => (f a).eval x) = _
  rw [h]; rfl

theorem partner_eval {l : Nat} (slot : UInt64) (x : Inputs (Fin 2)) :
    (partner (l := l) slot).eval x = .ok (partnerOf (x.acct 0).data slot) := by
  unfold partner
  rw [bind_eval _ _ x _ (Order.eval_qAt.active ..), branch_eval]
  unfold partnerOf at_
  dsimp only
  split
  · rw [bind_eval _ _ x _ (Order.eval_qAt.link ..), branch_eval]
    split
    · rw [bind_eval _ _ x _ (Order.eval_qAt.active ..), bind_eval _ _ x _ (Order.eval_qAt.link ..), branch_eval]
      split
      · rw [bind_eval _ _ x _ (Order.eval_qAt.kind ..), bind_eval _ _ x _ (Order.eval_qAt.buys ..),
          bind_eval _ _ x _ (Order.eval_qAt.flags ..), bind_eval _ _ x _ (Order.eval_qAt.reserved1 ..),
          bind_eval _ _ x _ (Order.eval_qAt.reserved2 ..), bind_eval _ _ x _ (Order.eval_qAt.reserved3 ..)]
        rfl
      · rfl
    · rfl
  · rfl

theorem branch_bounded {ι : Type} {l : Nat} {α : Type} (c : Bool) (a b : Query ι l α) (x : Inputs ι)
    (yes : c = true → a.bounded x) (no : c = false → b.bounded x) : (Query.branch c a b).bounded x := by
  cases c
  · exact no rfl
  · exact yes rfl

theorem partner_bounded {l : Nat} (slot : UInt64) (small : slot < 8) (x : Inputs (Fin 2))
    (size : UInt64.ofNat (x.acct 0).data.size = 896) : (partner (l := l) slot).bounded x := by
  have room : ∀ i : UInt64, i < 8 → (orderAt i).toNat + 80 ≤ (896 : UInt64).toNat := by
    intro i h
    have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp h
    rw [orderAt_toNat i h, show (896 : UInt64).toNat = 896 from rfl]; omega
  unfold partner
  refine bind_bounded _ _ x (Order.fits_qAt.active size _ (room _ small)) fun _ _ => ?_
  refine branch_bounded _ _ _ x (fun _ => ?_) (fun _ => trivial)
  refine bind_bounded _ _ x (Order.fits_qAt.link size _ (room _ small)) fun v _ => ?_
  refine branch_bounded _ _ _ x (fun other => ?_) (fun _ => trivial)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at other
  have r := room _ other.1
  refine bind_bounded _ _ x (Order.fits_qAt.active size _ r) fun _ _ => ?_
  refine bind_bounded _ _ x (Order.fits_qAt.link size _ r) fun _ _ => ?_
  refine branch_bounded _ _ _ x (fun _ => ?_) (fun _ => trivial)
  refine bind_bounded _ _ x (Order.fits_qAt.kind size _ r) fun _ _ => ?_
  refine bind_bounded _ _ x (Order.fits_qAt.buys size _ r) fun _ _ => ?_
  refine bind_bounded _ _ x (Order.fits_qAt.flags size _ r) fun _ _ => ?_
  refine bind_bounded _ _ x (Order.fits_qAt.reserved1 size _ r) fun _ _ => ?_
  refine bind_bounded _ _ x (Order.fits_qAt.reserved2 size _ r) fun _ _ => ?_
  exact bind_bounded _ _ x (Order.fits_qAt.reserved3 size _ r) fun _ _ => trivial

/-- A hit is another order of the book. -/
theorem partnerOf_base (data : ByteArray) (slot : UInt64) (h : (partnerOf data slot).hit = true) :
    ∃ j : UInt64, j < 8 ∧ j ≠ slot ∧ (partnerOf data slot).base = orderAt j := by
  unfold partnerOf at h ⊢
  dsimp only at h ⊢
  split at h <;> rename_i a
  · split at h <;> rename_i b
    · split at h <;> rename_i c
      · simp only [a, b, c, ite_true]
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at b
        exact ⟨_, b.1, b.2, rfl⟩
      · cases h
    · cases h
  · cases h

/-! ### Safe and bounded -/

/-- An order below slot 8 lies inside a book. -/
theorem clearAt_fits (i : UInt64) (h : i < 8) (next : LeanSVM.Writes) (rest : Contract.Fits 896 next.words) :
    Contract.Fits 896 (clearAt (orderAt i) next).words := by
  have o := orderAt_toNat i h
  have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp h
  intro f member
  unfold clearAt Order.setAt at member
  simp [Order.setAt, Order.Put.writesAt, LeanSVM.Writes.put] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | member
  all_goals first
    | exact rest _ member
    | (simp only [UInt64.toNat_add, o, UInt64.reduceToNat]; (try rw [Nat.mod_eq_of_lt (by omega)]); omega)

/-- The cancel read succeeded: the slot is below 8 and the partner is the one of the book. -/
theorem cancel_read {x : Inputs (Fin 2)} {v : UInt64 × Partner}
    (h : cancelHandler.read.eval x = .ok v) :
    v.1 = (byteArrayRead x.ix 1).toUInt64 ∧ v.1 < 8 ∧ v.2 = partnerOf (x.acct 0).data v.1 ∧
      x.key 1 = byteArrayReadPubkey (x.acct 0).data 144 := by
  unfold cancelHandler at h
  dsimp only at h
  unfold byOwner at h
  query_ok [Query.argByteAt, Head.q.owner, partner_eval] at h
  obtain ⟨own, small, rfl⟩ := h
  exact ⟨rfl, small, rfl, own⟩

theorem cancel_safe : cancelHandler.toUpdateN.Safe := by
  refine cancelHandler.safe (tSpecs := fun _ => bookSpec) (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.tail _ (List.Mem.head _)) (fun _ => rfl) (fun _ => rfl)
    (fun x a slot b long sat apart read computed _ => ?_)
  obtain ⟨-, small, partnered, -⟩ := cancel_read read
  have same : b = a := by
    have : (Pure.pure a : Scalar (UInt64 × Partner)).eval = .ok b := computed
    exact (Except.ok.inj this).symm
  subst same
  change Contract.Fits 896 (appendWrites (whenWrites b.2.hit _) (clearAt (orderAt b.1))).words
  refine appendWrites_fits (whenWrites_fits fun hit => ?_) (clearAt_fits _ small _ (fun _ m => nomatch m))
  rw [partnered] at hit ⊢
  obtain ⟨j, lt, -, base⟩ := partnerOf_base _ _ hit
  have o := orderAt_toNat j lt
  have : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp lt
  rw [base]
  exact Order.setAt_fits _ _ _ (by omega) (by omega)

theorem cancelAll_safe : cancelAllHandler.toUpdateN.Safe := by
  refine cancelAllHandler.safe (tSpecs := fun _ => bookSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.tail _ (List.Mem.head _)) (fun _ => rfl) (fun _ => rfl)
    (fun x a slot b long sat apart read computed _ => ?_)
  change Contract.Fits 896 (Writes.putZeroWords 256 80 Writes.nil).words
  have every : ∀ f ∈ (Writes.putZeroWords 256 80 Writes.nil).words,
      f.1.toNat + 8 ≤ 896 := by decide
  exact every

theorem cancel_bounded : cancelHandler.toUpdateN.Bounded := by
  refine cancelHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [cancelHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, show 0 + 4 ≤ 896 by decide⟩
  · have size : UInt64.ofNat (x.acct 0).data.size = 896 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 896 rfl
    unfold cancelHandler byOwner
    refine bind_bounded _ _ x ?_ fun _ _ => ?_
    · refine bind_bounded _ _ x ?_ fun _ _ => trivial
      exact ⟨trivial, Head.fits_q.owner size (show 256 ≤ (896 : UInt64).toNat by decide)⟩
    refine bind_bounded _ _ x (show 1 + 1 ≤ x.ix.size from long) fun v eq => ?_
    refine bind_bounded _ _ x trivial fun _ checked => ?_
    have small : v.toUInt64 < 8 := by
      change (if _ then _ else _) = _ at checked
      split at checked
      · rename_i c; exact of_decide_eq_true c
      · cases checked
    exact bind_bounded _ _ x (partner_bounded _ small x size) fun _ _ => trivial

theorem cancelAll_bounded : cancelAllHandler.toUpdateN.Bounded := by
  refine cancelAllHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [cancelAllHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, show 0 + 4 ≤ 896 by decide⟩
  · have size : UInt64.ofNat (x.acct 0).data.size = 896 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 896 rfl
    unfold cancelAllHandler byOwner
    refine bind_bounded _ _ x ?_ fun _ _ => trivial
    exact ⟨trivial, Head.fits_q.owner size (show 256 ≤ (896 : UInt64).toNat by decide)⟩

/-! ### What the written words leave in the account -/

/-! ### Stores into one order, seen from every other part of the book -/

open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open LeanSVM.Verify.TypedRecord (Miss)
open Percolator.LimitBook.Audit

theorem store_miss (i : UInt64) (hi : i < 8) (ps : List Order.Put) (j n : Nat)
    (away : j + n ≤ 256 + 80 * i.toNat ∨ 256 + 80 * i.toNat + 80 ≤ j) :
    Miss (Order.setAt (orderAt i) ps).words j n := by
  have o := orderAt_toNat i hi
  have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  exact Order.setAt_miss _ _ _ _ (by omega) (by omega)

/-- Stores into order `i` leave order `k` as it was. -/
theorem order_other (data : ByteArray) (i k : UInt64) (hi : i < 8) (hk : k < 8) (ne : k ≠ i)
    (ps : List Order.Put) :
    at_ (applyWordsBytes data (Order.setAt (orderAt i) ps).words) (orderAt k) = at_ data (orderAt k) := by
  have o := orderAt_toNat k hk
  have : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hk
  have : k.toNat ≠ i.toNat := fun h => ne (UInt64.toNat_inj.mp h)
  exact Order.readBytesAt_outside _ _ _ (by omega) (store_miss i hi ps _ _ (by omega))

/-- Stores into order `i` leave the marker, the head and the quotes as they were. -/
theorem outside_orders (data : ByteArray) (i : UInt64) (hi : i < 8) (ps : List Order.Put) :
    let new := applyWordsBytes data (Order.setAt (orderAt i) ps).words
    byteArrayReadU32 new 0 = byteArrayReadU32 data 0 ∧ (view new).head = (view data).head ∧
      ∀ j < 8, (view new).quote j = (view data).quote j := by
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · exact TypedRecord.read32_miss _ _ _ (store_miss i hi ps _ _ (by omega))
  · exact Head.readBytesAt_outside _ _ _ (by decide)
      (store_miss i hi ps _ _ (by rw [UInt64.toNat_zero]; omega))
  · have at16 : (16 + 16 * UInt64.ofNat j).toNat = 16 + 16 * j := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
      simp only [UInt64.reduceToNat]
      omega
    exact Quote.readBytesAt_outside _ _ _ (by rw [at16]; omega)
      (store_miss i hi ps _ _ (by rw [at16]; omega))

theorem view_order (data : ByteArray) (k : Nat) : (view data).order k = at_ data (orderAt (UInt64.ofNat k)) := rfl

theorem clearAt_words (base : UInt64) (next : LeanSVM.Writes) :
    (clearAt base next).words = (clearAt base).words ++ next.words := rfl

/-- The stores that empty the orders `slots`. -/
def clears : List UInt64 → Contract.Words
  | [] => []
  | i :: rest => (clearAt (orderAt i)).words ++ clears rest

theorem clear_self (data : ByteArray) (size : data.size = 896) (i : UInt64) (hi : i < 8) :
    at_ (applyWordsBytes data (clearAt (orderAt i)).words) (orderAt i) = empty := by
  have o := orderAt_toNat i hi
  have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  unfold clearAt at_
  rw [Order.readBytesAt_setAt _ _ _ (by omega) (by omega)]
  rfl

/-- Emptying `slots` empties them and keeps everything else. -/
theorem clears_spec (data : ByteArray) (size : data.size = 896) (slots : List UInt64) (small : ∀ i ∈ slots, i < 8) :
    let new := applyWordsBytes data (clears slots)
    byteArrayReadU32 new 0 = byteArrayReadU32 data 0 ∧ (view new).head = (view data).head ∧
      (∀ j < 8, (view new).quote j = (view data).quote j) ∧
      ∀ k : UInt64, k < 8 → at_ new (orderAt k) = if k ∈ slots then empty else at_ data (orderAt k) := by
  induction slots generalizing data with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons i rest ih =>
    have hi := small i (List.Mem.head _)
    dsimp only
    rw [clears, DslLifecycle.applyWordsBytes_append]
    obtain ⟨marker, head, quote, orders⟩ := ih (applyWordsBytes data (clearAt (orderAt i)).words)
      (by rw [DslLifecycle.applyWordsBytes_size]; exact size) (fun k m => small k (List.Mem.tail _ m))
    obtain ⟨m0, h0, q0⟩ := outside_orders data i hi
      [.word0 0 0 0 0 0 0 0 0, .market 0, .limit 0, .trigger 0, .remaining 0, .expiry 0, .param 0,
        .lastFill 0, .unused1 0, .unused2 0]
    refine ⟨marker.trans m0, head.trans h0, fun j hj => (quote j hj).trans (q0 j hj), fun k hk => ?_⟩
    rw [orders k hk]
    by_cases later : k ∈ rest
    · simp [later]
    by_cases same : k = i
    · subst same
      simp [later, clear_self data size k hk]
    · have kept := order_other data i k hi hk same [.word0 0 0 0 0 0 0 0 0, .market 0, .limit 0, .trigger 0,
        .remaining 0, .expiry 0, .param 0, .lastFill 0, .unused1 0, .unused2 0]
      simp only [later, same, List.mem_cons, or_self, ite_false]
      exact kept

def allSlots : List UInt64 := (List.range 8).map UInt64.ofNat

theorem allSlots_small : ∀ i ∈ allSlots, i < 8 := by
  intro i m
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp m
  have : j < 8 := List.mem_range.mp hj
  exact UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact this)

theorem cancelAll_effect (data : ByteArray) (size : data.size = 896) :
    OnlyOrders data (applyWordsBytes data (clears allSlots)) (fun _ => empty) := by
  obtain ⟨marker, head, quote, orders⟩ := clears_spec data size allSlots allSlots_small
  refine ⟨marker, head, quote, fun k hk => ?_⟩
  have small : UInt64.ofNat k < 8 := UInt64.lt_iff_toNat_lt.mpr (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hk)
  rw [view_order, orders _ small]
  have every : ∀ j < 8, UInt64.ofNat j ∈ allSlots := by
    intro j hj
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  simp only [every k hk, ite_true]

/-- What `partnerOf` finds is what `removed` unlinks. -/
theorem linkedBack_partner (data : ByteArray) (slot : UInt64) (_small : slot < 8) :
    linkedBack (view data).order slot.toNat =
      if (partnerOf data slot).hit then some (at_ data (orderAt slot)).link.toNat else none := by
  have at_slot : (view data).order slot.toNat = at_ data (orderAt slot) := by
    rw [view_order, UInt64.ofNat_toNat]
  unfold linkedBack partnerOf
  dsimp only
  rw [at_slot]
  generalize o : at_ data (orderAt slot) = first
  have link : first.link.toUInt64.toNat = first.link.toNat := UInt8.toNat_toUInt64 _
  have at_link : (view data).order first.link.toNat = at_ data (orderAt first.link.toUInt64) := by
    rw [view_order, ← link, UInt64.ofNat_toNat]
  rw [at_link]
  have lt8 : first.link.toUInt64 < 8 ↔ first.link.toNat < 8 := by rw [UInt64.lt_iff_toNat_lt, link]; rfl
  have ne : first.link.toUInt64 ≠ slot ↔ first.link.toNat ≠ slot.toNat := by
    rw [← link]; exact not_congr UInt64.toNat_inj.symm
  have back : ∀ b : UInt8, b.toUInt64 = slot ↔ b.toNat = slot.toNat := by
    intro b
    rw [← UInt8.toNat_toUInt64]; exact UInt64.toNat_inj.symm
  by_cases a : first.active = 0
  · simp [a, noPartner]
  by_cases b : first.link.toNat < 8 ∧ first.link.toNat ≠ slot.toNat
  · have b1 : (decide (first.link.toUInt64 < 8) && first.link.toUInt64 != slot) = true := by
      simp [lt8.mpr b.1, ne.mpr b.2]
    by_cases c : (at_ data (orderAt first.link.toUInt64)).active ≠ 0 ∧
        (at_ data (orderAt first.link.toUInt64)).link.toNat = slot.toNat
    · have c1 : ((at_ data (orderAt first.link.toUInt64)).active != 0 &&
          (at_ data (orderAt first.link.toUInt64)).link.toUInt64 == slot) = true := by
        simp [c.1, (back _).mpr c.2]
      simp [a, b, c, b1, c1]
    · have c1 : ¬((at_ data (orderAt first.link.toUInt64)).active != 0 &&
          (at_ data (orderAt first.link.toUInt64)).link.toUInt64 == slot) = true := by
        simpa [back] using c
      rw [ite_eq_right (fun h => c ⟨h.2.2.2.1, h.2.2.2.2⟩)]
      simp [a, b1, c1, noPartner]
  · have b1 : ¬(decide (first.link.toUInt64 < 8) && first.link.toUInt64 != slot) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, lt8, ne]; exact b
    rw [ite_eq_right (fun h => b ⟨h.2.1, h.2.2.1⟩)]
    simp [a, b1, noPartner]

theorem cancel_effect (data : ByteArray) (size : data.size = 896) (slot : UInt64) (small : slot < 8) :
    let p := partnerOf data slot
    OnlyOrders data
      (applyWordsBytes data
        ((appendWrites (whenWrites p.hit
            (Order.setAt p.base [.word0 p.active p.kind p.buys p.flags 0xFF p.reserved1 p.reserved2 p.reserved3]))
          (clearAt (orderAt slot))).words))
      (removed (view data).order slot.toNat) := by
  dsimp only
  rw [appendWrites_words, DslLifecycle.applyWordsBytes_append]
  have slot8 : slot.toNat < 8 := UInt64.lt_iff_toNat_lt.mp small
  have key : ∀ k < 8, UInt64.ofNat k < 8 ∧ (UInt64.ofNat k).toNat = k := by
    intro k hk
    have e : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact ⟨UInt64.lt_iff_toNat_lt.mpr (by rw [e]; exact hk), e⟩
  have linked := linkedBack_partner data slot small
  cases hit : (partnerOf data slot).hit with
  | false =>
    rw [hit] at linked
    simp only [whenWrites_words_false, DslLifecycle.applyWordsBytes]
    obtain ⟨marker, head, quote, orders⟩ := clears_spec data size [slot] (by simpa using small)
    simp only [clears, List.append_nil] at marker head quote orders
    refine ⟨marker, head, quote, fun k hk => ?_⟩
    obtain ⟨k8, kn⟩ := key k hk
    rw [view_order, orders _ k8]
    unfold removed
    simp only [linked, Bool.false_eq_true, ite_false, Percolator.LimitBook.Audit.set, List.mem_singleton]
    by_cases same : k = slot.toNat
    · subst same
      simp [UInt64.ofNat_toNat]
    · have : UInt64.ofNat k ≠ slot := fun h => same (by rw [← h, kn])
      simp [same, this, view_order]
  | true =>
    rw [hit] at linked
    obtain ⟨j, j8, jne, base⟩ := partnerOf_base data slot hit
    have jn : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp j8
    have facts : j = (at_ data (orderAt slot)).link.toUInt64 ∧
        partnerOf data slot = ⟨true, orderAt j, (at_ data (orderAt j)).active, (at_ data (orderAt j)).kind,
          (at_ data (orderAt j)).buys, (at_ data (orderAt j)).flags, (at_ data (orderAt j)).reserved1,
          (at_ data (orderAt j)).reserved2, (at_ data (orderAt j)).reserved3⟩ := by
      have same : (partnerOf data slot).base = orderAt (at_ data (orderAt slot)).link.toUInt64 ∧
          (at_ data (orderAt slot)).link.toUInt64 < 8 ∧
          partnerOf data slot = ⟨true, orderAt (at_ data (orderAt slot)).link.toUInt64,
            (at_ data (orderAt (at_ data (orderAt slot)).link.toUInt64)).active,
            (at_ data (orderAt (at_ data (orderAt slot)).link.toUInt64)).kind,
            (at_ data (orderAt (at_ data (orderAt slot)).link.toUInt64)).buys,
            (at_ data (orderAt (at_ data (orderAt slot)).link.toUInt64)).flags,
            (at_ data (orderAt (at_ data (orderAt slot)).link.toUInt64)).reserved1,
            (at_ data (orderAt (at_ data (orderAt slot)).link.toUInt64)).reserved2,
            (at_ data (orderAt (at_ data (orderAt slot)).link.toUInt64)).reserved3⟩ := by
        unfold partnerOf at hit ⊢
        dsimp only at hit ⊢
        split at hit <;> rename_i a
        · split at hit <;> rename_i b
          · split at hit <;> rename_i c
            · simp only [a, b, c, ite_true]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at b
              exact ⟨trivial, b.1, trivial⟩
            · cases hit
          · cases hit
        · cases hit
      obtain ⟨b, lt, all⟩ := same
      have eq : j = (at_ data (orderAt slot)).link.toUInt64 := by
        apply UInt64.toNat_inj.mp
        have h := congrArg UInt64.toNat (base.symm.trans b)
        rw [orderAt_toNat _ j8, orderAt_toNat _ lt] at h
        omega
      exact ⟨eq, eq ▸ all⟩
    obtain ⟨link, p⟩ := facts
    have linkNat : (at_ data (orderAt slot)).link.toNat = j.toNat := by rw [link, UInt8.toNat_toUInt64]
    rw [p]
    simp only [whenWrites_words_true]
    let w : List Order.Put := [.word0 (at_ data (orderAt j)).active (at_ data (orderAt j)).kind
      (at_ data (orderAt j)).buys (at_ data (orderAt j)).flags 0xFF (at_ data (orderAt j)).reserved1
      (at_ data (orderAt j)).reserved2 (at_ data (orderAt j)).reserved3]
    change OnlyOrders data
      (applyWordsBytes (applyWordsBytes data (Order.setAt (orderAt j) w).words) (clearAt (orderAt slot)).words) _
    obtain ⟨m1, h1, q1⟩ := outside_orders data j j8 w
    obtain ⟨marker, head, quote, orders⟩ := clears_spec (applyWordsBytes data (Order.setAt (orderAt j) w).words)
      (by rw [DslLifecycle.applyWordsBytes_size]; exact size) [slot] (by simpa using small)
    simp only [clears, List.append_nil] at marker head quote orders
    refine ⟨marker.trans m1, head.trans h1, fun i hi => (quote i hi).trans (q1 i hi), fun k hk => ?_⟩
    obtain ⟨k8, kn⟩ := key k hk
    rw [view_order, orders _ k8]
    unfold removed
    rw [ite_eq_left rfl] at linked
    simp only [linked, linkNat, Percolator.LimitBook.Audit.set, List.mem_singleton]
    by_cases same : k = slot.toNat
    · subst same
      simp [UInt64.ofNat_toNat]
    have ks : UInt64.ofNat k ≠ slot := fun h => same (by rw [← h, kn])
    rw [ite_eq_right ks, ite_eq_right same]
    by_cases partnered : k = j.toNat
    · rw [ite_eq_left partnered]
      have kj : UInt64.ofNat k = j := by rw [partnered, UInt64.ofNat_toNat]
      have was : (view data).order j.toNat = at_ data (orderAt j) := by rw [view_order, UInt64.ofNat_toNat]
      rw [kj, was]
      unfold at_
      rw [Order.readBytesAt_setAt _ _ _ (by rw [orderAt_toNat j j8]; omega) (by omega)]
      rfl
    · rw [ite_eq_right partnered, view_order]
      exact order_other data j _ j8 k8 (fun h => partnered (by rw [← h, kn])) w

/-! ### The table -/

theorem table : entry = CheckedDispatch.dispatchRows rows PErr.invalidInstruction := rfl
theorem unique : (rows.map Prod.fst).Nodup := by decide

theorem cancelEntry_eq : cancelEntry = Handler.entry (fun _ => cancelHandler) getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _
theorem cancelAllEntry_eq :
    cancelAllEntry = Handler.entry (fun _ => cancelAllHandler) getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem cancel_row : ((3 : UInt8), CheckedDispatch.exactly 2
    (Handler.entry (fun _ => cancelHandler) getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← cancelEntry_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
theorem cancelAll_row : ((4 : UInt8), CheckedDispatch.exactly 2
    (Handler.entry (fun _ => cancelAllHandler) getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← cancelAllEntry_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

/-! ### Ops 3 and 4: success means allowed, with its effect, and allowed means success -/

/-- The specs of the two cancel calls, in the words of the promise. -/
theorem owner_specs (x : Query.Inputs (Fin 2)) {entryPoint : Ptr → SolanaM Unit} {op : UInt8}
    (d : Attempt entryPoint op 2) (same : x = d.inputs) :
    (∀ p ∈ cancelAllHandler.specs, p.2.Sat x p.1) ↔
      d.key 1 ∈ d.sg ∧ metaIsWritable d.metas (d.key 0) = true ∧
        IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid bookSize Head.marker := by
  subst same
  have one : signerSpec.Sat d.inputs (1 : Fin 2) ↔ d.key 1 ∈ d.sg := by
    refine (d.sat_plain 1 _ rfl rfl rfl rfl rfl).trans ⟨fun h => h.2 rfl, fun h => ⟨fun w => ?_, fun _ => h⟩⟩
    cases w
  have two : bookSpec.Sat d.inputs (0 : Fin 2) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid bookSize Head.marker := by
    refine (d.sat_record 0 bookSpec rfl rfl rfl rfl (UInt64.le_refl _)).trans
      ⟨fun h => ⟨h.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, fun s => ?_, h.2⟩⟩
    cases s
  simp only [cancelAllHandler, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    one, two]

theorem cancel_both (d : Audit.Cancel) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key] := by
  have met := d.met (fun _ => cancelHandler) table cancel_row cancel_safe cancel_bounded ok (by decide) unique
  have long := long_of_ok d (fun _ => cancelHandler) table cancel_row cancel_safe cancel_bounded ok (by decide) unique
  obtain ⟨count, distinct, specs, v, new, read, computed⟩ := met
  obtain ⟨slotIs, small, partnered, own⟩ := cancel_read read
  have facts := (owner_specs _ d rfl).mp specs
  obtain ⟨signs, writes, live, owned, size, tagged⟩ := facts
  have same : new = v := by
    have : (Pure.pure v : Scalar (UInt64 × Partner)).eval = .ok new := computed
    exact (Except.ok.inj this).symm
  subst same
  have slotNat : new.1.toNat = d.slot := by rw [slotIs]; exact UInt8.toNat_toUInt64 _
  have ran := d.row table cancel_row ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (by decide)
  obtain ⟨_, v', new', _, sat', read', computed', _, _, wrote⟩ :=
    Handler.ran_quiet (fun _ => cancelHandler) cancel_safe cancel_bounded (fun _ _ _ _ => rfl) d.fits ran (by decide)
  have vv : v' = new := Except.ok.inj (read'.symm.trans read)
  subst vv
  have nn : new' = v' := by
    have : (Pure.pure v' : Scalar (UInt64 × Partner)).eval = .ok new' := computed'
    exact (Except.ok.inj this).symm
  subst nn
  have listed : (d.key 0, (cancelHandler.fields 0 new' d.c.slot new').words) ∈
      List.ofFn fun i : Fin 1 => (d.key (cancelHandler.targets i), (cancelHandler.fields i new' d.c.slot new').words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have data := d.newData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have only := d.onlyData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have others : d.OnlyChanges [d.key 0] := by
    refine d.onlyChanges wrote (fun p member => ?_) (fun _ m => nomatch m)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact List.mem_singleton.mpr rfl
  refine ⟨⟨count, distinct, long, ⟨signs, writes, ⟨live, owned, size, tagged⟩, own.symm⟩, ?_⟩, ?_, only, others⟩
  · rw [← slotNat]; exact UInt64.lt_iff_toNat_lt.mp small
  · have bytes : d.book.new.data = DslLifecycle.applyWordsBytes d.book.old.data
        (cancelHandler.fields 0 new' d.c.slot new').words := by
      have := congrArg ChainAcct.data data
      exact this.trans (afterWrites_data _ _)
    show OnlyOrders d.book.old.data d.book.new.data _
    rw [bytes, ← slotNat]
    have p : new'.2 = partnerOf d.book.old.data new'.1 := partnered
    have effect := cancel_effect d.book.old.data size new'.1 small
    dsimp only at effect
    rw [← p] at effect
    exact effect

theorem cancel_works (d : Audit.Cancel) (al : d.Allowed) : d.ok := by
  obtain ⟨count, distinct, long, ⟨signs, writes, ⟨live, owned, size, tagged⟩, own⟩, slotSmall⟩ := al
  refine d.meets (fun _ => cancelHandler) table cancel_row cancel_safe cancel_bounded (fun _ _ _ => rfl)
    (fun _ m => nomatch m) long ?_ (by decide) unique
  refine ⟨count, distinct, (owner_specs _ d rfl).mpr ⟨signs, writes, live, owned, size, tagged⟩, ?_⟩
  have small : (byteArrayRead d.ix 1).toUInt64 < 8 := UInt64.lt_iff_toNat_lt.mpr (by
    rw [UInt8.toNat_toUInt64]; exact slotSmall)
  let v : UInt64 × Partner :=
    ((byteArrayRead d.ix 1).toUInt64, partnerOf (d.c.acctOrEmpty (d.key 0)).data (byteArrayRead d.ix 1).toUInt64)
  refine ⟨v, v, ?_, rfl⟩
  unfold cancelHandler byOwner
  dsimp only
  query_ok [Query.argByteAt, Head.q.owner, partner_eval]
  exact ⟨own.symm, small, rfl⟩

theorem cancelAll_words :
    (Writes.putZeroWords 256 80 Writes.nil).words = clears allSlots := by
  decide

theorem cancelAll_both (d : Audit.CancelAll) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key] := by
  have met := d.met (fun _ => cancelAllHandler) table cancelAll_row cancelAll_safe cancelAll_bounded ok (by decide)
    unique
  obtain ⟨count, distinct, specs, v, new, read, -⟩ := met
  obtain ⟨signs, writes, live, owned, size, tagged⟩ := (owner_specs _ d rfl).mp specs
  have own : d.key 1 = byteArrayReadPubkey (d.c.acctOrEmpty (d.key 0)).data 144 := by
    unfold cancelAllHandler byOwner at read
    dsimp only at read
    query_ok [Head.q.owner] at read
    exact read
  have ran := d.row table cancelAll_row ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (by decide)
  obtain ⟨_, v', new', _, -, -, -, -, -, wrote⟩ := Handler.ran_quiet (fun _ => cancelAllHandler) cancelAll_safe
    cancelAll_bounded (fun _ _ _ _ => rfl) d.fits ran (by decide)
  have listed : (d.key 0, (cancelAllHandler.fields 0 v' d.c.slot new').words) ∈
      List.ofFn fun i : Fin 1 =>
        (d.key (cancelAllHandler.targets i), (cancelAllHandler.fields i v' d.c.slot new').words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have data := d.newData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have only := d.onlyData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have others : d.OnlyChanges [d.key 0] := by
    refine d.onlyChanges wrote (fun p member => ?_) (fun _ m => nomatch m)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact List.mem_singleton.mpr rfl
  refine ⟨⟨count, distinct, signs, writes, ⟨live, owned, size, tagged⟩, own.symm⟩, ?_, only, others⟩
  have bytes : d.book.new.data = DslLifecycle.applyWordsBytes d.book.old.data (clears allSlots) := by
    rw [← cancelAll_words]
    exact (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  show OnlyOrders d.book.old.data d.book.new.data _
  rw [bytes]
  exact cancelAll_effect d.book.old.data size

theorem cancelAll_works (d : Audit.CancelAll) (al : d.Allowed) : d.ok := by
  obtain ⟨count, distinct, signs, writes, ⟨live, owned, size, tagged⟩, own⟩ := al
  refine d.meets (fun _ => cancelAllHandler) table cancelAll_row cancelAll_safe cancelAll_bounded (fun _ _ _ => rfl)
    (fun _ m => nomatch m) (Nat.zero_le _) ?_ (by decide) unique
  refine ⟨count, distinct, (owner_specs _ d rfl).mpr ⟨signs, writes, live, owned, size, tagged⟩, (), (), ?_, rfl⟩
  unfold cancelAllHandler byOwner
  dsimp only
  query_ok [Head.q.owner]
  exact own.symm

/-! ### Op 0 -/

theorem initEntry_eq : initEntry = Handler.entry (fun _ => initHandler) getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem init_row : ((0 : UInt8), CheckedDispatch.exactly 4
    (Handler.entry (fun _ => initHandler) getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← initEntry_eq]
  exact List.Mem.head _

/-- The words `InitBook` stores, in order: the quotes, the orders, the head. -/
theorem init_words (r : Pubkey × Pubkey × Pubkey) (slot : UInt64) (i : Fin 1) :
    (initHandler.fields i r slot r).words =
      Writes.zeroWordList 16 16 [] ++ (Writes.zeroWordList 256 80 [] ++ (Head.init
        { status := 0, seq := 0, owner := r.1, percolatorProg := r.2.1, dex := r.2.2, unused1 := 0,
          unused2 := 0 }).words) := rfl

theorem init_safe : initHandler.toUpdateN.Safe := by
  refine initHandler.safe (tSpecs := fun _ => freshSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun x a slot b long sat apart read computed i => ?_)
  have same : b = a := by
    have : (Pure.pure a : Scalar (Pubkey × Pubkey × Pubkey)).eval = .ok b := computed
    exact (Except.ok.inj this).symm
  subst same
  change Contract.Fits 896 _
  rw [init_words]
  intro f member
  rcases List.mem_append.mp member with m | member
  · exact (show ∀ f ∈ Writes.zeroWordList 16 16 [], f.1.toNat + 8 ≤ 896 by decide) f m
  rcases List.mem_append.mp member with m | m
  · exact (show ∀ f ∈ Writes.zeroWordList 256 80 [], f.1.toNat + 8 ≤ 896 by decide) f m
  · simp [Head.init, Head.set, Head.Put.writes, LeanSVM.Writes.put, LeanSVM.Writes.nil] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp

theorem init_bounded : initHandler.toUpdateN.Bounded := by
  refine initHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [initHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 896 by decide⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, show 0 + 4 ≤ (Rec.Dex.size).toNat by decide⟩
  · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩

/-- The words of the quotes, split at quote `j`. -/
theorem quote_words : ∀ j < 8, Writes.zeroWordList 16 16 [] =
    Writes.zeroWordList 16 (2 * j) [] ++ ((Quote.setAt (16 + 16 * UInt64.ofNat j) [.price 0, .qty 0]).words ++
      Writes.zeroWordList (32 + 16 * UInt64.ofNat j) (14 - 2 * j) []) := by decide

theorem quote_zero (data : ByteArray) (size : data.size = 896) (j : Nat) (hj : j < 8) :
    Quote.readBytesAt (DslLifecycle.applyWordsBytes data (Writes.zeroWordList 16 16 [])) (16 + 16 * UInt64.ofNat j) =
      Quote.readBytesAt ByteArray.empty 0 := by
  have at16 : (16 + 16 * UInt64.ofNat j).toNat = 16 + 16 * j := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
    simp only [UInt64.reduceToNat]
    omega
  have after : ∀ j < 8, Miss (Writes.zeroWordList (32 + 16 * UInt64.ofNat j) (14 - 2 * j) []) (16 + 16 * j) 16 := by
    unfold TypedRecord.Miss
    decide
  rw [quote_words j hj, DslLifecycle.applyWordsBytes_append, DslLifecycle.applyWordsBytes_append,
    Quote.readBytesAt_outside _ _ _ (by rw [at16]; omega) (by rw [at16]; exact after j hj),
    Quote.readBytesAt_setAt _ _ _ (by rw [DslLifecycle.applyWordsBytes_size, at16]; omega)
      (by rw [DslLifecycle.applyWordsBytes_size]; omega)]
  rfl

theorem order_words : Writes.zeroWordList 256 80 [] = clears allSlots := by decide

/-- The head's words stay below byte 256 and leave bytes 16 to 143 alone. -/
theorem head_miss (r : Head) (j n : Nat) (away : (16 ≤ j ∧ j + n ≤ 144) ∨ 256 ≤ j) : Miss r.init.words j n := by
  intro w m
  simp [Head.init, Head.set, Head.Put.writes, LeanSVM.Writes.put, LeanSVM.Writes.nil] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> omega

theorem init_effect (data : ByteArray) (size : data.size = 896) (owner prog dex : Pubkey) :
    let new := DslLifecycle.applyWordsBytes data (Writes.zeroWordList 16 16 [] ++ (Writes.zeroWordList 256 80 [] ++
      (Head.init { status := 0, seq := 0, owner := owner, percolatorProg := prog, dex := dex, unused1 := 0,
                   unused2 := 0 }).words))
    byteArrayReadU32 new 0 = Head.marker ∧
    (view new).head = { Head.readBytesAt ByteArray.empty 0 with
      owner := owner, percolatorProg := prog, dex := dex } ∧
    (∀ i < 8, (view new).order i = empty) ∧ (∀ j < 8, (view new).quote j = Quote.readBytesAt ByteArray.empty 0) := by
  intro new
  let r : Head := { status := 0, seq := 0, owner := owner, percolatorProg := prog, dex := dex, unused1 := 0,
                    unused2 := 0 }
  let q := DslLifecycle.applyWordsBytes data (Writes.zeroWordList 16 16 [])
  let o := DslLifecycle.applyWordsBytes q (Writes.zeroWordList 256 80 [])
  have eq : new = DslLifecycle.applyWordsBytes o r.init.words := by
    simp only [new, o, q, r, DslLifecycle.applyWordsBytes_append]
  have qsize : q.size = 896 := by simp only [q, DslLifecycle.applyWordsBytes_size, size]
  have osize : o.size = 896 := by simp only [o, DslLifecycle.applyWordsBytes_size, qsize]
  refine ⟨?_, ?_, fun i hi => ?_, fun j hj => ?_⟩
  · rw [eq]; exact Head.init_marker o r (by omega)
  · rw [eq]
    show Head.readBytes _ = _
    rw [Head.readBytes_init o r (by omega)]
    rfl
  · have iNat : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    have small : UInt64.ofNat i < 8 := UInt64.lt_iff_toNat_lt.mpr (by rw [iNat]; exact hi)
    have at_i := orderAt_toNat _ small
    rw [iNat] at at_i
    have every : UInt64.ofNat i ∈ allSlots := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    rw [view_order, eq]
    refine (Order.readBytesAt_outside _ _ _ (by omega) (head_miss r _ _ (Or.inr (by omega)))).trans ?_
    obtain ⟨-, -, -, orders⟩ := clears_spec q qsize allSlots allSlots_small
    have := orders _ small
    rw [← order_words] at this
    simp only [every, ite_true] at this
    exact this
  · have at16 : (16 + 16 * UInt64.ofNat j).toNat = 16 + 16 * j := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
      simp only [UInt64.reduceToNat]
      omega
    have low : ∀ f ∈ Writes.zeroWordList 256 80 [], 256 ≤ f.1.toNat := by decide
    change Quote.readBytesAt new (16 + 16 * UInt64.ofNat j) = _
    rw [eq, Quote.readBytesAt_outside _ _ _ (by rw [at16]; omega)
        (head_miss r _ _ (Or.inl (by rw [at16]; omega))),
      Quote.readBytesAt_outside _ _ _ (by rw [at16]; omega)
        (fun w m => Or.inr (by have := low w m; rw [at16]; omega))]
    exact quote_zero data size j hj

/-- The check of the DEX account, in the words of the promise. -/
theorem dex_sat (d : Audit.Init) :
    dexSpec.Sat d.inputs (3 : Fin 4) ↔
      IsRecord (d.c.acctOrEmpty (d.key 3)) (d.key 2) Rec.Dex.size Rec.Dex.marker := by
  have small : (d.c.acctOrEmpty (d.key 3)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[3]'(Nat.lt_of_lt_of_le (by decide) d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have sized : UInt64.ofNat (d.c.acctOrEmpty (d.key 3)).data.size = Rec.Dex.size ↔
      (d.c.acctOrEmpty (d.key 3)).data.size = Rec.Dex.size.toNat := by
    constructor
    · intro e
      rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    · intro e
      rw [e, UInt64.ofNat_toNat]
  constructor
  · intro s
    have live := s.lamports rfl
    exact ⟨live, s.owner, sized.mp (s.exactSize _ rfl), s.tag 0 _ rfl⟩
  · rintro ⟨live, owned, len, tagged⟩
    refine ⟨fun w => ?_, fun f => ?_, owned, fun _ => ?_, fun off v e => ?_, fun off v e => ?_, fun _ => live,
      fun m e => ?_⟩
    · cases w
    · cases f
    · change Rec.Dex.size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key 3)).data.size
      rw [sized.mpr len]
      exact UInt64.le_refl _
    · cases e
    · cases e
      exact tagged
    · cases e
      exact sized.mpr len

theorem init_specs (d : Audit.Init) :
    (∀ p ∈ initHandler.specs, p.2.Sat d.inputs p.1) ↔
      (metaIsWritable d.metas (d.key 0) = true ∧ d.key 0 ∈ d.sg ∧
        IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid bookSize 0) ∧ d.key 1 ∈ d.sg ∧
        IsRecord (d.c.acctOrEmpty (d.key 3)) (d.key 2) Rec.Dex.size Rec.Dex.marker := by
  have zero : freshSpec.Sat d.inputs (0 : Fin 4) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ d.key 0 ∈ d.sg ∧
        IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid bookSize 0 := by
    refine (d.sat_record 0 freshSpec rfl rfl rfl rfl (UInt64.le_refl _)).trans
      ⟨fun h => ⟨h.1 rfl, h.2.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, fun _ => h.2.1, h.2.2⟩⟩
  have one : signerSpec.Sat d.inputs (1 : Fin 4) ↔ d.key 1 ∈ d.sg := by
    refine (d.sat_plain 1 _ rfl rfl rfl rfl rfl).trans ⟨fun h => h.2 rfl, fun h => ⟨fun w => ?_, fun _ => h⟩⟩
    cases w
  simp only [initHandler, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, zero, one,
    dex_sat]

theorem init_both (d : Audit.Init) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key] := by
  have met := d.met (fun _ => initHandler) table init_row init_safe init_bounded ok (by decide) unique
  obtain ⟨count, distinct, specs, -⟩ := met
  obtain ⟨⟨writes, signs, live, owned, size, tagged⟩, ownerSigns, dex⟩ := (init_specs d).mp specs
  have ran := d.row table init_row ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (by decide)
  obtain ⟨_, v, new, _, -, read, computed, -, -, wrote⟩ := Handler.ran_quiet (fun _ => initHandler) init_safe
    init_bounded (fun _ _ _ _ => rfl) d.fits ran (by decide)
  have same : new = v := by
    have : (Pure.pure v : Scalar (Pubkey × Pubkey × Pubkey)).eval = .ok new := computed
    exact (Except.ok.inj this).symm
  subst same
  have keys : new = (d.key 1, d.key 2, d.key 3) := (Except.ok.inj read).symm
  have listed : (d.key 0, (initHandler.fields 0 new d.c.slot new).words) ∈
      List.ofFn fun i : Fin 1 => (d.key (initHandler.targets i), (initHandler.fields i new d.c.slot new).words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have data := d.newData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have only := d.onlyData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have others : d.OnlyChanges [d.key 0] := by
    refine d.onlyChanges wrote (fun p member => ?_) (fun _ m => nomatch m)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact List.mem_singleton.mpr rfl
  refine ⟨⟨count, distinct, signs, ownerSigns, writes, ⟨live, owned, size, tagged⟩, dex⟩, ?_, only, others⟩
  have bytes : d.book.new.data = DslLifecycle.applyWordsBytes d.book.old.data
      (initHandler.fields 0 new d.c.slot new).words :=
    (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  have effect := init_effect d.book.old.data size (d.key 1) (d.key 2) (d.key 3)
  rw [init_words, keys] at bytes
  unfold Audit.Init.Effect
  dsimp only
  rw [bytes]
  exact effect

theorem init_works (d : Audit.Init) (al : d.Allowed) : d.ok := by
  obtain ⟨count, distinct, signs, ownerSigns, writes, ⟨live, owned, size, tagged⟩, dex⟩ := al
  refine d.meets (fun _ => initHandler) table init_row init_safe init_bounded (fun _ _ _ => rfl)
    (fun _ m => nomatch m) (Nat.zero_le _) ?_ (by decide) unique
  refine ⟨count, distinct, (init_specs d).mpr ⟨⟨writes, signs, live, owned, size, tagged⟩, ownerSigns, dex⟩,
    (d.key 1, d.key 2, d.key 3), (d.key 1, d.key 2, d.key 3), rfl, rfl⟩

/-! ### The number of accounts -/

theorem init_exactly : Audit.Init.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table init_row h unique)
theorem cancel_exactly : Audit.Cancel.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table cancel_row h unique)
theorem cancelAll_exactly : Audit.CancelAll.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table cancelAll_row h unique)

/-! ### Op 5 -/

theorem crankEntry_eq : crankEntry = Handler.entry (fun _ => crankHandler) getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem crank_row : ((5 : UInt8), CheckedDispatch.exactly 2
    (Handler.entry (fun _ => crankHandler) getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← crankEntry_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

theorem fit_in {ι : Type} {x : Inputs ι} {i : ι} {off : UInt64} {w : Nat} {n : UInt64}
    (size : UInt64.ofNat (x.acct i).data.size = n) (h : off.toNat + w ≤ n.toNat) : Fits x i off w := by
  unfold Fits AccountRegion.fits
  rw [size]
  exact h

/-- An order of the book starts 80 bytes apart from the next and ends inside the book. -/
theorem order_room (i : UInt64) (small : i < 8) : (orderAt i).toNat + 80 ≤ (896 : UInt64).toNat := by
  have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp small
  rw [orderAt_toNat i small, show (896 : UInt64).toNat = 896 from rfl]; omega

/-- What the crank read gives, when it succeeds. -/
def seenOf (x : Inputs (Fin 2)) : Seen :=
  let base := orderAt (byteArrayRead x.ix 1).toUInt64
  { base := base, buys := byteArrayRead (x.acct 0).data (base + 2).toNat,
    trigger := byteArrayReadU64 (x.acct 0).data (base + 24).toNat,
    mark := byteArrayReadU64 (x.acct 1).data Rec.Market.markPriceOff.toNat,
    priced := byteArrayReadU64 (x.acct 1).data Rec.Market.lastOracleSlotOff.toNat,
    stale := byteArrayReadU64 (x.acct 1).data Rec.Market.maxStalenessOff.toNat }

/-- The checks of the crank's read. -/
def Crankable (x : Inputs (Fin 2)) : Prop :=
  let slot := (byteArrayRead x.ix 1).toUInt64
  let base := orderAt slot
  (x.acct 1).lamports ≠ 0 ∧ (x.acct 1).owner = byteArrayReadPubkey (x.acct 0).data 176 ∧
  byteArrayReadPubkey (x.acct 1).data Rec.Market.dexOff.toNat = byteArrayReadPubkey (x.acct 0).data 208 ∧
  byteArrayRead (x.acct 1).data Rec.Market.statusOff.toNat = STATUS_ACTIVE ∧ slot < 8 ∧
  (byteArrayRead (x.acct 0).data base.toNat ≠ 0 ∧ byteArrayRead (x.acct 0).data (base + 1).toNat = TRAILING) ∧
  byteArrayReadU64 (x.acct 0).data (base + 8).toNat = byteArrayReadU64 (x.acct 1).data Rec.Market.marketIdOff.toNat ∧
  byteArrayRead (x.acct 0).data (base + 3).toNat &&& FIRED = 0

theorem crank_read {x : Inputs (Fin 2)} {v : Seen} (h : crankHandler.read.eval x = .ok v) :
    Crankable x ∧ v = seenOf x := by
  unfold crankHandler at h
  dsimp only at h
  query_ok [Query.argByteAt, Head.q.percolatorProg, Head.q.dex, Order.qAt.active, Order.qAt.kind, Order.qAt.market,
    Order.qAt.flags, Order.qAt.buys, Order.qAt.trigger] at h
  obtain ⟨live, owned, dex, status, small, kind, market, flags, eq⟩ := h
  have live : (x.acct 1).lamports ≠ 0 := (Query.requireLamports_eval_ok_iff (l := 2) ..).mp live
  exact ⟨⟨live, owned, dex, status, small, kind, market, flags⟩, eq.symm⟩

theorem crank_reads (x : Inputs (Fin 2)) (ok : Crankable x) : crankHandler.read.eval x = .ok (seenOf x) := by
  obtain ⟨live, owned, dex, status, small, kind, market, flags⟩ := ok
  have live : (Query.requireLamports (l := 2) 1 LErr.badMarket).eval x = .ok () :=
    (Query.requireLamports_eval_ok_iff ..).mpr live
  unfold crankHandler
  dsimp only
  query_ok [Query.argByteAt, Head.q.percolatorProg, Head.q.dex, Order.qAt.active, Order.qAt.kind, Order.qAt.market,
    Order.qAt.flags, Order.qAt.buys, Order.qAt.trigger]
  exact ⟨live, owned, dex, status, small, kind, market, flags, rfl⟩

/-- The new watermark: a buy follows the lowest price seen, a sell the highest. -/
def followedOf (v : Seen) : UInt64 :=
  if v.buys != 0 then (if v.trigger <= v.mark then v.trigger else v.mark)
  else (if v.trigger <= v.mark then v.mark else v.trigger)

def Fresh (v : Seen) (now : UInt64) : Prop := v.mark ≠ 0 ∧ v.priced ≤ now ∧ now - v.priced ≤ v.stale

theorem crank_compute (v : Seen) (now : UInt64) (b : UInt64 × UInt64) :
    (crankHandler.compute v now).eval = .ok b ↔ Fresh v now ∧ b = (v.base, followedOf v) := by
  change (((if (decide (v.priced ≤ now) && decide (now - v.priced ≤ v.stale) && v.mark != 0) then Except.ok () else
    Except.error PErr.oracleStale) >>= fun _ => Except.ok (v.base, followedOf v)) = Except.ok b) ↔ _
  unfold Fresh
  split <;> rename_i c <;> simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at c
  · exact ⟨fun h => ⟨⟨c.2, c.1⟩, (Except.ok.inj h).symm⟩, fun h => congrArg _ h.2.symm⟩
  · exact ⟨fun h => (by cases h), fun h => absurd ⟨h.1.2, h.1.1⟩ c⟩

theorem watermark_fits (i : UInt64) (small : i < 8) (v : UInt64) :
    Contract.Fits 896 (Order.setAt (orderAt i) [.trigger v]).words := by
  have o := orderAt_toNat i small
  have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp small
  intro f member
  simp [Order.setAt, Order.Put.writesAt, LeanSVM.Writes.put, LeanSVM.Writes.nil] at member
  subst member
  simp only [UInt64.toNat_add, o, UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem crank_safe : crankHandler.toUpdateN.Safe := by
  refine crankHandler.safe (tSpecs := fun _ => bookSpec) (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun x a slot b long sat apart read computed _ => ?_)
  obtain ⟨ok, rfl⟩ := crank_read read
  obtain ⟨-, rfl⟩ := (crank_compute _ _ _).mp computed
  exact watermark_fits _ ok.2.2.2.2.1 _

theorem crank_bounded : crankHandler.toUpdateN.Bounded := by
  refine crankHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [crankHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 896 by decide⟩
    · exact ⟨trivial, show (0 : UInt64).toNat + 4 ≤ Rec.Market.size.toNat by decide⟩
  · have size : UInt64.ofNat (x.acct 0).data.size = 896 :=
      (sat _ (List.Mem.head _)).exactSize 896 rfl
    have msize : UInt64.ofNat (x.acct 1).data.size = Rec.Market.size :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize _ rfl
    unfold crankHandler
    dsimp only
    refine bind_bounded _ _ x (Query.requireLamports_bounded ..) fun _ _ => ?_
    refine bind_bounded _ _ x ⟨trivial, Head.fits_q.percolatorProg size (show 256 ≤ (896 : UInt64).toNat by decide)⟩
      fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x ⟨fit_in msize (by decide),
      Head.fits_q.dex size (show 256 ≤ (896 : UInt64).toNat by decide)⟩ fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (fit_in msize (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (show 1 + 1 ≤ x.ix.size from long) fun v eq => ?_
    refine bind_bounded _ _ x trivial fun _ checked => ?_
    have small : v.toUInt64 < 8 := by
      change (if _ then _ else _) = _ at checked
      split at checked
      · rename_i c; exact of_decide_eq_true c
      · cases checked
    have r := order_room _ small
    refine bind_bounded _ _ x (Order.fits_qAt.active size _ r) fun _ _ => ?_
    refine bind_bounded _ _ x (Order.fits_qAt.kind size _ r) fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (Order.fits_qAt.market size _ r) fun _ _ => ?_
    refine bind_bounded _ _ x (fit_in msize (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (Order.fits_qAt.flags size _ r) fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (Order.fits_qAt.buys size _ r) fun _ _ => ?_
    refine bind_bounded _ _ x (Order.fits_qAt.trigger size _ r) fun _ _ => ?_
    refine bind_bounded _ _ x (fit_in msize (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x (fit_in msize (by decide)) fun _ _ => ?_
    exact bind_bounded _ _ x (fit_in msize (by decide)) fun _ _ => trivial

theorem crank_effect (data : ByteArray) (size : data.size = 896) (slot : UInt64) (small : slot < 8) (t : UInt64) :
    OnlyOrders data (applyWordsBytes data (Order.setAt (orderAt slot) [.trigger t]).words)
      (Percolator.LimitBook.Audit.set (view data).order slot.toNat
        { (view data).order slot.toNat with trigger := t }) := by
  have slot8 : slot.toNat < 8 := UInt64.lt_iff_toNat_lt.mp small
  have o := orderAt_toNat slot small
  obtain ⟨marker, head, quote⟩ := outside_orders data slot small [.trigger t]
  refine ⟨marker, head, quote, fun k hk => ?_⟩
  have kNat : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have klt : UInt64.ofNat k < 8 := UInt64.lt_iff_toNat_lt.mpr (by rw [kNat]; exact hk)
  have back : (view data).order slot.toNat = at_ data (orderAt slot) := by rw [view_order, UInt64.ofNat_toNat]
  unfold Percolator.LimitBook.Audit.set
  split <;> rename_i same
  · subst same
    rw [back, view_order, UInt64.ofNat_toNat]
    unfold at_
    rw [Order.readBytesAt_setAt _ _ _ (by omega) (by omega)]
    rfl
  · rw [view_order, view_order]
    exact order_other data slot _ small klt (fun e => same (by rw [← kNat, e])) _

/-- The check of the market account, in the words of the promise. -/
theorem market_sat (d : Audit.Crank) :
    marketSpec.Sat d.inputs (1 : Fin 2) ↔
      (d.c.acctOrEmpty (d.key 1)).data.size = Rec.Market.size.toNat ∧
        byteArrayReadU32 (d.c.acctOrEmpty (d.key 1)).data 0 = Rec.Market.marker := by
  have small : (d.c.acctOrEmpty (d.key 1)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[1]'(Nat.lt_of_lt_of_le (by decide) d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have sized : UInt64.ofNat (d.c.acctOrEmpty (d.key 1)).data.size = Rec.Market.size ↔
      (d.c.acctOrEmpty (d.key 1)).data.size = Rec.Market.size.toNat := by
    constructor
    · intro e
      rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    · intro e
      rw [e, UInt64.ofNat_toNat]
  have at0 : (0 : UInt64).toNat = 0 := by decide
  constructor
  · intro s
    have tagged := s.tag 0 Rec.Market.marker rfl
    rw [at0] at tagged
    exact ⟨sized.mp (s.exactSize Rec.Market.size rfl), tagged⟩
  · rintro ⟨len, tagged⟩
    refine ⟨fun w => ?_, fun f => ?_, trivial, fun _ => ?_, fun off v e => ?_, fun off v e => ?_, fun need => ?_,
      fun m e => ?_⟩
    · cases w
    · cases f
    · change Rec.Market.size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key 1)).data.size
      rw [sized.mpr len]
      exact UInt64.le_refl _
    · cases e
    · have e : ((0 : UInt64), Rec.Market.marker) = (off, v) := Option.some.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [at0]
      exact tagged
    · exact absurd need (by decide)
    · have e : Rec.Market.size = m := Option.some.inj e
      subst e
      exact sized.mpr len

theorem crank_specs (d : Audit.Crank) :
    (∀ p ∈ crankHandler.specs, p.2.Sat d.inputs p.1) ↔
      (metaIsWritable d.metas (d.key 0) = true ∧
        IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid bookSize Head.marker) ∧
      (d.c.acctOrEmpty (d.key 1)).data.size = Rec.Market.size.toNat ∧
        byteArrayReadU32 (d.c.acctOrEmpty (d.key 1)).data 0 = Rec.Market.marker := by
  have two : bookSpec.Sat d.inputs (0 : Fin 2) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid bookSize Head.marker := by
    refine (d.sat_record 0 bookSpec rfl rfl rfl rfl (UInt64.le_refl _)).trans
      ⟨fun h => ⟨h.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, fun s => ?_, h.2⟩⟩
    cases s
  simp only [crankHandler, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, two,
    market_sat]

theorem crank_both (d : Audit.Crank) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key] := by
  have met := d.met (fun _ => crankHandler) table crank_row crank_safe crank_bounded ok (by decide) unique
  have long := long_of_ok d (fun _ => crankHandler) table crank_row crank_safe crank_bounded ok (by decide) unique
  obtain ⟨count, distinct, specs, v, new, read, computed⟩ := met
  obtain ⟨⟨writes, live, owned, size, tagged⟩, msize, mtag⟩ := (crank_specs d).mp specs
  obtain ⟨⟨mlive, mowned, mdex, status, small, kind, market, flags⟩, rfl⟩ := crank_read read
  obtain ⟨fresh, rfl⟩ := (crank_compute _ _ _).mp computed
  have ran := d.row table crank_row ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (by decide)
  obtain ⟨_, v', new', _, -, read', computed', -, -, wrote⟩ := Handler.ran_quiet (fun _ => crankHandler) crank_safe
    crank_bounded (fun _ _ _ _ => rfl) d.fits ran (by decide)
  obtain ⟨-, rfl⟩ := crank_read read'
  obtain ⟨-, rfl⟩ := (crank_compute _ _ _).mp computed'
  have listed : (d.key 0, (crankHandler.fields 0 (seenOf d.inputs) d.c.slot
        ((seenOf d.inputs).base, followedOf (seenOf d.inputs))).words) ∈
      List.ofFn fun i : Fin 1 => (d.key (crankHandler.targets i),
        (crankHandler.fields i (seenOf d.inputs) d.c.slot
          ((seenOf d.inputs).base, followedOf (seenOf d.inputs))).words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have data := d.newData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have only := d.onlyData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have others : d.OnlyChanges [d.key 0] := by
    refine d.onlyChanges wrote (fun p member => ?_) (fun _ m => nomatch m)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact List.mem_singleton.mpr rfl
  change (byteArrayRead d.ix 1).toUInt64 < 8 at small
  change byteArrayRead (d.c.acctOrEmpty (d.key 0)).data (orderAt (byteArrayRead d.ix 1).toUInt64).toNat ≠ 0 ∧
    byteArrayRead (d.c.acctOrEmpty (d.key 0)).data (orderAt (byteArrayRead d.ix 1).toUInt64 + 1).toNat =
      TRAILING at kind
  change byteArrayReadU64 (d.c.acctOrEmpty (d.key 0)).data (orderAt (byteArrayRead d.ix 1).toUInt64 + 8).toNat = _
    at market
  change byteArrayRead (d.c.acctOrEmpty (d.key 0)).data (orderAt (byteArrayRead d.ix 1).toUInt64 + 3).toNat &&&
    FIRED = 0 at flags
  have slotNat : (byteArrayRead d.ix 1).toUInt64.toNat = d.slot := UInt8.toNat_toUInt64 _
  have slot8 : d.slot < 8 := slotNat ▸ UInt64.lt_iff_toNat_lt.mp small
  have at_slot : (view d.book.old.data).order d.slot =
      at_ (d.c.acctOrEmpty (d.key 0)).data (orderAt (byteArrayRead d.ix 1).toUInt64) := by
    rw [view_order, ← slotNat, UInt64.ofNat_toNat]
    rfl
  refine ⟨⟨count, distinct, long, writes, ⟨live, owned, size, tagged⟩, ⟨mlive, mowned, msize, mtag⟩, mdex, status,
    fresh.1, fresh.2.1, fresh.2.2, slot8, ?_, ?_, ?_, ?_⟩, ?_, only, others⟩
  · rw [at_slot]; exact kind.1
  · rw [at_slot]; exact kind.2
  · rw [at_slot]; exact market
  · rw [at_slot]; exact flags
  have bytes : d.book.new.data = DslLifecycle.applyWordsBytes d.book.old.data
      (Order.setAt (orderAt (byteArrayRead d.ix 1).toUInt64) [.trigger (followedOf (seenOf d.inputs))]).words :=
    (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  have effect := crank_effect d.book.old.data size _ small (followedOf (seenOf d.inputs))
  rw [slotNat] at effect
  have follows : followedOf (seenOf d.inputs) = followed ((view d.book.old.data).order d.slot) d.mkt.markPrice := by
    rw [at_slot]
    unfold followedOf followed seenOf
    dsimp only
    simp only [bne_iff_ne]
    rfl
  unfold Audit.Crank.Effect
  dsimp only
  rw [bytes, ← follows]
  exact effect

theorem crank_works (d : Audit.Crank) (al : d.Allowed) : d.ok := by
  obtain ⟨count, distinct, long, writes, ⟨live, owned, size, tagged⟩, ⟨mlive, mowned, msize, mtag⟩, mdex, status,
    priced, fresh1, fresh2, slot8, active, kind, market, flags⟩ := al
  refine d.meets (fun _ => crankHandler) table crank_row crank_safe crank_bounded (fun _ _ _ => rfl)
    (fun _ m => nomatch m) long ?_ (by decide) unique
  have slotNat : (byteArrayRead d.ix 1).toUInt64.toNat = d.slot := UInt8.toNat_toUInt64 _
  have small : (byteArrayRead d.ix 1).toUInt64 < 8 := UInt64.lt_iff_toNat_lt.mpr (by rw [slotNat]; exact slot8)
  have at_slot : (view d.book.old.data).order d.slot =
      at_ (d.c.acctOrEmpty (d.key 0)).data (orderAt (byteArrayRead d.ix 1).toUInt64) := by
    rw [view_order, ← slotNat, UInt64.ofNat_toNat]
    rfl
  rw [at_slot] at active kind market flags
  have crankable : Crankable d.inputs :=
    ⟨mlive, mowned, mdex, status, small, ⟨active, kind⟩, market, flags⟩
  refine ⟨count, distinct, (crank_specs d).mpr ⟨⟨writes, live, owned, size, tagged⟩, msize, mtag⟩,
    seenOf d.inputs, ((seenOf d.inputs).base, followedOf (seenOf d.inputs)), crank_reads _ crankable,
    (crank_compute _ _ _).mpr ⟨⟨priced, fresh1, fresh2⟩, rfl⟩⟩

theorem crank_exactly : Audit.Crank.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table crank_row h unique)

/-! ### Op 1 -/

def askOf (x : Inputs (Fin 2)) : Ask :=
  { slot := (byteArrayRead x.ix 1).toUInt64, kind := byteArrayRead x.ix 2,
    buys := if byteArrayRead x.ix 3 ≠ 0 then 1 else 0, flags := byteArrayRead x.ix 4 &&& USER_FLAGS,
    link := byteArrayRead x.ix 5, slot8 := byteArrayRead x.ix 1, market := byteArrayReadU64 x.ix 6,
    limit := byteArrayReadU64 x.ix 14, trigger := byteArrayReadU64 x.ix 22, qty := byteArrayReadU64 x.ix 30,
    expiry := byteArrayReadU64 x.ix 38, param := byteArrayReadU64 x.ix 46 }

theorem ask_reads (x : Inputs (Fin 2)) : (ask (l := 54)).eval x = .ok (askOf x) := by
  unfold ask
  query_ok [Query.argByteAt, Query.argAt]
  rfl

theorem check_ok (c : Bool) (e : UInt64) (x : Inputs (Fin 2)) :
    (Query.check (l := 54) c e).eval x = .ok () ↔ c = true := by
  cases c
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The numbers that `goodParams` asks for. -/
def GoodNumbers (a : Ask) : Prop :=
  a.slot < 8 ∧ a.kind ≤ TWAP ∧ 0 < a.market ∧ 0 < a.qty ∧ a.limit ≤ MAX_PRICE ∧
  (a.kind = LIMIT → 0 < a.limit) ∧
  (a.kind = STOP ∨ a.kind = TAKE → 0 < a.trigger ∧ a.trigger ≤ MAX_PRICE ∧ a.param ≤ BPS_DEN) ∧
  (a.kind = TRAILING → 0 < a.trigger ∧ a.trigger ≤ MAX_PRICE ∧ 0 < a.param ∧ a.param ≤ 5000) ∧
  (a.kind = TWAP → 0 < a.trigger)

theorem goodParams_ok (x : Inputs (Fin 2)) (a : Ask) :
    (goodParams (l := 54) a).eval x = .ok () ↔ GoodNumbers a := by
  unfold goodParams GoodNumbers
  query_ok [branch_eval, check_ok]
  by_cases k0 : a.kind = LIMIT
  · simp [k0, check_ok, LIMIT, STOP, TAKE, TRAILING, TWAP, and_assoc]
  by_cases k12 : a.kind = STOP ∨ a.kind = TAKE
  · rcases k12 with k | k <;> simp [k, check_ok, LIMIT, STOP, TAKE, TRAILING, TWAP, and_assoc]
  by_cases k3 : a.kind = TRAILING
  · simp [k3, check_ok, LIMIT, STOP, TAKE, TRAILING, TWAP, and_assoc]
  by_cases k4 : a.kind = TWAP
  · simp [k4, check_ok, LIMIT, STOP, TAKE, TRAILING, TWAP, and_assoc]
  · simp [k0, k12, k3, k4, and_assoc, Pure.pure, Query.pure]

/-- The linked order, when one is asked for. -/
def LinkOk (data : ByteArray) (a : Ask) : Prop :=
  a.link ≠ NONE →
    a.link.toUInt64 < 8 ∧ a.link.toUInt64 ≠ a.slot ∧ (at_ data (orderAt a.link.toUInt64)).active ≠ 0 ∧
    (at_ data (orderAt a.link.toUInt64)).market = a.market ∧
    ((at_ data (orderAt a.link.toUInt64)).link = NONE ∨
      (at_ data (orderAt a.link.toUInt64)).link.toUInt64 = a.slot)

theorem goodLink_ok (x : Inputs (Fin 2)) (a : Ask) :
    (goodLink (l := 54) a).eval x = .ok () ↔ LinkOk (x.acct 0).data a := by
  unfold goodLink LinkOk
  rw [branch_eval]
  by_cases h : a.link = NONE
  · simp [h, Pure.pure, Query.pure]
  · have : (a.link != NONE) = true := bne_iff_ne.mpr h
    rw [this, ite_eq_left rfl]
    query_ok [check_ok, Order.qAt.active, Order.qAt.market, Order.qAt.link]
    simp [h, at_, Order.readBytesAt, and_assoc]

/-- What `linkTo` gives. -/
def newOf (data : ByteArray) (a : Ask) : Partner :=
  let base := orderAt (if a.link != NONE then a.link.toUInt64 else a.slot)
  ⟨a.link != NONE, base, (at_ data base).active, (at_ data base).kind, (at_ data base).buys, (at_ data base).flags,
    (at_ data base).reserved1, (at_ data base).reserved2, (at_ data base).reserved3⟩

theorem linkTo_reads (x : Inputs (Fin 2)) (a : Ask) (link : LinkOk (x.acct 0).data a) :
    (linkTo (l := 54) a).eval x = .ok (newOf (x.acct 0).data a) := by
  unfold linkTo
  rw [bind_eval _ _ x _ ((goodLink_ok x a).mpr link)]
  dsimp only
  rw [bind_eval _ _ x _ (Order.eval_qAt.active ..), bind_eval _ _ x _ (Order.eval_qAt.kind ..),
    bind_eval _ _ x _ (Order.eval_qAt.buys ..), bind_eval _ _ x _ (Order.eval_qAt.flags ..),
    bind_eval _ _ x _ (Order.eval_qAt.reserved1 ..), bind_eval _ _ x _ (Order.eval_qAt.reserved2 ..),
    bind_eval _ _ x _ (Order.eval_qAt.reserved3 ..)]
  rfl

theorem linkTo_link (x : Inputs (Fin 2)) (a : Ask) (v : Partner) (h : (linkTo (l := 54) a).eval x = .ok v) :
    LinkOk (x.acct 0).data a := by
  apply (goodLink_ok x a).mp
  unfold linkTo at h
  change ((goodLink (l := 54) a).eval x >>= fun _ => _) = .ok v at h
  cases e : (goodLink (l := 54) a).eval x with
  | ok u => rfl
  | error c => rw [e] at h; cases h

def placingOf (x : Inputs (Fin 2)) : Placing :=
  ⟨askOf x, partnerOf (x.acct 0).data (askOf x).slot, newOf (x.acct 0).data (askOf x)⟩

/-- The checks of the place read. -/
def Placeable (x : Inputs (Fin 2)) : Prop :=
  x.key 1 = byteArrayReadPubkey (x.acct 0).data 144 ∧ GoodNumbers (askOf x) ∧ LinkOk (x.acct 0).data (askOf x)

theorem byOwner_ok (x : Inputs (Fin 2)) :
    (byOwner (l := 54)).eval x = .ok () ↔ x.key 1 = byteArrayReadPubkey (x.acct 0).data 144 := by
  unfold byOwner
  query_ok [check_ok, Head.q.owner]
  exact ⟨fun h => h, fun h => h⟩

theorem place_reads (x : Inputs (Fin 2)) (ok : Placeable x) : placeHandler.read.eval x = .ok (placingOf x) := by
  obtain ⟨own, numbers, link⟩ := ok
  unfold placeHandler
  dsimp only
  rw [bind_eval _ _ x _ ((byOwner_ok x).mpr own), bind_eval _ _ x _ (ask_reads x),
    bind_eval _ _ x _ ((goodParams_ok x _).mpr numbers), bind_eval _ _ x _ (linkTo_reads x _ link),
    bind_eval _ _ x _ (partner_eval _ x)]
  rfl

theorem bind_ok {α β : Type} (q : Query (Fin 2) 54 α) (f : α → Query (Fin 2) 54 β) (x : Inputs (Fin 2)) (v : β)
    (h : (q >>= f).eval x = .ok v) : ∃ a, q.eval x = .ok a ∧ (f a).eval x = .ok v := by
  change (q.eval x >>= fun a => (f a).eval x) = _ at h
  cases e : q.eval x with
  | ok a => rw [e] at h; exact ⟨a, rfl, h⟩
  | error c => rw [e] at h; cases h

theorem place_read {x : Inputs (Fin 2)} {v : Placing} (h : placeHandler.read.eval x = .ok v) :
    Placeable x ∧ v = placingOf x := by
  have whole := h
  unfold placeHandler at h
  dsimp only at h
  obtain ⟨⟨⟩, own, h⟩ := bind_ok _ _ _ _ h
  obtain ⟨a, asked, h⟩ := bind_ok _ _ _ _ h
  obtain ⟨⟨⟩, numbers, h⟩ := bind_ok _ _ _ _ h
  obtain ⟨new, linked, -⟩ := bind_ok _ _ _ _ h
  have same : a = askOf x := Except.ok.inj (asked.symm.trans (ask_reads x))
  subst same
  have ok : Placeable x :=
    ⟨(byOwner_ok x).mp own, (goodParams_ok x _).mp numbers, linkTo_link x _ _ linked⟩
  exact ⟨ok, Except.ok.inj (whole.symm.trans (place_reads x ok))⟩

/-! #### What the stores do -/

theorem only_trans {d0 d1 d2 : ByteArray} {s1 s2 : Audit.Orders} (first : OnlyOrders d0 d1 s1)
    (second : OnlyOrders d1 d2 s2) : OnlyOrders d0 d2 s2 :=
  ⟨second.1.trans first.1, second.2.1.trans first.2.1, fun j hj => (second.2.2.1 j hj).trans (first.2.2.1 j hj),
    second.2.2.2⟩

theorem small_nat (k : Nat) (hk : k < 8) : (UInt64.ofNat k).toNat = k ∧ UInt64.ofNat k < 8 := by
  have e : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ⟨e, UInt64.lt_iff_toNat_lt.mpr (by rw [e]; exact hk)⟩

/-- Stores into order `j` that leave it as `value` set exactly that order. -/
theorem put_orders (data : ByteArray) (j : UInt64) (small : j < 8) (ps : List Order.Put) (value : Order)
    (now : at_ (applyWordsBytes data (Order.setAt (orderAt j) ps).words) (orderAt j) = value) :
    OnlyOrders data (applyWordsBytes data (Order.setAt (orderAt j) ps).words)
      (Percolator.LimitBook.Audit.set (view data).order j.toNat value) := by
  obtain ⟨marker, head, quote⟩ := outside_orders data j small ps
  refine ⟨marker, head, quote, fun k hk => ?_⟩
  obtain ⟨kNat, klt⟩ := small_nat k hk
  unfold Percolator.LimitBook.Audit.set
  split <;> rename_i same
  · subst same
    rw [view_order, UInt64.ofNat_toNat]
    exact now
  · rw [view_order, view_order]
    exact order_other data j _ small klt (fun e => same (by rw [← kNat, e])) _

/-- Store the first word of order `j` again, with another link. -/
theorem relink_orders (data : ByteArray) (size : data.size = 896) (p : Partner) (j : UInt64) (small : j < 8)
    (base : p.base = orderAt j) (active : p.active = (at_ data (orderAt j)).active)
    (kind : p.kind = (at_ data (orderAt j)).kind) (buys : p.buys = (at_ data (orderAt j)).buys)
    (flags : p.flags = (at_ data (orderAt j)).flags) (r1 : p.reserved1 = (at_ data (orderAt j)).reserved1)
    (r2 : p.reserved2 = (at_ data (orderAt j)).reserved2) (r3 : p.reserved3 = (at_ data (orderAt j)).reserved3)
    (l : UInt8) :
    OnlyOrders data (applyWordsBytes data (relink p l).words)
      (Percolator.LimitBook.Audit.set (view data).order j.toNat
        { (view data).order j.toNat with link := l }) := by
  have o := orderAt_toNat j small
  have : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp small
  have here : (view data).order j.toNat = at_ data (orderAt j) := by rw [view_order, UInt64.ofNat_toNat]
  unfold relink
  rw [base, here]
  refine put_orders data j small _ _ ?_
  unfold at_
  rw [Order.readBytesAt_setAt _ _ _ (by omega) (by omega), active, kind, buys, flags, r1, r2, r3]
  rfl

/-- The order that a request asks for. -/
def orderOf (a : Ask) : Order :=
  { empty with active := 1, kind := a.kind, buys := a.buys, flags := a.flags, link := a.link, market := a.market,
               limit := a.limit, trigger := a.trigger, remaining := a.qty, expiry := a.expiry, param := a.param }

theorem store_orders (data : ByteArray) (size : data.size = 896) (j : UInt64) (small : j < 8) (a : Ask) :
    OnlyOrders data (applyWordsBytes data (storeAt (orderAt j) a LeanSVM.Writes.nil).words)
      (Percolator.LimitBook.Audit.set (view data).order j.toNat (orderOf a)) := by
  have o := orderAt_toNat j small
  have : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp small
  unfold storeAt
  refine put_orders data j small _ _ ?_
  unfold at_
  rw [Order.readBytesAt_setAt _ _ _ (by omega) (by omega)]
  rfl

/-- A hit is the order that the slot's order links to. -/
theorem partnerOf_hit (data : ByteArray) (slot : UInt64) (h : (partnerOf data slot).hit = true) :
    let j := (at_ data (orderAt slot)).link.toUInt64
    j < 8 ∧ j ≠ slot ∧ partnerOf data slot =
      ⟨true, orderAt j, (at_ data (orderAt j)).active, (at_ data (orderAt j)).kind, (at_ data (orderAt j)).buys,
        (at_ data (orderAt j)).flags, (at_ data (orderAt j)).reserved1, (at_ data (orderAt j)).reserved2,
        (at_ data (orderAt j)).reserved3⟩ := by
  intro j
  unfold partnerOf at h ⊢
  dsimp only at h ⊢
  split at h <;> rename_i a
  · split at h <;> rename_i b
    · split at h <;> rename_i c
      · simp only [a, b, c, ite_true]
        have b' := b
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at b'
        exact ⟨b'.1, b'.2, rfl⟩
      · cases h
    · cases h
  · cases h

/-- The orders after the slot's old partner has let go. -/
def unlinked (s : Audit.Orders) (i : Nat) : Audit.Orders :=
  match linkedBack s i with
  | some j => Percolator.LimitBook.Audit.set s j { s j with link := NONE }
  | none => s

theorem set_set (s : Audit.Orders) (i : Nat) (a b : Order) :
    Percolator.LimitBook.Audit.set (Percolator.LimitBook.Audit.set s i a) i b =
      Percolator.LimitBook.Audit.set s i b := by
  funext k
  unfold Percolator.LimitBook.Audit.set
  split <;> rfl

theorem removed_set (s : Audit.Orders) (i : Nat) (o : Order) :
    Percolator.LimitBook.Audit.set (removed s i) i o = Percolator.LimitBook.Audit.set (unlinked s i) i o := by
  unfold removed unlinked
  exact set_set _ _ _ _

theorem unlink_orders (data : ByteArray) (size : data.size = 896) (slot : UInt64) (small : slot < 8) :
    let p := partnerOf data slot
    OnlyOrders data (applyWordsBytes data (whenWrites p.hit (relink p NONE)).words)
      (unlinked (view data).order slot.toNat) := by
  intro p
  have linked := linkedBack_partner data slot small
  unfold unlinked
  rw [linked]
  show OnlyOrders data (applyWordsBytes data (whenWrites (partnerOf data slot).hit
    (relink (partnerOf data slot) NONE)).words) _
  cases hit : (partnerOf data slot).hit with
  | false =>
    simp only [whenWrites_words_false, DslLifecycle.applyWordsBytes, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | true =>
    obtain ⟨lt, -, is⟩ := partnerOf_hit data slot hit
    simp only [whenWrites_words_true, ite_true]
    have nat : (at_ data (orderAt slot)).link.toNat = (at_ data (orderAt slot)).link.toUInt64.toNat :=
      (UInt8.toNat_toUInt64 _).symm
    rw [nat, is]
    exact relink_orders data size _ _ lt rfl rfl rfl rfl rfl rfl rfl rfl NONE

/-- The words `PlaceOrder` stores. -/
def placeWords (v : Placing) : Contract.Words :=
  (whenWrites v.old.hit (relink v.old NONE)).words ++ (storeAt (orderAt v.ask.slot) v.ask LeanSVM.Writes.nil).words ++
    (whenWrites v.new.hit (relink v.new v.ask.slot8)).words

theorem place_words (v : Placing) (now : UInt64) (i : Fin 1) :
    (placeHandler.fields i v now v).words = placeWords v := by
  change (appendWrites _ (storeAt (orderAt v.ask.slot) v.ask _)).words = _
  rw [appendWrites_words]
  unfold placeWords
  rw [List.append_assoc]
  rfl

theorem place_effect (data : ByteArray) (size : data.size = 896) (a : Ask) (small : a.slot < 8)
    (_slot8 : a.slot8.toNat = a.slot.toNat) (link : LinkOk data a) :
    let s := Percolator.LimitBook.Audit.set (removed (view data).order a.slot.toNat) a.slot.toNat (orderOf a)
    OnlyOrders data (applyWordsBytes data (placeWords ⟨a, partnerOf data a.slot, newOf data a⟩))
      (if a.link = NONE then s else
        Percolator.LimitBook.Audit.set s a.link.toNat { s a.link.toNat with link := a.slot8 }) := by
  intro s
  unfold placeWords
  dsimp only
  rw [DslLifecycle.applyWordsBytes_append, DslLifecycle.applyWordsBytes_append]
  have first := unlink_orders data size a.slot small
  dsimp only at first
  generalize d1eq : applyWordsBytes data
    (whenWrites (partnerOf data a.slot).hit (relink (partnerOf data a.slot) NONE)).words = d1 at first ⊢
  have size1 : d1.size = 896 := by rw [← d1eq, DslLifecycle.applyWordsBytes_size, size]
  have second := store_orders d1 size1 a.slot small a
  generalize d2eq : applyWordsBytes d1 (storeAt (orderAt a.slot) a LeanSVM.Writes.nil).words = d2 at second ⊢
  have size2 : d2.size = 896 := by rw [← d2eq, DslLifecycle.applyWordsBytes_size, size1]
  have both : OnlyOrders data d2 s := by
    refine only_trans first ⟨second.1, second.2.1, second.2.2.1, fun k hk => ?_⟩
    rw [second.2.2.2 k hk]
    show _ = Percolator.LimitBook.Audit.set (removed (view data).order a.slot.toNat) a.slot.toNat (orderOf a) k
    rw [removed_set]
    unfold Percolator.LimitBook.Audit.set
    split
    · rfl
    · exact first.2.2.2 k hk
  by_cases none : a.link = NONE
  · have off : (newOf data a).hit = false := by
      change (a.link != NONE) = false
      rw [none]; rfl
    rw [off, ite_eq_left none]
    simp only [whenWrites_words_false, DslLifecycle.applyWordsBytes]
    exact both
  · have on : (a.link != NONE) = true := bne_iff_ne.mpr none
    have hit : (newOf data a).hit = true := on
    rw [hit, ite_eq_right none]
    simp only [whenWrites_words_true]
    obtain ⟨lt, ne, -⟩ := link none
    have nat : a.link.toNat = a.link.toUInt64.toNat := (UInt8.toNat_toUInt64 _).symm
    have lt8 : a.link.toUInt64.toNat < 8 := UInt64.lt_iff_toNat_lt.mp lt
    have other : a.link.toUInt64.toNat ≠ a.slot.toNat := fun h => ne (UInt64.toNat_inj.mp h)
    have new : newOf data a =
        ⟨true, orderAt a.link.toUInt64, (at_ data (orderAt a.link.toUInt64)).active,
          (at_ data (orderAt a.link.toUInt64)).kind, (at_ data (orderAt a.link.toUInt64)).buys,
          (at_ data (orderAt a.link.toUInt64)).flags, (at_ data (orderAt a.link.toUInt64)).reserved1,
          (at_ data (orderAt a.link.toUInt64)).reserved2, (at_ data (orderAt a.link.toUInt64)).reserved3⟩ := by
      unfold newOf
      simp only [on, ite_true]
    have pre : (view data).order a.link.toUInt64.toNat = at_ data (orderAt a.link.toUInt64) := by
      rw [view_order, UInt64.ofNat_toNat]
    -- after the first two steps the linked order differs from the old one in its link at most
    have mid : ∃ l, (view d2).order a.link.toUInt64.toNat =
        { at_ data (orderAt a.link.toUInt64) with link := l } := by
      rw [both.2.2.2 _ lt8]
      simp only [s, removed_set]
      unfold Percolator.LimitBook.Audit.set
      rw [ite_eq_right other]
      unfold unlinked
      cases linkedBack (view data).order a.slot.toNat with
      | none => exact ⟨_, pre⟩
      | some j =>
        dsimp only
        unfold Percolator.LimitBook.Audit.set
        by_cases same : a.link.toUInt64.toNat = j
        · rw [ite_eq_left same, ← same, pre]
          exact ⟨NONE, rfl⟩
        · rw [ite_eq_right same]
          exact ⟨_, pre⟩
    obtain ⟨l, mid⟩ := mid
    have at2 : at_ d2 (orderAt a.link.toUInt64) = { at_ data (orderAt a.link.toUInt64) with link := l } := by
      rw [← mid, view_order, UInt64.ofNat_toNat]
    have third := relink_orders d2 size2 (newOf data a) a.link.toUInt64 lt (by rw [new]) (by rw [new, at2])
      (by rw [new, at2]) (by rw [new, at2]) (by rw [new, at2]) (by rw [new, at2]) (by rw [new, at2])
      (by rw [new, at2]) a.slot8
    refine only_trans both ⟨third.1, third.2.1, third.2.2.1, fun k hk => ?_⟩
    rw [third.2.2.2 k hk, nat, both.2.2.2 _ lt8]
    unfold Percolator.LimitBook.Audit.set
    split
    · rfl
    · exact both.2.2.2 k hk

/-! #### The theorems -/

theorem placeEntry_eq : placeEntry = Handler.entry (fun _ => placeHandler) getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem place_row : ((1 : UInt8), CheckedDispatch.exactly 2
    (Handler.entry (fun _ => placeHandler) getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← placeEntry_eq]
  exact List.Mem.tail _ (List.Mem.head _)

theorem setAt_room (j : UInt64) (small : j < 8) (ps : List Order.Put) :
    Contract.Fits 896 (Order.setAt (orderAt j) ps).words := by
  have o := orderAt_toNat j small
  have : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp small
  exact Order.setAt_fits _ _ _ (by omega) (by omega)

theorem place_safe : placeHandler.toUpdateN.Safe := by
  refine placeHandler.safe (tSpecs := fun _ => bookSpec) (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.tail _ (List.Mem.head _)) (fun _ => rfl) (fun _ => rfl)
    (fun x a slot b long sat apart read computed i => ?_)
  obtain ⟨⟨-, numbers, link⟩, rfl⟩ := place_read read
  have same : b = placingOf x := by
    have : (Pure.pure (placingOf x) : Scalar Placing).eval = .ok b := computed
    exact (Except.ok.inj this).symm
  subst same
  change Contract.Fits 896 (placeHandler.fields i (placingOf x) slot (placingOf x)).words
  rw [place_words]
  unfold placeWords placingOf
  dsimp only
  intro f member
  rcases List.mem_append.mp member with member | member
  · rcases List.mem_append.mp member with member | member
    · refine whenWrites_fits (n := 896) (fun hit => ?_) f member
      obtain ⟨lt, -, is⟩ := partnerOf_hit _ _ hit
      unfold relink
      rw [is]
      exact setAt_room _ lt _
    · exact setAt_room _ numbers.1 _ f member
  · refine whenWrites_fits (n := 896) (fun hit => ?_) f member
    have on : ((askOf x).link != NONE) = true := hit
    unfold relink newOf
    simp only [on, ite_true]
    exact setAt_room _ (link (bne_iff_ne.mp on)).1 _

theorem place_bounded : placeHandler.toUpdateN.Bounded := by
  refine placeHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [placeHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, show 0 + 4 ≤ 896 by decide⟩
  · have size : UInt64.ofNat (x.acct 0).data.size = 896 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 896 rfl
    have long : 54 ≤ x.ix.size := long
    unfold placeHandler
    dsimp only
    refine bind_bounded _ _ x ?_ fun _ _ => ?_
    · unfold byOwner
      refine bind_bounded _ _ x ⟨trivial, Head.fits_q.owner size (show 256 ≤ (896 : UInt64).toNat by decide)⟩
        fun _ _ => trivial
    refine bind_bounded _ _ x ?_ fun a asked => ?_
    · unfold ask
      refine bind_bounded _ _ x (show 1 + 1 ≤ x.ix.size by omega) fun _ _ => ?_
      refine bind_bounded _ _ x (show 2 + 1 ≤ x.ix.size by omega) fun _ _ => ?_
      refine bind_bounded _ _ x (show 3 + 1 ≤ x.ix.size by omega) fun _ _ => ?_
      refine bind_bounded _ _ x (show 4 + 1 ≤ x.ix.size by omega) fun _ _ => ?_
      refine bind_bounded _ _ x (show 5 + 1 ≤ x.ix.size by omega) fun _ _ => ?_
      refine bind_bounded _ _ x (show 6 + 8 ≤ x.ix.size by omega) fun _ _ => ?_
      refine bind_bounded _ _ x (show 14 + 8 ≤ x.ix.size by omega) fun _ _ => ?_
      refine bind_bounded _ _ x (show 22 + 8 ≤ x.ix.size by omega) fun _ _ => ?_
      refine bind_bounded _ _ x (show 30 + 8 ≤ x.ix.size by omega) fun _ _ => ?_
      refine bind_bounded _ _ x (show 38 + 8 ≤ x.ix.size by omega) fun _ _ => ?_
      exact bind_bounded _ _ x (show 46 + 8 ≤ x.ix.size by omega) fun _ _ => trivial
    have same : a = askOf x := Except.ok.inj (asked.symm.trans (ask_reads x))
    subst same
    refine bind_bounded _ _ x ?_ fun _ params => ?_
    · unfold goodParams
      refine bind_bounded _ _ x trivial fun _ _ => ?_
      refine bind_bounded _ _ x trivial fun _ _ => ?_
      refine bind_bounded _ _ x trivial fun _ _ => ?_
      refine branch_bounded _ _ _ x (fun _ => trivial) fun _ => ?_
      refine branch_bounded _ _ _ x (fun _ => trivial) fun _ => ?_
      refine branch_bounded _ _ _ x (fun _ => trivial) fun _ => ?_
      exact branch_bounded _ _ _ x (fun _ => trivial) fun _ => trivial
    have numbers := (goodParams_ok x _).mp params
    refine bind_bounded _ _ x ?_ fun _ linked => ?_
    · unfold linkTo
      refine bind_bounded _ _ x ?_ fun _ checked => ?_
      · unfold goodLink
        refine branch_bounded _ _ _ x (fun on => ?_) (fun _ => trivial)
        refine bind_bounded _ _ x trivial fun _ named => ?_
        have lt : (askOf x).link.toUInt64 < 8 := by
          rw [check_ok] at named
          simp only [Bool.and_eq_true, decide_eq_true_eq] at named
          exact named.1
        have r := order_room _ lt
        refine bind_bounded _ _ x (Order.fits_qAt.active size _ r) fun _ _ => ?_
        refine bind_bounded _ _ x (Order.fits_qAt.market size _ r) fun _ _ => ?_
        refine bind_bounded _ _ x trivial fun _ _ => ?_
        exact bind_bounded _ _ x (Order.fits_qAt.link size _ r) fun _ _ => trivial
      have link := (goodLink_ok x _).mp checked
      have lt : (if (askOf x).link != NONE then (askOf x).link.toUInt64 else (askOf x).slot) < 8 := by
        split <;> rename_i on
        · exact (link (bne_iff_ne.mp on)).1
        · exact numbers.1
      have r := order_room _ lt
      refine bind_bounded _ _ x (Order.fits_qAt.active size _ r) fun _ _ => ?_
      refine bind_bounded _ _ x (Order.fits_qAt.kind size _ r) fun _ _ => ?_
      refine bind_bounded _ _ x (Order.fits_qAt.buys size _ r) fun _ _ => ?_
      refine bind_bounded _ _ x (Order.fits_qAt.flags size _ r) fun _ _ => ?_
      refine bind_bounded _ _ x (Order.fits_qAt.reserved1 size _ r) fun _ _ => ?_
      refine bind_bounded _ _ x (Order.fits_qAt.reserved2 size _ r) fun _ _ => ?_
      exact bind_bounded _ _ x (Order.fits_qAt.reserved3 size _ r) fun _ _ => trivial
    exact bind_bounded _ _ x (partner_bounded _ numbers.1 x size) fun _ _ => trivial

/-- The checks on the request, in the words of the promise. -/
theorem request_ok (d : Audit.Place) :
    GoodNumbers (askOf d.inputs) ↔ d.req.slot.toNat < 8 ∧ GoodParams d.req := by
  have slot : (byteArrayRead d.ix 1).toUInt64 < 8 ↔ d.req.slot.toNat < 8 := by
    rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]
    exact Iff.rfl
  refine and_congr slot ?_
  exact ⟨fun ⟨kind, market, qty, limit, rest⟩ => ⟨market, qty, limit, kind, rest⟩,
    fun ⟨market, qty, limit, kind, rest⟩ => ⟨kind, market, qty, limit, rest⟩⟩

theorem link_ok (d : Audit.Place) (_small : d.req.slot.toNat < 8) :
    LinkOk (d.c.acctOrEmpty (d.key 0)).data (askOf d.inputs) ↔ GoodLink (view d.book.old.data).order d.req := by
  have here : ∀ l : UInt8, (view d.book.old.data).order l.toNat =
      at_ (d.c.acctOrEmpty (d.key 0)).data (orderAt l.toUInt64) := by
    intro l
    rw [view_order, ← UInt8.toNat_toUInt64, UInt64.ofNat_toNat]
    rfl
  have lt : ∀ l : UInt8, l.toUInt64 < 8 ↔ l.toNat < 8 := by
    intro l; rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; exact Iff.rfl
  have same : ∀ a b : UInt8, a.toUInt64 = b.toUInt64 ↔ a.toNat = b.toNat := by
    intro a b
    rw [← UInt64.toNat_inj, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
  unfold LinkOk GoodLink
  refine imp_congr Iff.rfl ?_
  rw [here]
  exact and_congr (lt _) (and_congr (not_congr (same _ _)) (and_congr Iff.rfl (and_congr Iff.rfl
    (or_congr Iff.rfl (same _ _)))))

theorem place_both (d : Audit.Place) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key] := by
  have met := d.met (fun _ => placeHandler) table place_row place_safe place_bounded ok (by decide) unique
  have long := long_of_ok d (fun _ => placeHandler) table place_row place_safe place_bounded ok (by decide) unique
  obtain ⟨count, distinct, specs, v, new, read, computed⟩ := met
  obtain ⟨signs, writes, live, owned, size, tagged⟩ := (owner_specs _ d rfl).mp specs
  obtain ⟨⟨own, numbers, link⟩, rfl⟩ := place_read read
  have ran := d.row table place_row ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (by decide)
  obtain ⟨_, v', new', _, -, read', computed', -, -, wrote⟩ := Handler.ran_quiet (fun _ => placeHandler) place_safe
    place_bounded (fun _ _ _ _ => rfl) d.fits ran (by decide)
  obtain ⟨-, rfl⟩ := place_read read'
  have same : new' = placingOf d.inputs := by
    have : (Pure.pure (placingOf d.inputs) : Scalar Placing).eval = .ok new' := computed'
    exact (Except.ok.inj this).symm
  subst same
  have listed : (d.key 0, (placeHandler.fields 0 (placingOf d.inputs) d.c.slot (placingOf d.inputs)).words) ∈
      List.ofFn fun i : Fin 1 => (d.key (placeHandler.targets i),
        (placeHandler.fields i (placingOf d.inputs) d.c.slot (placingOf d.inputs)).words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have data := d.newData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have only := d.onlyData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have others : d.OnlyChanges [d.key 0] := by
    refine d.onlyChanges wrote (fun p member => ?_) (fun _ m => nomatch m)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact List.mem_singleton.mpr rfl
  obtain ⟨small, params⟩ := (request_ok d).mp numbers
  have goodLinked := (link_ok d small).mp link
  refine ⟨⟨count, distinct, long, ⟨signs, writes, ⟨live, owned, size, tagged⟩, own.symm⟩, small, params,
    goodLinked⟩, ?_, only, others⟩
  have bytes : d.book.new.data = DslLifecycle.applyWordsBytes d.book.old.data (placeWords (placingOf d.inputs)) := by
    rw [← place_words (placingOf d.inputs) d.c.slot 0]
    exact (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  have slot8 : (askOf d.inputs).slot8.toNat = (askOf d.inputs).slot.toNat := (UInt8.toNat_toUInt64 _).symm
  have effect := place_effect d.book.old.data size (askOf d.inputs) numbers.1 slot8 link
  have slotNat : (askOf d.inputs).slot.toNat = d.req.slot.toNat := UInt8.toNat_toUInt64 _
  unfold Audit.Place.Effect
  dsimp only
  rw [bytes]
  dsimp only at effect
  rw [slotNat] at effect
  exact effect

theorem place_works (d : Audit.Place) (al : d.Allowed) : d.ok := by
  obtain ⟨count, distinct, long, ⟨signs, writes, ⟨live, owned, size, tagged⟩, own⟩, small, params, linked⟩ := al
  refine d.meets (fun _ => placeHandler) table place_row place_safe place_bounded (fun _ _ _ => rfl)
    (fun _ m => nomatch m) long ?_ (by decide) unique
  have placeable : Placeable d.inputs :=
    ⟨own.symm, (request_ok d).mpr ⟨small, params⟩, (link_ok d small).mpr linked⟩
  exact ⟨count, distinct, (owner_specs _ d rfl).mpr ⟨signs, writes, live, owned, size, tagged⟩,
    placingOf d.inputs, placingOf d.inputs, place_reads _ placeable, rfl⟩

theorem place_exactly : Audit.Place.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table place_row h unique)

end Percolator.LimitBook.Proofs
