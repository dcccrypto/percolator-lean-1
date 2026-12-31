import Percolator.Core.Proofs.TradeWithMatcherWords
import LeanSVM.Verify.OfferCallProof
import LeanSVM.Verify.OfferCallCopy

/-!
# Op 23: the second pass, as compiled, does what `stepCalc` says
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TradeWithMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall
open LeanSVM.Verify.DslArith LeanSVM.Verify.Query Percolator

/-! ### The sums -/

/-- The state after the step, from the state before it and what the fill gives. -/
def summed (s : St) (v : Filled) : St :=
  ⟨s.dT + v.n.debt, s.fT + v.n.freed, s.gT + v.n.gets, s.pT + v.n.pays, s.counts + ((if v.n.needsInitial then 1 else 0)
    + if v.k.needsInitial then 65536 else 0),
    s.dM + v.k.debt, s.fM + v.k.freed, s.gM + v.k.gets, s.pM + v.k.pays, s.slot,
    s.credT + v.creditA, s.credM + v.creditB⟩

def Room (s : St) (v : Filled) : Prop :=
  s.dT.toNat + v.n.debt.toNat < 2 ^ 64 ∧ s.fT.toNat + v.n.freed.toNat < 2 ^ 64 ∧
  s.gT.toNat + v.n.gets.toNat < 2 ^ 64 ∧ s.pT.toNat + v.n.pays.toNat < 2 ^ 64 ∧
  s.counts.toNat + ((if v.n.needsInitial then 1 else 0) + if v.k.needsInitial then 65536 else 0 : UInt64).toNat <
    2 ^ 64 ∧
  s.dM.toNat + v.k.debt.toNat < 2 ^ 64 ∧ s.fM.toNat + v.k.freed.toNat < 2 ^ 64 ∧
  s.gM.toNat + v.k.gets.toNat < 2 ^ 64 ∧ s.pM.toNat + v.k.pays.toNat < 2 ^ 64 ∧
  s.credT.toNat + v.creditA.toNat < 2 ^ 64 ∧ s.credM.toNat + v.creditB.toNat < 2 ^ 64

private theorem add_eval (a b : UInt64) :
    (checkedAdd a b).eval = if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) else .error Err.arithmeticOverflow := rfl

private theorem add_then {β : Type} (a b : UInt64) (f : UInt64 → Scalar β) {P : Prop} [Decidable P] (r : β)
    (rest : (P → (f (a + b)).eval = .ok r) ∧ (¬P → ∃ e, (f (a + b)).eval = .error e)) :
    (a.toNat + b.toNat < 2 ^ 64 ∧ P → (checkedAdd a b >>= f).eval = .ok r) ∧
    (¬(a.toNat + b.toNat < 2 ^ 64 ∧ P) → ∃ e, (checkedAdd a b >>= f).eval = .error e) := by
  rw [Scalar.eval_bind, add_eval]
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [ite_eq_left h]
    exact ⟨fun both => rest.1 both.2, fun no => rest.2 fun p => no ⟨h, p⟩⟩
  · rw [ite_eq_right h]
    exact ⟨fun both => absurd both.1 h, fun _ => ⟨_, rfl⟩⟩

private theorem add_last {β : Type} (a b : UInt64) (f : UInt64 → Scalar β) (r : β) (rest : (f (a + b)).eval = .ok r) :
    (a.toNat + b.toNat < 2 ^ 64 → (checkedAdd a b >>= f).eval = .ok r) ∧
    (¬a.toNat + b.toNat < 2 ^ 64 → ∃ e, (checkedAdd a b >>= f).eval = .error e) := by
  rw [Scalar.eval_bind, add_eval]
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [ite_eq_left h]
    exact ⟨fun _ => rest, fun no => absurd h no⟩
  · rw [ite_eq_right h]
    exact ⟨fun yes => absurd yes h, fun _ => ⟨_, rfl⟩⟩

/-- `tally` fails exactly if a sum does not fit. Both trades end their step with it. -/
theorem tally_eval (s : St) (v : Filled) :
    (Room s v → (tally s v).eval = .ok ⟨v, summed s v⟩) ∧ (¬Room s v → ∃ e, (tally s v).eval = .error e) := by
  unfold tally Room
  refine add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _
    (add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _
    (add_last _ _ _ _ ?_))))))))))
  rfl

/-! ### `work` -/

/-- A word that is there already need not be written. -/
theorem word_there (p : Ptr) (s : SvmState) (before after : Contract.Words) (o v : UInt64)
    (there : (Contract.writeWords p s before).readU64 (p + o) = v) :
    Contract.writeWords p s (before ++ (o, v) :: after) = Contract.writeWords p s (before ++ after) := by
  have same := MemBytes.writeU64_readU64_self (Contract.writeWords p s before) (p + o)
  rw [there] at same
  rw [LeanSVM.Verify.DslStageCheckKit.writeWords_append, LeanSVM.Verify.DslStageCheckKit.writeWords_append]
  change Contract.writeWords p ((Contract.writeWords p s before).writeU64 (p + o) v) after = _
  rw [same]

/-- The state after the step: the slot in it is not written, it stays. -/
theorem state_kept (run : Ptr) (s : SvmState) (a b c d e f g h i j k l : UInt64) (fit : run.toNat + 288 < 2 ^ 64)
    (slot : s.readU64 (run + 264) = j) :
    Contract.writeWords run s [(192, a), (200, b), (208, c), (216, d), (224, e), (232, f), (240, g), (248, h),
        (256, i), (264, j), (272, k), (280, l)] =
      Contract.writeWords run s [(192, a), (200, b), (208, c), (216, d), (224, e), (232, f), (240, g), (248, h),
        (256, i), (272, k), (280, l)] := by
  refine word_there run s [(192, a), (200, b), (208, c), (216, d), (224, e), (232, f), (240, g), (248, h), (256, i)]
    [(272, k), (280, l)] 264 j ?_
  rw [readU64_writeWords run 288 fit 264 (by decide) (by decide) _ (by simp) s, ← slot]
  rfl

private theorem write_word (s : SvmState) (p : Ptr) (a : UInt64) : InMemory.write s p a = s.writeU64 (p + 0) a := rfl

private theorem write_pair {α β : Type} [InMemory α] [InMemory β] (s : SvmState) (p : Ptr) (x : α × β) :
    InMemory.write s p x = InMemory.write (InMemory.write s p x.1) (p + InMemory.size α) x.2 := rfl

private theorem read_word (s : SvmState) (p : Ptr) : InMemory.read (α := UInt64) s p = s.readU64 (p + 0) := rfl

private theorem read_pair {α β : Type} [InMemory α] [InMemory β] (s : SvmState) (p : Ptr) :
    InMemory.read (α := α × β) s p = (InMemory.read s p, InMemory.read s (p + InMemory.size α)) := rfl

private theorem size_word : InMemory.size UInt64 = 8 := rfl

private abbrev Words12 := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
  UInt64 × UInt64

theorem store_state (run : Ptr) (x : St) (s : SvmState) :
    InMemory.store (run + 192) x s = .ok () (Contract.writeWords run s
      [(192, x.dT), (200, x.fT), (208, x.gT), (216, x.pT), (224, x.counts), (232, x.dM), (240, x.fM), (248, x.gM),
        (256, x.pM), (264, x.slot), (272, x.credT), (280, x.credM)]) := by
  have tuple : InMemory.write s (run + 192) x = InMemory.write (α := Words12) s (run + 192)
      (x.dT, x.fT, x.gT, x.pT, x.counts, x.dM, x.fM, x.gM, x.pM, x.slot, x.credT, x.credM) := rfl
  rw [InMemory.store_eq, tuple]
  simp only [write_pair, write_word, size_word, Contract.writeWords, UInt64.add_assoc, UInt64.reduceAdd,
    UInt64.add_zero]

theorem load_state (run : Ptr) (s : SvmState) :
    InMemory.load (α := St) (run + 192) s = .ok
      ⟨s.readU64 (run + 192), s.readU64 (run + 200), s.readU64 (run + 208), s.readU64 (run + 216),
        s.readU64 (run + 224), s.readU64 (run + 232), s.readU64 (run + 240), s.readU64 (run + 248),
        s.readU64 (run + 256), s.readU64 (run + 264), s.readU64 (run + 272), s.readU64 (run + 280)⟩ s := by
  have tuple : InMemory.read (α := St) s (run + 192) =
      (fun x : Words12 => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2⟩ : St)) (InMemory.read s (run + 192)) := rfl
  rw [InMemory.load_eq, tuple]
  simp only [read_pair, read_word, size_word, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero]

theorem copied_inside (s : SvmState) (src : Ptr) (m : Nat) (l : List (UInt64 × UInt64))
    (writes : ∀ w ∈ l, w.2.toNat + 8 ≤ m) : ∀ f ∈ copied s src l, f.1.toNat + 8 ≤ m := fun f at_ => by
  obtain ⟨w, mem, rfl⟩ := List.mem_map.mp at_
  exact writes w mem

/-- A copy into the room, after the words `acc` are in it. -/
theorem into_room (src buf : Ptr) (n : Nat) (top : buf.toNat + 944 < 2 ^ 64) (fit : src.toNat + n < 2 ^ 64)
    (apart : src.toNat + n ≤ buf.toNat ∨ buf.toNat + 944 ≤ src.toNat) (s : SvmState) (acc : Contract.Words)
    (inside : ∀ f ∈ acc, f.1.toNat + 8 ≤ 944) (l : List (UInt64 × UInt64))
    (fits : ∀ w ∈ l, w.1.toNat + 8 ≤ n ∧ w.2.toNat + 8 ≤ 944) :
    copyWords src buf l (Contract.writeWords buf s acc) =
      .ok () (Contract.writeWords buf s (acc ++ copied s src l)) := by
  rw [copyWords_run src buf n 944 fit top apart l fits,
    copied_kept buf src 944 n top fit apart acc inside s l (fun w at_ => (fits w at_).1),
    ← LeanSVM.Verify.DslStageCheckKit.writeWords_append]

theorem writeWords_frame (p : Ptr) : ∀ (fs : Contract.Words) (s : SvmState),
    Contract.writeWords p s fs = { s with mem := (Contract.writeWords p s fs).mem }
  | [], _ => rfl
  | f :: rest, s => (writeWords_frame p rest (s.writeU64 (p + f.1) f.2)).trans rfl

/-- The end of `stepWork`: from `out` to the accounts and the state. -/
def copyBack (run out d rt rm : Ptr) : SolanaM Unit := do
  copyWords out d
    [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360), (40, 368), (48, 376), (56, 384), (64, 352), (72, 400),
      (80, 296), (88, 440), (96, 448)]
  copyWords out rt [(160, 0), (168, 48), (176, 56), (184, 64), (192, 72), (200, 80), (208, 88)]
  copyWords out rm [(240, 0), (248, 48), (256, 56), (264, 64), (272, 72), (280, 80), (288, 88)]
  addWords run out [(192, 320), (200, 328), (208, 336), (216, 344), (224, 352), (232, 360), (240, 368), (248, 376),
    (256, 384), (272, 400), (280, 408)]

theorem copyBack_works (run buf out d rt rm : Ptr) (s s1 : SvmState) (L : Contract.Words) (st : St) (v : Filled)
    (h6 : Contract.writeWords buf s L = s1)
    (i8 : ∀ f ∈ L, f.1.toNat + 8 ≤ 944)
    (est : st = ⟨s.readU64 (run + 192), s.readU64 (run + 200), s.readU64 (run + 208), s.readU64 (run + 216),
      s.readU64 (run + 224), s.readU64 (run + 232), s.readU64 (run + 240), s.readU64 (run + 248),
      s.readU64 (run + 256), s.readU64 (run + 264), s.readU64 (run + 272), s.readU64 (run + 280)⟩)
    (base : Nat) (low : 288 ≤ base) (top : run.toNat + base + 944 ≤ STACK_MEM_HI.toNat)
    (bufNat : buf.toNat = run.toNat + base)
    (outNat : out.toNat = buf.toNat + 528)
    (dHi : STACK_MEM_HI.toNat ≤ d.toNat) (dFit : d.toNat + 472 < 2 ^ 64)
    (rtHi : STACK_MEM_HI.toNat ≤ rt.toNat) (rtFit : rt.toNat + 96 < 2 ^ 64)
    (rmHi : STACK_MEM_HI.toNat ≤ rm.toNat) (rmFit : rm.toNat + 96 < 2 ^ 64) :
    Rep.Matches (copyBack run out d rt rm (Contract.writeWords out s1 (fillOut v))) (tally st v).eval
      fun w _ s' => ∃ s0, s0 = { s with mem := s0.mem } ∧
        (∀ x : Ptr, x.toNat < buf.toNat ∨ buf.toNat + 944 ≤ x.toNat → s0.mem x = s.mem x) ∧
        Rep.written call w d rt rm run s0 = .ok () s' := by
  have small : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have top64 : buf.toNat + 944 < 2 ^ 64 := by omega
  unfold copyBack
  generalize h7 : Contract.writeWords out s1 (fillOut v) = s2
  have oInside := out_inside v
  have out_at : ∀ (o w : UInt64), o.toNat + 8 ≤ 416 → o.toNat % 8 = 0 → (fillOut v).reverse.lookup o = some w →
      s2.readU64 (out + o) = w := fun o w inside even found =>
    h7 ▸ out_read s1 out (by omega) v o w inside even found
  have bw := out_bw s1 out (by omega) v
  have tw := out_tw s1 out (by omega) v
  have mw := out_mw s1 out (by omega) v
  rw [h7] at bw tw mw
  have c5 := copyWords_run out d 416 472 (by omega) dFit (.inl (by omega))
    [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360), (40, 368), (48, 376), (56, 384), (64, 352), (72, 400),
    (80, 296), (88, 440), (96, 448)] (by decide) s2
  rw [bw] at c5
  rw [CheckedDispatch.bind_ok c5]
  generalize h8 : Contract.writeWords d s2 (bookWords v.book).words = s3
  have dIn : ∀ f ∈ (bookWords v.book).words, f.1.toNat + 8 ≤ 472 := by
    rw [← bw]
    exact copied_inside s2 out 472 _ (by decide)
  have c6 := copyWords_run out rt 416 96 (by omega) rtFit (.inl (by omega))
    [(160, 0), (168, 48), (176, 56), (184, 64), (192, 72), (200, 80), (208, 88)] (by decide) s3
  rw [← h8, copied_kept d out 472 416 dFit (by omega) (.inl (by omega)) _ dIn s2 _ (by decide), tw, h8] at c6
  rw [CheckedDispatch.bind_ok c6]
  generalize h9 : Contract.writeWords rt s3 (positionWords v.a).words = s4
  have tIn : ∀ f ∈ (positionWords v.a).words, f.1.toNat + 8 ≤ 96 := by
    rw [← tw]
    exact copied_inside s2 out 96 _ (by decide)
  have c7 := copyWords_run out rm 416 96 (by omega) rmFit (.inl (by omega))
    [(240, 0), (248, 48), (256, 56), (264, 64), (272, 72), (280, 80), (288, 88)] (by decide) s4
  rw [← h9, copied_kept rt out 96 416 rtFit (by omega) (.inl (by omega)) _ tIn s3 _ (by decide), ← h8,
    copied_kept d out 472 416 dFit (by omega) (.inl (by omega)) _ dIn s2 _ (by decide), mw, h8, h9] at c7
  rw [CheckedDispatch.bind_ok c7]
  generalize h10 : Contract.writeWords rm s4 (positionWords v.b).words = s5
  have mIn : ∀ f ∈ (positionWords v.b).words, f.1.toNat + 8 ≤ 96 := by
    rw [← mw]
    exact copied_inside s2 out 96 _ (by decide)
  -- what lies below the stack's top stays through the writes to the accounts
  have under : ∀ q : Ptr, q.toNat + 8 ≤ STACK_MEM_HI.toNat → s5.readU64 q = s2.readU64 q := fun q low => by
    rw [← h10, kept64 rm q 96 rmFit (by omega) (.inl (by omega)) _ mIn, ← h9,
      kept64 rt q 96 rtFit (by omega) (.inl (by omega)) _ tIn, ← h8,
      kept64 d q 472 dFit (by omega) (.inl (by omega)) _ dIn]
  have state : ∀ (o : UInt64), o.toNat + 8 ≤ 288 → s5.readU64 (run + o) = s.readU64 (run + o) := fun o fits => by
    have : (run + o).toNat = run.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    rw [under _ (by omega), ← h7,
      kept64 out _ 416 (by omega) (by omega) (.inl (by omega)) _ (fun f at_ => (oInside f at_).1), ← h6,
      kept64 buf _ 944 top64 (by omega) (.inl (by omega)) _ i8]
  have tally : ∀ (o w : UInt64), o.toNat + 8 ≤ 416 → o.toNat % 8 = 0 → (fillOut v).reverse.lookup o = some w →
      s5.readU64 (out + o) = w := fun o w inside even found => by
    have : (out + o).toNat = out.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    rw [under _ (by omega)]
    exact out_at o w inside even found
  have adding := addWords_run run out 288 416 (by omega) (by omega) (.inr (by omega))
    [(192, 320), (200, 328), (208, 336), (216, 344), (224, 352), (232, 360), (240, 368), (248, 376), (256, 384),
      (272, 400), (280, 408)] (by decide) (by decide) s5
  have fitsIff : SumsFit s5 run out [(192, 320), (200, 328), (208, 336), (216, 344), (224, 352), (232, 360),
    (240, 368), (248, 376), (256, 384), (272, 400), (280, 408)] ↔ Room st v := by
    unfold SumsFit Room
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [state 192 (by decide), state 200 (by decide), state 208 (by decide), state 216 (by decide),
      state 224 (by decide), state 232 (by decide), state 240 (by decide), state 248 (by decide),
      state 256 (by decide), state 272 (by decide), state 280 (by decide),
      tally 320 _ (by decide) (by decide) rfl, tally 328 _ (by decide) (by decide) rfl,
      tally 336 _ (by decide) (by decide) rfl, tally 344 _ (by decide) (by decide) rfl,
      tally 352 _ (by decide) (by decide) rfl, tally 360 _ (by decide) (by decide) rfl,
      tally 368 _ (by decide) (by decide) rfl, tally 376 _ (by decide) (by decide) rfl,
      tally 384 _ (by decide) (by decide) rfl, tally 400 _ (by decide) (by
        decide) rfl, tally 408 _ (by decide) (by decide) rfl, est]
  by_cases fits : Room st v
  · rw [(tally_eval st v).1 fits]
    have sums : added s5 run out [(192, 320), (200, 328), (208, 336), (216, 344), (224, 352), (232, 360), (240,
      368), (248, 376), (256, 384), (272, 400), (280, 408)] =
        [(192, st.dT + v.n.debt), (200, st.fT + v.n.freed), (208, st.gT + v.n.gets), (216, st.pT + v.n.pays),
          (224, st.counts + ((if v.n.needsInitial then 1 else 0) + if v.k.needsInitial then 65536 else 0)), (232,
            st.dM + v.k.debt), (240, st.fM + v.k.freed),
          (248, st.gM + v.k.gets), (256, st.pM + v.k.pays), (272, st.credT + v.creditA),
          (280, st.credM + v.creditB)] := by
      change [(192, s5.readU64 (run + 192) + s5.readU64 (out + 320)), (200,
        s5.readU64 (run + 200) + s5.readU64 (out + 328)), (208, s5.readU64 (run + 208) + s5.readU64 (out + 336)),
          (216, s5.readU64 (run + 216) + s5.readU64 (out + 344)), (224,
            s5.readU64 (run + 224) + s5.readU64 (out + 352)), (232,
              s5.readU64 (run + 232) + s5.readU64 (out + 360)), (240,
                s5.readU64 (run + 240) + s5.readU64 (out + 368)), (248,
                  s5.readU64 (run + 248) + s5.readU64 (out + 376)), (256,
                    s5.readU64 (run + 256) + s5.readU64 (out + 384)), (272,
                        s5.readU64 (run + 272) + s5.readU64 (out + 400)), (280,
                          s5.readU64 (run + 280) + s5.readU64 (out + 408))] = _
      rw [state 192 (by decide), state 200 (by decide), state 208 (by decide), state 216 (by decide),
        state 224 (by decide), state 232 (by decide), state 240 (by decide), state 248 (by decide),
        state 256 (by decide), state 272 (by decide), state 280 (by decide),
        tally 320 _ (by decide) (by decide) rfl, tally 328 _ (by decide) (by decide) rfl,
        tally 336 _ (by decide) (by decide) rfl, tally 344 _ (by decide) (by decide) rfl,
        tally 352 _ (by decide) (by decide) rfl, tally 360 _ (by decide) (by decide) rfl,
        tally 368 _ (by decide) (by decide) rfl, tally 376 _ (by decide) (by decide) rfl,
        tally 384 _ (by decide) (by decide) rfl, tally 400 _ (by decide)
          (by decide) rfl, tally 408 _ (by decide) (by decide) rfl, est]
    have done := adding.1 (fitsIff.mpr fits)
    rw [sums] at done
    refine ⟨(), _, done, s2, ?_, ?_, ?_⟩
    · rw [← h7, ← h6, writeWords_frame out (fillOut v), writeWords_frame buf L]
    · intro x outside_
      change x.toNat < buf.toNat ∨ buf.toNat + 944 ≤ x.toNat at outside_
      rw [← h7, LeanSVM.Verify.DslCreateRecord.writeWords_outside (p := out) (x := x) (n := 416) (by omega)
          (by
            unfold inSpanNat
            omega) _ _ (fun f at_ => (oInside f at_).1), ← h6,
        LeanSVM.Verify.DslCreateRecord.writeWords_outside (p := buf) (x := x) (n := 944) top64
          (by
            unfold inSpanNat
            omega) _ _ i8]
    · change Rep.written call ⟨v, summed st v⟩ d rt rm run s2 = _
      unfold Rep.written
      rw [CheckedDispatch.bind_ok (Rep.emit_run _ _ _), CheckedDispatch.bind_ok (Rep.emit_run _ _ _),
        CheckedDispatch.bind_ok (Rep.emit_run _ _ _)]
      change InMemory.store (run + 192) (summed st v) _ = _
      rw [store_state]
      change SvmStep.ok () (Contract.writeWords run (Contract.writeWords rm (Contract.writeWords rt
        (Contract.writeWords d s2 (bookWords v.book).words) (positionWords v.a).words) (positionWords v.b).words) _) = _
      rw [h8, h9, h10]
      exact congrArg (SvmStep.ok ()) (state_kept run s5 _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by
        rw [state 264 (by decide), est]
        rfl))
  · obtain ⟨e, fails⟩ := (tally_eval st v).2 fits
    rw [fails]
    exact adding.2 fun all => fits (fitsIff.mp all)

theorem stepWork_works : Rep.Works call 944 stepWork := by
  intro run leg ans d rt rm s st g l a row p q top hl hans hd hrt hrm hleg hquote hrow hp hq _ hst buf
  have size : stackSize call = 880 := rfl
  have hbuf : buf = run + 880 := rfl
  have small : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  rw [size] at top
  have bufNat : buf.toNat = run.toNat + 880 := by
    rw [hbuf]
    exact u64_add_toNat_noWrap (show run.toNat + 880 < 2 ^ 64 by omega)
  obtain ⟨dHi, dFit⟩ := hd
  obtain ⟨rtHi, rtFit⟩ := hrt
  obtain ⟨rmHi, rmFit⟩ := hrm
  obtain ⟨lHi, lFit⟩ := hl
  obtain ⟨aHi, aFit⟩ := hans
  change ans.toNat + 16 < 2 ^ 64 at aFit
  replace dFit : d.toNat + 472 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) dFit
  change STACK_MEM_HI.toNat ≤ d.toNat at dHi
  -- what the views read
  have erow : row = ⟨s.readU64 (d + 304), s.readU64 (d + 320), s.readU64 (d + 336), s.readU64 (d + 312),
      s.readU64 (d + 328), s.readU64 (d + 344), s.readU64 (d + 360), s.readU64 (d + 368), s.readU64 (d + 376),
      s.readU64 (d + 384), s.readU64 (d + 352), s.readU64 (d + 400), s.readU64 (d + 296), s.readU64 (d + 280),
      s.readU64 (d + 208), s.readU64 (d + 216), s.readU64 (d + 256), s.readU64 (d + 0), s.readU64 (d + 232),
      s.readU64 (d + 248), s.readU64 (d + 240), s.readU64 (d + 272), s.readU64 (d + 288), s.readU64 (d + 440),
      s.readU64 (d + 448)⟩ :=
    (SvmStep.ok.inj (hrow.symm.trans (show call.perAnswer.row.run d s = .ok _ s from rfl))).1
  have ep : p = positionOf (s.readU64 (rt + 0)) (s.readU64 (rt + 48)) (s.readU64 (rt + 56))
      (s.readU64 (rt + 64)) (s.readU64 (rt + 72)) (s.readU64 (rt + 80)) (s.readU64 (rt + 88)) :=
    (SvmStep.ok.inj (hp.symm.trans (show call.perAnswer.position.run rt s = .ok _ s from rfl))).1
  have eq_ : q = positionOf (s.readU64 (rm + 0)) (s.readU64 (rm + 48)) (s.readU64 (rm + 56))
      (s.readU64 (rm + 64)) (s.readU64 (rm + 72)) (s.readU64 (rm + 80)) (s.readU64 (rm + 88)) :=
    (SvmStep.ok.inj (hq.symm.trans (show call.perAnswer.position.run rm s = .ok _ s from rfl))).1
  have el : l = ⟨s.readU8 (leg + 0), s.readU8 (leg + 1), s.readU64 (leg + 2), s.readU64 (leg + 10)⟩ :=
    (SvmStep.ok.inj (hleg.symm.trans (show call.reads.leg.run leg s = .ok _ s from rfl))).1
  have ea : a = ⟨s.readU64 (ans + 0), s.readU64 (ans + 8)⟩ :=
    (SvmStep.ok.inj (hquote.symm.trans (show call.asks.record.run ans s = .ok _ s from rfl))).1
  have est := (SvmStep.ok.inj (hst.symm.trans (load_state run s))).1
  -- bringing the words into the room
  have top64 : buf.toNat + 944 < 2 ^ 64 := by omega
  have leg8 : ∀ (k : Nat), k < 18 → ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) →
      (Contract.writeWords buf s acc).readU8 (leg + UInt64.ofNat k) = s.readU8 (leg + UInt64.ofNat k) :=
    fun k small' acc inside => by
      have : (leg + UInt64.ofNat k).toNat = leg.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
      exact kept8 buf _ 944 top64 (by omega) acc inside s
  have leg64 : ∀ (o : UInt64), o.toNat + 8 ≤ 18 → ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) →
      (Contract.writeWords buf s acc).readU64 (leg + o) = s.readU64 (leg + o) := fun o small' acc inside => by
    have : (leg + o).toNat = leg.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact kept64 buf _ 944 top64 (by omega) (by omega) acc inside s
  have store : ∀ (acc : Contract.Words) (o v : UInt64), o.toNat + 8 ≤ 944 →
      storeU64 buf o v (Contract.writeWords buf s acc) =
        .ok () (Contract.writeWords buf s (acc ++ [(o, v)])) := fun acc o v fits => by
    have : (buf + o).toNat = buf.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    rw [(TxForward.fwd_storeU64 buf o v _ (by omega)).run, LeanSVM.Verify.DslStageCheckKit.writeWords_append]
    rfl
  -- the words of the room
  generalize h1 : copied s d [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88),
    (376, 96), (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344),
    (0, 352), (232, 368), (248, 376), (240, 384), (288, 400), (264, 408), (272, 48), (440, 56), (448, 64)] = a1
  have i1 : ∀ f ∈ a1, f.1.toNat + 8 ≤ 944 := h1 ▸ copied_inside s d 944 _ (by decide)
  have c1 := into_room d buf 472 top64 dFit (.inr (by omega)) s [] (by simp) _
    (show ∀ w ∈ ([(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88),
      (376, 96), (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344),
      (0, 352), (232, 368), (248, 376), (240, 384), (288, 400), (264, 408), (272, 48), (440, 56), (448, 64)] :
        List (UInt64 × UInt64)),
      w.1.toNat + 8 ≤ 472 ∧ w.2.toNat + 8 ≤ 944 by decide)
  rw [h1, List.nil_append] at c1
  change copyWords d buf _ s = _ at c1
  unfold stepWork
  rw [CheckedDispatch.bind_ok c1]
  generalize h2 : copied s run [(264, 72)] = a2
  have i2 : ∀ f ∈ a1 ++ a2, f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i1, h2 ▸ copied_inside s run 944 _ (by decide)⟩
  have c2 := into_room run buf 288 top64 (by omega) (.inl (by omega)) s a1 i1 [(264, 72)] (by decide)
  rw [h2] at c2
  rw [CheckedDispatch.bind_ok c2]
  generalize h3 : copied s rt [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] = a3
  have i3 : ∀ f ∈ a1 ++ a2 ++ a3, f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i2, h3 ▸ copied_inside s rt 944 _ (by decide)⟩
  have c3 := into_room rt buf 96 top64 rtFit (.inr (by omega)) s (a1 ++ a2) i2
    [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] (by decide)
  rw [h3] at c3
  rw [CheckedDispatch.bind_ok c3]
  generalize h4 : copied s rm [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)] = a4
  have i4 : ∀ f ∈ a1 ++ a2 ++ a3 ++ a4, f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i3, h4 ▸ copied_inside s rm 944 _ (by decide)⟩
  have c4 := into_room rm buf 96 top64 rmFit (.inr (by omega)) s (a1 ++ a2 ++ a3) i3
    [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)] (by decide)
  rw [h4] at c4
  rw [CheckedDispatch.bind_ok c4]
  clear_value buf
  have word : ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) → ∀ (o : UInt64), o.toNat + 8 ≤ 18 →
      loadU64 leg o (Contract.writeWords buf s acc) = .ok (s.readU64 (leg + o)) (Contract.writeWords buf s acc) :=
    fun acc inside o small' => by rw [(TxForward.fwd_loadU64 leg o _).run, leg64 o small' acc inside]
  have byte : ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) → ∀ (k : Nat), k < 18 →
      loadU8 leg (UInt64.ofNat k) (Contract.writeWords buf s acc) =
        .ok (s.readU8 (leg + UInt64.ofNat k)) (Contract.writeWords buf s acc) :=
    fun acc inside k small' => by rw [(TxForward.fwd_loadU8 leg _ _).run, leg8 k small' acc inside]
  have grow : ∀ (acc : Contract.Words) (o v : UInt64), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) → o.toNat + 8 ≤ 944 →
      ∀ f ∈ acc ++ [(o, v)], f.1.toNat + 8 ≤ 944 :=
    fun acc o v inside fits => List.forall_mem_append.mpr ⟨inside, List.forall_mem_singleton.mpr fits⟩
  have b1 : loadU8 leg 1 (Contract.writeWords buf s (a1 ++ a2 ++ a3 ++ a4)) = _ := byte _ i4 1 (by decide)
  rw [CheckedDispatch.bind_ok b1, CheckedDispatch.bind_ok (store _ 480 _ (by decide))]
  have i5 := grow _ 480 (s.readU8 (leg + UInt64.ofNat 1)).toUInt64 i4 (by decide)
  have b0 := byte _ i5 0 (by decide)
  change loadU8 leg 0 _ = _ at b0
  rw [CheckedDispatch.bind_ok b0, CheckedDispatch.bind_ok (store _ 488 _ (by decide))]
  have i6 := grow _ 488 (s.readU8 (leg + UInt64.ofNat 0)).toUInt64 i5 (by decide)
  rw [CheckedDispatch.bind_ok (word _ i6 2 (by decide)), CheckedDispatch.bind_ok (store _ 496 _ (by decide))]
  have i7 := grow _ 496 (s.readU64 (leg + 2)) i6 (by decide)
  rw [CheckedDispatch.bind_ok (word _ i7 10 (by decide)), CheckedDispatch.bind_ok (store _ 504 _ (by decide))]
  have i8 := grow _ 504 (s.readU64 (leg + 10)) i7 (by decide)
  have c5 := into_room ans buf 16 top64 aFit (.inr (by omega)) s _ i8 [(0, 512), (8, 520)] (by decide)
  rw [CheckedDispatch.bind_ok c5]
  have i9 := List.forall_mem_append.mpr ⟨i8, copied_inside s ans 944 [(0, 512), (8, 520)] (by decide)⟩
  generalize h5 : a1 ++ a2 ++ a3 ++ a4 ++ [(480, (s.readU8 (leg + UInt64.ofNat 1)).toUInt64)] ++
    [(488, (s.readU8 (leg + UInt64.ofNat 0)).toUInt64)] ++ [(496, s.readU64 (leg + 2))] ++
    [(504, s.readU64 (leg + 10))] ++ copied s ans [(0, 512), (8, 520)] = L at i9 ⊢
  generalize h6 : Contract.writeWords buf s L = s1
  have calc_is : fillIn s1 buf =
      fillCalc l.buys.toUInt64 l.onlyReduce.toUInt64 l.qty l.limit a.price a.size st.slot row p q := by
    have same : L = roomWords s run leg ans d rt rm := by
      rw [← h5, ← h1, ← h2, ← h3, ← h4]
      simp only [roomWords, List.append_assoc, List.cons_append, List.nil_append,
        show UInt64.ofNat 0 = (0 : UInt64) from rfl, show UInt64.ofNat 1 = (1 : UInt64) from rfl]
    rw [← h6, same, in_calc s buf run leg ans d rt rm top64 (same ▸ i9), erow, ep, eq_, el, ea, est]
  have outNat : (buf + 528).toNat = buf.toNat + 528 := u64_add_toNat_noWrap (show buf.toNat + 528 < 2 ^ 64 by
    omega)
  rw [calcF_is]
  generalize hout : buf + 528 = out at outNat ⊢
  change Rep.Matches ((fillWords buf out >>= _) s1) (stepCalc st l a row p q).eval _
  cases fill : (fillCalc l.buys.toUInt64 l.onlyReduce.toUInt64 l.qty l.limit a.price a.size st.slot row p q).eval with
  | error code =>
    have fails : (stepCalc st l a row p q).eval = .error code := by
      unfold stepCalc
      rw [Scalar.eval_bind, fill]
      rfl
    rw [fails]
    have run_ : (fillIn s1 buf).run s1 = .err code s1 := (Scalar.run_err_iff ..).mpr (calc_is ▸ fill)
    refine ⟨code, s1, ?_⟩
    have : fillWords buf out s1 = .err code s1 := by
      rw [fillWords_run]
      simp only [Bind.bind, SolanaM.bind, run_]
    simp only [Bind.bind, SolanaM.bind, this]
  | ok v =>
    have run_ : (fillIn s1 buf).run s1 = .ok v s1 := (Scalar.run_ok_iff ..).mpr (calc_is ▸ fill)
    have stored : fillWords buf out s1 = .ok () (Contract.writeWords out s1 (fillOut v)) := by
      rw [fillWords_run, CheckedDispatch.bind_ok run_]
    rw [CheckedDispatch.bind_ok stored]
    change Rep.Matches (copyBack run out d rt rm (Contract.writeWords out s1 (fillOut v))) _ _
    have after : (stepCalc st l a row p q).eval = (tally st v).eval := by
      unfold stepCalc
      rw [Scalar.eval_bind, fill]
      rfl
    rw [after]
    exact copyBack_works run buf out d rt rm s s1 L st v h6 i9 est 880 (by decide) top bufNat outNat dHi dFit
      rtHi rtFit rmHi rmFit

end Percolator.Core.Impl.TradeWithMatcher
