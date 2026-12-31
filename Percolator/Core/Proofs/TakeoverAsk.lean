import Percolator.Core.Compiled.Takeover
import Percolator.Core.Proofs.TradeAsk

/-!
# Op 15: the first pass, as compiled, does what `lookCalc` says

The market and the two records are read as for Op 11 (`TradeAsk`).
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TakeoverProgram
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.OfferCall.Rep
open LeanSVM.Verify.OfferCall.Ask LeanSVM.Verify.HandlerContract Percolator
open LeanSVM.Verify.OfferCall.OfferCall (zeros put)
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Impl.TradeRecords
open Percolator.Core.Impl.TradeWithMatcher (w p positionAt)
open Percolator.Core.Impl.Trade (wd marketIn posIn scalarRun loadOk positionAt_run outWords outKeys_ word_same
  copied_same Place)

theorem askF_is : askF = askCalc := by
  funext i o
  exact DslEvent.verifiedBody_eq ..

/-- What `askCalc` computes from its input buffer. -/
def calcOf (s : SvmState) (i : Ptr) : Except UInt64 (UInt64 × UInt64 × UInt64) :=
  (lookCalc (wd s i 34) (wd s i 35) (wd s i 36) (wd s i 37) (wd s i 38) (wd s i 39) (wd s i 40) (marketIn s i)
    (posIn s i 20) (posIn s i 27)).eval >>= fun r => .ok r

theorem askCalc_run (i o : Ptr) (s : SvmState) (oFit : o.toNat + 72 < 2 ^ 64) :
    Matches (askCalc i o s) (calcOf s i) fun r _ s' => s' = Contract.writeWords o s (outWords r) := by
  have store : ∀ (off v : UInt64) (t : SvmState), off.toNat ≤ 64 →
      storeU64 o off v t = .ok () (t.writeU64 (o + off) v) := fun off v t le => by
    have : (o + off).toNat = o.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact (TxForward.fwd_storeU64 o off v t (by omega)).run
  unfold askCalc w p
  repeat refine Ask.step_ok (loadOk _ _ _) ?_
  refine Ask.step_ok (positionAt_run _ _ _) ?_
  refine Ask.step_ok (positionAt_run _ _ _) ?_
  repeat refine Ask.step_ok (loadOk _ _ _) ?_
  unfold calcOf marketIn wd
  refine Matches.bind (scalarRun _ s) ?_
  rintro ⟨gains, other, flags⟩ _ _ - ⟨rfl, rfl⟩
  dsimp only
  refine Ask.step_ok (store (0 * 8) _ _ (by decide)) ?_
  refine Ask.step_ok (store (1 * 8) _ _ (by decide)) ?_
  exact ⟨(), _, store (2 * 8) _ _ (by decide), rfl⟩

/-! ### The words that `askWork` puts into its room -/

def roomW (s : SvmState) (run legPtr data pt pm : Ptr) : Contract.Words :=
  copied s data [(8, 0), (304, 8), (320, 16), (336, 24), (312, 32), (328, 40), (344, 48), (360, 56), (368, 64),
      (376, 72), (384, 80), (280, 88), (208, 96), (216, 104), (256, 112), (0, 120), (288, 128), (264, 136)] ++
    copied s pt [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] ++
    copied s pm [(0, 216), (48, 224), (56, 232), (64, 240), (72, 248), (80, 256), (88, 264)] ++
    copied s run [(96, 272), (128, 280), (272, 296), (256, 304), (264, 312), (280, 320)] ++
    [(288, s.readU64 (legPtr + 0))]

theorem roomKeys (s : SvmState) (run legPtr data pt pm : Ptr) :
    ∀ f ∈ roomW s run legPtr data pt pm, f.1.toNat + 8 ≤ 352 ∧ f.1.toNat % 8 = 0 := by
  have only : (roomW s run legPtr data pt pm).map Prod.fst = [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104,
      112, 120, 128, 136, 160, 168, 176, 184, 192, 200, 208, 216, 224, 232, 240, 248, 256, 264, 272, 280, 296, 304,
      312, 320, 288] := rfl
  have all : ((roomW s run legPtr data pt pm).map Prod.fst).all
      (fun k => decide (k.toNat + 8 ≤ 352 ∧ k.toNat % 8 = 0)) = true := by
    rw [only]
    rfl
  exact fun f m => of_decide_eq_true (List.all_eq_true.mp all f.1 (List.mem_map_of_mem m))

theorem look (s : SvmState) (run legPtr data pt pm i : Ptr) (fit : i.toNat + 352 < 2 ^ 64) (k v : UInt64)
    (small : k.toNat < 44) (is : (roomW s run legPtr data pt pm).reverse.lookup (k * 8) = some v) :
    wd (Contract.writeWords i s (roomW s run legPtr data pt pm)) i k = v := by
  have at_ : (k * 8).toNat = k.toNat * 8 := by
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt (by
      change k.toNat * 8 < 2 ^ 64
      omega)
  unfold wd
  rw [readU64_writeWords _ 352 fit (k * 8) (by omega) (by omega) _ (roomKeys s run legPtr data pt pm) s, is]
  rfl

theorem marketRead (s : SvmState) (run legPtr data pt pm i : Ptr) (fit : i.toNat + 352 < 2 ^ 64) :
    marketIn (Contract.writeWords i s (roomW s run legPtr data pt pm)) i =
      ⟨s.readU64 (data + 8), ⟨s.readU64 (data + 304), s.readU64 (data + 320), s.readU64 (data + 336)⟩,
        ⟨s.readU64 (data + 312), s.readU64 (data + 328), s.readU64 (data + 344)⟩, s.readU64 (data + 360),
        s.readU64 (data + 368), s.readU64 (data + 376), s.readU64 (data + 384), s.readU64 (data + 280),
        s.readU64 (data + 208), s.readU64 (data + 216), s.readU64 (data + 256), s.readU64 (data + 0),
        s.readU64 (data + 288), s.readU64 (data + 264)⟩ := by
  have l := look s run legPtr data pt pm i fit
  unfold marketIn
  rw [l 0 (s.readU64 (data + 8)) (by decide) rfl]
  rw [l 1 (s.readU64 (data + 304)) (by decide) rfl]
  rw [l 2 (s.readU64 (data + 320)) (by decide) rfl]
  rw [l 3 (s.readU64 (data + 336)) (by decide) rfl]
  rw [l 4 (s.readU64 (data + 312)) (by decide) rfl]
  rw [l 5 (s.readU64 (data + 328)) (by decide) rfl]
  rw [l 6 (s.readU64 (data + 344)) (by decide) rfl]
  rw [l 7 (s.readU64 (data + 360)) (by decide) rfl]
  rw [l 8 (s.readU64 (data + 368)) (by decide) rfl]
  rw [l 9 (s.readU64 (data + 376)) (by decide) rfl]
  rw [l 10 (s.readU64 (data + 384)) (by decide) rfl]
  rw [l 11 (s.readU64 (data + 280)) (by decide) rfl]
  rw [l 12 (s.readU64 (data + 208)) (by decide) rfl]
  rw [l 13 (s.readU64 (data + 216)) (by decide) rfl]
  rw [l 14 (s.readU64 (data + 256)) (by decide) rfl]
  rw [l 15 (s.readU64 (data + 0)) (by decide) rfl]
  rw [l 16 (s.readU64 (data + 288)) (by decide) rfl]
  rw [l 17 (s.readU64 (data + 264)) (by decide) rfl]

theorem takerRead (s : SvmState) (run legPtr data pt pm i : Ptr) (fit : i.toNat + 352 < 2 ^ 64) :
    posIn (Contract.writeWords i s (roomW s run legPtr data pt pm)) i 20 =
      positionOf (s.readU64 (pt + 0)) (s.readU64 (pt + 48)) (s.readU64 (pt + 56))
        (s.readU64 (pt + 64)) (s.readU64 (pt + 72)) (s.readU64 (pt + 80)) (s.readU64 (pt + 88)) := by
  have l := look s run legPtr data pt pm i fit
  unfold posIn
  simp only [UInt64.reduceAdd]
  rw [l 20 (s.readU64 (pt + 0)) (by decide) rfl]
  rw [l 21 (s.readU64 (pt + 48)) (by decide) rfl]
  rw [l 22 (s.readU64 (pt + 56)) (by decide) rfl]
  rw [l 23 (s.readU64 (pt + 64)) (by decide) rfl]
  rw [l 24 (s.readU64 (pt + 72)) (by decide) rfl]
  rw [l 25 (s.readU64 (pt + 80)) (by decide) rfl]
  rw [l 26 (s.readU64 (pt + 88)) (by decide) rfl]

theorem makerRead (s : SvmState) (run legPtr data pt pm i : Ptr) (fit : i.toNat + 352 < 2 ^ 64) :
    posIn (Contract.writeWords i s (roomW s run legPtr data pt pm)) i 27 =
      positionOf (s.readU64 (pm + 0)) (s.readU64 (pm + 48)) (s.readU64 (pm + 56))
        (s.readU64 (pm + 64)) (s.readU64 (pm + 72)) (s.readU64 (pm + 80)) (s.readU64 (pm + 88)) := by
  have l := look s run legPtr data pt pm i fit
  unfold posIn
  simp only [UInt64.reduceAdd]
  rw [l 27 (s.readU64 (pm + 0)) (by decide) rfl]
  rw [l 28 (s.readU64 (pm + 48)) (by decide) rfl]
  rw [l 29 (s.readU64 (pm + 56)) (by decide) rfl]
  rw [l 30 (s.readU64 (pm + 64)) (by decide) rfl]
  rw [l 31 (s.readU64 (pm + 72)) (by decide) rfl]
  rw [l 32 (s.readU64 (pm + 80)) (by decide) rfl]
  rw [l 33 (s.readU64 (pm + 88)) (by decide) rfl]

/-! ### `askCalc` and `askResult` -/

/-- What the input buffer holds. -/
structure Inputs (s : SvmState) (i : Ptr) (st : St) (a : Read) (leg : UInt64) (row : MarketAsk)
    (p q : Position) : Prop where
  row : marketIn s i = row
  p : posIn s i 20 = p
  q : posIn s i 27 = q
  capT : wd s i 34 = a.capT
  capL : wd s i 35 = a.capL
  asks : wd s i 36 = leg
  slot : wd s i 37 = st.slot
  gains : wd s i 38 = st.gains
  other : wd s i 39 = st.other
  flags : wd s i 40 = st.flags

theorem inputsRead (s : SvmState) (run legPtr data pt pm i : Ptr) (fit : i.toNat + 352 < 2 ^ 64) (st : St) (a : Read)
    (leg : UInt64) (row : MarketAsk) (p q : Position)
    (legIs : leg = s.readU64 (legPtr + 0))
    (rowIs : row = ⟨s.readU64 (data + 8), ⟨s.readU64 (data + 304), s.readU64 (data + 320), s.readU64 (data + 336)⟩,
      ⟨s.readU64 (data + 312), s.readU64 (data + 328), s.readU64 (data + 344)⟩, s.readU64 (data + 360),
      s.readU64 (data + 368), s.readU64 (data + 376), s.readU64 (data + 384), s.readU64 (data + 280),
      s.readU64 (data + 208), s.readU64 (data + 216), s.readU64 (data + 256), s.readU64 (data + 0),
      s.readU64 (data + 288), s.readU64 (data + 264)⟩)
    (pIs : p = positionOf (s.readU64 (pt + 0)) (s.readU64 (pt + 48)) (s.readU64 (pt + 56)) (s.readU64 (pt + 64))
      (s.readU64 (pt + 72)) (s.readU64 (pt + 80)) (s.readU64 (pt + 88)))
    (qIs : q = positionOf (s.readU64 (pm + 0)) (s.readU64 (pm + 48)) (s.readU64 (pm + 56)) (s.readU64 (pm + 64))
      (s.readU64 (pm + 72)) (s.readU64 (pm + 80)) (s.readU64 (pm + 88)))
    (aIs : InMemory.read s (run + 96) = a) (stIs : InMemory.read s (run + 192) = st) :
    Inputs (Contract.writeWords i s (roomW s run legPtr data pt pm)) i st a leg row p q := by
  have aRead := aIs.symm
  have stRead := stIs.symm
  simp only [InMemory.read, InMemory.size, UInt64.add_assoc, UInt64.reduceAdd] at aRead stRead
  have l := look s run legPtr data pt pm i fit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rowIs]
    exact marketRead s run legPtr data pt pm i fit
  · rw [pIs]
    exact takerRead s run legPtr data pt pm i fit
  · rw [qIs]
    exact makerRead s run legPtr data pt pm i fit
  · rw [aRead]
    exact l 34 _ (by decide) rfl
  · rw [aRead]
    exact l 35 _ (by decide) rfl
  · rw [legIs]
    exact l 36 _ (by decide) rfl
  · rw [stRead]
    exact l 37 _ (by decide) rfl
  · rw [stRead]
    exact l 38 _ (by decide) rfl
  · rw [stRead]
    exact l 39 _ (by decide) rfl
  · rw [stRead]
    exact l 40 _ (by decide) rfl

theorem calcIs (s : SvmState) (i : Ptr) (st : St) (a : Read) (leg : UInt64) (row : MarketAsk) (p q : Position)
    (h : Inputs s i st a leg row p q) :
    askResult call st a leg row p q = calcOf s i >>= fun r =>
      .ok (({ st with gains := r.1, other := r.2.1, flags := r.2.2 } : St),
        if leg != 0 then some .nil else none) := by
  unfold calcOf askResult
  rw [show ∀ e : Except UInt64 (UInt64 × UInt64 × UInt64), (e >>= fun r => .ok r) = e from fun e => by
    cases e <;> rfl]
  rw [h.row, h.p, h.q, h.capT, h.capL, h.asks, h.slot, h.gains, h.other, h.flags]
  change ((lookCalc a.capT a.capL leg st.slot st.gains st.other st.flags row p q >>= fun l =>
      Pure.pure ({ st with gains := l.1, other := l.2.1, flags := l.2.2 } : St)) : Scalar St).eval >>= _ = _
  rw [Scalar.eval_bind]
  cases (lookCalc a.capT a.capL leg st.slot st.gains st.other st.flags row p q).eval with
  | error e => rfl
  | ok l =>
    change (if (leg != 0) = true then _ else _) = Except.ok (_, if (leg != 0) = true then some
      LeanSVM.Writes.nil else none)
    split <;> rfl

theorem backCopied (s : SvmState) (out : Ptr) (l : UInt64 × UInt64 × UInt64)
    (h0 : s.readU64 (out + 0) = l.1) (h8 : s.readU64 (out + 8) = l.2.1) (h16 : s.readU64 (out + 16) = l.2.2) :
    copied s out [(0, 256), (8, 264), (16, 280)] = [(256, l.1), (264, l.2.1), (280, l.2.2)] := by
  simp only [copied, List.map_cons, List.map_nil, h0, h8, h16]

/-! ### The whole of `askWork` -/

/-- A record of the ask pass that writing the room leaves. -/
theorem keeps (run p : Ptr) (l : Nat) (s t : SvmState) (on : run.toNat + 480 + 960 ≤ STACK_MEM_HI.toNat)
    (place : Above p l ∨ (run.toNat ≤ p.toNat ∧ p.toNat + l ≤ run.toNat + 480))
    (a : Touch run (fun k => 480 ≤ k ∧ k < 480 + 960) s t) (x : Ptr) (low : p.toNat ≤ x.toNat)
    (high : x.toNat < p.toNat + l) : t.mem x = s.mem x := by
  refine a.mem x fun o q h => ?_
  rcases place with ⟨above, _⟩ | ⟨_, below⟩
  all_goals omega

theorem askWork_works : ∀ (run legPtr data pt pm : Ptr) (o : Nat) (st : St) (a : Read) (leg : UInt64)
    (row : MarketAsk) (p q : Position) (s : SvmState),
    run.toNat + 480 + 960 ≤ STACK_MEM_HI.toNat → 384 ≤ o → o ≤ 384 →
    Above legPtr 8 → Above data 472 → Place run pt → Place run pm →
    (∀ t, Touch run (fun k => 480 ≤ k ∧ k < 480 + 960) s t →
      call.reads.leg.run legPtr t = .ok leg t ∧ InMemory.read t (run + 96) = a ∧ InMemory.read t (run + 192) = st ∧
        call.reads.row.run data t = .ok row t ∧ call.reads.position.run pt t = .ok p t ∧
        call.reads.position.run pm t = .ok q t) →
    Matches (askWork (run + UInt64.ofNat 480) run legPtr data pt pm (run + UInt64.ofNat o) s)
      (askResult call st a leg row p q)
      fun r _ s' => Touch run (AskWrites call 960 o leg) s s' ∧ InMemory.read s' (run + 192) = r.1 ∧
        ∀ w, r.2 = some w → readByteArray s (run + UInt64.ofNat o) 0 = zeros 0 →
          readByteArray s' (run + UInt64.ofNat o) 0 = put (zeros 0) 0 w := by
  intro run legPtr data pt pm o st a leg row p q s on low high legAbove dataAbove ptAt pmAt reads
  have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  obtain ⟨legRun, aIs, stIs, rowRun, pRun, qRun⟩ := reads s (Touch.refl s)
  have legIs : leg = s.readU64 (legPtr + 0) :=
    (SvmStep.ok.inj (legRun.symm.trans (show call.reads.leg.run legPtr s = .ok _ s from rfl))).1
  have rowIs : row = ⟨s.readU64 (data + 8), ⟨s.readU64 (data + 304), s.readU64 (data + 320), s.readU64 (data + 336)⟩,
      ⟨s.readU64 (data + 312), s.readU64 (data + 328), s.readU64 (data + 344)⟩, s.readU64 (data + 360),
      s.readU64 (data + 368), s.readU64 (data + 376), s.readU64 (data + 384), s.readU64 (data + 280),
      s.readU64 (data + 208), s.readU64 (data + 216), s.readU64 (data + 256), s.readU64 (data + 0),
      s.readU64 (data + 288), s.readU64 (data + 264)⟩ := by
    have h : marketAsk.run data s = .ok ⟨s.readU64 (data + 8),
        ⟨s.readU64 (data + 304), s.readU64 (data + 320), s.readU64 (data + 336)⟩,
        ⟨s.readU64 (data + 312), s.readU64 (data + 328), s.readU64 (data + 344)⟩, s.readU64 (data + 360),
        s.readU64 (data + 368), s.readU64 (data + 376), s.readU64 (data + 384), s.readU64 (data + 280),
        s.readU64 (data + 208), s.readU64 (data + 216), s.readU64 (data + 256), s.readU64 (data + 0),
        s.readU64 (data + 288), s.readU64 (data + 264)⟩ s := rfl
    injection rowRun.symm.trans h
  have posRun : ∀ x : Ptr, position.run x s = .ok (positionOf (s.readU64 (x + 0)) (s.readU64 (x + 48))
      (s.readU64 (x + 56))
      (s.readU64 (x + 64)) (s.readU64 (x + 72)) (s.readU64 (x + 80)) (s.readU64 (x + 88))) s := fun _ => rfl
  have pIs : p = positionOf (s.readU64 (pt + 0)) (s.readU64 (pt + 48)) (s.readU64 (pt + 56)) (s.readU64 (pt + 64))
      (s.readU64 (pt + 72)) (s.readU64 (pt + 80)) (s.readU64 (pt + 88)) := by
    injection pRun.symm.trans (posRun pt)
  have qIs : q = positionOf (s.readU64 (pm + 0)) (s.readU64 (pm + 48)) (s.readU64 (pm + 56)) (s.readU64 (pm + 64))
      (s.readU64 (pm + 72)) (s.readU64 (pm + 80)) (s.readU64 (pm + 88)) := by
    injection qRun.symm.trans (posRun pm)
  have keepsT : ∀ (p : Ptr) (l : Nat), Above p l ∨ (run.toNat ≤ p.toNat ∧ p.toNat + l ≤ run.toNat + 480) →
      ∀ t, Touch run (fun k => 480 ≤ k ∧ k < 480 + 960) s t →
      ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + l → t.mem x = s.mem x :=
    fun p l place t a x lo hi => keeps run p l s t on place a x lo hi
  have roomAt : (run + UInt64.ofNat 480).toNat = run.toNat + 480 := at_run (by omega)
  have oAt : (run + UInt64.ofNat o).toNat = run.toNat + o := at_run (by omega)
  have fitOf : ∀ (p : Ptr) (l : Nat), l ≤ 480 → Above p l ∨ (run.toNat ≤ p.toNat ∧ p.toNat + l ≤ run.toNat + 480) →
      p.toNat + l < 2 ^ 64 ∧
        (p.toNat + l ≤ (run + UInt64.ofNat 480).toNat ∨ (run + UInt64.ofNat 480).toNat + 960 ≤ p.toNat) := by
    intro p l small place
    rw [roomAt]
    rcases place with ⟨above, fit⟩ | ⟨_, below⟩
    · exact ⟨fit, .inr (by omega)⟩
    · exact ⟨by omega, .inl (by omega)⟩
  have toRoom : ∀ (p : Ptr) (l : Nat) (place : Above p l ∨ (run.toNat ≤ p.toNat ∧ p.toNat + l ≤ run.toNat + 480))
      (_ : l ≤ 480) (fs : List (UInt64 × UInt64)) (_ : ∀ w ∈ fs, w.1.toNat + 8 ≤ l ∧ w.2.toNat + 8 ≤ 960)
      (t : SvmState) (_ : Touch run (fun k => 480 ≤ k ∧ k < 480 + 960) s t),
      copyWords p (run + UInt64.ofNat 480) fs t =
          .ok () (Contract.writeWords (run + UInt64.ofNat 480) t (copied s p fs)) ∧
        Touch run (fun k => 480 ≤ k ∧ k < 480 + 960) s
          (Contract.writeWords (run + UInt64.ofNat 480) t (copied s p fs)) := by
    intro p l place small fs inside t a
    obtain ⟨fit, apart⟩ := fitOf p l small place
    have runs := copyWords_run p (run + UInt64.ofNat 480) l 960 fit (by omega) apart fs inside t
    rw [copied_same p l s t fit (keepsT p l place t a) fs fun w m => (inside w m).1] at runs
    refine ⟨runs, (a.trans (touch_words (o := 480) (size := 960) t _ (fun f m => ?_) (by omega))).mono
      fun k q => q.elim id id⟩
    obtain ⟨w, m', rfl⟩ := List.mem_map.mp m
    exact (inside w m').2
  unfold askWork
  obtain ⟨c1, t1⟩ := toRoom data 472 (.inl dataAbove) (by omega)
    [(8, 0), (304, 8), (320, 16), (336, 24), (312, 32), (328, 40), (344, 48), (360, 56), (368, 64), (376, 72),
     (384, 80), (280, 88), (208, 96), (216, 104), (256, 112), (0, 120), (288, 128), (264, 136)] (by decide) s
    (Touch.refl s)
  refine Ask.step_ok c1 ?_
  obtain ⟨c2, t2⟩ := toRoom pt 96 ptAt (by omega)
    [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] (by decide) _ t1
  refine Ask.step_ok c2 ?_
  obtain ⟨c3, t3⟩ := toRoom pm 96 pmAt (by omega)
    [(0, 216), (48, 224), (56, 232), (64, 240), (72, 248), (80, 256), (88, 264)] (by decide) _ t2
  refine Ask.step_ok c3 ?_
  obtain ⟨c4, t4⟩ := toRoom run 480 (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩) (Nat.le_refl _)
    [(96, 272), (128, 280), (272, 296), (256, 304), (264, 312), (280, 320)] (by decide) _ t3
  refine Ask.step_ok c4 ?_
  have legMem := keepsT legPtr 8 (.inl legAbove)
  have legFit : legPtr.toNat + 8 < 2 ^ 64 := legAbove.2
  have legWord : ∀ t, Touch run (fun k => 480 ≤ k ∧ k < 480 + 960) s t → ∀ off : UInt64, off.toNat + 8 ≤ 8 →
      loadU64 legPtr off t = .ok (s.readU64 (legPtr + off)) t := fun t a off le => by
    rw [loadOk, word_same legPtr 8 s t legFit (legMem t a) off le]
  have put8 : ∀ (off v : UInt64) (t : SvmState), Touch run (fun k => 480 ≤ k ∧ k < 480 + 960) s t →
      off.toNat + 8 ≤ 960 →
      storeU64 (run + UInt64.ofNat 480) off v t =
          .ok () (Contract.writeWords (run + UInt64.ofNat 480) t [(off, v)]) ∧
        Touch run (fun k => 480 ≤ k ∧ k < 480 + 960) s
          (Contract.writeWords (run + UInt64.ofNat 480) t [(off, v)]) := by
    intro off v t a le
    have at_ : (run + UInt64.ofNat 480 + off).toNat = run.toNat + 480 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), roomAt]
    refine ⟨(TxForward.fwd_storeU64 _ off v t (by omega)).run,
      (a.trans (touch_words (o := 480) (size := 960) t _ (fun f m => ?_) (by omega))).mono fun k q => q.elim id id⟩
    cases List.mem_singleton.mp m
    exact le
  refine Ask.step_ok (legWord _ t4 0 (by decide)) ?_
  obtain ⟨c7, t7⟩ := put8 288 (s.readU64 (legPtr + 0)) _ t4 (by decide)
  refine Ask.step_ok c7 ?_
  rw [askF_is]
  simp only [← LeanSVM.Verify.DslBranch.writeWords_append]
  have tW : Touch run (fun k => 480 ≤ k ∧ k < 480 + 960) s
      (Contract.writeWords (run + UInt64.ofNat 480) s (roomW s run legPtr data pt pm)) := by
    simp only [← LeanSVM.Verify.DslBranch.writeWords_append] at t7
    exact t7
  change Matches ((askCalc _ _ >>= _) (Contract.writeWords _ s (roomW s run legPtr data pt pm))) _ _
  have roomFit : (run + UInt64.ofNat 480).toNat + 352 < 2 ^ 64 := by omega
  have inputs := inputsRead s run legPtr data pt pm (run + UInt64.ofNat 480) roomFit st a leg row p q legIs rowIs
    pIs qIs aIs stIs
  generalize hs1 : Contract.writeWords (run + UInt64.ofNat 480) s (roomW s run legPtr data pt pm) = s1 at tW inputs ⊢
  have calc_ := calcIs s1 (run + UInt64.ofNat 480) st a leg row p q inputs
  rw [calc_]
  have outAt : (run + UInt64.ofNat 480 + 352).toNat = run.toNat + 832 := by
    rw [u64_add_toNat_noWrap (by
      have : (352 : UInt64).toNat = 352 := rfl
      omega), roomAt]
    rfl
  have runs := askCalc_run (run + UInt64.ofNat 480) (run + UInt64.ofNat 480 + 352) s1 (by omega)
  refine Matches.bind runs ?_
  rintro r ⟨⟩ s2 - rfl
  generalize hs2 : Contract.writeWords (run + UInt64.ofNat 480 + 352) s1 (outWords r) = s2
  have outKeys := outKeys_ r
  have outFits : Contract.Fits 72 (outWords r) := fun f m => (outKeys f m).1
  have t12 : Touch run (fun k => 480 ≤ k ∧ k < 480 + 960) s s2 := by
    have at_ : run + UInt64.ofNat 480 + 352 = run + UInt64.ofNat 832 := by
      rw [UInt64.add_assoc]
      rfl
    have t := touch_words (run := run) (o := 832) (size := 72) s1 (outWords r) outFits (by omega)
    rw [← at_, hs2] at t
    exact (tW.trans t).mono fun k w => by omega
  have outRead : ∀ off : UInt64, off.toNat + 8 ≤ 72 → off.toNat % 8 = 0 →
      s2.readU64 (run + UInt64.ofNat 480 + 352 + off) =
        ((outWords r).reverse.lookup off).getD (s1.readU64 (run + UInt64.ofNat 480 + 352 + off)) := by
    intro off le even
    rw [← hs2]
    exact readU64_writeWords _ 72 (by omega) off le even _ outKeys s1
  have back : copyWords (run + UInt64.ofNat 480 + 352) run [(0, 256), (8, 264), (16, 280)] s2 =
      .ok () (Contract.writeWords run s2 [(256, r.1), (264, r.2.1), (280, r.2.2)]) := by
    have value : ∀ (off v : UInt64), off.toNat + 8 ≤ 72 → off.toNat % 8 = 0 → (outWords r).reverse.lookup off = some v →
        s2.readU64 (run + UInt64.ofNat 480 + 352 + off) = v := fun off v le even is => by
      rw [outRead off le even, is]
      rfl
    have are := backCopied s2 (run + UInt64.ofNat 480 + 352) r
      (value 0 _ (by decide) (by decide) rfl) (value 8 _ (by decide) (by decide) rfl)
      (value 16 _ (by decide) (by decide) rfl)
    rw [← are]
    exact copyWords_run (run + UInt64.ofNat 480 + 352) run 72 480 (by omega) (by omega) (.inr (by omega)) _
      (by decide) s2
  generalize hs3 : Contract.writeWords run s2 [(256, r.1), (264, r.2.1), (280, r.2.2)] = s3
  have t23 : Touch run (fun k => 192 ≤ k ∧ k < 288) s2 s3 := by
    have w1 := touch_word (run := run) (o := 256) s2 r.1 (by omega)
    have w2 := touch_word (run := run) (o := 264) (s2.writeU64 (run + UInt64.ofNat 256) r.1) r.2.1 (by omega)
    have w3 := touch_word (run := run) (o := 280)
      ((s2.writeU64 (run + UInt64.ofNat 256) r.1).writeU64 (run + UInt64.ofNat 264) r.2.1) r.2.2 (by omega)
    rw [← hs3]
    exact ((w1.trans w2).trans w3).mono fun k w => by omega
  have stWord : ∀ off : UInt64, off.toNat + 8 ≤ 480 → off.toNat % 8 = 0 →
      s3.readU64 (run + off) =
        (([(256, r.1), (264, r.2.1), (280, r.2.2)] : Contract.Words).reverse.lookup off).getD
          (s.readU64 (run + off)) := by
    intro off le even
    have keys3 : ∀ f ∈ ([(256, r.1), (264, r.2.1), (280, r.2.2)] : Contract.Words),
        f.1.toNat + 8 ≤ 480 ∧ f.1.toNat % 8 = 0 := by
      intro f m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> dsimp only <;> exact ⟨by decide, by decide⟩
    rw [← hs3, readU64_writeWords run 480 (by omega) off le even _ keys3 s2,
      word_same run 480 s s2 (by omega) (keepsT run 480 (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩) _ t12) off le]
  have t13 : Touch run (fun k => (192 ≤ k ∧ k < 288) ∨ (480 ≤ k ∧ k < 480 + 960)) s s3 :=
    (t12.trans t23).mono fun k w => w.symm
  have stBytes : InMemory.bytes St = 96 := rfl
  have nothing : ∀ (p : Ptr) (t : SvmState), readByteArray t p 0 = zeros 0 := fun _ _ => rfl
  refine ⟨(), s3, hs3 ▸ back, t13.mono fun k w => ?_, ?_, fun v is _ => ?_⟩
  · rcases w with w | w
    · exact .inl ⟨w.1, by
        rw [stBytes]
        omega⟩
    · exact .inr (.inr w)
  · have word : ∀ off : UInt64, 192 ≤ off.toNat → off.toNat + 8 ≤ 288 → off.toNat % 8 = 0 →
        s3.readU64 (run + off) =
          (([(256, r.1), (264, r.2.1), (280, r.2.2)] : Contract.Words).reverse.lookup off).getD
            (s.readU64 (run + off)) := fun off _ hi even => stWord off (by omega) even
    have stRead := stIs.symm
    simp only [InMemory.read, InMemory.size, UInt64.add_assoc, UInt64.reduceAdd] at stRead ⊢
    rw [stRead]
    simp only [St.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact word _ (by decide) (by decide) (by decide)
  · have empty : v = .nil := by
      split at is
      · exact (Option.some.inj is).symm
      · cases is
    rw [nothing, empty]
    rfl

/-- **The first pass is what `look` says.** -/
theorem askWork_is : Ask.AskWorks call 960 askWork :=
  fun run legPtr data pt pm o st a leg row p q s on low high legAbove dataAbove ptAt pmAt reads =>
    askWork_works run legPtr data pt pm o st a leg row p q s on low high legAbove ⟨dataAbove.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) dataAbove.2⟩ ptAt pmAt reads

end Percolator.Core.Impl.TakeoverProgram
