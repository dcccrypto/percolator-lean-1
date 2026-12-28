import Percolator.Core.Proofs.TradeAfter

/-!
# Both passes after the call succeed, for Op 11 and Op 23

The other direction of `TradeFolds.steps_ok` and `TradeTops.tops_ok`. `steps_work`: if every traded market has a good
fill, the sums fit, and each portfolio has eight places for what it holds and gets, then every fill is written.
`tops_work`: the top-up then finds every record that was written.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.PassWorks

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeRecords (holdings positionWords St Filled)
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Proofs.TradeTable Percolator.Core.Proofs.TradeRows Percolator.Core.Proofs.TradeViews
open Percolator.Core.Proofs.TradeSums (loose Added resultOf ofBool)
open Percolator.Core.Proofs.TradeFolds Percolator.Core.Proofs.TradeTops
open Percolator.Core.Proofs.TradeAfter (Runs)

/-! ### Places -/

/-- The places of a portfolio that are in use. -/
def usedIn (d : ByteArray) : Nat := ((List.range 8).map fun j => if (positionIn d j).active = 0 then 0 else 1).sum

def Holds (d : ByteArray) (id : UInt64) : Prop :=
  ∃ j < 8, (positionIn d j).active ≠ 0 ∧ (positionIn d j).marketId = id

/-- A record with this number names this market. -/
def Named (d : ByteArray) (id : UInt64) (key : Pubkey) : Prop :=
  ∀ j < 8, (positionIn d j).active ≠ 0 → (positionIn d j).marketId = id → (positionIn d j).market = key

open Classical in
/-- The places that a fill in this market takes. -/
noncomputable def takes (d : ByteArray) (id : UInt64) : Nat := if Holds d id then 0 else 1

theorem used_upd {d d' : ByteArray} {j : Nat} {l : Rec.Leg} (upd : Upd d d' j l) (lt : j < 8) (used : l.active ≠ 0) :
    usedIn d' + (if (positionIn d j).active = 0 then 0 else 1) = usedIn d + 1 := by
  have := sum_one (g := fun k => if (positionIn d k).active = 0 then 0 else 1)
    (g' := fun k => if (positionIn d' k).active = 0 then 0 else 1) (j := j)
    (fun k ne => by rw [upd.others k ne]) 8 lt
  rw [upd.now, ite_eq_right used] at this
  exact this

theorem free_place {d : ByteArray} (room : usedIn d < 8) : ∃ j < 8, (positionIn d j).active = 0 := by
  refine Classical.byContradiction fun no => ?_
  have all : ∀ j ∈ List.range 8, (if (positionIn d j).active = 0 then 0 else 1) = 1 := fun j mem =>
    ite_eq_right fun free => no ⟨j, List.mem_range.mp mem, free⟩
  unfold usedIn at room
  rw [List.map_congr_left all] at room
  exact absurd room (by decide)

theorem Rows.holds_iff {d₀ d : ByteArray} {rows : List Row} (rs : Rows d₀ d rows) {id : UInt64}
    (new : id ∉ rows.map (·.id)) : Holds d id ↔ Holds d₀ id := by
  constructor
  · rintro ⟨j, lt, used, is⟩
    have same := rs.rest j lt used (by rwa [is])
    exact ⟨j, lt, by rwa [same], by rwa [same]⟩
  · rintro ⟨j, lt, used, is⟩
    have same := rs.kept j lt used (by rwa [is])
    exact ⟨j, lt, by rwa [same], by rwa [same]⟩

section Pass
variable {n : Nat} {len : UInt64} {la : Nat} {L A γ o : Type} {h : Trade n len la L A γ o} {a b : Fin n}

theorem find_works {d : ByteArray} {id : UInt64} {key : Pubkey} (named : Named d id key) :
    ∃ r, h.find (holdings a) d id key = .ok r := by
  unfold OfferCall.find
  split
  · exact ⟨_, rfl⟩
  · next j first =>
    have is := List.find?_some first
    rw [Bool.and_eq_true, inUse_iff, beq_iff_eq, TradeTable.id_eq] at is
    have lt : j < 8 := List.mem_range.mp (List.mem_of_find?_eq_some first)
    rw [ite_eq_left (by rw [beq_iff_eq, key_eq]; exact named j lt is.1 is.2)]
    exact ⟨_, rfl⟩

/-- **A place is found**, and this is how many are in use after the fill is written there. -/
theorem place_works {d₀ d : ByteArray} {rows : List Row} (rs : Rows d₀ d rows) {id : UInt64} {key : Pubkey}
    (new : id ∉ rows.map (·.id)) (named : Named d₀ id key) (room : usedIn d + takes d₀ id ≤ 8) :
    ∃ j t, h.place (holdings a) d id key = .ok (j, t) ∧
      ∀ y, usedIn (OfferCall.put t (136 + j * 96) (positionWords y)) = usedIn d + takes d₀ id := by
  have namedNow : Named d id key := fun j lt used is => by
    have same := rs.rest j lt used (by rwa [is])
    rw [← same] at used is ⊢
    exact named j lt used is
  obtain ⟨r, found⟩ := find_works (h := h) (a := a) namedNow
  have exists_ : ∃ v, h.place (holdings a) d id key = .ok v := by
    unfold OfferCall.place
    rw [found]
    cases r with
    | some j => exact ⟨_, rfl⟩
    | none =>
      have no : ¬ Holds d₀ id := fun held => by
        obtain ⟨j, lt, used, is⟩ := (Rows.holds_iff rs new).mpr held
        exact find_none found j lt used is
      rw [takes, ite_eq_right no] at room
      obtain ⟨j, lt, free⟩ := free_place (d := d) (by omega)
      change ∃ v, (match (List.range 8).find? fun j => !OfferCall.inUse (holdings a) d j with
        | none => _
        | some j => _) = Except.ok v
      split
      · next none_ =>
        have := List.find?_eq_none.mp none_ j (List.mem_range.mpr lt)
        rw [Bool.not_eq_true', Bool.not_eq_false, inUse_iff] at this
        exact absurd free this
      · exact ⟨_, rfl⟩
  obtain ⟨⟨j, t⟩, ok⟩ := exists_
  refine ⟨j, t, ok, fun y => ?_⟩
  rcases placed rs.size ok with ⟨found, rfl⟩ | ⟨none_, lt, free, upd⟩
  · obtain ⟨lt, used, is, of⟩ := find_some found
    have wrote := put_position rs.size lt y
    rw [filled_same is of] at wrote
    have := used_upd wrote lt (recordOf_used key id y)
    rw [ite_eq_right used] at this
    rw [takes, ite_eq_left ((Rows.holds_iff rs new).mp ⟨j, lt, used, is⟩)]
    omega
  · have two := put_position (upd.size.trans rs.size) lt y
    rw [upd.now, rs.free j lt free] at two
    have := used_upd (upd.trans two) lt (recordOf_used key id y)
    rw [ite_eq_left free] at this
    have no : ¬ Holds d₀ id := fun held => by
      obtain ⟨j, lt, used, is⟩ := (Rows.holds_iff rs new).mpr held
      exact find_none none_ j lt used is
    rw [takes, ite_eq_right no]
    omega

/-! ### The sums of the state -/

/-- Every sum of the state still fits after these fills. -/
structure Fits (s : St) (vs : List Filled) : Prop where
  dT : s.dT.toNat + (vs.map (·.n.debt.toNat)).sum < 2 ^ 64
  fT : s.fT.toNat + (vs.map (·.n.freed.toNat)).sum < 2 ^ 64
  gT : s.gT.toNat + (vs.map (·.n.gets.toNat)).sum < 2 ^ 64
  pT : s.pT.toNat + (vs.map (·.n.pays.toNat)).sum < 2 ^ 64
  counts : s.counts.toNat + (vs.map (ofBool ·.n.needsInitial)).sum +
    65536 * (vs.map (ofBool ·.k.needsInitial)).sum < 2 ^ 64
  dM : s.dM.toNat + (vs.map (·.k.debt.toNat)).sum < 2 ^ 64
  fM : s.fM.toNat + (vs.map (·.k.freed.toNat)).sum < 2 ^ 64
  gM : s.gM.toNat + (vs.map (·.k.gets.toNat)).sum < 2 ^ 64
  pM : s.pM.toNat + (vs.map (·.k.pays.toNat)).sum < 2 ^ 64

theorem Fits.first {s : St} {v : Filled} {vs : List Filled} (fits : Fits s (v :: vs)) : Fits s [v] := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := fits
  simp only [List.map_cons, List.sum_cons] at a1 a2 a3 a4 a5 a6 a7 a8 a9
  constructor
  all_goals
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem Fits.next {s s' : St} {v : Filled} {vs : List Filled} (fits : Fits s (v :: vs)) (one : Added s s' [v]) :
    Fits s' vs := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := fits
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, -⟩ := one
  simp only [List.map_cons, List.sum_cons] at a1 a2 a3 a4 a5 a6 a7 a8 a9
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at b1 b2 b3 b4 b5 b6 b7 b8 b9
  constructor
  all_goals omega

/-! ### The fills -/

variable {Good : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Filled → Prop}
  {offer : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → TradeBatch.Offer}

/-- There is only one good fill. -/
theorem fill_same (runs : ∀ slot, Runs (Good slot) (offer slot)) {slot : UInt64} {l : L} {q : A}
    {w : Impl.TradeRecords.Market} {x y : Position}
    {v v' : Filled} (one : Good slot l q w x y v)
    (two : Good slot l q w x y v') : v = v' := by
  have same := Except.ok.inj (((runs slot).run _ _ _ _ _ _ one).symm.trans ((runs slot).run _ _ _ _ _ _ two))
  obtain ⟨m, a, b, n, i⟩ := v
  obtain ⟨m', a', b', n', i'⟩ := v'
  simp only [resultOf, TradeBatch.Result.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same
  rfl

/-- **Every fill is written.** `T` and `M` are the two portfolios before the call. -/
theorem steps_work (is : IsTrade h a b Good) (runs : ∀ slot, Runs (Good slot) (offer slot))
    (step : ∀ s g l q w x y v, Good s.slot l q w x y v → Fits s [v] → ∃ r, (h.perAnswer.step s g l q w x y).eval =
        .ok r)
    {T M : ByteArray} (goodT : TradeRows.Good T) (goodM : TradeRows.Good M) {x y : Query.Inputs (Fin n)} {g : γ} :
    ∀ {l : List (TrailEntry × Nat)} {done : List One} {d : OfferCall.Done St} {rowsA rowsB : List Row},
    (done.map fun z => (z.e, z.i)) = l.filter (fun p => h.traded x p.2) →
    Rows T d.taker rowsA → Rows M d.maker rowsB → (done.map (idAt ·.e)).Nodup →
    (∀ z ∈ done, idAt z.e ∉ rowsA.map (·.id) ∧ idAt z.e ∉ rowsB.map (·.id)) →
    (∀ z ∈ done, Named T (idAt z.e) z.e.key ∧ Named M (idAt z.e) z.e.key) →
    (∀ p ∈ done.zipIdx d.used, Good d.state.slot (h.legOf x p.1.i)
        (h.asks.record.eval ((y.acct h.asks.answers).data.extract
      (h.asks.answerFirst + p.2 * la) (h.asks.answerFirst + p.2 * la + la)))
      (Impl.TradeRecords.market.eval p.1.e.acct.data) (held T (idAt p.1.e)) (held M (idAt p.1.e)) p.1.v) →
    Fits d.state (done.map (·.v)) → usedIn d.taker + (done.map fun z => takes T (idAt z.e)).sum ≤ 8 →
    usedIn d.maker + (done.map fun z => takes M (idAt z.e)).sum ≤ 8 →
    ∃ d', l.foldlM (h.stepOne x y g) d = .ok d' := by
  intro l
  induction l with
  | nil => exact fun _ _ _ _ _ _ _ _ _ _ => ⟨_, rfl⟩
  | cons p l ih =>
    obtain ⟨e, i⟩ := p
    intro done d rowsA rowsB are ra rb nodup new named good fits roomA roomB
    rw [List.foldlM_cons]
    by_cases tr : h.traded x i = true
    · rw [List.filter_cons_of_pos (by exact tr)] at are
      obtain ⟨z, done, rfl, first, tail_⟩ := List.map_eq_cons_iff.mp are
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj first
      rw [List.map_cons, List.nodup_cons] at nodup
      rw [List.map_cons, List.sum_cons] at roomA roomB
      rw [List.zipIdx_cons] at good
      have now := new z List.mem_cons_self
      have isNamed := named z List.mem_cons_self
      have well := good _ List.mem_cons_self
      obtain ⟨j, t, placeA, usedA⟩ := place_works (h := h) (a := a) ra now.1 isNamed.1 (by omega)
      obtain ⟨k, m, placeB, usedB⟩ := place_works (h := h) (a := b) rb now.2 isNamed.2 (by omega)
      obtain ⟨seenA, -⟩ := ra.fill goodT now.1 placeA
      obtain ⟨seenB, -⟩ := rb.fill goodM now.2 placeB
      obtain ⟨r, stepped⟩ := step d.state g _ _ _ _ _ _ well fits.first
      have run : h.stepOne x y g d (z.e, z.i) = .ok
          { taker := OfferCall.put t (136 + j * 96) (h.perAnswer.takerWords r)
            maker := OfferCall.put m (136 + k * 96) (h.perAnswer.makerWords r)
            markets := d.markets ++ [(z.e.key, OfferCall.put z.e.acct.data 0 (h.perAnswer.marketWords r))]
            used := d.used + 1, state := h.perAnswer.next r } := by
        unfold OfferCall.stepOne
        simp only [tr, Bool.not_true, Bool.false_eq_true, ite_false, is.taker, is.maker, idOf_eq is, is.position,
          is.row, recAt_eq, placeA, placeB]
        change (Scalar.eval _ >>= _) = _
        rw [position_eval, position_eval, seenA, seenB, stepped]
        rfl
      obtain ⟨v, well', af⟩ := step_one is goodT goodM ra rb tr now.1 now.2 run
      obtain rfl := fill_same runs well well'
      rw [run]
      refine ih (rowsA := rowsA ++ [rowA ⟨z.e, z.i, z.v⟩]) (rowsB := rowsB ++ [rowB ⟨z.e, z.i, z.v⟩]) tail_
        af.taker af.maker nodup.2 (fun w hw => ?_) (fun w hw => named w (List.mem_cons_of_mem _ hw))
        (fun w hw => af.added.slot.symm ▸ good w (List.mem_cons_of_mem _ hw)) (fits.next af.added) ?_ ?_
      · have old := new w (List.mem_cons_of_mem _ hw)
        have apart : idAt w.e ≠ idAt z.e := fun same => nodup.1 (List.mem_map.mpr ⟨w, hw, same⟩)
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, rowA, rowB]
        exact ⟨not_or.mpr ⟨old.1, apart⟩, not_or.mpr ⟨old.2, apart⟩⟩
      · dsimp only
        rw [is.takerWords, usedA]
        omega
      · dsimp only
        rw [is.makerWords, usedB]
        omega
    · have skip : h.stepOne x y g d (e, i) = .ok d := by
        unfold OfferCall.stepOne
        simp only [tr, Bool.not_false, ite_true]
        rfl
      rw [List.filter_cons_of_neg (by exact tr)] at are
      rw [skip]
      exact ih are ra rb nodup new named good fits roomA roomB

/-! ### The top-up -/

theorem top_works {maker : Bool} {d₀ d : ByteArray} {rows : List Row} (rs : Rows d₀ d rows) {key : Pubkey}
    {id : UInt64} {x : Position} (mem : (⟨key, id, some x⟩ : Row) ∈ rows) (s : St) :
    ∃ r, h.topOne Impl.TradeRecords.topUp maker (holdings a) d s id key = .ok r := by
  obtain ⟨j, lt, is⟩ := rs.each _ mem
  unfold OfferCall.topOne
  rw [find_there rs.toGood lt is]
  exact ⟨_, rfl⟩

/-- **Every traded position is topped up.** -/
theorem tops_work (is : IsTrade h a b Good) {T M : ByteArray} {x : Query.Inputs (Fin n)} :
    ∀ {l : List (TrailEntry × Nat)} {done : List One} {d : OfferCall.Done St} {rowsA rowsB : List Row},
    (done.map fun z => (z.e, z.i)) = l.filter (fun p => h.traded x p.2) →
    Rows T d.taker (rowsA ++ done.map rowA) → Rows M d.maker (rowsB ++ done.map rowB) →
    ((rowsA ++ done.map rowA).map (·.id)).Nodup → ((rowsB ++ done.map rowB).map (·.id)).Nodup →
    (∀ z ∈ done, Fine z.v.a ∧ Fine z.v.b) →
    ∃ d', l.foldlM (h.topBoth Impl.TradeRecords.topUp x) d = .ok d' := by
  intro l
  induction l with
  | nil => exact fun _ _ _ _ _ _ => ⟨_, rfl⟩
  | cons p l ih =>
    obtain ⟨e, i⟩ := p
    intro done d rowsA rowsB are ra rb na nb fine
    rw [List.foldlM_cons]
    by_cases tr : h.traded x i = true
    · rw [List.filter_cons_of_pos (by exact tr)] at are
      obtain ⟨z, done, rfl, first, tail_⟩ := List.map_eq_cons_iff.mp are
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj first
      have now := fine z List.mem_cons_self
      obtain ⟨⟨t, s⟩, oneA⟩ := top_works (h := h) (a := a) (maker := false) ra
        (List.mem_append_right _ List.mem_cons_self) d.state
      obtain ⟨⟨m, s'⟩, oneB⟩ := top_works (h := h) (a := b) (maker := true) rb
        (List.mem_append_right _ List.mem_cons_self) s
      have run : h.topBoth Impl.TradeRecords.topUp x d (z.e, z.i) =
          .ok { d with taker := t, maker := m, state := s' } := by
        unfold OfferCall.topBoth
        simp only [tr, Bool.not_true, Bool.false_eq_true, ite_false, is.taker, is.maker, idOf_eq is]
        rw [oneA]
        change (h.topOne _ true _ _ s _ _ >>= _) = _
        rw [oneB]
        rfl
      obtain ⟨-, ta, -⟩ := top_one ra na now.1 oneA
      obtain ⟨-, tb, -⟩ := top_one rb nb now.2 oneB
      rw [run]
      exact ih (rowsA := rowsA ++ [⟨z.e.key, idAt z.e, _⟩]) (rowsB := rowsB ++ [⟨z.e.key, idAt z.e, _⟩]) tail_
        (by simpa only [List.append_assoc, List.singleton_append] using ta)
        (by simpa only [List.append_assoc, List.singleton_append] using tb)
        (by simpa only [List.append_assoc, List.singleton_append, List.map_append, List.map_cons, rowA] using na)
        (by simpa only [List.append_assoc, List.singleton_append, List.map_append, List.map_cons, rowB] using nb)
        fun w hw => fine w (List.mem_cons_of_mem _ hw)
    · have skip : h.topBoth Impl.TradeRecords.topUp x d (e, i) = .ok d := by
        unfold OfferCall.topBoth
        simp only [tr, Bool.not_false, ite_true]
        rfl
      rw [List.filter_cons_of_neg (by exact tr)] at are
      rw [skip]
      exact ih are ra rb na nb fine
end Pass

end Percolator.Core.Proofs.PassWorks

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.PassWorks."
