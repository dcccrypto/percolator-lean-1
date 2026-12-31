import Percolator.Core.Proofs.PortfolioRoom
import Percolator.Core.Proofs.PortfolioTable

/-!
# Both passes of the refresh and of mode 0 run to the end

Given: every passed market names a position of the portfolio, and every position has `Room`. Then no step of the two
passes is refused, and the three sums over the records fit.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioPasses

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk
open Percolator Percolator.Core.Impl Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.Settle
open Percolator.Core.Audit (noPosition positionIn)
open Percolator.Core.Proofs.PortfolioWritten (whole)
open Percolator.Core.Proofs.PortfolioAttempt Percolator.Core.Proofs.PortfolioBooked
open Percolator.Core.Proofs.PortfolioLegs Percolator.Core.Proofs.PortfolioTable Percolator.Core.Proofs.PortfolioRoom
open Percolator.Core.Impl.PortfolioWalk (walk Seen Place Written place seen)

variable {len : UInt64} {chk : Query (Fin 2) len.toNat Unit} {dec : State → Scalar State}
  {comp : State → Seen → Place → Scalar Written} {words : Written → LeanSVM.Writes}
  {cap : State → UInt64} {marks : State → Bool}

/-! ### Every passed market finds its record -/

/-- No market is held twice, neither its number nor its address. -/
def Once (t : ByteArray) : Prop := ∀ i < 8, ∀ k < 8, (positionIn t i).active ≠ 0 → (positionIn t k).active ≠ 0 →
  (positionIn t i).marketId = (positionIn t k).marketId ∨ (positionIn t i).market = (positionIn t k).market → i = k

/-- The record `j` is the position in the market of `e`. -/
structure Names (t : ByteArray) (e : TrailEntry) (j : Nat) : Prop where
  inside : j < 8
  used : (positionIn t j).active ≠ 0
  id : (positionIn t j).marketId = byteArrayReadU64 e.acct.data Rec.Market.marketIdOff.toNat
  market : (positionIn t j).market = e.key

theorem recId_eq (t : ByteArray) (j : Nat) : byteArrayReadU64 t ((walk len chk dec comp words cap (markIf marks)).recAt
    j +
    (walk len chk dec comp words cap (markIf marks)).table.id.toNat) = (positionIn t j).marketId := by
  rw [Percolator.Core.Proofs.Words.positionIn_eq]
  rfl

theorem place_works {t : ByteArray} {e : TrailEntry} {j : Nat} (once : Once t) (n : Names t e j) :
    (walk len chk dec comp words cap (markIf marks)).place t e = .ok j := by
  have found : (List.range (walk len chk dec comp words cap (markIf marks)).table.count.toNat).find? (fun j =>
      (walk len chk dec comp words cap (markIf marks)).inUse t j && byteArrayReadU64 t ((walk len chk dec comp words cap
          (markIf marks)).recAt j +
        (walk len chk dec comp words cap (markIf marks)).table.id.toNat) == (walk len chk dec comp words cap (markIf
            marks)).idOf e) = some j := by
    have holds (i : Nat) : ((walk len chk dec comp words cap (markIf marks)).inUse t i && byteArrayReadU64 t
        ((walk len chk dec comp words cap (markIf marks)).recAt i + (walk len chk dec comp words cap (markIf
            marks)).table.id.toNat) ==
          (walk len chk dec comp words cap (markIf marks)).idOf e) = true ↔ (positionIn t i).active ≠ 0 ∧ (positionIn t
              i).marketId =
            byteArrayReadU64 e.acct.data Rec.Market.marketIdOff.toNat := by
      rw [inUse_eq, recId_eq, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact Iff.rfl
    refine List.find?_eq_some_iff_getElem.mpr ⟨(holds j).mpr ⟨n.used, n.id⟩, j, ?_, List.getElem_range _,
      fun i lt => ?_⟩
    · rw [List.length_range]
      exact n.inside
    · rw [List.getElem_range, Bool.not_eq_true']
      refine Bool.eq_false_iff.mpr fun yes => ?_
      obtain ⟨used, id⟩ := (holds i).mp yes
      exact Nat.ne_of_lt lt (once i (Nat.lt_trans lt n.inside) j n.inside used n.used (.inl (id.trans n.id.symm)))
  unfold Walk.place
  rw [found]
  dsimp only
  rw [recMarket_eq, n.market, beq_self_eq_true]
  rfl

/-- The position of the passed market `e` as the call reads it. -/
abbrev entryPosition (t : ByteArray) (slot : UInt64) (e : TrailEntry) : Position := positionAt t slot e.key e.acct

/-! ### First pass -/

theorem looks_fit {t : ByteArray} {slot : UInt64} : ∀ {es : List TrailEntry} {s : State}, s.d = slot →
    (∀ e ∈ es, (walk len chk dec comp words cap (markIf marks)).place t e = .ok (recordOf t e.key) ∧ Room (entryPosition
        t slot e)) →
    s.a.toNat + total freedOf (es.map (entryPosition t slot)) < 2 ^ 64 →
    ∃ s', es.foldlM ((walk len chk dec comp words cap (markIf marks)).lookOne t) s = .ok s'
  | [], s, _, _, _ => ⟨s, rfl⟩
  | e :: es, s, now, each, small => by
    obtain ⟨placed, room⟩ := each e (List.mem_cons_self ..)
    rw [List.map_cons, total_cons] at small
    subst now
    obtain ⟨s1, one⟩ := add_fits (s := s) (m := seenAt t e.key e.acct) (l := placeAt t (recordOf t e.key)) room (by
      change _ + freedOf (entryPosition t s.d e) < _
      omega)
    obtain ⟨-, same, q, settled⟩ := PortfolioWritten.add_ok one
    have more := (settleOne_exact settled).1
    change _ = _ + freedOf (entryPosition t s.d e) at more
    dsimp only at more
    obtain ⟨s', rest⟩ := looks_fit (es := es) (s := s1) same (fun a m => each a (List.mem_cons_of_mem _ m))
      (by omega)
    refine ⟨s', ?_⟩
    rw [List.foldlM_cons]
    unfold Walk.lookOne at rest ⊢
    rw [placed]
    change ((Impl.PortfolioWalk.add s (seenAt t e.key e.acct) (placeAt t (recordOf t e.key))).eval >>= _) = _
    rw [one]
    exact rest

/-! ### Second pass -/

/-- What a turn leaves of the free money. -/
theorem turn_free {last : PortfolioWritten.Last} {tally : PortfolioBooked.Tally} (one : Turn comp cap last tally)
    {s : State} {m : Seen} {l : Place} {v : Written} (h : (comp s m l).eval = .ok v) :
    v.free.toNat = s.a.toNat - debtOf (whole m s.d) ∧ v.slot = s.d ∧ ∃ q q' shut, (last s m l q).eval = .ok (q', shut) ∧
      q.trader.cash.toNat ≤ needOf (whole m s.d) ∧ q.trader.mm.toNat = needOf (whole m s.d) ∧
      q.trader.im.toNat = openOf (whole m s.d) ∧
      v.lock = q'.trader.cash ∧ v.mm = q'.trader.mm ∧ v.im = q'.trader.im := by
  obtain ⟨free, spare, q, q', shut, settled, done, written, -⟩ := one h
  simp only [settleAndPayOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at settled
  obtain ⟨⟨w, q1⟩, h1, ⟨f, q2⟩, h2, rfl, rfl, rfl⟩ := settled
  obtain ⟨-, debt, b⟩ := settleOne_exact h1
  obtain ⟨left, -, b2⟩ := payOne_exact b debt h2
  obtain ⟨isFree, isSlot, -⟩ := written.state
  obtain ⟨-, -, mm, im, lock⟩ := written.trader
  refine ⟨by rw [isFree]; exact left, isSlot, _, q', shut, done, ?_, b2.mm, b2.im, lock, mm, im⟩
  dsimp only
  have k : keptOf (whole m s.d) ≤ needOf (whole m s.d) := Nat.min_le_right ..
  have c := b2.lock
  have n := b2.mm
  have x := excess_toNat q2.trader.mm q2.trader.cash
  have y := least_toNat (cap s) (excess q2.trader.mm q2.trader.cash)
  have b3 := q2.trader.mm.toNat_lt
  rw [add_toNat (by omega)]
  omega

/-- A table in which some records were already settled: they keep their number and their market, or are free. -/
def Kept (t u : ByteArray) : Prop := ∀ k < 8, (positionIn u k).active ≠ 0 → (positionIn t k).active ≠ 0 ∧
  (positionIn u k).marketId = (positionIn t k).marketId ∧ (positionIn u k).market = (positionIn t k).market

theorem Kept.once {t u : ByteArray} (h : Kept t u) (once : Once t) : Once u := fun i hi k hk ui uk same => by
  obtain ⟨a, b, b'⟩ := h i hi ui
  obtain ⟨c, d, d'⟩ := h k hk uk
  exact once i hi k hk a c (same.imp (fun s => b.symm.trans (s.trans d)) fun s => b'.symm.trans (s.trans d'))

theorem written_kept {l : Rec.Leg} {v : Written} (used : (written l v).active ≠ 0) :
    l.active ≠ 0 ∧ (written l v).marketId = l.marketId ∧ (written l v).market = l.market := by
  unfold written at used ⊢
  split at used
  · exact absurd rfl used
  · next h =>
    rw [ite_eq_right h]
    exact ⟨used, rfl, rfl⟩

/-- One turn of any walk, when its record is found and its numbers can be computed. -/
theorem writeStep_ok {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} (w : Walk n len la lr α γ δ ρ)
    {g : Walk.Done} {e : TrailEntry} {j : Nat} {v : ρ} (placed : w.place g.table e = .ok j)
    (computed : (w.step.compute g.state ((w.step.acc (w.step.row.eval (w.record g.table j))).eval e.acct.data)
      (w.step.row.eval (w.record g.table j))).eval = .ok v) : ∃ g1, w.writeStep g e = .ok g1 := by
  unfold Walk.writeStep Walk.writeOne
  simp only [placed, computed, Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact ⟨_, rfl⟩

/-- One turn that can be computed. -/
theorem step_ok {t : ByteArray} {e : TrailEntry} {g : Walk.Done} {v : Written} {i : Nat} (once : Once t)
    (kept : Kept t g.table) (names : Names t e i) (same : positionIn g.table i = positionIn t i)
    (computed : (comp g.state ((seen (placeAt t i)).eval e.acct.data) (placeAt t i)).eval = .ok v) :
    ∃ g1, (walk len chk dec comp words cap (markIf marks)).writeStep g e = .ok g1 := by
  have here : placeAt g.table i = placeAt t i := by rw [placeAt_leg, placeAt_leg, same]
  have now : Names g.table e i := by
    obtain ⟨a, b, c, d⟩ := names
    rw [← same] at b c d
    exact ⟨a, b, c, d⟩
  rw [← here] at computed
  exact writeStep_ok _ (place_works (kept.once once) now) computed

/-- What that turn leaves. -/
theorem step_did {t : ByteArray} {e : TrailEntry} {g g1 : Walk.Done} {v : Written} {i : Nat} (once : Once t)
    (size : g.table.size = 904) (kept : Kept t g.table) (names : Names t e i)
    (same : positionIn g.table i = positionIn t i)
    (computed : (comp g.state ((seen (placeAt t i)).eval e.acct.data) (placeAt t i)).eval = .ok v)
    (step : (walk len chk dec comp words cap (markIf marks)).writeStep g e = .ok g1) :
    g1.table.size = 904 ∧ g1.state = stateAfter v ∧ Kept t g1.table ∧
      ∀ k ≠ i, positionIn g1.table k = positionIn g.table k := by
  obtain ⟨j, w, turned, next, table, -, legJ, legK⟩ := turn size step
  have isI : j = i := by
    obtain ⟨a, -, c⟩ := kept j turned.inside turned.used
    exact once j turned.inside _ names.inside a names.used
      (.inr (c.symm.trans (turned.market.trans names.market.symm)))
  subst isI
  have isV : w = v := by
    have h := (turned.same (t := t) same).computed
    exact Except.ok.inj (h.symm.trans computed)
  subst isV
  refine ⟨by rw [table, Words.put_size, size], next, fun k hk used => ?_, legK⟩
  by_cases eq : k = j
  · subst eq
    rw [legJ] at used ⊢
    rw [← same]
    exact written_kept used
  · rw [legK k eq] at used ⊢
    exact kept k hk used

/-- The second pass runs to the end, if each turn can be computed from the free money that the turns before left. -/
theorem writes_fit {last : PortfolioWritten.Last} {tally : PortfolioBooked.Tally} (one : Turn comp cap last tally)
    {t : ByteArray} {slot : UInt64} (once : Once t) (es : List TrailEntry) : ∀ (g : Walk.Done),
    g.table.size = 904 → g.state.d = slot → Kept t g.table → (es.map (·.key)).Nodup →
    (∀ e ∈ es, Names t e (recordOf t e.key) ∧ positionIn g.table (recordOf t e.key) = positionIn t (recordOf t e.key)) →
    (∀ pre e post, es = pre ++ e :: post → ∀ s : State, s.d = slot →
      s.a.toNat = g.state.a.toNat - total debtOf (pre.map (entryPosition t slot)) →
      ∃ v, (comp s (seenAt t e.key e.acct) (placeAt t (recordOf t e.key))).eval = .ok v) →
    ∃ g', es.foldlM (walk len chk dec comp words cap (markIf marks)).writeStep g = .ok g' := by
  induction es with
  | nil => exact fun g _ _ _ _ _ _ => ⟨g, rfl⟩
  | cons e es ih =>
    intro g size now kept distinct each computes
    obtain ⟨names, same⟩ := each e (List.mem_cons_self ..)
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨v, computed⟩ := computes [] e es rfl g.state now (Nat.sub_zero _).symm
    obtain ⟨g1, step⟩ := step_ok (len := len) (chk := chk) (dec := dec) (words := words) (cap := cap) (marks :=
        marks) once kept names same computed
    obtain ⟨size1, next, kept1, legK⟩ := step_did (cap := cap) (marks := marks) once size kept names same computed step
    obtain ⟨left, isSlot, -⟩ := turn_free one computed
    have free1 : g1.state.a.toNat = g.state.a.toNat - debtOf (entryPosition t slot e) := by
      rw [next, ← now]
      exact left
    have rest := ih g1 size1 (by rw [next]; exact isSlot.trans now) kept1 distinct.2 (fun a m => by
      obtain ⟨n, s⟩ := each a (List.mem_cons_of_mem _ m)
      refine ⟨n, (legK _ fun eq => ?_).trans s⟩
      have key := n.market
      rw [eq, names.market] at key
      exact distinct.1 (key ▸ List.mem_map.mpr ⟨a, m, rfl⟩)) (fun pre a post split s isNow isFree => by
      refine computes (e :: pre) a post (by rw [split]; rfl) s isNow ?_
      rw [isFree, free1, List.map_cons, total_cons]
      omega)
    obtain ⟨g', rest⟩ := rest
    refine ⟨g', ?_⟩
    rw [List.foldlM_cons, step]
    exact rest

/-! ### The sums over the records -/

/-- What both calls do last with a position leaves no larger lock and no larger margin. -/
def Shrinks (last : PortfolioWritten.Last) : Prop := ∀ {s : State} {m : Seen} {l : Place} {q q' : Position}
  {shut : Bool}, (last s m l q).eval = .ok (q', shut) →
  q'.trader.cash.toNat ≤ q.trader.cash.toNat ∧ q'.trader.mm.toNat ≤ q.trader.mm.toNat ∧
    q'.trader.im.toNat ≤ q.trader.im.toNat

theorem pure_shrinks : Shrinks PortfolioWritten.lastPay := fun h => by
  cases h
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem close_shrinks : Shrinks PortfolioWritten.lastClose := fun {s m l q q' shut} h => by
  have stays : q' = q ∨ q'.trader = ⟨0, 0, 0, 0, 0, 0⟩ := by
    simp only [PortfolioWritten.lastClose, Scalar.eval_ok_bind] at h
    obtain ⟨t, -, h⟩ := h
    rw [Scalar.eval_ite] at h
    split at h
    · exact .inl (Prod.mk.inj (Except.ok.inj h)).1.symm
    simp only [Scalar.eval_ok_bind] at h
    obtain ⟨_, -, c, closes, h⟩ := h
    rw [Scalar.eval_ite] at h
    split at h
    · exact .inl (Prod.mk.inj (Except.ok.inj h)).1.symm
    obtain rfl := (Prod.mk.inj (Except.ok.inj h)).1
    simp only [close, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at closes
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := closes
    exact .inr rfl
  rcases stays with rfl | empty
  · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · rw [empty]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- Three small numbers. -/
def Small (l : Rec.Leg) : Prop := l.lockedMm.toNat ≤ marginMost ∧ l.cachedMm.toNat ≤ marginMost ∧
  l.cachedIm.toNat ≤ marginMost

theorem none_small : Small noPosition := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- After the second pass every record is small, so the sums over them fit. -/
theorem sums_fit {last : PortfolioWritten.Last} {tally : PortfolioBooked.Tally} (one : Turn comp cap last tally)
    (shrinks : Shrinks last) {t : ByteArray} (once : Once t) {es : List TrailEntry} {g g' : Walk.Done}
    (table : g.table = t) (size : t.size = 904) (distinct : (es.map (·.key)).Nodup)
    (free : ∀ k < 8, (positionIn t k).active = 0 → positionIn t k = noPosition)
    (each : ∀ e ∈ es, Names t e (recordOf t e.key) ∧ ∀ slot, Room (entryPosition t slot e))
    (all : ∀ k < 8, (positionIn t k).active ≠ 0 → ∃ e ∈ es, (positionIn t k).market = e.key)
    (h : es.foldlM (walk len chk dec comp words cap (markIf marks)).writeStep g = .ok g') : ∀ k < 8,
        Small (positionIn g'.table k) := by
  subst table
  obtain ⟨state, js, w⟩ := turned (cap := cap) (marks := marks) es size distinct h
  have named (p : Nat) (lt : p < es.length) : js p = recordOf g.table es[p].key := by
    obtain ⟨v, now, -⟩ := w.each p lt
    have n := (each _ (List.getElem_mem lt)).1
    exact once _ now.inside _ n.inside now.used n.used (.inr (now.market.trans n.market.symm))
  intro k hk
  by_cases found : ∃ p, ∃ _ : p < es.length, js p = k
  · obtain ⟨p, lt, rfl⟩ := found
    obtain ⟨v, now, -, leg⟩ := w.each p lt
    have room := (each _ (List.getElem_mem lt)).2 (state p).d
    have computed := now.computed
    rw [named p lt] at computed
    obtain ⟨-, -, q, q', _, done, lock, mm, im, a, b, c⟩ :=
      turn_free one (m := seenAt g.table es[p].key es[p].acct) computed
    obtain ⟨m1, m2⟩ := margins_small room
    obtain ⟨s1, s2, s3⟩ := shrinks done
    change _ ≤ needOf (entryPosition g.table (state p).d es[p]) at lock
    change _ = needOf (entryPosition g.table (state p).d es[p]) at mm
    change _ = openOf (entryPosition g.table (state p).d es[p]) at im
    rw [leg]
    unfold written
    split
    · exact none_small
    · refine ⟨?_, ?_, ?_⟩
      · change v.lock.toNat ≤ _
        rw [a]
        omega
      · change v.mm.toNat ≤ _
        rw [b]
        omega
      · change v.im.toNat ≤ _
        rw [c]
        omega
  · have no : ∀ p < es.length, js p ≠ k := fun p lt eq => found ⟨p, lt, eq⟩
    rw [w.others k no]
    by_cases used : (positionIn g.table k).active = 0
    · rw [free k hk used]
      exact none_small
    · obtain ⟨e, m, market⟩ := all k hk used
      obtain ⟨p, lt, rfl⟩ := List.mem_iff_getElem.mp m
      have n := (each _ m).1
      exact absurd ((named p lt).trans (once _ n.inside k hk n.used used (.inr (n.market.trans market.symm)))) (no p lt)

theorem summed_fits {t : ByteArray} {f : Rec.Leg → UInt64} (h : ∀ k < 8, (f (positionIn t k)).toNat ≤ marginMost) :
    summed t f < 2 ^ 64 := by
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  have d := h 3 (by decide)
  have e := h 4 (by decide)
  have i := h 5 (by decide)
  have j := h 6 (by decide)
  have k := h 7 (by decide)
  unfold summed marginMost at *
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

end Percolator.Core.Proofs.PortfolioPasses
