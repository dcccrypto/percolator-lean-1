import Percolator.Core.Proofs.TradeFirstPass
import Percolator.Core.Proofs.TradeCalls

/-!
# Everything before the call, for Op 11 and Op 23

`before_ok`: what the program has checked when the first pass is accepted (`Checked`). In particular every position of
both portfolios is in a passed market.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeBefore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall (OfferCall maxOffers)
open LeanSVM.Verify.OfferCall.OfferCall (inUse)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeRecords (holdings)
open Percolator.Core.Proofs.TradeTable Percolator.Core.Proofs.TradeRows
open Percolator.Core.Proofs.TradeFolds (Trade idAt ok_bind)
open Percolator.Core.Proofs.TradeFirstPass
open Percolator.Core.Proofs.TradeCalls (length_le_of_inside)

variable {n : Nat} {len : UInt64} {la : Nat} {L A γ o : Type}
variable {h : Trade n len la L A γ o} {a b : Fin n} {both : Bool}

/-! ### Every position is in a passed market -/

theorem mapM_ok {α β : Type} {f : α → Except UInt64 β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    l.map f = r.map .ok
  | [], r, run => by
    obtain rfl := Except.ok.inj run
    rfl
  | x :: l, r, run => by
    rw [List.mapM_cons] at run
    obtain ⟨v, one, run⟩ := ok_bind run
    obtain ⟨vs, rest, run⟩ := ok_bind run
    obtain rfl := Except.ok.inj run
    rw [List.map_cons, List.map_cons, one, mapM_ok rest]

/-- The places that were found for the passed markets: different ones, all in use. -/
theorem places {c : Fin n} {d : ByteArray} : ∀ {l : List TrailEntry} {r : List (Option Nat)},
    (l.map idAt).Nodup → l.map (fun e => h.find (holdings c) d (idAt e) e.key) = r.map .ok →
    (r.filterMap id).Nodup ∧ (∀ j ∈ r.filterMap id, j < 8 ∧ (positionIn d j).active ≠ 0 ∧
      ∃ e ∈ l, (positionIn d j).marketId = idAt e ∧ (positionIn d j).market = e.key) ∧
      (r.filterMap id).length = r.countP Option.isSome
  | [], [], _, _ => ⟨List.nodup_nil, fun _ no => absurd no List.not_mem_nil, rfl⟩
  | [], _ :: _, _, eq => by cases eq
  | _ :: _, [], _, eq => by cases eq
  | e :: l, r :: rs, nodup, eq => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rw [List.map_cons, List.map_cons, List.cons.injEq] at eq
    obtain ⟨p1, p2, p3⟩ := places nodup.2 eq.2
    have later : ∀ j ∈ rs.filterMap id, j < 8 ∧ (positionIn d j).active ≠ 0 ∧
        ∃ e' ∈ e :: l, (positionIn d j).marketId = idAt e' ∧ (positionIn d j).market = e'.key := fun j hj => by
      obtain ⟨h1, h2, e', he, h3⟩ := p2 j hj
      exact ⟨h1, h2, e', List.mem_cons_of_mem _ he, h3⟩
    cases r with
    | none => exact ⟨p1, later, by simpa using p3⟩
    | some i =>
      obtain ⟨lt, used, isId, isKey⟩ := find_some eq.1
      have here : (some i :: rs).filterMap id = i :: rs.filterMap id := rfl
      rw [here]
      refine ⟨List.nodup_cons.mpr ⟨fun again => ?_, p1⟩, fun j hj => ?_, by simpa using p3⟩
      · obtain ⟨-, -, e', he, h3, -⟩ := p2 i again
        exact nodup.1 (List.mem_map.mpr ⟨e', he, h3.symm.trans isId⟩)
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨lt, used, e, List.mem_cons_self, isId, isKey⟩
        · exact later j hj

theorem covered_ok (is : IsLook h a b both) {x : Query.Inputs (Fin n)} {c : Fin n}
    (nodup : (x.rest.map idAt).Nodup) (ok : h.covered x (holdings c) = .ok ()) :
    ∀ j < 8, (positionIn (x.acct c).data j).active ≠ 0 →
      ∃ e ∈ x.rest, (positionIn (x.acct c).data j).marketId = idAt e ∧
        (positionIn (x.acct c).data j).market = e.key := by
  unfold OfferCall.covered at ok
  simp only [idOf_eq is] at ok
  obtain ⟨r, found, ok⟩ := ok_bind ok
  have count : r.countP Option.isSome = (List.range 8).countP (inUse (holdings c) (x.acct c).data) := by
    refine Decidable.byContradiction fun ne => ?_
    change (if (r.countP Option.isSome != (List.range 8).countP (inUse (holdings c) (x.acct c).data)) = true then
      Except.error h.reads.err else .ok ()) = .ok () at ok
    rw [ite_eq_left (bne_iff_ne.mpr ne)] at ok
    cases ok
  obtain ⟨p1, p2, p3⟩ := places nodup (mapM_ok found)
  intro j lt used
  refine Classical.byContradiction fun no => ?_
  have new : j ∉ r.filterMap id := fun hj => no (p2 j hj).2.2
  have := length_le_of_inside (m := (List.range 8).filter (inUse (holdings c) (x.acct c).data))
    (List.nodup_cons.mpr ⟨new, p1⟩) fun i hi => by
      rw [List.mem_filter, List.mem_range, inUse_iff]
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨lt, used⟩
      · exact ⟨(p2 i hi).1, (p2 i hi).2.1⟩
  rw [List.length_cons, p3, count, List.countP_eq_length_filter] at this
  omega

/-! ### All of it -/

/-- What the program has checked when it goes on after the first pass. -/
structure Checked (h : Trade n len la L A γ o) (a b : Fin n) (both : Bool) (x : Query.Inputs (Fin n)) (slot : UInt64)
    (asked : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St) : Prop where
  passed : x.rest.length ≤ h.reads.max
  data : h.reads.legFirst + x.rest.length * 18 ≤ x.ix.size
  read : (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).eval x = .ok asked.read
  admitted : ∀ e ∈ x.rest, h.admit x e = .ok ()
  numbers : (∀ e ∈ x.rest, idAt e ≠ 0) ∧ (x.rest.map idAt).Pairwise fun u v => u.toNat < v.toNat
  first : ∀ j < 8, (positionIn (x.acct a).data j).active ≠ 0 → ∃ e ∈ x.rest,
    (positionIn (x.acct a).data j).marketId = idAt e ∧ (positionIn (x.acct a).data j).market = e.key
  second : ∀ j < 8, (positionIn (x.acct b).data j).active ≠ 0 → ∃ e ∈ x.rest,
    (positionIn (x.acct b).data j).marketId = idAt e ∧ (positionIn (x.acct b).data j).market = e.key
  walked : Walked both asked.read (x.acct a).data (x.acct b).data (h.traded x) x.rest.zipIdx
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, slot⟩ asked.state
  few : (x.rest.zipIdx.filter fun p => h.traded x p.2).length ≤ 8

theorem Checked.nodup {x : Query.Inputs (Fin n)} {slot : UInt64}
    {asked : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St} (c : Checked h a b both x slot asked) :
    (x.rest.map idAt).Nodup :=
  c.numbers.2.imp fun lt eq => by
    rw [eq] at lt
    omega

theorem guard {c : Prop} [Decidable c] {e : UInt64} {α : Type} {k : Except UInt64 α} {r : α}
    (ok : (if c then .error e else k) = .ok r) : ¬ c ∧ k = .ok r := by
  split at ok
  · cases ok
  · next no => exact ⟨no, ok⟩

theorem forM_ok {α : Type} {f : α → Except UInt64 Unit} : ∀ {l : List α}, l.forM f = .ok () → ∀ e ∈ l, f e = .ok ()
  | [], _, _, no => absurd no List.not_mem_nil
  | x :: l, run, e, he => by
    change (forM (x :: l) f) = _ at run
    rw [List.forM_cons] at run
    obtain ⟨_, one, run⟩ := ok_bind run
    rcases List.mem_cons.mp he with rfl | he
    · exact one
    · exact forM_ok run e he

/-- **Everything before the call.** The two portfolios are given as well formed (`Good`). -/
theorem before_ok (is : IsLook h a b both) (all : h.reads.takerAll = true ∧ h.reads.makerAll = true)
    {x : Query.Inputs (Fin n)} {slot : UInt64}
    {asked : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St} (goodT : TradeRows.Good (x.acct a).data)
    (goodM : TradeRows.Good (x.acct b).data) (ok : h.before x slot = .ok asked) :
    Checked h a b both x slot asked := by
  unfold OfferCall.before at ok
  simp only [all.1, all.2, ite_true, is.taker, is.maker] at ok
  obtain ⟨passed, ok⟩ := guard ok
  obtain ⟨data, ok⟩ := guard ok
  obtain ⟨r, read, ok⟩ := ok_bind ok
  obtain ⟨_, admitted, ok⟩ := ok_bind ok
  obtain ⟨ids, ok⟩ := guard ok
  obtain ⟨_, c1, ok⟩ := ok_bind ok
  obtain ⟨_, c2, ok⟩ := ok_bind ok
  obtain ⟨c, run, ok⟩ := ok_bind ok
  obtain ⟨few, ok⟩ := guard ok
  obtain rfl := Except.ok.inj ok
  obtain ⟨w1, w2, w3⟩ := walk_ok is goodT goodM run
  dsimp only at w1 w2 w3
  rw [is.start] at w3
  have idIs : h.idOf = idAt := funext (idOf_eq is)
  simp only [idIs, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at ids
  have nodup : (x.rest.map idAt).Nodup := ids.2.imp fun lt eq => by
    rw [eq] at lt
    omega
  refine ⟨Nat.le_of_not_lt passed, Nat.le_of_not_lt data, w1 ▸ read, forM_ok admitted, ids,
    covered_ok is nodup c1, covered_ok is nodup c2, w1 ▸ w3, ?_⟩
  have eight : maxOffers = 8 := rfl
  rw [w2, List.length_nil, eight] at few
  omega

end Percolator.Core.Proofs.TradeBefore
