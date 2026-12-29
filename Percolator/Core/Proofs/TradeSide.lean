import Percolator.Core.Proofs.TradeChain
import Percolator.Core.Proofs.TradeJoin
import Percolator.Core.Proofs.TradeAfter

/-!
# What the first pass says of one trader, in the words of the promises

`Side`: one portfolio of the trade, with what the first pass has checked. From it: the trader is up to date in the
markets that are not traded (`Side.fresh`), and the flag of the program is "not all prices are young" (`Side.young`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSide

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Proofs.TradeRows (held held_some held_none)
open Percolator.Core.Proofs.TradeFolds (idAt)
open Percolator.Core.Proofs.TradeFirstPass (Seen old)
open Percolator.Core.Proofs.TradeLook (Kind Stale)
open Percolator.Core.Proofs.TradeBridge (mem_positions)
open Percolator.Core.Proofs.TradeDone (YoungFor)

/-- The passed markets, as the chain has them: different ones, with different numbers. -/
structure Passed (c : Chain) (pid dex : Pubkey) (rest : List TrailEntry) : Prop where
  acct : ∀ e ∈ rest, e.acct = c.acctOrEmpty e.key
  market : ∀ e ∈ rest, MarketOf c pid dex e.key
  keys : (rest.map (·.key)).Nodup
  ids : (rest.map idAt).Nodup

/-- One portfolio. `must i`: it has to be up to date in the `i`-th passed market. -/
structure Side (c : Chain) (pid dex p : Pubkey) (rest : List TrailEntry) (must : Nat → Bool) : Prop where
  sane : Sane c pid dex
  portfolio : PortfolioOf c pid dex p
  passed : Passed c pid dex rest
  all : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active ≠ 0 → ∃ e ∈ rest,
    (positionIn (c.acctOrEmpty p).data j).marketId = idAt e ∧ (positionIn (c.acctOrEmpty p).data j).market = e.key
  seen : ∀ q ∈ rest.zipIdx, Seen (c.acctOrEmpty p).data (portfolioAt c p).capital (must q.2) q.1

/-- The passed markets that are traded. -/
def tradedKeys (rest : List TrailEntry) (traded : Nat → Bool) : List Pubkey :=
  (rest.zipIdx.filter fun q => traded q.2).map (·.1.key)

variable {c : Chain} {pid dex p : Pubkey} {rest : List TrailEntry} {must traded : Nat → Bool}

theorem Passed.id_eq (h : Passed c pid dex rest) {e : TrailEntry} (he : e ∈ rest) :
    idAt e = (marketAt c e.key).marketId := by
  unfold idAt
  rw [h.acct e he]
  rfl

theorem Passed.number (h : Passed c pid dex rest) {e e' : TrailEntry} (he : e ∈ rest) (he' : e' ∈ rest)
    (same : (marketAt c e.key).marketId = (marketAt c e'.key).marketId) : e = e' := by
  rw [← h.id_eq he, ← h.id_eq he'] at same
  exact PortfolioBooked.same_of_map h.ids e he e' he' same

theorem Passed.key_eq (h : Passed c pid dex rest) {e e' : TrailEntry} (he : e ∈ rest) (he' : e' ∈ rest)
    (same : e.key = e'.key) : e = e' := h.number he he' (by rw [same])

/-- A traded market, by its place or by its key. -/
theorem Passed.traded_iff (h : Passed c pid dex rest) {q : TrailEntry × Nat} (hq : q ∈ rest.zipIdx) :
    q.1.key ∈ tradedKeys rest traded ↔ traded q.2 = true := by
  unfold tradedKeys
  constructor
  · intro mem
    obtain ⟨r, hr, same⟩ := List.mem_map.mp mem
    obtain ⟨hr, t⟩ := List.mem_filter.mp hr
    have e := h.key_eq (List.fst_mem_of_mem_zipIdx hr) (List.fst_mem_of_mem_zipIdx hq) same
    have ir := List.mk_mem_zipIdx_iff_getElem?.mp (show (r.1, r.2) ∈ rest.zipIdx from hr)
    have iq := List.mk_mem_zipIdx_iff_getElem?.mp (show (q.1, q.2) ∈ rest.zipIdx from hq)
    obtain ⟨lr, er⟩ := List.getElem?_eq_some_iff.mp ir
    obtain ⟨lq, eq⟩ := List.getElem?_eq_some_iff.mp iq
    have : r.2 = q.2 := by
      have n := List.pairwise_iff_getElem.mp h.keys
      refine Decidable.byContradiction fun ne => ?_
      rcases Nat.lt_or_gt_of_ne ne with lt | lt
      · refine n r.2 q.2 (by simpa using lr) (by simpa using lq) lt ?_
        simp only [List.getElem_map, er, eq, e]
      · refine n q.2 r.2 (by simpa using lq) (by simpa using lr) lt ?_
        simp only [List.getElem_map, er, eq, e]
    exact this ▸ t
  · exact fun t => List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, t⟩, rfl⟩

theorem le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

theorem kind (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) {l : Rec.Leg} (hl : l ∈ positions c p) :
    Kind (marketAt c l.market) l := by
  obtain ⟨isM, -, -, side, flat, -⟩ := (sane.2.1 p is).2.2.2 l hl
  refine ⟨side, flat, fun some => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := sane.1 [p] (by simp) (by simpa using is) l.market isM
  have one (g : Rec.Leg → Nat) (zero : g noPosition = 0) : g l ≤ heldIn c [p] l.market g := by
    simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    change _ ≤ ((legsIn c p l.market).map g).sum
    exact le_sum (List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, by simp⟩))
  unfold sideUnits
  rcases side.resolve_left some with s | s
  · have := Nat.le_trans (one (units SIDE_LONG) rfl) h1
    unfold units at this
    rw [ite_eq_left s] at this
    rw [s]
    exact this
  · have := Nat.le_trans (one (units SIDE_SHORT) rfl) h2
    unfold units at this
    rw [ite_eq_left s] at this
    rw [s]
    exact this

/-- The passed market of a position, and that the program saw this position there. -/
theorem Side.place (h : Side c pid dex p rest must) {l : Rec.Leg} (hl : l ∈ positions c p) :
    ∃ q ∈ rest.zipIdx, q.1.key = l.market ∧ held (c.acctOrEmpty p).data (idAt q.1) = TradeDone.positionOf l := by
  obtain ⟨j, lt, rfl, used⟩ := mem_positions.mp hl
  obtain ⟨e, he, isId, isKey⟩ := h.all j lt used
  obtain ⟨i, li, eq⟩ := List.mem_iff_getElem.mp he
  refine ⟨(e, i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨li, eq⟩), isKey.symm, ?_⟩
  exact held_some (TradeBridge.good_of h.sane h.portfolio) lt used isId

/-- **Up to date** in every market outside `except`, if the program had to look there. -/
theorem Side.fresh (h : Side c pid dex p rest must) {except : List Pubkey}
    (looked : ∀ q ∈ rest.zipIdx, q.1.key ∉ except → must q.2 = true) : Fresh c p except := by
  intro l hl other
  obtain ⟨q, hq, isKey, isHeld⟩ := h.place hl
  have he := List.fst_mem_of_mem_zipIdx hq
  have ok := (h.seen q hq).fresh (looked q hq (isKey ▸ other))
  rw [isHeld, h.passed.acct _ he, isKey] at ok
  exact TradeLook.fresh_ok (kind h.sane h.portfolio hl) ok

/-- What the program holds of a passed market is what the promises read there. -/
theorem Side.held_is (h : Side c pid dex p rest must) {e : TrailEntry} (he : e ∈ rest) :
    held (c.acctOrEmpty p).data (idAt e) = TradeDone.read c p e.key := by
  rw [h.passed.id_eq he]
  refine TradeBridge.held_read (passed := rest.map (·.key)) h.sane h.portfolio ?_ ?_ ?_ (List.mem_map_of_mem he)
  · intro m hm
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
    exact h.passed.market e' he'
  · intro m hm m' hm' same
    obtain ⟨e1, h1, rfl⟩ := List.mem_map.mp hm
    obtain ⟨e2, h2, rfl⟩ := List.mem_map.mp hm'
    rw [h.passed.number h1 h2 same]
  · intro l hl
    obtain ⟨q, hq, isKey, -⟩ := h.place hl
    exact isKey ▸ List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx hq)

/-- The units of the position that the program holds are 0 exactly if no position with a side is there. -/
theorem Side.units_iff (h : Side c pid dex p rest must) {e : TrailEntry} (he : e ∈ rest) :
    ((held (c.acctOrEmpty p).data (idAt e)).long ≠ 0 ∨ (held (c.acctOrEmpty p).data (idAt e)).short ≠ 0) ↔
      ∃ l ∈ positions c p, l.market = e.key ∧ l.side ≠ SIDE_FLAT := by
  rw [h.held_is he]
  unfold TradeDone.read
  constructor
  · split
    · next l _ first =>
      intro some
      obtain ⟨hl, at_⟩ := List.mem_filter.mp (first ▸ List.mem_cons_self : l ∈ legsIn c p e.key)
      refine ⟨l, hl, of_decide_eq_true at_, fun flat => ?_⟩
      unfold TradeDone.positionOf at some
      rw [flat] at some
      revert some
      simp [show ¬ SIDE_FLAT = SIDE_LONG by decide, show ¬ SIDE_FLAT = SIDE_SHORT by decide]
    · intro some
      simp at some
  · rintro ⟨l, hl, at_, some⟩
    have k := kind h.sane h.portfolio hl
    have units : l.rawBasis ≠ 0 := fun z => some (k.flat.mpr z)
    rcases TradeRead.legs_one h.sane h.portfolio e.key with none | ⟨l', -, -, only⟩
    · have : l ∈ legsIn c p e.key := List.mem_filter.mpr ⟨hl, decide_eq_true at_⟩
      rw [none] at this
      exact absurd this List.not_mem_nil
    · have : l ∈ legsIn c p e.key := List.mem_filter.mpr ⟨hl, decide_eq_true at_⟩
      rw [only, List.mem_singleton] at this
      subst this
      rw [only]
      change (if l.side = SIDE_LONG then l.rawBasis else 0) ≠ 0 ∨ (if l.side = SIDE_SHORT then l.rawBasis else 0) ≠ 0
      rcases k.side.resolve_left some with s | s
      · left
        rw [ite_eq_left s]
        exact units
      · right
        rw [ite_eq_left s]
        exact units

open Classical in
/-- **The flag**: a market of the trader, held or traded, is active and has no young price. -/
theorem Side.young (h : Side c pid dex p rest must) {fills : List Fill}
    (names : fills.map (·.market) = tradedKeys rest traded) :
    rest.zipIdx.any (old (c.acctOrEmpty p).data c.slot traded) = !decide (YoungFor c p fills) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  have flag (q : TrailEntry × Nat) (hq : q ∈ rest.zipIdx) : old (c.acctOrEmpty p).data c.slot traded q = true ↔
      Stale c (marketAt c q.1.key) ∧ ((∃ l ∈ positions c p, l.market = q.1.key ∧ l.side ≠ SIDE_FLAT) ∨
        q.1.key ∈ fills.map (·.market)) := by
    have he := List.fst_mem_of_mem_zipIdx hq
    rw [← h.units_iff he, names, h.passed.traded_iff hq]
    unfold old
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, bne_iff_ne, bne_iff_ne, bne_iff_ne]
    refine and_congr_left fun _ => ?_
    rw [TradeLook.stale_is c, h.passed.acct _ he]
    change (if Stale c (marketAt c q.1.key) then (1 : UInt64) else 0) ≠ 0 ↔ _
    split
    · next yes => exact iff_of_true (by decide) yes
    · next no => exact iff_of_false (fun h => h rfl) no
  constructor
  · rintro ⟨q, hq, isOld⟩ ⟨priced, young⟩
    obtain ⟨⟨active, late⟩, ⟨l, hl, at_, some⟩ | traded⟩ := (flag q hq).mp isOld
    · exact late (at_ ▸ priced l hl some (at_ ▸ active))
    · obtain ⟨f, hf, isKey⟩ := List.mem_map.mp traded
      have := young f hf
      unfold Fill.m at this
      rw [isKey] at this
      exact late (this active)
  · intro notYoung
    refine Classical.byContradiction fun none => notYoung ⟨fun l hl some => ?_, fun f hf => ?_⟩
    · intro m active
      refine Classical.byContradiction fun late => none ?_
      obtain ⟨q, hq, isKey, -⟩ := h.place hl
      refine ⟨q, hq, (flag q hq).mpr ⟨?_, .inl ⟨l, hl, isKey.symm, some⟩⟩⟩
      rw [isKey]
      exact ⟨active, late⟩
    · intro active
      refine Classical.byContradiction fun late => none ?_
      have mem : f.market ∈ tradedKeys rest traded := names ▸ List.mem_map_of_mem hf
      obtain ⟨q, hq, isKey⟩ := List.mem_map.mp mem
      have hq := (List.mem_filter.mp hq).1
      refine ⟨q, hq, (flag q hq).mpr ⟨?_, .inr ?_⟩⟩
      · rw [isKey]
        exact ⟨active, late⟩
      · rw [isKey]
        exact List.mem_map_of_mem hf

end Percolator.Core.Proofs.TradeSide
