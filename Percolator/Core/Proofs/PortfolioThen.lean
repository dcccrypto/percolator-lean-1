import Percolator.Core.Proofs.PortfolioMoney
import Percolator.Core.Proofs.PortfolioKeeps

/-! # Refresh and Op 12: each position afterwards (sentences 4, 5, 10, 12, 13) -/
namespace Percolator.Core.Proofs.PortfolioThen
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit (positionIn sideContracts sideUnits marginNeeded)
open Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.PortfolioLegs
open Percolator.Core.Proofs.PortfolioBooked (mine recordOf tableOf)
open Percolator.Core.Proofs.PortfolioTable (written)
open Percolator.Core.Proofs.PortfolioAfter Percolator.Core.Proofs.PortfolioKeeps
open Percolator.Core.Proofs.PortfolioAttempt (facts)
open Percolator.Core.Audit.PortfolioText.Call (sum)
open Percolator.Core.Proofs.PortfolioMoney

variable {op : UInt8}

/-- What is locked for the position afterwards. -/
def lockOf (r : Call op) (l : Rec.Leg) : Nat := r.kept l + min (r.lacks l) (r.spare - sum r.lacks (r.older l))

/-- `l'` is the position `l` after the call. -/
structure Now (r : Call op) (l l' : Rec.Leg) : Prop where
  same : l' = { l with entryK := l'.entryK, posPnl := l'.posPnl, lockedMm := l'.lockedMm, cachedMm := l'.cachedMm,
                       cachedIm := l'.cachedIm }
  index : l'.entryK = (at_ r l).side.k
  unpaid : l'.posPnl.toNat = r.gain l - r.paid l
  mm : l'.cachedMm.toNat = mm l (r.m l)
  im : l'.cachedIm.toNat = im l (r.m l)
  lock : l'.lockedMm.toNat = lockOf r l

/-- My positions `L` in ascending market number, and the record of each after the call. -/
structure Table (r : Call op) (L A : List Rec.Leg) : Prop where
  perm : L.Perm r.mine
  up : L.Pairwise (fun a b => a.marketId < b.marketId)
  length : A.length = L.length
  now : (r.mine').Perm (A.filter (·.active ≠ 0))
  gone : ∀ (i : Nat) (hi : i < L.length) (ha : i < A.length), r.Closes L[i] ∨ r.Done L[i] → A[i] = noPosition
  stays : ∀ (i : Nat) (hi : i < L.length) (ha : i < A.length), ¬ r.Closes L[i] → ¬ r.Done L[i] → Now r L[i] A[i]
  capital : r.h'.capital.toNat = r.spare - sum r.lacks r.mine
  header : OnlySums r.h r.h'
  /-- A free place is all zeros. -/
  empty : ∀ j < 8, (positionIn (r.after.acctOrEmpty r.portfolio.key).data j).active = 0 →
    positionIn (r.after.acctOrEmpty r.portfolio.key).data j = noPosition
  sums : r.h'.totalLockedMm.toNat = sum (·.lockedMm.toNat) r.mine' ∧
    r.h'.totalMm.toNat = sum (·.cachedMm.toNat) r.mine' ∧
    r.h'.totalIm.toNat = sum (·.cachedIm.toNat) r.mine'
  records : ∀ j < 8, (positionIn (r.c.acctOrEmpty r.portfolio.key).data j).active ≠ 0 →
    ∃ (i : Nat) (hi : i < L.length) (ha : i < A.length), L[i] = positionIn (r.c.acctOrEmpty r.portfolio.key).data j ∧
      A[i] = positionIn (r.after.acctOrEmpty r.portfolio.key).data j
  free : ∀ j < 8, (positionIn (r.c.acctOrEmpty r.portfolio.key).data j).active = 0 →
    positionIn (r.after.acctOrEmpty r.portfolio.key).data j = positionIn (r.c.acctOrEmpty r.portfolio.key).data j
  still : r.h' = r.h → (∀ j < 8, positionIn (r.after.acctOrEmpty r.portfolio.key).data j =
    positionIn (r.c.acctOrEmpty r.portfolio.key).data j) →
    (r.after.acctOrEmpty r.portfolio.key).data = (r.c.acctOrEmpty r.portfolio.key).data

theorem paid_le_gain (r : Call op) (l : Rec.Leg) : r.paid l ≤ r.gain l := by
  unfold Call.paid Positions.payable funds
  dsimp only
  split
  · omega
  split <;> omega

theorem flat_mm {l : Rec.Leg} {m : Rec.Market} (empty : l.rawBasis = 0) (bps : UInt64) : marginNeeded l m bps = 0 := by
  rw [← margin_same (l := l) (m := m) (slot := 0) (.inl (congrArg UInt64.toNat empty))]
  exact ite_eq_left empty

/-- From the numbers that were written to the record. -/
theorem record {r : Call op} {l : Rec.Leg} {q : Position} {v : Percolator.Core.Impl.PortfolioWalk.Written} {paidIn :
    Nat}
    {s : State} {seen : Percolator.Core.Impl.PortfolioWalk.Seen} {p : Percolator.Core.Impl.PortfolioWalk.Place}
    {free spare : UInt64} (sm : Same r l) (place : p.side = l.side ∧ p.units = l.rawBasis)
    (flat : l.side = SIDE_FLAT ↔ l.rawBasis = 0)
    (b : BookedTo (at_ r l) q paidIn (lockOf r l))
    (w : Percolator.Core.Proofs.PortfolioWritten.Writes s seen p free spare false q v) :
    (r.Done l → written l v = noPosition) ∧ (¬ r.Done l → Now r l (written l v)) := by
  obtain ⟨entryK, unpaid, wmm, wim, lock⟩ := w.trader
  have isUnpaid : q.trader.unpaid.toNat = r.gain l - r.paid l := by rw [b.unpaid, gain_eq, sm.paid]
  have gone : v.gone = true ↔ r.Done l := by
    rw [w.gone, place.1, place.2]
    simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq]
    unfold Call.Done
    have le := paid_le_gain r l
    constructor
    · rintro ⟨⟨⟨f, -⟩, none⟩, -⟩
      rw [none] at isUnpaid
      have z : (0 : UInt64).toNat = 0 := rfl
      exact ⟨f, by omega⟩
    · rintro ⟨f, all⟩
      have empty := flat.mp f
      refine ⟨⟨⟨f, empty⟩, UInt64.toNat_inj.mp (isUnpaid.trans ?_)⟩, UInt64.toNat_inj.mp (b.lock.trans ?_)⟩
      · rw [all, Nat.sub_self]
        rfl
      · unfold lockOf Call.lacks Call.kept Positions.mm
        rw [flat_mm empty, Nat.min_zero, Nat.zero_sub, Nat.zero_min]
        rfl
  constructor
  · intro done
    unfold written
    exact ite_eq_left (gone.mpr done)
  · intro some
    unfold written
    rw [ite_eq_right (mt gone.mp some)]
    exact ⟨rfl, entryK.trans b.index, (congrArg UInt64.toNat unpaid).trans isUnpaid,
      (congrArg UInt64.toNat wmm).trans (b.mm.trans sm.need),
      (congrArg UInt64.toNat wim).trans (b.im.trans sm.openNeed),
      (congrArg UInt64.toNat lock).trans b.lock⟩

/-! ### The table of a call -/

section
open Percolator.Core.Impl.PortfolioWalk (walk Seen Place Written)
variable {len : UInt64} {chk : Query (Fin 2) len.toNat Unit} {dec : State → Scalar State}
  {comp : State → Seen → Place → Scalar Written} {words : Written → LeanSVM.Writes}

theorem table_of {last : Position → Scalar Position} {closed : Position → Bool}
    (wf : (walk len chk dec comp words).WellFormed) (r : Call op)
    (ran : RanCalling ((walk len chk dec comp words).entry getClockSlot) r.c r.metas r.sg r.ix r.pid r.committed
      r.calls) (sane : Sane r.c r.pid r.dex.key) {s1 s2 : State} {settled u q : List Position}
    {after : List Rec.Leg} (h : Did comp dec words last closed r s1 s2 settled u q after)
    (each : ∀ (i : Nat) (hi : i < (legs r).length) (hu : i < u.length) (hq : i < q.length),
      (r.Closes (legs r)[i] ∧ closed u[i] = true) ∨ (¬ r.Closes (legs r)[i] ∧ closed u[i] = false ∧
        ∃ paidIn, BookedTo (at_ r (legs r)[i]) q[i] paidIn (lockOf r (legs r)[i])))
    (capital : r.h'.capital.toNat = r.spare - sum r.lacks r.mine) : Table r (legs r) after := by
  obtain ⟨list, perm, up, markets⟩ := mine_legs wf r ran sane
  have isP := (facts wf r ran).1.pfl
  have count : (legs r).length = (r.passed Rec.Market.readBytes).length := by
    unfold legs
    exact List.length_map ..
  have length : after.length = (legs r).length := h.lengths.2.2.trans count.symm
  have both (i : Nat) (hi : i < (legs r).length) (ha : i < after.length) :
      (r.Closes (legs r)[i] → after[i] = noPosition) ∧ (r.Done (legs r)[i] → after[i] = noPosition) ∧
      (¬ r.Closes (legs r)[i] → ¬ r.Done (legs r)[i] → Now r (legs r)[i] after[i]) := by
    have lt : i < (r.passed Rec.Market.readBytes).length := count ▸ hi
    have hu : i < u.length := h.lengths.1.symm ▸ lt
    have hq : i < q.length := h.lengths.2.1.symm ▸ lt
    obtain ⟨s, v, ⟨-, -, _, _, w⟩, -, now⟩ := h.each i lt hu hq ha
    have at_ : positionIn (tableOf r) (recordOf (tableOf r) (r.passed Rec.Market.readBytes)[i].key) = (legs r)[i] := by
      simp only [legs, List.getElem_map]
    have member : (legs r)[i] ∈ r.mine := perm.mem_iff.mp (List.getElem_mem hi)
    rw [placeAt_leg, at_] at w
    rw [at_] at now
    have flat := ((sane.2.1 _ isP).2.2.2 _ member).2.2.2.2.1
    rw [now]
    rcases each i hi hu hq with ⟨broke, isClosed⟩ | ⟨fine, isOpen, paidIn, b⟩
    · have gone : v.gone = true := by rw [w.gone, isClosed, Bool.true_or]
      have none : written (legs r)[i] v = noPosition := ite_eq_left gone
      exact ⟨fun _ => none, fun _ => none, fun h => absurd broke h⟩
    · rw [isOpen] at w
      obtain ⟨done, stays⟩ := record (same r sane isP member) ⟨rfl, rfl⟩ flat b w
      exact ⟨fun h => absurd h fine, done, fun _ => stays⟩
  have active (l : Rec.Leg) (member : l ∈ after) (none : l.active = 0) : l = noPosition := by
    obtain ⟨i, ha, rfl⟩ := List.mem_iff_getElem.mp member
    have hi : i < (legs r).length := length ▸ ha
    obtain ⟨b1, b2, b3⟩ := both i hi ha
    by_cases broke : r.Closes (legs r)[i]
    · exact b1 broke
    by_cases done : r.Done (legs r)[i]
    · exact b2 done
    have was := (List.mem_filter.mp (perm.mem_iff.mp (List.getElem_mem hi))).2
    rw [(b3 broke done).same] at none
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at was
    exact absurd none was
  have empty : ∀ j < 8, (positionIn (r.after.acctOrEmpty (r.key 1)).data j).active = 0 →
      positionIn (r.after.acctOrEmpty (r.key 1)).data j = noPosition := by
    intro j small none
    by_cases was : (positionIn (tableOf r) j).active = 0
    · rw [h.free j small was]
      exact (sane.2.1 _ isP).2.1 j small was
    · obtain ⟨p, -, la, -, is⟩ := h.records j small was
      exact active _ (is ▸ List.getElem_mem la) none
  have total (f : Rec.Leg → UInt64) (zero : f noPosition = 0) :
      Percolator.Core.Proofs.PortfolioTable.summed (r.after.acctOrEmpty (r.key 1)).data f =
        sum (fun l => (f l).toNat) r.mine' := by
    have drop : ∀ (js : List Nat), (∀ j ∈ js, j < 8) →
        (js.map fun j => (f (positionIn (r.after.acctOrEmpty (r.key 1)).data j)).toNat).sum =
          (((js.map (positionIn (r.after.acctOrEmpty (r.key 1)).data)).filter (·.active ≠ 0)).map
            fun l => (f l).toNat).sum := by
      intro js
      induction js with
      | nil => exact fun _ => rfl
      | cons j js ih =>
        intro small
        have ih := ih fun k m => small k (List.mem_cons_of_mem _ m)
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.filter_cons]
        by_cases none : (positionIn (r.after.acctOrEmpty (r.key 1)).data j).active = 0
        · rw [ite_eq_right (by simp [none]), empty j (small j List.mem_cons_self) none, zero]
          exact Nat.zero_add _
        · rw [ite_eq_left (by simp [none]), List.map_cons, List.sum_cons]
    exact drop (List.range 8) fun j m => List.mem_range.mp m
  obtain ⟨free, locked, mm, im, header, a, b, c⟩ := h.header
  have header : r.h' = { r.h with capital := free, totalLockedMm := locked, totalMm := mm, totalIm := im } := header
  refine ⟨perm, up, length, h.positions, fun i hi ha g => g.elim (both i hi ha).1 (both i hi ha).2.1,
    fun i hi ha => (both i hi ha).2.2, capital, by rw [header]; rfl, empty, ⟨?_, ?_, ?_⟩,
    fun j small used => ?_, h.free, h.still⟩
  · rw [header]
    exact a.trans (total _ rfl)
  · rw [header]
    exact b.trans (total _ rfl)
  · rw [header]
    exact c.trans (total _ rfl)
  · obtain ⟨p, lt, la, at_, is⟩ := h.records j small used
    refine ⟨p, count.symm ▸ lt, la, ?_, is⟩
    simp only [legs, List.getElem_map]
    exact congrArg (positionIn _) at_
end

theorem refresh_table {r : Call IxOp.refreshLeg} (h : r.Happened) : ∃ L A, Table r L A := by
  obtain ⟨ok, sane⟩ := h
  have wf := Impl.PortfolioProgram.refresh.wellFormed
  have ran := PortfolioRan.refresh_ran ok
  have isP := (facts wf r ran).1.pfl
  obtain ⟨_, _, _, u, q, after, did, computed⟩ := refresh_did wf r ran ok sane
  obtain ⟨list, perm, up, -⟩ := mine_legs wf r ran sane
  have listed : Listed r (legs r) (mine r) := ⟨perm, up, list⟩
  obtain ⟨enough, left, size, booked⟩ := refreshAll_exact computed
  have debts := listed.sums (f := debtOf) (fun l _ => debt_eq r l)
  have all : freeOf (portfolioAt r.c (r.key 1)).capital (mine r) = r.free := listed.free sane isP
  have lacks (l) (m : l ∈ r.mine) := (same r sane isP m).lacks
  refine ⟨_, _, table_of wf r ran sane did (fun i hi hu hq => .inr ?_) ?_⟩
  · have hm : i < (mine r).length := by rw [list, List.length_map]; exact hi
    have here : (mine r)[i] = at_ r (legs r)[i] := by
      simp only [list, List.getElem_map]
      rfl
    have member : (legs r)[i] ∈ r.mine := perm.mem_iff.mp (List.getElem_mem hi)
    have b := (booked i hm).2
    rw [here, (same r sane isP member).kept, (same r sane isP member).lacks, all, debts,
      listed.before lacks i hi] at b
    exact ⟨refresh_keeps rfl ⟨ok, sane⟩ member, rfl, _, b⟩
  · rw [all, debts, listed.sums lacks] at left
    exact left

theorem close_table {r : Call IxOp.liquidate} (h : r.Happened) (isC : r.isClose) : ∃ L A, Table r L A := by
  have short := (close_each h isC).1
  obtain ⟨ok, sane⟩ := h
  have wf := Impl.PortfolioProgram.closeBroken.wellFormed
  have ran := PortfolioRan.close_ran ok
  have isP := (facts wf r ran).1.pfl
  obtain ⟨_, _, _, u, q, after, did, computed, left, paid⟩ := close_did wf r ran ok sane
  obtain ⟨list, perm, up, -⟩ := mine_legs wf r ran sane
  have listed : Listed r (legs r) (mine r) := ⟨perm, up, list⟩
  obtain ⟨-, -, -, size, booked⟩ := paid_exact did.first paid
  have none : r.spare = 0 := by unfold Call.spare; omega
  refine ⟨_, _, table_of wf r ran sane did (fun i hi hu hq => ?_) ?_⟩
  · have hm : i < (mine r).length := by rw [list, List.length_map]; exact hi
    have here : (mine r)[i] = at_ r (legs r)[i] := by
      simp only [list, List.getElem_map]
      rfl
    have member : (legs r)[i] ∈ r.mine := perm.mem_iff.mp (List.getElem_mem hi)
    obtain ⟨debt, b⟩ := booked i hm
    have miss : missingOf (portfolioAt r.c (r.key 1)).capital (mine r) i hm = r.missing (legs r)[i] :=
      listed.missing sane isP i hi hm
    rw [miss] at debt b
    rw [here, (same r sane isP member).kept] at b
    have lt : i < (r.passed Rec.Market.readBytes).length := did.lengths.1 ▸ hu
    obtain ⟨_, _, ⟨-, last, -⟩, -⟩ := did.each i lt hu hq (did.lengths.2.2.symm ▸ lt)
    have goes := closes_same isC (few_contracts sane isP member) (same r sane isP member) debt b last
    cases z : closes u[i]
    · rw [not_closed last z]
      have lock : lockOf r (legs r)[i] = r.kept (legs r)[i] := by
        unfold lockOf
        rw [none, Nat.zero_sub, Nat.min_zero, Nat.add_zero]
      exact .inr ⟨fun c => absurd (z.symm.trans (goes.mpr c)) (by decide), rfl, _, lock.symm ▸ b⟩
    · exact .inl ⟨goes.mp z, rfl⟩
  · rw [none, Nat.zero_sub]
    exact congrArg UInt64.toNat (closeAll_exact computed).2.1

theorem table {r : Call op} (which : r.isRefresh ∨ r.isClose) (h : r.Happened) : ∃ L A, Table r L A := by
  rcases which with isR | isC
  · cases isR
    exact refresh_table h
  · obtain ⟨rfl, -⟩ := id isC
    exact close_table h isC

/-! ### From the records before to those after, and back -/

theorem Table.at_ {r : Call op} {L A : List Rec.Leg} (t : Table r L A) {l : Rec.Leg} (member : l ∈ r.mine) :
    ∃ (i : Nat) (hi : i < L.length) (_ : i < A.length), L[i] = l := by
  obtain ⟨i, hi, is⟩ := List.mem_iff_getElem.mp (t.perm.mem_iff.mpr member)
  exact ⟨i, hi, t.length ▸ hi, is⟩

theorem Table.forth {r : Call op} {L A : List Rec.Leg} (t : Table r L A) {l : Rec.Leg} (member : l ∈ r.mine)
    (fine : ¬ r.Closes l) (some : ¬ r.Done l) : ∃ l' ∈ r.mine', Now r l l' := by
  obtain ⟨i, hi, ha, rfl⟩ := t.at_ member
  have now := t.stays i hi ha fine some
  refine ⟨A[i], t.now.mem_iff.mpr (List.mem_filter.mpr ⟨List.getElem_mem ha, ?_⟩), now⟩
  rw [now.same]
  exact (List.mem_filter.mp member).2

theorem Table.back {r : Call op} {L A : List Rec.Leg} (t : Table r L A) {l' : Rec.Leg} (member : l' ∈ r.mine') :
    ∃ l ∈ r.mine, ¬ r.Closes l ∧ ¬ r.Done l ∧ Now r l l' := by
  obtain ⟨inA, used⟩ := List.mem_filter.mp (t.now.mem_iff.mp member)
  obtain ⟨i, ha, rfl⟩ := List.mem_iff_getElem.mp inA
  have hi : i < L.length := t.length ▸ ha
  have some : ¬ (r.Closes L[i] ∨ r.Done L[i]) := fun g => by
    rw [t.gone i hi ha g] at used
    exact absurd used (by decide)
  have ⟨a, b⟩ := not_or.mp some
  exact ⟨L[i], t.perm.mem_iff.mp (List.getElem_mem hi), a, b, t.stays i hi ha a b⟩

theorem Now.id {r : Call op} {l l' : Rec.Leg} (n : Now r l l') : l.marketId = l'.marketId ∧ l.market = l'.market ∧
    l.side = l'.side ∧ l.rawBasis = l'.rawBasis := by
  rw [n.same]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- No two positions are in the same market. -/
theorem one_market {r : Call op} (h : r.Happened) (isP : PortfolioOf r.c r.pid r.dex.key r.portfolio.key) {a b :
    Rec.Leg}
    (ha : a ∈ r.mine) (hb : b ∈ r.mine) (same : a.marketId = b.marketId) : a = b :=
  Percolator.Core.Proofs.PortfolioBooked.same_of_map (h.2.2.1 _ isP).2.2.1 a ha b hb same

theorem is_portfolio {r : Call op} (which : r.isRefresh ∨ r.isClose) (h : r.Happened) :
    PortfolioOf r.c r.pid r.dex.key r.portfolio.key := (PortfolioRan.wholePortfolio r which h).2.1

/-! ### Sentences 4, 5, 10, 12, 13 -/

theorem locksAreSeparate : LocksAreSeparate := by
  intro op r which h
  obtain ⟨L, A, t⟩ := table which h
  refine ⟨fun l' member => ?_, t.capital⟩
  obtain ⟨l, m, -, -, n⟩ := t.back member
  exact ⟨l, m, n.id.1, n.lock⟩

theorem gainsPaidOrKept : GainsPaidOrKept := by
  intro op r which h l' member
  obtain ⟨L, A, t⟩ := table which h
  obtain ⟨l, m, -, -, n⟩ := t.back member
  exact ⟨l, m, n.id.1, n.unpaid⟩

theorem positionsStay : PositionsStay := by
  intro op r which h
  obtain ⟨L, A, t⟩ := table which h
  refine ⟨fun l member fine => ⟨onlyMoneyMoves which h member fine, fun some => ?_⟩, fun l' member => ?_⟩
  · obtain ⟨l', m, n⟩ := t.forth member fine some
    exact ⟨l', m, n.same⟩
  · obtain ⟨l, m, a, b, n⟩ := t.back member
    exact ⟨l, m, n.id.1, a, b⟩

theorem spare_none {r : Call IxOp.liquidate} (h : r.Happened) (isC : r.isClose) : r.spare = 0 := by
  have := (close_each h isC).1
  unfold Call.spare
  omega

theorem closesBrokeAndSpent : ClosesBrokeAndSpent := by
  intro op r isC h
  obtain ⟨rfl, -⟩ := id isC
  obtain ⟨L, A, t⟩ := close_table h isC
  refine ⟨spare_none h isC, ?_, fun l member goes l' m' same => ?_, fun l _ broke => broke_empty broke⟩
  · rw [t.capital, spare_none h isC, Nat.zero_sub]
  · obtain ⟨x, m, fine, -, n⟩ := t.back m'
    exact fine (one_market h (is_portfolio (.inr isC) h) m member (n.id.1.trans same) ▸
      goes.imp_right fun s => ⟨isC, s⟩)

theorem healthyKeepsItsLock : HealthyKeepsItsLock := by
  intro op r isC h l member fine some
  obtain ⟨rfl, -⟩ := id isC
  obtain ⟨L, A, t⟩ := close_table h isC
  obtain ⟨l', m, n⟩ := t.forth member fine some
  refine ⟨l', m, n.id.1.symm, n.lock.trans ?_⟩
  unfold lockOf
  rw [spare_none h isC, Nat.zero_sub, Nat.min_zero]
  rfl

end Percolator.Core.Proofs.PortfolioThen
