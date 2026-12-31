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
open Percolator.Core.Proofs.PortfolioAttempt (facts markIf mem_passed)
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
  gone : ∀ (i : Nat) (hi : i < L.length) (ha : i < A.length), r.Goes L[i] ∨ r.Done L[i] → A[i] = noPosition
  stays : ∀ (i : Nat) (hi : i < L.length) (ha : i < A.length), ¬ r.Goes L[i] → ¬ r.Done L[i] → Now r L[i] A[i]
  capital : r.h'.capital.toNat = r.spare - sum r.lacks r.mine
  header : OnlySums r.h { r.h' with bankrupt := r.h.bankrupt }
  /-- The portfolio is marked bankrupt exactly if a position was closed. -/
  mark : ((∃ l ∈ r.mine, r.Goes l) → r.h'.bankrupt = 1) ∧ ((∀ l ∈ r.mine, ¬ r.Goes l) → r.h'.bankrupt = r.h.bankrupt)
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
    {free : UInt64} (sm : Same r l) (place : p.side = l.side ∧ p.units = l.rawBasis)
    (flat : l.side = SIDE_FLAT ↔ l.rawBasis = 0)
    (b : BookedTo (at_ r l) q paidIn (lockOf r l))
    (w : Percolator.Core.Proofs.PortfolioWritten.Writes s seen p free false q v) :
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
  {comp : State → Seen → Place → Scalar Written} {words : Written → LeanSVM.Writes} {cap : State → UInt64}

theorem table_of {marks : State → Bool} {last : PortfolioWritten.Last} {tally : PortfolioBooked.Tally}
    (wf : (walk len chk dec comp words cap (markIf marks)).WellFormed) (r : Call op)
    (ran : RanCalling ((walk len chk dec comp words cap (markIf marks)).entry getClockSlot) r.c r.metas r.sg r.ix r.pid
      r.committed r.calls) (sane : Sane r.c r.pid r.dex.key) {s1 : State} {state : Nat → State}
    {settled u q : List Position} {after : List Rec.Leg}
    (h : Did comp dec words cap marks last tally r s1 state settled u q after)
    (each : ∀ (i : Nat) (hi : i < (legs r).length) (hu : i < u.length) (s : State), s.d = r.c.slot →
      ∀ (q' : Position) (shut : Bool), (last s (PortfolioBooked.seenAt (tableOf r) (legs r)[i].market
          (r.c.acctOrEmpty (legs r)[i].market)) (PortfolioBooked.placeAt (tableOf r)
          (recordOf (tableOf r) (legs r)[i].market)) u[i]).eval = .ok (q', shut) →
        (shut = true ∧ r.Goes (legs r)[i]) ∨ (shut = false ∧ ¬ r.Goes (legs r)[i] ∧
          ∃ paidIn, BookedTo (at_ r (legs r)[i]) q' paidIn (lockOf r (legs r)[i])))
    (mark : ((∃ l ∈ r.mine, r.Goes l) → marks (state (r.passed Rec.Market.readBytes).length) = true) ∧
      ((∀ l ∈ r.mine, ¬ r.Goes l) → marks (state (r.passed Rec.Market.readBytes).length) = false))
    (capital : r.h'.capital.toNat = r.spare - sum r.lacks r.mine) : Table r (legs r) after := by
  obtain ⟨list, perm, up, markets⟩ := mine_legs wf r ran sane
  have isP := (facts wf r ran).1.pfl
  have old (i : Nat) (lt : i < (r.passed Rec.Market.readBytes).length) (hi : i < (legs r).length) :
      (r.passed Rec.Market.readBytes)[i].key = (legs r)[i].market ∧
        (r.passed Rec.Market.readBytes)[i].old = r.c.acctOrEmpty (legs r)[i].market := by
    have key : (r.passed Rec.Market.readBytes)[i].key = (legs r)[i].market := by
      have := congrArg (fun l => l[i]?) markets
      simpa [hi, lt] using this.symm
    obtain ⟨m, -, -, isAt⟩ := mem_passed (List.getElem_mem lt)
    refine ⟨key, ?_⟩
    rw [← key, isAt]
    rfl
  have count : (legs r).length = (r.passed Rec.Market.readBytes).length := by
    unfold legs
    exact List.length_map ..
  have length : after.length = (legs r).length := h.lengths.2.2.trans count.symm
  have both (i : Nat) (hi : i < (legs r).length) (ha : i < after.length) :
      (r.Goes (legs r)[i] → after[i] = noPosition) ∧ (r.Done (legs r)[i] → after[i] = noPosition) ∧
      (¬ r.Goes (legs r)[i] → ¬ r.Done (legs r)[i] → Now r (legs r)[i] after[i]) := by
    have lt : i < (r.passed Rec.Market.readBytes).length := count ▸ hi
    have hu : i < u.length := h.lengths.1.symm ▸ lt
    have hq : i < q.length := h.lengths.2.1.symm ▸ lt
    obtain ⟨v, ⟨-, ⟨shut, _, done, w⟩, -⟩, -, -, now⟩ := h.each i lt hu hq ha
    have at_ : positionIn (tableOf r) (recordOf (tableOf r) (r.passed Rec.Market.readBytes)[i].key) = (legs r)[i] := by
      simp only [legs, List.getElem_map]
    have member : (legs r)[i] ∈ r.mine := perm.mem_iff.mp (List.getElem_mem hi)
    have cases_ := each i hi hu (state i) (h.slots i lt) q[i] shut (by
      rw [← (old i lt hi).2, ← (old i lt hi).1]
      exact done)
    rw [placeAt_leg, at_] at w
    rw [at_] at now
    have flat := ((sane.2.1 _ isP).2.2.2 _ member).2.2.2.2.1
    rw [now]
    rcases cases_ with ⟨isShut, goes⟩ | ⟨isShut, fine, paidIn, b⟩
    · have gone : v.gone = true := by rw [w.gone, isShut, Bool.true_or]
      have none : written (legs r)[i] v = noPosition := ite_eq_left gone
      exact ⟨fun _ => none, fun _ => none, fun h => absurd goes h⟩
    · rw [isShut] at w
      obtain ⟨done_, stays⟩ := record (same r sane isP member) ⟨rfl, rfl⟩ flat b w
      exact ⟨fun h => absurd h fine, done_, fun _ => stays⟩
  have active (l : Rec.Leg) (member : l ∈ after) (none : l.active = 0) : l = noPosition := by
    obtain ⟨i, ha, rfl⟩ := List.mem_iff_getElem.mp member
    have hi : i < (legs r).length := length ▸ ha
    obtain ⟨b1, b2, b3⟩ := both i hi ha
    by_cases broke : r.Goes (legs r)[i]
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
  have header : r.h' = { r.h with
      bankrupt := if marks (state (r.passed Rec.Market.readBytes).length) then 1 else r.h.bankrupt
      capital := free, totalLockedMm := locked, totalMm := mm, totalIm := im } := header
  refine ⟨perm, up, length, h.positions, fun i hi ha g => g.elim (both i hi ha).1 (both i hi ha).2.1,
    fun i hi ha => (both i hi ha).2.2, capital, by rw [header]; rfl, ⟨fun goes => ?_, fun none => ?_⟩, empty,
    ⟨?_, ?_, ?_⟩, fun j small used => ?_, h.free, h.still⟩
  · rw [header]
    exact ite_eq_left (mark.1 goes)
  · rw [header]
    exact ite_eq_right (by rw [mark.2 none]; decide)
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

theorem refresh_goes {r : Call IxOp.refreshLeg} (l : Rec.Leg) : ¬ r.Goes l := by
  rintro (⟨⟨e, -⟩, -⟩ | ⟨⟨e, -⟩, -⟩) <;> exact absurd e (by decide)

theorem refresh_table {r : Call IxOp.refreshLeg} (h : r.Happened) : ∃ L A, Table r L A := by
  obtain ⟨ok, sane⟩ := h
  have wf := Impl.PortfolioProgram.refresh.wellFormed
  have ran := PortfolioRan.refresh_ran ok
  have isP := (facts (cap := (·.c)) (mk := fun _ next => next) wf r ran).1.pfl
  obtain ⟨_, _, _, u, q, after, did, unchanged, computed⟩ := refresh_did wf r ran ok sane
  obtain ⟨list, perm, up, -⟩ := mine_legs (cap := (·.c)) (mk := fun _ next => next) wf r ran sane
  have listed : Listed r (legs r) (mine r) := ⟨perm, up, list⟩
  obtain ⟨enough, left, size, booked⟩ := refreshAll_exact computed
  have debts := listed.sums (f := debtOf) (fun l _ => debt_eq r l)
  have all : freeOf (portfolioAt r.c (r.key 1)).capital (mine r) = r.free := listed.free sane isP
  have lacks (l) (m : l ∈ r.mine) := (same r sane isP m).lacks
  have wf' : (Impl.PortfolioWalk.walk 1 (do check ((← ixLen) == 1) Err.invalidInstructionData)
      (fun s => do
        Scalar.require (s.b ≤ s.a ∧ s.b ≠ Impl.Settle.most) PErr.insufficientMargin
        return { s with c := excess s.a s.b }) Impl.PortfolioWalk.pay (fun w => Impl.PortfolioWalk.poolWords w .nil)
            (·.c)
      (markIf fun _ => false)).WellFormed := by
    rw [← no_mark]
    exact wf
  have ran' := ran
  unfold Impl.PortfolioWalk.refresh at ran'
  rw [no_mark] at ran'
  refine ⟨_, _, table_of (marks := fun _ => false) wf' r ran' sane did (fun i hi hu s _ q' shut done => .inr ?_)
    ⟨fun goes => ?_, fun _ => rfl⟩ ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj done)
    have hm : i < (mine r).length := by rw [list, List.length_map]; exact hi
    have here : (mine r)[i] = at_ r (legs r)[i] := by
      simp only [list, List.getElem_map]
      rfl
    have member : (legs r)[i] ∈ r.mine := perm.mem_iff.mp (List.getElem_mem hi)
    have b := (booked i hm).2
    simp only [unchanged] at b
    rw [here, (same r sane isP member).kept, (same r sane isP member).lacks, all, debts,
      listed.before lacks i hi] at b
    exact ⟨rfl, refresh_goes _, _, b⟩
  · obtain ⟨l, -, goes⟩ := goes
    exact absurd goes (refresh_goes l)
  · rw [all, debts, listed.sums lacks] at left
    exact left

theorem close_table {r : Call IxOp.liquidate} (h : r.Happened) (isC : r.isClose) : ∃ L A, Table r L A := by
  have happened := h
  have short := (close_each h isC).1
  obtain ⟨ok, sane⟩ := h
  have wf := Impl.PortfolioProgram.closeBroken.wellFormed
  have ran := PortfolioRan.close_ran ok
  have isP := (facts (cap := fun _ => 0) (mk := markIf (·.c != 0)) wf r ran).1.pfl
  obtain ⟨s1, state, settled, u, q, after, did, start, ⟨left, paid⟩, noCapital⟩ := close_did wf r ran ok sane
  obtain ⟨list, perm, up, markets⟩ := mine_legs (cap := fun _ => 0) (mk := markIf (·.c != 0)) wf r ran sane
  have listed : Listed r (legs r) (mine r) := ⟨perm, up, list⟩
  obtain ⟨-, -, -, size, booked⟩ := paid_exact did.first paid
  have none : r.spare = 0 := by unfold Call.spare; omega
  have count : (legs r).length = (r.passed Rec.Market.readBytes).length := by
    unfold legs
    exact List.length_map ..
  -- what Op 12 does with each position
  have decide_ (i : Nat) (hi : i < (legs r).length) (hu : i < u.length) (s : State) (slot : s.d = r.c.slot)
      (q' : Position) (shut : Bool) (done : (PortfolioWritten.lastClose s (PortfolioBooked.seenAt (tableOf r)
        (legs r)[i].market (r.c.acctOrEmpty (legs r)[i].market)) (PortfolioBooked.placeAt (tableOf r)
        (recordOf (tableOf r) (legs r)[i].market)) u[i]).eval = .ok (q', shut)) :
      (shut = true ∧ r.Goes (legs r)[i]) ∨ (shut = false ∧ ¬ r.Goes (legs r)[i] ∧
        ∃ paidIn, BookedTo (at_ r (legs r)[i]) q' paidIn (lockOf r (legs r)[i])) := by
    have hm : i < (mine r).length := by rw [list, List.length_map]; exact hi
    have here : (mine r)[i] = at_ r (legs r)[i] := by
      simp only [list, List.getElem_map]
      rfl
    have member : (legs r)[i] ∈ r.mine := perm.mem_iff.mp (List.getElem_mem hi)
    obtain ⟨debt, b⟩ := booked i hm
    have miss : missingOf (portfolioAt r.c (r.key 1)).capital (mine r) i hm = r.missing (legs r)[i] :=
      listed.missing sane isP i hi hm
    rw [miss] at debt b
    rw [here, loss_eq, (same r sane isP member).kept] at b
    have slots : PortfolioWritten.lastClose s = PortfolioWritten.lastClose ⟨0, 0, 0, r.c.slot⟩ := by
      funext m l q
      unfold PortfolioWritten.lastClose
      rw [slot]
    rw [slots] at done
    have isM : r.m (legs r)[i] = Rec.Market.readBytes (r.c.acctOrEmpty (legs r)[i].market).data := rfl
    have side : (PortfolioBooked.placeAt (tableOf r) (recordOf (tableOf r) (legs r)[i].market)).side =
        (legs r)[i].side := by
      have lt : i < (r.passed Rec.Market.readBytes).length := count ▸ hi
      have key : (r.passed Rec.Market.readBytes)[i].key = (legs r)[i].market := by
        have := congrArg (fun l => l[i]?) markets
        simpa [hi, lt] using this.symm
      rw [← key, placeAt_leg]
      simp only [legs, List.getElem_map]
    rcases goes_iff happened member isP isC isM side debt b done with ⟨rfl, goes, -, -⟩ | ⟨rfl, stays, rfl⟩
    · exact .inl ⟨rfl, goes⟩
    · have lock : lockOf r (legs r)[i] = r.kept (legs r)[i] := by
        unfold lockOf
        rw [none, Nat.zero_sub, Nat.min_zero, Nat.add_zero]
      exact .inr ⟨rfl, stays, _, lock.symm ▸ b⟩
  -- the count of what was closed
  have n8 : (r.passed Rec.Market.readBytes).length ≤ 8 := by
    rw [← count, perm.length_eq]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have counted : ∀ p ≤ (r.passed Rec.Market.readBytes).length, (state p).c.toNat ≤ p ∧
      ((state p).c.toNat = 0 ↔ ∀ i < p, ∀ (hi : i < (legs r).length), ¬ r.Goes (legs r)[i]) := by
    intro p
    induction p with
    | zero =>
      intro _
      rw [start]
      exact ⟨Nat.le_refl _, fun _ i lt => absurd lt (Nat.not_lt_zero _), fun _ => rfl⟩
    | succ p ih =>
      intro lt
      obtain ⟨few, zero⟩ := ih (by omega)
      have inside : p < (r.passed Rec.Market.readBytes).length := by omega
      have hi : p < (legs r).length := count ▸ inside
      have hu : p < u.length := did.lengths.1.symm ▸ inside
      have hq : p < q.length := did.lengths.2.1.symm ▸ inside
      obtain ⟨v, ⟨-, ⟨shut, _, done, -⟩, tallied⟩, next, -⟩ :=
        did.each p inside hu hq (did.lengths.2.2.symm ▸ inside)
      have is : v.spare = if shut then (state p).c + 1 else (state p).c := tallied _ _ done
      have key : (r.passed Rec.Market.readBytes)[p].key = (legs r)[p].market := by
        have := congrArg (fun l => l[p]?) markets
        simpa [hi, inside] using this.symm
      have what := decide_ p hi hu (state p) (did.slots p inside) q[p] shut (by
        have old : (r.passed Rec.Market.readBytes)[p].old = r.c.acctOrEmpty (legs r)[p].market := by
          obtain ⟨m, -, -, isAt⟩ := PortfolioAttempt.mem_passed (List.getElem_mem inside)
          rw [← key, isAt]
          rfl
        rw [← old, ← key]
        exact done)
      have now : (state (p + 1)).c = v.spare := by rw [next]
      rw [now, is]
      rcases what with ⟨rfl, goes⟩ | ⟨rfl, stays, -⟩
      · have up : ((state p).c + 1).toNat = (state p).c.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
          omega
        rw [ite_eq_left rfl, up]
        exact ⟨by omega, fun h => absurd h (Nat.succ_ne_zero _), fun none => absurd goes (none p (by omega) hi)⟩
      · rw [ite_eq_right Bool.false_ne_true]
        refine ⟨by omega, fun h i lt' hi' => ?_, fun none => zero.mpr fun i lt' => none i (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with older | rfl
        · exact zero.mp h i older hi'
        · exact stays
  obtain ⟨-, zero⟩ := counted _ (Nat.le_refl _)
  have marked : ((∃ l ∈ r.mine, r.Goes l) → ((state (r.passed Rec.Market.readBytes).length).c != 0) = true) ∧
      ((∀ l ∈ r.mine, ¬ r.Goes l) → ((state (r.passed Rec.Market.readBytes).length).c != 0) = false) := by
    constructor
    · rintro ⟨l, member, goes⟩
      obtain ⟨i, hi, is⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mpr member)
      refine bne_iff_ne.mpr fun z => ?_
      exact zero.mp (by rw [z]; rfl) i (count ▸ hi) hi (is ▸ goes)
    · intro stay
      have z : (state (r.passed Rec.Market.readBytes).length).c = 0 :=
        UInt64.toNat_inj.mp (zero.mpr fun i _ hi => stay _ (perm.mem_iff.mp (List.getElem_mem hi)))
      rw [z]
      rfl
  refine ⟨_, _, table_of wf r ran sane did decide_ marked ?_⟩
  rw [none, Nat.zero_sub]
  exact congrArg UInt64.toNat noCapital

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
    (fine : ¬ r.Goes l) (some : ¬ r.Done l) : ∃ l' ∈ r.mine', Now r l l' := by
  obtain ⟨i, hi, ha, rfl⟩ := t.at_ member
  have now := t.stays i hi ha fine some
  refine ⟨A[i], t.now.mem_iff.mpr (List.mem_filter.mpr ⟨List.getElem_mem ha, ?_⟩), now⟩
  rw [now.same]
  exact (List.mem_filter.mp member).2

theorem Table.back {r : Call op} {L A : List Rec.Leg} (t : Table r L A) {l' : Rec.Leg} (member : l' ∈ r.mine') :
    ∃ l ∈ r.mine, ¬ r.Goes l ∧ ¬ r.Done l ∧ Now r l l' := by
  obtain ⟨inA, used⟩ := List.mem_filter.mp (t.now.mem_iff.mp member)
  obtain ⟨i, ha, rfl⟩ := List.mem_iff_getElem.mp inA
  have hi : i < L.length := t.length ▸ ha
  have some : ¬ (r.Goes L[i] ∨ r.Done L[i]) := fun g => by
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

/-- A position that does not go is not broke: Op 12 closes the broke ones, and a refresh refuses them. -/
theorem not_broke_of_stays {r : Call op} (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg}
    (member : l ∈ r.mine) (stays : ¬ r.Goes l) : ¬ r.Broke l := fun broke => by
  rcases which with isR | isC
  · cases isR
    exact brokeIsRefused r rfl h _ member broke
  · exact stays (.inl ⟨isC, broke⟩)

theorem goes_not {r : Call op} {l : Rec.Leg} (fine : ¬ r.Broke l) (kept : ¬ r.Spent l) : ¬ r.Goes l := by
  rintro (⟨-, broke⟩ | spent)
  · exact fine broke
  · exact kept spent

theorem positionsStay : PositionsStay := by
  intro op r which h
  obtain ⟨L, A, t⟩ := table which h
  refine ⟨fun l member fine kept => ⟨onlyMoneyMoves which h member (goes_not fine kept), fun some => ?_⟩,
    fun l' member => ?_⟩
  · obtain ⟨l', m, n⟩ := t.forth member (goes_not fine kept) some
    exact ⟨l', m, n.same⟩
  · obtain ⟨l, m, a, b, n⟩ := t.back member
    exact ⟨l, m, n.id.1, not_broke_of_stays which h m a, b, fun spent => a (.inr spent)⟩

theorem spare_none {r : Call IxOp.liquidate} (h : r.Happened) (isC : r.isClose) : r.spare = 0 := by
  have := (close_each h isC).1
  unfold Call.spare
  omega

theorem broke_empty {r : Call op} {l : Rec.Leg} (broke : r.Broke l) : r.gain l = 0 ∧ r.left l = 0 := by
  unfold Call.Broke Call.missing Call.debt at broke
  unfold Call.gain Call.left Call.loss at *
  omega

theorem closesExactlyWhatGoes : ClosesExactlyWhatGoes := by
  intro op r isC h
  obtain ⟨rfl, -⟩ := id isC
  obtain ⟨L, A, t⟩ := close_table h isC
  refine ⟨(close_each h isC).1, ?_, fun l member some => ⟨fun goes l' m' same => ?_, fun gone => ?_⟩,
    fun l _ broke => broke_empty broke⟩
  · rw [t.capital, spare_none h isC, Nat.zero_sub]
  · obtain ⟨x, m, stays, -, n⟩ := t.back m'
    exact stays (one_market h (is_portfolio (.inr isC) h) m member (n.id.1.trans same) ▸ goes)
  · refine Classical.byContradiction fun stays => ?_
    obtain ⟨l', m, n⟩ := t.forth member stays some
    exact gone l' m n.id.1.symm

theorem healthyKeepsItsLock : HealthyKeepsItsLock := by
  intro op r isC h l member fine some kept
  obtain ⟨rfl, -⟩ := id isC
  obtain ⟨L, A, t⟩ := close_table h isC
  obtain ⟨l', m, n⟩ := t.forth member (goes_not fine kept) some
  refine ⟨l', m, n.id.1.symm, n.lock.trans ?_⟩
  unfold lockOf
  rw [spare_none h isC, Nat.zero_sub, Nat.min_zero]
  rfl

end Percolator.Core.Proofs.PortfolioThen
