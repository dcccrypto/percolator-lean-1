import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Portfolio

/-!
# `LentCrossMarginBufferComesBack` (4b of the headline page) over the rows of the table

Until a market is resolved, `pool - lent - owed`, plus the ROUNDING WON `w`, is at least what the open positions have
not booked, not rounded (`Headline.unrounded`), summed. Each operation owes that it keeps this for the same `w`
(`Balanced`); a price update keeps it for `w` plus what the positions won in it. With every position settled the sum
is 0, so what is lent is at most `w`: lending only happens from an empty pool.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- The positions of a portfolio on a side in market `k`. -/
def held (c : Chain) (p k : Pubkey) : List Rec.Leg := (sided c p).filter (·.market = k)

/-- What a position has not booked, not rounded. -/
def open_ (m : Rec.Market) (l : Rec.Leg) : Rat :=
  (l.qty.toNat * Audit.FACTOR_ONE : Rat) / l.factor.toNat *
    (((index m l.side).toNat : Int) - l.entryK.toNat : Int) / (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS)

attribute [irreducible] open_

def due (c : Chain) (p k : Pubkey) : Rat := ((held c p k).map (open_ (marketAt c k))).sum

def dues (c : Chain) (ps : List Pubkey) (k : Pubkey) : Rat := (ps.map fun p => due c p k).sum

/-- The market's money that no winner is owed and nobody has lent. Below 0 while money is lent. -/
def room (m : Rec.Market) : Rat :=
  (((m.realizedPool.toNat : Int) - m.crossMarginLent.toNat - m.totalPosPnl.toNat : Int) : Rat)

/-- The invariant of one market. `ps` holds every portfolio that has something unbooked there. -/
def Balanced (c : Chain) (pid dex k : Pubkey) (w : Rat) : Prop :=
  ∃ ps : List Pubkey, ps.Nodup ∧ (∀ p ∈ ps, PortfolioOf c pid dex p) ∧
    (∀ p, PortfolioOf c pid dex p → due c p k ≠ 0 → p ∈ ps) ∧ dues c ps k ≤ room (marketAt c k) + w

/-- What is kept: a market is balanced until it is resolved. -/
def Owes (c : Chain) (pid dex k : Pubkey) (w : Rat) : Prop :=
  MarketOf c pid dex k → (marketAt c k).status ≠ STATUS_RESOLVED → Balanced c pid dex k w

theorem Owes.active {c : Chain} {pid dex k : Pubkey} {w : Rat} (owes : Owes c pid dex k w)
    (is : MarketOf c pid dex k) (active : (marketAt c k).status = STATUS_ACTIVE) : Balanced c pid dex k w :=
  owes is (by rw [active]; decide)

theorem Owes.more {c : Chain} {pid dex k : Pubkey} {w v : Rat} (owes : Owes c pid dex k w) (le : w ≤ v) :
    Owes c pid dex k v := fun is live =>
  have ⟨ps, once, all, complete, short⟩ := owes is live
  ⟨ps, once, all, complete, Rat.le_trans short (Rat.add_le_add_left.mpr le)⟩

/-! ## Booking rounds for the market -/

private theorem moved_le (l : Rec.Leg) (i : UInt64) (some : 0 < l.factor.toNat) :
    moved l i * (l.factor.toNat : Int) ≤ ((i.toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) := by
  have one : (Audit.FACTOR_ONE : Nat) = 1000000000000000000 := by decide +kernel
  unfold moved
  have pos : (0 : Int) < l.factor.toNat := by omega
  have down := Int.ediv_mul_le (((i.toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat)) (Int.ne_of_gt pos)
  have low : -(2 ^ 128 : Int) ≤
      ((i.toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) / (l.factor.toNat : Int) := by
    refine (Int.le_ediv_iff_mul_le pos).mpr ?_
    have := l.entryK.toNat_lt
    rw [one]
    omega
  dsimp only
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_right ?_ (Int.le_of_lt pos)) down
  split
  · exact low
  · exact Int.min_le_left _ _

/-- What a booking computes for a position is at most what the position has not booked. -/
theorem booked_due (m : Rec.Market) (l : Rec.Leg) :
    (((l.qty.toNat : Int) * moved l (index m l.side) / (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS) : Int) : Rat) ≤
      open_ m l := by
  have positive : (0 : Int) < (POS_SCALE.toNat : Int) * K_SCALE.toNat * (Audit.PARTS : Nat) := by decide +kernel
  have down := Int.ediv_mul_le ((l.qty.toNat : Int) * moved l (index m l.side)) (Int.ne_of_gt positive)
  generalize shown : (l.qty.toNat : Int) * moved l (index m l.side) /
    ((POS_SCALE.toNat : Int) * K_SCALE.toNat * (Audit.PARTS : Nat)) = x at down ⊢
  have scale : (0 : Rat) < (POS_SCALE.toNat : Rat) * (K_SCALE.toNat : Rat) * (Audit.PARTS : Rat) := by
    have := Rat.intCast_lt_intCast.mpr positive
    simpa only [Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_zero] using this
  unfold open_
  by_cases none : l.factor.toNat = 0
  · have still : moved l (index m l.side) = 0 := by
      unfold moved
      rw [none]
      simp
      decide
    rw [still, Int.mul_zero, Int.zero_ediv] at shown
    subst shown
    simp [none, Rat.div_def, Rat.zero_mul]
  have some : 0 < l.factor.toNat := Nat.pos_of_ne_zero none
  have booked : x * ((POS_SCALE.toNat : Int) * K_SCALE.toNat * (Audit.PARTS : Nat)) * l.factor.toNat ≤
      (l.qty.toNat : Int) * (((index m l.side).toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) := by
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_right down (Int.natCast_nonneg _)) ?_
    rw [Int.mul_assoc, Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left (moved_le l _ some) (Int.natCast_nonneg _)
  have cast := Rat.intCast_le_intCast.mpr booked
  simp only [Rat.intCast_mul, Rat.intCast_natCast] at cast
  have factor : (0 : Rat) < (l.factor.toNat : Rat) := Rat.natCast_pos.mpr some
  refine Rat.le_of_mul_le_mul_right (c := (l.factor.toNat : Rat) *
    ((POS_SCALE.toNat : Rat) * (K_SCALE.toNat : Rat) * (Audit.PARTS : Rat))) ?_ (Rat.mul_pos factor scale)
  generalize (((index m l.side).toNat : Int) - l.entryK.toNat) = step at cast ⊢
  grind

/-- So the result that is booked for a position is at most that, if its loss fits. -/
theorem result_due (m : Rec.Market) (owed : Nat) (l : Rec.Leg) (open_side : l.side ≠ SIDE_FLAT)
    (fit : -(Impl.Settle.most.toNat : Int) ≤ (l.qty.toNat : Int) * moved l (index m l.side) /
      (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS)) : (Audit.PortfolioText.resultOf m owed l : Rat) ≤ open_ m l := by
  refine Rat.le_trans (Rat.intCast_le_intCast.mpr ?_) (booked_due m l)
  unfold Audit.PortfolioText.resultOf
  rw [ite_eq_right open_side]
  exact Int.max_le.mpr ⟨fit, Int.min_le_left _ _⟩

/-! ## The sum does not depend on the list -/

private theorem sum_nonzero (f : Pubkey → Rat) : ∀ ps : List Pubkey,
    (ps.map f).sum = ((ps.filter (f · ≠ 0)).map f).sum
  | [] => rfl
  | p :: ps => by
    rw [List.map_cons, List.sum_cons, sum_nonzero f ps]
    by_cases zero : f p = 0
    · rw [List.filter_cons_of_neg (by simpa using zero), zero, Rat.zero_add]
    · rw [List.filter_cons_of_pos (by simpa using zero), List.map_cons, List.sum_cons]

private theorem perm_sum {l l' : List Rat} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap _ _ _ => simp only [List.sum_cons]; grind
  | trans _ _ first second => exact first.trans second

/-- Two lists that name the same portfolios with something unbooked have the same sum. -/
theorem sums_agree {f : Pubkey → Rat} {ps qs : List Pubkey} (p : ps.Nodup) (q : qs.Nodup)
    (there : ∀ a ∈ ps, f a ≠ 0 → a ∈ qs) (back : ∀ a ∈ qs, f a ≠ 0 → a ∈ ps) :
    (ps.map f).sum = (qs.map f).sum := by
  rw [sum_nonzero f ps, sum_nonzero f qs]
  refine perm_sum (((List.perm_ext_iff_of_nodup (p.sublist List.filter_sublist)
    (q.sublist List.filter_sublist)).mpr fun a => ?_).map f)
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨there a h.1 h.2, h.2⟩, fun h => ⟨back a h.1 h.2, h.2⟩⟩

theorem sum_zero {α : Type} (f : α → Rat) : ∀ l : List α, (∀ a ∈ l, f a = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | a :: l, zero => by
    rw [List.map_cons, List.sum_cons, zero a List.mem_cons_self,
      sum_zero f l fun b m => zero b (List.mem_cons_of_mem _ m), Rat.add_zero]

private theorem sum_append (f : Pubkey → Rat) (r : List Pubkey) : ∀ l : List Pubkey,
    ((l ++ r).map f).sum = (l.map f).sum + (r.map f).sum
  | [] => (Rat.zero_add _).symm
  | a :: l => by
    rw [List.cons_append, List.map_cons, List.sum_cons, sum_append f r l, List.map_cons, List.sum_cons,
      Rat.add_assoc]

/-! ## The two ways a call keeps the balance -/

/-- Nothing unbooked changes, and the market keeps at least its room. -/
theorem Balanced.frame {c c' : Chain} {pid dex k : Pubkey} {w : Rat} (bal : Balanced c pid dex k w)
    (money : room (marketAt c k) ≤ room (marketAt c' k))
    (there : ∀ p, PortfolioOf c pid dex p → due c p k ≠ 0 → PortfolioOf c' pid dex p ∧ due c' p k = due c p k)
    (back : ∀ p, PortfolioOf c' pid dex p → due c' p k ≠ 0 → PortfolioOf c pid dex p ∧ due c' p k = due c p k) :
    Balanced c' pid dex k w := by
  obtain ⟨ps, nodup, all, complete, le⟩ := bal
  refine ⟨ps.filter (PortfolioOf c' pid dex ·), nodup.sublist List.filter_sublist,
    fun p m => of_decide_eq_true (List.mem_filter.mp m).2, fun p is some => ?_, ?_⟩
  · obtain ⟨was, same⟩ := back p is some
    exact List.mem_filter.mpr ⟨complete p was (same ▸ some), decide_eq_true is⟩
  have more : room (marketAt c k) + w ≤ room (marketAt c' k) + w := by grind
  suffices same : dues c' (ps.filter (PortfolioOf c' pid dex ·)) k = dues c ps k by
    rw [same]
    exact Rat.le_trans le more
  unfold dues
  have filtered : ((ps.filter (PortfolioOf c' pid dex ·)).map fun p => due c' p k) =
      (ps.filter (PortfolioOf c' pid dex ·)).map fun p => due c p k := by
    refine List.map_congr_left fun p m => ?_
    have is : PortfolioOf c' pid dex p := of_decide_eq_true (List.mem_filter.mp m).2
    have was := all p (List.mem_filter.mp m).1
    by_cases now : due c' p k = 0
    · by_cases old : due c p k = 0
      · rw [now, old]
      · exact (there p was old).2
    · exact (back p is now).2
  rw [filtered]
  refine (sums_agree nodup (nodup.sublist List.filter_sublist) (fun p m some => ?_)
    (fun p m _ => (List.mem_filter.mp m).1)).symm
  exact List.mem_filter.mpr ⟨m, decide_eq_true (there p (all p m) some).1⟩

/-- Some portfolios book all they had: the market's room falls by no more than that, and by what `v` has more. -/
theorem Balanced.left {c c' : Chain} {pid dex k : Pubkey} {w v : Rat} (bal : Balanced c pid dex k w)
    (bs : List Pubkey)
    (bs_nodup : bs.Nodup) (was : ∀ p ∈ bs, PortfolioOf c pid dex p) (is : ∀ p ∈ bs, PortfolioOf c' pid dex p)
    (gone : ∀ p ∈ bs, due c' p k = 0) (money : room (marketAt c k) + w - dues c bs k ≤ room (marketAt c' k) + v)
    (others : ∀ p, p ∉ bs → (PortfolioOf c pid dex p ↔ PortfolioOf c' pid dex p) ∧
      (PortfolioOf c pid dex p → due c' p k = due c p k)) : Balanced c' pid dex k v := by
  obtain ⟨ps, nodup, all, complete, le⟩ := bal
  have rest : ∀ p ∈ ps.filter (· ∉ bs), p ∉ bs ∧ p ∈ ps := fun p m =>
    ⟨of_decide_eq_true (List.mem_filter.mp m).2, (List.mem_filter.mp m).1⟩
  have qs_nodup : (bs ++ ps.filter (· ∉ bs)).Nodup :=
    List.nodup_append.mpr ⟨bs_nodup, nodup.sublist List.filter_sublist, fun a m b n e => (rest b n).1 (e ▸ m)⟩
  have same : dues c ps k = dues c (bs ++ ps.filter (· ∉ bs)) k := by
    refine sums_agree nodup qs_nodup (fun p m _ => ?_) (fun p m some => ?_)
    · by_cases one : p ∈ bs
      · exact List.mem_append_left _ one
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨m, decide_eq_true one⟩)
    · rcases List.mem_append.mp m with one | m
      · exact complete p (was p one) some
      · exact (rest p m).2
  have split_ : ∀ (x : Chain) (l r : List Pubkey), dues x (l ++ r) k = dues x l k + dues x r k := fun x l r =>
    sum_append _ r l
  have zero : dues c' bs k = 0 := sum_zero _ _ gone
  have after : dues c' (ps.filter (· ∉ bs)) k = dues c (ps.filter (· ∉ bs)) k := by
    unfold dues
    exact congrArg List.sum
      (List.map_congr_left fun p m => (others p (rest p m).1).2 (all p (rest p m).2))
  refine ⟨bs ++ ps.filter (· ∉ bs), qs_nodup, fun p m => ?_, fun p isP some => ?_, ?_⟩
  · rcases List.mem_append.mp m with one | m
    · exact is p one
    · exact (others p (rest p m).1).1.mp (all p (rest p m).2)
  · by_cases one : p ∈ bs
    · exact List.mem_append_left _ one
    · obtain ⟨iff, eq⟩ := others p one
      have before := iff.mpr isP
      exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨complete p before (eq before ▸ some), decide_eq_true one⟩)
  · rw [split_, zero, after]
    rw [split_] at same
    grind

theorem Balanced.booked {c c' : Chain} {pid dex k : Pubkey} {w : Rat} (bal : Balanced c pid dex k w)
    (bs : List Pubkey)
    (bs_nodup : bs.Nodup) (was : ∀ p ∈ bs, PortfolioOf c pid dex p) (is : ∀ p ∈ bs, PortfolioOf c' pid dex p)
    (gone : ∀ p ∈ bs, due c' p k = 0) (money : room (marketAt c k) - dues c bs k ≤ room (marketAt c' k))
    (others : ∀ p, p ∉ bs → (PortfolioOf c pid dex p ↔ PortfolioOf c' pid dex p) ∧
      (PortfolioOf c pid dex p → due c' p k = due c p k)) : Balanced c' pid dex k w :=
  bal.left bs bs_nodup was is gone (by grind) others

/-- A market in which nobody has anything unbooked and whose money is not short. -/
theorem Balanced.fresh {c : Chain} {pid dex k : Pubkey} {w : Rat} (none : ∀ p, PortfolioOf c pid dex p → due c p k = 0)
    (money : 0 ≤ room (marketAt c k) + w) : Balanced c pid dex k w :=
  ⟨[], List.nodup_nil, fun _ m => absurd m List.not_mem_nil, fun p is some => absurd (none p is) some, money⟩

/-- No position in market `k`, nothing to book there. -/
theorem due_none {c : Chain} {p k : Pubkey} (none : ∀ l ∈ positions c p, l.market ≠ k) : due c p k = 0 := by
  have empty : held c p k = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun x member => ?_
    obtain ⟨side, at_⟩ := List.mem_filter.mp member
    exact none x (List.mem_filter.mp side).1 (of_decide_eq_true at_)
  unfold due
  rw [empty]
  rfl

/-- A portfolio whose positions in market `k` are all settled has nothing left to book there. -/
theorem due_settled {c : Chain} {p k : Pubkey}
    (settled : ∀ l ∈ sided c p, l.market = k → l.entryK = index (marketAt c k) l.side) : due c p k = 0 := by
  refine sum_zero _ _ fun l inside => ?_
  obtain ⟨side, at_⟩ := List.mem_filter.mp inside
  have now := settled l side (of_decide_eq_true at_)
  unfold open_
  rw [now, Int.sub_self]
  grind

/-- When nothing is left to book, what is lent is at most the ROUNDING WON. -/
theorem Balanced.covers {c : Chain} {pid dex k : Pubkey} {w : Rat} (bal : Balanced c pid dex k w)
    (none : ∀ p, PortfolioOf c pid dex p → due c p k = 0)
    (nothing : (marketAt c k).realizedPool = 0 ∨ (marketAt c k).crossMarginLent = 0) :
    ((marketAt c k).crossMarginLent.toNat : Rat) ≤ max w 0 := by
  obtain ⟨ps, -, all, -, le⟩ := bal
  have zero : dues c ps k = 0 := sum_zero _ _ fun p m => none p (all p m)
  rw [zero] at le
  rcases nothing with empty | done
  · refine Rat.le_trans ?_ (show w ≤ max w 0 by grind)
    have owed : (0 : Rat) ≤ ((marketAt c k).totalPosPnl.toNat : Rat) := Rat.natCast_nonneg
    unfold room at le
    rw [empty, UInt64.toNat_zero, Rat.intCast_sub, Rat.intCast_sub] at le
    simp only [Rat.intCast_natCast] at le
    grind
  · rw [done, UInt64.toNat_zero]
    exact show (0 : Rat) ≤ max w 0 by grind

/-! ## What `NothingWonWithoutABankruptcy` rests on -/

/-- In a market that was never cut every contract has a holder, and every position is written at factor one, in whole
contracts. -/
def Held (c : Chain) (pid dex k : Pubkey) : Prop := MarketOf c pid dex k →
  (∀ p, PortfolioOf c pid dex p → ∀ l ∈ sided c p, l.market = k →
      l.factor.toNat = Audit.FACTOR_ONE ∧ Audit.PARTS ∣ l.qty.toNat) ∧
  ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf c pid dex p) →
    (∀ p, PortfolioOf c pid dex p → held c p k ≠ [] → p ∈ ps) →
    withoutHolder c ps k SIDE_LONG = 0 ∧ withoutHolder c ps k SIDE_SHORT = 0

/-- Some finite list has every portfolio with an open position in the market. A history has one. -/
def Listed (c : Chain) (pid dex k : Pubkey) : Prop := ∃ ps : List Pubkey, ps.Nodup ∧ (∀ p ∈ ps, PortfolioOf c pid dex p) ∧
  ∀ p, PortfolioOf c pid dex p → held c p k ≠ [] → p ∈ ps

/-- One for each `IxOp`: it keeps that, unless it cuts a side. -/
def HeldOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → (∀ x, Sane c dep.progId x) → (∀ x, Sane c' dep.progId x) →
  byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' → Listed c dep.progId dex k →
  (MarketOf c dep.progId dex k → Uncut (marketAt c k)) →
  (MarketOf c' dep.progId dex k → Uncut (marketAt c' k)) → Held c dep.progId dex k → Held c' dep.progId dex k

/-! ## Along a history -/

/-- What every entry, every removal of empty accounts and the passing of time keep, holds at the end of a history. -/
theorem counted_keeps {dep : Deployment} {dex k : Pubkey} {ps : List Pubkey} {P : Chain → Rat → Bool → Prop}
    (entry : ∀ c e c' w cut, LossesFit c dep.progId dex k → EntryStep dep c e c' →
      (∀ p, PortfolioOf c dep.progId dex p → (∃ l ∈ positions c p, l.market = k) → p ∈ ps) → P c w cut →
      P c' (if MarketOf c' dep.progId dex k then w + (if UpdatesPrice k e then
          (ps.map (unrounded c' dep.progId dex k)).sum - (ps.map (unrounded c dep.progId dex k)).sum else 0) else 0)
        (if MarketOf c' dep.progId dex k then cut || !decide (Uncut (marketAt c' k)) else false))
    (reap : ∀ c w cut, P c w cut → P (reapZeroLamportAccounts c) w cut)
    (time : ∀ c c' w cut, c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → P c w cut → P c' w cut)
    {c c'' es w w'' cut cut''} (way : CountedHistory dep dex k ps c w cut es c'' w'' cut'') (start : P c w cut) :
    P c'' w'' cut'' := by
  induction way with
  | nil => exact start
  | entry fits step all _ ih => exact ih (entry _ _ _ _ _ fits step all start)
  | reap _ ih => exact ih (reap _ _ _ start)
  | time slot accts _ ih => exact ih (time _ _ _ _ slot accts start)

end Percolator.Core.Proofs.Lent
