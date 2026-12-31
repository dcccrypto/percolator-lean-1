import Percolator.Core.Proofs.RowTables
import Percolator.BufferPools.Proofs.ShareCrossMarginBuffer
import Percolator.BufferPools.Proofs.ShareLoan

/-!
# How far the cash behind a share can fall

Sentence 7 of the page `ShareValue`. One instruction of Core lowers the cash only by lending, and then what is lent is
within the limit (`LendsOnlyUpToTheLimit`), so the rest of the value is still there. The value never falls until the
market is resolved (1), and after that nothing is lent.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ShareFloor
open LeanSVM LeanSVM.Verify Percolator Percolator.BufferPoolsModule.Rec Percolator.BufferPools.Audit
open Percolator.Core.Audit Percolator.Core.Audit.Headline Percolator.Core.Audit.Never
open Percolator.Core.Proofs.Never Percolator.BufferPools.Audit.ShareValue
open Percolator.BufferPools.Proofs.ShareCore Percolator.BufferPools.Proofs.ShareBankruptcyBuffer
open Percolator.BufferPools.Proofs.ShareCrossMarginBuffer Percolator.BufferPools.Proofs.ShareLoan

variable {poolsDep core : Deployment} {p : Pool} {k : Pubkey} {a b c c' x : Chain}

def Live (p : Pool) (c : Chain) : Prop := (marketAt c p.market).status ≠ STATUS_RESOLVED
/-- The part of 10000 that the market may not lend. -/
def rest (p : Pool) (c : Chain) : Nat := 10000 - (marketAt c p.market).maxFrontBps.toNat

theorem cash_is (is : PairedWith core p k c) (kind : p.poolKind = 0) :
    cash core p k c = (marketAt c p.market).crossMarginBuffer.toNat := by rw [cash_paired is, ite_eq_left kind]
theorem value_is (is : PairedWith core p k c) (kind : p.poolKind = 0) :
    backing core p k c = crossMarginTotal (marketAt c p.market) := by rw [backing_paired is, ite_eq_left kind]

/-- What Core's history keeps from `a` to `b`, when the pool's market is still there in `b`. -/
theorem keeps_rules {es : List TxEntry} (reached : Reached Percolator.Core.program core a) (was : PairedWith core p k a)
    (path : HistoryPath (EntryStep core) a es b) (is : PairedWith core p k b) :
    rest p b = rest p a ∧ (Live p b → Live p a) := by
  have next := reached_then reached path
  have up := ((back_path path reached (given_of reached was)).2 is).2
  refine ⟨?_, fun live resolved => live (resolved_after next is up resolved)⟩
  have rules := rulesStay.1 core p.dex p.market a b reached was.1 ⟨_, path⟩ is.1 (is.2.1.trans was.2.1.symm)
  have cap : (marketAt b p.market).maxFrontBps = (marketAt a p.market).maxFrontBps :=
    (congrArg Rec.Market.maxFrontBps rules).trans rfl
  rw [rest, cap, rest]

theorem within (cash lent most cap : Nat) (le : lent ≤ min (cash + lent) most * cap / BPS_DEN.toNat) :
    (cash + lent) * (10000 - cap) ≤ cash * 10000 := by
  have all : lent * 10000 ≤ (cash + lent) * cap :=
    Nat.le_trans (Nat.mul_le_of_le_div _ _ _ le) (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
  rw [Nat.mul_sub]
  have sum : (cash + lent) * 10000 = cash * 10000 + lent * 10000 := Nat.add_mul ..
  omega

/-- One instruction of Core that the pool does not sign: the cash does not fall, or it was lent within the limit. -/
theorem run_floor {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (reached : Reached Percolator.Core.program core a) (run : EntryStep core a (.ours metas sg data calls) b)
    (kind : p.poolKind = 0) (real : k ≠ Pubkey.zero) (unsigned : k ∉ sg) (is : PairedWith core p k a)
    (still : PairedWith core p k b) :
    cash core p k a ≤ cash core p k b ∨ (Live p b ∧ backing core p k b * rest p b ≤ cash core p k b * 10000) := by
  have sane := (reached_sane opsStep reached).2 p.dex
  have key : (marketAt a p.market).crossMarginBufferAuth = k := by
    have := is.2.2
    rwa [ite_eq_left kind] at this
  obtain ⟨open_, resolved⟩ := Core.Proofs.CrossMarginTotal.crossMarginBufferFallsOnlyByItsKey_holds core p.dex p.market
      a b metas sg
    ⟨reached.1, sane, data, calls, run⟩ is.1 fun _ => key ▸ unsigned
  rw [cash_is is kind, cash_is still kind, value_is still kind]
  by_cases live : Live p b
  case neg => exact .inl (resolved (Classical.not_not.mp live) (key ▸ real))
  have sum := open_ live
  by_cases more : (marketAt a p.market).crossMarginLent.toNat < (marketAt b p.market).crossMarginLent.toNat
  case neg =>
    unfold crossMarginTotal at sum
    exact .inl (by omega)
  have dex := (reached_sane opsStep reached).1.markets _ _ is.1
  have cap := Core.Proofs.Lend.lendsOnlyUpToTheLimit core p.dex p.market a b _ ⟨reached, dex.1.1, run⟩ is.1 still.1 more
  exact .inr ⟨live, within _ _ _ _ cap⟩

/-- Compared with `x`: the cash has not fallen, or the part that may not be lent is there. -/
def Above (core : Deployment) (p : Pool) (k : Pubkey) (x a : Chain) : Prop :=
  cash core p k x ≤ cash core p k a ∨ (Live p x ∧ backing core p k x * rest p x ≤ cash core p k a * 10000)

/-- All instructions of Core in one step. -/
theorem runs_floor {runs : List CoreRun} (reached : Reached Percolator.Core.program core x)
    (start : PairedWith core p k x) (kind : p.poolKind = 0) (real : k ≠ Pubkey.zero)
    (path : CoreRuns core a runs c) (unsigned : ∀ r ∈ runs, k ∉ r.signers) :
    (∃ es, HistoryPath (EntryStep core) x es a) →
    (PairedWith core p k a → Above core p k x a ∧ (Live p a → backing core p k x ≤ backing core p k a)) →
    PairedWith core p k c → Above core p k x c := by
  induction path with
  | nil => exact fun _ so_far is => (so_far is).1
  | @core a b _ metas sg data calls runs run _ ih =>
    intro ⟨_, before⟩ so_far is
    refine ih (fun r m => unsigned r (List.mem_cons_of_mem _ m)) ⟨_, path_append before (.entry run (.nil _))⟩
      (fun now => ?_) is
    have here := reached_then reached before
    have was := ((back_path (.entry run (.nil _)) here (back_path (k := k) before reached (given_of reached start)).1).2
      now).1
    have live := (keeps_rules here was (.entry run (.nil _)) now).2
    obtain ⟨above, value⟩ := so_far was
    have grows : Live p b → backing core p k x ≤ backing core p k b := fun open_ =>
      Nat.le_trans (value (live open_)) ((crossMarginBuffer_run here run kind real
        (unsigned _ List.mem_cons_self)).1 (.inl open_))
    refine ⟨?_, grows⟩
    rcases run_floor here run kind real (unsigned _ List.mem_cons_self) was now with same | ⟨open_, enough⟩
    · exact above.imp (Nat.le_trans · same) fun ⟨l, e⟩ => ⟨l, Nat.le_trans e (Nat.mul_le_mul_right _ same)⟩
    · obtain ⟨rate, back_⟩ := keeps_rules reached start (path_append before (.entry run (.nil _))) now
      rw [rate] at enough
      exact .inr ⟨back_ open_, Nat.le_trans (Nat.mul_le_mul_right _ (grows open_)) enough⟩
  | @other a b _ _ _ run _ ih =>
    intro ⟨_, before⟩ so_far is
    refine ih unsigned ⟨_, path_append before (.entry run (.nil _))⟩ (fun now => ?_) is
    have here := reached_then reached before
    have was := ((back_path (.entry run (.nil _)) here (back_path (k := k) before reached (given_of reached start)).1).2
      now).1
    have same := (paired_quiet here (quiet_other here.2.1 run) was).2
    have all := so_far was
    unfold Above Live at all ⊢
    rw [cash_paired was, backing_paired was] at all
    rw [cash_paired now, backing_paired now, same]
    exact all

/-! ### Over a history -/

/-- The floor of a share in `a`, compared with `c`. -/
def Floor (core : Deployment) (p : Pool) (k : Pubkey) (c a : Chain) : Prop :=
  (cash core p k c * shares a k ≤ cash core p k a * shares c k ∨
    backing core p k c * rest p c * shares a k ≤ cash core p k a * 10000 * shares c k) ∧
  (Live p a → backing core p k c * shares a k ≤ backing core p k a * shares c k)

/-- `x / s ≤ y / t` and `y / t ≤ z / u` give `x / s ≤ z / u`. -/
theorem ratio {x y z s t u : Nat} (pos : 0 < t) (one : x * t ≤ y * s) (two : y * u ≤ z * t) : x * u ≤ z * s := by
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc x * u * t = x * t * u := Nat.mul_right_comm ..
    _ ≤ y * s * u := Nat.mul_le_mul_right _ one
    _ = y * u * s := Nat.mul_right_comm ..
    _ ≤ z * t * s := Nat.mul_le_mul_right _ two
    _ = z * s * t := Nat.mul_right_comm ..

/-- One step after `a`, in which a share keeps its cash or Core stays above the limit. -/
theorem floor_next (some_ : 0 < shares a k) (floor : Floor core p k c a) (rate : rest p a = rest p c)
    (live : Live p b → Live p a) (value : Live p b → backing core p k a * shares b k ≤ backing core p k b * shares a k)
    (one : cash core p k a * shares b k ≤ cash core p k b * shares a k ∨
      (shares b k ≤ shares a k ∧ Above core p k a b)) : Floor core p k c b := by
  obtain ⟨floor, more⟩ := floor
  refine ⟨?_, fun open_ => ratio some_ (more (live open_)) (value open_)⟩
  have keeps (same : cash core p k a * shares b k ≤ cash core p k b * shares a k) :
      cash core p k c * shares b k ≤ cash core p k b * shares c k ∨
        backing core p k c * rest p c * shares b k ≤ cash core p k b * 10000 * shares c k :=
    floor.imp (ratio some_ · same) fun low => ratio some_ low (by
      rw [Nat.mul_right_comm _ 10000, Nat.mul_right_comm _ 10000]
      exact Nat.mul_le_mul_right _ same)
  rcases one with same | ⟨fewer, same | ⟨open_, enough⟩⟩
  · exact keeps same
  · exact keeps (Nat.mul_le_mul same fewer)
  · rw [rate] at enough
    refine .inr (ratio some_ (y := backing core p k a * rest p c) ?_ (Nat.mul_le_mul enough fewer))
    rw [Nat.mul_right_comm _ (rest p c), Nat.mul_right_comm _ (rest p c)]
    exact Nat.mul_le_mul_right _ (more open_)

/-- One step that both programs see as a path of their own. The market is still there in a later chain `c'`. -/
theorem floor_step (reached : Reached Percolator.Core.program core c) (start : PairedWith core p k c)
    (end_ : PairedWith core p k c') (was : Pooled poolsDep core a k) (rules : SameRules p (poolAt a k))
    (before : ∃ es, HistoryPath (EntryStep core) c es a) (ours : ∃ es, HistoryPath (EntryStep poolsDep) a es b)
    (theirs : ∃ es, HistoryPath (EntryStep core) a es b) (after : ∃ es, HistoryPath (EntryStep core) b es c')
    (floor : Floor core p k c a)
    (value : PairedWith core p k a → PairedWith core p k b → Live p b → NoLess core a b k)
    (one : PairedWith core p k a → PairedWith core p k b →
      cash core p k a * shares b k ≤ cash core p k b * shares a k ∨
        (shares b k ≤ shares a k ∧ Above core p k a b)) :
    Pooled poolsDep core b k ∧ SameRules p (poolAt b k) ∧ (∃ es, HistoryPath (EntryStep core) c es b) ∧
      Floor core p k c b := by
  obtain ⟨_, before⟩ := before
  obtain ⟨_, ours⟩ := ours
  obtain ⟨_, theirs⟩ := theirs
  obtain ⟨_, after⟩ := after
  obtain ⟨now, more⟩ := pooled_then was ours (reached_then was.2.1 theirs)
  have given := (back_path (k := k) before reached (given_of reached start)).1
  have given' := (back_path (k := k) theirs was.2.1 given).1
  have there := ((back_path after now.2.1 given').2 end_).1
  have here := ((back_path theirs was.2.1 given).2 there).1
  refine ⟨now, rules.then more, ⟨_, path_append before theirs⟩, floor_next was.2.2.2.2.2.2 floor
    (keeps_rules reached start before here).1 (keeps_rules was.2.1 here theirs there).2 (fun live => ?_)
    (one here there)⟩
  have fair := (value here there live).2
  unfold behind at fair
  rw [more, rules] at fair
  exact fair

/-- From `a` on, to a chain `c'` where the market is still there. -/
theorem floor_path {es : List TxEntry} (path : HistoryPath (AnyStep poolsDep core) a es c') (kind : p.poolKind = 0)
    (reached : Reached Percolator.Core.program core c) (start : PairedWith core p k c) (end_ : PairedWith core p k c') :
    Pooled poolsDep core a k → SameRules p (poolAt a k) → (∃ es, HistoryPath (EntryStep core) c es a) →
    Floor core p k c a → Floor core p k c c' := by
  induction path with
  | nil => exact fun _ _ _ floor => floor
  | @entry a b _ e _ step tail ih =>
    intro was rules before floor
    obtain ⟨_, step⟩ := step
    have same : ∀ x, cash core (poolAt a k) k x = cash core p k x := fun x => by
      rw [rules]
      rfl
    obtain ⟨now, rules', before', floor'⟩ := floor_step reached start end_ was rules before
      (forUs step) (core_path (forCore step)) (forCore_all tail) floor
      (fun _ there live => noLess_step was ((congrArg Pool.poolKind rules).trans kind) step fun _ =>
        .inl ⟨rules.paired' there, by
          rw [rules.market]
          exact live⟩)
      (fun here there => by
        rcases either was step with done | ⟨fewer, unsigned⟩
        · have := done.2
          rw [same, same] at this
          exact .inl this
        · exact .inr ⟨fewer, runs_floor was.2.1 here kind (ShareBankruptcyBuffer.real was) (forCore step) unsigned
            ⟨_, .nil _⟩ (fun _ => ⟨.inl (Nat.le_refl _), fun _ => Nat.le_refl _⟩) there⟩)
    exact ih end_ now rules' before' floor'
  | @reap a _ _ tail ih =>
    intro was rules before floor
    obtain ⟨now, rules', before', floor'⟩ := floor_step reached start end_ was rules before
      ⟨_, .reap (.nil _)⟩ ⟨_, .reap (.nil _)⟩ (forCore_all tail) floor
      (fun _ _ _ => noLess_quiet was (.reap (.nil _)) (quiet_reap was.2.1.2.1))
      (fun here there => .inr ⟨noMore was (.reap (.nil _)) (fun _ _ _ _ m => nomatch m), .inl (by
        rw [cash_paired here, cash_paired there, (paired_quiet was.2.1 (quiet_reap was.2.1.2.1) here).2]
        exact Nat.le_refl _)⟩)
    exact ih end_ now rules' before' floor'
  | @time a b _ _ slot accts tail ih =>
    intro was rules before floor
    obtain ⟨now, rules', before', floor'⟩ := floor_step reached start end_ was rules before
      ⟨_, .time slot accts (.nil _)⟩ ⟨_, .time slot accts (.nil _)⟩ (forCore_all tail) floor
      (fun _ _ _ => noLess_quiet was (.time slot accts (.nil _)) (quiet_time accts))
      (fun here there => .inr ⟨noMore was (.time slot accts (.nil _)) (fun _ _ _ _ m => nomatch m), .inl (by
        rw [cash_paired here, cash_paired there, (paired_quiet was.2.1 (quiet_time accts) here).2]
        exact Nat.le_refl _)⟩)
    exact ih end_ now rules' before' floor'

theorem cashStaysAboveTheLimit : CashStaysAboveTheLimit := by
  intro poolsDep core k c c' es was kind path start after
  obtain ⟨_, ours⟩ := forUs_all path
  have rules : SameRules (poolAt c k) (poolAt c' k) := (stays was ours).2.1
  have end_ : PairedWith core (poolAt c k) k c' := rules.paired after
  obtain ⟨floor, -⟩ := floor_path path kind was.2.1 start end_ was rfl ⟨_, .nil _⟩
    ⟨.inl (Nat.le_refl _), fun _ => Nat.le_refl _⟩
  rw [cash_is start kind, cash_is end_ kind, value_is start kind] at floor
  unfold marketOf
  rw [rules.market]
  exact floor

end Percolator.BufferPools.Proofs.ShareFloor

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.ShareFloor."
