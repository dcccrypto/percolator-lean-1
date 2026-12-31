import Percolator.BufferPools.Proofs.ShareLoan

/-!
# Sentences 1 and 3 of the share value page: a share of a cross-margin buffer pool

Core lets the cross-margin buffer with its loan fall only when the pool signs or the market is resolved. A market that
was the pool's and is gone never comes back: a new one has a new number. So a market that is open at the end was open
all the time.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ShareCrossMarginBuffer

open LeanSVM LeanSVM.Verify Percolator Percolator.BufferPoolsModule.Rec
open Percolator.BufferPools.Audit Percolator.Core.Audit Percolator.Core.Audit.Headline Percolator.Core.Audit.Never
open Percolator.Core.Proofs.Never Percolator.BufferPools.Audit.ShareValue
open Percolator.BufferPools.Proofs.ShareCore Percolator.BufferPools.Proofs.ShareBankruptcyBuffer
open Percolator.BufferPools.Proofs.ShareLoan

variable {poolsDep core : Deployment} {p : Pool} {k : Pubkey} {a b c c' : Chain}

/-! ### The market of a pool over Core's history -/

/-- The number of the pool's market has been given: the next market gets a larger one. -/
def Given (core : Deployment) (p : Pool) (c : Chain) : Prop :=
  LiveDex c core.progId p.dex ∧ p.marketId < (dexAt c p.dex).nextMarketId

theorem given_of (reached : Reached Percolator.Core.program core c) (is : PairedWith core p k c) : Given core p c := by
  obtain ⟨live, below, -⟩ := (reached_sane opsStep reached).1.markets _ _ is.1
  have number : (marketAt c p.market).marketId = p.marketId := is.2.1
  exact ⟨live, number ▸ below⟩

/-- One step back: what is the pool's market now was it before, and its status only moved forward. -/
theorem back (step : Core.Proofs.Never.Step core.progId a b)
    (forward : ∀ d q, MarketOf a core.progId d q → MarketOf b core.progId d q →
      (marketAt a q).status ≤ (marketAt b q).status) (given : Given core p a) :
    Given core p b ∧ (PairedWith core p k b → PairedWith core p k a ∧
      (marketAt a p.market).status ≤ (marketAt b p.market).status) := by
  obtain ⟨live, below⟩ := given
  obtain ⟨now, up⟩ := step.dexes _ live
  refine ⟨⟨now, UInt64.lt_of_lt_of_le below up⟩, fun is => ?_⟩
  rcases step.markets _ _ is.1 with ⟨was, rules⟩ | ⟨-, fresh, -⟩
  · have same : marketAt b p.market = _ := rules
    refine ⟨⟨was, ?_⟩, forward _ _ was is.1⟩
    have rest := is.2
    rw [same] at rest
    exact rest
  · have number : (marketAt b p.market).marketId = p.marketId := is.2.1
    rw [number] at fresh
    exact absurd (UInt64.lt_of_lt_of_le below fresh) (UInt64.lt_irrefl _)

theorem forward_quiet (reached : Reached Percolator.Core.program core a) (quiet : Quiet core.progId a b) (d q : Pubkey)
    (was : MarketOf a core.progId d q) (_ : MarketOf b core.progId d q) :
    (marketAt a q).status ≤ (marketAt b q).status := by
  have holds := ((reached_sane opsStep reached).2 d).2.2.2 _ (.inr (.inl was))
  have same : marketAt b q = marketAt a q := congrArg Rec.Market.readBytes (quiet.stays _ was.1 holds).2.1
  rw [same]
  exact UInt8.le_refl _

theorem back_path {es : List TxEntry} (path : HistoryPath (EntryStep core) a es b)
    (reached : Reached Percolator.Core.program core a) (given : Given core p a) :
    Given core p b ∧ (PairedWith core p k b → PairedWith core p k a ∧
      (marketAt a p.market).status ≤ (marketAt b p.market).status) := by
  induction path with
  | nil => exact ⟨given, fun is => ⟨is, UInt8.le_refl _⟩⟩
  | @entry a b _ e _ run _ ih =>
    have one : Given core p b ∧ (PairedWith core p k b → PairedWith core p k a ∧
        (marketAt a p.market).status ≤ (marketAt b p.market).status) := by
      cases e with
      | ours metas sg data calls =>
        have all := reached_sane opsStep reached
        have each := Core.Proofs.MarketEach.marketOpSteps
        have last := marketsLast_entry each reached (reached_statuses each reached) run
        refine back (opsStep core a b metas sg data calls reached all.1 all.2 run).1
          (fun d q was is => ?_) given
        rcases last.stays d q was with ⟨-, -, up, -⟩ | ⟨-, gone⟩
        · exact up
        · exact absurd (gone.symm.trans is.2.1) (by decide)
      | other q =>
        exact back (other_step reached.2.1 run) (forward_quiet reached (quiet_other reached.2.1 run)) given
    obtain ⟨last, rest⟩ := ih (reached_then reached (.entry run (.nil _))) one.1
    refine ⟨last, fun is => ?_⟩
    obtain ⟨mid, up⟩ := rest is
    exact ⟨(one.2 mid).1, UInt8.le_trans (one.2 mid).2 up⟩
  | @reap a _ _ _ ih =>
    have one := back (k := k) (step_reap reached.2.1) (forward_quiet reached (quiet_reap reached.2.1)) given
    obtain ⟨last, rest⟩ := ih (reached_then reached (.reap (.nil _))) one.1
    refine ⟨last, fun is => ?_⟩
    obtain ⟨mid, up⟩ := rest is
    exact ⟨(one.2 mid).1, UInt8.le_trans (one.2 mid).2 up⟩
  | @time a b _ _ slot accts _ ih =>
    have one := back (k := k) (step_time accts) (forward_quiet reached (quiet_time accts)) given
    obtain ⟨last, rest⟩ := ih (reached_then reached (.time slot accts (.nil _))) one.1
    refine ⟨last, fun is => ?_⟩
    obtain ⟨mid, up⟩ := rest is
    exact ⟨(one.2 mid).1, UInt8.le_trans (one.2 mid).2 up⟩

/-! ### All instructions of Core in one step -/

/-- A status after `STATUS_RESOLVED` does not exist. -/
theorem resolved_after (reached : Reached Percolator.Core.program core b) (is : PairedWith core p k b)
    (up : (marketAt a p.market).status ≤ (marketAt b p.market).status)
    (resolved : (marketAt a p.market).status = STATUS_RESOLVED) : (marketAt b p.market).status = STATUS_RESOLVED := by
  have most := reached_statuses Core.Proofs.MarketEach.marketOpSteps reached _ _ is.1
  rw [resolved] at up
  exact UInt8.le_antisymm most up

theorem core_path {runs : List CoreRun} (path : CoreRuns core a runs c) :
    ∃ es, HistoryPath (EntryStep core) a es c := by
  induction path with
  | nil => exact ⟨_, .nil _⟩
  | core run _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .entry run rest⟩
  | other run _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .entry run rest⟩

/-- An instruction of Core inside a step, with what came before and after it. -/
theorem between {runs : List CoreRun} (path : CoreRuns core a runs c) {r : CoreRun} (mem : r ∈ runs) :
    (∃ es, HistoryPath (EntryStep core) a es r.before) ∧
    (∃ data calls, EntryStep core r.before (.ours r.metas r.signers data calls) r.after) ∧
    ∃ es, HistoryPath (EntryStep core) r.after es c := by
  induction path with
  | nil => cases mem
  | core run rest ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨⟨_, .nil _⟩, ⟨_, _, run⟩, core_path rest⟩
    · obtain ⟨⟨_, first⟩, one, last⟩ := ih later
      exact ⟨⟨_, .entry run first⟩, one, last⟩
  | other run _ ih =>
    obtain ⟨⟨_, first⟩, one, last⟩ := ih mem
    exact ⟨⟨_, .entry run first⟩, one, last⟩

theorem crossMarginBuffer_runs {runs : List CoreRun} (reached : Reached Percolator.Core.program core a)
    (path : CoreRuns core a runs c) (is : PairedWith core p k a) (kind : p.poolKind = 0) (real : k ≠ Pubkey.zero)
    (unsigned : ∀ r ∈ runs, k ∉ r.signers)
    (open_ : PairedWith core p k c ∧ (marketAt c p.market).status ≠ STATUS_RESOLVED ∨
      (marketAt a p.market).status = STATUS_RESOLVED) : backing core p k a ≤ backing core p k c := by
  refine keeps_runs reached path fun r mem => ?_
  obtain ⟨⟨_, first⟩, ⟨_, _, run⟩, _, last⟩ := between path mem
  have start := reached_then reached first
  obtain ⟨given, before⟩ := back_path (k := k) first reached (given_of reached is)
  by_cases was : PairedWith core p k r.before
  · rcases paired_run start run was with ⟨now, -⟩ | ⟨ended, -⟩
    · refine (crossMarginBuffer_run start run kind real (unsigned r mem)).1 ?_
      rcases open_ with ⟨end_, notResolved⟩ | resolved
      · refine .inl fun here => notResolved ?_
        have next := reached_then start (.entry run (.nil _))
        exact resolved_after (core_reached reached path) end_ ((back_path last next (given_of next now)).2 end_).2 here
      · exact .inr (resolved_after start was (before was).2 resolved)
    · rw [ended_empty start was ended]
      exact Nat.zero_le _
  · rw [backing_unpaired was]
    exact Nat.zero_le _

/-! ### The sentences -/

theorem noLess_step {e : TxEntry} {runs : List CoreRun} (was : Pooled poolsDep core c k) (kind : (poolAt c k).poolKind =
    0)
    (step : ShareValue.Step poolsDep core c e runs c')
    (open_ : PairedWith core (poolAt c k) k c → PairedWith core (poolAt c k) k c' ∧
        (marketAt c' (poolAt c k).market).status ≠ STATUS_RESOLVED ∨
      (marketAt c (poolAt c k).market).status = STATUS_RESOLVED) : NoLess core c c' k := by
  obtain ⟨es, path⟩ := forUs step
  obtain ⟨-, rules, some_⟩ := stays was path
  by_cases is : PairedWith core (poolAt c k) k c
  · rcases either was step with done | ⟨fewer, unsigned⟩
    · exact done.1
    · refine noLess_of some_ fewer ?_
      rw [behind_after rules]
      exact crossMarginBuffer_runs was.2.1 (forCore step) is kind (ShareBankruptcyBuffer.real was) unsigned (open_ is)
  · exact (keeps_unpaired some_ is).1

/-- Core sees a history of both programs as a history of its own. -/
theorem forCore_all {es : List TxEntry} (path : HistoryPath (AnyStep poolsDep core) c es c') :
    ∃ es', HistoryPath (EntryStep core) c es' c' := by
  induction path with
  | nil => exact ⟨_, .nil _⟩
  | entry step _ ih =>
    obtain ⟨_, step⟩ := step
    obtain ⟨_, first⟩ := core_path (forCore step)
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, path_append first rest⟩
  | reap _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .reap rest⟩
  | time slot accts _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .time slot accts rest⟩

/-- The same pool, whatever its number of shares. -/
def SameRules (p q : Pool) : Prop := q = { p with totalShares := q.totalShares }

theorem SameRules.paired {q : Pool} (same : SameRules p q) (is : PairedWith core q k c) : PairedWith core p k c := by
  rw [same] at is
  exact is

theorem SameRules.paired' {q : Pool} (same : SameRules p q) (is : PairedWith core p k c) : PairedWith core q k c := by
  rw [same]
  exact is

theorem SameRules.then {q r : Pool} (one : SameRules p q) (two : SameRules q r) : SameRules p r := by
  unfold SameRules at one two ⊢
  rw [one] at two
  exact two

theorem SameRules.market {q : Pool} (same : SameRules p q) : q.market = p.market :=
  (congrArg Pool.market same).trans rfl

/-- What every step keeps from a chain on where the pool's market is there and `Fine`, until the end. -/
theorem carry (Fine : Chain → Prop) {es : List TxEntry} (path : HistoryPath (AnyStep poolsDep core) c es c')
    (kind : p.poolKind = 0)
    (step : ∀ a b, Reached Percolator.Core.program core a → PairedWith core p k a → Fine a →
      (∃ es, HistoryPath (EntryStep core) a es b) → (∃ es, HistoryPath (EntryStep core) b es c') →
      (PairedWith core p k b ∧ (marketAt b p.market).status ≠ STATUS_RESOLVED ∨
        (marketAt a p.market).status = STATUS_RESOLVED) ∧ (PairedWith core p k b → Fine b)) :
    Pooled poolsDep core c k → SameRules p (poolAt c k) → (PairedWith core p k c → Fine c) → NoLess core c c' k := by
  induction path with
  | nil => exact fun was _ _ => noLess_refl was.2.2.2.2.2.2
  | @entry a b _ e _ one tail ih =>
    intro was rules fine
    obtain ⟨_, ours⟩ := forUs_all tail
    obtain ⟨_, theirs⟩ := forCore_all tail
    obtain ⟨runs, one⟩ := one
    obtain ⟨_, first⟩ := forUs one
    by_cases is : PairedWith core p k a
    · obtain ⟨now, more⟩ := pooled_then was first (core_reached was.2.1 (forCore one))
      obtain ⟨open_, next⟩ := step a b was.2.1 is (fine is) (core_path (forCore one)) ⟨_, theirs⟩
      refine noLess_trans (noLess_step was ((congrArg Pool.poolKind rules).trans kind) one fun _ => ?_)
        (ih step now (rules.then more) next)
      rw [rules.market]
      exact open_.imp (fun ⟨there, notResolved⟩ => ⟨rules.paired' there, notResolved⟩) id
    · exact (keeps_unpaired (stays was (path_append first ours)).2.2 fun no => is (rules.paired no)).1
  | @reap a _ _ tail ih =>
    intro was rules fine
    obtain ⟨_, ours⟩ := forUs_all tail
    obtain ⟨_, theirs⟩ := forCore_all tail
    by_cases is : PairedWith core p k a
    · have quiet := quiet_reap was.2.1.2.1 (c := a)
      obtain ⟨now, more⟩ := pooled_then was (.reap (.nil _)) (reached_then was.2.1 (.reap (.nil _)))
      exact noLess_trans (noLess_quiet was (.reap (.nil _)) quiet) (ih step now (rules.then more)
        (step a _ was.2.1 is (fine is) ⟨_, .reap (.nil _)⟩ ⟨_, theirs⟩).2)
    · exact (keeps_unpaired (stays was (.reap ours)).2.2 fun no => is (rules.paired no)).1
  | @time a b _ _ slot accts tail ih =>
    intro was rules fine
    obtain ⟨_, ours⟩ := forUs_all tail
    obtain ⟨_, theirs⟩ := forCore_all tail
    by_cases is : PairedWith core p k a
    · obtain ⟨now, more⟩ := pooled_then was (.time slot accts (.nil _))
        (reached_then was.2.1 (.time slot accts (.nil _)))
      exact noLess_trans (noLess_quiet was (.time slot accts (.nil _)) (quiet_time accts)) (ih step now
        (rules.then more) (step a b was.2.1 is (fine is) ⟨_, .time slot accts (.nil _)⟩ ⟨_, theirs⟩).2)
    · exact (keeps_unpaired (stays was (.time slot accts ours)).2.2 fun no => is (rules.paired no)).1

theorem crossMarginBufferNeverFalls : CrossMarginBufferNeverFalls := by
  intro poolsDep core k c c' es was kind path paired notResolved
  obtain ⟨_, ours⟩ := forUs_all path
  obtain ⟨_, theirs⟩ := forCore_all path
  have rules : SameRules (poolAt c k) (poolAt c' k) := (stays was ours).2.1
  have end_ : PairedWith core (poolAt c k) k c' := rules.paired paired
  have open_ : (marketAt c' (poolAt c k).market).status ≠ STATUS_RESOLVED := by
    rw [← rules.market]
    exact notResolved
  refine carry (fun _ => True) path kind (fun a b reached is _ first last => ⟨.inl ?_, fun _ => trivial⟩) was rfl
    fun _ => trivial
  obtain ⟨_, first⟩ := first
  obtain ⟨_, last⟩ := last
  have next := reached_then reached first
  obtain ⟨there, up⟩ := (back_path last next (back_path (k := k) first reached (given_of reached is)).1).2 end_
  exact ⟨there, fun resolved => open_ (resolved_after (reached_then next last) end_ up resolved)⟩

theorem resolvedNeverFalls : ResolvedNeverFalls := by
  intro poolsDep core k c c' es was kind path resolved
  refine carry (fun x => (marketAt x (poolAt c k).market).status = STATUS_RESOLVED) path kind
    (fun a b reached is fine first _ => ⟨.inr fine, fun now => ?_⟩) was rfl fun _ => resolved
  obtain ⟨_, first⟩ := first
  exact resolved_after (reached_then reached first) now
    ((back_path (k := k) first reached (given_of reached is)).2 now).2 fine

end Percolator.BufferPools.Proofs.ShareCrossMarginBuffer

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.ShareCrossMarginBuffer."
