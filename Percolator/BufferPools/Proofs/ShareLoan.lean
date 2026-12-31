import Percolator.Core.Proofs.CrossMarginTotalRows
import Percolator.BufferPools.Proofs.ShareBankruptcyBuffer

/-!
# Sentences 2 and 6 of the share value page: the loan when a market is resolved, and the key

`crossMarginBuffer_run` says what one instruction of Core takes from a cross-margin buffer pool that does not sign it.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ShareLoan

open LeanSVM LeanSVM.Verify Percolator Percolator.BufferPoolsModule.Rec
open Percolator.BufferPoolsModule Percolator.BufferPools.Audit Percolator.Core.Audit Percolator.Core.Audit.Headline
open Percolator.BufferPools.Proofs.PoolCalls Percolator.BufferPools.Proofs.ShareBankruptcyBuffer
open Percolator.Core.Audit.Never
open Percolator.Core.Proofs.Never Percolator.BufferPools.Audit.ShareValue Percolator.BufferPools.Proofs.ShareCore

variable {poolsDep core : Deployment} {p : Pool} {k : Pubkey} {a b c c' : Chain}

/-! ### One instruction of Core -/

/-- A resolved market has lent nothing. -/
theorem no_loan (reached : Reached Percolator.Core.program core a) (is : PairedWith core p k a)
    (resolved : (marketAt a p.market).status = STATUS_RESOLVED) : (marketAt a p.market).crossMarginLent = 0 :=
  (((reached_sane opsStep reached).2 p.dex).2.2.1 _ is.1).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 resolved

/-- An ended market has nothing behind its pool, of either kind. -/
theorem ended_empty (reached : Reached Percolator.Core.program core a) (is : PairedWith core p k a)
    (ended : Ended (marketAt a p.market)) : backing core p k a = 0 := by
  have none := no_loan reached is ended.1
  obtain ⟨-, -, -, -, crossMarginBuffer, bankruptcyBuffer, -⟩ := ended
  rw [backing_paired is]
  unfold crossMarginTotal
  rw [crossMarginBuffer, bankruptcyBuffer, none]
  split
  all_goals rfl

/-- Status never goes back. -/
theorem resolved_run {e : TxEntry} (reached : Reached Percolator.Core.program core a) (run : EntryStep core a e b)
    (is : PairedWith core p k a) (resolved : (marketAt a p.market).status = STATUS_RESOLVED) :
    (PairedWith core p k b ∧ (marketAt b p.market).status = STATUS_RESOLVED) ∨ backing core p k a = 0 := by
  rcases paired_run reached run is with ⟨still, -⟩ | ⟨ended, -⟩
  · have each := Core.Proofs.MarketEach.marketOpSteps
    rcases (marketsLast_entry each reached (reached_statuses each reached) run).stays _ _ is.1 with
      ⟨-, -, up, most⟩ | ⟨ended, -⟩
    · refine .inl ⟨still, UInt8.le_antisymm most ?_⟩
      rw [← resolved]
      exact up
    · exact .inr (ended_empty reached is ended)
  · exact .inr (ended_empty reached is ended)

/-- What an instruction of Core takes from a cross-margin buffer pool that does not sign it: the loan, if it resolves
    the market, and nothing otherwise. -/
theorem crossMarginBuffer_run {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (reached : Reached Percolator.Core.program core a) (run : EntryStep core a (.ours metas sg data calls) b)
    (kind : p.poolKind = 0) (real : k ≠ Pubkey.zero) (unsigned : k ∉ sg) :
    ((marketAt b p.market).status ≠ STATUS_RESOLVED ∨ (marketAt a p.market).status = STATUS_RESOLVED →
      backing core p k a ≤ backing core p k b) ∧
    backing core p k a ≤ backing core p k b + (marketAt a p.market).crossMarginLent.toNat := by
  by_cases is : PairedWith core p k a
  · rcases paired_run reached run is with ⟨still, -⟩ | ⟨ended, -⟩
    · have key : (marketAt a p.market).crossMarginBufferAuth = k := by
        have := is.2.2
        rwa [ite_eq_left kind] at this
      have falls : CrossMarginBufferStays sg (marketAt a p.market) (marketAt b p.market) :=
        Core.Proofs.CrossMarginTotal.crossMarginBufferFallsOnlyByItsKey_holds core p.dex p.market a b metas sg
          ⟨reached.1, (reached_sane opsStep reached).2 p.dex, data, calls, run⟩ is.1
      obtain ⟨open_, resolved⟩ := falls fun _ => key ▸ unsigned
      rw [backing_paired is, backing_paired still, ite_eq_left kind, ite_eq_left kind]
      by_cases now : (marketAt b p.market).status = STATUS_RESOLVED
      · have cash := resolved now (key ▸ real)
        refine ⟨fun was => ?_, ?_⟩
        · have none := no_loan reached is (was.resolve_left fun h => h now)
          unfold crossMarginTotal
          rw [none]
          exact Nat.le_trans cash (Nat.le_add_right _ _)
        · unfold crossMarginTotal
          omega
      · have all := open_ now
        exact ⟨fun _ => all, Nat.le_trans all (Nat.le_add_right _ _)⟩
    · rw [ended_empty reached is ended]
      exact ⟨fun _ => Nat.zero_le _, Nat.zero_le _⟩
  · rw [backing_unpaired is]
    exact ⟨fun _ => Nat.zero_le _, Nat.zero_le _⟩

/-! ### All instructions of Core in one step -/

/-- Once the market is resolved, Core takes nothing that the pool does not sign for. -/
theorem resolved_runs {runs : List CoreRun} (reached : Reached Percolator.Core.program core a)
    (path : CoreRuns core a runs c) (kind : p.poolKind = 0) (real : k ≠ Pubkey.zero)
    (unsigned : ∀ r ∈ runs, k ∉ r.signers) (is : PairedWith core p k a)
    (resolved : (marketAt a p.market).status = STATUS_RESOLVED) : backing core p k a ≤ backing core p k c := by
  induction path with
  | nil => exact Nat.le_refl _
  | core run _ ih =>
    rcases resolved_run reached run is resolved with ⟨still, now⟩ | none
    · exact Nat.le_trans ((crossMarginBuffer_run reached run kind real (unsigned _ List.mem_cons_self)).1 (.inr
        resolved))
        (ih (reached_then reached (.entry run (.nil _))) (fun r m => unsigned r (List.mem_cons_of_mem _ m)) still now)
    · rw [none]
      exact Nat.zero_le _
  | other run _ ih =>
    have quiet := quiet_other reached.2.1 run
    obtain ⟨still, same⟩ := paired_quiet reached quiet is
    exact Nat.le_trans (backing_quiet reached quiet)
      (ih (reached_then reached (.entry run (.nil _))) unsigned still (by
          rw [same]
          exact resolved))

/-- One of the instructions resolves the market, and at most the loan of that moment is lost. -/
theorem resolving_runs {runs : List CoreRun} (reached : Reached Percolator.Core.program core a)
    (path : CoreRuns core a runs c) (kind : p.poolKind = 0) (real : k ≠ Pubkey.zero)
    (unsigned : ∀ r ∈ runs, k ∉ r.signers) (is : PairedWith core p k a)
    (before : (marketAt a p.market).status ≠ STATUS_RESOLVED)
    (after : (marketAt c p.market).status = STATUS_RESOLVED) :
    ∃ r ∈ runs, (marketAt r.before p.market).status ≠ STATUS_RESOLVED ∧
      (marketAt r.after p.market).status = STATUS_RESOLVED ∧
      backing core p k a ≤ backing core p k c + (marketAt r.before p.market).crossMarginLent.toNat := by
  induction path with
  | nil => exact absurd after before
  | @core a b _ metas sg data calls runs run rest ih =>
    have next := reached_then reached (.entry run (.nil _))
    have later : ∀ r ∈ runs, k ∉ r.signers := fun r m => unsigned r (List.mem_cons_of_mem _ m)
    have one := crossMarginBuffer_run reached run kind real (unsigned _ List.mem_cons_self)
    rcases paired_run reached run is with ⟨still, -⟩ | ⟨ended, -⟩
    · by_cases now : (marketAt b p.market).status = STATUS_RESOLVED
      · have tail := resolved_runs next rest kind real later still now
        exact ⟨_, List.mem_cons_self, before, now, Nat.le_trans one.2 (Nat.add_le_add_right tail _)⟩
      · obtain ⟨r, m, x, y, bound⟩ := ih next later still now after
        exact ⟨r, List.mem_cons_of_mem _ m, x, y, Nat.le_trans (one.1 (.inl now)) bound⟩
    · exact absurd ended.1 before
  | other run _ ih =>
    have quiet := quiet_other reached.2.1 run
    obtain ⟨still, same⟩ := paired_quiet reached quiet is
    obtain ⟨r, m, x, y, bound⟩ := ih (reached_then reached (.entry run (.nil _))) unsigned still
      (by
          rw [same]
          exact before) after
    exact ⟨r, m, x, y, Nat.le_trans (backing_quiet reached quiet) bound⟩

/-- The market stays the pool's, or one of the instructions closes it with nothing behind the pool. -/
theorem closing_runs {runs : List CoreRun} (reached : Reached Percolator.Core.program core a)
    (path : CoreRuns core a runs c) (is : PairedWith core p k a) :
    PairedWith core p k c ∨ ∃ r ∈ runs, PairedWith core p k r.before ∧ backing core p k r.before = 0 ∧
      (r.after.acctOrEmpty p.market).data.size = 0 := by
  induction path with
  | nil => exact .inl is
  | core run _ ih =>
    rcases paired_run reached run is with ⟨still, -⟩ | ⟨ended, gone⟩
    · exact (ih (reached_then reached (.entry run (.nil _))) still).imp id
        fun ⟨r, m, rest⟩ => ⟨r, List.mem_cons_of_mem _ m, rest⟩
    · exact .inr ⟨_, List.mem_cons_self, is, ended_empty reached is ended, gone⟩
  | other run _ ih =>
    exact ih (reached_then reached (.entry run (.nil _))) (paired_quiet reached (quiet_other reached.2.1 run) is).1

/-! ### One instruction of this program -/

/-- A payment that changes only the cash does not resolve the market. -/
theorem status_cash {kind : PoolKind} {m m' : Rec.Market} (only : OnlyCashChanges kind m m') :
    m'.status = m.status := by
  cases kind
  all_goals exact (congrArg Rec.Market.status only).trans rfl

/-- One instruction of this program leaves the status of the pool's market, or no share is added and the pool signs no
    call. -/
theorem status_or_silent {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (was : Pooled poolsDep core c k) (is : Paired core c k)
    (run : EntryStepWhere poolsDep (Deployed core.progId core.entrypoint) c (.ours metas sg data calls) c') :
    (marketAt c' (poolAt c k).market).status = (marketOf c k).status ∨
    (shares c' k ≤ shares c k ∧ ∀ call ∈ calls, ∀ writable, ¬ call.hasAccount k writable true) := by
  have unsigned := outside_unsigned was.2.2.2.2.2.1 run.step
  obtain ⟨op, d, ok, real, rfl, pid, rfl, rfl, rfl⟩ := attempt_of was.1.1 run
  rcases on_pool d ok (pid ▸ was.2.2.2.1) unsigned with
    ⟨e, done, same, rfl⟩ | ⟨e, done, same, rfl⟩ | ⟨fewer, silent⟩ | same
  · refine .inl ?_
    rw [← same.chain] at was ⊢
    rw [← same.committed]
    obtain ⟨-, -, -, -, -, -, ⟨-, -, market, -, names, -⟩, -⟩ := (DepositPromises.did e done).1.1
    have deployed : e.CoreIsDeployed := by
      unfold Deposit.CoreIsDeployed
      rw [names.symm.trans was.2.2.2.2.1, ← was.2.1.1, same.cpi, same.linked]
      exact real
    obtain ⟨-, -, -, only⟩ := DepositArrives.moneyArrives e done deployed
    unfold marketOf
    rw [show (poolAt e.c e.pool.key).market = e.mkt.key from market]
    exact status_cash only
  · refine .inl ?_
    rw [← same.chain] at was ⊢
    rw [← same.committed]
    obtain ⟨-, -, -, -, -, -, -, -, market, -, -, names, -⟩ := (WithdrawPromises.did e done).1.1
    have deployed : e.CoreIsDeployed := by
      unfold Withdraw.CoreIsDeployed
      rw [names.symm.trans was.2.2.2.2.1, ← was.2.1.1, same.cpi, same.linked]
      exact real
    obtain ⟨-, -, only, -⟩ := WithdrawArrives.payoutArrives e done deployed
    unfold marketOf
    rw [show (poolAt e.c e.pool.key).market = e.mkt.key from market]
    exact status_cash only
  · exact .inr ⟨fewer, silent⟩
  · obtain ⟨-, data⟩ := same (poolAt d.c k).market (by
      rw [is.1.2.1]
      decide)
    exact .inl (congrArg (fun d => (Rec.Market.readBytes d).status) data)

/-! ### The sentences -/

theorem resolvingLosesTheLoan : ResolvingLosesTheLoan := by
  intro poolsDep core k c c' e runs was kind step is before after
  obtain ⟨es, path⟩ := forUs step
  have rules := (stays was path).2.1
  have only : poolsDep.isProgPda k := was.2.2.2.2.2.1.2.1
  have after : (marketAt c' (poolAt c k).market).status = STATUS_RESOLVED := by
    unfold marketOf at after
    rw [rules] at after
    exact after
  have silent : shares c' k ≤ shares c k ∧ ∀ r ∈ runs, k ∉ r.signers := by
    cases step with
    | crossMarginBuffer run _ signed =>
      rcases status_or_silent was is run with same | ⟨fewer, silent⟩
      · exact absurd (same.symm.trans after) before
      · refine ⟨fewer, fun r m by_ => ?_⟩
        obtain ⟨call, made, w, has⟩ := signed r m k by_ only
        exact silent call made w has
    | core run unsigned path once =>
      refine ⟨noMore was path once, fun r m by_ => ?_⟩
      rw [List.mem_singleton.mp m] at by_
      exact unsigned k by_ only
    | third run =>
      refine ⟨noMore was (.entry run (.nil _)) fun _ _ _ _ m => ?_, fun r m => nomatch m⟩
      cases List.mem_singleton.mp m
  refine ⟨silent.1, ?_⟩
  rw [behind_after rules]
  exact resolving_runs was.2.1 (forCore step) kind (real was) silent.2 is before after

/-- This program sees a history of both as a history of its own. -/
theorem forUs_all {es : List TxEntry} (path : HistoryPath (AnyStep poolsDep core) c es c') :
    ∃ es', HistoryPath (EntryStep poolsDep) c es' c' := by
  induction path with
  | nil => exact ⟨_, .nil _⟩
  | entry step _ ih =>
    obtain ⟨_, step⟩ := step
    obtain ⟨_, first⟩ := forUs step
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, path_append first rest⟩
  | reap _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .reap rest⟩
  | time slot accts _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .time slot accts rest⟩

theorem theKeyStays : TheKeyStays := by
  intro poolsDep core k c c' e runs was step is
  refine (closing_runs was.2.1 (forCore step) is).imp (fun still => ?_) id
  unfold Paired
  rw [(stays was (forUs step).choose_spec).2.1]
  exact still

end Percolator.BufferPools.Proofs.ShareLoan

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.ShareLoan."
