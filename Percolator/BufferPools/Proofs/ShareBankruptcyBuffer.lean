import Percolator.BufferPools.Proofs.DepositArrives
import Percolator.BufferPools.Proofs.History
import Percolator.BufferPools.Proofs.PoolCalls
import Percolator.BufferPools.Proofs.ShareCore
import Percolator.BufferPools.Proofs.WithdrawArrives

/-!
# Sentences 4 and 5 of the share value page: a share of a bankruptcy buffer pool

They follow from what Core does (`ShareCore`) and from what this program does to a pool (`PoolFacts`).
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ShareBankruptcyBuffer

open LeanSVM LeanSVM.Verify Percolator Percolator.BufferPoolsModule.Rec
open Percolator.BufferPoolsModule Percolator.BufferPools.Audit Percolator.Core.Audit
open Percolator.BufferPools.Proofs.PoolCalls
open Percolator.Core.Proofs.Never Percolator.BufferPools.Audit.ShareValue Percolator.BufferPools.Proofs.ShareCore

variable {poolsDep core : Deployment} {k : Pubkey} {a b c c' : Chain}

/-- No pool is at the address of the System program: `InitPool` takes both, as different accounts. -/
theorem real (was : Pooled poolsDep core c k) : k ≠ Pubkey.zero := History.pool_real was.1 was.2.2.2.1

/-- A pool stays a pool, with its rules, and never loses its last share. -/
theorem stays {es : List TxEntry} (was : Pooled poolsDep core c k) (path : HistoryPath (EntryStep poolsDep) c es c') :
    IsRecord (c'.acctOrEmpty k) poolsDep.progId Pool.size Pool.marker ∧
    poolAt c' k = { poolAt c k with totalShares := (poolAt c' k).totalShares } ∧ 0 < shares c' k := by
  obtain ⟨is, rules, many⟩ := History.poolRulesStay poolsDep c c' es k was.1 path was.2.2.2.1
  have some_ : (poolAt c k).totalShares ≠ 0 := fun zero =>
    absurd was.2.2.2.2.2.2 (by
      unfold shares
      rw [zero]
      decide)
  exact ⟨is, rules, Nat.lt_of_lt_of_le (by decide) (UInt64.le_iff_toNat_le.mp (many some_))⟩

/-- What is behind a pool does not depend on the number of its shares. -/
theorem behind_after (rules : poolAt c' k = { poolAt c k with totalShares := (poolAt c' k).totalShares }) :
    behind core c' k = backing core (poolAt c k) k c' := by
  unfold behind
  rw [rules]
  rfl

theorem noLess_of (some_ : 0 < shares c' k) (fewer : shares c' k ≤ shares c k)
    (more : behind core c k ≤ behind core c' k) : NoLess core c c' k :=
  ⟨some_, Nat.mul_le_mul more fewer⟩

theorem noLess_refl (some_ : 0 < shares c k) : NoLess core c c k := ⟨some_, Nat.le_refl _⟩

theorem noLess_trans (first : NoLess core a b k) (second : NoLess core b c k) : NoLess core a c k := by
  obtain ⟨mid, one⟩ := first
  obtain ⟨last, two⟩ := second
  refine ⟨last, Nat.le_of_mul_le_mul_right ?_ mid⟩
  calc behind core a k * shares c k * shares b k
      = behind core a k * shares b k * shares c k := Nat.mul_right_comm ..
    _ ≤ behind core b k * shares a k * shares c k := Nat.mul_le_mul_right _ one
    _ = behind core b k * shares c k * shares a k := Nat.mul_right_comm ..
    _ ≤ behind core c k * shares b k * shares a k := Nat.mul_le_mul_right _ two
    _ = behind core c k * shares a k * shares b k := Nat.mul_right_comm ..

/-- Both programs see a step as a path of their own history. -/
theorem forUs {e : TxEntry} {runs : List CoreRun} (step : Step poolsDep core c e runs c') :
    ∃ es, HistoryPath (EntryStep poolsDep) c es c' := by
  cases step with
  | crossMarginBuffer run => exact ⟨_, .entry run.step (.nil _)⟩
  | core _ _ path => exact ⟨_, path⟩
  | third run => exact ⟨_, .entry run (.nil _)⟩

theorem core_reached {runs : List CoreRun} (reached : Reached Percolator.Core.program core c)
    (path : CoreRuns core c runs c') : Reached Percolator.Core.program core c' := by
  induction path with
  | nil => exact reached
  | core run _ ih => exact ih (reached_then reached (.entry run (.nil _)))
  | other run _ ih => exact ih (reached_then reached (.entry run (.nil _)))

theorem forCore {e : TxEntry} {runs : List CoreRun} (step : Step poolsDep core c e runs c') : CoreRuns core c runs c' :=
    by
  cases step with
  | crossMarginBuffer _ path => exact path
  | core run => exact .core run (.nil _)
  | third _ run => exact .other run (.nil _)

theorem pooled_then {es : List TxEntry} (was : Pooled poolsDep core c k)
    (path : HistoryPath (EntryStep poolsDep) c es c') (reached : Reached Percolator.Core.program core c') :
    Pooled poolsDep core c' k ∧ poolAt c' k = { poolAt c k with totalShares := (poolAt c' k).totalShares } := by
  obtain ⟨record, rules, some_⟩ := stays was path
  obtain ⟨⟨entry, ne, c₀, history, fresh, before⟩, -, apart, -, names, only, -⟩ := was
  refine ⟨⟨⟨entry, ne, c₀, _, fresh, path_append before path⟩, reached, apart, record, ?_, only, some_⟩, rules⟩
  rw [rules]
  exact names

/-- The pool signs no instruction from outside: only this program signs for it. -/
theorem outside_unsigned {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (only : OnlyItSigns poolsDep k)
    (run : EntryStep poolsDep c (.ours metas sg data calls) c') : k ∉ sg := fun by_ => by
  obtain ⟨off, -, outside, -⟩ := only
  rcases run.signed k by_ with ⟨-, on⟩ | ⟨signs, -⟩
  · exact on off
  · exact outside signs

theorem shares_of_data (same : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : shares c' k = shares c k := by
  unfold shares poolAt
  rw [same]

/-- Without a call of the pool's Core no share is added. -/
theorem noMore {es : List TxEntry} (was : Pooled poolsDep core c k)
    (path : HistoryPath (EntryStep poolsDep) c es c')
    (none : ∀ metas sg data calls, .ours metas sg data calls ∈ es → ∀ call ∈ calls, ¬ call.programIs core.progId) :
    shares c' k ≤ shares c k := by
  -- `Pooled` speaks of Core's history too, which this path does not follow
  have one : ∀ {a b : Chain} {e : TxEntry}, Reached BufferPoolsModule.dispatch poolsDep a →
      IsRecord (a.acctOrEmpty k) poolsDep.progId Pool.size Pool.marker → (poolAt a k).percolatorProg = core.progId →
      (∀ metas sg data calls, .ours metas sg data calls = e → ∀ call ∈ calls, ¬ call.programIs core.progId) →
      EntryStep poolsDep a e b → shares b k ≤ shares a k := by
    intro a b e reached record names silent run
    cases e with
    | other p =>
      exact Nat.le_of_eq (shares_of_data (other_data reached.2.1 run k record.2.1).2.1)
    | ours metas sg data calls =>
      have unsigned := outside_unsigned was.2.2.2.2.2.1 run
      obtain ⟨op, d, ok, -, rfl, pid, rfl, rfl, rfl⟩ := attempt_of reached.1 (entryStepWhere_true.mpr run)
      rcases on_pool d ok (pid ▸ record) unsigned with ⟨x, done, same, rfl⟩ | ⟨x, done, same, rfl⟩ | ⟨fewer, -⟩ | same
      · obtain ⟨-, made, calls, asked⟩ := DepositPromises.asks x done
        have core_ : x.core.key = core.progId := by
          rw [← names, ← same.chain]
          exact (DepositPromises.did x done).1.1.2.2.2.2.2.2.1.2.2.2.2.1.symm
        exact absurd (core_ ▸ asked.1) (silent _ _ _ _ rfl made (by
            rw [← same.calls, calls]
            exact .head _))
      · obtain ⟨-, fewer, -, now⟩ := WithdrawPromises.poolHasFewer x done
        rw [← same.chain, ← same.committed]
        have stays : x.committed.acctOrEmpty x.pool.key = x.after.acctOrEmpty x.pool.key :=
          (x.after_survivor done now.1).symm
        unfold shares poolAt
        rw [stays]
        exact Nat.le_of_add_right_le (Nat.le_of_eq fewer)
      · exact fewer
      · refine Nat.le_of_eq (shares_of_data (same k ?_).2)
        rw [record.2.2.1]
        decide
  have all : ∀ {a b : Chain} {fs : List TxEntry}, HistoryPath (EntryStep poolsDep) a fs b →
      (∃ before, HistoryPath (EntryStep poolsDep) c before a) →
      (∀ metas sg data calls, .ours metas sg data calls ∈ fs → ∀ call ∈ calls, ¬ call.programIs core.progId) →
      shares b k ≤ shares a k := by
    intro a b fs path
    have here : ∀ {a : Chain}, (∃ before, HistoryPath (EntryStep poolsDep) c before a) →
        Reached BufferPoolsModule.dispatch poolsDep a ∧
            IsRecord (a.acctOrEmpty k) poolsDep.progId Pool.size Pool.marker ∧
        (poolAt a k).percolatorProg = core.progId := by
      rintro a ⟨before, first⟩
      obtain ⟨record, rules, -⟩ := stays was first
      obtain ⟨⟨entry, ne, c₀, history, fresh, start⟩, -, -, -, names, -⟩ := was
      refine ⟨⟨entry, ne, c₀, _, fresh, path_append start first⟩, record, ?_⟩
      rw [rules]
      exact names
    induction path with
    | nil => exact fun _ _ => Nat.le_refl _
    | entry run _ ih =>
      intro from_ silent
      obtain ⟨reached, record, names⟩ := here from_
      refine Nat.le_trans (ih ?_ fun _ _ _ _ m => silent _ _ _ _ (.tail _ m))
        (one reached record names (fun _ _ _ _ eq => silent _ _ _ _ (by
            rw [eq]
            exact .head _)) run)
      obtain ⟨before, first⟩ := from_
      exact ⟨_, path_append first (.entry run (.nil _))⟩
    | reap _ ih =>
      intro from_ silent
      obtain ⟨reached, record, -⟩ := here from_
      have next := path_append from_.choose_spec (.reap (.nil _))
      refine Nat.le_trans (ih ⟨_, next⟩ silent) (Nat.le_of_eq (shares_of_data ?_))
      exact ((quiet_reap reached.2.1).stays k record.2.1 record.1).2.1
    | time slot accts _ ih =>
      intro from_ silent
      have next := path_append from_.choose_spec (.time slot accts (.nil _))
      refine Nat.le_trans (ih ⟨_, next⟩ silent) (Nat.le_of_eq (shares_of_data ?_))
      unfold Chain.acctOrEmpty
      rw [accts]
  exact all path ⟨_, .nil _⟩ none

open Classical in
/-- What lies in the market for the pool `p` at `k`: like `backing`, without what is lent. -/
noncomputable def cash (core : Deployment) (p : Pool) (k : Pubkey) (c : Chain) : Nat :=
  if ¬ PairedWith core p k c then 0
  else if p.poolKind = 0 then (marketAt c p.market).crossMarginBuffer.toNat else (marketAt c
      p.market).bankruptcyBuffer.toNat

theorem cash_paired {p : Pool} (is : PairedWith core p k c) : cash core p k c =
    if p.poolKind = 0 then (marketAt c p.market).crossMarginBuffer.toNat else (marketAt c
        p.market).bankruptcyBuffer.toNat :=
  ite_eq_right (not_not_intro is)

/-- Neither the value of a share falls nor the cash behind it. -/
def Keeps (core : Deployment) (c c' : Chain) (k : Pubkey) : Prop := NoLess core c c' k ∧
  cash core (poolAt c k) k c * shares c' k ≤ cash core (poolAt c k) k c' * shares c k

/-- If only empty accounts and lamports change, the money behind the pool stays. -/
theorem keeps_data (was : Pooled poolsDep core c k) (same : DataStays c c') : Keeps core c c' k := by
  have pool := (same k (by
      rw [was.2.2.2.1.2.2.1]
      decide)).2
  have rules : poolAt c' k = poolAt c k := congrArg Pool.readBytes pool
  have equal := shares_of_data pool
  suffices more : backing core (poolAt c k) k c ≤ backing core (poolAt c k) k c' ∧
      cash core (poolAt c k) k c ≤ cash core (poolAt c k) k c' by
    refine ⟨noLess_of (equal ▸ was.2.2.2.2.2.2) (Nat.le_of_eq equal) ?_, Nat.mul_le_mul more.2 (Nat.le_of_eq equal)⟩
    unfold behind
    rw [rules]
    exact more.1
  by_cases is : PairedWith core (poolAt c k) k c
  · obtain ⟨owner, data⟩ := same (poolAt c k).market (by
      rw [is.1.2.1]
      decide)
    have market : marketAt c' (poolAt c k).market = marketAt c (poolAt c k).market := congrArg Rec.Market.readBytes data
    have still : PairedWith core (poolAt c k) k c' := by
      unfold PairedWith MarketOf at is ⊢
      rw [market, owner, data]
      exact is
    rw [backing_paired is, backing_paired still, cash_paired is, cash_paired still, market]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · rw [backing_unpaired is, cash, ite_eq_left is]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- What a market has lent of this kind of money. A bankruptcy buffer lends nothing. -/
def lent (kind : PoolKind) (m : Rec.Market) : Nat :=
  match kind with | .crossMarginBuffer => m.crossMarginLent.toNat | .bankruptcyBuffer => 0

/-- The pool's market after a payment that changed only the cash: it is still the pool's, and what is behind the pool is
    the cash and, for cross-margin buffer, what was lent before. -/
theorem backing_cash {p : Pool} {kind : PoolKind} (byte : p.poolKind = 0 ↔ kind = .crossMarginBuffer)
    (is : PairedWith core p k c)
    (still : MarketOf c' core.progId p.dex p.market)
    (only : OnlyCashChanges kind (marketAt c p.market) (marketAt c' p.market)) :
    backing core p k c = cashIn kind (marketAt c p.market) + lent kind (marketAt c p.market) ∧
    backing core p k c' = cashIn kind (marketAt c' p.market) + lent kind (marketAt c p.market) ∧
    cash core p k c = cashIn kind (marketAt c p.market) ∧ cash core p k c' = cashIn kind (marketAt c' p.market) := by
  have paired : PairedWith core p k c' := by
    refine ⟨still, ?_, ?_⟩
    · cases kind
      all_goals exact (congrArg Rec.Market.marketId only).trans is.2.1
    · have key := is.2.2
      cases kind
      all_goals
        rw [only]
        exact key
  rw [backing_paired is, backing_paired paired, cash_paired is, cash_paired paired]
  cases kind
  · simp only [byte.mpr rfl, ite_true]
    have new : marketAt c' p.market =
        { marketAt c p.market with crossMarginBuffer := (marketAt c' p.market).crossMarginBuffer } := only
    have same : (marketAt c' p.market).crossMarginLent = (marketAt c p.market).crossMarginLent :=
      (congrArg Rec.Market.crossMarginLent new).trans rfl
    exact ⟨rfl, congrArg (fun x : UInt64 => (marketAt c' p.market).crossMarginBuffer.toNat + x.toNat) same, rfl, rfl⟩
  · have other : p.poolKind ≠ 0 := fun zero => PoolKind.noConfusion (byte.mp zero)
    simp only [other, ite_false]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_unpaired (some_ : 0 < shares c' k) (not : ¬ PairedWith core (poolAt c k) k c) : Keeps core c c' k := by
  refine ⟨⟨some_, ?_⟩, ?_⟩
  · unfold behind
    rw [backing_unpaired not, Nat.zero_mul]
    exact Nat.zero_le _
  · rw [cash, ite_eq_left not, Nat.zero_mul]
    exact Nat.zero_le _

theorem withdraw_keeps {kind : PoolKind} (e : Withdraw kind) (ok : e.ok)
    (was : Pooled poolsDep core e.c e.pool.key) (real : Deployed core.progId core.entrypoint e.cpi e.linked)
    (rules : poolAt e.committed e.pool.key =
      { poolAt e.c e.pool.key with totalShares := (poolAt e.committed e.pool.key).totalShares })
    (some_ : 0 < shares e.committed e.pool.key) : Keeps core e.c e.committed e.pool.key := by
  by_cases is : PairedWith core (poolAt e.c e.pool.key) e.pool.key e.c
  · obtain ⟨-, -, -, -, -, -, -, -, market, dex, -, names, -, byte, -⟩ := (WithdrawPromises.did e ok).1.1
    have core_ : e.core.key = core.progId := names.symm.trans was.2.2.2.2.1
    have deployed : e.CoreIsDeployed := by
      unfold Withdraw.CoreIsDeployed
      rw [core_, ← was.2.1.1]
      exact real
    obtain ⟨-, cash, only, -⟩ := WithdrawArrives.payoutArrives e ok deployed
    have still := WithdrawArrives.marketStays e ok deployed
    have named : marketAt e.c e.pool.before.market = e.mkt.before := by
      rw [market]
      rfl
    rw [← market] at cash only still
    rw [← dex, core_] at still
    obtain ⟨before, after, lies, now_⟩ := backing_cash (kind := kind) (by
      change e.pool.before.poolKind = 0 ↔ _
      rw [byte]
      cases kind
      all_goals simp [PoolKind.byte]) is still (by
      rw [show marketAt e.c (poolAt e.c e.pool.key).market = e.mkt.before from named]
      exact only)
    have old : cashIn kind (marketAt e.c e.pool.before.market) = e.cash := by
      rw [named]
      rfl
    obtain ⟨-, fewer, -, now⟩ := WithdrawPromises.poolHasFewer e ok
    have shares_ : shares e.committed e.pool.key + e.shares = shares e.c e.pool.key := by
      have stays : e.committed.acctOrEmpty e.pool.key = e.after.acctOrEmpty e.pool.key :=
        (e.after_survivor ok now.1).symm
      unfold shares poolAt
      rw [stays]
      exact fewer
    obtain ⟨-, fair⟩ := WithdrawPromises.othersDoNotLose e ok
    have fair : e.cash * shares e.committed e.pool.key ≤
        cashIn kind (marketAt e.committed e.pool.before.market) * shares e.c e.pool.key := by
      have left : e.total - e.shares = shares e.committed e.pool.key := Nat.sub_eq_of_eq_add shares_.symm
      have rest : e.cash - e.payout = cashIn kind (marketAt e.committed e.pool.before.market) :=
        Nat.sub_eq_of_eq_add cash.symm
      rw [left, rest] at fair
      exact fair
    refine ⟨⟨some_, ?_⟩, ?_⟩
    case refine_2 =>
      rw [lies, now_, show marketAt e.c (poolAt e.c e.pool.key).market = e.mkt.before from named]
      exact fair
    rw [behind_after rules]
    unfold behind
    have before : backing core (poolAt e.c e.pool.key) e.pool.key e.c = e.cash + _ := old ▸ before
    have after : backing core (poolAt e.c e.pool.key) e.pool.key e.committed = _ := after
    rw [before, after, Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add fair (Nat.mul_le_mul_left _ (Nat.le_of_add_right_le (Nat.le_of_eq shares_)))
  · exact keeps_unpaired some_ is

theorem deposit_keeps (e : Deposit) (ok : e.ok)
    (was : Pooled poolsDep core e.c e.pool.key) (real : Deployed core.progId core.entrypoint e.cpi e.linked)
    (rules : poolAt e.committed e.pool.key =
      { poolAt e.c e.pool.key with totalShares := (poolAt e.committed e.pool.key).totalShares })
    (some_ : 0 < shares e.committed e.pool.key) : Keeps core e.c e.committed e.pool.key := by
  by_cases is : PairedWith core (poolAt e.c e.pool.key) e.pool.key e.c
  · obtain ⟨⟨-, -, -, -, -, -, ⟨-, dex, market, -, names, -⟩, -⟩, ⟨-, -, -, unlent⟩, -⟩ :=
      (DepositPromises.did e ok).1
    have core_ : e.core.key = core.progId := names.symm.trans was.2.2.2.2.1
    have deployed : e.CoreIsDeployed := by
      unfold Deposit.CoreIsDeployed
      rw [core_, ← was.2.1.1]
      exact real
    have still := DepositArrives.marketStays e ok deployed
    obtain ⟨-, -, cash, only⟩ := DepositArrives.moneyArrives e ok deployed
    unfold Deposit.kind at cash only
    have named : marketAt e.c e.pool.before.market = e.mkt.before := by
      rw [market]
      rfl
    rw [← market] at cash only still
    rw [← dex, core_] at still
    obtain ⟨before, after, lies, now_⟩ := backing_cash
      (kind := if e.pool.before.poolKind = 0 then .crossMarginBuffer else .bankruptcyBuffer) (by
      change e.pool.before.poolKind = 0 ↔ _
      by_cases zero : e.pool.before.poolKind = 0
      · simp only [zero, ite_true]
      · simp only [zero, ite_false, reduceCtorEq]) is still (by
        rw [show marketAt e.c (poolAt e.c e.pool.key).market = e.mkt.before from named]
        exact only)
    have none : lent (if e.pool.before.poolKind = 0 then .crossMarginBuffer else .bankruptcyBuffer) e.mkt.before =
        0 := by
      by_cases zero : e.pool.before.poolKind = 0
      · rw [ite_eq_left zero]
        exact congrArg UInt64.toNat (unlent zero)
      · rw [ite_eq_right zero]
        rfl
    have old : cashIn (if e.pool.before.poolKind = 0 then .crossMarginBuffer else .bankruptcyBuffer) e.mkt.before =
        e.cash := by
      unfold Deposit.cash
      by_cases zero : e.pool.before.poolKind = 0
      · simp only [zero, ite_true]
        rfl
      · simp only [zero, ite_false]
        rfl
    obtain ⟨-, total, -, now⟩ := DepositPromises.pool_has_more e ok
    have shares_ : shares e.committed e.pool.key = e.newTotal := by
      have stays : e.committed.acctOrEmpty e.pool.key = e.after.acctOrEmpty e.pool.key :=
        (e.after_survivor ok now.1).symm
      unfold shares poolAt
      rw [stays]
      exact total
    have fair := ((DepositPromises.only_rounding e ok).2.2 (Nat.ne_of_gt was.2.2.2.2.2.2)).1
    refine ⟨⟨some_, ?_⟩, ?_⟩
    case refine_2 =>
      rw [lies, now_, show marketAt e.c (poolAt e.c e.pool.key).market = e.mkt.before from named, old, shares_]
      change e.cash * _ ≤ cashIn _ (marketAt e.committed e.pool.before.market) * e.total
      rw [cash]
      exact fair
    rw [behind_after rules]
    unfold behind
    rw [before, after, show marketAt e.c (poolAt e.c e.pool.key).market = e.mkt.before from named, none, old, shares_]
    change e.cash * _ ≤ (cashIn _ (marketAt e.committed e.pool.before.market) + 0) * e.total
    rw [cash]
    exact fair
  · exact keeps_unpaired some_ is

/-- One instruction of this program: a share keeps its value and its cash, or no share is added and the pool signs no
    call. -/
theorem moves {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (was : Pooled poolsDep core c k)
    (run : EntryStepWhere poolsDep (Deployed core.progId core.entrypoint) c (.ours metas sg data calls) c') :
    Keeps core c c' k ∨
    (shares c' k ≤ shares c k ∧ ∀ call ∈ calls, ∀ writable, ¬ call.hasAccount k writable true) := by
  have unsigned := outside_unsigned was.2.2.2.2.2.1 run.step
  have alive := stays was (.entry run.step (.nil _))
  obtain ⟨op, d, ok, real, rfl, pid, rfl, rfl, rfl⟩ := attempt_of was.1.1 run
  rcases on_pool d ok (pid ▸ was.2.2.2.1) unsigned with
    ⟨x, done, same, rfl⟩ | ⟨x, done, same, rfl⟩ | ⟨fewer, silent⟩ | same
  · rw [← same.chain] at was alive ⊢
    rw [← same.committed] at alive ⊢
    exact .inl (deposit_keeps x done was (by
        rw [same.cpi, same.linked]
        exact real) alive.2.1 alive.2.2)
  · rw [← same.chain] at was alive ⊢
    rw [← same.committed] at alive ⊢
    exact .inl (withdraw_keeps x done was (by
        rw [same.cpi, same.linked]
        exact real) alive.2.1 alive.2.2)
  · exact .inr ⟨fewer, silent⟩
  · exact .inl (keeps_data was same)

/-- In every step a share keeps its value and its cash, or no share is added and no instruction of Core in it is signed
    by the pool. For both kinds of pool. -/
theorem either {e : TxEntry} {runs : List CoreRun} (was : Pooled poolsDep core c k)
    (step : Step poolsDep core c e runs c') :
    Keeps core c c' k ∨ (shares c' k ≤ shares c k ∧ ∀ r ∈ runs, k ∉ r.signers) := by
  have only : poolsDep.isProgPda k := was.2.2.2.2.2.1.2.1
  cases step with
  | crossMarginBuffer run _ signed =>
    refine (moves was run).imp id fun ⟨fewer, silent⟩ => ⟨fewer, fun r m by_ => ?_⟩
    obtain ⟨call, made, w, has⟩ := signed r m k by_ only
    exact silent call made w has
  | core run unsigned path once =>
    refine .inr ⟨noMore was path once, fun r m by_ => ?_⟩
    rw [List.mem_singleton.mp m] at by_
    exact unsigned k by_ only
  | third run =>
    refine .inr ⟨noMore was (.entry run (.nil _)) fun _ _ _ _ m => ?_, fun r m => nomatch m⟩
    cases List.mem_singleton.mp m

theorem bankruptcyBufferFallsOnlyByLosses : BankruptcyBufferFallsOnlyByLosses := by
  intro poolsDep core k c c' e runs was kind step
  refine (either was step).imp (·.1) fun ⟨fewer, unsigned⟩ => ⟨fewer, ?_⟩
  obtain ⟨es, path⟩ := forUs step
  rw [behind_after (stays was path).2.1]
  exact bankruptcyBuffer_runs was.2.1 (forCore step) kind (real was) unsigned

/-- Time and the removal of empty accounts. -/
theorem noLess_quiet (was : Pooled poolsDep core c k) (path : HistoryPath (EntryStep poolsDep) c [] c')
    (quiet : Quiet core.progId c c') : NoLess core c c' k := by
  obtain ⟨-, rules, some_⟩ := stays was path
  refine noLess_of some_ (noMore was path fun _ _ _ _ m => nomatch m) ?_
  rw [behind_after rules]
  exact backing_quiet was.2.1 quiet

theorem bankruptcyBufferNeverFallsOtherwise : BankruptcyBufferNeverFallsOtherwise := by
  intro poolsDep core k c c' es was kind path
  induction path with
  | nil => exact noLess_refl was.2.2.2.2.2.2
  | entry step _ ih =>
    obtain ⟨runs, step, keeps⟩ := step
    obtain ⟨es, ours⟩ := forUs step
    obtain ⟨now, rules⟩ := pooled_then was ours (core_reached was.2.1 (forCore step))
    refine noLess_trans ?_ (ih now (by
        rw [rules]
        exact kind))
    rcases either was step with done | ⟨fewer, unsigned⟩
    · exact done.1
    · refine noLess_of now.2.2.2.2.2.2 fewer ?_
      rw [behind_after rules]
      exact keeps_runs was.2.1 (forCore step) fun r m => keeps r m (unsigned r m)
  | reap _ ih =>
    obtain ⟨now, rules⟩ := pooled_then was (.reap (.nil _)) (reached_then was.2.1 (.reap (.nil _)))
    exact noLess_trans (noLess_quiet was (.reap (.nil _)) (quiet_reap was.2.1.2.1))
      (ih now (by
          rw [rules]
          exact kind))
  | time slot accts _ ih =>
    obtain ⟨now, rules⟩ := pooled_then was (.time slot accts (.nil _))
      (reached_then was.2.1 (.time slot accts (.nil _)))
    exact noLess_trans (noLess_quiet was (.time slot accts (.nil _)) (quiet_time accts))
      (ih now (by
          rw [rules]
          exact kind))

end Percolator.BufferPools.Proofs.ShareBankruptcyBuffer

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.ShareBankruptcyBuffer."
