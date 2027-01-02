import Percolator.Core.Audit.BooksClose
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.MarketStep

/-!
# Markets along a history

With `MarketOpStep` for every row, every market has one of the three statuses (`reached_statuses`) and sentence 2d of
the never page holds (`aMarketStaysUntilItHasEnded`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never

/-- Another program leaves every market as it is, and makes none. -/
theorem marketsLast_other {dep : Deployment} {c c' : Chain} {p : Pubkey} (ours : dep.progId ≠ Pubkey.zero)
    (statuses : Statuses c dep.progId) (step : EntryStep dep c (.other p) c') : MarketsLast dep.progId c c' := by
  refine ⟨fun dex k is => .inl ?_, fun dex k is => .inl ?_, fun dex k is _ => ?_⟩
  rotate_left 2
  · have same : marketAt c' k = marketAt c k := by
      unfold marketAt
      rw [(other_data ours step k is.1).2.1]
    exact .inl (same ▸ ⟨rfl, rfl, rfl, rfl, fun _ => UInt64.le_refl _⟩)
  · obtain ⟨owner, data, -⟩ := other_data ours step k is.1
    have same : marketAt c' k = marketAt c k := by
      unfold marketAt
      rw [data]
    refine ⟨?_, same ▸ rfl, same ▸ UInt8.le_refl _, same ▸ statuses dex k is⟩
    unfold MarketOf Audit.marketAt at is ⊢
    rwa [owner, data]
  · obtain ⟨owner, data⟩ := other_records ours step dex k (.inl is)
    unfold MarketOf Audit.marketAt at is ⊢
    rwa [owner, data] at is

theorem statuses_after {pid : Pubkey} {c c' : Chain} (last : MarketsLast pid c c') :
    Statuses c' pid := by
  intro dex k is
  rcases last.opens dex k is with was | new
  · rcases last.stays dex k was with ⟨-, -, -, small⟩ | ⟨-, gone⟩
    · exact small
    · have size := is.2.1
      rw [gone] at size
      exact absurd size (by decide)
  · rw [new]
    decide

/-- What one step of any kind does with the markets. -/
theorem marketsLast_entry (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op) {dep : Deployment}
    {a b : Chain} {e : TxEntry} (start : Reached Percolator.Core.program dep a) (statuses : Statuses a dep.progId)
    (one : EntryStep dep a e b) : MarketsLast dep.progId a b := by
  have ours : dep.progId ≠ Pubkey.zero := start.2.1
  cases e with
  | other p => exact marketsLast_other ours statuses one
  | ours metas sg data calls =>
    have entry : dep.entrypoint = Percolator.Core.program := start.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    exact each _ listed dep a b metas sg data calls start (reached_numbered opsStep start)
      (reached_sane opsStep start).2 statuses rfl one

theorem reached_statuses (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op) {dep : Deployment}
    {c : Chain} (reached : Reached Percolator.Core.program dep c) : Statuses c dep.progId := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  have start : Reached Percolator.Core.program dep c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  have statuses : Statuses c₀ dep.progId := fun d k is => absurd is.1 (fresh.unowned k)
  clear entry ne fresh
  induction path with
  | nil => exact statuses
  | @entry a b _ e rest one _ ih =>
    refine ih ?_ (statuses_after (marketsLast_entry each start statuses one))
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩
  | @reap a _ _ _ ih =>
    have kept : Statuses (reapZeroLamportAccounts a) dep.progId := by
      intro d k is
      have same : (reapZeroLamportAccounts a).acctOrEmpty k = a.acctOrEmpty k := by
        have size := is.2.1
        revert size
        unfold Chain.acctOrEmpty reapZeroLamportAccounts
        cases get : a.accts k with
        | none => simp [get]
        | some acct =>
          by_cases empty : acct.lamports = 0
          · intro size
            simp [get, empty] at size
            exact absurd size (by decide)
          · simp [get, empty]
      have was : MarketOf a dep.progId d k := by
        unfold MarketOf Audit.marketAt at is ⊢
        rwa [same] at is
      have view : marketAt (reapZeroLamportAccounts a) k = marketAt a k := by
        unfold marketAt
        rw [same]
      exact view ▸ statuses d k was
    refine ih ?_ kept
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩
  | @time a b _ _ slot accts _ ih =>
    have same : ∀ k, b.acctOrEmpty k = a.acctOrEmpty k := fun k => by
      unfold Chain.acctOrEmpty
      rw [accts]
    have kept : Statuses b dep.progId := by
      intro d k is
      have was : MarketOf a dep.progId d k := by
        unfold MarketOf Audit.marketAt at is ⊢
        rwa [same] at is
      have view : marketAt b k = marketAt a k := by
        unfold marketAt
        rw [same]
      exact view ▸ statuses d k was
    refine ih ?_ kept
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.time slot accts (.nil _))⟩

/-! ### The date of the wind-down -/

/-- A wind-down that has started is dated, not later than now. -/
def NotAhead (c : Chain) (pid : Pubkey) : Prop :=
  ∀ dex k, MarketOf c pid dex k → (marketAt c k).status = STATUS_WINDDOWN → (marketAt c k).windDownSlot ≤ c.slot

theorem view_of_accounts {a b : Chain} (same : ∀ k, b.acctOrEmpty k = a.acctOrEmpty k) (pid dex k : Pubkey) :
    marketAt b k = marketAt a k ∧ (MarketOf b pid dex k ↔ MarketOf a pid dex k) := by
  have view : marketAt b k = marketAt a k := by
    unfold marketAt
    rw [same]
  unfold MarketOf
  rw [view, same]
  exact ⟨rfl, Iff.rfl⟩

/-- A market that is still one after the removal of empty accounts is the account that it was. -/
theorem reap_view {a : Chain} {pid dex k : Pubkey} (is : MarketOf (reapZeroLamportAccounts a) pid dex k) :
    marketAt (reapZeroLamportAccounts a) k = marketAt a k ∧ MarketOf a pid dex k := by
  have same : (reapZeroLamportAccounts a).acctOrEmpty k = a.acctOrEmpty k := by
    have size := is.2.1
    revert size
    unfold Chain.acctOrEmpty reapZeroLamportAccounts
    cases get : a.accts k with
    | none => simp [get]
    | some acct =>
      by_cases empty : acct.lamports = 0
      · intro size
        simp [get, empty] at size
        exact absurd size (by decide)
      · simp [get, empty]
  have view : marketAt (reapZeroLamportAccounts a) k = marketAt a k := by
    unfold marketAt
    rw [same]
  unfold MarketOf at is ⊢
  rw [view, same] at is
  exact ⟨view, is⟩

theorem reached_notAhead (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op) {dep : Deployment}
    {c : Chain} (reached : Reached Percolator.Core.program dep c) : NotAhead c dep.progId := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  have start : Reached Percolator.Core.program dep c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  have dated : NotAhead c₀ dep.progId := fun d k is => absurd is.1 (fresh.unowned k)
  clear entry ne fresh
  induction path with
  | nil => exact dated
  | @entry a b _ e rest one _ ih =>
    have last := marketsLast_entry each start (reached_statuses each start) one
    refine ih ?_ fun d k is winding => ?_
    · obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
      exact ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩
    rcases last.opens d k is with was | new
    · rw [one.slot_eq]
      rcases last.dated d k was is with ⟨status, date, -⟩ | ⟨-, -, date⟩ | ⟨-, resolved, -⟩
      · rw [date]
        exact dated d k was (status.symm.trans winding)
      · rw [date]
        exact UInt64.le_refl _
      · exact absurd (winding.symm.trans resolved) (by decide)
    · exact absurd (new.symm.trans winding) (by decide)
  | @reap a _ _ _ ih =>
    refine ih ?_ fun d k is winding => ?_
    · obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
      exact ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩
    obtain ⟨view, was⟩ := reap_view is
    rw [view] at winding ⊢
    exact dated d k was winding
  | @time a b _ _ slot accts _ ih =>
    refine ih ?_ fun d k is winding => ?_
    · obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
      exact ⟨entry, ne, c₀, _, fresh, path_append before (.time slot accts (.nil _))⟩
    obtain ⟨view, was⟩ := view_of_accounts (a := a) (b := b) (fun k => by
      unfold Chain.acctOrEmpty
      rw [accts]) dep.progId d k
    rw [view] at winding ⊢
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp (dated d k (was.mp is) winding)) slot)

/-- What is known of a market that was active at `start`, later on. -/
def Passed (start : UInt64) (x : Chain) (m : Rec.Market) : Prop :=
  m.status = STATUS_ACTIVE ∨ (m.status = STATUS_WINDDOWN ∧ start.toNat ≤ m.windDownSlot.toNat) ∨
  (m.status = STATUS_RESOLVED ∧ start.toNat < x.slot.toNat)

/-- **Sentence 2e of the never page.** -/
theorem aMarketDoesNotEndInAMoment (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op) :
    AMarketDoesNotEndInAMoment := by
  intro dep dex k c c' es reached was active path is same resolved
  have numbered := reached_numbered opsStep reached
  obtain ⟨live, below, -⟩ := numbered.markets dex k was
  let id := (marketAt c k).marketId
  let Inv (x : Chain) : Prop := c.slot.toNat ≤ x.slot.toNat ∧ LiveDex x dep.progId dex ∧
    id < (dexAt x dex).nextMarketId ∧
    (MarketOf x dep.progId dex k → id < (marketAt x k).marketId ∨
      ((marketAt x k).marketId = id ∧ Passed c.slot x (marketAt x k)))
  have walk : ∀ {a b : Chain} {es : List TxEntry}, HistoryPath (EntryStep dep) a es b →
      Reached Percolator.Core.program dep a → Inv a → Inv b := by
    intro a b es path
    induction path with
    | nil => exact fun _ inv => inv
    | @entry a b _ e rest one _ ih =>
      intro reached ⟨slot, live, below, market⟩
      have numbered := reached_numbered opsStep reached
      have step : Step dep.progId a b := by
        cases e with
        | ours metas sg data calls =>
          exact (opsStep dep a b metas sg data calls reached numbered (reached_sane opsStep reached).2 one).1
        | other p => exact other_step reached.2.1 one
      have last := marketsLast_entry each reached (reached_statuses each reached) one
      refine ih (by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩) ?_
      obtain ⟨now, up⟩ := step.dexes dex live
      refine ⟨one.slot_eq ▸ slot, now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      rcases step.markets dex k is with ⟨old, rules⟩ | ⟨-, above, -⟩
      rotate_left 1
      · exact .inl (UInt64.lt_of_lt_of_le below above)
      rw [counters_number rules]
      refine (market old).imp_right fun ⟨number, passed⟩ => ⟨number, ?_⟩
      unfold Passed
      rw [one.slot_eq]
      rcases last.dated dex k old is with ⟨status, date, -⟩ | ⟨before, after, date⟩ | ⟨before, after, date, -⟩
      · rw [status, date]
        exact passed
      · refine .inr (.inl ⟨after, ?_⟩)
        rw [date]
        exact slot
      · refine .inr (.inr ⟨after, ?_⟩)
        rcases passed with h | ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd (before.symm.trans h) (by decide)
        · exact Nat.lt_of_le_of_lt h (UInt64.lt_iff_toNat_lt.mp date)
        · exact absurd (before.symm.trans h) (by decide)
    | @reap a _ _ _ ih =>
      intro reached ⟨slot, live, below, market⟩
      refine ih (by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩) ?_
      obtain ⟨now, up⟩ := (step_reap reached.2.1).dexes dex live
      refine ⟨slot, now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      obtain ⟨view, old⟩ := reap_view is
      rw [view]
      exact market old
    | @time a b _ _ later accts _ ih =>
      intro reached ⟨slot, live, below, market⟩
      refine ih (by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.time later accts (.nil _))⟩) ?_
      obtain ⟨now, up⟩ := (step_time (pid := dep.progId) accts).dexes dex live
      refine ⟨Nat.le_trans slot later, now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      obtain ⟨view, old⟩ := view_of_accounts (a := a) (b := b) (fun k => by
        unfold Chain.acctOrEmpty
        rw [accts]) dep.progId dex k
      rw [view]
      refine (market (old.mp is)).imp_right fun ⟨number, passed⟩ => ⟨number, ?_⟩
      exact passed.imp_right (Or.imp_right fun ⟨r, h⟩ => ⟨r, Nat.lt_of_lt_of_le h later⟩)
  have end_ := walk path reached ⟨Nat.le_refl _, live, below, fun _ => .inr ⟨rfl, .inl active⟩⟩
  rcases end_.2.2.2 is with later | ⟨-, h | ⟨h, -⟩ | ⟨-, h⟩⟩
  · rw [same] at later
    exact absurd later (UInt64.lt_irrefl _)
  · exact absurd (resolved.symm.trans h) (by decide)
  · exact absurd (resolved.symm.trans h) (by decide)
  · exact UInt64.lt_iff_toNat_lt.mpr h

/-- **Sentence 4 of the books page.** -/
theorem theRatioStays (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op) : Books.TheRatioStays := by
  intro dep dex k c c' reached was resolved ⟨es, path⟩ is same
  have numbered := reached_numbered opsStep reached
  obtain ⟨live, below, -⟩ := numbered.markets dex k was
  let Kept (m : Rec.Market) : Prop := m.status = STATUS_RESOLVED ∧
    m.resolvedNum = (marketAt c k).resolvedNum ∧ m.resolvedDen = (marketAt c k).resolvedDen
  have end_ := along opsStep (Inv := fun x => LiveDex x dep.progId dex ∧
      (marketAt c k).marketId < (dexAt x dex).nextMarketId ∧
      (MarketOf x dep.progId dex k → Kept (marketAt x k) ∨ (marketAt c k).marketId < (marketAt x k).marketId))
    path reached numbered ⟨live, below, fun _ => .inl ⟨resolved, rfl, rfl⟩⟩ (by
      intro a b reached _ step what ⟨live, below, market⟩
      obtain ⟨now, up⟩ := step.dexes dex live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      rcases step.markets dex k is with ⟨old, rules⟩ | ⟨-, above, -⟩
      rotate_left 1
      · exact .inr (UInt64.lt_of_lt_of_le below above)
      rw [counters_number rules]
      refine (market old).imp_left fun kept => ?_
      rcases what with quiet | ⟨metas, sg, data, calls, -, one⟩
      · have same : marketAt b k = marketAt a k := by
          unfold marketAt
          rw [quiet.data k old.1 is.1]
        exact same ▸ kept
      have last := marketsLast_entry each reached (reached_statuses each reached) one
      rcases last.dated dex k old is with ⟨status, -, num, den, -⟩ | ⟨active, -⟩ | ⟨winding, -⟩
      · exact ⟨status.trans kept.1, num.trans kept.2.1, den.trans kept.2.2⟩
      · exact absurd (active.symm.trans kept.1) (by decide)
      · exact absurd (winding.symm.trans kept.1) (by decide))
  rcases end_.2.2.2 is with kept | later
  · exact kept
  · rw [same] at later
    exact absurd later (UInt64.lt_irrefl _)

/-- **Sentence 2d of the never page.** -/
theorem aMarketStaysUntilItHasEnded (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op) :
    AMarketStaysUntilItHasEnded := by
  intro dep dex k c c' e next is
  obtain ⟨reached, -, one⟩ := next
  have last := marketsLast_entry each reached (reached_statuses each reached) one
  exact (last.stays dex k is).imp (fun h => h) id

end Percolator.Core.Proofs.Never
