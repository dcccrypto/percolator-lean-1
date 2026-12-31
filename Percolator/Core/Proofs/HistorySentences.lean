import Percolator.Core.Proofs.HistoryRun
import Percolator.Core.Proofs.OwnerOnlyStep

/-!
# Cross-margin buffer and portfolios over a history

Each sentence follows from `OpsStep` and one more fact about each call of this program. These facts are the lists
`OpsCrossMarginBuffer` and `OpsPortfolio`. `CrossMarginTotal.crossMarginBufferStays_ever` and
`Never.portfolioStays_ever` are the same two sentences with these facts proved.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never
open Percolator.Core.Audit.Positions (OnlySums)
open Percolator.Core.Audit.Headline (CrossMarginBufferStays crossMarginTotal)

/-! ### A market's cross-margin buffer -/

/-- Of a market that stays: the cross-margin buffer stays as far as the signers allow, and a resolved market stays
    resolved. -/
def OpsCrossMarginBuffer : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId →
  EntryStep dep c (.ours metas sg data calls) c' → ∀ d k, MarketOf c dep.progId d k → MarketOf c' dep.progId d k →
  (marketAt c' k).marketId = (marketAt c k).marketId →
  CrossMarginBufferStays sg (marketAt c k) (marketAt c' k) ∧
  ((marketAt c k).status = STATUS_RESOLVED → (marketAt c' k).status = STATUS_RESOLVED)

/-- **A market's cross-margin buffer falls only by its key**, over any history without that key's signature, also in a
    market that names no key: while the market is not resolved, what lies there and what is lent together do not fall.
    In a market that was resolved before, what lies there does not fall either, if it has a key. Resolving on the way
    writes off what is still lent, so over such a history this compares nothing. -/
theorem crossMarginBufferStays_over_history (ops : OpsStep) (crossMarginBacked : OpsCrossMarginBuffer) {dep :
    Deployment} {dex k : Pubkey}
    {c c' : Chain} {es : List TxEntry} (reached : Reached Percolator.Core.program dep c)
    (is : MarketOf c dep.progId dex k) (path : HistoryPath (EntryStep dep) c es c')
    (unsigned : (marketAt c k).crossMarginBufferAuth ≠ Pubkey.zero →
      ∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (marketAt c k).crossMarginBufferAuth ∉ sg)
    (still : MarketOf c' dep.progId dex k) (same : (marketAt c' k).marketId = (marketAt c k).marketId) :
    ((marketAt c' k).status ≠ STATUS_RESOLVED → crossMarginTotal (marketAt c k) ≤ crossMarginTotal (marketAt c' k)) ∧
    ((marketAt c k).status = STATUS_RESOLVED → (marketAt c k).crossMarginBufferAuth ≠ Pubkey.zero →
      (marketAt c k).crossMarginBuffer.toNat ≤ (marketAt c' k).crossMarginBuffer.toNat) := by
  have numbered := reached_numbered ops reached
  obtain ⟨live, below, -⟩ := numbered.markets dex k is
  have auth : ∀ x : Chain, (marketAt x k).crossMarginBufferAuth = (marketAt x k).crossMarginBufferAuth := fun _ => rfl
  have held := along ops (Inv := fun x => LiveDex x dep.progId dex ∧
      (marketAt c k).marketId < (dexAt x dex).nextMarketId ∧
      (MarketOf x dep.progId dex k → (OnlyMarketCounters (marketAt c k) (marketAt x k) ∧
          ((marketAt c k).status = STATUS_RESOLVED → (marketAt x k).status = STATUS_RESOLVED) ∧
          ((marketAt x k).status ≠ STATUS_RESOLVED →
              crossMarginTotal (marketAt c k) ≤ crossMarginTotal (marketAt x k)) ∧
          ((marketAt c k).status = STATUS_RESOLVED → (marketAt c k).crossMarginBufferAuth ≠ Pubkey.zero →
            (marketAt c k).crossMarginBuffer.toNat ≤ (marketAt x k).crossMarginBuffer.toNat)) ∨
        (marketAt c k).marketId < (marketAt x k).marketId))
    path reached numbered ⟨live, below, fun _ => .inl ⟨rfl, id, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩⟩ (by
      intro a b reachedA numbered step what ⟨live, below, market⟩
      obtain ⟨now, up⟩ := step.dexes dex live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun isB => ?_⟩
      rcases (step.markets dex k isB).symm with ⟨_, fresh, _⟩ | ⟨was, rules⟩
      · exact .inr (UInt64.lt_of_lt_of_le below fresh)
      rcases (market was).symm with later | ⟨kept, resolved, stays⟩
      · rw [counters_number rules]
        exact .inr later
      refine .inl ⟨counters_trans kept rules, ?_⟩
      rcases what with quiet | ⟨metas, sg, data, calls, inside, one⟩
      · have same : marketAt b k = marketAt a k := by
          unfold marketAt
          rw [quiet.data k was.1 isB.1]
        rw [same]
        exact ⟨resolved, stays⟩
      obtain ⟨money, mono⟩ := crossMarginBacked dep a b metas sg data calls reachedA numbered one dex k was isB
        (counters_number rules)
      have sameKey : (marketAt a k).crossMarginBufferAuth = (marketAt c k).crossMarginBufferAuth := by
        rw [auth, auth]
        have kept : OnlyMarketCounters (marketAt c k) (marketAt a k) := kept
        unfold OnlyMarketCounters at kept
        rw [kept]
      obtain ⟨open_, lying⟩ := money fun key => sameKey ▸ unsigned (sameKey ▸ key) _ _ _ _ inside
      exact ⟨fun r => mono (resolved r), fun un => Nat.le_trans (stays.1 fun r => un (mono r)) (open_ un),
        fun r key => Nat.le_trans (stays.2 r key) (lying (mono (resolved r)) (sameKey ▸ key))⟩)
  rcases held.2.2.2 still with ⟨_, _, stays⟩ | later
  · exact stays
  · rw [same] at later
    exact absurd later (UInt64.lt_irrefl _)

/-! ### My portfolio -/

/-- Somewhere on the history `p` is `Emptied`, and after the next step it is gone. -/
def ClosedOnTheWay (dep : Deployment) (c : Chain) (es : List TxEntry) (p : Pubkey) : Prop := ∃ es₁ e es₂ a b,
  es = es₁ ++ e :: es₂ ∧ HistoryPath (EntryStep dep) c es₁ a ∧ Audit.Never.Emptied a p ∧ EntryStep dep a e b ∧
  (b.acctOrEmpty p).data.size = 0

/-- What a path to `a` adds in front. -/
private theorem ClosedOnTheWay.after {dep : Deployment} {c a : Chain} {fs es : List TxEntry} {p : Pubkey}
    (first : HistoryPath (EntryStep dep) c fs a) (closed : ClosedOnTheWay dep a es p) :
    ClosedOnTheWay dep c (fs ++ es) p := by
  obtain ⟨es₁, e, es₂, x, y, same, path, rest⟩ := closed
  exact ⟨fs ++ es₁, e, es₂, x, y, by rw [same, List.append_assoc], path_append first path, rest⟩

/-- Without the owner's signature a call leaves a portfolio, with its owner, its matcher and its DEX, and with SOL,
    unless it closes one that a bankruptcy emptied. -/
def OpsPortfolio : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId →
  EntryStep dep c (.ours metas sg data calls) c' → ∀ d p, PortfolioOf c dep.progId d p →
  (c.acctOrEmpty p).lamports ≠ 0 → (portfolioAt c p).owner ∉ sg →
  OwnerOnly.Gone c c' p ∨ PortfolioOf c' dep.progId d p ∧ (c'.acctOrEmpty p).lamports ≠ 0 ∧
  OwnerOnly.Sums (portfolioAt c p) (portfolioAt c' p)

private theorem sums_trans {x y z : Rec.Portfolio} (a : OwnerOnly.Sums x y) (b : OwnerOnly.Sums y z) :
    OwnerOnly.Sums x z := by
  unfold OwnerOnly.Sums OnlySums at a b ⊢
  revert a b
  cases x
  cases y
  cases z
  intro a b
  simp_all

/-- A step that only others sign, and that does not call the program on `p`. -/
private theorem quiet_keeps {pid dex p : Pubkey} {a b : Chain} (quiet : Quiet pid a b)
    (was : PortfolioOf a pid dex p) (lives : (a.acctOrEmpty p).lamports ≠ 0) :
    PortfolioOf b pid dex p ∧ (b.acctOrEmpty p).lamports ≠ 0 ∧
      OwnerOnly.Sums (portfolioAt a p) (portfolioAt b p) := by
  obtain ⟨owner, same, alive⟩ := quiet.stays p was.1 lives
  have record : portfolioAt b p = portfolioAt a p := by
    unfold portfolioAt
    rw [same]
  refine ⟨⟨owner, ?_, ?_, ?_⟩, alive, record ▸ .of rfl⟩
  · rw [same]
    exact was.2.1
  · rw [same]
    exact was.2.2.1
  · rw [record]
    exact was.2.2.2

/-- **My portfolio stays mine**, over any history that I sign nothing in: the same owner, matcher and DEX. Unless a
    bankruptcy empties it on the way and somebody closes it. -/
theorem portfolio_stays_over_history (ops : OpsStep) (mine : OpsPortfolio) {dep : Deployment} {dex p : Pubkey}
    {c c' : Chain} {es : List TxEntry} (reached : Reached Percolator.Core.program dep c)
    (is : PortfolioOf c dep.progId dex p) (funded : (c.acctOrEmpty p).lamports ≠ 0)
    (path : HistoryPath (EntryStep dep) c es c')
    (unsigned : ∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (portfolioAt c p).owner ∉ sg) :
    (PortfolioOf c' dep.progId dex p ∧ OwnerOnly.Sums (portfolioAt c p) (portfolioAt c' p)) ∨
      ClosedOnTheWay dep c es p := by
  have ours : dep.progId ≠ Pubkey.zero := reached.2.1
  have owner_of {a b : Rec.Portfolio} (s : OwnerOnly.Sums a b) : b.owner = a.owner := by
    unfold OwnerOnly.Sums OnlySums at s
    exact (congrArg Rec.Portfolio.owner s :)
  have later {a b : Chain} (before : Reached Percolator.Core.program dep a) {fs : List TxEntry}
      (more : HistoryPath (EntryStep dep) a fs b) : Reached Percolator.Core.program dep b := by
    obtain ⟨entry, ne, c₀, history, fresh, first⟩ := before
    exact ⟨entry, ne, c₀, _, fresh, path_append first more⟩
  suffices all : ∀ a es b, HistoryPath (EntryStep dep) a es b → Reached Percolator.Core.program dep a →
      PortfolioOf a dep.progId dex p → (a.acctOrEmpty p).lamports ≠ 0 →
      (∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (portfolioAt a p).owner ∉ sg) →
      (PortfolioOf b dep.progId dex p ∧ OwnerOnly.Sums (portfolioAt a p) (portfolioAt b p)) ∨
        ClosedOnTheWay dep a es p from all c es c' path reached is funded unsigned
  intro a es b path
  induction path with
  | nil => exact fun _ is _ _ => .inl ⟨is, .of rfl⟩
  | @entry a m b e rest one _ ih =>
    intro reached was lives unsigned
    have step : HistoryPath (EntryStep dep) a [e] m := .entry one (.nil _)
    have here : OwnerOnly.Gone a m p ∨ PortfolioOf m dep.progId dex p ∧ (m.acctOrEmpty p).lamports ≠ 0 ∧
        OwnerOnly.Sums (portfolioAt a p) (portfolioAt m p) := by
      cases e with
      | ours metas sg data calls =>
        exact mine dep a m metas sg data calls reached (reached_numbered ops reached) one dex p was lives
          (unsigned _ _ _ _ List.mem_cons_self)
      | other q => exact .inr (quiet_keeps (quiet_other ours one) was lives)
    rcases here with gone | ⟨now, alive, kept⟩
    · exact .inr ⟨[], e, rest, a, m, rfl, .nil _, gone.1, one, gone.2⟩
    rcases ih (later reached step) now alive (fun x sg y z inside =>
        owner_of kept ▸ unsigned x sg y z (List.mem_cons_of_mem _ inside)) with ⟨still, more⟩ | closed
    · exact .inl ⟨still, sums_trans kept more⟩
    · exact .inr (closed.after step)
  | @reap a b es _ ih =>
    intro reached was lives unsigned
    have step : HistoryPath (EntryStep dep) a [] (reapZeroLamportAccounts a) := .reap (.nil _)
    obtain ⟨now, alive, kept⟩ := quiet_keeps (quiet_reap ours) was lives
    exact (ih (later reached step) now alive fun x sg y z inside => owner_of kept ▸ unsigned x sg y z inside).imp
      (fun ⟨still, more⟩ => ⟨still, sums_trans kept more⟩) (fun closed => closed.after step)
  | @time a m b es slot accts _ ih =>
    intro reached was lives unsigned
    have step : HistoryPath (EntryStep dep) a [] m := .time slot accts (.nil _)
    obtain ⟨now, alive, kept⟩ := quiet_keeps (quiet_time accts) was lives
    exact (ih (later reached step) now alive fun x sg y z inside => owner_of kept ▸ unsigned x sg y z inside).imp
      (fun ⟨still, more⟩ => ⟨still, sums_trans kept more⟩) (fun closed => closed.after step)

end Percolator.Core.Proofs.Never
