import Percolator.Core.Proofs.MarketEach
import Percolator.Core.Proofs.TradeCounts
import Percolator.Core.Proofs.TakeoverDone

/-!
# A trade and a takeover keep every market, with its rules, keys and status

What `MarketOpStep` asks of Ops 11, 23 and 15 (Never 2a, 2c and 2d), from `TradeDone.Done` and `TakeoverDone.Done`. The
row of the table takes it with `MarketEach.of_each`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.MarketEach

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.TradeText
open Percolator.Core.Proofs.Never (Statuses)
open Percolator.Core.Proofs.TradeDone (Done SameAccount trader market_after marketWith)

private theorem size : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide

/-- A market that takes the numbers of a fill. -/
private theorem of_fill {c c' : Chain} {pid dex k : Pubkey} {b : Impl.TradeFill.Book} (statuses : Statuses c pid)
    (was : MarketOf c pid dex k) (account : SameAccount c c' k) (now : marketAt c' k = marketWith (marketAt c k) b)
    (live : (marketAt c k).status ≠ STATUS_RESOLVED) :
    Last c c' pid k := by
  have view : marketAt c' k = marketWith (marketAt c k) b := now
  refine .market statuses was (account.1.trans was.1) (account.2.2.1.trans was.2.1) (account.2.2.2.trans was.2.2.1)
    ?_ (.inl ?_)
  · rw [view]
    rfl
  · rw [view]
    exact ⟨rfl, rfl, rfl, rfl, fun ended => absurd ended live⟩

/-- **Op 11 and 23.** -/
theorem trade {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (statuses : Statuses d.before d.pid)
    (k : Pubkey) : Last d.before d.after d.pid k := by
  obtain ⟨_, _, _, _, _, -, -, -, written⟩ := done.calculation
  by_cases one : k = d.a ∨ k = d.b
  · obtain ⟨was, is, -⟩ := trader done one
    exact .none (was.2.1 ▸ size) (is.2.1 ▸ size)
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    obtain ⟨account, m, now⟩ := market_after done mem
    refine of_fill statuses (done.markets f mem).1 account now fun ended => ?_
    rcases (done.header f mem).market.2 with h | h
    all_goals exact absurd (h.symm.trans ended) (by decide)
  by_cases theirs : k ∈ matcher
  · obtain ⟨before, after⟩ := written.stranger k theirs
    have mark : MAGIC_MRET ≠ Rec.Market.marker := by decide
    exact ⟨fun _ is => absurd is.1 before, fun _ is => absurd (after.symm.trans is.2.2.1) mark⟩
  have same := written.only k (by simp_all)
  exact .same statuses (by rw [same]) (by rw [same])

/-- **Op 15.** -/
theorem takeover {h : TakeoverText.Hit} (done : TakeoverDone.Done h) (statuses : Statuses h.before h.pid) :
    ∀ k, Last h.before h.after h.pid k := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, account, market, loser, taker, rest⟩ := done.calculation
  obtain ⟨isLoser, isTaker, isMarket⟩ := done.records
  refine of_keys statuses [h.market, h.loser, h.taker] rest fun k m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact of_fill statuses isMarket account market fun ended =>
      absurd (done.active.1.symm.trans ended) (by decide)
  · exact .none (isLoser.2.1 ▸ size) ((loser.account.2.2.1.trans isLoser.2.1) ▸ size)
  · exact .none (isTaker.2.1 ▸ size) ((taker.account.2.2.1.trans isTaker.2.1) ▸ size)

end Percolator.Core.Proofs.MarketEach

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach.trade"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach.takeover"
