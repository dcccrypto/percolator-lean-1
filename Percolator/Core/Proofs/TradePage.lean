import Percolator.Core.Proofs.TradeSentence8
import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Proofs.TradeRecordsKept
import Percolator.Core.Proofs.TradeSentence11
import Percolator.Core.Proofs.TradeMarketMoney
import Percolator.Core.Proofs.TradeStays
import Percolator.Core.Proofs.TradeGainsPaid

/-!
# The sentences of the trade page (`Audit/Trade`), each from `Done`

`Done d matcher` is what the proof of the program shows of an accepted call; `matcher` is the matcher's account in
Op 23 and empty in Op 11. `Asked` and `Signed` are on the page itself and are shown next to `Done`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradePage

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator.Core.Proofs.TradeDone
open Percolator.Core.Impl.TradeFill (Purse)
open Percolator.Core.Proofs.TradeBatch (batch batch_iff takers lps)
open Percolator.Core.Proofs.TradePurse (addAll topAll settled_iff)

variable {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
include done sane

theorem onlyWhatFits : OnlyWhatFits d := TradeDone.onlyWhatFits done sane

theorem positionsMove : PositionsMove d := fun _ mem => (contracts_moved done sane mem).moved

theorem exactCost : ExactCost d := TradeDone.exactCost done sane

theorem moreNeedsAll : MoreNeedsAll d := TradeDone.moreNeedsAll done sane

theorem noHiddenLoss : NoHiddenLoss d := fun p hp =>
  ⟨ready done sane p hp, settled_after done sane p hp, locks_filled done p hp⟩

theorem bothGainsOrNone : BothGainsOrNone d := fun _ mem =>
  have both := gains_both_or_none done sane mem
  ⟨both.1, paid_if_possible done mem, both.2⟩

theorem openInterest : OpenInterest d := fun f mem =>
  have moved := (contracts_moved done sane mem).interest
  ⟨moved.1, moved.2, stays_uncut done sane f mem⟩

theorem premiumMoves : PremiumMoves d := TradeDone.premiumMoves done sane

theorem marketMoney : MarketMoney d := fun _ mem => market_money done sane mem

theorem othersKeepTheirs : OthersKeepTheirs d := TradeDone.othersKeepTheirs done sane

theorem nothingElseChanges : NothingElseChanges d matcher := by
  obtain ⟨_, _, _, -, written⟩ := done.calculation
  have ⟨rest, markets⟩ := TradeDone.nothingElseChanges done sane
  exact ⟨written.only, rest, fun f mem =>
    have ⟨legs, long, short, more⟩ := markets f mem
    ⟨⟨legs, long, short⟩, more⟩⟩

omit sane in
theorem accountsStay : AccountsStay d := by
  refine ⟨fun p mine => (kinds_after done p).2.1.mpr ?_, fun f mem =>
    (kinds_after done f.market).1.mpr (done.markets f mem).1, accounts_stay done⟩
  rcases List.mem_cons.mp mine with rfl | mine
  · exact done.records.1
  · rw [List.mem_singleton.mp mine]
    exact done.records.2

omit sane in
theorem tradesNothing : TradesNothing d := by
  intro nothing p hp
  obtain ⟨rs, a, b, run, written⟩ := done.calculation
  obtain ⟨offers, -, ⟨p1, p2, add1, settled1, top1, -⟩, q1, q2, add2, settled2, top2, -⟩ := batch_iff.mp run
  rw [nothing, List.map_nil, List.map_eq_nil_iff] at offers
  subst offers
  simp only [takers, lps, List.map_nil, addAll, Scalar.eval_ok_pure] at add1 add2
  subst p1 q1
  have keep (p r : Purse) (sum : p.sum = ⟨0, 0, 0, 0, false⟩) (settled : p.settled.eval = .ok r) : r = p := by
    rw [(settled_iff.mp settled).2.2.2.1, sum]
    simp only [UInt64.sub_zero, UInt64.add_zero]
    rw [← sum]
  rw [keep _ _ rfl settled1] at top1
  rw [keep _ _ rfl settled2] at top2
  simp only [List.map_nil, topAll] at top1 top2
  subst a b
  have trader : p = d.a ∨ p = d.b := by simpa using hp
  have kept (purse : Purse) (same : purse = purseOf d.before p) (t : Trader d p purse []) :
      (∀ k, legsIn d.after p k = legsIn d.before p k) ∧ portfolioAt d.after p = portfolioAt d.before p := by
    refine ⟨fun k => t.others k (by simp [nothing]), ?_⟩
    rw [t.header, same]
    rfl
  rcases trader with rfl | rfl
  · exact kept _ rfl written.first
  · exact kept _ rfl written.second

/-- All of them, as the two call pages ask for them. -/
theorem sentences : Sentences d matcher :=
  ⟨onlyWhatFits done sane, positionsMove done sane, exactCost done sane, moreNeedsAll done sane,
    noHiddenLoss done sane, bothGainsOrNone done sane, openInterest done sane, premiumMoves done sane,
    marketMoney done sane, othersKeepTheirs done sane, nothingElseChanges done sane,
    accountsStay done, tradesNothing done⟩

omit done sane

end Percolator.Core.Proofs.TradePage
