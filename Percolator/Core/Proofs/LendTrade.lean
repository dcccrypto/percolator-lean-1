import Percolator.Core.Proofs.LendRows
import Percolator.Core.Proofs.CrossMarginTotalStep

/-!
# Never 7 and 8 for the trades and the takeover

A fill lends within the market's limit, and it changes no price and no index. `trade` and `takeover` are what the rows
of Op 11, 23 and 15 need in `lendSteps`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lend

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone

/-- What a fill leaves in the market at `k`. -/
private theorem of_fill {c c' : Chain} {k : Pubkey} {b : Book}
    (lends : Proofs.TradeEffects.Lent (marketAt c k).maxFrontBps.toNat (bookOf (marketAt c k)).pool b.pool)
    (now : marketAt c' k = marketWith (marketAt c k) b)
    (stamped : Stamped (marketAt c k) (marketAt c' k) c.slot.toNat) : Within c c' k := by
  have view : marketAt c' k = marketWith (marketAt c k) b := now
  have total := lends.total
  have most := lends.most
  have prices : SamePrices (marketAt c k) (marketAt c' k) := view ▸ ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨fun grew => ?_, fun _ => ⟨prices, stamped⟩⟩
  unfold lent limitOf at *
  rw [view] at grew ⊢
  change (marketAt c k).crossMarginLent.toNat < b.pool.lent.toNat at grew
  change b.pool.lent.toNat ≤ min (b.pool.crossMarginBuffer.toNat + b.pool.lent.toNat) Positions.most *
    (marketAt c k).maxFrontBps.toNat / BPS_DEN.toNat
  rw [total]
  change b.pool.lent.toNat ≤ max (marketAt c k).crossMarginLent.toNat _ at most
  rw [Nat.max_def] at most
  split at most
  · exact most
  · exact absurd grew (Nat.not_lt.mpr most)

/-- **Op 11 and 23.** -/
theorem trade {d : TradeText.Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {dex k : Pubkey} (is : MarketOf d.before d.pid dex k) : Within d.before d.after k := by
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
    have lends := Proofs.TradeEffects.fill_lent fd.run
    refine of_fill lends fd.market ?_
    have moved := TradeDone.premiumMoves done sane f mem
    dsimp only at moved
    split at moved
    · exact .inl moved
    · obtain ⟨-, since, owed⟩ := moved
      refine .inr ⟨congrArg UInt64.toNat since, ?_⟩
      split at owed
      · exact .inl owed
      · exact .inr owed
  · have notOne : ∀ p, PortfolioOf d.before d.pid d.dex p → k ≠ p := fun p was e =>
      absurd (was.2.1.symm.trans (e ▸ is.2.1)) (by decide)
    exact .account (kept done (.inl is.1) (notOne _ done.records.1) (notOne _ done.records.2) traded)

/-- **Op 15.** -/
theorem takeover {h : TakeoverText.Hit} (done : TakeoverDone.Done h) {dex k : Pubkey}
    (is : MarketOf h.before h.pid dex k) : Within h.before h.after k := by
  obtain ⟨gains, other, m', x', y', p', q', -, -, run, -, market, -, -, rest⟩ := done.calculation
  by_cases here : k = h.market
  · subst here
    refine of_fill (CrossMarginTotal.takeover_lent run) market (.inl ?_)
    have same := CrossMarginTotal.takeover_premium run
    have view : marketAt h.after h.market = marketWith (marketAt h.before h.market) m' := market
    rw [view]
    exact same
  · have notOne : ∀ p, PortfolioOf h.before h.pid h.dex p → k ≠ p := fun p was e =>
      absurd (was.2.1.symm.trans (e ▸ is.2.1)) (by decide)
    refine .account (rest k ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨here, notOne _ done.records.1, notOne _ done.records.2.1⟩

end Percolator.Core.Proofs.Lend

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lend.trade"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lend.takeover"
