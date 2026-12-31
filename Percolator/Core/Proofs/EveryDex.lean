import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.HistoryOps

/-!
# Headline 0b: every operation keeps a sane DEX sane, on any chain

`saneOpStep_all` says it for the histories, where every DEX is sane. Here nothing is known of the other DEXes. Most
handlers have shown just that. The six that write several records (Ops 10, 11, 12, 13, 15 and 23) write only records of
their own DEX (`OtherDexes`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EveryDex

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.OtherDexes

/-- One operation. -/
def Keeps (op : UInt8) : Prop := ∀ (d : Attempt Percolator.Core.program op 0), d.ok → ∀ dex,
  Sane d.c d.pid dex → Sane d.after d.pid dex

theorem trades {op : UInt8} (shows : ∀ d : Attempt Percolator.Core.program op 0, d.ok → TradeAttempts.Trades d) :
    Keeps op := by
  intro d ok
  obtain ⟨home, others, there⟩ := shows d ok
  refine sane_all (Percolator.DexSol.later d ok) others fun mine => ?_
  obtain ⟨t, matcher, rfl, is⟩ := there mine
  have was : Sane t.before t.pid t.dex := by rwa [is.before, is.pid]
  have now := (TradeDone.keepsSane is.done was).1 _ was
  rwa [is.after, is.pid] at now

theorem takes {op : UInt8} (shows : ∀ d : Attempt Percolator.Core.program op 0, d.ok → TradeAttempts.Takes d) :
    Keeps op := by
  intro d ok
  obtain ⟨home, others, there⟩ := shows d ok
  refine sane_all (Percolator.DexSol.later d ok) others fun mine => ?_
  obtain ⟨h, rfl, is⟩ := there mine
  have was : Sane h.before h.pid h.dex := by rwa [is.before, is.pid]
  have now := (TakeoverDone.keepsSane is.done was (TakeoverDone.once_after is.done was is.signed)).1 _ was
  rwa [is.after, is.pid] at now

/-- Ops 10 and 12. -/
theorem portfolio {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok) :
    ∀ dex, Sane r.c r.pid dex → Sane r.after r.pid dex :=
  sane_all (Percolator.DexSol.later r ok) (Never.portfolio_others r which ok) fun mine => PortfolioSane.sane_after
      which ⟨ok, mine⟩

theorem refresh : Keeps IxOp.refreshLeg := fun d ok =>
  portfolio { d with enough := PortfolioRan.refresh_count ok } (.inl rfl) ok

theorem closeBroken : Keeps IxOp.liquidate := fun d ok =>
  portfolio { d with enough := PortfolioRan.close_count ok } (.inr rfl) ok

/-- Op 13, if the DEX of its portfolio is sane. -/
theorem clear (d : Attempt Percolator.Core.program IxOp.clearDeadLeg 0) (ok : d.ok)
    (all : ∀ dex, Sane d.c d.pid dex) (dex : Pubkey) : Sane d.after d.pid dex := by
  let r : Audit.ClearPosition.Call :=
    { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
  have happened : r.Happened := ⟨ok, all _⟩
  exact sane_all (Percolator.DexSol.later r ok) (Never.clear_others r happened)
    (fun _ => (Proofs.ClearPosition.closesOnePosition r happened).2.2.2.2.2.2) dex (all dex)

/-- The number of accounts of a handler that takes exactly so many. -/
private theorem enough {op : UInt8} {n : Nat} (small : n < 2 ^ 64) {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op (exactly n run)) (d : Attempt Percolator.Core.program op 0)
    (ok : d.ok) : n ≤ d.metas.length := by
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routed ok
  exact Nat.le_of_eq (exactly_ok d.fits same ran small).1.symm

theorem initDex : Keeps IxOp.initDex := fun d ok =>
  Proofs.InitDex.keepsSane { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm } ok
theorem createMarket : Keeps IxOp.createMarket := fun d ok =>
  Proofs.CreateMarket.keepsSane { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm } ok
theorem price : Keeps IxOp.updateOracle := fun d ok =>
  Audit.Cranks.price_sane { d with enough := enough (by decide) Audit.Cranks.routes_price d ok } ok
theorem newPortfolio : Keeps IxOp.initPortfolio := fun d ok =>
  Audit.Cranks.init_sane { d with enough := enough (by decide) Audit.Cranks.routes_init d ok } ok
theorem windDown : Keeps IxOp.startWindDown := fun d ok =>
  Audit.Cranks.windDown_sane { d with enough := enough (by decide) Audit.Cranks.routes_windDown d ok } ok
theorem setMatcher : Keeps IxOp.setPortfolioMatcher := fun d ok =>
  OwnerSane.matcher_sane { d with enough := enough (by decide) Audit.OwnerOps.routes_matcher d ok } ok
theorem closePortfolio : Keeps IxOp.closeAccount := fun d ok =>
  OwnerSane.portfolio_sane { d with enough := enough (by decide) Audit.OwnerOps.routes_portfolio d ok } ok
theorem closeEmptied : Keeps IxOp.closeEmptied := fun d ok =>
  Audit.CloseEmptiedText.staysSane { d with enough := enough (by decide) Audit.CloseEmptiedText.routes d ok } ok
theorem closeMarket : Keeps IxOp.closeMarket := fun d ok =>
  OwnerSane.market_sane { d with enough := enough (by decide) Audit.OwnerOps.routes_market d ok } ok
theorem resolve : Keeps IxOp.resolveMarket := fun d ok =>
  Proofs.EndSane.resolve_sane { d with enough := enough (by decide) Audit.Resolve.routes_resolve d ok } ok
theorem claim : Keeps IxOp.claimResolved := fun d ok =>
  Proofs.EndSane.claim_sane { d with enough := enough (by decide) Audit.Resolve.routes_claim d ok } ok
theorem withdraw : Keeps IxOp.withdrawCollateral := fun d ok =>
  Proofs.Withdraw.keepsSane { d with enough := Proofs.Withdraw.atLeast d ok } ok
theorem payIn (kind : Audit.PayIn.Goal) : Keeps kind.op := fun d ok dex =>
  Audit.PayIn.staysSane kind { d with enough := Nat.le_of_eq (Audit.PayIn.onlyIf.2 kind d ok).symm } dex ok
theorem potPayout (pot : Audit.PotPayout.Pot) : Keeps pot.op := fun d ok dex =>
  Audit.PotPayout.staysSane pot { d with enough := Nat.le_of_eq (Audit.PotPayout.onlyIf.2 pot d ok).symm } dex ok

/-- Every row of the table but Op 13. A new row makes this fail until it has its own proof. -/
theorem each {op : UInt8} {run : Ptr → SolanaM Unit} (member : (op, run) ∈ Percolator.Core.rows)
    (other : op ≠ IxOp.clearDeadLeg) : Keeps op := by
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex
    | exact createMarket
    | exact price
    | exact newPortfolio
    | exact payIn .portfolio
    | exact withdraw
    | exact payIn .crossMarginBuffer
    | exact potPayout .crossMarginBuffer
    | exact refresh
    | exact trades TradeSignedAttempts.trades
    | exact closeBroken
    | exact windDown
    | exact takes TakeoverAttempts.takes
    | exact resolve
    | exact claim
    | exact closePortfolio
    | exact closeEmptied
    | exact potPayout .reward
    | exact setMatcher
    | exact trades TradeWithMatcherAttempts.trades
    | exact payIn .bankruptcyBuffer
    | exact potPayout .bankruptcyBuffer
    | exact closeMarket
    | exact absurd rfl other

/-- **Headline 0b.** -/
theorem keepsSane : Audit.Headline.KeepsSane := by
  intro op d dex ok special sane
  by_cases clears : op = IxOp.clearDeadLeg
  · subst clears
    exact clear d ok (special rfl) dex
  obtain ⟨post, ran, -⟩ := id ok
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ d.pid d.fits ⟨d.start, post, rfl, rfl, rfl, ran, rfl⟩).2
  rw [d.opcode.2] at listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp (show op ∈ Percolator.Core.rows.map Prod.fst from listed)
  exact each member clears d ok dex sane

end Percolator.Core.Proofs.EveryDex

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.EveryDex."
