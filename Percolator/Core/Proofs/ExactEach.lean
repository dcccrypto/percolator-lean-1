import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.TakeoverAttempts
import Percolator.Core.Proofs.TradeSignedAttempts
import Percolator.Core.Proofs.TradeWithMatcherAttempts
import Percolator.Core.Proofs.ExactHistory
import Percolator.Core.Proofs.ExactPortfolio
import Percolator.Core.Proofs.PortfolioSteps
import Percolator.Core.Proofs.InitDex
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PotPayout

/-! # Each operation keeps the counts exact, in the form the histories take -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exact
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact
open Percolator.Core.Proofs.Never (OpsStep)

theorem initDex_exact : ExactStep IxOp.initDex :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex =>
    initDex_keeps { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm } ok dex (sane dex) (was dex)

theorem createMarket_exact : ExactStep IxOp.createMarket :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex =>
    createMarket_keeps { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm } ok dex
      (sane dex) (was dex)

theorem deposit_exact (kind : Audit.PayIn.Goal) :
    ExactStep kind.op :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex =>
    payIn_keeps (kind := kind) { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm } ok dex
      (sane dex) (was dex)

theorem potPayout_exact (pot : Audit.PotPayout.Pot) : ExactStep pot.op :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex =>
    potPayout_keeps (pot := pot) { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm } ok dex
      (sane dex) (was dex)

theorem withdraw_exact : ExactStep IxOp.withdrawCollateral :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex =>
    withdraw_keeps { d with enough := Proofs.Withdraw.atLeast d ok } ok dex (sane dex) (was dex)

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem price_exact : ExactStep IxOp.updateOracle :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact price_keeps { d with enough := Nat.le_of_eq count.symm } ok dex (sane dex) (was dex)

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem newPfl_exact : ExactStep IxOp.initPortfolio :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact newPfl_keeps { d with enough := Nat.le_of_eq count.symm } ok dex (sane dex) (was dex)

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem windDown_exact : ExactStep IxOp.startWindDown :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact windDown_keeps { d with enough := Nat.le_of_eq count.symm } ok dex (sane dex) (was dex)

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem matcher_exact : ExactStep IxOp.setPortfolioMatcher :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact matcher_keeps { d with enough := Nat.le_of_eq count.symm } ok dex (sane dex) (was dex)

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closePortfolio_exact : ExactStep IxOp.closeAccount :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closePortfolio_keeps { d with enough := Nat.le_of_eq count.symm } ok dex (sane dex) (was dex)

open Percolator.Core.Audit in
theorem closeEmptied_exact : ExactStep IxOp.closeEmptied :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact CloseEmptiedText.keepsExact { d with enough := Nat.le_of_eq count.symm } ok dex (sane dex) (was dex)

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closeMarket_exact : ExactStep IxOp.closeMarket :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeMarket_keeps { d with enough := Nat.le_of_eq count.symm } ok dex (sane dex) (was dex)

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem resolve_exact : ExactStep IxOp.resolveMarket :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact resolve_keeps { d with enough := Nat.le_of_eq count.symm } ok dex (sane dex) (was dex)

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem claim_exact : ExactStep IxOp.claimResolved :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact claim_keeps { d with enough := Nat.le_of_eq count.symm } ok dex (sane dex) (was dex)

/-- Records of one DEX are untouched by a call that writes only records of another. -/
theorem of_elsewhere {c c' : Chain} {pid dex other : Pubkey} {keys : List Pubkey} (was : ExactCounts c pid dex)
    (not : dex ≠ other)
    (theirs : ∀ k ∈ keys, (MarketOf c pid other k ∨ PortfolioOf c pid other k) ∧
      (MarketOf c' pid other k ∨ PortfolioOf c' pid other k))
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) : ExactCounts c' pid dex := by
  have out : ∀ k, MarketOf c pid dex k ∨ PortfolioOf c pid dex k ∨ MarketOf c' pid dex k ∨ PortfolioOf c' pid dex k →
      c'.acctOrEmpty k = c.acctOrEmpty k := fun k is => rest k fun member => not (by
    obtain ⟨before, after⟩ := theirs k member
    rcases is with h | h | h | h
    · exact OtherDexes.one_dex (.inl h) before
    · exact OtherDexes.one_dex (.inr h) before
    · exact OtherDexes.one_dex (.inl h) after
    · exact OtherDexes.one_dex (.inr h) after)
  refine of_records was (fun k => ⟨fun h => ?_, fun h => ?_⟩) (fun k => ⟨fun h => ?_, fun h => ?_⟩)
    fun k is => by rw [out k (is.imp id .inl)]
  · have eq := out k (.inr (.inr (.inl h)))
    unfold MarketOf marketAt at h ⊢
    rwa [eq] at h
  · have eq := out k (.inl h)
    unfold MarketOf marketAt at h ⊢
    rwa [eq]
  · have eq := out k (.inr (.inr (.inr h)))
    unfold PortfolioOf portfolioAt at h ⊢
    rwa [eq] at h
  · have eq := out k (.inr (.inl h))
    unfold PortfolioOf portfolioAt at h ⊢
    rwa [eq]

open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.PortfolioSane in
/-- A successful portfolio call keeps every DEX exact: its own by `portfolio_keeps`, the others it does not touch. -/
private theorem portfolio_every {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (sane : ∀ dex, Sane r.c r.pid dex) (was : ∀ dex, ExactCounts r.c r.pid dex) (dex : Pubkey) :
    ExactCounts r.after r.pid dex := by
  have h : r.Happened := ⟨ok, sane _⟩
  by_cases here : dex = r.dex.key
  · subst here
    exact portfolio_keeps r which h (was _)
  exact of_elsewhere (was dex) here (Never.portfolio_records r which h)
    fun _ out => r.after_of_onlyChanges ok (PortfolioRan.onlyTheseAccounts r which ok).1 out

theorem refresh_exact : ExactStep IxOp.refreshLeg :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_every r (.inl rfl) ok sane was dex

theorem liquidate_exact : ExactStep IxOp.liquidate :=
  exactStep_of_handler Percolator.Core.itself fun d ok sane was dex => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_every r (.inr rfl) ok sane was dex

theorem clear_exact : ExactStep IxOp.clearDeadLeg :=
  exactStep_of_committed Percolator.Core.itself fun d ok sane was dex => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have happened : r.Happened := ⟨ok, sane _⟩
    have isPfl := Proofs.ClearPosition.is_portfolio r ok
    have same : ∀ k, d.committed.acctOrEmpty k = r.after.acctOrEmpty k := Proofs.ClearPosition.committed_same r ok
    obtain ⟨⟨l, only, -⟩, market, portfolio, -, -, rest, -⟩ := Proofs.ClearPosition.closesOnePosition r happened
    have data : ∀ k, (d.committed.acctOrEmpty k).data = (r.after.acctOrEmpty k).data := fun k => by rw [same]
    by_cases here : dex = r.dex
    · rw [here]
      refine of_records (clear_keeps r happened (was _)) (fun k => ?_) (fun k => ?_) fun k _ => data k
      · unfold MarketOf marketAt
        rw [same]
      · unfold PortfolioOf portfolioAt
        rw [same]
    have records : ∀ k ∈ [r.mkt.key, r.pfl.key], (MarketOf d.c d.pid r.dex k ∨ PortfolioOf d.c d.pid r.dex k) ∧
        (MarketOf d.committed d.pid r.dex k ∨ PortfolioOf d.committed d.pid r.dex k) := by
      intro k mine
      unfold MarketOf PortfolioOf marketAt portfolioAt
      rw [same]
      rcases List.mem_cons.mp mine with rfl | mine
      · exact ⟨.inl only.2.1, .inl market⟩
      obtain rfl := List.mem_singleton.mp mine
      exact ⟨.inr isPfl, .inr portfolio⟩
    exact of_elsewhere (was dex) here records rest

/-- **Every history counts exactly.** -/
theorem reached_exact_of (ops : OpsStep)
    {dep : Deployment} {c : Chain} (reached : Reached Percolator.Core.program dep c) :
    ∀ dex, ExactCounts c dep.progId dex := by
  refine reached_exact ops (fun op listed => ?_) reached
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact initDex_exact
  · exact createMarket_exact
  · exact price_exact
  · exact newPfl_exact
  · exact deposit_exact .portfolio
  · exact withdraw_exact
  · exact deposit_exact .crossMarginBuffer
  · exact potPayout_exact .crossMarginBuffer
  · exact refresh_exact
  · exact TradeSignedAttempts.firstRows.exact_
  · exact liquidate_exact
  · exact clear_exact
  · exact windDown_exact
  · exact TakeoverAttempts.firstRows.exact_
  · exact resolve_exact
  · exact claim_exact
  · exact closePortfolio_exact
  · exact potPayout_exact .reward
  · exact matcher_exact
  · exact TradeWithMatcherAttempts.firstRows.exact_
  · exact deposit_exact .bankruptcyBuffer
  · exact potPayout_exact .bankruptcyBuffer
  · exact closeMarket_exact
  · exact closeEmptied_exact

end Percolator.Core.Proofs.Exact
