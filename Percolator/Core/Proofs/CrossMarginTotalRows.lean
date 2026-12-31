import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.CrossMarginTotalStep
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.OwnerStep
import Percolator.Core.Proofs.CreateMarketStep
import Percolator.Core.Proofs.HistorySentences

/-! # `CrossMarginTotalOpStep` for every row of the table, and 4e of the headline page -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginTotal

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

private theorem no_market {c : Chain} {pid dex k : Pubkey} {P : Prop} (is : MarketOf c pid dex k) {n : Nat}
    (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Market.size.toNat) : P :=
  absurd (size.symm.trans is.2.1) other

/-! ### Rows whose `Kept` needs nothing but a successful call -/

open Percolator.Core.Audit.Cranks in
theorem price : CrossMarginTotalOpStep IxOp.updateOracle :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (OwnerStep.price_kept call ok) sane is)

open Percolator.Core.Audit.Cranks in
theorem windDown : CrossMarginTotalOpStep IxOp.startWindDown :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (windDown_kept call ok) sane is)

open Percolator.Core.Audit.Cranks in
theorem newPfl : CrossMarginTotalOpStep IxOp.initPortfolio :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (newPfl_kept call ok) sane is)

open Percolator.Core.Audit.Resolve in
theorem resolve : CrossMarginTotalOpStep IxOp.resolveMarket :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (resolve_kept call ok) sane is)

open Percolator.Core.Audit.Resolve in
theorem claim : CrossMarginTotalOpStep IxOp.claimResolved :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (claim_kept call ok) sane is)

open Percolator.Core.Audit.OwnerOps in
theorem matcher : CrossMarginTotalOpStep IxOp.setPortfolioMatcher :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (matcher_kept call ok) sane is)

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio : CrossMarginTotalOpStep IxOp.closeAccount :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (closePortfolio_kept call ok) sane is)

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied : CrossMarginTotalOpStep IxOp.closeEmptied :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (closeEmptied_kept call ok) sane is)

theorem deposit (kind : Audit.PayIn.Goal) :
    CrossMarginTotalOpStep kind.op :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    exact .of_kept (payIn_kept call ok) sane is

theorem potPayout (pot : Audit.PotPayout.Pot) :
    CrossMarginTotalOpStep pot.op :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    exact .of_kept (potPayout_kept call ok) sane is

/-! ### Rows that touch no market -/

theorem initDex : CrossMarginTotalOpStep IxOp.initDex :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    rcases Proofs.InitDex.untouched call ok k with same | ⟨before, -⟩
    · exact .committed ok (.data (congrArg (·.data) same))
    · exact absurd is.2.1 before.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket : CrossMarginTotalOpStep IxOp.createMarket :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    let call : Audit.CreateMarket.Call :=
      { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := (Proofs.CreateMarket.works call).mp ok
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call ok
    refine .of_keys [call.dex.key, call.market.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact no_market is isDex.2.2.1 (by decide)
    · exact absurd (unused.2.2.2.symm.trans is.2.2.1) (by decide)

theorem withdraw : CrossMarginTotalOpStep IxOp.withdrawCollateral :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have p := Proofs.Withdraw.did (d := call) ok
    refine .of_keys [call.pfl.key, call.dest.key, call.vault.key] p.only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact no_market is p.isPortfolio.2.2.1 (by decide)
    · exact no_market is p.paid.destination.2.1 (by decide)
    · exact no_market is p.paid.source.2.1 (by decide)

/-! ### Rows that need a sane DEX: it is the market's own -/

open Percolator.Core.Audit.OwnerOps in
/-- A resolved market has lent nothing, and it closes only with an empty cross-margin buffer. -/
theorem closeMarket : CrossMarginTotalOpStep IxOp.closeMarket :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have allowed := market_onlyIf call ok
    obtain ⟨-, paid, -, only⟩ := market_closed call ok
    refine .committed ok ?_
    by_cases here : k = call.mkt.key
    · subst here
      have lent : call.mkt.before.crossMarginLent = 0 :=
        (sane.2.2.1 _ is).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 allowed.2.2.2.2.2.2.1
      exact .of_kept (closeMarket_kept call ok lent) sane is
    by_cases dest : k = call.dest.key
    · subst dest
      exact .data (congrArg (·.data) paid)
    · exact .data (congrArg (·.data) (call.after_of_onlyChanges ok only (by simp [here, dest])))

/-- The refresh and Op 12 only lend cross-margin buffer. -/
theorem portfolio {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    {dex k : Pubkey} (sane : Sane r.c r.pid dex) (is : MarketOf r.c r.pid dex k) : Stays r.sg r.c r.committed k := by
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have facts : PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
      ∀ a ∈ r.markets, (marketAt r.c a.key).dex = r.dex.key := by
    rcases which with h | h
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := (·.c)) (mk := fun _ next => next)
          Impl.PortfolioProgram.refresh.wellFormed r
        (Proofs.PortfolioRan.refresh_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.2.2⟩
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := fun _ => 0) (mk :=
          Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0)) Impl.PortfolioProgram.closeBroken.wellFormed r
        (Proofs.PortfolioRan.close_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.2.2⟩
  refine .of_keys (d := r) (r.portfolio.key :: r.markets.map (·.key)) only fun m => ?_
  rcases List.mem_cons.mp m with first | listed
  · rw [first] at is
    exact no_market is facts.1.2.1 (by decide)
  obtain ⟨a, inside, rfl⟩ := List.mem_map.mp listed
  obtain rfl : r.dex.key = dex := (facts.2 a inside).symm.trans is.2.2.2
  have happ : r.Happened := ⟨ok, sane⟩
  exact .committed ok (.of_kept (portfolio_kept r which happ fun x member =>
    sane.2.2.2 x (.inr (portfolio_records r which happ x member).1)) sane is)

theorem refresh : CrossMarginTotalOpStep IxOp.refreshLeg :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio r (.inl rfl) ok sane is

theorem liquidate : CrossMarginTotalOpStep IxOp.liquidate :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio r (.inr rfl) ok sane is

/-! ### Clearing a dead position -/

/-- It writes the sides of the market and the count of positions, not its money. -/
theorem clear : CrossMarginTotalOpStep IxOp.clearDeadLeg :=
  of_handler Percolator.Core.itself fun d ok dex k sane is => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have isPfl := Proofs.ClearPosition.is_portfolio r ok
    refine .of_keys [r.mkt.key, r.pfl.key] (Proofs.ClearPosition.only r ok) fun m => ?_
    rcases List.mem_cons.mp m with rfl | m
    · have now : marketAt d.committed r.mkt.key = r.m' :=
        congrArg (fun a : ChainAcct => Rec.Market.readBytes a.data) (Proofs.ClearPosition.committed_same r ok r.mkt.key)
      unfold Stays
      rw [now, (Proofs.ClearPosition.market_after r ok).2]
      exact crossMarginBuffer_more (Nat.le_refl _) rfl
    · rw [List.mem_singleton.mp m] at is
      exact no_market is isPfl.2.1 (by decide)

/-! ### Every row -/

/-- A new row of the table makes this fail until it has its own. -/
theorem crossMarginTotalOpStep_all : ∀ op ∈ Percolator.Core.rows.map Prod.fst, CrossMarginTotalOpStep op := by
  intro op listed
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact initDex
    | exact createMarket
    | exact price
    | exact newPfl
    | exact deposit .portfolio
    | exact withdraw
    | exact deposit .crossMarginBuffer
    | exact potPayout .crossMarginBuffer
    | exact refresh
    | exact TradeSignedAttempts.laterRows.crossMarginTotal
    | exact liquidate
    | exact clear
    | exact windDown
    | exact TakeoverAttempts.laterRows.crossMarginTotal
    | exact resolve
    | exact claim
    | exact closePortfolio
    | exact closeEmptied
    | exact potPayout .reward
    | exact matcher
    | exact TradeWithMatcherAttempts.laterRows.crossMarginTotal
    | exact deposit .bankruptcyBuffer
    | exact potPayout .bankruptcyBuffer
    | exact closeMarket

/-- **4e of the headline page**, for the table as it is. -/
theorem crossMarginBufferFallsOnlyByItsKey_holds : Audit.Headline.CrossMarginBufferFallsOnlyByItsKey :=
  crossMarginBufferFallsOnlyByItsKey crossMarginTotalOpStep_all

/-! ### Over a history -/

theorem opsCrossMarginBuffer : OpsCrossMarginBuffer := by
  intro dep c c' metas sg data calls reached numbered one d k was still _
  have statuses := reached_statuses MarketEach.marketOpSteps reached
  refine ⟨crossMarginBufferFallsOnlyByItsKey_holds dep d k c c' metas sg
    ⟨reached.1, (reached_sane opsStep reached).2 d, data, calls, one⟩ was, fun resolved => ?_⟩
  rcases (marketsLast_entry MarketEach.marketOpSteps reached statuses one).stays d k was with
    ⟨-, -, up, most⟩ | ⟨-, gone⟩
  · have before : (marketAt c k).status = STATUS_RESOLVED := resolved
    rw [before] at up
    exact UInt8.le_antisymm most up
  · exact absurd (gone.symm.trans still.2.1) (by decide)

/-- `crossMarginBufferStays_over_history`, for the table as it is. -/
theorem crossMarginBufferStays_ever {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {es : List TxEntry}
    (reached : Reached Percolator.Core.program dep c) (is : MarketOf c dep.progId dex k)
    (path : HistoryPath (EntryStep dep) c es c')
    (unsigned : (marketAt c k).crossMarginBufferAuth ≠ Pubkey.zero →
      ∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (marketAt c k).crossMarginBufferAuth ∉ sg)
    (still : MarketOf c' dep.progId dex k) (same : (marketAt c' k).marketId = (marketAt c k).marketId) :
    ((marketAt c' k).status ≠ STATUS_RESOLVED →
      Headline.crossMarginTotal (marketAt c k) ≤ Headline.crossMarginTotal (marketAt c' k)) ∧
    ((marketAt c k).status = STATUS_RESOLVED → (marketAt c k).crossMarginBufferAuth ≠ Pubkey.zero →
      (marketAt c k).crossMarginBuffer.toNat ≤ (marketAt c' k).crossMarginBuffer.toNat) :=
  crossMarginBufferStays_over_history opsStep opsCrossMarginBuffer reached is path unsigned still same

end Percolator.Core.Proofs.CrossMarginTotal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.CrossMarginTotal."
