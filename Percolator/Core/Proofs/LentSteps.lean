import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.LentPrice
import Percolator.Core.Proofs.LentPortfolio

/-!
# Every row of the table keeps the books. Op 12 (close a broke portfolio) is the only one that adds a debt
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Books

theorem initDex_lent : LentOpStep IxOp.initDex :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ books =>
    initDex_books { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm } ok dex k books

theorem createMarket_lent : LentOpStep IxOp.createMarket :=
  of_handler Percolator.Core.itself fun d ok dex k _ sane _ _ books =>
    createMarket_books { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm } ok dex k
      (sane dex) books

theorem deposit_lent (kind : Audit.PayIn.Goal) :
    LentOpStep kind.op :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ books =>
    payIn_books (kind := kind) { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm } ok dex k books

theorem potPayout_lent (pot : Audit.PotPayout.Pot) : LentOpStep pot.op :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ books =>
    potPayout_books (pot := pot) { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm } ok dex k
      books

theorem withdraw_lent : LentOpStep IxOp.withdrawCollateral :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ books =>
    withdraw_books { d with enough := Proofs.Withdraw.atLeast d ok } ok dex k books

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem price_lent : LentOpStep IxOp.updateOracle :=
  of_handler Percolator.Core.itself fun d ok dex k _ sane exact_ _ books => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact price_books { d with enough := Nat.le_of_eq count.symm } ok dex k (sane dex) exact_ books

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem newPfl_lent : LentOpStep IxOp.initPortfolio :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ books => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact newPfl_books { d with enough := Nat.le_of_eq count.symm } ok dex k books

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem windDown_lent : LentOpStep IxOp.startWindDown :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ books => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact windDown_books { d with enough := Nat.le_of_eq count.symm } ok dex k books

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem matcher_lent : LentOpStep IxOp.setPortfolioMatcher :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ books => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact matcher_books { d with enough := Nat.le_of_eq count.symm } ok dex k books

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closePortfolio_lent : LentOpStep IxOp.closeAccount :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ books => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closePortfolio_books { d with enough := Nat.le_of_eq count.symm } ok dex k books

open Percolator.Core.Audit in
theorem closeEmptied_lent : LentOpStep IxOp.closeEmptied :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ books => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeEmptied_books { d with enough := Nat.le_of_eq count.symm } ok dex k books

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closeMarket_lent : LentOpStep IxOp.closeMarket :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ books => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeMarket_books { d with enough := Nat.le_of_eq count.symm } ok dex k books

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem resolve_lent : LentOpStep IxOp.resolveMarket :=
  of_handler Percolator.Core.itself fun d ok dex k _ sane _ _ books => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact resolve_books { d with enough := Nat.le_of_eq count.symm } ok dex k (sane dex) books

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem claim_lent : LentOpStep IxOp.claimResolved :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ books => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact claim_books { d with enough := Nat.le_of_eq count.symm } ok dex k books

theorem clear_lent : LentOpStep IxOp.clearDeadLeg :=
  of_handler Percolator.Core.itself fun d ok dex k _ sane _ _ books =>
    clear_books { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm } ⟨ok, sane _⟩ dex k books

theorem pos_of_sum : ∀ {L : List Nat}, 0 < L.sum → ∃ x ∈ L, 0 < x
  | [], more => absurd more (by decide)
  | a :: L, more => by
    rw [List.sum_cons] at more
    by_cases here : 0 < a
    · exact ⟨a, List.mem_cons_self, here⟩
    · obtain ⟨x, inside, pos⟩ := pos_of_sum (L := L) (by omega)
      exact ⟨x, List.mem_cons_of_mem _ inside, pos⟩

/-- A refresh is refused when something would stay unpaid. -/
theorem refresh_debt (r : PortfolioText.Call IxOp.refreshLeg) (h : r.Happened) (k : Pubkey) :
    debt r.c r.portfolio.key k = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun some => ?_)
  obtain ⟨n, inside, pos⟩ := pos_of_sum some
  obtain ⟨l, member, rfl⟩ := List.mem_map.mp inside
  have broke : ¬ r.Broke l := PortfolioMoney.brokeIsRefused r rfl h l (List.mem_filter.mp member).1
  change 0 < r.missing l - (marketAt r.c k).bankruptcyBuffer.toNat at pos
  unfold PortfolioText.Call.Broke at broke
  omega

theorem refresh_lent : LentOpStep IxOp.refreshLeg :=
  of_handler Percolator.Core.itself fun d ok dex k X sane _ fits owes => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    have h : r.Happened := ⟨ok, sane _⟩
    have books := portfolio_books r (.inl rfl) h dex k (sane dex) fits owes
    rw [refresh_debt r h] at books
    exact books

/-- A refresh changes no status, so what holds of the active markets stays. -/
theorem refresh_owes (r : PortfolioText.Call IxOp.refreshLeg) (h : r.Happened) (k : Pubkey)
    (fits : LossesFit r.c r.pid r.dex.key k) (owes : Owes r.c r.pid r.dex.key k) :
    Owes r.after r.pid r.dex.key k := by
  intro is active
  have was := (PortfolioSane.market_iff (.inl rfl) h k).mp is
  have same : (marketAt r.after k).status = (marketAt r.c k).status := by
    rcases PortfolioSane.kinds (.inl rfl) h k with rfl | ⟨l, m, rfl⟩ | same
    · exact absurd (was.2.1.symm.trans (PortfolioThen.is_portfolio (.inl rfl) h).2.1) (by decide)
    · have no : ¬ r.isClose := fun x => absurd (show IxOp.refreshLeg = IxOp.liquidate from x) (by decide)
      have moved := PortfolioMoney.onlyMoneyMoves (.inl rfl) h m fun goes => goes.elim (no ·.1) (no ·.1)
      rw [moved]
      rfl
    · unfold marketAt
      rw [same]
  have live : (marketAt r.c k).status = STATUS_ACTIVE := same ▸ active
  have books : Books 0 r.c r.pid r.dex.key k := fun is =>
    ⟨fun _ => owes is live, fun ended => absurd (live.symm.trans ended) (by decide)⟩
  have after := portfolio_books r (.inl rfl) h r.dex.key k h.2 fits books
  rw [refresh_debt r h] at after
  exact after.live is (by rw [active]; decide)

/-- **Op 12 is the only one that adds a debt**. -/
theorem liquidate_lent : LentOpStep IxOp.liquidate := by
  intro dep dex k c c' metas sg data calls X entry sane sane' exact_ fits byte step owes
  refine Pays.of_call Percolator.Core.itself (Q := fun b => (∀ x, Sane b dep.progId x) →
    Books (X + newDebt k c (.ours metas sg data calls)) b dep.progId dex k) entry byte step
    (fun d ok pid same passed _ saneAfter => ?_) sane'
  let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
  have books := portfolio_books r (.inr rfl) ⟨ok, by rw [show r.pid = dep.progId from pid, show r.c = c from same]; exact sane _⟩
    dex k (by rw [show r.pid = dep.progId from pid, show r.c = c from same]; exact sane _)
    (by rw [show r.pid = dep.progId from pid, show r.c = c from same]; exact fits)
    (by rw [show r.pid = dep.progId from pid, show r.c = c from same]; exact owes)
  have two : 2 ≤ r.metas.length := r.enough
  have key : metas[1]? = some (r.metas[1]'two) := by
    rw [← passed]
    exact List.getElem?_eq_getElem two
  have listed : newDebt k c (.ours metas sg data calls) = debt r.c r.portfolio.key k := by
    simp only [newDebt, byte, key, ↓reduceIte, Option.elim_some, show r.c = c from same]
    rfl
  rw [listed]
  have after : r.after = removeEmptied r.c r.committed := d.after_eq ok
  rw [after, show r.pid = dep.progId from pid] at books
  exact books_committed (saneAfter dex) books

/-- One for each row of the table. A new row makes this fail until it has its own. -/
theorem lentOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, LentOpStep op := by
  intro op listed
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact initDex_lent
  · exact createMarket_lent
  · exact price_lent
  · exact newPfl_lent
  · exact deposit_lent .portfolio
  · exact withdraw_lent
  · exact deposit_lent .crossMarginBuffer
  · exact potPayout_lent .crossMarginBuffer
  · exact refresh_lent
  · exact TradeSignedAttempts.laterRows.lent
  · exact liquidate_lent
  · exact clear_lent
  · exact windDown_lent
  · exact TakeoverAttempts.laterRows.lent
  · exact resolve_lent
  · exact claim_lent
  · exact closePortfolio_lent
  · exact potPayout_lent .reward
  · exact matcher_lent
  · exact TradeWithMatcherAttempts.laterRows.lent
  · exact deposit_lent .bankruptcyBuffer
  · exact potPayout_lent .bankruptcyBuffer
  · exact closeMarket_lent
  · exact closeEmptied_lent

end Percolator.Core.Proofs.Lent
