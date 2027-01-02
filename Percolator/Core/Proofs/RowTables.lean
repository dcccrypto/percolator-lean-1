import Percolator.Core.Proofs.FinishedHistory
import Percolator.Core.Proofs.FinishedTable
import Percolator.Core.Proofs.LendRows
import Percolator.Core.Proofs.LockRows
import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow

/-!
# Five tables of all operations, and the sentences from them

The rows are in `MarketRows.lean`, `PaysRows.lean`, `UntouchedRows.lean`, `LockRows.lean` and `LendRows.lean`. The
tables stand here because the lemmas about trades and takeovers (`TradeAttempts.lean`) use those files. A new row of the
program makes each table fail until it has its own.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

namespace Percolator.Core.Proofs.MarketEach

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

/-- A new row of the table makes this fail until it has its own. -/
theorem marketOpStep_all (op : UInt8) : MarketOpStep op := by
  by_cases listed : ∃ run, (op, run) ∈ Percolator.Core.rows
  · obtain ⟨run, member⟩ := listed
    simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    all_goals first
      | exact initDex_market
      | exact createMarket_market
      | exact price_market
      | exact newPfl_market
      | exact deposit_market .portfolio
      | exact withdraw_market
      | exact deposit_market .crossMarginBuffer
      | exact potPayout_market .crossMarginBuffer
      | exact refresh_market
      | exact TradeSignedAttempts.laterRows.market
      | exact liquidate_market
      | exact clear_market
      | exact windDown_market
      | exact TakeoverAttempts.laterRows.market
      | exact resolve_market
      | exact claim_market
      | exact closePortfolio_market
      | exact closeEmptied_market
      | exact potPayout_market .reward
      | exact matcher_market
      | exact TradeWithMatcherAttempts.laterRows.market
      | exact deposit_market .bankruptcyBuffer
      | exact potPayout_market .bankruptcyBuffer
      | exact closeMarket_market
  -- no call with another first byte succeeds
  · intro dep c c' metas sg data calls reached _ _ _ byte one
    have entry : dep.entrypoint = Percolator.Core.program := reached.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have found := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    rw [byte] at found
    obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp (show op ∈ Percolator.Core.rows.map Prod.fst from found)
    exact absurd ⟨run, member⟩ listed

/-- The list `MarketHistory` asks for. -/
theorem marketOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op :=
  fun op _ => marketOpStep_all op

/-- The exit page: nobody's money gets stuck. -/
theorem nobodyStuckEver : Audit.Exit.NobodyStuckEver :=
  Proofs.Exit.nobodyStuckEver opsStep (fun _ _ reached => reached_statuses marketOpSteps reached)
    fun _ _ reached => reached_notAhead marketOpSteps reached

/-- The exit page: my own way out. -/
theorem ownExitEver : Audit.Exit.OwnExitEver := by
  intro dep c dex mkt p ⟨reached, is, signs, few, sizes, there, dead⟩ isP others
  exact Proofs.Exit.ownExitEver opsStep (fun _ _ reached => reached_statuses marketOpSteps reached)
    dep c dex mkt p reached is signs few sizes there dead isP others

/-- **Sentence 2d of the never page.** -/
theorem aMarketStaysUntilItHasEnded : Audit.Never.AMarketStaysUntilItHasEnded :=
  Never.aMarketStaysUntilItHasEnded marketOpSteps

/-- **Sentence 2e of the never page.** -/
theorem aMarketDoesNotEndInAMoment : Audit.Never.AMarketDoesNotEndInAMoment :=
  Never.aMarketDoesNotEndInAMoment marketOpSteps

/-- **Sentence 4 of the books page.** -/
theorem theRatioStays : Audit.Books.TheRatioStays := Never.theRatioStays marketOpSteps

end Percolator.Core.Proofs.MarketEach

namespace Percolator.Core.Proofs.Finished

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit

/-- A new row of the table makes this fail until it has its own. -/
theorem finishedOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, FinishedOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_finished
    | exact createMarket_finished
    | exact price_finished
    | exact newPfl_finished
    | exact deposit_finished .portfolio
    | exact withdraw_finished
    | exact deposit_finished .crossMarginBuffer
    | exact potPayout_finished .crossMarginBuffer
    | exact refresh_finished
    | exact TradeSignedAttempts.laterRows.finished
    | exact liquidate_finished
    | exact clear_finished
    | exact windDown_finished
    | exact TakeoverAttempts.laterRows.finished
    | exact resolve_finished
    | exact claim_finished
    | exact closePortfolio_finished
    | exact closeEmptied_finished
    | exact potPayout_finished .reward
    | exact matcher_finished
    | exact TradeWithMatcherAttempts.laterRows.finished
    | exact deposit_finished .bankruptcyBuffer
    | exact potPayout_finished .bankruptcyBuffer
    | exact closeMarket_finished

end Percolator.Core.Proofs.Finished

namespace Percolator.Core.Proofs.MarketEach

/-- **Sentence 2f of the never page.** -/
theorem aFinishedMarketStaysFinished : Percolator.Core.Audit.Never.AFinishedMarketStaysFinished :=
  Percolator.Core.Proofs.Finished.aFinishedMarketStaysFinished marketOpSteps
    Percolator.Core.Proofs.Finished.finishedOpSteps

end Percolator.Core.Proofs.MarketEach

namespace Percolator.Core.Proofs.Pays

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A new row of the table makes this fail until it has its own. -/
theorem paysOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, PaysOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_pays
    | exact createMarket_pays
    | exact price_pays
    | exact newPfl_pays
    | exact deposit_pays .portfolio
    | exact withdraw_pays
    | exact deposit_pays .crossMarginBuffer
    | exact potPayout_pays .crossMarginBuffer
    | exact refresh_pays
    | exact TradeSignedAttempts.laterRows.pays
    | exact liquidate_pays
    | exact clear_pays
    | exact windDown_pays
    | exact TakeoverAttempts.laterRows.pays
    | exact resolve_pays
    | exact claim_pays
    | exact closePortfolio_pays
    | exact closeEmptied_pays
    | exact potPayout_pays .reward
    | exact matcher_pays
    | exact TradeWithMatcherAttempts.laterRows.pays
    | exact deposit_pays .bankruptcyBuffer
    | exact potPayout_pays .bankruptcyBuffer
    | exact closeMarket_pays

/-- 2b of the headline page, for the table as it is. -/
theorem paysOnlyItsOwn_holds : PaysOnlyItsOwn := paysOnlyItsOwn paysOpSteps

end Percolator.Core.Proofs.Pays

namespace Percolator.Core.Proofs.Untouch

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A new row of the table makes this fail until it has its own. -/
theorem untouchedOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, UntouchedOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_same.untouched
    | exact createMarket_same.untouched
    | exact price_same.untouched
    | exact newPfl_same.untouched
    | exact (deposit_same .portfolio).untouched
    | exact withdraw_left
    | exact (deposit_same .crossMarginBuffer).untouched
    | exact (potPayout_same .crossMarginBuffer).untouched
    | exact refresh_left
    | exact TradeSignedAttempts.laterRows.untouched
    | exact liquidate_left
    | exact clear_left
    | exact windDown_same.untouched
    | exact TakeoverAttempts.laterRows.untouched
    | exact resolve_same.untouched
    | exact claim_left
    | exact closePortfolio_left
    | exact closeEmptied_left
    | exact (potPayout_same .reward).untouched
    | exact matcher_left
    | exact TradeWithMatcherAttempts.laterRows.untouched
    | exact (deposit_same .bankruptcyBuffer).untouched
    | exact (potPayout_same .bankruptcyBuffer).untouched
    | exact closeMarket_same.untouched

/-- 2a of the headline page, for the table as it is. -/
theorem untouched_holds : Untouched := untouched untouchedOpSteps

end Percolator.Core.Proofs.Untouch

namespace Percolator.Core.Proofs.Lock

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A new row of the table makes this fail until it has its own. -/
theorem lockOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, LockOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact of_same Untouch.initDex_same
    | exact of_same Untouch.createMarket_same
    | exact of_same Untouch.price_same
    | exact of_same Untouch.newPfl_same
    | exact of_same (Untouch.deposit_same .portfolio)
    | exact withdraw_lock
    | exact of_same (Untouch.deposit_same .crossMarginBuffer)
    | exact of_same (Untouch.potPayout_same .crossMarginBuffer)
    | exact refresh_lock
    | exact TradeSignedAttempts.laterRows.lock
    | exact liquidate_lock
    | exact clear_lock
    | exact of_same Untouch.windDown_same
    | exact TakeoverAttempts.laterRows.lock
    | exact of_same Untouch.resolve_same
    | exact claim_lock
    | exact closePortfolio_lock
    | exact closeEmptied_lock
    | exact of_same (Untouch.potPayout_same .reward)
    | exact matcher_lock
    | exact TradeWithMatcherAttempts.laterRows.lock
    | exact of_same (Untouch.deposit_same .bankruptcyBuffer)
    | exact of_same (Untouch.potPayout_same .bankruptcyBuffer)
    | exact of_same Untouch.closeMarket_same

/-- 4c of the headline page, for the table as it is. -/
theorem lockStaysWithSize_holds : LockStaysWithSize := lockStaysWithSize lockOpSteps

end Percolator.Core.Proofs.Lock

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A new row of the table makes this fail until it has its own. -/
theorem heldOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, op ≠ IxOp.updateOracle → HeldOpStep op := by
  intro op listed other
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact absurd rfl other
    | exact initDex_heldStep
    | exact createMarket_heldStep
    | exact newPfl_heldStep
    | exact deposit_held .portfolio
    | exact withdraw_heldStep
    | exact deposit_held .crossMarginBuffer
    | exact potPayout_held .crossMarginBuffer
    | exact refresh_heldStep
    | exact TradeSignedAttempts.laterRows.held
    | exact liquidate_heldStep
    | exact clear_heldStep
    | exact windDown_heldStep
    | exact TakeoverAttempts.laterRows.held
    | exact resolve_heldStep
    | exact claim_heldStep
    | exact closePortfolio_heldStep
    | exact closeEmptied_heldStep
    | exact potPayout_held .reward
    | exact matcher_heldStep
    | exact TradeWithMatcherAttempts.laterRows.held
    | exact deposit_held .bankruptcyBuffer
    | exact potPayout_held .bankruptcyBuffer
    | exact closeMarket_heldStep

/-- **Headline: in a market that never had a bankruptcy, nothing was won.** -/
theorem nothingWonWithoutABankruptcy : NothingWonWithoutABankruptcy :=
  nothingWon_of Never.opsStep heldOpSteps

end Percolator.Core.Proofs.Lent

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lent.nothingWonWithoutABankruptcy"

namespace Percolator.Core.Proofs.Lend

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

/-- A new row of the table makes this fail until it has its own. -/
theorem lendSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, LendStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_lend
    | exact createMarket_lend
    | exact price_lend
    | exact newPfl_lend
    | exact deposit_lend .portfolio
    | exact withdraw_lend
    | exact deposit_lend .crossMarginBuffer
    | exact potPayout_lend .crossMarginBuffer
    | exact refresh_lend
    | exact ⟨_, Percolator.Core.itself, TradeSignedAttempts.laterRows.lend⟩
    | exact liquidate_lend
    | exact clear_lend
    | exact windDown_lend
    | exact ⟨_, Percolator.Core.itself, TakeoverAttempts.laterRows.lend⟩
    | exact resolve_lend
    | exact claim_lend
    | exact closePortfolio_lend
    | exact closeEmptied_lend
    | exact potPayout_lend .reward
    | exact matcher_lend
    | exact ⟨_, Percolator.Core.itself, TradeWithMatcherAttempts.laterRows.lend⟩
    | exact deposit_lend .bankruptcyBuffer
    | exact potPayout_lend .bankruptcyBuffer
    | exact closeMarket_lend

/-- Both sentences about one step. -/
theorem step {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {e : TxEntry} (next : Next dep dex c e c')
    (is : MarketOf c dep.progId dex k) (now : MarketOf c' dep.progId dex k) :
    Within c c' k ∨ (Lends c c' k ∧ NewStays c c' k ∧ ∃ metas sg data calls, e = .ours metas sg data calls ∧
      Signed (byteArrayRead data 0) sg (marketAt c k)) := by
  obtain ⟨reached, -, one⟩ := next
  have sane := (reached_sane opsStep reached).2
  have numbered := reached_numbered opsStep reached
  cases e with
  | other p => exact .inl (.data (other_data reached.2.1 one k is.1).2.1)
  | ours metas sg data calls =>
    have saneAfter := (opsStep dep c c' metas sg data calls reached numbered sane one).2 dex
    have entry : dep.entrypoint = Percolator.Core.program := reached.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    obtain ⟨run, routed, each⟩ := lendSteps _ listed
    have all := Pays.of_call routed (Q := fun b => b = c' → Within c b k ∨
        (Lends c b k ∧ NewStays c b k ∧
        Signed (byteArrayRead data 0) sg (marketAt c k))) entry rfl one
      (fun d ok pid start _ signers done => by
        have within := each d ok (fun x => pid ▸ start ▸ sane x) dex k (pid ▸ start ▸ is)
        -- a market keeps its SOL, so the end of the transaction keeps it
        have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
          refine d.after_acct ok (.inl ?_)
          rw [done]
          exact saneAfter.2.2.2 k (.inr (.inl now))
        unfold Within PricesStay NewStays Lends lent marketAt at within ⊢
        rw [← eq, ← start, ← signers]
        exact within) rfl
    exact all.imp_right fun ⟨lends, new, signed⟩ => ⟨lends, new, metas, sg, data, calls, rfl, signed⟩

/-- **Sentence 7 of the never page.** -/
theorem lendsOnlyOnOldMoney : LendsOnlyOnOldMoney := by
  intro dep dex k c c' e next is now grew
  exact (step next is now).elim (fun h => h.1 grew) fun h => h.1 grew

/-- **Sentence 8 of the never page.** -/
theorem pricesMoveOnlyInAPriceUpdate : PricesMoveOnlyInAPriceUpdate := by
  intro dep dex k c c' e next is now
  exact (step next is now).imp (fun h => (h.2.1 now.2.1).1) fun ⟨_, _, metas, sg, data, calls, eq, signed⟩ =>
    ⟨metas, sg, data, calls, eq, signed⟩

end Percolator.Core.Proofs.Lend

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lend.lendsOnlyOnOldMoney"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lend.pricesMoveOnlyInAPriceUpdate"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach.marketOpSteps"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach.nobodyStuckEver"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach.ownExitEver"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach.aMarketStaysUntilItHasEnded"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach.aMarketDoesNotEndInAMoment"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach.aFinishedMarketStaysFinished"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Pays.paysOnlyItsOwn_holds"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Untouch.untouched_holds"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lock.lockStaysWithSize_holds"
