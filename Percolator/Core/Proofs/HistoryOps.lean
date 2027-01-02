import Percolator.Core.Proofs.TakeoverAttempts
import Percolator.Core.Proofs.TradeSignedAttempts
import Percolator.Core.Proofs.TradeWithMatcherAttempts
import Percolator.Core.Proofs.CreateMarketStep
import Percolator.Core.Proofs.ExitRelease
import Percolator.Core.Proofs.HistoryMoneyAll
import Percolator.Core.Proofs.InitDex
import Percolator.Core.Proofs.OwnerStep
import Percolator.Core.Proofs.PayStep
import Percolator.Core.Proofs.PortfolioSteps
import Percolator.Core.Proofs.PotPayoutStep
import Percolator.Core.Proofs.ResolveStep
import Percolator.Core.Proofs.WithdrawCollateralKept

/-!
# Every operation of the table is a step of a history

`opsStep` collects the step of each row of `rows`: a new row makes `saneOpStep_all` fail until it has its own. With it
every DEX stays sane (`staysSane`). That nobody's money gets stuck needs the markets' statuses too
(`MarketEach.nobodyStuckEver`).
-/

namespace Percolator.Core.Proofs.Never

open Percolator LeanSVM LeanSVM.Verify

theorem saneOpStep_all (op : UInt8) : SaneOpStep op := by
  by_cases listed : ∃ run, (op, run) ∈ Percolator.Core.rows
  · obtain ⟨run, member⟩ := listed
    simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    all_goals first
      | exact Proofs.InitDex.saneOpStep_initDex
      | exact Proofs.CreateMarket.saneOpStep_createMarket
      | exact Proofs.OwnerStep.price_opStep
      | exact Proofs.OwnerStep.newPfl_opStep
      | exact saneOpStep_depositCollateral
      | exact Proofs.Withdraw.saneOpStep_withdraw
      | exact saneOpStep_depositCrossMarginBuffer
      | exact Proofs.PotPayout.saneOpStep_withdrawCrossMarginBuffer
      | exact saneOpStep_refresh
      | exact TradeSignedAttempts.firstRows.sane
      | exact saneOpStep_liquidate
      | exact saneOpStep_clearDeadLeg
      | exact Proofs.OwnerStep.windDown_opStep
      | exact TakeoverAttempts.firstRows.sane
      | exact Proofs.Resolve.resolve_opStep
      | exact Proofs.Resolve.claim_opStep
      | exact Proofs.OwnerStep.closePortfolio_opStep
      | exact Proofs.OwnerStep.closeEmptied_opStep
      | exact Proofs.PotPayout.saneOpStep_claimReward
      | exact Proofs.OwnerStep.matcher_opStep
      | exact TradeWithMatcherAttempts.firstRows.sane
      | exact saneOpStep_depositBankruptcyBuffer
      | exact Proofs.PotPayout.saneOpStep_withdrawBankruptcyBuffer
      | exact Proofs.OwnerStep.closeMarket_opStep
  -- no call with another first byte succeeds
  · intro dep c c' metas sg data calls reached _ _ byte one
    have entry : dep.entrypoint = Percolator.Core.program := reached.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have found := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    rw [byte] at found
    obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp (show op ∈ Percolator.Core.rows.map Prod.fst from found)
    exact absurd ⟨run, member⟩ listed

/-- **The list of operations is complete.** -/
theorem opsStep : OpsStep := opsStep_of saneOpStep_all

/-- **Headline 0.** -/
theorem staysSane : Audit.Headline.StaysSane := HistoryMoneyAll.staysSane opsStep

/-- **Sentence 9 of the never page.** -/
theorem countsAreExact : Audit.Never.CountsAreExact := fun _ _ dex reached =>
  Proofs.Exact.reached_exact_of opsStep reached dex

/-- **Sentences 2a, 2b and 2c of the never page.** -/
theorem rulesStay : Audit.Never.RulesNeverChange ∧ Audit.Never.ADexStays ∧ Audit.Never.NumbersAreNew :=
  ⟨rulesNeverChange opsStep, aDexStays opsStep, numbersAreNew opsStep⟩

/-- **Sentence 5 of the never page.** -/
theorem recordsFollowTheVault : Audit.Never.RecordsFollowTheVault := by
  intro dep dex c c' e next only
  obtain ⟨reached, is, one⟩ := next
  have money := HistoryMoneyAll.vaults_cover opsStep reached
  have does := (money_entry opsStep HistoryMoneyAll.opMoney_all reached money one).2
  exact (does.books dex is only (money.safe dex is only)).2

/-- **Sentence 5b of the never page.** -/
theorem aNewDexStartsWithNothing : Audit.Never.ANewDexStartsWithNothing := fun _ dex _ _ _ reached one new is =>
  (money_entry opsStep HistoryMoneyAll.opMoney_all reached (HistoryMoneyAll.vaults_cover opsStep reached) one).2.empty
    dex is new

/-- **Sentence 10 of the never page.** -/
theorem everyRecordNamesARealDex : Audit.Never.EveryRecordNamesARealDex := fun _ _ _ _ reached names => by
  obtain ⟨-, owner, size, marker⟩ := namedDexIsReal opsStep reached names
  exact ⟨owner, size, marker⟩

end Percolator.Core.Proofs.Never
