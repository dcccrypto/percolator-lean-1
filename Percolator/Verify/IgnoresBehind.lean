import LeanSVM.Verify.HandlerReads
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.ClearPosition
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.CreateMarket
import Percolator.Core.Proofs.InitDex
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.WithdrawRead
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Vote
import Percolator.Incentives.Proofs.AddFirst
import Percolator.Incentives.Proofs.AddTarget
import Percolator.Incentives.Proofs.ApplyRate
import Percolator.Incentives.Proofs.ApplyWeight
import Percolator.Incentives.Proofs.ClaimAllowed
import Percolator.Incentives.Proofs.CloseApplied
import Percolator.Incentives.Proofs.CloseCheckpoint
import Percolator.Incentives.Proofs.Init
import Percolator.Incentives.Proofs.OpenCheckpoint
import Percolator.Incentives.Proofs.OpenPool
import Percolator.Incentives.Proofs.Submit
import Percolator.Incentives.Proofs.VetoAdd
import Percolator.Incentives.Proofs.VetoRate
import Percolator.Incentives.Proofs.VetoWeight
import Percolator.BufferPools.Proofs.CancelRun
import Percolator.BufferPools.Proofs.CloseRun
import Percolator.BufferPools.Proofs.DepositAllowed
import Percolator.BufferPools.Proofs.ForfeitRun
import Percolator.BufferPools.Proofs.InitPoolPromises
import Percolator.BufferPools.Proofs.RequestRun
import Percolator.BufferPools.Proofs.WithdrawAllowed
import Percolator.Matchers.Proofs.LimitQuote
import Percolator.Matchers.Proofs.PropAmmQuoteLoop
import Percolator.Matchers.Proofs.PropAmmSetup
import Percolator.Matchers.Proofs.PropAmmUpdate
import Percolator.Matchers.Proofs.PropAmmNote
import Percolator.Oracles.Proofs.EwmaCrankHandler

/-!
# No operation depends on bytes behind an account's data

One line for every operation that runs a lean-svm `Handler` (the lines with `yes` in `OPS.md`). A new operation adds
its line here.

`IgnoresBehind` says: whatever is in the free bytes behind the data of the accounts, the operation decides the same. It
is refused with the same error, or it writes the same values. It does not say that no such byte is read: a read whose
result is dropped is not excluded. Nor does it cover the calls after the writes and the address checks before the
handler. The full text is at `LeanSVM.Verify.Handler.IgnoresBehind`.
-/
set_option autoImplicit false

namespace Percolator.Verify.IgnoresBehind
open LeanSVM.Verify.DslPdaExt

/-- Core. The operations over a list of passed markets have no line: the refresh (10), the trades (11, 23), closing
broke positions (12) and the takeover (15) are no `Handler`. -/
structure CoreOps : Prop where
  /-- 0 -/
  initDex (signer : PdaSigner (Fin Core.Impl.InitDexAcc.count)) (now : UInt64) :
    (Core.Impl.initDex signer now).toVerifiedHandlerN.IgnoresBehind
  /-- 2 -/
  createMarket (now : UInt64) : (Core.Impl.CreateMarket.create now).IgnoresBehind
  /-- 4 -/
  updateOracle (now : UInt64) : (Core.Impl.NewPrice.newPrice now).IgnoresBehind
  /-- 5 -/
  initPortfolio (now : UInt64) : (Core.Impl.NewPortfolio.init now).IgnoresBehind
  /-- 6 -/
  depositCollateral (now : UInt64) : (Core.Impl.Deposit.collateral now).IgnoresBehind
  /-- 7 -/
  withdrawCollateral (now : UInt64) : (Core.Impl.Withdraw.withdraw now).IgnoresBehind
  /-- 8 -/
  depositCrossMarginBuffer (now : UInt64) : (Core.Impl.Deposit.crossMarginBuffer now).IgnoresBehind
  /-- 9 -/
  withdrawCrossMarginBuffer (now : UInt64) : (Core.Impl.PotPayout.crossMarginBuffer now).IgnoresBehind
  /-- 13 -/
  clearDeadLeg (now : UInt64) : (Core.Impl.ClearPosition.clear now).IgnoresBehind
  /-- 14 -/
  startWindDown (now : UInt64) : (Core.Impl.StartWindDown.windDown now).IgnoresBehind
  /-- 16 -/
  resolveMarket (now : UInt64) : (Core.Impl.Resolve.resolve now).IgnoresBehind
  /-- 17 -/
  claimResolved (now : UInt64) : (Core.Impl.Claim.claim now).IgnoresBehind
  /-- 19 -/
  closeAccount (now : UInt64) : (Core.Impl.ClosePortfolio.closePortfolio now).IgnoresBehind
  /-- 21 -/
  claimReward (now : UInt64) : (Core.Impl.ClaimReward.claim now).IgnoresBehind
  /-- 22 -/
  setPortfolioMatcher (now : UInt64) : (Core.Impl.SetMatcher.setMatcher now).IgnoresBehind
  /-- 24 -/
  depositBankruptcyBuffer (now : UInt64) : (Core.Impl.Deposit.bankruptcyBuffer now).IgnoresBehind
  /-- 25 -/
  withdrawBankruptcyBuffer (now : UInt64) : (Core.Impl.PotPayout.bankruptcyBuffer now).IgnoresBehind
  /-- 26 -/
  closeMarket (now : UInt64) : (Core.Impl.CloseMarket.closeMarket now).IgnoresBehind

theorem coreOps : CoreOps where
  initDex :=
    fun signer now => (Core.Impl.initDex signer now).toVerifiedHandlerN.behind_ignored
      (Core.Proofs.InitDex.bounded signer now)
  createMarket := fun now => (Core.Impl.CreateMarket.create now).behind_ignored (Core.Proofs.CreateMarket.bounded now)
  updateOracle := fun now => (Core.Impl.NewPrice.newPrice now).behind_ignored (Core.Audit.Cranks.price_bounded now)
  initPortfolio := fun now => (Core.Impl.NewPortfolio.init now).behind_ignored (Core.Audit.Cranks.init_bounded now)
  depositCollateral :=
    fun now => (Core.Impl.Deposit.collateral now).behind_ignored (Core.Audit.PayIn.bounded .portfolio now)
  withdrawCollateral := fun now => (Core.Impl.Withdraw.withdraw now).behind_ignored (Core.Proofs.Withdraw.bounded now)
  depositCrossMarginBuffer :=
    fun now => (Core.Impl.Deposit.crossMarginBuffer now).behind_ignored (Core.Audit.PayIn.bounded .crossMarginBuffer
        now)
  withdrawCrossMarginBuffer :=
    fun now => (Core.Impl.PotPayout.crossMarginBuffer now).behind_ignored (Core.Audit.PotPayout.bounded
        .crossMarginBuffer now)
  clearDeadLeg := fun now => (Core.Impl.ClearPosition.clear now).behind_ignored (Core.Proofs.ClearPosition.bounded now)
  startWindDown :=
    fun now => (Core.Impl.StartWindDown.windDown now).behind_ignored (Core.Audit.Cranks.windDown_bounded now)
  resolveMarket := fun now => (Core.Impl.Resolve.resolve now).behind_ignored (Core.Audit.Resolve.resolve_bounded now)
  claimResolved := fun now => (Core.Impl.Claim.claim now).behind_ignored (Core.Audit.Resolve.claim_bounded now)
  closeAccount :=
    fun now => (Core.Impl.ClosePortfolio.closePortfolio now).behind_ignored (Core.Audit.OwnerOps.portfolio_bounded now)
  claimReward := fun now => (Core.Impl.ClaimReward.claim now).behind_ignored (Core.Audit.PotPayout.bounded .reward now)
  setPortfolioMatcher :=
    fun now => (Core.Impl.SetMatcher.setMatcher now).behind_ignored (Core.Audit.OwnerOps.matcher_bounded now)
  depositBankruptcyBuffer := fun now => (Core.Impl.Deposit.bankruptcyBuffer now).behind_ignored
      (Core.Audit.PayIn.bounded .bankruptcyBuffer now)
  withdrawBankruptcyBuffer :=
    fun now => (Core.Impl.PotPayout.bankruptcyBuffer now).behind_ignored (Core.Audit.PotPayout.bounded .bankruptcyBuffer
        now)
  closeMarket :=
    fun now => (Core.Impl.CloseMarket.closeMarket now).behind_ignored (Core.Audit.OwnerOps.market_bounded now)

/-- GovernanceModule -/
structure GovernanceOps : Prop where
  /-- 0 -/
  initRealm (signer : PdaSigner (Fin 4)) (now : UInt64) : (GovernanceModule.OpenRealm.handler signer now).IgnoresBehind
  /-- 1 -/
  lockCoins (now : UInt64) : (GovernanceModule.lockHandler now).IgnoresBehind
  /-- 2 -/
  unlockCoins (now : UInt64) : (GovernanceModule.unlockHandler now).IgnoresBehind
  /-- 3 -/
  createProposal (now : UInt64) : (GovernanceModule.proposeHandler now).IgnoresBehind
  /-- 4 -/
  castVote (now : UInt64) : (GovernanceModule.voteHandler now).toVerifiedHandlerN.IgnoresBehind
  /-- 5 -/
  finalize (now : UInt64) : (GovernanceModule.finalizeHandler now).IgnoresBehind
  /-- 6 -/
  closeEscrow (now : UInt64) : (GovernanceModule.closeEscrowHandler now).IgnoresBehind
  /-- 7 -/
  closeVoteRecord (now : UInt64) : (GovernanceModule.closeRecordHandler now).IgnoresBehind
  /-- 8 -/
  closeProposal (now : UInt64) : (GovernanceModule.closeProposalHandler now).IgnoresBehind
  /-- 9 -/
  veto (now : UInt64) : (GovernanceModule.vetoHandler now).IgnoresBehind

theorem governanceOps : GovernanceOps where
  initRealm :=
    fun signer now => (GovernanceModule.OpenRealm.handler signer now).behind_ignored
      (Governance.Proofs.OpenRealm.bounded signer now)
  lockCoins :=
    fun now => (GovernanceModule.lockHandler now).behind_ignored (Governance.Proofs.Lock.lock_bounded now)
  unlockCoins :=
    fun now => (GovernanceModule.unlockHandler now).behind_ignored (Governance.Proofs.Lock.unlock_bounded now)
  createProposal :=
    fun now => (GovernanceModule.proposeHandler now).behind_ignored (Governance.Proofs.Propose.propose_bounded now)
  castVote :=
    fun now => (GovernanceModule.voteHandler now).toVerifiedHandlerN.behind_ignored
      (Governance.Proofs.Vote.vote_bounded now)
  finalize :=
    fun now => (GovernanceModule.finalizeHandler now).behind_ignored (Governance.Proofs.Decide.finalize_bounded now)
  closeEscrow :=
    fun now => (GovernanceModule.closeEscrowHandler now).behind_ignored (Governance.Proofs.Close.escrow_bounded now)
  closeVoteRecord :=
    fun now => (GovernanceModule.closeRecordHandler now).behind_ignored (Governance.Proofs.Vote.record_bounded now)
  closeProposal :=
    fun now => (GovernanceModule.closeProposalHandler now).behind_ignored
      (Governance.Proofs.Close.proposal_bounded now)
  veto :=
    fun now => (GovernanceModule.vetoHandler now).behind_ignored (Governance.Proofs.Decide.veto_bounded now)

/-- IncentivesModule -/
structure IncentivesOps : Prop where
  /-- 0 -/
  init (now : UInt64) : (Incentives.init now).IgnoresBehind
  /-- 1 -/
  openPool (now : UInt64) : (Incentives.openPool now).toVerifiedHandlerN.IgnoresBehind
  /-- 2 -/
  submit (now : UInt64) : (Incentives.submit now).IgnoresBehind
  /-- 3 -/
  claim (signer : PdaSigner (Fin Incentives.ClaimAcc.count)) (now : UInt64) :
    (Incentives.claim signer now).IgnoresBehind
  /-- 4 -/
  applyRate (now : UInt64) : (Incentives.applyRate now).toVerifiedHandlerN.IgnoresBehind
  /-- 5 -/
  addFirst (now : UInt64) : (Incentives.addFirst now).toVerifiedHandlerN.IgnoresBehind
  /-- 6 -/
  closeCheckpoint (now : UInt64) : (Incentives.closeCheckpoint now).IgnoresBehind
  /-- 7 -/
  closeApplied (now : UInt64) : (Incentives.closeApplied now).IgnoresBehind
  /-- 8 -/
  vetoRate (now : UInt64) : (Incentives.vetoRate now).IgnoresBehind
  /-- 9 -/
  addTarget (now : UInt64) : (Incentives.addTarget now).toVerifiedHandlerN.IgnoresBehind
  /-- 10 -/
  vetoWeight (now : UInt64) : (Incentives.vetoWeight now).IgnoresBehind
  /-- 11 -/
  vetoAdd (now : UInt64) : (Incentives.vetoAdd now).IgnoresBehind
  /-- 12 -/
  applyWeight (now : UInt64) : (Incentives.applyWeight now).toVerifiedHandlerN.IgnoresBehind
  /-- 13 -/
  openCheckpoint (now : UInt64) : (Incentives.openCheckpoint now).toVerifiedHandlerN.IgnoresBehind

theorem incentivesOps : IncentivesOps where
  init := fun now => (Incentives.init now).behind_ignored (Incentives.init_bounded now)
  openPool := fun now => (Incentives.openPool now).toVerifiedHandlerN.behind_ignored (Incentives.pool_bounded now)
  submit := fun now => (Incentives.submit now).behind_ignored (Incentives.submit_bounded now)
  claim := fun signer now =>
    (Incentives.claim signer now).behind_ignored (Incentives.claim_bounded signer now)
  applyRate :=
    fun now => (Incentives.applyRate now).toVerifiedHandlerN.behind_ignored (Incentives.rateApply_bounded now)
  addFirst := fun now => (Incentives.addFirst now).toVerifiedHandlerN.behind_ignored (Incentives.first_bounded now)
  closeCheckpoint :=
    fun now => (Incentives.closeCheckpoint now).behind_ignored (Incentives.checkpoint_bounded now)
  closeApplied :=
    fun now => (Incentives.closeApplied now).behind_ignored (Incentives.applied_bounded now)
  vetoRate := fun now => (Incentives.vetoRate now).behind_ignored (Incentives.rate_bounded now)
  addTarget :=
    fun now => (Incentives.addTarget now).toVerifiedHandlerN.behind_ignored (Incentives.addTarget_bounded now)
  vetoWeight :=
    fun now => (Incentives.vetoWeight now).behind_ignored (Incentives.weight_bounded now)
  vetoAdd := fun now => (Incentives.vetoAdd now).behind_ignored (Incentives.add_bounded now)
  applyWeight :=
    fun now => (Incentives.applyWeight now).toVerifiedHandlerN.behind_ignored (Incentives.weightApply_bounded now)
  openCheckpoint :=
    fun now => (Incentives.openCheckpoint now).toVerifiedHandlerN.behind_ignored (Incentives.open_bounded now)

/-- BufferPoolsModule -/
structure BufferPoolsOps : Prop where
  /-- 0 and 7 -/
  initPool (kind : BufferPoolsModule.PoolKind) (now : UInt64) :
    (BufferPoolsModule.initPool kind now).toVerifiedHandlerN.IgnoresBehind
  /-- 1 -/
  deposit (now : UInt64) : (BufferPoolsModule.deposit now).IgnoresBehind
  /-- 2 and 8 -/
  withdraw (kind : BufferPoolsModule.PoolKind) (signer : PdaSigner (Fin BufferPoolsModule.Withdraw.count)) (now :
      UInt64) :
    (BufferPoolsModule.withdraw kind signer now).IgnoresBehind
  /-- 3 -/
  closeReceipt (now : UInt64) : (BufferPoolsModule.closeReceipt now).IgnoresBehind
  /-- 4 -/
  request (now : UInt64) : (BufferPoolsModule.request now).IgnoresBehind
  /-- 5 -/
  cancel (now : UInt64) : (BufferPoolsModule.cancel now).IgnoresBehind
  /-- 6 -/
  forfeit (now : UInt64) : (BufferPoolsModule.forfeit now).IgnoresBehind

theorem bufferPoolsOps : BufferPoolsOps where
  initPool := fun kind now =>
    (BufferPoolsModule.initPool kind now).toVerifiedHandlerN.behind_ignored
      (BufferPools.Proofs.InitPoolPromises.bounded kind now)
  deposit :=
    fun now => (BufferPoolsModule.deposit now).behind_ignored (BufferPools.Proofs.DepositAllowed.bounded now)
  withdraw := fun kind signer now =>
    (BufferPoolsModule.withdraw kind signer now).behind_ignored (BufferPools.Proofs.WithdrawAllowed.bounded kind now)
  closeReceipt :=
    fun now => (BufferPoolsModule.closeReceipt now).behind_ignored (BufferPools.Proofs.CloseRun.close_bounded now)
  request :=
    fun now => (BufferPoolsModule.request now).behind_ignored (BufferPools.Proofs.RequestRun.request_bounded now)
  cancel := fun now => (BufferPoolsModule.cancel now).behind_ignored (BufferPools.Proofs.CancelRun.cancel_bounded now)
  forfeit :=
    fun now => (BufferPoolsModule.forfeit now).behind_ignored (BufferPools.Proofs.ForfeitRun.forfeit_bounded now)

/-- EwmaOracle: one handler for each price source. `Init` is not a `Handler` yet. -/
structure EwmaOps : Prop where
  /-- 1, Crank -/
  crankCustom (now : UInt64) : (EwmaOracle.crank EwmaOracle.customRead now).IgnoresBehind
  crankPyth (ts now : UInt64) : (EwmaOracle.crank (EwmaOracle.pythRead ts) now).IgnoresBehind
  crankChainlink (now : UInt64) : (EwmaOracle.crank EwmaOracle.chainlinkRead now).IgnoresBehind
  crankSwitchboard (now : UInt64) : (EwmaOracle.crank EwmaOracle.switchboardRead now).IgnoresBehind
theorem ewmaOps : EwmaOps where
  crankCustom :=
    fun now => (EwmaOracle.crank EwmaOracle.customRead now).behind_ignored
      (Oracles.Proofs.EwmaCrankHandler.custom_bounded now)
  crankPyth :=
    fun ts now => (EwmaOracle.crank (EwmaOracle.pythRead ts) now).behind_ignored
      (Oracles.Proofs.EwmaCrankHandler.pyth_bounded ts now)
  crankChainlink :=
    fun now => (EwmaOracle.crank EwmaOracle.chainlinkRead now).behind_ignored
      (Oracles.Proofs.EwmaCrankHandler.chainlink_bounded now)
  crankSwitchboard :=
    fun now => (EwmaOracle.crank EwmaOracle.switchboardRead now).behind_ignored
      (Oracles.Proofs.EwmaCrankHandler.switchboard_bounded now)

/-- PropAmm -/
structure PropAmmOps : Prop where
  /-- 0 -/
  init : PropAmm.initHandler.IgnoresBehind
  /-- 1 -/
  update : PropAmm.updateHandler.IgnoresBehind
  /-- 2 -/
  quote (now : Oracle.Now) : (PropAmm.quoteSteps now.time now.slot).IgnoresBehind
  /-- 3 -/
  note (now : Oracle.Now) : (PropAmm.noteHandler now).IgnoresBehind

theorem propAmmOps : PropAmmOps where
  init := PropAmm.initHandler.behind_ignored PropAmm.Proofs.init_bounded
  update := PropAmm.updateHandler.behind_ignored PropAmm.Proofs.update_bounded
  quote := fun now =>
    (PropAmm.quoteSteps now.time now.slot).behind_ignored (PropAmm.Steps.quote_bounded ⟨now.slot, now.time⟩)
  note := fun now => (PropAmm.noteHandler now).behind_ignored (PropAmm.Proofs.note_bounded now)

/-- LimitMatcher -/
structure LimitMatcherOps : Prop where
  /-- 0 -/
  initBook : LimitBook.initHandler.IgnoresBehind
  /-- 1 -/
  placeOrder : LimitBook.placeHandler.IgnoresBehind
  /-- 2 -/
  fillOrders (time slot : UInt64) : (LimitBook.quoteSteps time slot).IgnoresBehind
  /-- 3 -/
  cancelOrder : LimitBook.cancelHandler.IgnoresBehind
  /-- 4 -/
  cancelAll : LimitBook.cancelAllHandler.IgnoresBehind
  /-- 5 -/
  crankTrailing : LimitBook.crankHandler.IgnoresBehind

theorem limitMatcherOps : LimitMatcherOps where
  initBook := LimitBook.initHandler.behind_ignored LimitBook.Proofs.init_bounded
  placeOrder := LimitBook.placeHandler.behind_ignored LimitBook.Proofs.place_bounded
  fillOrders := fun time slot =>
    (LimitBook.quoteSteps time slot).behind_ignored (LimitBook.Proofs.quote_bounded slot time)
  cancelOrder := LimitBook.cancelHandler.behind_ignored LimitBook.Proofs.cancel_bounded
  cancelAll := LimitBook.cancelAllHandler.behind_ignored LimitBook.Proofs.cancelAll_bounded
  crankTrailing := LimitBook.crankHandler.behind_ignored LimitBook.Proofs.crank_bounded

end Percolator.Verify.IgnoresBehind

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.IgnoresBehind."
