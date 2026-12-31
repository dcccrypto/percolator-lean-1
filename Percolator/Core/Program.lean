import LeanSVM.Verify.DispatchRows
import Percolator.Core.Compiled.Portfolio
import Percolator.Core.Compiled.Takeover
import Percolator.Core.Compiled.Trade
import Percolator.Core.Impl.InitDex
import Percolator.Core.Impl.CreateMarket
import Percolator.Core.Impl.NewPrice
import Percolator.Core.Impl.NewPortfolio
import Percolator.Core.Impl.Deposit
import Percolator.Core.Impl.WithdrawCollateral
import Percolator.Core.Impl.PotPayout
import Percolator.Core.Impl.ClaimReward
import Percolator.Core.Impl.ClearPosition
import Percolator.Core.Impl.StartWindDown
import Percolator.Core.Impl.Resolve
import Percolator.Core.Impl.Claim
import Percolator.Core.Impl.ClosePortfolio
import Percolator.Core.Impl.SetMatcher
import Percolator.Core.Impl.CloseMarket

/-!
# The Core program: one row for each operation

The first data byte picks the row; a byte without a row is refused. Every entry is a declared handler of `Impl`, or a
walk or a batch of offers declared there: `coreChecksInside` in `Percolator/Proofs/ChecksInsideCore.lean`.
-/
set_option autoImplicit false

namespace Percolator.Core
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator Percolator.Core.Impl

def Impl.initDexBody (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createAccountEntry (.token dexVault) initDex (input := input))

/-- Exactly the six accounts: any other number is refused. -/
def Impl.initDexEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly InitDexAcc.count initDexBody (input := input)

def Impl.CreateMarket.createEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly create LeanSVM.getClockSlot PErr.aliasedAccounts input

def Impl.NewPrice.priceEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly newPrice LeanSVM.getClockSlot 1 input

def Impl.NewPortfolio.initEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly init LeanSVM.getClockSlot PErr.aliasedAccounts input

def Impl.Deposit.collateralEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly collateral LeanSVM.getClockSlot PErr.aliasedAccounts input

def Impl.Deposit.crossMarginBufferEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly crossMarginBuffer LeanSVM.getClockSlot PErr.aliasedAccounts input

def Impl.Deposit.bankruptcyBufferEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly bankruptcyBuffer LeanSVM.getClockSlot PErr.aliasedAccounts input

def Impl.Withdraw.withdrawEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry withdraw LeanSVM.getClockSlot PErr.aliasedAccounts input

def Impl.PotPayout.crossMarginBufferEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly crossMarginBuffer LeanSVM.getClockSlot PErr.aliasedAccounts input

def Impl.PotPayout.bankruptcyBufferEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly bankruptcyBuffer LeanSVM.getClockSlot PErr.aliasedAccounts input

def Impl.ClaimReward.claimEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly claim LeanSVM.getClockSlot PErr.aliasedAccounts input

def Impl.ClearPosition.clearEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly clear LeanSVM.getClockSlot PErr.aliasedAccounts input

def Impl.StartWindDown.windDownEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly windDown LeanSVM.getClockSlot 1 input

def Impl.Resolve.resolveEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly resolve LeanSVM.getClockSlot 1 input

def Impl.Claim.claimEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly claim LeanSVM.getClockSlot 1 input

def Impl.ClosePortfolio.closePortfolioEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly closePortfolio LeanSVM.getClockSlot 1 input

def Impl.ClosePortfolio.closeEmptiedEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly closeEmptied LeanSVM.getClockSlot 1 input

def Impl.SetMatcher.setMatcherEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly setMatcher LeanSVM.getClockSlot 1 input

def Impl.CloseMarket.closeMarketEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly closeMarket LeanSVM.getClockSlot 1 input

def rows : OpcodeRows :=
  [(IxOp.initDex, initDexEntry),
   (IxOp.createMarket, CreateMarket.createEntry),
   (IxOp.updateOracle, NewPrice.priceEntry),
   (IxOp.initPortfolio, NewPortfolio.initEntry),
   (IxOp.depositCollateral, Deposit.collateralEntry),
   (IxOp.withdrawCollateral, Withdraw.withdrawEntry),
   (IxOp.depositCrossMarginBuffer, Deposit.crossMarginBufferEntry),
   (IxOp.withdrawCrossMarginBuffer, PotPayout.crossMarginBufferEntry),
   (IxOp.refreshLeg, PortfolioProgram.refresh.entry),
   (IxOp.trade, Trade.entry),
   (IxOp.liquidate, PortfolioProgram.closeBroken.entry),
   (IxOp.clearDeadLeg, ClearPosition.clearEntry),
   (IxOp.startWindDown, StartWindDown.windDownEntry),
   (IxOp.takeover, TakeoverProgram.entry),
   (IxOp.resolveMarket, Resolve.resolveEntry),
   (IxOp.claimResolved, Claim.claimEntry),
   (IxOp.closeAccount, ClosePortfolio.closePortfolioEntry),
   (IxOp.claimReward, ClaimReward.claimEntry),
   (IxOp.setPortfolioMatcher, SetMatcher.setMatcherEntry),
   (IxOp.tradeWithMatcher, TradeWithMatcher.entry),
   (IxOp.depositBankruptcyBuffer, Deposit.bankruptcyBufferEntry),
   (IxOp.withdrawBankruptcyBuffer, PotPayout.bankruptcyBufferEntry),
   (IxOp.closeMarket, CloseMarket.closeMarketEntry),
   (IxOp.closeEmptied, ClosePortfolio.closeEmptiedEntry)]

def program (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows Err.invalidInstructionData input)

def runProgram (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (program input) s

end Percolator.Core
