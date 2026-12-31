import LeanSVM.Verify.TransactionStepFacts
import Percolator.Core.Program

/-!
# The Core program: an instruction it does not list is refused

Each operation has its own file with its own statements; this one is about the table of `Core.Program` as a whole.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Program
open LeanSVM LeanSVM.Verify Percolator Percolator.Core

/-- The first bytes the program accepts today. -/
def opcodes : List UInt8 :=
  [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio, IxOp.depositCollateral,
    IxOp.withdrawCollateral, IxOp.depositCrossMarginBuffer, IxOp.withdrawCrossMarginBuffer, IxOp.refreshLeg, IxOp.trade,
    IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown, IxOp.takeover, IxOp.resolveMarket, IxOp.claimResolved,
    IxOp.closeAccount, IxOp.claimReward, IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher, IxOp.depositBankruptcyBuffer,
    IxOp.withdrawBankruptcyBuffer, IxOp.closeMarket, IxOp.closeEmptied]

/-- A call that succeeds has instruction data, and its first byte is in the list. So an empty instruction and any
other first byte are refused, whatever the accounts and the signers are. -/
def OnlyListed : Prop := ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey),
  AgaveTxBounds c ms sg ix → Ran program c ms sg ix pid c' → 0 < ix.size ∧ byteArrayRead ix 0 ∈ opcodes

end Percolator.Core.Audit.Program
