import Percolator.BufferPools.Proofs.EverybodyOutPool
import Percolator.BufferPools.Audit.BufferPoolsAll
import Percolator.BufferPools.Proofs.DepositRealCore
import Percolator.BufferPools.Proofs.EarningPromises
import Percolator.BufferPools.Proofs.HistoryExample
import Percolator.BufferPools.Proofs.Program
import Percolator.BufferPools.Proofs.ShareFloor
import Percolator.BufferPools.Proofs.ShareRun
import Percolator.BufferPools.Proofs.ShareRunExample
import Percolator.BufferPools.Proofs.WithdrawRealCore

/-! Every promise of the BufferPools program is proved. -/

namespace Percolator.BufferPools.Proofs

theorem bufferPools_promises : Audit.BufferPoolsPromises :=
  ⟨InitPoolPromises.promises, DepositRealCore.deposit_promises, WithdrawRealCore.promises, ClosePromises.close_promises,
    ExitExamples.request_promises, CancelPromises.cancel_promises, ExitExamples.forfeit_promises,
    Program.onlyListed, HistoryExample.history_promises,
    ShareCrossMarginBuffer.crossMarginBufferNeverFalls, ShareLoan.resolvingLosesTheLoan,
        ShareCrossMarginBuffer.resolvedNeverFalls,
    ShareBankruptcyBuffer.bankruptcyBufferFallsOnlyByLosses, ShareBankruptcyBuffer.bankruptcyBufferNeverFallsOtherwise,
        ShareLoan.theKeyStays,
    ShareFloor.cashStaysAboveTheLimit, ShareRun.nobodyGetsLessByWaiting, ShareRun.waitingGainsOnlyRounding,
    EverybodyOutPool.everybodyLeavesThePool⟩

end Percolator.BufferPools.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs."
