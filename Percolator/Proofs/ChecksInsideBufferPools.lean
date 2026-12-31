import Percolator.Audit.ChecksInside
import Percolator.BufferPools.Proofs.CancelRun
import Percolator.BufferPools.Proofs.CloseRun
import Percolator.BufferPools.Proofs.DepositAllowed
import Percolator.BufferPools.Proofs.ForfeitRun
import Percolator.BufferPools.Proofs.InitPoolPromises
import Percolator.BufferPools.Proofs.RequestRun
import Percolator.BufferPools.Proofs.WithdrawAllowed

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec
open Percolator.BufferPools.Proofs

namespace ChecksInside.BufferPools

theorem initCrossMarginBufferRow : ChecksInside initCrossMarginBufferEntry := by
  have same : initCrossMarginBufferEntry = CheckedDispatch.exactly InitPool.count
      (Handler.createEntry (newPool .crossMarginBuffer) (initPool .crossMarginBuffer) PErr.aliasedAccounts)
          Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.create _ _ _ (InitPoolPromises.bounded .crossMarginBuffer))

theorem withdrawCrossMarginBufferRow : ChecksInside withdrawCrossMarginBufferEntry := by
  have same : withdrawCrossMarginBufferEntry = CheckedDispatch.exactly Withdraw.count
      (Handler.entryPda ((poolSigns .crossMarginBuffer).storedBump Withdraw.pool Pool.bumpOff) (withdraw
          .crossMarginBuffer)
        PErr.aliasedAccounts) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.signed _ _ _ _ fun _ => WithdrawAllowed.bounded .crossMarginBuffer)

theorem initBankruptcyBufferRow : ChecksInside initBankruptcyBufferEntry := by
  have same : initBankruptcyBufferEntry = CheckedDispatch.exactly InitPool.count
      (Handler.createEntry (newPool .bankruptcyBuffer) (initPool .bankruptcyBuffer) PErr.aliasedAccounts)
          Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.create _ _ _ (InitPoolPromises.bounded .bankruptcyBuffer))

theorem withdrawBankruptcyBufferRow : ChecksInside withdrawBankruptcyBufferEntry := by
  have same : withdrawBankruptcyBufferEntry = CheckedDispatch.exactly Withdraw.count
      (Handler.entryPda ((poolSigns .bankruptcyBuffer).storedBump Withdraw.pool Pool.bumpOff) (withdraw
          .bankruptcyBuffer)
        PErr.aliasedAccounts) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.signed _ _ _ _ fun _ => WithdrawAllowed.bounded .bankruptcyBuffer)

theorem depositRow : ChecksInside depositEntry := by
  rw [DepositRun.depositEntry_eq]
  exact .exactly _ _ (.handler _ _ DepositAllowed.bounded)

theorem closeReceiptRow : ChecksInside closeReceiptEntry := by
  rw [CloseRun.closeReceiptEntry_eq]
  exact .exactly _ _ (.handler _ _ CloseRun.close_bounded)

theorem requestRow : ChecksInside requestEntry := by
  rw [RequestRun.requestEntry_eq]
  exact .exactly _ _ (.handler _ _ RequestRun.request_bounded)

theorem cancelRow : ChecksInside cancelEntry := by
  rw [CancelRun.cancelEntry_eq]
  exact .exactly _ _ (.handler _ _ CancelRun.cancel_bounded)

theorem forfeitRow : ChecksInside forfeitEntry := by
  rw [ForfeitRun.forfeitEntry_eq]
  exact .exactly _ _ (.handler _ _ ForfeitRun.forfeit_bounded)

end ChecksInside.BufferPools

theorem bufferPoolsChecksInside : BufferPoolsChecksInside := by
  unfold BufferPoolsChecksInside
  rw [dispatch_rows]
  refine .table _ _ fun r member => ?_
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ChecksInside.BufferPools.initCrossMarginBufferRow
  · exact ChecksInside.BufferPools.depositRow
  · exact ChecksInside.BufferPools.withdrawCrossMarginBufferRow
  · exact ChecksInside.BufferPools.closeReceiptRow
  · exact ChecksInside.BufferPools.requestRow
  · exact ChecksInside.BufferPools.cancelRow
  · exact ChecksInside.BufferPools.forfeitRow
  · exact ChecksInside.BufferPools.initBankruptcyBufferRow
  · exact ChecksInside.BufferPools.withdrawBankruptcyBufferRow

end Percolator
