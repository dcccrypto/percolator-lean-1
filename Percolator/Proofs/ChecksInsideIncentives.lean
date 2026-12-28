import Percolator.Audit.ChecksInside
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

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify Percolator.Incentives

namespace ChecksInside.Incentives

theorem initRow : ChecksInside initEntry := by
  have same : initEntry = CheckedDispatch.exactly 3
      (Handler.entryPda initAuthority fun _ now => init now) refused := rfl
  rw [same]
  exact .exactly _ _ (.signed _ _ _ _ fun _ => init_bounded)

theorem claimRow : ChecksInside claimEntry := by
  have same : claimEntry = CheckedDispatch.exactly 8
      (Handler.entryPda mintAuthority claim) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.signed _ _ _ _ claim_bounded)

theorem openPoolRow : ChecksInside openPoolEntry := by
  have same : openPoolEntry = CheckedDispatch.exactly 5
      (Handler.createEntry newPool openPool Err.invalidAccountData) refused := rfl
  rw [same]
  exact .exactly _ _ (.create _ _ _ pool_bounded)

theorem applyRateRow : ChecksInside applyRateEntry := by
  have same : applyRateEntry = CheckedDispatch.exactly 5
      (Handler.createEntry rateMark applyRate Err.invalidAccountData) refused := rfl
  rw [same]
  exact .exactly _ _ (.create _ _ _ rateApply_bounded)

theorem addFirstRow : ChecksInside addFirstEntry := by
  have same : addFirstEntry = CheckedDispatch.exactly 5
      (Handler.createEntry firstTarget addFirst Err.invalidAccountData) refused := rfl
  rw [same]
  exact .exactly _ _ (.create _ _ _ first_bounded)

theorem addTargetRow : ChecksInside addTargetEntry := by
  have same : addTargetEntry = CheckedDispatch.exactly 6
      (Handler.createEntry addedTarget addTarget Err.invalidAccountData) refused := rfl
  rw [same]
  exact .exactly _ _ (.create _ _ _ addTarget_bounded)

theorem applyWeightRow : ChecksInside applyWeightEntry := by
  have same : applyWeightEntry = CheckedDispatch.exactly 6
      (Handler.createEntry weightMark applyWeight Err.invalidAccountData) refused := rfl
  rw [same]
  exact .exactly _ _ (.create _ _ _ weightApply_bounded)

theorem openCheckpointRow : ChecksInside openCheckpointEntry := by
  have same : openCheckpointEntry = CheckedDispatch.exactly 6
      (Handler.createEntry newCheckpoint openCheckpoint Err.invalidAccountData) refused := rfl
  rw [same]
  exact .exactly _ _ (.create _ _ _ open_bounded)

theorem submitRow : ChecksInside submitEntry := by
  rw [submitEntry_eq]
  exact .exactly _ _ (.handler _ _ submit_bounded)

theorem closeCheckpointRow : ChecksInside closeCheckpointEntry := by
  rw [checkpointEntry_eq]
  exact .exactly _ _ (.handler _ _ checkpoint_bounded)

theorem closeAppliedRow : ChecksInside closeAppliedEntry := by
  rw [appliedEntry_eq]
  exact .exactly _ _ (.handler _ _ applied_bounded)

theorem vetoRateRow : ChecksInside vetoRateEntry := by
  rw [rateEntry_eq]
  exact .exactly _ _ (.handler _ _ rate_bounded)

theorem vetoWeightRow : ChecksInside vetoWeightEntry := by
  rw [weightEntry_eq]
  exact .exactly _ _ (.handler _ _ weight_bounded)

theorem vetoAddRow : ChecksInside vetoAddEntry := by
  rw [addEntry_eq]
  exact .exactly _ _ (.handler _ _ add_bounded)

end ChecksInside.Incentives

theorem incentivesChecksInside : IncentivesChecksInside := by
  unfold IncentivesChecksInside
  rw [entry_rows]
  refine .table _ _ fun r member => ?_
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ChecksInside.Incentives.initRow
  · exact ChecksInside.Incentives.openPoolRow
  · exact ChecksInside.Incentives.submitRow
  · exact ChecksInside.Incentives.claimRow
  · exact ChecksInside.Incentives.applyRateRow
  · exact ChecksInside.Incentives.addFirstRow
  · exact ChecksInside.Incentives.closeCheckpointRow
  · exact ChecksInside.Incentives.closeAppliedRow
  · exact ChecksInside.Incentives.vetoRateRow
  · exact ChecksInside.Incentives.addTargetRow
  · exact ChecksInside.Incentives.vetoWeightRow
  · exact ChecksInside.Incentives.vetoAddRow
  · exact ChecksInside.Incentives.applyWeightRow
  · exact ChecksInside.Incentives.openCheckpointRow

end Percolator
