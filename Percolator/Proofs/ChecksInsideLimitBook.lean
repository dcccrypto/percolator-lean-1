import Percolator.Audit.ChecksInside
import Percolator.Matchers.Proofs.LimitBook
import Percolator.Matchers.Proofs.LimitQuote

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify Percolator.LimitBook Percolator.LimitBook.Proofs

theorem limitBookChecksInside : LimitBookChecksInside := by
  have table : LimitBook.entry = CheckedDispatch.dispatchRows LimitBook.rows PErr.invalidInstruction := rfl
  unfold LimitBookChecksInside
  rw [table]
  refine .table _ _ fun r member => ?_
  simp only [LimitBook.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [initEntry_eq]
    exact .exactly _ _ (.handler _ _ fun _ => init_bounded)
  · rw [placeEntry_eq]
    exact .exactly _ _ (.handler _ _ fun _ => place_bounded)
  · rw [quoteEntry_eq]
    exact .exactly _ _ (.timed _ _ fun now => quote_bounded now.slot now.unixTime)
  · rw [cancelEntry_eq]
    exact .exactly _ _ (.handler _ _ fun _ => cancel_bounded)
  · rw [cancelAllEntry_eq]
    exact .exactly _ _ (.handler _ _ fun _ => cancelAll_bounded)
  · rw [crankEntry_eq]
    exact .exactly _ _ (.handler _ _ fun _ => crank_bounded)

end Percolator
