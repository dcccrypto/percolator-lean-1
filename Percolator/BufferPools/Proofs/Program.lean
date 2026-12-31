import LeanSVM.Verify.HandlerMeets
import Percolator.BufferPools.Audit.BufferPoolsAll

/-! # `BufferPoolsModule.dispatch` runs only the handlers of its table -/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.Program
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator.BufferPoolsModule

theorem onlyListed : Percolator.BufferPools.Audit.OnlyListed := by
  intro c c' ms sg ix pid bounds ran
  rw [dispatch_rows] at ran
  obtain ⟨long, _, member, _⟩ := ran.row bounds (by decide)
  exact ⟨long, show byteArrayRead ix 0 ∈ rows.map Prod.fst from List.mem_map_of_mem (f := Prod.fst) member⟩

end Percolator.BufferPools.Proofs.Program

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.Program."
