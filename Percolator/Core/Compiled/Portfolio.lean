import LeanSVM.Verify.PassedWalkCommand
import Percolator.Core.Impl.PortfolioWalk

/-!
# Refresh and Op 12, as compiled

`svm_passed_walk` writes the entry of a walk declared in `Impl/PortfolioWalk.lean` and proves that it is the walk's
(`refresh.entry_eq`, `closeBroken.entry_eq`).
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.PortfolioProgram

open LeanSVM LeanSVM.Verify Percolator

svm_passed_walk refresh := Percolator.Core.Impl.PortfolioWalk.refresh
-- Op 12 writes its mark only when it closed something: the built-in proof does not look into that choice
theorem closeBroken.wf.table : Percolator.Core.Impl.PortfolioWalk.closeBroken.TableFits := by
  refine ⟨_, List.mem_of_find?_eq_some
    (p := fun q => q.1 == Percolator.Core.Impl.PortfolioWalk.closeBroken.table.acc) rfl, rfl, rfl, by decide,
    fun a st sums => ?_⟩
  repeat' first
    | exact LeanSVM.Verify.PassedWalk.fits_nil _
    | refine LeanSVM.Verify.PassedWalk.fits_put (by decide) ?_
    | split
    | dsimp only [Percolator.Core.Impl.PortfolioWalk.closeBroken, Percolator.Core.Impl.PortfolioWalk.walk,
        LeanSVM.Verify.DslBranch.condWrites]

svm_passed_walk closeBroken := Percolator.Core.Impl.PortfolioWalk.closeBroken

end Percolator.Core.Impl.PortfolioProgram
