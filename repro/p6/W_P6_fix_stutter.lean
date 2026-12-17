import Percolator.Verify.PromiseCrossProgram6
open Percolator.Verify.PromiseCrossProgram6 Percolator.Verify.AbstractRelyGuarantee
theorem relyOf_refl (j : Fin 6) (s : W) : relyOf j s s := by
  rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (simp [relyOf]; try omega)
theorem stutter_compose {r a cap : Nat} {s₀ sₙ : W} (hSafe : GlobalSafe r a cap s₀)
    (hTr : Star (fun s s' => s' = s ∨ MultiModuleStep (percolator6 r a cap) s s') s₀ sₙ) : GlobalSafe r a cap sₙ := by
  induction hTr with
  | refl => exact hSafe
  | step _ h ih =>
    rcases h with rfl | h
    · exact ih
    · exact percolator6_global_safety ih (.step (.refl _) h)
#print axioms relyOf_refl
#print axioms stutter_compose
