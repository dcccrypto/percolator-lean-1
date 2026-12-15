import Percolator.Verify.TypedOp23LpGrowWitnessCSteps

/-!
Split of `TypedOp23LpGrowWitnessC2Pre` (independent `decide +kernel` leaf: gC2_cpi) so Lake can kernel-check the leaves in parallel.
Same namespace, same declaration, same proof; no statement changed.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessC2Pre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowWitnessFixture Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessStep Percolator.Verify.TypedOp23LpGrowWitnessAmm
open Percolator.Verify.TypedOp23LpGrowWitnessCSteps

theorem gC2_cpi :
    (match sysInvokeSignedC (gFrontOf gStateCaseC2Canon).wire.1 (gFrontOf gStateCaseC2Canon).wire.2.1
        (gFrontOf gStateCaseC2Canon).wire.2.2 0 0 (gStateMOf gStateCaseC2Canon) with
      | .ok rc _ => rc == 0 | _ => false) = true := by
  decide +kernel

end Percolator.Verify.TypedOp23LpGrowWitnessC2Pre

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessC2Pre."
