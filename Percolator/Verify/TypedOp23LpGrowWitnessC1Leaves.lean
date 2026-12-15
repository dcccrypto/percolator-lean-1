import Percolator.Verify.TypedOp23LpGrowWitnessCSteps

/-!
Split of `TypedOp23LpGrowWitnessC1`: the five `decide +kernel` leaves of Tx 1. They depend only on
`TypedOp23LpGrowWitnessCSteps`, not on `TypedOp23LpGrowWitnessC2`, so Lake can kernel-check them
in parallel with the `C2Pre` -> `C2` chain. Same namespace, same declarations, same proofs.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessC1

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowWitnessFixture Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessStep Percolator.Verify.TypedOp23LpGrowWitnessAmm
open Percolator.Verify.TypedOp23LpGrowWitnessCSteps

theorem gC1_prefix :
    gPrefixProp gStateCaseC1 gC1Offer 999000 200000 gC1M0 gC1HT gC1HL gC1LT gC1LL := by
  unfold gPrefixProp gPrefixPropAux
  decide +kernel

theorem gC1_amm : gAmmEntryProp gStateCaseC1 999000 200000 := by
  unfold gAmmEntryProp
  decide +kernel

theorem gC1_modeRead :
    (gStateCoreOf gStateCaseC1 gC1Offer 999000 200000).readU8 (gArgsBufV + TradeArgs.modeOff) = 1 := by
  decide +kernel

def gC1ZeroTkAux (sK : SvmState) : Prop :=
  Leg.read sK (legPtrAt gTakerDataV 2) = zeroLeg ∧ Leg.read sK (legPtrAt gTakerDataV 3) = zeroLeg ∧
  Leg.read sK (legPtrAt gTakerDataV 4) = zeroLeg ∧ Leg.read sK (legPtrAt gTakerDataV 5) = zeroLeg ∧
  Leg.read sK (legPtrAt gTakerDataV 6) = zeroLeg ∧ Leg.read sK (legPtrAt gTakerDataV 7) = zeroLeg

theorem gC1_zeroTk : gC1ZeroTkAux (gStateCoreOf gStateCaseC1 gC1Offer 999000 200000) := by
  unfold gC1ZeroTkAux
  decide +kernel

def gC1ZeroLpAux (sK : SvmState) : Prop :=
  Leg.read sK (legPtrAt gLpDataV 1) = zeroLeg ∧ Leg.read sK (legPtrAt gLpDataV 2) = zeroLeg ∧
  Leg.read sK (legPtrAt gLpDataV 3) = zeroLeg ∧ Leg.read sK (legPtrAt gLpDataV 4) = zeroLeg ∧
  Leg.read sK (legPtrAt gLpDataV 5) = zeroLeg ∧ Leg.read sK (legPtrAt gLpDataV 6) = zeroLeg ∧
  Leg.read sK (legPtrAt gLpDataV 7) = zeroLeg

theorem gC1_zeroLp : gC1ZeroLpAux (gStateCoreOf gStateCaseC1 gC1Offer 999000 200000) := by
  unfold gC1ZeroLpAux
  decide +kernel

end Percolator.Verify.TypedOp23LpGrowWitnessC1

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessC1."
