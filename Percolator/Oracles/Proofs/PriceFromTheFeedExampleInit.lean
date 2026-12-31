import Percolator.Oracles.Proofs.PriceFromTheFeedExampleBase

/-!
# The example of issue #447: Init

The adapter is set up for the market. The chain that this leaves is written down.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.PriceFromTheFeed.Example

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslPdaExt
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.Core
open Percolator.Core.Audit Percolator.Oracles.Audit Percolator.Oracles.Audit.AdapterHistory
open Percolator.Oracles.Audit.PriceFromTheFeed
open Percolator.Oracles.Audit.AdapterCrank (Crank)
open Percolator.Core.Audit.Cranks (Price)
open Percolator.BufferPools.Audit.ShareValue (Step)
open Percolator.Core.Proofs.Story (World chain dex market mint payer vault nothingYet blank withDex keys)
open Percolator.Oracles.Proofs.AdapterRuns (pid adapter authority bump feed source)
open Percolator.Oracles.Proofs.AdapterCrankReal (update)


def initData : ByteArray := Percolator.Oracles.Proofs.AdapterRuns.initData 0

def initMetas : List TxAccMeta :=
  [⟨adapter, true⟩, ⟨authority, false⟩, ⟨coreId, false⟩, ⟨market, false⟩, ⟨feed, false⟩]

def initCall : Percolator.Oracles.Audit.AdapterInit.Init where
  c := given_
  pid := pid
  sg := [adapter]
  ix := initData
  metas := initMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := ⟨by decide, by decide +kernel, by decide +kernel⟩
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested pid
  unlinked := unlinked_nil

theorem initOk : initCall.ok := Percolator.Oracles.Proofs.AdapterRuns.ok_of_run _ (by decide +kernel)

/-- The adapter's account after Init. -/
def afterInit : ChainAcct :=
  Percolator.Oracles.Proofs.AdapterRuns.adapterAccount (Percolator.Oracles.Proofs.AdapterRuns.bytes Rec.Adapter.size.toNat
    [(0, [79, 65, 68, 80]), (4, [254]), (8, [1]), (40, [18]), (72, [40]), (80, [41]), (88, [42]), (96, [43]),
      (104, [50]),
    (112, [100]), (120, [50]), (128, [51]), (136, [52]), (144, [53]), (424, [10]), (456, [1])])

def set : Chain := put given_ afterInit

theorem initHeld : given_.acctOrEmpty adapter = fresh := by
  unfold given_
  rw [holds_put]
  exact ite_eq_left rfl

theorem initIs : initCall.committed = set := by
  obtain ⟨⟨found, canonical, record⟩, marker, only, -, -⟩ := AdapterInit.effect initCall initOk
  obtain rfl : bump = found :=
    Percolator.Core.Proofs.Story.one_bump Percolator.Oracles.Proofs.AdapterRuns.authority_signs canonical
  refine committed_put initCall initOk afterInit (by decide) (show (1_000_000 : UInt64) ≠ 0 by decide) ?_
  exact adapter_now initCall initOk Percolator.Oracles.Proofs.AdapterRuns.fresh initHeld only.2.1
    (only.2.2.trans (by rw [show initCall.adapter.old = fresh from initHeld]; decide +kernel)) (by decide +kernel)
    (marker.trans (by decide +kernel)) (record.trans (by adapter_record [afterInit, AdapterInit.Init.record]))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.PriceFromTheFeed.Example."

end Percolator.Oracles.Proofs.PriceFromTheFeed.Example
