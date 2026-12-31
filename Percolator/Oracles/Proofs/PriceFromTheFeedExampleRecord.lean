import Percolator.Oracles.Proofs.PriceFromTheFeedExampleInit

/-!
# The example of issue #447: Record, a slot later

The adapter reads its feed. `ready` is the chain that this leaves.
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


/-- One slot later. The market was made in slot 1000, and a price needs a later one. -/
def later : Chain := { set with slot := 1001 }

def recordMetas : List TxAccMeta := [⟨adapter, true⟩, ⟨feed, false⟩]

def recordCall : Percolator.Oracles.Audit.AdapterRecord.Record where
  c := later
  pid := pid
  sg := []
  ix := ⟨⟨[2, FEED_CUSTOM]⟩⟩
  metas := recordMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := ⟨by decide, by decide +kernel, by decide +kernel⟩
  opcode := ⟨by decide, rfl⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested pid
  unlinked := unlinked_nil

theorem recordOk : recordCall.ok := Percolator.Oracles.Proofs.AdapterRuns.ok_of_run _ (by decide +kernel)

/-- The adapter's account after Record. -/
def afterRecord : ChainAcct :=
  Percolator.Oracles.Proofs.AdapterRuns.adapterAccount (Percolator.Oracles.Proofs.AdapterRuns.bytes Rec.Adapter.size.toNat
    [(0, [79, 65, 68, 80]), (4, [254]), (8, [1]), (40, [18]), (72, [40]), (80, [41]), (88, [42]), (96, [43]),
      (104, [50]),
    (112, [100]), (120, [50]), (128, [51]), (136, [52]), (144, [53]), (289, [225, 245, 5]), (304, [233, 3]),
    (312, [232, 3]), (320, [1]), (328, [232, 3]), (337, [225, 245, 5]), (352, [232, 3]), (360, [233, 3]), (424, [10]),
    (456, [1])])

/-- The chain after InitDex, CreateMarket, Init and Record. -/
def ready : Chain := put later afterRecord

theorem recordHeld : later.acctOrEmpty adapter = afterInit := by
  change set.acctOrEmpty adapter = afterInit
  unfold set
  rw [holds_put]
  exact ite_eq_left rfl

theorem recordBefore : recordCall.adapter.before = Rec.Adapter.readBytes afterInit.data := by
  change Rec.Adapter.readBytes (later.acctOrEmpty adapter).data = _
  rw [recordHeld]

deriving instance DecidableEq for Reading

/-- What the feed says: 100, published in second 1000. -/
theorem feedSays {r : Reading} (reads : recordCall.Reads r) : r = ⟨true, 1000, 100_000_000, 0, 1000, true⟩ := by
  have now : recordCall.Reads ⟨true, 1000, 100_000_000, 0, 1000, true⟩ := by
    unfold Percolator.Oracles.Audit.AdapterRecord.Record.Reads
    dsimp only
    decide +kernel
  exact Except.ok.inj (reads.symm.trans now)

theorem recordIs : recordCall.committed = ready := by
  obtain ⟨r, reads, record⟩ := AdapterRecordPromises.notes recordCall recordOk
  obtain ⟨-, only, is, -⟩ := AdapterRecordPromises.nothingElse recordCall recordOk
  obtain rfl := feedSays reads
  refine committed_put recordCall recordOk afterRecord (by decide) (show (1_000_000 : UInt64) ≠ 0 by decide) ?_
  exact adapter_now recordCall recordOk afterInit.data recordHeld only.2.1 is.2.2.1 (by decide +kernel)
    (is.2.2.2.trans (by decide +kernel)) (record.trans (by
      rw [recordBefore]
      adapter_record [afterInit, afterRecord, Percolator.Oracles.Audit.AdapterRecord.withSide,
        Percolator.Oracles.Audit.AdapterRecord.side]))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.PriceFromTheFeed.Example."

end Percolator.Oracles.Proofs.PriceFromTheFeed.Example
