import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.HistoryOps

/-! # A market between two price updates: its prices and its rules stay -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.QuietPrices

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- An account that the call does not name stays. -/
theorem unnamed {dep : Deployment} {a b : Chain} {k : Pubkey} {metas : List TxAccMeta} {sg : List Pubkey}
    {data : ByteArray} {calls : List CpiCall} (step : EntryStep dep a (.ours metas sg data calls) b)
    (out : ¬ ∃ m ∈ metas, m.key = k) : marketAt b k = marketAt a k := by
  have no : metaIsWritable metas k ≠ true := fun w => by
    obtain ⟨m, mem, h⟩ := List.any_eq_true.mp w
    exact out ⟨m, mem, beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ h).1⟩
  cases step
  unfold marketAt Chain.acctOrEmpty
  rw [Proofs.Committed.readOnly no]

/-- A price update that is none of the market `k` does not name it. -/
theorem other_update {k : Pubkey} {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (quiet : ¬ UpdatesPrice k (.ours metas sg data calls))
    (byte : byteArrayRead data 0 = IxOp.updateOracle) : ¬ ∃ m ∈ metas, m.key = k := fun named => quiet (by
  simp only [UpdatesPrice, decide_eq_true_eq]
  exact ⟨byte, named⟩)

/-- Without an update of its price, a market that is still there has its mark, its indices and its rules. -/
theorem stay {dep : Deployment} {dex k : Pubkey} {a b : Chain} {e : TxEntry}
    (next : Audit.Never.Next dep dex a e b) (before : MarketOf a dep.progId dex k)
    (after : MarketOf b dep.progId dex k) (quiet : ¬ UpdatesPrice k e) :
    Lend.SamePrices (marketAt a k) (marketAt b k) ∧
    Audit.Never.OnlyMarketCounters (marketAt a k) (marketAt b k) := by
  constructor
  · rcases Lend.pricesMoveOnlyInAPriceUpdate dep dex k a b e next before after with
      prices | ⟨metas, sg, data, calls, rfl, byte, -⟩
    · exact prices
    · rw [unnamed next.2.2 (other_update quiet byte)]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases MarketEach.aMarketStaysUntilItHasEnded dep dex k a b e next before with ⟨-, rules, -⟩ | ⟨-, gone⟩
    · exact rules
    · have size := after.2.1
      rw [gone] at size
      exact absurd size (by decide)

end Percolator.Core.Proofs.QuietPrices

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.QuietPrices."
