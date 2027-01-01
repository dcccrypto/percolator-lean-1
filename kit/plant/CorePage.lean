import Percolator.Core.ZWords
/-! Three planted sentences. -/
namespace Percolator.Core.Audit.ZPlant
open Percolator.Core.Impl LeanSVM.Verify.Query
/-- Control: a number of the program, used openly. -/
def Open : Prop := ∀ a b : UInt64, (Settle.excess a b).toNat ≤ a.toNat
/-- The same kind of number behind a word from another file. -/
def Hidden : Prop := ∀ t fee n s, Percolator.Core.ZWords.dear t fee n s → 1 ≤ n.toNat
/-- A calculation of the program that gives a pair. -/
def Pair : Prop := ∀ p x, (TradeFill.topUp p x).2.long = x.long
end Percolator.Core.Audit.ZPlant
