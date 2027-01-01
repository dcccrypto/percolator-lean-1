import Percolator.Core.Impl.Takeover
/-! A word that stands outside the pages. -/
namespace Percolator.Core.ZWords
open Percolator.Core.Impl LeanSVM.Verify.Query
def dear (t : TradeStep.Terms) (fee n : UInt64) (s : Settle.Side) : Prop := (Takeover.smallestPiece t fee s).eval = .ok n
end Percolator.Core.ZWords
