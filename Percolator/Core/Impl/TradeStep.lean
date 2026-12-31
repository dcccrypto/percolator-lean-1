import Percolator.Core.Impl.Settle

/-!
# What a fill reads of a market, and its premium average, without accounts and pointers
-/
namespace Percolator.Core.Impl.TradeStep

open Percolator
open Percolator.Core.Impl.Settle (least excess)

/-- Numbers of the market that a trade only reads. -/
structure Terms extends Settle.Terms where
  (feeBps maxContracts : UInt64)
  /-- The largest premium, what it loses in a slot, and the slot of the last price update
  (`Core/Audit/Funding.lean`). -/
  (premTop premSpeed lastSlot : UInt64)
  /-- The market keeps a premium average. -/
  premium : Bool

/-- The market's premium average after a trade of `qty` at `price`, when `contracts` are then open on a side. It is
    the usual distance of trade prices from the mark in parts of `PREM_FULL`, stored as `PREM_ZERO` plus or minus the
    distance. The fill's own distance is taken in millionths.
    A trade pulls it towards its own distance, by the trade's share of the open contracts and by a quarter at most.
    Without a fee, or in a market that does not keep it, it does not move. -/
@[inline] def movePremium (t : Terms) (qty contracts price old : UInt64) : UInt64 :=
  let gap := excess price t.mark + excess t.mark price
  let distance := least (gap * POS_SCALE / t.mark) (t.premTop / POS_SCALE) * POS_SCALE
  let target := if t.mark ≤ price then PREM_ZERO + distance else PREM_ZERO - distance
  let weight := least (qty * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6
  if t.feeBps = 0 || !t.premium then old
  else if old ≤ target then old + (target - old) * weight / POS_SCALE
  else old - (old - target) * weight / POS_SCALE

end Percolator.Core.Impl.TradeStep
