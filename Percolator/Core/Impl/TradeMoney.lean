import Percolator.Core.Impl.TradeStep

/-!
# The money of one fill, without accounts and pointers

One fill can do three things: both traders close, one trader hands his position to the other, both open. It is split
once, and its money is booked once: one price difference for the whole quantity, and one fee for each trader. So the
split costs nobody anything. Both portfolios are up to date before; nothing is settled here.
-/
namespace Percolator.Core.Impl.TradeMoney

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (least greatest excess shareOfValue)
open Percolator.Core.Impl.TradeStep (Terms movePremium)

/-- `closes + over + opens` is the quantity. `buyerTakes`: the buyer takes over the seller's long. Otherwise the seller
    takes over the buyer's short. -/
structure Split where
  (closes over opens : UInt64)
  buyerTakes : Bool

/-- `short` is what the buyer is short before the fill and `long` what the seller is long, in contracts. -/
@[inline] def split (qty short long : UInt64) : Split :=
  let closes := least qty (least short long)
  let over := least (qty - closes) (greatest short long - closes)
  { closes, over, opens := qty - closes - over, buyerTakes := closes < long }

/-- The contracts for which a trader pays a fee: those he opens or takes over. Closing and handing over are free. -/
@[inline] def Split.charged (s : Split) (buyer : Bool) : UInt64 :=
  s.opens + if buyer = s.buyerTakes then s.over else 0

/-- The contracts that a trader takes off: those he closes or hands over. He adds `charged` on the other side. -/
@[inline] def Split.takenOff (s : Split) (buyer : Bool) : UInt64 :=
  s.closes + if buyer = s.buyerTakes then 0 else s.over

/-- What each trader gets and pays, the market's fees, and its premium average. -/
structure Money where
  (buyerGets buyerPays sellerGets sellerPays fees premium : UInt64)

/-- The fill at `price`. One trader pays the other the difference to the mark; the fees go to the market. `contracts`
    are open on a side after the fill. -/
@[inline] def pay (t : Terms) (s : Split) (qty price contracts fees premium : UInt64) : Scalar Money := do
  let diff ← mulDivCeil qty (excess price t.mark + excess t.mark price) POS_SCALE
  let buyerPays := if t.mark ≤ price then diff else 0
  let sellerPays := diff - buyerPays
  let buyerFee ← shareOfValue t.mark (s.charged true) t.feeBps
  let sellerFee ← shareOfValue t.mark (s.charged false) t.feeBps
  let buyerAll ← checkedAdd buyerPays buyerFee
  let sellerAll ← checkedAdd sellerPays sellerFee
  let bothFees ← checkedAdd buyerFee sellerFee
  let fees ← checkedAdd fees bothFees
  let moved := s.over + s.opens
  return { buyerGets := sellerPays, buyerPays := buyerAll, sellerGets := buyerPays, sellerPays := sellerAll, fees
           premium := if moved = 0 then premium else movePremium t s.opens moved contracts price premium }

end Percolator.Core.Impl.TradeMoney
