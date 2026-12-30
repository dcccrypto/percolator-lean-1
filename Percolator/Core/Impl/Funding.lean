import Percolator.Core.Impl.Settle

/-!
# Funding: the arithmetic of the premium and of what is owed (`Core/Audit/Funding.lean`)

A premium is stored as `PREM_ZERO` plus or minus its size, in parts of `PREM_FULL`. What is owed is stored the same way,
in premium-slots. Trades and price updates both use these functions.
-/
namespace Percolator.Core.Impl.Funding

open Percolator
open Percolator.Core.Impl.Settle (least greatest excess)

/-- The largest premium of a market: its funding cap or its largest step, whichever is less. -/
@[inline] def top (cfg maxMove : UInt64) : UInt64 := least ((cfg >>> 32) &&& 0xFFFF) maxMove * 100000000

/-- What the premium loses in a slot. With a fade of 0 it loses nothing. -/
@[inline] def speed (cfg top : UInt64) : UInt64 :=
  let fade := cfg >>> 48
  if fade = 0 then 0 else top / fade

/-- The size of a premium. -/
@[inline] def sizeOf (premium : UInt64) : UInt64 := excess premium PREM_ZERO + excess PREM_ZERO premium

/-- A size with the sign of the stored premium. -/
@[inline] def signed (premium x : UInt64) : UInt64 := if PREM_ZERO ≤ premium then PREM_ZERO + x else PREM_ZERO - x

/-- What is left of the size `q` after `i` slots. -/
@[inline] def left (q speed i : UInt64) : UInt64 :=
  if speed = 0 then q else if q / speed < i then 0 else q - speed * i

/-- The premium as it is at `slot`, stored the same way. -/
@[inline] def premiumAt (speed premium since slot : UInt64) : UInt64 :=
  signed premium (left (sizeOf premium) speed (excess slot since))

/-- What is left of the premium when a fill opened `opens` of the `contracts` that are open after it: the new contracts
    take their share of it away. The fill itself (`TradeStep.movePremium`) takes up to a quarter, so here is what is
    above that. -/
@[inline] def thinned (premium opens contracts : UInt64) : UInt64 :=
  let share := opens * POS_SCALE / contracts
  if share ≤ MAX_PREM_WEIGHT_E6 then premium
  else signed premium (sizeOf premium * excess POS_SCALE share / (POS_SCALE - MAX_PREM_WEIGHT_E6))

/-- The sizes of the `len` slots that start with the size `q`, added up. -/
@[inline] def area (q speed len : UInt64) : UInt64 :=
  let n := if speed = 0 then len else least len ((q + speed - 1) / speed)
  q * n - speed * n * (n - 1) / 2

/-- What is owed at `slot`: what was written down, and every slot since the later of the last price update and the
    trade that set the premium. An update counts at most ten times eight hours. -/
@[inline] def owedAt (speed premium since owed lastSlot slot : UInt64) : UInt64 :=
  let skip := excess lastSlot since
  -- in this order: `lastSlot + SLOTS_PER_8H * 10` could wrap
  let counted := lastSlot + least (excess slot lastSlot) (SLOTS_PER_8H * 10)
  let len := excess (excess counted since) skip
  let sum := area (left (sizeOf premium) speed skip) speed len
  if PREM_ZERO ≤ premium then owed + sum else owed - sum

end Percolator.Core.Impl.Funding
