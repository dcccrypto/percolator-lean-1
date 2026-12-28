/-!
# When a publication is fresh
-/
set_option autoImplicit false

namespace Percolator.Oracle

/-- Now: the slot and the unix time. -/
structure Now where
  slot : UInt64
  time : UInt64

/-- Age by the feed's own time: seconds for Pyth and Chainlink (at most 30 ahead), slots for the other formats. -/
@[inline] def freshAt (pyth : Bool) (now : Now) (time maxAge : UInt64) : Bool :=
  if pyth then
    let ahead := if time > now.time then time - now.time else 0
    let age := if time > now.time then 0 else now.time - time
    ahead <= 30 && age <= maxAge
  else now.slot >= time && now.slot - time <= maxAge

end Percolator.Oracle
