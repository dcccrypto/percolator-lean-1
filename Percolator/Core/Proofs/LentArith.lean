import Percolator.Core.Impl.NewPrice
import Percolator.Core.Proofs.Settle

/-!
# The arithmetic behind `LentCrossMarginBufferComesBack`

In an active market `S * (pool - lent - owed)` stays at least the sum, over all open positions, of
`units * (index - entryK)`. Two facts carry it: a price step does not raise the sum, and booking rounds for the market.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

/-- The winning side's index rises by no more than the open contracts share among its units. -/
theorem up_shares (oi step raw : Nat) (within : oi ≤ raw) :
    raw * (if raw = 0 ∨ raw ≤ oi then step else oi * step / raw) ≤ oi * step := by
  split
  · next h =>
    have same : raw = oi := by omega
    rw [same]
    exact Nat.le_refl _
  · exact Nat.mul_div_le _ _

/-- The paying side's index falls by at least as much. -/
theorem down_shares (oi step raw : Nat) (within : oi ≤ raw) :
    oi * step ≤ raw * (if raw = 0 then step else Proofs.Settle.ceilDiv (oi * step) raw) := by
  split
  · next h =>
    have none : oi = 0 := by omega
    rw [none, Nat.zero_mul]
    exact Nat.zero_le _
  · next h =>
    simp only [Proofs.Settle.ceilDiv_eq]
    have pos : 0 < raw := Nat.pos_of_ne_zero h
    have split_ := Nat.div_add_mod (oi * step + raw - 1) raw
    have rest := Nat.mod_lt (oi * step + raw - 1) pos
    omega

/-- **A price step does not raise what positions have not booked**, when the contracts of both sides are equal. -/
theorem price_step (oi step winners payers : Nat) (won : oi ≤ winners) (paid : oi ≤ payers) :
    winners * (if winners = 0 ∨ winners ≤ oi then step else oi * step / winners) ≤
      payers * (if payers = 0 then step else Proofs.Settle.ceilDiv (oi * step) payers) :=
  Nat.le_trans (up_shares oi step winners won) (down_shares oi step payers paid)

/-- **Booking rounds for the market**, gain or loss: what is booked is at most what has accrued. -/
theorem booking_rounds (x s : Int) (pos : 0 < s) : x / s * s ≤ x :=
  Int.ediv_mul_le x (Int.ne_of_gt pos)

end Percolator.Core.Proofs.Lent
