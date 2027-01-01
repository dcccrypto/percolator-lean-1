import Percolator.Core.Audit.Takeover
/-! # Takeover (Op 15): what is needed, in numbers

`smallest` and `enough` in `TakeoverWords` are the program's own calculation. Here they are said with the records and
plain arithmetic alone, so that a program which finds more to be needed does not keep this page. -/
set_option autoImplicit false
namespace Percolator.Core.Audit.TakeoverText
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- Contracts of which `rate` ten-thousandths of the value at the price `mark` are `money`. Rounded up twice, and no
    number is larger than 64 bits hold. -/
def contractsThatBring (mark rate money : Nat) : Nat :=
  let value := min (2 ^ 64 - 1) (divUp (money * 10 ^ 4) rate)
  min (2 ^ 64 - 1) (divUp (value * 10 ^ 6) mark)

/-- Money for the rounding: 6 of the smallest units, and on a side that was cut the price of two contracts more. -/
def Hit.spare (h : Hit) : Nat :=
  6 + if sideContracts h.x h.m < sideUnits h.x h.m then 2 * (h.m.markPrice.toNat / 10 ^ 6) else 0

/-- 3b. **What is needed is what the lock lacks.** Each dollar taken frees `mmBps` of margin and costs `liqFeeBps` of
    fee. `enough` contracts bring what the lock lacks and the rounding. The smallest piece has a margin of `minMm`, and
    brings at least the rounding. Where the two rates are equal no piece helps, and a position goes only whole. -/
def NeededInNumbers : Prop := ∀ r : Call, r.Happened → let h := r.hit
  let mark := h.m.markPrice.toNat; let keeps := h.m.mmBps.toNat - h.m.liqFeeBps.toNat
  h.m.liqFeeBps < h.m.mmBps →
  h.enough = contractsThatBring mark keeps (lacks h.x + h.spare) ∧
  h.smallest = max 1 (max (contractsThatBring mark h.m.mmBps.toNat h.m.minMm.toNat)
    (contractsThatBring mark keeps h.spare))

/-- 3c. **Nobody gets more than needed**: at most what brings back the lock, or the smallest piece if that is more, and
    a rest that would be smaller than the smallest piece. -/
def NoMoreThanNeeded : Prop := ∀ r : Call, r.Happened → let h := r.hit
  let mark := h.m.markPrice.toNat; let keeps := h.m.mmBps.toNat - h.m.liqFeeBps.toNat
  let least := max 1 (max (contractsThatBring mark h.m.mmBps.toNat h.m.minMm.toNat)
    (contractsThatBring mark keeps h.spare))
  h.m.liqFeeBps < h.m.mmBps →
  h.qty ≤ max least (contractsThatBring mark keeps (lacks h.x + h.spare)) + least

end Percolator.Core.Audit.TakeoverText
