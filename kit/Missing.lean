import Percolator.Core.Proofs.TakeoverHelps

/-!
# The missing promise: the smallest takeover piece is pinned to the market, not the position

`Core/Audit/Takeover.lean` bounds what a takeover seizes (sentences 3,4,5) through `needed`/`smallest`/`qty`, whose
meaning is the value of `Impl.Takeover.smallestPiece`. The page's own characterisation (`TakeoverHelps.Smallest`) only
LOWER-bounds `smallest` (`byValue`: any piece at least `smallest` is worth at least `minMargin`). Nothing on any page
UPPER-bounds it, and `smallestPiece`'s type shows it is a function of the MARKET (`t`, `feeBps`, the market-side `s`),
never of the victim's held position. So a reader has no promise that a large position is not taken whole.

This is the promise that pins it: `smallest` equals an explicit formula in market fields alone. A reader can now judge
it ("about one `minMargin`, plus a rounding piece that grows as `mmBps - feeBps` shrinks"), and any implementation whose
`smallestPiece` returns something larger (e.g. `most`, forcing `needed = held`, i.e. full liquidation) makes this
promise FALSE. Proved for the real Core.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverHelps
open LeanSVM.Verify.Query
open Percolator Percolator.Core.Impl
open Percolator.Core.Impl.Settle (Side most greatest excess shareUp)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.Takeover (smallestPiece enoughFor contractsFor rounding)

/-- **The smallest piece is a function of the market alone, pinned to an explicit formula.** With the fee rate below the
maintenance rate (the regime in which a position can be taken in pieces), the smallest piece equals: at least one
contract, and otherwise the larger of
* the contracts a `minMargin` of margin buys at the mark, and
* the contracts that cover one rounding at the spread `mmBps - feeBps`.
Neither term mentions the size of the position being taken. An implementation whose `smallestPiece` exceeds this — for
instance one that returns `most` for some markets, so that `needed = held` and every position there is taken whole — does
not satisfy this promise. -/
theorem smallest_pinned_to_market {t : Terms} {feeBps smallest : UInt64} {s : Side}
    (hm : 0 < t.mark.toNat) (hfee : feeBps.toNat < t.mmBps.toNat)
    (h : (smallestPiece t feeBps s).eval = .ok smallest) :
    ∃ mrgValue rnd rndValue,
      -- a minMargin's worth, and a rounding's worth, both in market fields only:
      (shareUp t.minMargin BPS_DEN t.mmBps).eval = .ok mrgValue ∧
      rnd.toNat = roundingNat t.mark.toNat (decide (s.contracts < s.units)) ∧
      (shareUp rnd BPS_DEN (excess t.mmBps feeBps)).eval = .ok rndValue ∧
      smallest.toNat = max 1 (max
        (min (2 ^ 64 - 1) (ceilDiv (mrgValue.toNat * POS_SCALE.toNat) t.mark.toNat))
        (min (2 ^ 64 - 1) (ceilDiv (rndValue.toNat * POS_SCALE.toNat) t.mark.toNat))) := by
  simp only [smallestPiece, enoughFor, contractsFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨mrgValue, hv, priced, hp, helps, ⟨money, hmoney, rndValue, hrv, hh⟩, hret⟩ := h
  -- the `if mmBps ≤ feeBps` is false (fee strictly below maintenance)
  rw [ite_eq_right (by rw [UInt64.le_iff_toNat_le]; omega)] at hret
  -- money = rounding (0 + rounding, no overflow)
  have hmoneyEq : money = rounding t.mark s := by
    have := (LeanSVM.Verify.DslArith.checkedAdd_exact hmoney).2.1; simpa using this
  rw [hmoneyEq] at hrv
  refine ⟨mrgValue, rounding t.mark s, rndValue, hv, rounding_eq t.mark s, hrv, ?_⟩
  -- unfold the two contractsFor (= shareUp _ POS_SCALE mark) and read off exact values
  have hpN := Settle.shareUp_ok hm hp
  have hhN := Settle.shareUp_ok hm hh
  rw [← hret, Percolator.Core.Proofs.Settle.greatest_toNat, Percolator.Core.Proofs.Settle.greatest_toNat, hpN, hhN]
  rfl

#print axioms smallest_pinned_to_market

/-- **Companion: `enoughFor` is pinned to the market too.** The contracts that cover a shortfall `short` at a spread of
`mmBps - feeBps` equal an explicit formula in market fields and `short` alone. `needed = max(smallest, enough)`
(`TakeoverWords.needed`), so with this and `smallest_pinned_to_market` the whole bound on what a takeover seizes is
pinned. An implementation whose `enoughFor` returns more — e.g. `most`, so that `needed = held` and a one-dollar
shortfall takes the whole position — makes this false. -/
theorem enough_pinned_to_market {t : Terms} {feeBps short enough : UInt64} {s : Side}
    (hm : 0 < t.mark.toNat) (hfee : feeBps.toNat < t.mmBps.toNat)
    (h : (enoughFor t feeBps s short).eval = .ok enough) :
    ∃ money value : UInt64,
      money.toNat = short.toNat + roundingNat t.mark.toNat (decide (s.contracts < s.units)) ∧
      value.toNat = min (2 ^ 64 - 1) (ceilDiv (money.toNat * BPS_DEN.toNat) (t.mmBps.toNat - feeBps.toNat)) ∧
      enough.toNat = min (2 ^ 64 - 1) (ceilDiv (value.toNat * POS_SCALE.toNat) t.mark.toNat) := by
  simp only [enoughFor, contractsFor, Scalar.eval_ok_bind] at h
  obtain ⟨money, hmoney, value, hval, hc⟩ := h
  refine ⟨money, value, ?_, ?_, ?_⟩
  · have := (LeanSVM.Verify.DslArith.checkedAdd_exact hmoney).2.2
    rw [this, rounding_eq]
  · rw [Settle.shareUp_ok (by rw [Percolator.Core.Proofs.Settle.excess_toNat]; omega) hval,
        Percolator.Core.Proofs.Settle.excess_toNat]
  · rw [Settle.shareUp_ok hm hc]

#print axioms enough_pinned_to_market
