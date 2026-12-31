import Percolator.Core.Proofs.PortfolioAmounts

/-!
# What the market can pay, after money came in or went out

For the money behind unpaid gains (percolator-lean#478).
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.GainsBacked
open Percolator Percolator.Core.Impl.Settle
open Percolator.Core.Proofs.Portfolio

/-- Money that comes in does not lower what the market can pay. -/
theorem in_keeps {t : Terms} {p p' : Pool} {paidIn : Nat} (h : Flows p p' paidIn 0) : fundsOf t p ≤ fundsOf t p' := by
  obtain ⟨cash, crossMarginBuffer, lent⟩ := h
  have all : p'.crossMarginBuffer.toNat + p'.lent.toNat = p.crossMarginBuffer.toNat + p.lent.toNat := by omega
  unfold fundsOf
  rw [all]
  generalize min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 = limit
  omega

/-- What the market can pay falls by at most what goes out, lent cross-margin buffer included. -/
theorem out_takes {t : Terms} {p p' : Pool} {paid : Nat} (h : Flows p p' 0 paid) :
    fundsOf t p ≤ fundsOf t p' + paid := by
  obtain ⟨cash, crossMarginBuffer, lent⟩ := h
  have all : p'.crossMarginBuffer.toNat + p'.lent.toNat = p.crossMarginBuffer.toNat + p.lent.toNat := by omega
  unfold fundsOf
  rw [all]
  generalize min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 = limit
  omega

end Percolator.Core.Proofs.GainsBacked
