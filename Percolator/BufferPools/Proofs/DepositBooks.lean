import Percolator.BufferPools.Audit.BufferPoolsDeposit

/-!
# Percolator.BufferPools.Proofs.DepositBooks

Op 1 `Deposit`: the arithmetic of the smallest balance and of the new shares' worth.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.DepositBooks

open Percolator.BufferPoolsModule

theorem min_shares (old new held : UInt64) :
    (if held == 0 || old > new then new else old) = if held = 0 then new else min old new := by
  by_cases h : held = 0
  · rw [ite_eq_left h, ite_eq_left (by simp [h])]
  · rw [ite_eq_right h, UInt64.min_def]
    by_cases hLe : old ≤ new
    · rw [ite_eq_left hLe, ite_eq_right (by simp [h, hLe])]
    · rw [ite_eq_right hLe, ite_eq_left (by simp [UInt64.not_le.mp hLe])]

/-- A later deposit: the new shares' part of the cash is at most what was paid, only rounding is missing, and an old
    share is worth no less. -/
theorem back_later {amount shares cash minted total : Nat} (hCash : 0 < cash) (hPos : 0 < minted)
    (hMint : minted = amount * shares / cash) (hTotal : total = shares + minted) :
    let back := minted * (cash + amount) / total
    back ≤ amount ∧ (amount - back) * total < total + cash ∧ cash * total ≤ (cash + amount) * shares := by
  intro back
  have hT : 0 < total := by omega
  have h1 : cash * minted + amount * shares % cash = amount * shares := by
    rw [hMint]
    exact Nat.div_add_mod _ _
  have h2 : amount * shares % cash < cash := Nat.mod_lt _ hCash
  have h3 : total * back + minted * (cash + amount) % total = minted * (cash + amount) := Nat.div_add_mod _ _
  have h4 : minted * (cash + amount) % total < total := Nat.mod_lt _ hT
  have h5 : amount * total = amount * shares + amount * minted := by rw [hTotal, Nat.mul_add]
  rw [Nat.mul_add, Nat.mul_comm minted cash, Nat.mul_comm minted amount] at h3 h4
  rw [Nat.mul_comm total back] at h3
  have hLe : back ≤ amount := Nat.le_of_mul_le_mul_right (by omega : back * total ≤ amount * total) hT
  have hLoss : (amount - back) * total < total + cash := by
    rw [Nat.sub_mul]
    omega
  refine ⟨hLe, hLoss, ?_⟩
  rw [hTotal, Nat.mul_add, Nat.add_mul]
  omega

end Percolator.BufferPools.Proofs.DepositBooks
