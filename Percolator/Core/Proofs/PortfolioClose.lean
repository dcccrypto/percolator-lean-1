import Percolator.Core.Proofs.Portfolio

/-! # Debts that free money does not pay, and what closing one position does -/
namespace Percolator.Core.Proofs.Portfolio

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Proofs.Settle

/-! ### Who is broke -/

/-- What stays unpaid of each debt when `free` pays them one after the other. -/
def missing : Nat → List Position → List Nat
  | _, [] => []
  | free, q :: rest => (q.debt.toNat - free) :: missing (free - q.debt.toNat) rest

/-- Free money pays the debts in the order of the list, as far as it goes. -/
theorem payAll_ok {l : List Position} : ∀ {free free' : UInt64} {r : List Position},
    (payAll free l).eval = .ok (free', r) →
    free'.toNat = free.toNat - debts l ∧ r.map (·.debt.toNat) = missing free.toNat l := by
  induction l with
  | nil =>
    intro free free' r h
    simp only [payAll] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons q l ih =>
    intro free free' r h
    simp only [payAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨f1, q1⟩, h1, ⟨f2, r1⟩, h2, rfl, rfl⟩ := h
    obtain ⟨a, b, -, -⟩ := payOne_ok h1
    obtain ⟨c, d⟩ := ih h2
    dsimp only at *
    simp only [debts, List.map_cons, List.sum_cons, missing] at c ⊢
    exact ⟨by omega, by rw [b, d, a]⟩

/-! ### What closing one position does to its market -/

/-- Contracts that `units` of a side stand for, rounded down. -/
def contractsDown (s : Side) (units : UInt64) : Nat :=
  if s.units ≤ s.contracts then units.toNat else units.toNat * s.contracts.toNat / s.units.toNat
/-- The contracts that both sides keep in an active market: none if that is fewer than one for a thousand units of
    either side. -/
def bothKeep (contracts own other : Nat) : Nat := if contracts * 1000 < max own other then 0 else contracts

theorem tooFew_iff {n u : UInt64} (hn : n.toNat < 2 ^ 50) : tooFew n u = true ↔ n.toNat * 1000 < u.toNat := by
  have k : (1000 : UInt64).toNat = 1000 := rfl
  have m : (n * 1000).toNat = n.toNat * 1000 := by rw [UInt64.toNat_mul, k, Nat.mod_eq_of_lt (by omega)]
  unfold tooFew
  rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, m]

/-- Closing one position. The bankruptcy buffer pays, the pool gets it, the position is gone. The other side keeps its
    units and gives up its contracts only while the market stays active. There, both sides can be left with none
    (`bothKeep`). -/
theorem close_ok {q q' : Position} (hn : q.side.contracts.toNat < 2 ^ 50) (h : (close q).eval = .ok q') :
    let gone := contractsDown q.side q.trader.units
    let left := q.side.contracts.toNat - gone
    let paid := min q.debt.toNat q.rest.bankruptcyBuffer.toNat
    q.rest.mayClose = true ∧ q'.trader = ⟨0, 0, 0, 0, 0, 0⟩ ∧ q'.debt.toNat = q.debt.toNat - paid ∧
    q'.rest.bankruptcyBuffer.toNat = q.rest.bankruptcyBuffer.toNat - paid ∧
    q'.pool.cash.toNat + q'.pool.crossMarginBuffer.toNat = q.pool.cash.toNat + q.pool.crossMarginBuffer.toNat + paid ∧
    q'.pool.lent.toNat = q.pool.lent.toNat - paid ∧ q'.pool.owed = q.pool.owed ∧
    q'.pool.crossMarginBuffer.toNat + q'.pool.lent.toNat = q.pool.crossMarginBuffer.toNat + q.pool.lent.toNat ∧
    gone ≤ q.side.contracts.toNat ∧
    q'.side.contracts.toNat =
      (if q'.terms.active then bothKeep left q'.side.units.toNat q.rest.units.toNat else left) ∧
    q'.side.units.toNat + q.trader.units.toNat = q.side.units.toNat ∧ q'.side.k = q.side.k ∧
    q'.rest.openPositions.toNat + 1 = q.rest.openPositions.toNat ∧ q'.rest.units = q.rest.units ∧
    (q'.terms.active = true ↔ q.terms.active = true ∧ q'.rest.bankruptcyBuffer.toNat ≠ 0) ∧
    q'.rest.contracts.toNat =
      (if q'.terms.active then bothKeep left q'.side.units.toNat q.rest.units.toNat else q.rest.contracts.toNat) := by
  simp only [close, collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨u, h1, p, ⟨ins, h2, cash, h3, rfl⟩, c, h4, own, h5, units, h6, open', h7, rfl⟩ := h
  have hc : c.toNat = contractsDown q.side q.trader.units := by
    rw [Scalar.eval_ite] at h4
    unfold contractsDown
    by_cases hh : q.side.units ≤ q.side.contracts
    · simp only [hh, decide_true, ↓reduceIte] at h4 ⊢
      exact congrArg UInt64.toNat (Except.ok.inj h4).symm
    · simp only [hh, decide_false, Bool.false_eq_true, ↓reduceIte] at h4 ⊢
      exact (mulDivFloor_exact h4).2.2.1
  have m1 := least_toNat q.debt q.rest.bankruptcyBuffer
  have s1 := sub_toNat (a := q.rest.bankruptcyBuffer) (b := least q.debt q.rest.bankruptcyBuffer) (by omega)
  have s2 := sub_toNat (a := q.debt) (b := least q.debt q.rest.bankruptcyBuffer) (by omega)
  have m2 := least_toNat (least q.debt q.rest.bankruptcyBuffer) q.pool.lent
  have s3 := sub_toNat (a := q.pool.lent) (b := least (least q.debt q.rest.bankruptcyBuffer) q.pool.lent) (by omega)
  have s4 := sub_toNat (a := least q.debt q.rest.bankruptcyBuffer) (b :=
      least (least q.debt q.rest.bankruptcyBuffer) q.pool.lent)
    (by omega)
  have a2 := (checkedAdd_exact h2).2.2
  have a3 := (checkedAdd_exact h3).2.2
  obtain ⟨l5, -, a5⟩ := checkedSub_exact h5
  obtain ⟨l6, -, a6⟩ := checkedSub_exact h6
  obtain ⟨l7, -, a7⟩ := checkedSub_exact h7
  have one : (1 : UInt64).toNat = 1 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  have act : (q.terms.active && q.rest.bankruptcyBuffer - least q.debt q.rest.bankruptcyBuffer != 0) = true ↔
      q.terms.active = true ∧ (q.rest.bankruptcyBuffer - least q.debt q.rest.bankruptcyBuffer).toNat ≠ 0 := by
    rw [Bool.and_eq_true, bne_iff_ne]
    exact and_congr_right fun _ => not_congr UInt64.toNat_inj.symm
  have few (x : UInt64) := tooFew_iff (n := own) (u := x) (by omega)
  generalize (q.terms.active && q.rest.bankruptcyBuffer - least q.debt q.rest.bankruptcyBuffer != 0) = active at *
  have kept : (if (active && (tooFew own units || tooFew own q.rest.units)) = true then 0 else own).toNat =
      if active = true then bothKeep own.toNat units.toNat q.rest.units.toNat else own.toNat := by
    cases active
    · rfl
    have each : (tooFew own units || tooFew own q.rest.units) = true ↔
        own.toNat * 1000 < max units.toNat q.rest.units.toNat := by
      rw [Bool.or_eq_true, few, few]
      omega
    unfold bothKeep
    simp only [Bool.true_and, ↓reduceIte, each]
    split <;> rfl
  intro gone left paid
  have hg : gone = c.toNat := hc.symm
  have hl : left = own.toNat := by omega
  clear_value gone left
  refine ⟨require_ok h1, rfl, s2.trans (by omega), s1.trans (by omega), ?_, ?_, rfl, ?_, by omega, ?_, ?_, rfl,
    ?_, rfl, act, ?_⟩ <;> dsimp only
  · omega
  · omega
  · omega
  · rw [hl]; exact kept
  · omega
  · omega
  · rw [hl]
    cases active
    · rfl
    · exact kept

end Percolator.Core.Proofs.Portfolio
