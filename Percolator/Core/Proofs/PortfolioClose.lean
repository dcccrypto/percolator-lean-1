import Percolator.Core.Proofs.Portfolio

/-! # What closing the broke and spent positions does, proved for every input that it accepts -/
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

/-- Whether the closing call closes the position. -/
def closes (q : Position) : Bool := match (mustClose q).eval with
  | .ok b => b
  | .error _ => false

theorem closes_of {q : Position} {b : Bool} (h : (mustClose q).eval = .ok b) : closes q = b := by
  unfold closes
  rw [h]

theorem closes_debt {q : Position} (h : q.debt ≠ 0) : closes q = true := closes_of (by
  unfold mustClose
  rw [Scalar.eval_ite, decide_eq_false h]
  rfl)

/-- Closing a position: what it still has goes, then it does. -/
def closeNow (q : Position) : Scalar Position := do
  let q ← giveUp q
  close q

/-- Exactly the positions that `mustClose` names are closed. All others stay as they are. -/
theorem closeBroke_ok {l : List Position} : ∀ {r : List Position}, (closeBroke l).eval = .ok r →
    ∃ h : r.length = l.length, ∀ (i : Nat) (hi : i < l.length),
      (closes l[i] = false → r[i] = l[i]) ∧ (closes l[i] = true → (closeNow l[i]).eval = .ok r[i]) := by
  induction l with
  | nil =>
    intro r h
    obtain rfl := Except.ok.inj h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons q l ih =>
    intro r h
    simp only [closeBroke, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨q1, ⟨gone, must, h1⟩, r1, h2, rfl⟩ := h
    have is := closes_of must
    obtain ⟨e, f⟩ := ih h2
    refine ⟨congrArg (· + 1) e, fun i hi => ?_⟩
    match i with
    | 0 =>
      change (closes q = false → q1 = q) ∧ (closes q = true → (closeNow q).eval = .ok q1)
      rw [is]
      rw [Scalar.eval_ite] at h1
      cases gone
      · exact ⟨fun _ => (Except.ok.inj h1).symm, fun hn => absurd hn (by decide)⟩
      · exact ⟨fun hn => absurd hn (by decide), fun _ => h1⟩
    | i + 1 => exact f i (Nat.lt_of_succ_lt_succ hi)

/-- The closing call works only if no free money is left, and leaves none. -/
theorem closeAll_ok {free free' : UInt64} {l r : List Position} (h : (closeAll free l).eval = .ok (free', r)) :
    free' = 0 ∧ ∃ w s p, (settleAll ⟨free, 0⟩ l).eval = .ok (w, s) ∧ (payAll w.free s).eval = .ok (free', p) ∧
      p.map (·.debt.toNat) = missing w.free.toNat s ∧ w.free.toNat ≤ debts s ∧ (closeBroke p).eval = .ok r := by
  simp only [closeAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨w, s⟩, h1, u, h2, ⟨f, p⟩, h3, r1, h4, rfl, rfl⟩ := h
  have hd := settleAll_debts h1
  have hw := UInt64.le_iff_toNat_le.mp (require_ok h2)
  obtain ⟨a, b⟩ := payAll_ok h3
  have z : (0 : UInt64).toNat = 0 := rfl
  dsimp only at *
  exact ⟨UInt64.toNat_inj.mp (by omega), w, s, p, h1, h3, b, by omega, h4⟩

/-! ### What closing one position does to its market -/

/-- Contracts that `units` of a side stand for, rounded down. -/
def contractsDown (s : Side) (units : UInt64) : Nat :=
  if s.units ≤ s.contracts then units.toNat else units.toNat * s.contracts.toNat / s.units.toNat
/-- Contracts are gone while units are left, or fewer than one contract is left for a thousand units. -/
def TooFar (contracts own other : Nat) : Prop :=
  (contracts = 0 ∧ 0 < own) ∨ (0 < contracts ∧ (contracts * 1000 < own ∨ contracts * 1000 < other))

theorem cutTooFar_iff {n u : UInt64} (hn : n.toNat < 2 ^ 50) :
    cutTooFar n u = true ↔ (n.toNat = 0 ∧ 0 < u.toNat) ∨ (0 < n.toNat ∧ n.toNat * 1000 < u.toNat) := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have k : (1000 : UInt64).toNat = 1000 := rfl
  have e (x : UInt64) : x = 0 ↔ x.toNat = 0 := UInt64.toNat_inj.symm
  have m : (n * 1000).toNat = n.toNat * 1000 := by rw [UInt64.toNat_mul, k, Nat.mod_eq_of_lt (by omega)]
  unfold cutTooFar
  split
  · rename_i h
    rw [e] at h
    simp only [ne_eq, e, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · rename_i h
    rw [e] at h
    rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, m]
    omega

theorem staysActive_iff {a p : Bool} {had n u v : UInt64} (hn : n.toNat < 2 ^ 50) :
    staysActive a p had n u v = true ↔
      a = true ∧ p = true ∧ ¬ (had.toNat ≠ 0 ∧ TooFar n.toNat u.toNat v.toNat) := by
  have e (x : UInt64) : x = 0 ↔ x.toNat = 0 := UInt64.toNat_inj.symm
  simp only [staysActive, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    ← Bool.not_eq_true, cutTooFar_iff hn, ne_eq, e, TooFar, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  omega

/-- Closing one position. The buffer pays, the pool gets it, the position is gone. The other side keeps its units and
    gives up its contracts only while the market stays active. -/
theorem close_ok {q q' : Position} (hn : q.side.contracts.toNat < 2 ^ 50) (h : (close q).eval = .ok q') :
    let gone := contractsDown q.side q.trader.units
    let left := q.side.contracts.toNat - gone
    let paid := min q.debt.toNat q.rest.buffer.toNat
    q.rest.mayClose = true ∧ q'.trader = ⟨0, 0, 0, 0, 0, 0⟩ ∧ q'.debt.toNat = q.debt.toNat - paid ∧
    q'.rest.buffer.toNat = q.rest.buffer.toNat - paid ∧
    q'.pool.cash.toNat + q'.pool.insurance.toNat = q.pool.cash.toNat + q.pool.insurance.toNat + paid ∧
    q'.pool.lent.toNat = q.pool.lent.toNat - paid ∧ q'.pool.owed = q.pool.owed ∧
    q'.pool.insurance.toNat + q'.pool.lent.toNat = q.pool.insurance.toNat + q.pool.lent.toNat ∧
    gone ≤ q.side.contracts.toNat ∧ q'.side.contracts.toNat = left ∧
    q'.side.units.toNat + q.trader.units.toNat = q.side.units.toNat ∧ q'.side.k = q.side.k ∧
    q'.rest.openPositions.toNat + 1 = q.rest.openPositions.toNat ∧ q'.rest.units = q.rest.units ∧
    (q'.terms.active = true ↔ q.terms.active = true ∧ (q.debt.toNat = 0 ∨ q'.rest.buffer.toNat ≠ 0) ∧
      ¬ (q.side.contracts.toNat ≠ 0 ∧ TooFar left q'.side.units.toNat q.rest.units.toNat)) ∧
    q'.rest.contracts.toNat + (if q'.terms.active then gone else 0) = q.rest.contracts.toNat := by
  simp only [close, collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨u, h1, p, ⟨ins, h2, cash, h3, rfl⟩, c, h4, own, h5, units, h6, open', h7, oth, h8, rfl⟩ := h
  have hc : c.toNat = contractsDown q.side q.trader.units := by
    rw [Scalar.eval_ite] at h4
    unfold contractsDown
    by_cases hh : q.side.units ≤ q.side.contracts
    · simp only [hh, decide_true, ↓reduceIte] at h4 ⊢
      exact congrArg UInt64.toNat (Except.ok.inj h4).symm
    · simp only [hh, decide_false, Bool.false_eq_true, ↓reduceIte] at h4 ⊢
      exact (mulDivFloor_exact h4).2.2.1
  have m1 := least_toNat q.debt q.rest.buffer
  have s1 := sub_toNat (a := q.rest.buffer) (b := least q.debt q.rest.buffer) (by omega)
  have s2 := sub_toNat (a := q.debt) (b := least q.debt q.rest.buffer) (by omega)
  have m2 := least_toNat (least q.debt q.rest.buffer) q.pool.lent
  have s3 := sub_toNat (a := q.pool.lent) (b := least (least q.debt q.rest.buffer) q.pool.lent) (by omega)
  have s4 := sub_toNat (a := least q.debt q.rest.buffer) (b := least (least q.debt q.rest.buffer) q.pool.lent)
    (by omega)
  have a2 := (checkedAdd_exact h2).2.2
  have a3 := (checkedAdd_exact h3).2.2
  obtain ⟨l5, -, a5⟩ := checkedSub_exact h5
  obtain ⟨l6, -, a6⟩ := checkedSub_exact h6
  obtain ⟨l7, -, a7⟩ := checkedSub_exact h7
  obtain ⟨l8, -, a8⟩ := checkedSub_exact h8
  have one : (1 : UInt64).toNat = 1 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  have act := staysActive_iff (a := q.terms.active)
    (p := q.debt = 0 || q.rest.buffer - least q.debt q.rest.buffer ≠ 0) (u := units)
    (had := q.side.contracts) (v := q.rest.units) (n := own) (by omega)
  have pays : (decide (q.debt = 0) || decide (q.rest.buffer - least q.debt q.rest.buffer ≠ 0)) = true ↔
      q.debt.toNat = 0 ∨ (q.rest.buffer - least q.debt q.rest.buffer).toNat ≠ 0 := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact or_congr UInt64.toNat_inj.symm (not_congr UInt64.toNat_inj.symm)
  rw [pays] at act
  generalize staysActive _ _ _ _ _ _ = active at *
  intro gone left paid
  have hg : gone = c.toNat := hc.symm
  have hl : left = own.toNat := by omega
  clear_value gone left
  refine ⟨require_ok h1, rfl, s2.trans (by omega), s1.trans (by omega), ?_, ?_, rfl, ?_, by omega, hl.symm, ?_, rfl,
    ?_, rfl, by rw [hl]; exact act, ?_⟩ <;> dsimp only
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hg]
    cases active <;> simp only [Bool.false_eq_true, ↓reduceIte] at l8 a8 ⊢ <;> omega

/-! ### What a closed position still had -/

theorem giveUp_ok {q g : Position} (h : (giveUp q).eval = .ok g) :
    g = { q with rest := { q.rest with buffer := g.rest.buffer } } ∧
    g.rest.buffer.toNat = q.rest.buffer.toNat + q.trader.cash.toNat := by
  simp only [giveUp, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨buffer, h1, rfl⟩ := h
  exact ⟨rfl, (checkedAdd_exact h1).2.2⟩

/-- `close_ok` for a position that may still have something. -/
theorem closeNow_ok {q q' : Position} (hn : q.side.contracts.toNat < 2 ^ 50) (h : (closeNow q).eval = .ok q') :
    let gone := contractsDown q.side q.trader.units
    let left := q.side.contracts.toNat - gone
    q.rest.mayClose = true ∧ q'.trader = ⟨0, 0, 0, 0, 0, 0⟩ ∧
    gone ≤ q.side.contracts.toNat ∧ q'.side.contracts.toNat = left ∧
    q'.side.units.toNat + q.trader.units.toNat = q.side.units.toNat ∧ q'.side.k = q.side.k ∧
    q'.rest.openPositions.toNat + 1 = q.rest.openPositions.toNat ∧ q'.rest.units = q.rest.units ∧
    (q'.terms.active = true ↔ q.terms.active = true ∧ (q.debt.toNat = 0 ∨ q'.rest.buffer.toNat ≠ 0) ∧
      ¬ (q.side.contracts.toNat ≠ 0 ∧ TooFar left q'.side.units.toNat q.rest.units.toNat)) ∧
    q'.rest.contracts.toNat + (if q'.terms.active then gone else 0) = q.rest.contracts.toNat := by
  simp only [closeNow, Scalar.eval_ok_bind] at h
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨is, -⟩ := giveUp_ok h1
  have same : g.side = q.side ∧ g.trader = q.trader ∧ g.terms = q.terms ∧ g.rest.mayClose = q.rest.mayClose ∧
      g.rest.openPositions = q.rest.openPositions ∧ g.rest.units = q.rest.units ∧
      g.rest.contracts = q.rest.contracts ∧ g.debt = q.debt := by
    rw [is]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨side, trader, terms, may, opens, units, contracts, debt⟩ := same
  obtain ⟨a, b, -, -, -, -, -, -, c⟩ := close_ok (side ▸ hn) h2
  rw [side, trader, terms, may, opens, units, contracts, debt] at *
  exact ⟨a, b, c⟩

/-! ### Which positions are spent -/

/-- `leastOwn` as a number. -/
def leastNat (q : Position) : Nat :=
  let value := contractsDown q.side q.trader.units * q.terms.mark.toNat / 10 ^ 6
  max 1 (min (min (value * q.rest.stepBps.toNat / 10 ^ 4) (value * q.rest.feeBps.toNat / 10 ^ 4))
    (q.trader.mm.toNat * 3 / 5))
/-- Without the position's contracts and units a side of its market is cut too far. -/
def Cuts (q : Position) : Prop := q.side.contracts.toNat ≠ 0 ∧
  TooFar (q.side.contracts.toNat - contractsDown q.side q.trader.units)
    (q.side.units.toNat - q.trader.units.toNat) q.rest.units.toNat

theorem leastOwn_ok {q : Position} {held n : UInt64} (hc : held.toNat = contractsDown q.side q.trader.units)
    (h : (leastOwn q held).eval = .ok n) : n.toNat = leastNat q := by
  simp only [leastOwn, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨value, h2, step, h3, fee, h5, floor, h4, rfl⟩ := h
  have a : value.toNat = held.toNat * q.terms.mark.toNat / 10 ^ 6 := (mulDivFloor_exact h2).2.2.1
  have b : step.toNat = value.toNat * q.rest.stepBps.toNat / 10 ^ 4 := (bpsFloor_exact h3).2.1
  have d : fee.toNat = value.toNat * q.rest.feeBps.toNat / 10 ^ 4 := (bpsFloor_exact h5).2.1
  have c : floor.toNat = q.trader.mm.toNat * 3 / 5 := (mulDivFloor_exact h4).2.2.1
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [greatest_toNat, least_toNat, least_toNat, one, c, b, d, a, hc]
  rfl

/-- The market is active and its price young, the lock is less than `leastNat`, no gain is unpaid, and no side is cut
    too far. -/
def Spent (q : Position) : Prop := q.terms.active = true ∧ q.rest.mayClose = true ∧ q.trader.mm ≠ 0 ∧
  q.trader.cash.toNat < leastNat q ∧ q.trader.unpaid = 0 ∧ ¬ Cuts q

theorem spent_ok {q : Position} {b : Bool} (hn : q.side.contracts.toNat < 2 ^ 50) (h : (spent q).eval = .ok b) :
    b = true ↔ Spent q := by
  unfold spent at h
  rw [Scalar.eval_ite] at h
  by_cases may : q.terms.active = true ∧ q.rest.mayClose = true ∧ q.trader.mm ≠ 0 ∧ q.trader.unpaid = 0
  · rw [decide_eq_true may] at h
    simp only [↓reduceIte, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨held, h1, n, h2, contracts, h3, units, h4, rfl⟩ := h
    have hc : held.toNat = contractsDown q.side q.trader.units := by
      rw [Scalar.eval_ite] at h1
      unfold contractsDown
      by_cases hh : q.side.units ≤ q.side.contracts
      · simp only [hh, decide_true, ↓reduceIte] at h1 ⊢
        exact congrArg UInt64.toNat (Except.ok.inj h1).symm
      · simp only [hh, decide_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact (mulDivFloor_exact h1).2.2.1
    have e := leastOwn_ok hc h2
    obtain ⟨-, -, c⟩ := checkedSub_exact h3
    obtain ⟨-, -, u⟩ := checkedSub_exact h4
    unfold Spent Cuts
    rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, staysActive_iff (by omega), e, c, u, hc]
    exact ⟨fun ⟨x, _, _, y⟩ => ⟨may.1, may.2.1, may.2.2.1, x, may.2.2.2, y⟩,
      fun ⟨_, _, _, x, _, y⟩ => ⟨x, rfl, rfl, y⟩⟩
  · rw [decide_eq_false may] at h
    obtain rfl := Except.ok.inj h
    exact ⟨fun h => absurd h (by decide), fun h => absurd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩ may⟩

/-- A position is closed if it is broke or spent. -/
theorem closes_iff {q : Position} {b : Bool} (hn : q.side.contracts.toNat < 2 ^ 50) (h : (mustClose q).eval = .ok b) :
    closes q = true ↔ q.debt ≠ 0 ∨ Spent q := by
  by_cases none : q.debt = 0
  · have is := closes_of h
    unfold mustClose at h
    rw [Scalar.eval_ite, decide_eq_true none] at h
    rw [is, spent_ok hn h]
    exact ⟨.inr, fun g => g.resolve_left fun n => n none⟩
  · exact ⟨fun _ => .inl none, fun _ => closes_debt none⟩

end Percolator.Core.Proofs.Portfolio
