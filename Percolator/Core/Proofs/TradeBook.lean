import Percolator.Core.Impl.TradeBook
import Percolator.Core.Proofs.Settle

/-! # A trade books both traders by the rule of the refresh -/
namespace Percolator.Core.Proofs.TradeBook

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Impl.TradeBook Percolator.Core.Proofs.Settle

/-- What the market may use for the limit of lent cross-margin buffer. -/
def backing (p : Pool) : UInt64 := p.crossMarginBuffer + least p.lent (most - p.crossMarginBuffer)

theorem backing_toNat (p : Pool) : (backing p).toNat = min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) := by
  have b1 := p.crossMarginBuffer.toNat_lt
  have b2 := p.lent.toNat_lt
  have r1 := sub_toNat (a := most) (b := p.crossMarginBuffer) (by rw [most_toNat]; omega)
  rw [most_toNat] at r1
  have r2 := least_toNat p.lent (most - p.crossMarginBuffer)
  unfold backing
  rw [add_toNat (by omega)]
  omega

/-- The pool after paying `paid`. -/
def pays (p : Pool) (paid : UInt64) : Pool :=
  let lend := paid - least paid p.cash
  { p with
    owed := p.owed - paid, cash := p.cash - least paid p.cash, crossMarginBuffer := p.crossMarginBuffer - lend
    lent := p.lent + lend }

/-- `payGains` pays `paid` exactly under these conditions. -/
theorem payGains_iff {inPart : Bool} (t : Terms) (p : Pool) (x : Trader) (r : Pool × Trader) :
    (payGains inPart t p x).eval = .ok r ↔ ∃ limit funds paid : UInt64,
      (bpsFloor (backing p) t.lendBps).eval = .ok limit ∧
      funds.toNat = p.cash.toNat + min p.crossMarginBuffer.toNat (limit.toNat - p.lent.toNat) ∧
      paid = payable inPart t.active p funds x.unpaid ∧
      paid.toNat - p.cash.toNat ≤ p.crossMarginBuffer.toNat ∧ paid.toNat ≤ p.owed.toNat ∧
      x.cash.toNat + paid.toNat < 2 ^ 64 ∧
      r = (pays p paid, { x with cash := x.cash + paid, unpaid := x.unpaid - paid }) := by
  have rest (paid : UInt64) : (paid - least paid p.cash).toNat = paid.toNat - p.cash.toNat := by
    have := least_toNat paid p.cash
    rw [sub_toNat (by omega)]
    omega
  have usable (limit : UInt64) : (least p.crossMarginBuffer (excess limit p.lent)).toNat =
      min p.crossMarginBuffer.toNat (limit.toNat - p.lent.toNat) := by rw [least_toNat, excess_toNat]
  simp only [payGains, Impl.Settle.poolFunds, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  constructor
  · rintro ⟨funds, ⟨limit, h2, h3⟩, ins, h4, owed, h5, cash, h6, h⟩
    have e3 := (checkedAdd_exact h3).2.2
    obtain ⟨l4, e4, -⟩ := checkedSub_exact h4
    obtain ⟨l5, e5, -⟩ := checkedSub_exact h5
    obtain ⟨l6, e6, -⟩ := checkedAdd_exact h6
    rw [usable] at e3
    rw [rest] at l4
    subst e4 e5 e6
    exact ⟨limit, funds, _, h2, e3, rfl, l4, l5, l6, h.symm⟩
  · rintro ⟨limit, funds, paid, h2, e3, rfl, l4, l5, l6, rfl⟩
    have u := usable limit
    have f := funds.toNat_lt
    refine ⟨funds, ⟨limit, h2, (checkedAdd_eval_ok_iff ..).mpr ⟨by omega, ?_, by omega⟩⟩, _,
      (checkedSub_eval_ok_iff ..).mpr ⟨by rw [rest]; exact l4, rfl, sub_toNat (by rw [rest]; exact l4)⟩, _,
      (checkedSub_eval_ok_iff ..).mpr ⟨l5, rfl, sub_toNat l5⟩, _,
      (checkedAdd_eval_ok_iff ..).mpr ⟨l6, rfl, add_toNat l6⟩, rfl⟩
    exact UInt64.toNat_inj.mp (by rw [add_toNat (by omega)]; omega)

/-- One payment after another is one payment of the sum. -/
theorem pays_pays {p : Pool} {a b : UInt64} (fits : a.toNat + b.toNat < 2 ^ 64) :
    pays (pays p a) b = pays p (a + b) := by
  have cash (x : UInt64) : (p.cash - least x p.cash).toNat = p.cash.toNat - x.toNat := by
    have := least_toNat x p.cash
    rw [sub_toNat (by omega)]
    omega
  have rest (x c : UInt64) : (x - least x c).toNat = x.toNat - c.toNat := by
    have := least_toNat x c
    rw [sub_toNat (by omega)]
    omega
  have sum := add_toNat fits
  have lent : a + b - least (a + b) p.cash = (a - least a p.cash) + (b - least b (p.cash - least a p.cash)) := by
    have := (a + b).toNat_lt
    refine UInt64.toNat_inj.mp ?_
    rw [add_toNat (by rw [rest, rest, cash]; omega), rest, rest, rest, cash]
    omega
  have left : p.cash - least a p.cash - least b (p.cash - least a p.cash) = p.cash - least (a + b) p.cash := by
    have := least_toNat b (p.cash - least a p.cash)
    refine UInt64.toNat_inj.mp ?_
    rw [sub_toNat (by omega), cash]
    rw [cash] at this ⊢
    omega
  unfold pays
  dsimp only
  have minus (x y z : UInt64) : x - y - z = x - (y + z) := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.neg_add, UInt64.sub_eq_add_neg,
      UInt64.add_assoc]
  rw [lent, left, minus, minus, UInt64.add_assoc]

/-- Paying both as one gain is paying the one and then the other, exactly as a refresh pays. -/
theorem payBoth_eq {t : Terms} {p p' : Pool} {a b a' b' : Trader} (h : (payBoth t p a b).eval = .ok (p', a', b')) :
    ∃ p1, (payGains false t p a).eval = .ok (p1, a') ∧ (payGains false t p1 b).eval = .ok (p', b') := by
  simp only [payBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨gains, h1, ⟨q, x⟩, h2, cashA, h3, cashB, h4, h⟩ := h
  obtain ⟨limit, funds, paid, l1, l2, l3, l4, l5, l6, l7⟩ := (payGains_iff ..).mp h2
  simp only [Prod.mk.injEq] at h l7
  obtain ⟨rfl, rfl⟩ := l7
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨-, eg, g⟩ := checkedAdd_exact h1
  obtain ⟨c3, e3, -⟩ := checkedAdd_exact h3
  obtain ⟨c4, e4, -⟩ := checkedAdd_exact h4
  dsimp only at l3 c3 e3 c4 e4 ⊢
  rw [payable_full] at l3
  rw [UInt64.zero_add] at *
  subst e3 e4
  by_cases can : (t.active && decide (p.owed ≤ funds)) = true
  · rw [ite_eq_left can] at l3
    subst l3
    have toA : least a.unpaid paid = a.unpaid := UInt64.toNat_inj.mp (by rw [least_toNat]; omega)
    have toB : paid - a.unpaid = b.unpaid := UInt64.toNat_inj.mp (by rw [sub_toNat (by omega)]; omega)
    rw [toA] at c3 c4 ⊢
    rw [toB] at c4 ⊢
    have can' := can
    rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at can
    have m1 := least_toNat a.unpaid p.cash
    have s1 := sub_toNat (a := a.unpaid) (b := least a.unpaid p.cash) (by omega)
    have s2 := sub_toNat (a := p.cash) (b := least a.unpaid p.cash) (by omega)
    have s3 := sub_toNat (a := p.crossMarginBuffer) (b := a.unpaid - least a.unpaid p.cash) (by omega)
    have b0 := limit.toNat_lt
    have b1 := p.lent.toNat_lt
    have s4 := add_toNat (a := p.lent) (b := a.unpaid - least a.unpaid p.cash) (by omega)
    have s5 := sub_toNat (a := p.owed) (b := a.unpaid) (by omega)
    have s6 := sub_toNat (a := funds) (b := a.unpaid) (by omega)
    have same : backing (pays p a.unpaid) = backing p := UInt64.toNat_inj.mp (by
      rw [backing_toNat, backing_toNat]
      dsimp only [pays]
      omega)
    refine ⟨pays p a.unpaid, (payGains_iff ..).mpr ⟨limit, funds, a.unpaid, l1, l2, by rw [payable_full, ite_eq_left can'], by omega,
      by omega, c3, rfl⟩, (payGains_iff ..).mpr ⟨limit, funds - a.unpaid, b.unpaid, same ▸ l1, ?_, ?_, ?_, ?_, c4, ?_⟩⟩
    · dsimp only [pays]
      omega
    · rw [payable_full, ite_eq_left]
      rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      exact ⟨can.1, by dsimp only [pays]; omega⟩
    · dsimp only [pays]
      omega
    · dsimp only [pays]
      omega
    · rw [eg, pays_pays (by omega)]
  · rw [ite_eq_right can] at l3
    subst l3
    have zero (u : UInt64) : least u 0 = 0 := UInt64.toNat_inj.mp (by rw [least_toNat]; exact Nat.min_zero _)
    have none_ : pays p 0 = p := by unfold pays; simp [least_zero]
    simp only [none_, zero, UInt64.sub_zero, UInt64.add_zero]
    have off (n : UInt64) : (0 : UInt64) = payable false t.active p funds n := by
      rw [payable_full, ite_eq_right can]
    have keeps (x : Trader) : (p, x) = (pays p 0, { x with cash := x.cash + 0, unpaid := x.unpaid - 0 }) := by
      rw [none_, UInt64.add_zero, UInt64.sub_zero]
    exact ⟨p, (payGains_iff ..).mpr ⟨limit, funds, 0, l1, l2, off _, l4, l5, a.cash.toNat_lt, keeps a⟩,
      (payGains_iff ..).mpr ⟨limit, funds, 0, l1, l2, off _, l4, l5, b.cash.toNat_lt, keeps b⟩⟩

/-- Paying a loss in two parts is paying it at once. -/
theorem collect_collect {p p1 p2 : Pool} {a b : UInt64} (fits : a.toNat + b.toNat < 2 ^ 64)
    (h1 : (collect p a).eval = .ok p1) (h2 : (collect p1 b).eval = .ok p2) : (collect p (a + b)).eval = .ok p2 := by
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h1 h2
  obtain ⟨i1, h3, c1, h4, rfl⟩ := h1
  obtain ⟨i2, h5, c2, h6, rfl⟩ := h2
  dsimp only at h5 h6
  have e3 := (checkedAdd_exact h3).2.2
  have e4 := (checkedAdd_exact h4).2.2
  have e5 := (checkedAdd_exact h5).2.2
  have e6 := (checkedAdd_exact h6).2.2
  have sum := add_toNat fits
  have m1 := least_toNat a p.lent
  have s1 := sub_toNat (a := p.lent) (b := least a p.lent) (by omega)
  have s2 := sub_toNat (a := a) (b := least a p.lent) (by omega)
  have m2 := least_toNat b (p.lent - least a p.lent)
  have s3 := sub_toNat (a := b) (b := least b (p.lent - least a p.lent)) (by omega)
  have s4 := sub_toNat (a := p.lent - least a p.lent) (b := least b (p.lent - least a p.lent)) (by omega)
  have m3 := least_toNat (a + b) p.lent
  have s5 := sub_toNat (a := a + b) (b := least (a + b) p.lent) (by omega)
  have s6 := sub_toNat (a := p.lent) (b := least (a + b) p.lent) (by omega)
  have b1 := i2.toNat_lt
  have b2 := c2.toNat_lt
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  refine ⟨i2, (checkedAdd_eval_ok_iff ..).mpr ⟨by omega, UInt64.toNat_inj.mp ?_, by omega⟩, c2,
    (checkedAdd_eval_ok_iff ..).mpr ⟨by omega, UInt64.toNat_inj.mp ?_, by omega⟩, ?_⟩
  · rw [add_toNat (by omega)]
    omega
  · rw [add_toNat (by omega)]
    omega
  · have lent : p.lent - least (a + b) p.lent = p.lent - least a p.lent - least b (p.lent - least a p.lent) :=
      UInt64.toNat_inj.mp (by omega)
    rw [lent]

/-- **Booking with the lock alone is settling with all the cash**, exactly as a refresh does it, if the `extra` cash
    covers the rest of the loss. -/
theorem book_is_settle {k : UInt64} {p p' : Pool} {x x' : Trader} {debt extra : UInt64}
    (h : (book k p x).eval = .ok (p', x', debt)) (can : debt.toNat ≤ extra.toNat)
    (fits : x.cash.toNat + extra.toNat < 2 ^ 64) :
    (settle k p { x with cash := x.cash + extra }).eval =
      .ok (p', { x' with cash := x'.cash + (extra - debt) }, 0) := by
  simp only [book, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h1 ⊢
  obtain ⟨won, w, lost, l, owed, o, p3, c, rfl, rfl, rfl⟩ := h1
  dsimp only at h2 can ⊢
  refine ⟨won, w, lost, l, owed, o, p2, ?_⟩
  generalize least lost (x.unpaid + _) = fromGains at *
  generalize lost - fromGains = rest at *
  have m1 := least_toNat rest x.cash
  have s1 := sub_toNat (a := rest) (b := least rest x.cash) (by omega)
  have s2 := sub_toNat (a := x.cash) (b := least rest x.cash) (by omega)
  have sum := add_toNat fits
  have s3 := sub_toNat can
  have all : least rest (x.cash + extra) = rest := UInt64.toNat_inj.mp (by rw [least_toNat]; omega)
  have parts : least rest x.cash + (rest - least rest x.cash) = rest :=
    UInt64.toNat_inj.mp (by rw [add_toNat (by have := rest.toNat_lt; omega)]; omega)
  rw [all]
  refine ⟨?_, rfl, ?_, UInt64.sub_self _⟩
  · have := collect_collect (by have := rest.toNat_lt; omega) c h2
    rwa [parts] at this
  · congr 1
    refine UInt64.toNat_inj.mp ?_
    rw [add_toNat (by omega), sub_toNat (by omega)]
    omega

/-- The whole booking: each trader is settled and paid by the two steps of a refresh. -/
theorem bookBoth_ok {t : Terms} {kA kB : UInt64} {p p' : Pool} {a b a' b' : Trader} {debtA debtB : UInt64}
    (h : (bookBoth t kA kB p a b).eval = .ok (p', a', b', debtA, debtB)) : ∃ p1 p2 p3 a1 b1,
    (book kA p a).eval = .ok (p1, a1, debtA) ∧ (book kB p1 b).eval = .ok (p2, b1, debtB) ∧
    (payGains false t p2 a1).eval = .ok (p3, a') ∧ (payGains false t p3 b1).eval = .ok (p', b') := by
  simp only [bookBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, a1, dA⟩, h1, ⟨p2, b1, dB⟩, h2, ⟨p4, a2, b2⟩, h3, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨p3, h4, h5⟩ := payBoth_eq h3
  exact ⟨p1, p2, p3, a1, b1, h1, h2, h4, h5⟩

end Percolator.Core.Proofs.TradeBook
