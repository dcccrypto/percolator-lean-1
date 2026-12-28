import Percolator.Core.Proofs.TradeBook
import Percolator.Core.Proofs.TradeWorks

/-! # The gains of two traders when a trade books them

The booking pays both gains into the traders' cash, or it pays none (`bookBoth_gains`). `gainOf` tells a gain before
it is booked. -/
namespace Percolator.Core.Proofs.TradeGains

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Impl.TradeBook
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeBook
open Percolator.Core.Proofs.TradeWorks (lossOf)

/-- What the pool can pay winners: the money that losers paid, and insurance that it may still lend. -/
def fundsNat (t : Terms) (p : Pool) : Nat := p.cash.toNat + min p.insurance.toNat
  (min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 - p.lent.toNat)

/-- Both gains are paid into the cash, or the pool and both traders stay as they are. -/
theorem payBoth_cases {t : Terms} {p p' : Pool} {a b a' b' : Trader}
    (h : (payBoth t p a b).eval = .ok (p', a', b')) :
    (a'.unpaid = 0 ∧ b'.unpaid = 0 ∧ a'.cash.toNat = a.cash.toNat + a.unpaid.toNat ∧
      b'.cash.toNat = b.cash.toNat + b.unpaid.toNat) ∨
    (a' = a ∧ b' = b ∧ p'.owed = p.owed) := by
  simp only [payBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨gains, h1, ⟨q, x⟩, h2, cashA, h3, cashB, h4, h⟩ := h
  obtain ⟨limit, funds, paid, -, -, l3, -, -, l6, l7⟩ := (payGains_iff ..).mp h2
  simp only [Prod.mk.injEq] at h l7
  obtain ⟨rfl, rfl⟩ := l7
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨c1, eg, g⟩ := checkedAdd_exact h1
  obtain ⟨c3, e3, -⟩ := checkedAdd_exact h3
  obtain ⟨c4, e4, -⟩ := checkedAdd_exact h4
  dsimp only at l3 c3 e3 c4 e4 ⊢
  rw [UInt64.zero_add] at *
  subst e3 e4
  rw [payable_full] at l3
  split at l3
  · subst l3
    have toA : least a.unpaid paid = a.unpaid := UInt64.toNat_inj.mp (by rw [least_toNat]; omega)
    have toB : paid - a.unpaid = b.unpaid := UInt64.toNat_inj.mp (by rw [sub_toNat (by omega)]; omega)
    rw [toA] at c3 c4 ⊢
    rw [toB] at c4 ⊢
    exact .inl ⟨UInt64.sub_self _, UInt64.sub_self _, add_toNat c3, add_toNat c4⟩
  · subst l3
    have none : least a.unpaid 0 = 0 := UInt64.toNat_inj.mp (by rw [least_toNat]; exact Nat.min_zero _)
    rw [none, UInt64.sub_zero]
    exact .inr ⟨by simp, by simp, by simp [pays]⟩

/-- The whole booking. `a₁` and `b₁` are the two traders settled but not paid. -/
theorem bookBoth_gains {t : Terms} {kA kB : UInt64} {p p' : Pool} {a b a' b' : Trader} {debtA debtB : UInt64}
    (h : (bookBoth t kA kB p a b).eval = .ok (p', a', b', debtA, debtB)) : ∃ p1 p2 a1 b1,
    (book kA p a).eval = .ok (p1, a1, debtA) ∧ (book kB p1 b).eval = .ok (p2, b1, debtB) ∧
    ((a'.unpaid = 0 ∧ b'.unpaid = 0 ∧ a'.cash.toNat = a1.cash.toNat + a1.unpaid.toNat ∧
      b'.cash.toNat = b1.cash.toNat + b1.unpaid.toNat) ∨
    (a' = a1 ∧ b' = b1 ∧ p'.owed = p2.owed)) := by
  simp only [bookBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, a1, dA⟩, h1, ⟨p2, b1, dB⟩, h2, ⟨p3, a2, b2⟩, h3, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨p1, p2, a1, b1, h1, h2, ?_⟩
  rcases payBoth_cases h3 with paid | ⟨ea, eb, eo⟩
  · exact .inl paid
  · exact .inr ⟨ea, eb, eo⟩

/-- Booking changes what the market owes by exactly the change of the trader's unpaid gain. -/
theorem book_owed {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (book k p x).eval = .ok (p', x', debt)) :
    p'.owed.toNat + x.unpaid.toNat = p.owed.toNat + x'.unpaid.toNat := by
  simp only [book, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, -, -, f1, f2, h3, h4, rfl, -⟩ := settle_split h1
  have kept (q q' : Pool) (money : UInt64) (h : (collect q money).eval = .ok q') : q'.owed = q.owed := by
    simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨_, -, _, -, rfl⟩ := h
    rfl
  rw [kept _ _ _ h2, kept _ _ _ h4]
  obtain ⟨le, -, e⟩ := checkedSub_exact h3
  have a1 := add_toNat (a := x.unpaid) (b := got) f2
  have a2 := add_toNat (a := p.owed) (b := got) f1
  have m := least_toNat lost (x.unpaid + got)
  have s1 := sub_toNat (a := x.unpaid + got) (b := least lost (x.unpaid + got)) (by omega)
  dsimp only
  omega

/-- The unpaid gain that a trader has after booking: what was unpaid, with what the price did. -/
def gainOf (k : UInt64) (p : Pool) (x : Trader) : Nat := ((x.unpaid.toNat : Int) + booked k p x).toNat

theorem booked_owed {k : UInt64} {p p' : Pool} {x : Trader} (h : p.owed = p'.owed) : booked k p x = booked k p' x := by
  unfold booked
  rw [h]

/-- What a trader has after `book`: the booked gain, and the cash less the loss, plus what he owes beyond it. -/
theorem book_trader {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (TradeBook.book k p x).eval = .ok (p', x', debt)) :
    x'.unpaid.toNat = gainOf k p x ∧ x'.cash.toNat + lossOf k p x = x.cash.toNat + debt.toNat := by
  simp only [TradeBook.book, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, booked_, one, f1, f2, h3, h4, rfl, rfl⟩ := settle_split h1
  have a1 := add_toNat (a := x.unpaid) (b := got) f2
  have m1 := least_toNat lost (x.unpaid + got)
  have s1 := sub_toNat (a := x.unpaid + got) (b := least lost (x.unpaid + got)) (by omega)
  have s2 := sub_toNat (a := lost) (b := least lost (x.unpaid + got)) (by omega)
  have m2 := least_toNat (lost - least lost (x.unpaid + got)) x.cash
  have s3 := sub_toNat (a := x.cash) (b := least (lost - least lost (x.unpaid + got)) x.cash) (by omega)
  have s4 := sub_toNat (a := lost - least lost (x.unpaid + got))
    (b := least (lost - least lost (x.unpaid + got)) x.cash) (by omega)
  unfold gainOf lossOf
  rw [booked_]
  dsimp only
  omega

end Percolator.Core.Proofs.TradeGains
