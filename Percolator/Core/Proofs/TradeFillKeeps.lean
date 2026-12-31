import Percolator.Core.Proofs.TradeReduces

/-! # Every accepted fill keeps the traders' money

`fill_keeps` needs no assumption: whenever `fill` accepts, what was locked for a position is afterwards free, locked
again, or has paid the loss that the trader had there. And both traders together get no more than the market had. -/
namespace Percolator.Core.Proofs.TradeFillKeeps

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle (Pool Trader least collect payGains)
open Percolator.Core.Impl (TradeBook.book)
open Percolator.Core.Proofs.Settle (settle_ok sub_toNat least_toNat)
open Percolator.Core.Proofs.TradeBook (payGains_iff bookBoth_ok)
open Percolator.Core.Proofs.TradeFill (Filled)
open Percolator.Core.Proofs.TradeWorks (lossOf loss_any)
open Percolator.Core.Proofs.TradeReduces (asTrader)

/-- What a fill did with the money of one trader, who had a loss of `loss` in this market. -/
structure Kept (loss : Nat) (x y : Position) (n : Tally) : Prop where
  /-- The free money pays what the lock does not cover. -/
  debt : n.debt.toNat = loss - x.lock.toNat
  /-- The rest of the lock is still his. A gain that the market paid may come on top. -/
  kept : x.lock.toNat + n.debt.toNat ≤ n.freed.toNat + y.lock.toNat + loss
  lock : y.lock.toNat ≤ x.lock.toNat ∧ y.lock.toNat ≤ y.mm.toNat

theorem collect_ok {p p' : Pool} {money : UInt64} (h : (collect p money).eval = .ok p') :
    p'.crossMarginBuffer.toNat + p'.cash.toNat = p.crossMarginBuffer.toNat + p.cash.toNat + money.toNat := by
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨_, h1, _, h2, rfl⟩ := h
  have e1 := (checkedAdd_exact h1).2.2
  have e2 := (checkedAdd_exact h2).2.2
  have m := least_toNat money p.lent
  have s := sub_toNat (a := money) (b := least money p.lent) (by omega)
  dsimp only
  omega

theorem book_ok {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (TradeBook.book k p x).eval = .ok (p', x', debt)) :
    debt.toNat = lossOf k p x - x.cash.toNat ∧ x.cash.toNat ≤ x'.cash.toNat + lossOf k p x ∧
    p'.crossMarginBuffer.toNat + p'.cash.toNat + x'.cash.toNat =
      p.crossMarginBuffer.toNat + p.cash.toNat + x.cash.toNat + debt.toNat := by
  simp only [TradeBook.book, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, rfl, rfl, rfl⟩ := h
  obtain ⟨m, -, broke⟩ := settle_ok 0 h1
  have w := m.worth
  have e := m.money
  have q := m.claims
  have c := collect_ok h2
  unfold Settle.worth at w
  dsimp only at h1 c broke ⊢
  unfold lossOf
  by_cases some : 0 < d.toNat
  · obtain ⟨c1, c2⟩ := broke some
    omega
  · omega

theorem payGains_ok {t : Impl.Settle.Terms} {p p' : Pool} {x x' : Trader}
    (h : (payGains inPart t p x).eval = .ok (p', x')) : x.cash.toNat ≤ x'.cash.toNat ∧
    p'.crossMarginBuffer.toNat + p'.cash.toNat + x'.cash.toNat =
        p.crossMarginBuffer.toNat + p.cash.toNat + x.cash.toNat := by
  obtain ⟨_, _, paid, -, -, -, l1, -, l3, e⟩ := (payGains_iff ..).mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have a := Settle.add_toNat l3
  have m := least_toNat paid p.cash
  have s1 := sub_toNat (a := paid) (b := least paid p.cash) (by omega)
  have s2 := sub_toNat (a := p.cash) (b := least paid p.cash) (by omega)
  have s3 := sub_toNat (a := p.crossMarginBuffer) (b := paid - least paid p.cash) (by omega)
  dsimp only [TradeBook.pays]
  omega

/-- **Every accepted fill keeps the money** of the buyer `a` and of the seller `b`. -/
theorem fill_keeps {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : Filled t o slot m m' a b a' b' ta tb) :
    Kept (lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a)) a a' ta ∧
    Kept (lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b)) b b' tb ∧
    -- no money appears from nowhere
    ta.freed.toNat + a'.lock.toNat + tb.freed.toNat + b'.lock.toNat ≤ m.pool.crossMarginBuffer.toNat +
      m.pool.cash.toNat + a.lock.toNat + ta.debt.toNat + b.lock.toNat + tb.debt.toNat := by
  obtain ⟨_, _, x, y, _, _, _, _, _, -, -, -, -, -, -, book, -, -, -, -, -, -, pa, pb, -⟩ := h.parts
  obtain ⟨p1, p2, p3, a1, b1, h1, h2, h3, h4⟩ := bookBoth_ok book
  obtain ⟨d1, k1, e1⟩ := book_ok h1
  obtain ⟨d2, k2, e2⟩ := book_ok h2
  obtain ⟨k3, e3⟩ := payGains_ok h3
  obtain ⟨k4, e4⟩ := payGains_ok h4
  rw [loss_any _ p1 m.pool _ b.lock] at d2 k2
  have la := pa.lock
  have lb := pb.lock
  have fa := pa.freed
  have fb := pb.freed
  dsimp only at d1 k1 e1 d2 k2 e2
  unfold asTrader
  exact ⟨⟨d1, by omega, by omega, by omega⟩, ⟨d2, by omega, by omega, by omega⟩, by omega⟩

end Percolator.Core.Proofs.TradeFillKeeps
