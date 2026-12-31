import Percolator.Core.Proofs.TradeAffords
import Percolator.Core.Proofs.TradeBatchWorks

/-! # Every trade that the markets allow and both can afford works (Op 23, on the calculation)

`trade_works` puts together the theorem for one fill (`TradeAffords`) and the one for a list of fills
(`TradeBatchWorks`). What is assumed is said about the numbers before the trade. -/
namespace Percolator.Core.Proofs.TradeBatch

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split.charged)
open Percolator.Core.Proofs.TradeStep (feeOf priceDiff gap)
open Percolator.Core.Proofs.TradeWorks (lossOf)
open Percolator.Core.Proofs.TradeReduces (InLimits asTrader)
open Percolator.Core.Proofs.TradeAffords (splitOf sizeA sizeB costA costB fill_works creditBefore buyerGain sellerGain)
open Percolator.Core.Proofs.TradeSize (askedMargin)
open Percolator.Core.Proofs.TradeCredit (fill_credit)
open Percolator.Core.Proofs.TradeFill (Far)

/-- What a fill means for the buyer `a`, and for the seller `b`. -/
def buyerShare (t : Terms) (o : Order) (m : Book) (a b : Position) : Share :=
  ⟨a, lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a), askedMargin t m (sizeA o m a) t.mmBps,
    askedMargin t m (sizeA o m a) t.imBps, (-priceDiff t o.qty (pick o.price o.price t.mark)).toNat, costA t o m a b,
    creditBefore t m a b (buyerGain m a),
    (splitOf o m a b).charged true != 0 ||
      (decide (Far t (pick o.price o.price t.mark)) && decide (0 < costA t o m a b))⟩
def sellerShare (t : Terms) (o : Order) (m : Book) (a b : Position) : Share :=
  ⟨b, lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b), askedMargin t m (sizeB o m b) t.mmBps,
    askedMargin t m (sizeB o m b) t.imBps, (priceDiff t o.qty (pick o.price o.price t.mark)).toNat, costB t o m a b,
    creditBefore t m a b (sellerGain m a b),
    (splitOf o m a b).charged false != 0 ||
      (decide (Far t (pick o.price o.price t.mark)) && decide (0 < costB t o m a b))⟩

namespace Offer
variable (f : Offer)
def buyer : Position := if f.buys then f.x else f.y
def seller : Position := if f.buys then f.y else f.x

/-- The fill with what it means for both. -/
def deal : Deal :=
  let a := buyerShare f.terms f.order f.book f.buyer f.seller
  let b := sellerShare f.terms f.order f.book f.buyer f.seller
  ⟨f, if f.buys then a else b, if f.buys then b else a⟩

/-- Both fees. -/
def fees : Nat :=
  let s := splitOf f.order f.book f.buyer f.seller
  feeOf f.terms (s.charged true) + feeOf f.terms (s.charged false)

/-- The market allows this fill, and its own numbers are sound. -/
structure Allowed : Prop where
  limits : InLimits f.terms f.book
  allowed : TradeAffords.Allowed f.terms f.order f.book f.buyer f.seller
  sums : TradeAffords.Sums f.terms f.order f.book f.buyer f.seller
end Offer

theorem fits_one {α : Type} {l : List α} (g : α → Nat) {d : α} (h : d ∈ l) : g d ≤ (l.map g).sum := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

/-- One fill works, if the money in its market, the price difference and the fees fit in 64 bits. -/
theorem deal_works {f : Offer} (ok : f.Allowed)
    (money : f.book.pool.crossMarginBuffer.toNat + f.book.pool.cash.toNat + f.x.lock.toNat + (f.lossOf f.x -
        f.x.lock.toNat) +
      f.y.lock.toNat + (f.lossOf f.y - f.y.lock.toNat) < 2 ^ 64)
    (moves : f.deal.taker.gets + f.deal.lp.gets + f.fees < 2 ^ 64) : f.deal.Works := by
  obtain ⟨t, o, slot, m, buys, x, y⟩ := f
  obtain ⟨limits, allowed, sums⟩ := ok
  have cases_ : priceDiff t o.qty (pick o.price o.price t.mark) = gap t o.qty (pick o.price o.price t.mark) ∨
      priceDiff t o.qty (pick o.price o.price t.mark) = -(gap t o.qty (pick o.price o.price t.mark) : Int) := by
    unfold priceDiff
    split
    · exact .inl rfl
    · exact .inr rfl
  cases buys
  · simp only [Offer.buyer, Offer.seller, Offer.deal, Offer.fees, Offer.lossOf, Bool.false_eq_true, ite_false]
      at limits allowed sums money moves ⊢
    dsimp only [buyerShare, sellerShare] at moves
    obtain ⟨m', a', ta, b', tb, whole, redA, redB, eA, eB, -⟩ := fill_works limits allowed sums _ _ rfl rfl (by omega)
      (by unfold costA; omega) (by unfold costB; omega) (by omega)
    have dA := redA.debt
    have dB := redB.debt
    obtain ⟨_, _, ca, cb, rfl, rfl, hca, hcb, cA, cB⟩ := fill_credit whole sums.owed (by omega)
    have low := Proofs.TradeCredit.credit_le whole sums.owed (by omega) (.inr rfl) hcb
    have low' := Proofs.TradeCredit.credit_le whole sums.owed (by omega) (.inl rfl) hca
    refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨m', b', a', tb, ta⟩, cb, ca, ?_, ?_, ?_, ⟨hcb, cB⟩, ⟨hca, cA⟩, low, low'⟩
    · simp only [Offer.run, TradeFill.fillTaker_eq, Bool.false_eq_true, ite_false, Scalar.eval_ok_bind,
        Scalar.eval_ok_pure]
      exact ⟨_, ⟨_, whole, rfl⟩, rfl⟩
    · exact ⟨redB.mm, redB.im, eB, redB.money, redB.needs⟩
    · exact ⟨redA.mm, redA.im, eA, redA.money, redA.needs⟩
  · simp only [Offer.buyer, Offer.seller, Offer.deal, Offer.fees, Offer.lossOf, ite_true]
      at limits allowed sums money moves ⊢
    dsimp only [buyerShare, sellerShare] at moves
    obtain ⟨m', a', ta, b', tb, whole, redA, redB, eA, eB, -⟩ := fill_works limits allowed sums _ _ rfl rfl (by omega)
      (by unfold costA; omega) (by unfold costB; omega) (by omega)
    have dA := redA.debt
    have dB := redB.debt
    obtain ⟨_, _, ca, cb, rfl, rfl, hca, hcb, cA, cB⟩ := fill_credit whole sums.owed (by omega)
    have low := Proofs.TradeCredit.credit_le whole sums.owed (by omega) (.inl rfl) hca
    have low' := Proofs.TradeCredit.credit_le whole sums.owed (by omega) (.inr rfl) hcb
    refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨m', a', b', ta, tb⟩, ca, cb, ?_, ?_, ?_, ⟨hca, cA⟩, ⟨hcb, cB⟩, low, low'⟩
    · simp only [Offer.run, TradeFill.fillTaker_eq, ite_true, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨_, ⟨_, whole, rfl⟩, rfl⟩
    · exact ⟨redA.mm, redA.im, eA, redA.money, redA.needs⟩
    · exact ⟨redB.mm, redB.im, eB, redB.money, redB.needs⟩

/-- **A trade over up to 8 markets is never refused** if every market allows its fill, both traders can pay for all
    fills together, and all money with the price differences and the fees fits in 64 bits. Unpaid gains count towards
    initial margins as far as their market can pay them before the trade. -/
theorem trade_works {youngTaker youngLp : Bool} {otherTaker otherLp : UInt64} {p q : Purse} {l : List Offer}
    (few : l.length ≤ 8) (allowed : ∀ f ∈ l, f.Allowed)
    (taker : CanPay p (l.map (·.deal.taker)) youngTaker otherTaker)
    (lp : CanPay q (l.map (·.deal.lp)) youngLp otherLp)
    (fits : allMoney p q (l.map (·.deal)) + (l.map (·.fees)).sum < 2 ^ 64)
    -- the credit of the other markets and the money of this call are together in the vault
    (roomT : otherTaker.toNat + held p q (l.map (·.deal)) < 2 ^ 64)
    (roomL : otherLp.toNat + held p q (l.map (·.deal)) < 2 ^ 64) :
    ∃ r, (whole youngTaker youngLp otherTaker otherLp p q l).eval = .ok r := by
  have eT : (l.map (·.deal)).map (·.taker) = l.map (·.deal.taker) := List.map_map
  have eL : (l.map (·.deal)).map (·.lp) = l.map (·.deal.lp) := List.map_map
  have eO : (l.map (·.deal)).map (·.offer) = l := by
    rw [List.map_map]
    exact List.map_id _
  have t1 := taker.parts.1
  have t2 := taker.losses
  have l1 := lp.parts.1
  have l2 := lp.losses
  have fits' := fits
  unfold allMoney at fits
  rw [eT, eL, List.map_map] at fits
  unfold sumOf at fits t1 t2 l1 l2
  rw [List.map_map] at t1 t2 l1 l2
  rw [List.map_map, List.map_map] at fits
  have each : ∀ d ∈ l.map (·.deal), d.Works := by
    intro d hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hd
    have a1 := Nat.le_trans (fits_one _ hf) t1
    have a2 := Nat.le_trans (fits_one _ hf) t2
    have a3 := Nat.le_trans (fits_one _ hf) l1
    have a4 := Nat.le_trans (fits_one _ hf) l2
    have a5 := fits_one ((fun d : Deal => d.offer.book.pool.crossMarginBuffer.toNat + d.offer.book.pool.cash.toNat) ∘
      fun f : Offer => f.deal) hf
    have a6 := fits_one ((fun w : Share => w.gets) ∘ fun f : Offer => f.deal.taker) hf
    have a7 := fits_one ((fun w : Share => w.gets) ∘ fun f : Offer => f.deal.lp) hf
    have a8 := fits_one (fun f : Offer => f.fees) hf
    have old : f.deal.taker.old = f.x ∧ f.deal.taker.loss = f.lossOf f.x ∧ f.deal.lp.old = f.y ∧
        f.deal.lp.loss = f.lossOf f.y := by
      obtain ⟨t, o, slot, m, buys, x, y⟩ := f
      cases buys
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨o1, o2, o3, o4⟩ := old
    dsimp only [Function.comp] at a1 a2 a3 a4 a5 a6 a7
    rw [o1] at a1 a2
    rw [o2] at a2
    rw [o3] at a3 a4
    rw [o4] at a4
    have a5 : f.book.pool.crossMarginBuffer.toNat + f.book.pool.cash.toNat ≤ _ := a5
    exact deal_works (allowed f hf) (by omega) (by omega)
  have money : allMoney p q (l.map (·.deal)) < 2 ^ 64 := by omega
  have count : (l.map (·.deal)).length ≤ 8 := by rwa [List.length_map]
  rw [← eT] at taker
  rw [← eL] at lp
  generalize l.map (·.deal) = ds at count each taker lp money roomT roomL eO
  subst eO
  exact batch_works count each taker lp money roomT roomL

end Percolator.Core.Proofs.TradeBatch
