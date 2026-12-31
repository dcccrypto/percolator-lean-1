import Percolator.Core.Proofs.TradeReduces
import Percolator.Core.Proofs.TradeManyWorks

/-!
# Reducing at the mark is never refused, in any number of markets

The calculation of a trade in which, in every market, both only close, at the mark price. It needs no margins, no young
prices and no uncut sides: only that both can pay what they have lost.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeReducing

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch
open Percolator.Core.Proofs.TradeReduces (InLimits asTrader fill_reduces)
open Percolator.Core.Proofs.TradeStep (gap priceDiff)

/-- One market's fill of such a call: at the mark, and both hold the quantity on the side that they give up. -/
structure Reducing (f : Offer) : Prop where
  limits : InLimits f.terms f.book
  some : 0 < f.order.qty
  atMark : f.order.price = 0
  sides : f.buyer.long = 0 ∧ f.seller.short = 0
  units : f.buyer.short ≤ f.book.short.units ∧ f.seller.long ≤ f.book.long.units
  holdA : f.order.qty.toNat ≤
    TradeSides.worth f.book.short.units.toNat f.book.short.contracts.toNat f.buyer.short.toNat
  holdB : f.order.qty.toNat ≤
    TradeSides.worth f.book.long.units.toNat f.book.long.contracts.toNat f.seller.long.toNat
  owed : f.x.unpaid.toNat + f.y.unpaid.toNat ≤ f.book.pool.owed.toNat
  legs : 2 ≤ f.book.openLegs.toNat

theorem diff_mark (t : Impl.TradeStep.Terms) (qty : UInt64) : priceDiff t qty t.mark = 0 := by
  unfold priceDiff gap
  simp
  rfl

/-- One such fill works, and neither trader needs anything for it beyond their loss. -/
theorem deal_works {f : Offer} (r : Reducing f)
    (money : f.book.pool.crossMarginBuffer.toNat + f.book.pool.cash.toNat + f.x.lock.toNat + (f.lossOf f.x -
        f.x.lock.toNat) +
      f.y.lock.toNat + (f.lossOf f.y - f.y.lock.toNat) < 2 ^ 64) :
    ∃ d : Deal, d.offer = f ∧ d.Works ∧
      ∀ w ∈ [(d.taker, f.x), (d.lp, f.y)], w.1.old = w.2 ∧ w.1.loss = f.lossOf w.2 ∧
        w.1.needs = false ∧ w.1.cost = 0 ∧ w.1.gets = 0 := by
  obtain ⟨t, o, slot, m, buys, x, y⟩ := f
  obtain ⟨limits, some, atMark, sides, units, holdA, holdB, owed, legs⟩ := r
  dsimp only [Offer.buyer, Offer.seller] at limits some atMark sides units holdA holdB owed legs money
  have price : pick o.price o.price t.mark = t.mark := by
    rw [Proofs.TradeFill.pick_eq, ite_eq_left atMark]
  have high : o.price.toNat ≤ 10 ^ 12 := by
    rw [atMark]
    exact Nat.zero_le _
  -- what the fill gives, with the buyer's position first
  have both (a b : Position) (la : a.long = 0 ∧ b.short = 0) (un : a.short ≤ m.short.units ∧ b.long ≤ m.long.units)
      (ha : o.qty.toNat ≤ TradeSides.worth m.short.units.toNat m.short.contracts.toNat a.short.toNat)
      (hb : o.qty.toNat ≤ TradeSides.worth m.long.units.toNat m.long.contracts.toNat b.long.toNat)
      (ow : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat)
      (mo : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + a.lock.toNat +
        (TradeWorks.lossOf m.short.k m.pool (asTrader a) - a.lock.toNat) + b.lock.toNat +
        (TradeWorks.lossOf m.long.k m.pool (asTrader b) - b.lock.toNat) < 2 ^ 64) :
      ∃ (m' : Book) (a' : Position) (ta : Tally) (b' : Position) (tb : Tally) (ca cb : UInt64),
        (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb)) ∧
        (Impl.Settle.credit t.toTerms m'.pool a'.unpaid).eval = .ok ca ∧
        (Impl.Settle.credit t.toTerms m'.pool b'.unpaid).eval = .ok cb ∧
        ca.toNat ≤ m'.pool.cash.toNat + m'.pool.crossMarginBuffer.toNat ∧
        cb.toNat ≤ m'.pool.cash.toNat + m'.pool.crossMarginBuffer.toNat ∧
        (a'.mm.toNat ≤ 2 ^ 57 ∧ a'.im.toNat ≤ 2 ^ 57 ∧ ta.gets = 0 ∧ ta.pays = 0 ∧ ta.needsInitial = false ∧
          a.lock.toNat + ta.debt.toNat ≤
            ta.freed.toNat + a'.lock.toNat + TradeWorks.lossOf m.short.k m.pool (asTrader a)) ∧
        (b'.mm.toNat ≤ 2 ^ 57 ∧ b'.im.toNat ≤ 2 ^ 57 ∧ tb.gets = 0 ∧ tb.pays = 0 ∧ tb.needsInitial = false ∧
          b.lock.toNat + tb.debt.toNat ≤
            tb.freed.toNat + b'.lock.toNat + TradeWorks.lossOf m.long.k m.pool (asTrader b)) := by
    obtain ⟨m', a', ta, b', tb, whole, redA, redB, room⟩ :=
      fill_reduces (slot := slot) limits some high la un ha hb ow legs mo
    rw [price, diff_mark] at redA redB
    rw [Int.neg_zero] at redB
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, book, -⟩ := (Proofs.TradeFill.fill_ok whole).parts
    have dA := redA.debt
    have dB := redB.debt
    have counted := CreditSafe.credit_after book (by dsimp only; omega)
    obtain ⟨ca, hca, -⟩ := counted a'.unpaid
    obtain ⟨cb, hcb, -⟩ := counted b'.unpaid
    have zero (v : UInt64) (h : v.toNat = 0) : v = 0 := UInt64.toNat_inj.mp h
    have need (w : Bool) : (w && decide ((0 : Int) < 0)) = false := Bool.and_false _
    have fA := redA.freed
    have fB := redB.freed
    have lowA := Proofs.TradeCredit.credit_le whole ow (by omega) (.inl rfl) hca
    have lowB := Proofs.TradeCredit.credit_le whole ow (by omega) (.inr rfl) hcb
    exact ⟨m', a', ta, b', tb, ca, cb, whole, hca, hcb, lowA, lowB,
      ⟨redA.mm.2, redA.im.2, zero _ redA.money.1, zero _ redA.money.2, redA.need.trans (need _), by omega⟩,
      ⟨redB.mm.2, redB.im.2, zero _ redB.money.1, zero _ redB.money.2, redB.need.trans (need _), by omega⟩⟩
  -- what is known of a trader before the fill
  let share (old : Position) (loss : Nat) (new : Position) : Share :=
    ⟨old, loss, new.mm.toNat, new.im.toNat, 0, 0, 0, false⟩
  have known (old new : Position) (loss : Nat) (n : Tally) (h : new.mm.toNat ≤ 2 ^ 57 ∧ new.im.toNat ≤ 2 ^ 57 ∧
      n.gets = 0 ∧ n.pays = 0 ∧ n.needsInitial = false ∧
      old.lock.toNat + n.debt.toNat ≤ n.freed.toNat + new.lock.toNat + loss) :
      AsKnown (share old loss new) new n ∧ ∀ c : UInt64, Counted (share old loss new) old new n c := by
    obtain ⟨mm, im, gets, pays, needs, stays⟩ := h
    refine ⟨⟨⟨Nat.le_refl _, mm⟩, ⟨Nat.le_refl _, im⟩, by rw [gets]; rfl, by rw [gets, pays]; rfl, needs⟩, fun c => ?_⟩
    change 0 + _ + _ ≤ _ + _ + loss + _
    omega
  have none (U C : Nat) : TradeSides.worth U C 0 = 0 := by
    unfold TradeSides.worth
    split <;> simp
  have q0 : 0 < o.qty.toNat := UInt64.lt_iff_toNat_lt.mp some
  cases buys
  · simp only [Offer.lossOf, Bool.false_eq_true, ite_false] at sides units holdA holdB money ⊢
    have has : x.long ≠ 0 := fun z => by
      rw [z, show (0 : UInt64).toNat = 0 from rfl, none] at holdB
      omega
    have ky : pick y.long m.long.k m.short.k = m.short.k := by
      rw [Proofs.TradeFill.pick_eq, ite_eq_left sides.1]
    have kx : pick x.long m.long.k m.short.k = m.long.k := by
      rw [Proofs.TradeFill.pick_eq, ite_eq_right has]
    rw [ky, kx] at money
    obtain ⟨m', a', ta, b', tb, ca, cb, whole, hca, hcb, lowA, lowB, redA, redB⟩ :=
      both y x sides units holdA holdB (by omega) (by omega)
    obtain ⟨kA, cA⟩ := known y a' _ ta redA
    obtain ⟨kB, cB⟩ := known x b' _ tb redB
    refine ⟨⟨⟨t, o, slot, m, false, x, y⟩, share x (TradeWorks.lossOf m.long.k m.pool (asTrader x)) b',
      share y (TradeWorks.lossOf m.short.k m.pool (asTrader y)) a'⟩, rfl, ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩,
      ⟨m', b', a', tb, ta⟩, cb, ca, ?_, kB, kA, ⟨hcb, cB cb⟩, ⟨hca, cA ca⟩,
        lowB, lowA⟩, ?_⟩
    · change _ = TradeWorks.lossOf (pick x.long m.long.k m.short.k) m.pool (asTrader x)
      rw [kx]
    · change _ = TradeWorks.lossOf (pick y.long m.long.k m.short.k) m.pool (asTrader y)
      rw [ky]
    · simp only [Offer.run, Proofs.TradeFill.fillTaker_eq, Bool.false_eq_true, ite_false, Scalar.eval_ok_bind,
        Scalar.eval_ok_pure]
      exact ⟨_, ⟨_, whole, rfl⟩, rfl⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨rfl, (congrArg (fun k => TradeWorks.lossOf k m.pool (asTrader x)) kx).symm, rfl, rfl, rfl⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨rfl, (congrArg (fun k => TradeWorks.lossOf k m.pool (asTrader y)) ky).symm, rfl, rfl, rfl⟩
      cases hw
  · simp only [Offer.lossOf, ite_true] at sides units holdA holdB money ⊢
    have has : y.long ≠ 0 := fun z => by
      rw [z, show (0 : UInt64).toNat = 0 from rfl, none] at holdB
      omega
    have kx : pick x.long m.long.k m.short.k = m.short.k := by
      rw [Proofs.TradeFill.pick_eq, ite_eq_left sides.1]
    have ky : pick y.long m.long.k m.short.k = m.long.k := by
      rw [Proofs.TradeFill.pick_eq, ite_eq_right has]
    rw [kx, ky] at money
    obtain ⟨m', a', ta, b', tb, ca, cb, whole, hca, hcb, lowA, lowB, redA, redB⟩ :=
      both x y sides units holdA holdB owed (by omega)
    obtain ⟨kA, cA⟩ := known x a' _ ta redA
    obtain ⟨kB, cB⟩ := known y b' _ tb redB
    refine ⟨⟨⟨t, o, slot, m, true, x, y⟩, share x (TradeWorks.lossOf m.short.k m.pool (asTrader x)) a',
      share y (TradeWorks.lossOf m.long.k m.pool (asTrader y)) b'⟩, rfl, ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩,
      ⟨m', a', b', ta, tb⟩, ca, cb, ?_, kA, kB, ⟨hca, cA ca⟩, ⟨hcb, cB cb⟩,
        lowA, lowB⟩, ?_⟩
    · change _ = TradeWorks.lossOf (pick x.long m.long.k m.short.k) m.pool (asTrader x)
      rw [kx]
    · change _ = TradeWorks.lossOf (pick y.long m.long.k m.short.k) m.pool (asTrader y)
      rw [ky]
    · simp only [Offer.run, Proofs.TradeFill.fillTaker_eq, ite_true, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨_, ⟨_, whole, rfl⟩, rfl⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨rfl, (congrArg (fun k => TradeWorks.lossOf k m.pool (asTrader x)) kx).symm, rfl, rfl, rfl⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨rfl, (congrArg (fun k => TradeWorks.lossOf k m.pool (asTrader y)) ky).symm, rfl, rfl, rfl⟩
      cases hw

/-- **A trade in up to 8 markets in which, in each, both only close at the mark, is never refused** if each of the two
    has the money for their losses, and all money fits in 64 bits. -/
theorem trade_works {youngTaker youngLp : Bool} {otherTaker otherLp : UInt64} {p q : Purse} {l : List Offer}
    (few : l.length ≤ 8) (each : ∀ f ∈ l, Reducing f)
    (partsP : (l.map (·.x.lock.toNat)).sum ≤ p.locked.toNat ∧ (l.map (·.x.mm.toNat)).sum ≤ p.allMm.toNat ∧
      (l.map (·.x.im.toNat)).sum ≤ p.allIm.toNat)
    (partsQ : (l.map (·.y.lock.toNat)).sum ≤ q.locked.toNat ∧ (l.map (·.y.mm.toNat)).sum ≤ q.allMm.toNat ∧
      (l.map (·.y.im.toNat)).sum ≤ q.allIm.toNat)
    (smallP : p.allMm.toNat ≤ 2 ^ 62 ∧ p.allIm.toNat ≤ 2 ^ 62)
    (smallQ : q.allMm.toNat ≤ 2 ^ 62 ∧ q.allIm.toNat ≤ 2 ^ 62)
    (startP : p.sum = ⟨0, 0, 0, 0, false⟩) (startQ : q.sum = ⟨0, 0, 0, 0, false⟩)
    -- the free money covers what the locks do not cover of each loss
    (lossesP : (l.map fun f => f.lossOf f.x - f.x.lock.toNat).sum ≤ p.free.toNat)
    (lossesQ : (l.map fun f => f.lossOf f.y - f.y.lock.toNat).sum ≤ q.free.toNat)
    -- the credit of the other markets and the money of this call are together in the vault
    (roomT : otherTaker.toNat + (l.map fun f => f.book.pool.cash.toNat + f.book.pool.crossMarginBuffer.toNat +
      f.book.fees.toNat).sum + p.free.toNat + p.locked.toNat + q.free.toNat + q.locked.toNat < 2 ^ 64)
    (roomL : otherLp.toNat + (l.map fun f => f.book.pool.cash.toNat + f.book.pool.crossMarginBuffer.toNat +
      f.book.fees.toNat).sum + p.free.toNat + p.locked.toNat + q.free.toNat + q.locked.toNat < 2 ^ 64) :
    ∃ r, (whole youngTaker youngLp otherTaker otherLp p q l).eval = .ok r := by
  -- one deal for each market, as far as its own money goes
  have money : (l.map fun f => f.book.pool.crossMarginBuffer.toNat + f.book.pool.cash.toNat).sum +
      p.free.toNat + p.locked.toNat + q.free.toNat + q.locked.toNat < 2 ^ 64 := by
    have := sum_below (l := l) (f := fun f => f.book.pool.crossMarginBuffer.toNat + f.book.pool.cash.toNat)
      (g := fun f => f.book.pool.cash.toNat + f.book.pool.crossMarginBuffer.toNat + f.book.fees.toNat) fun _ _ => by
          omega
    omega
  have one (f : Offer) (hf : f ∈ l) : ∃ d : Deal, d.offer = f ∧ d.Works ∧
      ∀ w ∈ [(d.taker, f.x), (d.lp, f.y)], w.1.old = w.2 ∧ w.1.loss = f.lossOf w.2 ∧
        w.1.needs = false ∧ w.1.cost = 0 ∧ w.1.gets = 0 := by
    refine deal_works (each f hf) ?_
    have a := fits_one (fun f : Offer => f.lossOf f.x - f.x.lock.toNat) hf
    have b := fits_one (fun f : Offer => f.lossOf f.y - f.y.lock.toNat) hf
    have c := fits_one (fun f : Offer => f.book.pool.crossMarginBuffer.toNat + f.book.pool.cash.toNat) hf
    have d := fits_one (fun f : Offer => f.x.lock.toNat) hf
    have e := fits_one (fun f : Offer => f.y.lock.toNat) hf
    have := partsP.1
    have := partsQ.1
    omega
  obtain ⟨ds, offers, all⟩ : ∃ ds : List Deal, ds.map (·.offer) = l ∧ ∀ d ∈ ds, d.Works ∧
      ∀ w ∈ [(d.taker, d.offer.x), (d.lp, d.offer.y)], w.1.old = w.2 ∧ w.1.loss = d.offer.lossOf w.2 ∧
        w.1.needs = false ∧ w.1.cost = 0 ∧ w.1.gets = 0 := by
    clear few partsP partsQ lossesP lossesQ money each roomT roomL
    induction l with
    | nil => exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons f l ih =>
      obtain ⟨d, h1, h2, h3⟩ := one f List.mem_cons_self
      obtain ⟨ds, k1, k2⟩ := ih fun g hg => one g (List.mem_cons_of_mem _ hg)
      refine ⟨d :: ds, by rw [List.map_cons, h1, k1], fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨h2, h1 ▸ h3⟩
      · exact k2 e he
  subst offers
  -- what both need: only their losses
  have pays (side : Deal → Share) (at_ : Offer → Position) (p : Purse) (young : Bool) (other : UInt64)
      (is : ∀ d ∈ ds, (side d).old = at_ d.offer ∧ (side d).loss = d.offer.lossOf (at_ d.offer) ∧
        (side d).needs = false ∧ (side d).cost = 0)
      (parts : ((ds.map (·.offer)).map fun f => (at_ f).lock.toNat).sum ≤ p.locked.toNat ∧
        ((ds.map (·.offer)).map fun f => (at_ f).mm.toNat).sum ≤ p.allMm.toNat ∧
        ((ds.map (·.offer)).map fun f => (at_ f).im.toNat).sum ≤ p.allIm.toNat)
      (small : p.allMm.toNat ≤ 2 ^ 62 ∧ p.allIm.toNat ≤ 2 ^ 62) (start : p.sum = ⟨0, 0, 0, 0, false⟩)
      (losses : ((ds.map (·.offer)).map fun f => f.lossOf (at_ f) - (at_ f).lock.toNat).sum ≤ p.free.toNat) :
      CanPay p (ds.map side) young other := by
    have sums (g : Share → Nat) (h : Offer → Nat) (same : ∀ d ∈ ds, g (side d) = h d.offer) :
        sumOf (ds.map side) g = ((ds.map (·.offer)).map h).sum := by
      unfold sumOf
      rw [List.map_map, List.map_map]
      exact congrArg List.sum (List.map_congr_left same)
    refine ⟨?_, small, start, ?_, fun asked => ?_⟩
    · rw [sums (·.old.lock.toNat) (fun f => (at_ f).lock.toNat) fun d m => by simp only [(is d m).1],
        sums (·.old.mm.toNat) (fun f => (at_ f).mm.toNat) fun d m => by simp only [(is d m).1],
        sums (·.old.im.toNat) (fun f => (at_ f).im.toNat) fun d m => by simp only [(is d m).1]]
      exact parts
    · rw [sums (fun w => w.loss - w.old.lock.toNat) (fun f => f.lossOf (at_ f) - (at_ f).lock.toNat)
        fun d m => by simp only [(is d m).1, (is d m).2.1]]
      exact losses
    · exfalso
      rcases asked with ⟨w, hw, yes⟩ | more
      · obtain ⟨d, m, rfl⟩ := List.mem_map.mp hw
        rw [(is d m).2.2.1] at yes
        cases yes
      · have zero : ((ds.map side).map (·.cost)).sum = 0 := by
          have (es : List Deal) (h : ∀ d ∈ es, (side d).cost = 0) : ((es.map side).map (·.cost)).sum = 0 := by
            induction es with
            | nil => rfl
            | cons e es ih =>
              rw [List.map_cons, List.map_cons, List.sum_cons, h e List.mem_cons_self,
                ih fun d m => h d (List.mem_cons_of_mem _ m)]
              rfl
          exact this ds fun d m => (is d m).2.2.2
        omega
  have noGets (side : Deal → Share) (h : ∀ d ∈ ds, (side d).gets = 0) : sumOf (ds.map side) (·.gets) = 0 := by
    unfold sumOf
    clear pays one few partsP partsQ lossesP lossesQ money each roomT roomL
    induction ds with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, h e List.mem_cons_self]
      exact (Nat.zero_add _).trans (ih (fun d m => all d (List.mem_cons_of_mem _ m))
        fun d m => h d (List.mem_cons_of_mem _ m))
  have rooms : held p q ds = ((ds.map (·.offer)).map fun f => f.book.pool.cash.toNat +
      f.book.pool.crossMarginBuffer.toNat +
      f.book.fees.toNat).sum + p.free.toNat + p.locked.toNat + q.free.toNat + q.locked.toNat := by
    unfold held
    rw [List.map_map]
    rfl
  refine batch_works (by simpa using few) (fun d m => (all d m).1) ?_ ?_ ?_ (by omega) (by omega)
  · refine pays (·.taker) (·.x) p _ _ (fun d m => ?_) partsP smallP startP lossesP
    have := (all d m).2 (d.taker, d.offer.x) List.mem_cons_self
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  · refine pays (·.lp) (·.y) q _ _ (fun d m => ?_) partsQ smallQ startQ lossesQ
    have := (all d m).2 (d.lp, d.offer.y) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  · unfold allMoney
    rw [noGets (·.taker) fun d m => ((all d m).2 (d.taker, d.offer.x) List.mem_cons_self).2.2.2.2,
      noGets (·.lp) fun d m => ((all d m).2 (d.lp, d.offer.y) (List.mem_cons_of_mem _ List.mem_cons_self)).2.2.2.2]
    have e : (ds.map fun d => d.offer.book.pool.crossMarginBuffer.toNat + d.offer.book.pool.cash.toNat) =
        (ds.map (·.offer)).map fun f => f.book.pool.crossMarginBuffer.toNat + f.book.pool.cash.toNat := by
      rw [List.map_map]
      rfl
    rw [e]
    omega

end Percolator.Core.Proofs.TradeReducing
