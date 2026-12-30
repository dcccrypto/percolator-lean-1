import Percolator.Core.Impl.TradeFill
import Percolator.Core.Proofs.TradeBook
import Percolator.Core.Proofs.TradeMoney
import Percolator.Core.Proofs.TradeSides

/-! # What a whole fill does, proved for every fill that is accepted

This joins the parts, and it is the arithmetic of the trade sentences 6, 7, 9, 10 and 11, for one market. What all
fills of a trade mean for a trader's money is in `TradePurse`. -/
namespace Percolator.Core.Impl.TradeFill
open LeanSVM.Verify.Query Percolator
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.Settle (plus)

/-- One fill and then both checks, without accounts. No program runs it: it is the one-market case that the theorems
about "who can trade" are stated on. `otherA` and `otherB` are the credit of the two in all other markets. -/
def single (t : Terms) (youngA youngB : Bool) (otherA otherB : UInt64) (o : Order) (slot : UInt64) (m : Book)
    (a b : Position) (p q : Purse) :
    Scalar (Book × (Position × Purse) × (Position × Purse)) := do
  let (m, (x, n), (y, k)) ← fill t o slot m a b
  let p ← p.add a x n
  let q ← q.add b y k
  let p ← p.settled
  let q ← q.settled
  let (p, x) := topUp p x
  let (q, y) := topUp q y
  let creditA ← Settle.credit t.toTerms m.pool x.unpaid
  let creditB ← Settle.credit t.toTerms m.pool y.unpaid
  p.check youngA (plus otherA creditA)
  q.check youngB (plus otherB creditB)
  return (m, (x, p), (y, q))

end Percolator.Core.Impl.TradeFill

namespace Percolator.Core.Proofs.TradeFill

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle (Side Pool excess)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.Settle (plus)
open Percolator.Core.Impl.TradeMoney (split Split.charged Split.takenOff pay)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Impl.TradeBook (bookBoth)
open Percolator.Core.Proofs.Settle (sub_toNat add_toNat least_toNat greatest_toNat excess_toNat marginNat setMargins_ok)
open Percolator.Core.Proofs.TradeMoney (split_ok takenOff_ok pay_ok Paid)

theorem pick_eq (b x y : UInt64) : pick b x y = if b = 0 then y else x := by
  unfold pick
  by_cases h : b = 0 <;> simp [h]

theorem worth_ok {s : Side} {units held : UInt64} (h : (worth s units).eval = .ok held) :
    held.toNat = TradeSides.worth s.units.toNat s.contracts.toNat units.toNat := by
  unfold worth at h
  rw [Scalar.eval_ite] at h
  unfold TradeSides.worth
  by_cases c : s.units ≤ s.contracts
  · rw [decide_eq_true c] at h
    rw [ite_eq_left (UInt64.le_iff_toNat_le.mp c), Except.ok.inj h]
  · rw [decide_eq_false c] at h
    rw [ite_eq_right (mt UInt64.le_iff_toNat_le.mpr c)]
    exact (mulDivFloor_exact h).2.2.1

/-- The side on which a trader with `long` or `short` units stands. -/
def sideOf (b : Book) (long short : UInt64) : Side :=
  ⟨pick long b.long.k (pick short b.short.k 0), pick long b.long.contracts b.short.contracts,
    pick long b.long.units b.short.units⟩

/-- A position after the fill. `lock` was locked before, `money` is what the booking left of it, with a gain that the
    market paid. -/
structure Placed (t : Terms) (b : Book) (lock money unpaid long short : UInt64) (x : Position) (freed : UInt64) :
    Prop where
  units : x.long = long ∧ x.short = short
  entryK : x.entryK = (sideOf b long short).k
  unpaid : x.unpaid = unpaid
  mm : x.mm.toNat = marginNat t.toTerms (sideOf b long short) (long + short) t.mmBps
  im : x.im.toNat = marginNat t.toTerms (sideOf b long short) (long + short) t.imBps
  /-- As much of the lock stays as the margin needs (9). -/
  lock : x.lock.toNat = min (min lock.toNat money.toNat) x.mm.toNat
  /-- All money that is not locked here is free. -/
  freed : freed.toNat + x.lock.toNat = money.toNat

theorem place_ok {t : Terms} {b : Book} {lock money unpaid long short : UInt64} {x : Position} {freed : UInt64}
    (h : (place t b lock money unpaid long short).eval = .ok (x, freed)) :
    Placed t b lock money unpaid long short x freed := by
  simp only [place, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨y, h1, rfl, rfl⟩ := h
  obtain ⟨-, mm, im⟩ := setMargins_ok h1
  have l1 := least_toNat lock money
  have l2 := least_toNat (Impl.Settle.least lock money) y.mm
  have s := sub_toNat (a := money) (b := Impl.Settle.least (Impl.Settle.least lock money) y.mm) (by omega)
  exact ⟨⟨rfl, rfl⟩, rfl, rfl, mm, im, by dsimp only; omega, by dsimp only; omega⟩

/-- If not both only close, somebody opens or takes over. -/
theorem somebody_adds {qty short long : UInt64} (h : (split qty short long).closes ≠ qty) :
    (split qty short long).charged true ≠ 0 ∨ (split qty short long).charged false ≠ 0 := by
  obtain ⟨-, -, whole⟩ := split_ok qty short long
  have := qty.toNat_lt
  generalize split qty short long = s at *
  refine Classical.byContradiction fun no => h ?_
  simp only [ne_eq, not_or, Classical.not_not] at no
  obtain ⟨h1, h2⟩ := no
  have none_ (h : s.opens + s.over = 0) (h' : s.opens = 0) : s.closes = qty := by
    have h := congrArg UInt64.toNat h
    have h' := congrArg UInt64.toNat h'
    rw [add_toNat (by omega)] at h
    have z : (0 : UInt64).toNat = 0 := rfl
    exact UInt64.toNat_inj.mp (by omega)
  unfold Split.charged at h1 h2
  cases e : s.buyerTakes <;> simp only [e, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false,
    UInt64.add_zero] at h1 h2
  · exact none_ h2 h1
  · exact none_ h1 h2

/-- The price is outside the band around the mark, which is `im - mm` of it wide on each side. -/
def Far (t : Terms) (price : UInt64) : Prop :=
  t.mark.toNat * (t.imBps - t.mmBps).toNat / BPS_DEN.toNat <
    (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat)

instance (t : Terms) (price : UInt64) : Decidable (Far t price) := by unfold Far; infer_instance

/-- The proofs speak of a price that is far from the mark, the program of one that is near. -/
theorem near_eq (a b gap : UInt64) : decide (a + b ≤ gap) = !decide (gap < a + b) := by
  rw [← decide_not]
  exact decide_eq_decide.mpr UInt64.not_lt.symm

theorem dear_eq (far : Bool) (pays gets : UInt64) :
    (!(!far || decide (pays ≤ gets))) = (far && decide (gets < pays)) := by
  rw [Bool.not_or, Bool.not_not, ← decide_not]
  exact congrArg _ (decide_eq_decide.mpr UInt64.not_le)

/-- The fill writes the premium, its slot and what is owed: it opens or hands over contracts, and there is a fee. -/
def Moves (t : Terms) (s : Impl.TradeMoney.Split) : Prop := s.over + s.opens ≠ 0 ∧ t.feeBps ≠ 0

instance (t : Terms) (s : Impl.TradeMoney.Split) : Decidable (Moves t s) := by unfold Moves; infer_instance

/-- The premium as it is at `slot`, which is what the fill starts from. -/
def faded (t : Terms) (slot : UInt64) (m : Book) : UInt64 :=
  Impl.Funding.premiumAt t.premSpeed m.premium m.premiumSlot slot

/-- The same after the contracts that the fill opens took their share of it away. -/
def start (t : Terms) (slot : UInt64) (m : Book) (opens contracts : UInt64) : UInt64 :=
  Impl.Funding.thinned (faded t slot m) opens contracts

/-- What the old premium added up to until `slot`; nothing in a market where nobody held a unit. -/
def owedNow (t : Terms) (slot : UInt64) (m : Book) : UInt64 :=
  if m.long.units = 0 ∧ m.short.units = 0 then PREM_ZERO
  else Impl.Funding.owedAt t.premSpeed m.premium m.premiumSlot m.fundingOwed t.lastSlot slot

/-- The three words that a fill writes of the premium. -/
structure Premium (t : Terms) (s : Impl.TradeMoney.Split) (slot : UInt64) (m m' : Book)
    (z : Impl.TradeMoney.Money) : Prop where
  premium : m'.premium = if Moves t s then z.premium else m.premium
  since : m'.premiumSlot = if Moves t s then slot else m.premiumSlot
  owed : m'.fundingOwed = if Moves t s then owedNow t slot m else m.fundingOwed

/-- Everything that an accepted fill did, part by part. -/
structure Filled (t : Terms) (o : Order) (slot : UInt64) (m m' : Book) (a b a' b' : Position) (ta tb : Tally) :
    Prop where
  /-- In contracts: what the buyer was short and the seller long. -/
  parts : ∃ heldShort heldLong : UInt64, ∃ x y z, ∃ sold bought covered shorted : UInt64,
    let price := pick o.price o.price t.mark
    let s := split o.qty heldShort heldLong
    heldShort.toNat = TradeSides.worth m.short.units.toNat m.short.contracts.toNat a.short.toNat ∧
    heldLong.toNat = TradeSides.worth m.long.units.toNat m.long.contracts.toNat b.long.toNat ∧
    -- 7
    0 < o.qty ∧
    -- 6: unless both only close, the price is near the mark
    (s.closes = o.qty ∨ ¬ Far t price) ∧
    -- 11: opening needs an active market. Unless both only close, somebody adds contracts (and `check` asks him)
    (s.opens = 0 ∨ t.active = true) ∧ (s.closes = o.qty ∨ ta.needsInitial = true ∨ tb.needsInitial = true) ∧
    -- the parts, each with its own theorem
    (bookBoth t.toTerms (pick a.long m.long.k m.short.k) (pick b.long m.long.k m.short.k) m.pool
      ⟨a.lock, a.long + a.short, a.entryK, a.unpaid, 0, 0⟩
      ⟨b.lock, b.long + b.short, b.entryK, b.unpaid, 0, 0⟩).eval = .ok (m'.pool, x, y, ta.debt, tb.debt) ∧
    (move m.long b.long heldLong (s.takenOff false) (s.charged true)).eval = .ok (m'.long, sold, bought) ∧
    (move m.short a.short heldShort (s.takenOff true) (s.charged false)).eval = .ok (m'.short, covered, shorted) ∧
    Paid t s o.qty price (Impl.Settle.greatest m'.long.contracts m'.short.contracts) m.fees
      (start t slot m s.opens (Impl.Settle.greatest m'.long.contracts m'.short.contracts)) z ∧
    m'.fees = z.fees ∧ Premium t s slot m m' z ∧
    -- 10: the limits hold if somebody opened
    (s.opens = 0 ∨ (m'.long.contracts ≤ t.maxContracts ∧ m'.short.contracts ≤ t.maxContracts ∧
      m'.long.contracts ≤ MAX_OI ∧ m'.short.contracts ≤ MAX_OI ∧
      Settle.ceilDiv (max m'.long.contracts.toNat m'.short.contracts.toNat * t.mark.toNat) POS_SCALE.toNat ≤
        MAX_MKT_NOTIONAL.toNat)) ∧
    -- both positions, and what goes into the tallies
    Placed t m' a.lock x.cash x.unpaid (a.long + bought) (a.short - covered) a' ta.freed ∧
    Placed t m' b.lock y.cash y.unpaid (b.long - sold) (b.short + shorted) b' tb.freed ∧
    ta.gets = z.buyerGets ∧ ta.pays = z.buyerPays ∧
    ta.needsInitial = (s.charged true != 0 || (decide (Far t price) && decide (z.buyerGets < z.buyerPays))) ∧
    tb.gets = z.sellerGets ∧ tb.pays = z.sellerPays ∧
    tb.needsInitial = (s.charged false != 0 || (decide (Far t price) && decide (z.sellerGets < z.sellerPays)))

/-- The word that says whether the fill writes the premium. -/
theorem change_iff (t : Terms) (s : Impl.TradeMoney.Split) :
    (if s.over + s.opens != 0 && t.feeBps != 0 then (1 : UInt64) else 0) = 0 ↔ ¬ Moves t s := by
  unfold Moves
  by_cases a : s.over + s.opens = 0 <;> by_cases b : t.feeBps = 0 <;> simp [a, b]

theorem premium_ok (t : Terms) (s : Impl.TradeMoney.Split) (slot : UInt64) (m : Book) (new : UInt64) :
    pick (if s.over + s.opens != 0 && t.feeBps != 0 then 1 else 0) new m.premium =
      (if Moves t s then new else m.premium) ∧
    pick (if s.over + s.opens != 0 && t.feeBps != 0 then 1 else 0) slot m.premiumSlot =
      (if Moves t s then slot else m.premiumSlot) ∧
    pick (if s.over + s.opens != 0 && t.feeBps != 0 then 1 else 0)
      (pick (m.long.units ||| m.short.units)
        (Impl.Funding.owedAt t.premSpeed m.premium m.premiumSlot m.fundingOwed t.lastSlot slot) PREM_ZERO)
      m.fundingOwed = (if Moves t s then owedNow t slot m else m.fundingOwed) := by
  have owed : pick (m.long.units ||| m.short.units)
      (Impl.Funding.owedAt t.premSpeed m.premium m.premiumSlot m.fundingOwed t.lastSlot slot) PREM_ZERO =
      owedNow t slot m := by
    rw [pick_eq]
    unfold owedNow
    exact ite_congr (propext UInt64.or_eq_zero_iff) (fun _ => rfl) (fun _ => rfl)
  rw [owed]
  simp only [pick_eq, change_iff, ite_not]
  exact ⟨trivial, trivial, trivial⟩

theorem fill_ok {t : Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position} {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) : Filled t o slot m m' a b a' b' ta tb := by
  simp only [fill, near_eq, dear_eq, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨heldShort, h1, heldLong, h2, _, h3, maxGap, h4, _, h5, _, h6, ⟨pool, x, y, debtA, debtB⟩, h10,
    ⟨long, sold, bought⟩, h11, ⟨short, covered, shorted⟩, h12, value, h13, _, h14, z, h15, fewer, h16, openLegs, h17,
    ⟨a1, fa⟩, h18, ⟨b1, fb⟩, h19, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3 h5 h6 h14
  have whole := (split_ok o.qty heldShort heldLong).2.2
  have far : decide (maxGap < Impl.Settle.excess (pick o.price o.price t.mark) t.mark +
      Impl.Settle.excess t.mark (pick o.price o.price t.mark)) = decide (Far t (pick o.price o.price t.mark)) := by
    refine decide_eq_decide.mpr ?_
    rw [UInt64.lt_iff_toNat_lt, TradeStep.gap_eq, (bpsFloor_exact h4).2.1]
    rfl
  rw [far] at h5
  refine ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, worth_ok h1, worth_ok h2, h3,
    ?_, h6, ?_, h10, h11, h12, pay_ok whole h15, rfl, ?_, ?_, place_ok h18, place_ok h19, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · exact h5.imp_right fun near => of_decide_eq_false (by simpa using near)
  · refine Classical.byCases .inl fun open_ => .inr ?_
    refine (somebody_adds open_).imp (fun h => ?_) (fun h => ?_) <;> simp [h]
  · have words := premium_ok t (split o.qty heldShort heldLong) slot m z.premium
    exact ⟨words.1, words.2.1, words.2.2⟩
  · refine h14.imp_right fun ⟨⟨l1, l2⟩, l3⟩ => ?_
    have e := (mulDivCeil_exact h13).2.2.1
    rw [greatest_toNat] at e
    rw [UInt64.le_iff_toNat_le, greatest_toNat] at l1 l2
    rw [UInt64.le_iff_toNat_le, e] at l3
    simp only [UInt64.le_iff_toNat_le, Proofs.Settle.ceilDiv_eq]
    exact ⟨by omega, by omega, by omega, by omega, l3⟩
  · dsimp only
    rw [far]
  · dsimp only
    rw [far]

/-- `fillTaker` chooses number by number, which is the choice between the two traders. -/
theorem fillTaker_eq (buys : Bool) (t : Terms) (o : Order) (slot : UInt64) (m : Book) (x y : Position) :
    fillTaker buys t o slot m x y = (do
      let (m, a, b) ← fill t o slot m (if buys then x else y) (if buys then y else x)
      return (m, if buys then a else b, if buys then b else a)) := by
  have first (a b : Tally) : pickTally 1 a b = a := by simp [pickTally, pick]
  have second (a b : Tally) : pickTally 0 a b = b := by simp [pickTally, pick]
  cases buys
  · change (fill t o slot m y x >>= fun r => _) = (fill t o slot m y x >>= fun r => _)
    refine congrArg _ (funext fun ⟨m, ⟨a, n⟩, ⟨b, k⟩⟩ => ?_)
    change Pure.pure (m, (b, pickTally 0 n k), (a, pickTally 0 k n)) = _
    rw [second, second]
    rfl
  · change (fill t o slot m x y >>= fun r => _) = (fill t o slot m x y >>= fun r => _)
    refine congrArg _ (funext fun ⟨m, ⟨a, n⟩, ⟨b, k⟩⟩ => ?_)
    change Pure.pure (m, (a, pickTally 1 n k), (b, pickTally 1 k n)) = _
    rw [first, first]
    rfl

end Percolator.Core.Proofs.TradeFill
