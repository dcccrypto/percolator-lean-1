import Percolator.Core.Impl.TradeMoney
import Percolator.Core.Proofs.TradeStep
import Percolator.Core.Proofs.TradeRounding

/-! # What one fill costs, proved for every fill that is accepted

This is the arithmetic of the trade sentences 3, 4, 5 and 13b. -/
namespace Percolator.Core.Proofs.TradeMoney

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeMoney
open Percolator.Core.Impl.TradeStep (Terms movePremium)
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeStep

/-- The three parts, in plain numbers. -/
theorem split_ok (qty short long : UInt64) : let s := split qty short long
    s.closes.toNat = min qty.toNat (min short.toNat long.toNat) ∧
    s.over.toNat = min (qty.toNat - s.closes.toNat) (max short.toNat long.toNat - s.closes.toNat) ∧
    s.closes.toNat + s.over.toNat + s.opens.toNat = qty.toNat := by
  dsimp only [split]
  have c : (Impl.Settle.least qty (Impl.Settle.least short long)).toNat =
      min qty.toNat (min short.toNat long.toNat) := by
    rw [least_toNat, least_toNat]
  generalize Impl.Settle.least qty (Impl.Settle.least short long) = closes at *
  have q := sub_toNat (a := qty) (b := closes) (by omega)
  have g := greatest_toNat short long
  have m := sub_toNat (a := Impl.Settle.greatest short long) (b := closes) (by omega)
  have o := least_toNat (qty - closes) (Impl.Settle.greatest short long - closes)
  rw [q, m, g] at o
  generalize Impl.Settle.least (qty - closes) (Impl.Settle.greatest short long - closes) = over at *
  have r := sub_toNat (a := qty - closes) (b := over) (by omega)
  exact ⟨c, o, by omega⟩

theorem charged_le {s : Split} {qty : UInt64} (whole : s.closes.toNat + s.over.toNat + s.opens.toNat = qty.toNat)
    (buyer : Bool) : (s.charged buyer).toNat ≤ qty.toNat := by
  have := qty.toNat_lt
  unfold Split.charged
  split
  · rw [add_toNat (by omega)]
    omega
  · rw [show s.opens + 0 = s.opens from UInt64.add_zero _]
    omega

/-- **Who does not only close pays on someone.** If the two cannot just close the whole quantity, one of them opens or
takes over contracts. So that one needs initial margin, and with it a young price in every active market of theirs: Op 11
and Op 23 need no price age check of their own. -/
theorem charged_of_not_closing {qty short long : UInt64} (more : (split qty short long).closes < qty) :
    (split qty short long).charged (split qty short long).buyerTakes ≠ 0 := by
  have whole := (split_ok qty short long).2.2
  have := qty.toNat_lt
  intro zero
  have z := congrArg UInt64.toNat zero
  unfold Split.charged at z
  rw [ite_eq_left rfl, add_toNat (by omega)] at z
  rw [UInt64.lt_iff_toNat_lt] at more
  change _ = 0 at z
  omega

/-- What each trader takes off and adds. The buyer takes off shorts and adds longs, the seller the other way round. -/
theorem takenOff_ok (qty short long : UInt64) : let s := split qty short long
    ∀ buyer, let held := if buyer then short else long
      (s.takenOff buyer).toNat + (s.charged buyer).toNat = qty.toNat ∧ s.takenOff buyer ≤ held ∧
      -- who adds has closed everything first, so nobody is on both sides
      (s.charged buyer ≠ 0 → s.takenOff buyer = held) ∧
      -- each side changes by what was opened minus what both closed (10)
      (s.charged buyer).toNat + s.closes.toNat = (s.takenOff (!buyer)).toNat + s.opens.toNat := by
  obtain ⟨c, o, whole⟩ := split_ok qty short long
  have takes : (split qty short long).buyerTakes = decide ((split qty short long).closes < long) := rfl
  dsimp only at c o whole ⊢
  generalize split qty short long = s at *
  have q := qty.toNat_lt
  have both (b : Bool) : (s.takenOff b).toNat = s.closes.toNat + (if b = s.buyerTakes then 0 else s.over.toNat) ∧
      (s.charged b).toNat = s.opens.toNat + (if b = s.buyerTakes then s.over.toNat else 0) := by
    unfold Split.takenOff Split.charged
    constructor
    · rw [add_toNat (by split <;> simp <;> omega)]
      split <;> rfl
    · rw [add_toNat (by split <;> simp <;> omega)]
      split <;> rfl
  intro buyer
  obtain ⟨t1, t2⟩ := both buyer
  obtain ⟨n1, -⟩ := both (!buyer)
  rw [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, Ne, ← UInt64.toNat_inj, t1, t2, n1]
  by_cases l : s.closes < long
  · rw [decide_eq_true l] at takes
    rw [UInt64.lt_iff_toNat_lt] at l
    cases buyer <;> simp [takes] <;> omega
  · rw [decide_eq_false l] at takes
    rw [UInt64.lt_iff_toNat_lt] at l
    cases buyer <;> simp [takes] <;> omega

/-- What an accepted fill did. `m` is before and `m'` after. -/
structure Paid (t : Terms) (s : Split) (qty price contracts fees premium : UInt64) (m : Money) : Prop where
  /-- Each trader pays the price difference and his fee, nothing else (3). -/
  buyer : (m.buyerPays.toNat : Int) - m.buyerGets.toNat = priceDiff t qty price + feeOf t (s.charged true)
  seller : (m.sellerPays.toNat : Int) - m.sellerGets.toNat = -priceDiff t qty price + feeOf t (s.charged false)
  /-- The fees go to the market (4). -/
  fees : m.fees.toNat = fees.toNat + feeOf t (s.charged true) + feeOf t (s.charged false)
  /-- However the fill is split, nobody pays more than one fee on the whole quantity (5). -/
  oneFee : ∀ buyer, feeOf t (s.charged buyer) ≤ feeOf t qty
  /-- If both only close, the premium average stays (13b). -/
  onlyClose : s.over.toNat + s.opens.toNat = 0 → m.premium = premium
  /-- Otherwise it moves once (13b): towards the fill's own premium, by a quarter of the way at most. -/
  moves : t.premTop.toNat ≤ 1000000000000 → price.toNat ≤ 10 ^ 12 → t.mark.toNat ≤ 10 ^ 12 →
    s.over.toNat + s.opens.toNat ≤ 10 ^ 13 →
    PREM_ZERO.toNat ≤ premium.toNat + PREM_FULL.toNat ∧ premium.toNat ≤ PREM_ZERO.toNat + PREM_FULL.toNat →
    s.over.toNat + s.opens.toNat ≠ 0 → Pulled t s.opens (s.over + s.opens) contracts price premium m.premium

theorem pay_ok {t : Terms} {s : Split} {qty price contracts fees premium : UInt64} {m : Money}
    (whole : s.closes.toNat + s.over.toNat + s.opens.toNat = qty.toNat)
    (h : (pay t s qty price contracts fees premium).eval = .ok m) : Paid t s qty price contracts fees premium m := by
  simp only [pay, Scalar.eval_ok_bind] at h
  obtain ⟨diff, h1, bFee, h2, sFee, h3, b1, h4, s1, h7, both, h10, fees', h11, h⟩ := h
  simp only [Scalar.eval_ok_pure] at h
  subst h
  have e1 := (mulDivCeil_exact h1).2.2.1
  rw [gap_eq] at e1
  have eD : diff.toNat = gap t qty price := by rw [e1, gap, Proofs.Settle.ceilDiv_eq]
  have e2 : bFee.toNat = feeOf t (s.charged true) := shareOfValue_ok h2
  have e3 : sFee.toNat = feeOf t (s.charged false) := shareOfValue_ok h3
  have e4 := (checkedAdd_exact h4).2.2
  have e7 := (checkedAdd_exact h7).2.2
  have e10 := (checkedAdd_exact h10).2.2
  have e11 := (checkedAdd_exact h11).2.2
  obtain ⟨-, hDir⟩ := direction diff (t.mark ≤ price)
  have hPrice : (if t.mark ≤ price then (diff.toNat : Int) else -diff.toNat) = priceDiff t qty price := by
    rw [eD, priceDiff]
  rw [hPrice] at hDir
  have := qty.toNat_lt
  have sum := add_toNat (a := s.over) (b := s.opens) (by omega)
  refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun buyer => ?_, fun none => ?_, ?_⟩
  · exact TradeRounding.fee_mono (Nat.mul_le_mul_right _ (charged_le whole buyer))
  · have z : s.over + s.opens = 0 := UInt64.toNat_inj.mp (by rw [sum]; exact none)
    simp only [z, ite_true]
  · intro a1 a2 a3 a4 a5 some
    have z : ¬ s.over + s.opens = 0 := fun z => some (by rw [← sum, z]; rfl)
    simp only [z, ite_false]
    exact movePremium_ok a1 a2 a3 (by omega) (by rw [sum]; exact a4) a5

/-- Sentence 4: what the two traders pay is what they get and the fees of the market. So whoever pays also pays the
    rounding: the price difference is rounded up for the one who gets it, and each fee is rounded up for the market. -/
theorem nothing_made {t : Terms} {s : Split} {qty price contracts fees premium : UInt64} {m : Money}
    (p : Paid t s qty price contracts fees premium m) :
    m.buyerPays.toNat + m.sellerPays.toNat + fees.toNat = m.buyerGets.toNat + m.sellerGets.toNat + m.fees.toNat := by
  have := p.buyer
  have := p.seller
  have := p.fees
  omega

/-- Sentence 5: a trader loses at most the price difference and one fee, both on the whole quantity. -/
theorem never_more {t : Terms} {s : Split} {qty price contracts fees premium : UInt64} {m : Money}
    (p : Paid t s qty price contracts fees premium m) :
    (m.buyerPays.toNat : Int) - m.buyerGets.toNat ≤ priceDiff t qty price + feeOf t qty ∧
    (m.sellerPays.toNat : Int) - m.sellerGets.toNat ≤ -priceDiff t qty price + feeOf t qty := by
  have := p.buyer
  have := p.seller
  have := p.oneFee true
  have := p.oneFee false
  omega

end Percolator.Core.Proofs.TradeMoney
