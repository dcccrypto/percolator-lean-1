import Percolator.Core.Proofs.TradeFill

/-! # When the parts of a fill succeed

Every part refuses on overflow. Here are the conditions under which none does. They follow from `Sane` and
    `VaultCovers`. -/
namespace Percolator.Core.Proofs.TradeWorks

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Proofs.Settle
open Percolator.Core.Impl (TradeBook.book)
open Percolator.Core.Impl.TradeBook (payBoth bookBoth)
open Percolator.Core.Proofs.TradeBook (backing backing_toNat payGains_iff)
open Percolator.Core.Impl.TradeSides (move)

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem add_works {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) (err : UInt64) :
    (checkedAdd a b err).eval = .ok (a + b) := (checkedAdd_eval_ok_iff ..).mpr ⟨h, rfl, add_toNat h⟩

theorem sub_works {a b : UInt64} (h : b.toNat ≤ a.toNat) (err : UInt64) :
    (checkedSub a b err).eval = .ok (a - b) := (checkedSub_eval_ok_iff ..).mpr ⟨h, rfl, sub_toNat h⟩

theorem floor_works {a b d : UInt64} (hd : 0 < d.toNat) (h : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ q, (mulDivFloor a b d).eval = .ok q :=
  ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨hd, h, rfl, ofNat_toNat h⟩⟩

theorem ceil_works {a b d : UInt64} (hd : 0 < d.toNat) (h : ceilDiv (a.toNat * b.toNat) d.toNat < 2 ^ 64) :
    ∃ q, (mulDivCeil a b d).eval = .ok q := by
  rw [Proofs.Settle.ceilDiv_eq] at h
  exact ⟨_, (mulDivCeil_eval_ok_iff ..).mpr ⟨hd, h, rfl, ofNat_toNat h⟩⟩

theorem shareDown_works (a b : UInt64) {d : UInt64} (hd : 0 < d.toNat) : ∃ q, (shareDown a b d).eval = .ok q := by
  rw [shareDown, Scalar.eval_ite]
  split
  · exact ⟨_, rfl⟩
  · rename_i hc
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, mulHi64_toNat, Nat.not_le] at hc
    refine floor_works hd ?_
    rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm (2 ^ 64)]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mp hc

theorem shareUp_works (a b : UInt64) {d : UInt64} (hd : 0 < d.toNat) : ∃ q, (shareUp a b d).eval = .ok q := by
  obtain ⟨q, h⟩ := shareDown_works a b hd
  simp only [shareUp, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, q, h, rfl⟩

/-- What booking takes from a trader: the loss that his unpaid gains do not cover. -/
def lossOf (k : UInt64) (p : Pool) (x : Trader) : Nat := (-((x.unpaid.toNat : Int) + booked k p x)).toNat

/-- It does not depend on the cash, nor on what the market owes. -/
theorem loss_any (k : UInt64) (p p' : Pool) (x : Trader) (cash : UInt64) :
    lossOf k p x = lossOf k p' { x with cash } := by
  have := p.owed.toNat_lt
  have := p'.owed.toNat_lt
  have := x.unpaid.toNat_lt
  unfold lossOf booked accrued
  dsimp only
  omega

/-- Settling always works. -/
theorem settle_works {k : UInt64} {p : Pool} {x : Trader} (owed : x.unpaid.toNat ≤ p.owed.toNat)
    (money : p.crossMarginBuffer.toNat + p.cash.toNat + x.cash.toNat < 2 ^ 64) :
    ∃ p' x' debt, (settle k p x).eval = .ok (p', x', debt) := by
  have hd : 0 < (POS_SCALE * K_SCALE).toNat := by decide
  obtain ⟨won, h1⟩ := shareDown_works x.units (excess k x.entryK) hd
  obtain ⟨lost, h2⟩ := shareUp_works x.units (excess x.entryK k) hd
  simp only [settle, collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
  have b1 := p.owed.toNat_lt
  have g1 := greatest_toNat p.owed x.unpaid
  have r1 := sub_toNat (a := most) (b := greatest p.owed x.unpaid) (by
    rw [most_toNat]
    have := (greatest p.owed x.unpaid).toNat_lt
    omega)
  rw [most_toNat] at r1
  have w1 := least_toNat won (most - greatest p.owed x.unpaid)
  generalize hg : least won (most - greatest p.owed x.unpaid) = got at *
  have a1 := add_toNat (a := x.unpaid) (b := got) (by omega)
  have a2 := add_toNat (a := p.owed) (b := got) (by omega)
  have m1 := least_toNat lost (x.unpaid + got)
  have m2 := least_toNat (lost - least lost (x.unpaid + got)) x.cash
  have m3 := least_toNat (least (lost - least lost (x.unpaid + got)) x.cash) p.lent
  have s6 := sub_toNat (a := least (lost - least lost (x.unpaid + got)) x.cash)
    (b := least (least (lost - least lost (x.unpaid + got)) x.cash) p.lent) (by omega)
  have e3 := sub_works (a := p.owed + got) (b := least lost (x.unpaid + got)) (by omega)
  have e4 := add_works (a := p.crossMarginBuffer)
    (b := least (least (lost - least lost (x.unpaid + got)) x.cash) p.lent) (by omega)
  have e5 := add_works (a := p.cash) (b := least (lost - least lost (x.unpaid + got)) x.cash -
    least (least (lost - least lost (x.unpaid + got)) x.cash) p.lent) (by omega)
  subst hg
  exact ⟨_, _, _, won, h1, lost, h2, _, e3 _, _, ⟨_, e4 _, _, e5 _, rfl⟩, rfl, rfl, rfl⟩

/-- Booking always works, if there is so much money. It takes the loss from the lock, and the rest is the debt. -/
theorem book_works {k : UInt64} {p : Pool} {x : Trader} (owed : x.unpaid.toNat ≤ p.owed.toNat)
    (money : p.crossMarginBuffer.toNat + p.cash.toNat + x.cash.toNat + (lossOf k p x - x.cash.toNat) < 2 ^ 64) :
    ∃ p' x' debt, (TradeBook.book k p x).eval = .ok (p', x', debt) ∧ debt.toNat = lossOf k p x - x.cash.toNat ∧
      x.cash.toNat ≤ x'.cash.toNat + lossOf k p x ∧
      p'.crossMarginBuffer.toNat + p'.cash.toNat + x'.cash.toNat =
        p.crossMarginBuffer.toNat + p.cash.toNat + x.cash.toNat + debt.toNat ∧
      p'.owed.toNat + x.unpaid.toNat = p.owed.toNat + x'.unpaid.toNat := by
  obtain ⟨p1, x1, debt, h⟩ := settle_works (k := k) owed (by omega)
  obtain ⟨m, -, broke⟩ := settle_ok 0 h
  have w := m.worth
  have c := m.claims
  have e := m.money
  have o := m.owed
  unfold Settle.worth at w
  have eD : debt.toNat = lossOf k p x - x.cash.toNat := by
    unfold lossOf
    by_cases c : 0 < debt.toNat
    · obtain ⟨c1, c2⟩ := broke c
      omega
    · omega
  have m3 := least_toNat debt p1.lent
  have s6 := sub_toNat (a := debt) (b := least debt p1.lent) (by omega)
  have e4 := add_works (a := p1.crossMarginBuffer) (b := least debt p1.lent) (by omega)
  have e5 := add_works (a := p1.cash) (b := debt - least debt p1.lent) (by omega)
  have a4 := add_toNat (a := p1.crossMarginBuffer) (b := least debt p1.lent) (by omega)
  have a5 := add_toNat (a := p1.cash) (b := debt - least debt p1.lent) (by omega)
  obtain ⟨p2, g, q1, q2, q3⟩ : ∃ p2, (TradeBook.book k p x).eval = .ok (p2, x1, debt) ∧
      p2.crossMarginBuffer = p1.crossMarginBuffer + least debt p1.lent ∧
          p2.cash = p1.cash + (debt - least debt p1.lent) ∧
      p2.owed = p1.owed := by
    simp only [TradeBook.book, collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, ⟨_, h, _, ⟨_, e4 _, _, e5 _, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨p2, x1, debt, g, eD, ?_, ?_, ?_⟩
  · unfold lossOf
    omega
  · rw [q1, q2]
    omega
  · rw [q3]
    exact o

/-- Paying both gains, or none, always works. -/
theorem payBoth_works {t : Terms} {p : Pool} {a b : Trader} (bps : t.lendBps.toNat ≤ 10000)
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ p.owed.toNat)
    (money : p.crossMarginBuffer.toNat + p.cash.toNat + a.cash.toNat + b.cash.toNat < 2 ^ 64) :
    ∃ r, (payBoth t p a b).eval = .ok r := by
  have b1 := p.owed.toNat_lt
  have sum := add_toNat (a := a.unpaid) (b := b.unpaid) (by omega)
  have lim : (backing p).toNat * t.lendBps.toNat / 10000 < 2 ^ 64 := by
    have := (backing p).toNat_lt
    have := Nat.mul_le_mul_left (backing p).toNat bps
    omega
  have hl := (bpsFloor_eval_ok_iff (backing p) t.lendBps _).mpr ⟨lim, rfl, ofNat_toNat lim⟩
  generalize UInt64.ofNat ((backing p).toNat * t.lendBps.toNat / 10000) = limit at *
  have hf := ofNat_toNat (n := p.cash.toNat + min p.crossMarginBuffer.toNat (limit.toNat - p.lent.toNat)) (by omega)
  generalize UInt64.ofNat (p.cash.toNat + min p.crossMarginBuffer.toNat (limit.toNat - p.lent.toNat)) = funds at *
  have paid : ∀ paid, paid = (if t.active && p.owed ≤ funds then a.unpaid + b.unpaid else 0) →
      paid.toNat ≤ p.cash.toNat + p.crossMarginBuffer.toNat ∧ paid.toNat ≤ p.owed.toNat := by
    rintro _ rfl
    split
    · rename_i c
      rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at c
      omega
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨l1, l2⟩ := paid _ rfl
  simp only [payBoth, Scalar.eval_ok_bind]
  have z : (0 : UInt64).toNat = 0 := rfl
  generalize hq : (if t.active && p.owed ≤ funds then a.unpaid + b.unpaid else 0) = q at *
  have m1 := least_toNat a.unpaid (0 + q)
  rw [UInt64.zero_add] at m1
  have s1 := sub_toNat (a := q) (b := least a.unpaid q) (by omega)
  have g := (payGains_iff t p ⟨0, 0, 0, a.unpaid + b.unpaid, 0, 0⟩ _).mpr
    ⟨limit, funds, q, hl, hf, by rw [payable_full]; exact hq.symm, by omega, l2, by dsimp only; omega, rfl⟩
  have e1 := add_works (a := a.cash) (b := least a.unpaid (0 + q)) (by rw [UInt64.zero_add]; omega)
  have e2 := add_works (a := b.cash) (b := 0 + q - least a.unpaid (0 + q)) (by rw [UInt64.zero_add]; omega)
  exact ⟨_, _, add_works (a := a.unpaid) (b := b.unpaid) (by omega) _, _, g, _, e1 _, _, e2 _, rfl⟩

/-- Both margins of a position fit, if its side is within the limits of the program: at most 10^11 dollars. -/
theorem setMargins_works {t : Terms} {s : Side} {x : Trader} (bps : t.mmBps.toNat ≤ 10000 ∧ t.imBps.toNat ≤ 10000)
    (minimum : t.minMargin.toNat ≤ 10 ^ 17) (oi : s.contracts.toNat ≤ 10 ^ 13)
    (value : s.contracts.toNat * t.mark.toNat ≤ 10 ^ 23) (hx : x.units.toNat ≤ s.units.toNat) :
    ∃ x', (setMargins t s x).eval = .ok x' ∧ x'.mm.toNat ≤ 2 ^ 57 ∧ x'.im.toNat ≤ 2 ^ 57 := by
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  have e4 : BPS_DEN.toNat = 10000 := rfl
  have small : contractsNat s x.units ≤ s.contracts.toNat := by
    unfold contractsNat
    simp only [Proofs.Settle.ceilDiv_eq]
    split
    · rename_i c
      exact Nat.le_trans hx (UInt64.le_iff_toNat_le.mp c)
    · rename_i c
      rw [UInt64.le_iff_toNat_le] at c
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
      have := Nat.mul_le_mul_right s.contracts.toNat hx
      rw [Nat.succ_mul, Nat.mul_comm s.contracts.toNat]
      omega
  obtain ⟨n, hn⟩ : ∃ n, (contractsOf s x.units).eval = .ok n := by
    unfold contractsOf
    rw [Scalar.eval_ite]
    split
    · exact ⟨_, rfl⟩
    · rename_i c
      rw [decide_eq_true_eq, UInt64.le_iff_toNat_le] at c
      refine ceil_works (by omega) (Nat.lt_of_le_of_lt ?_ s.contracts.toNat_lt)
      rw [contractsNat, ite_eq_right (mt UInt64.le_iff_toNat_le.mp c)] at small
      exact small
  have en := contractsOf_ok hn
  have v : ceilDiv (n.toNat * t.mark.toNat) 1000000 ≤ 10 ^ 17 := by
    have := Nat.mul_le_mul_right t.mark.toNat (Nat.le_trans (Nat.le_of_eq en) small)
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  have margin (bps : UInt64) (hb : bps.toNat ≤ 10000) : ∃ m, (marginFor t s x.units n bps).eval = .ok m ∧
      m.toNat ≤ 2 ^ 57 := by
    have sh : ceilDiv (ceilDiv (n.toNat * t.mark.toNat) 1000000 * bps.toNat) 10000 ≤ 10 ^ 17 := by
      have := Nat.mul_le_mul v hb
      generalize ceilDiv (n.toNat * t.mark.toNat) 1000000 * bps.toNat = w at *
      simp only [Proofs.Settle.ceilDiv_eq]
      omega
    obtain ⟨w, h1⟩ := ceil_works (a := n) (b := t.mark) (d := POS_SCALE) (by decide) (by rw [e6]; omega)
    have ew := (mulDivCeil_exact h1).2.2.1
    rw [e6] at ew
    obtain ⟨r, h2⟩ := ceil_works (a := w) (b := bps) (d := LeanSVM.Verify.BPS_SCALE) (by decide) (by
      rw [scale, e4, ew, ← Proofs.Settle.ceilDiv_eq]
      exact Nat.lt_of_le_of_lt sh (by decide))
    have h3 : (shareOfValue t.mark n bps).eval = .ok r := by
      simp only [shareOfValue, Scalar.eval_ok_bind]
      exact ⟨w, h1, h2⟩
    have er := shareOfValue_ok h3
    rw [e6, e4] at er
    have extra : (if (decide (s.units ≤ s.contracts) || decide (n = 0)) = true then 0
        else (n - 1) / 2_000_000 + 1).toNat ≤ 10 ^ 8 := by
      split
      · exact Nat.zero_le _
      · rename_i c
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at c
        have : n.toNat ≠ 0 := fun h => c.2 (UInt64.toNat_inj.mp h)
        have one : (1 : UInt64).toNat = 1 := rfl
        have d := sub_toNat (a := n) (b := 1) (by omega)
        have q : ((n - 1) / 2_000_000).toNat = (n.toNat - 1) / 2000000 := by rw [UInt64.toNat_div, d]; rfl
        rw [add_toNat (by omega), q]
        omega
    have h4 := add_works (a := r) (b := if (decide (s.units ≤ s.contracts) || decide (n = 0)) = true then 0
        else (n - 1) / 2_000_000 + 1) (by omega)
    have e := add_toNat (a := r) (b := if (decide (s.units ≤ s.contracts) || decide (n = 0)) = true then 0
        else (n - 1) / 2_000_000 + 1) (by omega)
    simp only [marginFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    refine ⟨_, ⟨r, h3, _, h4 _, rfl⟩, ?_⟩
    split
    · exact Nat.zero_le _
    · rw [greatest_toNat, e]
      omega
  obtain ⟨mm, h1, b1⟩ := margin _ bps.1
  obtain ⟨im, h2, b2⟩ := margin _ bps.2
  simp only [setMargins, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, ⟨n, hn, mm, h1, im, h2, rfl⟩, b1, b2⟩

/-- Nobody holds more contracts than the side has. -/
theorem move_few {s : Side} {had held : UInt64} (hC : s.contracts.toNat ≤ s.units.toNat)
    (hHad : had.toNat ≤ s.units.toNat)
    (hHeld : held.toNat = TradeSides.worth s.units.toNat s.contracts.toNat had.toNat) :
    held.toNat ≤ s.contracts.toNat := by
  rw [hHeld]
  by_cases u : s.units.toNat = 0
  · simp only [u, TradeSides.worth, Nat.zero_le, ite_true]
    omega
  · rw [TradeSides.worth_eq hC (by omega)]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hHad)

/-- Taking contracts off a side always works. -/
theorem move_works {s : Side} {had held removes : UInt64} (hC : s.contracts.toNat ≤ s.units.toNat)
    (raw : s.units ≤ MAX_RAW) (hHad : had.toNat ≤ s.units.toNat)
    (hHeld : held.toNat = TradeSides.worth s.units.toNat s.contracts.toNat had.toNat) (hr : removes ≤ held) :
    ∃ s' taken, (move s had held removes 0).eval = .ok (s', taken, 0) := by
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [UInt64.le_iff_toNat_le] at raw hr
  have few : held.toNat ≤ s.contracts.toNat ∧ held.toNat * s.units.toNat ≤ had.toNat * s.contracts.toNat := by
    rw [hHeld]
    by_cases u : s.units.toNat = 0
    · simp [u, TradeSides.worth, show s.contracts.toNat = 0 by omega, show had.toNat = 0 by omega]
    · rw [TradeSides.worth_eq hC (by omega)]
      refine ⟨Nat.div_le_of_le_mul ?_, Nat.div_mul_le_self _ _⟩
      exact Nat.mul_le_mul_right _ hHad
  obtain ⟨taken, h2, le⟩ : ∃ taken, (Scalar.ite (removes = held) (Scalar.pure had)
      (mulDivCeil removes s.units s.contracts)).eval = .ok taken ∧ taken.toNat ≤ had.toNat := by
    rw [Scalar.eval_ite]
    split
    · exact ⟨had, rfl, Nat.le_refl _⟩
    · rename_i c
      have ne : removes.toNat ≠ held.toNat := fun h => c (decide_eq_true (UInt64.toNat_inj.mp h))
      have hc : 0 < s.contracts.toNat := by omega
      have up : ceilDiv (removes.toNat * s.units.toNat) s.contracts.toNat ≤ had.toNat := by
        have := Nat.mul_le_mul_right s.units.toNat hr
        rw [Proofs.Settle.ceilDiv_eq]
        refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hc).mpr ?_)
        rw [Nat.succ_mul]
        omega
      obtain ⟨q, h⟩ := ceil_works (a := removes) (b := s.units) (d := s.contracts) hc
        (Nat.lt_of_le_of_lt up had.toNat_lt)
      exact ⟨q, h, by rw [(mulDivCeil_exact h).2.2.1, ← Proofs.Settle.ceilDiv_eq]; exact up⟩
  have s1 := sub_toNat (a := s.contracts) (b := removes) (by omega)
  have s2 := sub_toNat (a := s.units) (b := taken) (by omega)
  have b1 := s.contracts.toNat_lt
  have b2 := s.units.toNat_lt
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
  refine ⟨_, taken, 0, ?_, taken, h2, _, add_works (by omega) _, _, add_works (by omega) _, (), ?_, rfl⟩
  · rw [Scalar.eval_ite, decide_eq_true (.inl trivial)]
    rfl
  · rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, add_toNat (by omega)]
    omega

/-- More to divide, or a larger share of it, never makes the rounded quotient smaller. -/
theorem ceilDiv_le {a b d e : Nat} (hd : 0 < d) (he : 0 < e) (h : a * e ≤ b * d) : ceilDiv a d ≤ ceilDiv b e := by
  simp only [Proofs.Settle.ceilDiv_eq]
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr ?_)
  have f := Nat.lt_div_mul_add (a := b + e - 1) he
  generalize (b + e - 1) / e = q at *
  have g : b * d ≤ q * e * d := Nat.mul_le_mul_right d (by omega)
  have : a ≤ q * d := by
    refine Nat.le_of_mul_le_mul_right (c := e) (Nat.le_trans h (Nat.le_trans g (Nat.le_of_eq ?_))) he
    grind
  rw [Nat.succ_mul]
  omega

/-- **Reducing never raises a margin**, although each remaining unit can be worth a little more afterwards. `had`
    units, of which `taken` are gone for `removes` contracts. -/
theorem margin_falls {t : Terms} {s s' : Side} {had held removes taken added bps : UInt64}
    (hC : s.contracts.toNat ≤ s.units.toNat) (hHad : had.toNat ≤ s.units.toNat) (some : 0 < removes.toNat)
    (h : (move s had held removes 0).eval = .ok (s', taken, added))
    (m : TradeSides.Moved s s' had removes 0 taken added) :
    marginNat t s' (had - taken) bps ≤ marginNat t s had bps := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have left := sub_toNat m.enough
  by_cases none_ : had - taken = 0
  · unfold marginNat
    rw [ite_eq_left none_]
    exact Nat.zero_le _
  have pos : 0 < (had - taken).toNat := Nat.pos_of_ne_zero fun e => none_ (UInt64.toNat_inj.mp e)
  have enough := m.enough
  have some' : had ≠ 0 := fun e => by
    have := congrArg UInt64.toNat e
    rw [z] at this
    omega
  have less := UInt64.le_iff_toNat_le.mp m.less
  have cs := m.contracts
  have us := m.units
  -- what is taken off is worth at least the contracts, and less than one contract more
  have worthIt : (removes.toNat * s.units.toNat ≤ taken.toNat * s.contracts.toNat ∧
      taken.toNat * s.contracts.toNat < removes.toNat * s.units.toNat + s.units.toNat) ∧ added = 0 := by
    simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨added', h1, taken', h2, -, -, -, -, -, -, -, rfl, rfl⟩ := h
    rw [Scalar.eval_ite, decide_eq_true (by simp)] at h1
    refine ⟨?_, (Except.ok.inj h1).symm⟩
    rw [Scalar.eval_ite] at h2
    split at h2
    · have := congrArg UInt64.toNat (Except.ok.inj h2)
      omega
    · obtain ⟨-, -, -, q1, q2⟩ := mulDivCeil_exact h2
      omega
  obtain ⟨⟨t1, t2⟩, rfl⟩ := worthIt
  rw [z] at cs us
  generalize hu : (had - taken).toNat = u at *
  -- so the units that are left are worth no more than all were before
  have key : u * s'.contracts.toNat * s.units.toNat ≤ had.toNat * s.contracts.toNat * s'.units.toNat := by
    have e1 : s'.contracts.toNat * s.units.toNat + removes.toNat * s.units.toNat =
        s.contracts.toNat * s'.units.toNat + taken.toNat * s.contracts.toNat := by
      rw [← Nat.add_mul, cs, Nat.add_zero, Nat.mul_comm taken.toNat, ← Nat.mul_add, us, Nat.add_zero]
    have h1 := Nat.mul_le_mul_left u (show s'.contracts.toNat * s.units.toNat ≤
      s.contracts.toNat * s'.units.toNat + s.units.toNat by omega)
    have h2 := Nat.mul_le_mul (show u ≤ s'.units.toNat by omega)
      (Nat.le_trans (Nat.le_mul_of_pos_left s.units.toNat some) t1)
    rw [show had.toNat = u + taken.toNat by omega]
    have e2 : (u + taken.toNat) * s.contracts.toNat * s'.units.toNat =
        u * (s.contracts.toNat * s'.units.toNat) + s'.units.toNat * (taken.toNat * s.contracts.toNat) := by grind
    rw [Nat.mul_add] at h1
    rw [Nat.mul_assoc, e2]
    omega
  have rounded {q : Side} {x : UInt64} (hq : q.contracts.toNat ≤ q.units.toNat) (h0 : 0 < q.units.toNat) :
      contractsNat q x = ceilDiv (x.toNat * q.contracts.toNat) q.units.toNat := by
    unfold contractsNat
    split
    · rename_i c
      rw [UInt64.le_iff_toNat_le] at c
      rw [show q.contracts.toNat = q.units.toNat by omega]
      simp only [Proofs.Settle.ceilDiv_eq]
      rw [Nat.add_sub_assoc h0, Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    · rfl
  have fewer : contractsNat s' (had - taken) ≤ contractsNat s had := by
    rw [rounded less (by omega), rounded hC (by omega), hu]
    exact ceilDiv_le (by omega) (by omega) key
  have mono {a b d : Nat} (hd : 0 < d) (h : a ≤ b) : ceilDiv a d ≤ ceilDiv b d :=
    ceilDiv_le hd hd (Nat.mul_le_mul_right d h)
  have extra : (if s'.units ≤ s'.contracts then 0 else ceilDiv (contractsNat s' (had - taken)) 2000000) ≤
      if s.units ≤ s.contracts then 0 else ceilDiv (contractsNat s had) 2000000 := by
    by_cases c : s.units ≤ s.contracts
    · have e := (m.uncut (UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr hC) c)).1
      rw [ite_eq_left c, ite_eq_left (by rw [e]; exact UInt64.le_refl _)]
      exact Nat.le_refl _
    · rw [ite_eq_right c]
      split
      · exact Nat.zero_le _
      · exact mono (by decide) fewer
  have value := mono (d := BPS_DEN.toNat) (by decide) (Nat.mul_le_mul_right bps.toNat
    (mono (d := POS_SCALE.toNat) (by decide) (Nat.mul_le_mul_right t.mark.toNat fewer)))
  unfold marginNat
  rw [ite_eq_right none_, ite_eq_right some']
  omega

end Percolator.Core.Proofs.TradeWorks
