import Percolator.Core.Proofs.PortfolioWritten
import Percolator.Core.Proofs.PortfolioAmounts
import Percolator.Core.Proofs.PortfolioClose

/-!
# Every step of the refresh and of mode 0 has room

A checked step is refused if a number does not fit. `Room` lists the few limits of one position and its market under
which no step is refused. Every account of the program is within them.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioRoom

open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.Portfolio Percolator.Core.Impl.PortfolioWalk
open Percolator.Core.Proofs.PortfolioWritten (whole settle_whole)
open LeanSVM.Verify.PassedWalk (State)

/-- The limits of one position and its market. -/
structure Room (q : Position) : Prop where
  owed : q.trader.unpaid.toNat ≤ q.pool.owed.toNat
  /-- All the money that the position and its market record. -/
  money : q.trader.cash.toNat + q.pool.cash.toNat + q.pool.insurance.toNat + q.rest.buffer.toNat < 2 ^ 64
  lend : q.terms.lendBps.toNat ≤ 10000
  units : q.trader.units.toNat ≤ q.side.units.toNat
  cut : q.side.contracts.toNat ≤ q.side.units.toNat
  few : q.side.contracts.toNat ≤ 10 ^ 13
  value : q.side.contracts.toNat * q.terms.mark.toNat ≤ 10 ^ 23
  mmBps : q.terms.mmBps.toNat ≤ 10000
  imBps : q.terms.imBps.toNat ≤ 10000
  floor : q.terms.minMargin.toNat ≤ 10 ^ 17
  step : q.rest.stepBps.toNat ≤ 10000
  fee : q.rest.feeBps.toNat ≤ 10000

/-! ### Settling -/

theorem shareDown_fits {a b d : UInt64} (hd : 0 < d.toNat) : ∃ v, (shareDown a b d).eval = .ok v := by
  unfold shareDown
  rw [Scalar.eval_ite]
  split
  · exact ⟨_, rfl⟩
  · next h =>
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, mulHi64_toNat] at h
    refine ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨hd, ?_, rfl, UInt64.toNat_ofNat_of_lt' ?_⟩⟩ <;>
    · refine (Nat.div_lt_iff_lt_mul hd).mpr ?_
      have := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mp (Nat.lt_of_not_le h)
      exact Nat.mul_comm d.toNat _ ▸ this

theorem shareUp_fits {a b d : UInt64} (hd : 0 < d.toNat) : ∃ v, (shareUp a b d).eval = .ok v := by
  obtain ⟨q, h⟩ := shareDown_fits (a := a) (b := b) hd
  simp only [shareUp, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, q, h, rfl⟩

theorem collect_fits {p : Pool} {money : UInt64}
    (h : p.cash.toNat + p.insurance.toNat + money.toNat < 2 ^ 64) : ∃ p', (collect p money).eval = .ok p' := by
  have m := least_toNat money p.lent
  have s := sub_toNat (a := money) (b := least money p.lent) (by omega)
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, _, add_ok (by omega), _, add_ok (by omega), rfl⟩

theorem sub_ok {x y : UInt64} (h : y.toNat ≤ x.toNat) : (checkedSub x y).eval = .ok (x - y) :=
  (checkedSub_eval_ok_iff ..).mpr ⟨h, rfl, sub_toNat h⟩

theorem settle_fits {k : UInt64} {p : Pool} {x : Trader} (owed : x.unpaid.toNat ≤ p.owed.toNat)
    (money : x.cash.toNat + p.cash.toNat + p.insurance.toNat < 2 ^ 64) : ∃ r, (settle k p x).eval = .ok r := by
  have hd : 0 < (POS_SCALE * K_SCALE).toNat := by decide
  obtain ⟨won, h1⟩ := shareDown_fits (a := x.units) (b := excess k x.entryK) hd
  obtain ⟨lost, h2⟩ := shareUp_fits (a := x.units) (b := excess x.entryK k) hd
  simp only [settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  suffices rest : ∃ owed, (checkedSub (p.owed + least won (most - greatest p.owed x.unpaid))
      (least lost (x.unpaid + least won (most - greatest p.owed x.unpaid)))).eval = .ok owed ∧ ∃ p',
      (collect { p with owed } (least (lost - least lost (x.unpaid + least won (most - greatest p.owed x.unpaid)))
        x.cash)).eval = .ok p' by
    obtain ⟨owed, h3, p', h4⟩ := rest
    exact ⟨_, won, h1, lost, h2, owed, h3, p', h4, rfl⟩
  have g := greatest_toNat p.owed x.unpaid
  have b1 := p.owed.toNat_lt
  have b2 := x.unpaid.toNat_lt
  have t := most_toNat
  have s := sub_toNat (a := most) (b := greatest p.owed x.unpaid) (by omega)
  -- the booked gain, what it pays of the loss, and what the locked money pays
  obtain ⟨got, isGot⟩ : ∃ got, got = least won (most - greatest p.owed x.unpaid) := ⟨_, rfl⟩
  have w := least_toNat won (most - greatest p.owed x.unpaid)
  rw [← isGot] at w ⊢
  have a1 := add_toNat (a := p.owed) (b := got) (by omega)
  have a2 := add_toNat (a := x.unpaid) (b := got) (by omega)
  obtain ⟨fromGains, isGains⟩ : ∃ v, v = least lost (x.unpaid + got) := ⟨_, rfl⟩
  have f := least_toNat lost (x.unpaid + got)
  rw [← isGains] at f ⊢
  obtain ⟨fromCash, isCash⟩ : ∃ v, v = least (lost - fromGains) x.cash := ⟨_, rfl⟩
  have c := least_toNat (lost - fromGains) x.cash
  rw [← isCash] at c ⊢
  obtain ⟨p', h4⟩ := collect_fits (p := { p with owed := p.owed + got - fromGains }) (money := fromCash) (by
    dsimp only
    omega)
  exact ⟨_, sub_ok (by omega), p', h4⟩

/-! ### Margins -/

/-- No margin is larger than this. -/
abbrev marginMost : Nat := 10 ^ 17 + 10 ^ 8

theorem ceil_le {a b d : Nat} (hd : 0 < d) (h : a ≤ b * d) : ceilDiv a d ≤ b := by
  simp only [Proofs.Settle.ceilDiv_eq]
  refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr ?_)
  rw [Nat.succ_mul]
  omega

theorem ceil_fits {a b d : UInt64} {n : Nat} (hd : 0 < d.toNat) (h : a.toNat * b.toNat ≤ n * d.toNat)
    (small : n < 2 ^ 64) : ∃ v, (mulDivCeil a b d).eval = .ok v ∧ v.toNat ≤ n := by
  have le := ceil_le hd h
  simp only [Proofs.Settle.ceilDiv_eq] at le
  have lt := Nat.lt_of_le_of_lt le small
  exact ⟨_, (mulDivCeil_eval_ok_iff ..).mpr ⟨hd, lt, rfl, UInt64.toNat_ofNat_of_lt' lt⟩,
    (UInt64.toNat_ofNat_of_lt' lt).symm ▸ le⟩

theorem contracts_fits {s : Side} {units : UInt64} (inside : units.toNat ≤ s.units.toNat)
    (_ : s.contracts.toNat ≤ s.units.toNat) :
    ∃ n, (contractsOf s units).eval = .ok n ∧ n.toNat ≤ s.contracts.toNat := by
  unfold contractsOf
  rw [Scalar.eval_ite]
  split
  · next h =>
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le] at h
    exact ⟨units, rfl, Nat.le_trans inside h⟩
  · next h =>
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le] at h
    refine ceil_fits (by omega) ?_ s.contracts.toNat_lt
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ inside

theorem margin_fits {t : Terms} {s : Side} {units n bps : UInt64} (value : n.toNat * t.mark.toNat ≤ 10 ^ 23)
    (few : n.toNat ≤ 10 ^ 13) (rate : bps.toNat ≤ 10000) (min : t.minMargin.toNat ≤ 10 ^ 17) :
    ∃ v, (marginFor t s units n bps).eval = .ok v ∧ v.toNat ≤ marginMost := by
  obtain ⟨v, h1, b1⟩ := ceil_fits (a := n) (b := t.mark) (d := POS_SCALE) (n := 10 ^ 17) (by decide)
    (Nat.le_trans value (by decide)) (by decide)
  obtain ⟨share, h2, b2⟩ := ceil_fits (a := v) (b := bps) (d := BPS_DENOM) (n := 10 ^ 17) (by decide)
    (Nat.mul_le_mul b1 rate) (by decide)
  have share_ : (shareOfValue t.mark n bps).eval = .ok share := by
    simp only [shareOfValue, Scalar.eval_ok_bind]
    exact ⟨v, h1, h2⟩
  have b3 : (if (decide (s.units ≤ s.contracts) || decide (n = 0)) = true then 0
      else (n - 1) / 2_000_000 + 1).toNat ≤ 10 ^ 8 := by
    split
    · decide
    · next h =>
      have some : n.toNat ≠ 0 := fun z => h (by rw [eq_zero z]; simp)
      have d := sub_toNat (a := n) (b := 1) (by change 1 ≤ _; omega)
      have q : ((n - 1) / 2_000_000).toNat = (n.toNat - 1) / 2000000 := by
        rw [UInt64.toNat_div, d]
        rfl
      have one : (1 : UInt64).toNat = 1 := rfl
      rw [add_toNat (by omega), q]
      omega
  simp only [marginFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  generalize (if (decide (s.units ≤ s.contracts) || decide (n = 0)) = true then 0
    else (n - 1) / 2_000_000 + 1) = extra at *
  refine ⟨_, ⟨share, share_, _, add_ok (by omega), rfl⟩, ?_⟩
  split
  · exact Nat.zero_le _
  · rw [greatest_toNat, add_toNat (by omega)]
    unfold marginMost
    omega

theorem margins_fit {q : Position} (room : Room q) {x : Trader} (units : x.units = q.trader.units) :
    ∃ x', (setMargins q.terms q.side x).eval = .ok x' := by
  obtain ⟨n, h1, le⟩ := contracts_fits (units := x.units) (units ▸ room.units) room.cut
  have value : n.toNat * q.terms.mark.toNat ≤ 10 ^ 23 := Nat.le_trans (Nat.mul_le_mul_right _ le) room.value
  have few := Nat.le_trans le room.few
  obtain ⟨mm, h2, -⟩ := margin_fits (s := q.side) (units := x.units) value few room.mmBps room.floor
  obtain ⟨im, h3, -⟩ := margin_fits (s := q.side) (units := x.units) value few room.imBps room.floor
  simp only [setMargins, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, n, h1, mm, h2, im, h3, rfl⟩

/-- Both margins that the market asks for are small. -/
theorem margins_small {q : Position} (room : Room q) : needOf q ≤ marginMost ∧ openOf q ≤ marginMost := by
  obtain ⟨n, h1, le⟩ := contracts_fits (units := q.trader.units) room.units room.cut
  have value : n.toNat * q.terms.mark.toNat ≤ 10 ^ 23 := Nat.le_trans (Nat.mul_le_mul_right _ le) room.value
  have few := Nat.le_trans le room.few
  obtain ⟨mm, h2, b2⟩ := margin_fits (s := q.side) (units := q.trader.units) value few room.mmBps room.floor
  obtain ⟨im, h3, b3⟩ := margin_fits (s := q.side) (units := q.trader.units) value few room.imBps room.floor
  rw [marginFor_ok (contractsOf_ok h1) h2] at b2
  rw [marginFor_ok (contractsOf_ok h1) h3] at b3
  exact ⟨b2, b3⟩

/-! ### Paying gains -/

theorem payGains_fits {inPart : Bool} {t : Terms} {p : Pool} {x : Trader} (owed : x.unpaid.toNat ≤ p.owed.toNat)
    (lend : t.lendBps.toNat ≤ 10000) (money : x.cash.toNat + p.cash.toNat + p.insurance.toNat < 2 ^ 64) :
    ∃ r, (payGains inPart t p x).eval = .ok r := by
  have b := p.insurance.toNat_lt
  have m := sub_toNat (a := most) (b := p.insurance) (by rw [most_toNat]; omega)
  rw [most_toNat] at m
  have l := least_toNat p.lent (most - p.insurance)
  have a := add_toNat (a := p.insurance) (b := least p.lent (most - p.insurance)) (by omega)
  simp only [payGains, Impl.Settle.poolFunds, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  generalize p.insurance + least p.lent (most - p.insurance) = all at *
  have small : all.toNat * t.lendBps.toNat / 10000 < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) all.toNat_lt
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ lend
  have h1 := (bpsFloor_eval_ok_iff all t.lendBps _).mpr ⟨small, rfl, UInt64.toNat_ofNat_of_lt' small⟩
  generalize UInt64.ofNat (all.toNat * t.lendBps.toNat / 10000) = limit at h1
  have i := least_toNat p.insurance (excess limit p.lent)
  have f := add_toNat (a := p.cash) (b := least p.insurance (excess limit p.lent)) (by omega)
  have h2 := add_ok (x := p.cash) (y := least p.insurance (excess limit p.lent)) (by omega)
  generalize p.cash + least p.insurance (excess limit p.lent) = funds at f h2
  have paid : (payable inPart t.active p funds x.unpaid).toNat ≤ min p.owed.toNat funds.toNat := by
    have cashLe : p.cash.toNat ≤ funds.toNat := by omega
    rw [payable_toNat]
    split
    · omega
    split
    · rename_i no c
      have : ¬ p.owed.toNat ≤ funds.toNat := fun h => no ⟨c.1, h⟩
      omega
    · omega
  have rest (paid : UInt64) (le : paid.toNat ≤ min p.owed.toNat funds.toNat) :
      (checkedSub p.insurance (paid - least paid p.cash)).eval = .ok (p.insurance - (paid - least paid p.cash)) ∧
      (checkedSub p.owed paid).eval = .ok (p.owed - paid) ∧ (checkedAdd x.cash paid).eval = .ok (x.cash + paid) := by
    have c := least_toNat paid p.cash
    have s := sub_toNat (a := paid) (b := least paid p.cash) (by omega)
    exact ⟨sub_ok (by omega), sub_ok (by omega), add_ok (by omega)⟩
  obtain ⟨h3, h4, h5⟩ := rest _ paid
  exact ⟨_, _, ⟨_, h1, h2⟩, _, h3, _, h4, _, h5, rfl⟩

/-! ### One position -/

theorem settleOne_fits {w : Purse} {q : Position} (room : Room q) (free : w.free.toNat + freedOf q < 2 ^ 64) :
    ∃ r, (settleOne w q).eval = .ok r := by
  have money := room.money
  obtain ⟨⟨p1, x1, debt⟩, h1⟩ := settle_fits (k := q.side.k) room.owed (by omega)
  obtain ⟨unpaid, cash, -, flows, owed, units, -⟩ := settle_exact h1
  obtain ⟨x2, h2⟩ := margins_fit room units
  obtain ⟨x2Is, -, -⟩ := setMargins_ok h2
  have sameUnpaid : x2.unpaid = x1.unpaid := by rw [x2Is]
  have z := zero_toNat
  have f1 := flows.cash
  have f2 := flows.insurance
  have before := room.owed
  obtain ⟨⟨p2, x3⟩, h3⟩ := payGains_fits (inPart := true) (t := q.terms) (p := p1) (x := { x2 with cash := 0 })
    (by
      change x2.unpaid.toNat ≤ _
      rw [sameUnpaid]
      omega) room.lend (by
      change (0 : UInt64).toNat + _ + _ < _
      omega)
  -- how much becomes free is known from the same step with an empty purse
  have h4 : ∀ v : Purse, v.free.toNat + (x2.cash - least x2.cash x2.mm).toNat + x3.cash.toNat < 2 ^ 64 →
      ∃ r, (settleOne v q).eval = .ok r := fun v small => by
    simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    have a := add_toNat (a := v.free) (b := x2.cash - least x2.cash x2.mm) (by omega)
    have b := add_ok (x := v.free + (x2.cash - least x2.cash x2.mm)) (y := x3.cash) (by omega)
    exact ⟨_, _, h1, _, h2, _, h3, _, add_ok (by omega), _, b, rfl⟩
  have gains := payGains_exact h3
  extract_lets pays at gains
  obtain ⟨-, got, -, flows', -⟩ := gains
  have g1 := flows'.cash
  have g2 := flows'.insurance
  have l := least_toNat x2.cash x2.mm
  have s := sub_toNat (a := x2.cash) (b := least x2.cash x2.mm) (by omega)
  have sameCash : x2.cash.toNat = x1.cash.toNat := by rw [x2Is]
  rw [z] at got
  obtain ⟨⟨w', q'⟩, h⟩ := h4 ⟨0, 0⟩ (by
    dsimp only
    rw [z]
    omega)
  have exact_ := (settleOne_exact h).1
  simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨_, e1, _, e2, _, e3, _, e4, _, e5, rfl, -⟩ := h
  cases Except.ok.inj (h1.symm.trans e1)
  cases Except.ok.inj (h2.symm.trans e2)
  cases Except.ok.inj (h3.symm.trans e3)
  have a4 := (checkedAdd_exact e4).2.2
  have a5 := (checkedAdd_exact e5).2.2
  dsimp only at exact_ a4 a5
  exact h4 w (by omega)

/-- No money is made or lost: what the position and its market record is freed, stays locked, or is in the market. -/
theorem same_money {q q' : Position} {paidIn lock : Nat} (b : BookedTo q q' paidIn lock) :
    q'.pool.cash.toNat + q'.pool.insurance.toNat + paidOf q = q.pool.cash.toNat + q.pool.insurance.toNat + paidIn := by
  have c := b.flows.cash
  have i := b.flows.insurance
  omega

/-- Of the owedBy money, what is freed. -/
theorem freed_le {q : Position} (room : Room q) :
    freedOf q ≤ q.trader.cash.toNat + q.pool.cash.toNat + q.pool.insurance.toNat := by
  have paid : paidOf q ≤ q.pool.cash.toNat + q.pool.insurance.toNat := by
    unfold paidOf
    split
    · next h =>
      have h := h.2
      have := room.owed
      unfold fundsOf at h
      omega
    · split <;> omega
  unfold freedOf
  omega

/-- Settling and paying, when `free` pays the debts. `T` is all the money that there is. -/
theorem payOne_fits {free spare : UInt64} {q : Position} {T : Nat} (room : Room q) (small : T < 2 ^ 64)
    (all : free.toNat + (q.trader.cash.toNat + q.pool.cash.toNat + q.pool.insurance.toNat - freedOf q) ≤ T) :
    ∃ r, (settleAndPayOne free spare q).eval = .ok r := by
  have le := freed_le room
  have money := room.money
  obtain ⟨⟨w, q1⟩, h1⟩ := settleOne_fits (w := ⟨0, 0⟩) room (by
    change 0 + _ < _
    omega)
  obtain ⟨-, debt, b⟩ := settleOne_exact h1
  have same := same_money b
  have m := least_toNat free q1.debt
  obtain ⟨p, h2⟩ := collect_fits (p := q1.pool) (money := least free q1.debt) (by
    unfold freedOf at all
    unfold keptOf at all
    unfold debtOf at debt
    omega)
  simp only [settleAndPayOne, payOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, _, h1, _, ⟨p, h2, rfl⟩, rfl⟩

/-! ### Closing -/

theorem close_fits {q : Position} (may : q.rest.mayClose = true)
    (money : q.pool.cash.toNat + q.pool.insurance.toNat + q.rest.buffer.toNat < 2 ^ 64)
    (units : q.trader.units.toNat ≤ q.side.units.toNat)
    (open_ : 0 < q.rest.openPositions.toNat)
    (both : q.terms.active = true → q.rest.contracts = q.side.contracts) : ∃ q', (close q).eval = .ok q' := by
  have m := least_toNat q.debt q.rest.buffer
  obtain ⟨p, h1⟩ := collect_fits (p := q.pool) (money := least q.debt q.rest.buffer) (by omega)
  obtain ⟨closed, h2, le⟩ : ∃ n, (Scalar.ite (q.side.units ≤ q.side.contracts) (Scalar.pure q.trader.units)
      (mulDivFloor q.trader.units q.side.contracts q.side.units)).eval = .ok n ∧
      n.toNat ≤ q.side.contracts.toNat := by
    rw [Scalar.eval_ite]
    split
    · next h =>
      rw [decide_eq_true_eq, UInt64.le_iff_toNat_le] at h
      exact ⟨_, rfl, Nat.le_trans units h⟩
    · next h =>
      rw [decide_eq_true_eq, UInt64.le_iff_toNat_le] at h
      have le : q.trader.units.toNat * q.side.contracts.toNat / q.side.units.toNat ≤ q.side.contracts.toNat :=
        Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ units)
      have lt := Nat.lt_of_le_of_lt le q.side.contracts.toNat_lt
      exact ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨by omega, lt, rfl, UInt64.toNat_ofNat_of_lt' lt⟩,
        (UInt64.toNat_ofNat_of_lt' lt).symm ▸ le⟩
  simp only [close, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  refine ⟨_, (), by rw [may]; rfl, p, h1, closed, h2, _, sub_ok le, _, sub_ok units, _,
    sub_ok (by change 1 ≤ _; omega), _, sub_ok ?_, rfl⟩
  split
  · next h =>
    unfold staysActive at h
    simp only [Bool.and_eq_true] at h
    rw [both h.1.1]
    exact le
  · exact Nat.zero_le _

/-- Whether a position must be closed can always be computed. -/
theorem mustClose_fits {q : Position} (units : q.trader.units.toNat ≤ q.side.units.toNat)
    (value : q.side.contracts.toNat * q.terms.mark.toNat ≤ 10 ^ 23) (rate : q.rest.stepBps.toNat ≤ 10000)
    (fee : q.rest.feeBps.toNat ≤ 10000) : ∃ b, (mustClose q).eval = .ok b := by
  have down {a b d : UInt64} {n : Nat} (hd : 0 < d.toNat) (le : a.toNat * b.toNat ≤ n * d.toNat) (small : n < 2 ^ 64) :
      ∃ v, (mulDivFloor a b d).eval = .ok v ∧ v.toNat ≤ n := by
    have le : a.toNat * b.toNat / d.toNat ≤ n := Nat.div_le_of_le_mul (Nat.mul_comm n _ ▸ le)
    have lt := Nat.lt_of_le_of_lt le small
    exact ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨hd, lt, rfl, UInt64.toNat_ofNat_of_lt' lt⟩,
      (UInt64.toNat_ofNat_of_lt' lt).symm ▸ le⟩
  unfold mustClose
  rw [Scalar.eval_ite]
  split
  rotate_left
  · exact ⟨_, rfl⟩
  unfold spent
  rw [Scalar.eval_ite]
  split
  rotate_left
  · exact ⟨_, rfl⟩
  obtain ⟨held, h1, le⟩ : ∃ n, (Scalar.ite (q.side.units ≤ q.side.contracts) (Scalar.pure q.trader.units)
      (mulDivFloor q.trader.units q.side.contracts q.side.units)).eval = .ok n ∧
      n.toNat ≤ q.side.contracts.toNat := by
    rw [Scalar.eval_ite]
    split
    · next h =>
      rw [decide_eq_true_eq, UInt64.le_iff_toNat_le] at h
      exact ⟨_, rfl, Nat.le_trans units h⟩
    · next h =>
      rw [decide_eq_true_eq, UInt64.le_iff_toNat_le] at h
      exact down (by omega) (Nat.mul_comm q.side.units.toNat _ ▸ Nat.mul_le_mul_right _ units) q.side.contracts.toNat_lt
  obtain ⟨worth, h2, b2⟩ := down (a := held) (b := q.terms.mark) (d := POS_SCALE) (n := 10 ^ 17) (by decide)
    (Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_trans value (by decide))) (by decide)
  have share {bps : UInt64} (rate : bps.toNat ≤ 10000) : ∃ v, (bpsFloor worth bps).eval = .ok v := by
    have small : worth.toNat * bps.toNat / 10000 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_comm 10000 _ ▸ Nat.mul_le_mul b2 rate)) (by decide)
    exact ⟨_, (bpsFloor_eval_ok_iff worth bps _).mpr ⟨small, rfl, UInt64.toNat_ofNat_of_lt' small⟩⟩
  obtain ⟨_, h3⟩ := share rate
  obtain ⟨_, h5⟩ := share fee
  obtain ⟨floor, h4, -⟩ := down (a := q.trader.mm) (b := 3) (d := 5) (n := q.trader.mm.toNat) (by decide)
    (Nat.mul_le_mul_left _ (by decide)) q.trader.mm.toNat_lt
  simp only [leastOwn, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, held, h1, _, ⟨worth, h2, _, h3, _, h5, floor, h4, rfl⟩, _, sub_ok le, _, sub_ok units, rfl⟩

theorem closeNow_fits {q : Position} (may : q.rest.mayClose = true)
    (money : q.pool.cash.toNat + q.pool.insurance.toNat + (q.rest.buffer.toNat + q.trader.cash.toNat) < 2 ^ 64)
    (units : q.trader.units.toNat ≤ q.side.units.toNat) (open_ : 0 < q.rest.openPositions.toNat)
    (both : q.terms.active = true → q.rest.contracts = q.side.contracts) : ∃ q', (closeNow q).eval = .ok q' := by
  have sum := add_toNat (a := q.rest.buffer) (b := q.trader.cash) (by omega)
  obtain ⟨q', h⟩ := close_fits (q := { q with
      rest := { q.rest with buffer := q.rest.buffer + q.trader.cash } }) may (by dsimp only; omega) units open_ both
  simp only [closeNow, giveUp, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨q', _, ⟨_, add_ok (by omega), rfl⟩, h⟩

/-! ### The steps of the walk -/

/-- `settle_whole` the other way round. -/
theorem of_whole {free spare : UInt64} {m : Seen} {slot : UInt64}
    (h : ∃ r, (settleAndPayOne free spare (whole m slot)).eval = .ok r) :
    ∃ f p q, (settleAndPayOne free spare m.p).eval = .ok (f, p, q) := by
  simp only [settleAndPayOne, settleOne, payOne, whole, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h ⊢
  obtain ⟨_, _, ⟨a, h1, b, h2, c, h3, d, h4, e, h5, rfl⟩, _, ⟨g, h6, rfl⟩, rfl⟩ := h
  exact ⟨_, _, _, _, ⟨a, h1, b, h2, c, h3, d, h4, e, h5, rfl⟩, _, ⟨g, h6, rfl⟩, rfl⟩

theorem add_fits {s : State} {m : Seen} {l : Place} (room : Room (whole m s.d))
    (free : s.a.toNat + freedOf (whole m s.d) < 2 ^ 64) :
    ∃ s', (Impl.PortfolioWalk.add s m l).eval = .ok s' := by
  obtain ⟨_, h⟩ := settleOne_fits (w := ⟨s.a, s.b⟩) room free
  simp only [settleOne, whole, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨a, h1, b, h2, c, h3, d, h4, e, h5, -⟩ := h
  simp only [Impl.PortfolioWalk.add, settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, _, ⟨a, h1, b, h2, c, h3, d, h4, e, h5, rfl⟩, rfl⟩

theorem pay_fits {s : State} {m : Seen} {l : Place}
    (h : ∃ r, (settleAndPayOne s.a s.c (whole m s.d)).eval = .ok r) : ∃ v, (pay s m l).eval = .ok v := by
  obtain ⟨f, p, q, h⟩ := of_whole h
  simp only [pay, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, _, h, rfl⟩

theorem payOrClose_fits {s : State} {m : Seen} {l : Place} {r : UInt64 × UInt64 × Position}
    (h : (settleAndPayOne s.a s.c (whole m s.d)).eval = .ok r) {gone : Bool} (must : (mustClose r.2.2).eval = .ok gone)
    (closes : gone = true → ∃ q', (closeNow r.2.2).eval = .ok q') : ∃ v, (payOrClose s m l).eval = .ok v := by
  obtain ⟨f, p, q, h'⟩ := of_whole ⟨r, h⟩
  obtain rfl := Except.ok.inj (h.symm.trans (settle_whole (slot := s.d) h').1)
  dsimp only at closes must
  simp only [payOrClose, Scalar.eval_ok_bind]
  suffices rest : ∃ v, (Scalar.ite (gone = true) _ (Scalar.pure (paid s m l f p
      { q with rest := { q.rest with mayClose := (whole m s.d).rest.mayClose } }))).eval = .ok v by
    obtain ⟨v, rest⟩ := rest
    exact ⟨v, _, h', gone, must, rest⟩
  rw [Scalar.eval_ite]
  cases gone
  · exact ⟨_, rfl⟩
  · obtain ⟨c, h2⟩ := closes rfl
    simp only [closeNow, Scalar.eval_ok_bind] at h2
    obtain ⟨g, h3, h4⟩ := h2
    simp only [decide_true, ↓reduceIte, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, g, h3, c, h4, rfl⟩

end Percolator.Core.Proofs.PortfolioRoom
