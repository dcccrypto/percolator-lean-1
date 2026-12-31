import Percolator.Core.Proofs.Portfolio

/-! # Up to date: a refresh now would change nothing -/
namespace Percolator.Core.Proofs.Portfolio

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Proofs.Settle

/-- The market can pay all gains that it owes: it is active, and the pool with the cross-margin buffer it may still lend
    is enough. -/
def CanPay (t : Terms) (p : Pool) : Prop := t.active = true ∧ p.owed.toNat ≤ p.cash.toNat +
  min p.crossMarginBuffer.toNat (min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 -
      p.lent.toNat)

/-- A refresh would pay nothing of the unpaid gain `u`: there is none, or the market cannot pay all it owes and its pool
    holds nothing beyond what it owes to others. -/
def Waits (t : Terms) (p : Pool) (u : UInt64) : Prop :=
  u = 0 ∨ (¬ CanPay t p ∧ (t.active = true → p.cash.toNat + u.toNat ≤ p.owed.toNat))

/-- One position is up to date with its market. -/
structure Current (q : Position) : Prop where
  index : q.trader.entryK = q.side.k
  margins : (setMargins q.terms q.side q.trader).eval = .ok q.trader
  /-- No more is locked than the maintenance margin. -/
  lock : q.trader.cash.toNat ≤ q.trader.mm.toNat
  /-- A gain is still unpaid only if nothing of it can be paid now. -/
  gain : Waits q.terms q.pool q.trader.unpaid
  debt : q.debt = 0

/-- **Up to date**: every position is, and every lock is full or no free money is left. -/
def UpToDate (free : UInt64) (l : List Position) : Prop :=
  (∀ q ∈ l, Current q) ∧ (free = 0 ∨ ∀ q ∈ l, q.trader.cash = q.trader.mm)

/-- The market's money fits in one field, and it lends at most all of its cross-margin buffer. -/
def Fits (q : Position) : Prop :=
  q.pool.cash.toNat + q.pool.crossMarginBuffer.toNat < 2 ^ 64 ∧ q.terms.lendBps.toNat ≤ 10000

theorem zero_toNat : (0 : UInt64).toNat = 0 := rfl
theorem eq_zero {a : UInt64} (h : a.toNat = 0) : a = 0 := UInt64.toNat_inj.mp h
theorem least_right_zero (a : UInt64) : least a 0 = 0 := eq_zero (by rw [least_toNat, zero_toNat]; omega)
theorem least_left {a b : UInt64} (h : a.toNat ≤ b.toNat) : least a b = a :=
  UInt64.toNat_inj.mp (by rw [least_toNat]; omega)
theorem add_ok {x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64) : (checkedAdd x y).eval = .ok (x + y) :=
  (checkedAdd_eval_ok_iff _ _ _ _).mpr ⟨h, rfl, add_toNat h⟩
theorem add_zero_ok (x : UInt64) : (checkedAdd x 0).eval = .ok x := by
  have := add_ok (x := x) (y := 0) (by have := x.toNat_lt; rw [zero_toNat]; omega)
  rwa [UInt64.add_zero] at this
theorem sub_zero_ok (x : UInt64) : (checkedSub x 0).eval = .ok x := by
  cases h : (checkedSub x 0).eval with
  | ok y => exact congrArg _ (UInt64.toNat_inj.mp (by have := (checkedSub_exact h).2.2; rw [zero_toNat] at this; omega))
  | error e => simp [checkedSub] at h

theorem collect_zero (p : Pool) : (collect p 0).eval = .ok p := by
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure, least_zero, UInt64.sub_zero]
  exact ⟨_, add_zero_ok _, _, add_zero_ok _, rfl⟩

/-- Both margins depend only on the units. -/
theorem setMargins_units {t : Terms} {s : Side} {x x' y : Trader} (h : (setMargins t s x).eval = .ok x')
    (hu : y.units = x.units) : (setMargins t s y).eval = .ok { y with mm := x'.mm, im := x'.im } := by
  simp only [setMargins, Scalar.eval_ok_bind, Scalar.eval_ok_pure, hu] at h ⊢
  obtain ⟨n, h1, mm, h2, im, h3, rfl⟩ := h
  exact ⟨n, h1, mm, h2, im, h3, rfl⟩

/-- In a trade, either the market pays the whole gain, or it cannot and nothing changes. -/
theorem payGains_all {t : Terms} {p p' : Pool} {x x' : Trader}
    (h : (payGains false t p x).eval = .ok (p', x')) :
    x'.entryK = x.entryK ∧ x'.units = x.units ∧ x'.mm = x.mm ∧ x'.im = x.im ∧
    (x'.unpaid = 0 ∨ (p' = p ∧ ¬ CanPay t p)) := by
  simp only [payGains, payable_full, Impl.Settle.poolFunds, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨funds, ⟨limit, h1, h2⟩, ins, h3, owed, h4, cash, h5, rfl, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only
  by_cases c : (t.active && decide (p.owed ≤ funds)) = true
  · left
    simp only [c, ↓reduceIte, UInt64.sub_self]
  · right
    simp only [c, Bool.false_eq_true, ↓reduceIte, least_zero, UInt64.sub_zero, UInt64.add_zero] at h3 h4 ⊢
    refine ⟨?_, fun can => c ?_⟩
    · rw [Except.ok.inj (h3.symm.trans (sub_zero_ok _)), Except.ok.inj (h4.symm.trans (sub_zero_ok _))]
    · have e2 := (checkedAdd_exact h2).2.2
      have e1 := (bpsFloor_exact h1).2.1
      rw [least_toNat, excess_toNat] at e2
      have b := p.crossMarginBuffer.toNat_lt
      have m := sub_toNat (a := most) (b := p.crossMarginBuffer) (by rw [most_toNat]; omega)
      have l := least_toNat p.lent (most - p.crossMarginBuffer)
      have a := add_toNat (a := p.crossMarginBuffer) (b :=
          least p.lent (most - p.crossMarginBuffer)) (by rw [most_toNat] at m; omega)
      rw [most_toNat] at m
      rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      refine ⟨can.1, ?_⟩
      have := can.2
      have full : (p.crossMarginBuffer + least p.lent (most - p.crossMarginBuffer)).toNat =
          min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) := by omega
      rw [full] at e1
      omega

/-- After a refresh paid what it could, a second one would pay nothing. -/
theorem payGains_waits {t : Terms} {p p' : Pool} {x x' : Trader} (le : x.unpaid.toNat ≤ p.owed.toNat)
    (h : (payGains true t p x).eval = .ok (p', x')) :
    x'.entryK = x.entryK ∧ x'.units = x.units ∧ x'.mm = x.mm ∧ x'.im = x.im ∧ Waits t p' x'.unpaid := by
  simp only [payGains, Impl.Settle.poolFunds, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨funds, ⟨limit, h1, h2⟩, ins, h3, owed, h4, cash, h5, rfl, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only
  have b := p.crossMarginBuffer.toNat_lt
  have m := sub_toNat (a := most) (b := p.crossMarginBuffer) (by rw [most_toNat]; omega)
  rw [most_toNat] at m
  have l := least_toNat p.lent (most - p.crossMarginBuffer)
  have a := add_toNat (a := p.crossMarginBuffer) (b := least p.lent (most - p.crossMarginBuffer)) (by omega)
  have full : (p.crossMarginBuffer + least p.lent (most - p.crossMarginBuffer)).toNat =
      min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) := by omega
  have e1 := (bpsFloor_exact h1).2.1
  rw [full] at e1
  have e2 := (checkedAdd_exact h2).2.2
  rw [least_toNat, excess_toNat, e1] at e2
  have part := payable_toNat true t.active p funds x.unpaid
  generalize payable true t.active p funds x.unpaid = paid at *
  by_cases active : t.active = true
  · by_cases can : p.owed.toNat ≤ funds.toNat
    · rw [ite_eq_left ⟨active, can⟩] at part
      exact .inl (eq_zero (by rw [sub_toNat (by omega)]; omega))
    · rw [ite_eq_right (fun h => can h.2), ite_eq_left ⟨active, rfl⟩] at part
      have le' : paid.toNat ≤ x.unpaid.toNat := by omega
      have m2 := least_toNat paid p.cash
      have low : paid.toNat ≤ p.cash.toNat := by omega
      have lend : paid - least paid p.cash = 0 :=
        eq_zero (by rw [sub_toNat (by omega)]; omega)
      rw [lend] at h3 ⊢
      obtain rfl : ins = p.crossMarginBuffer := Except.ok.inj (h3.symm.trans (sub_zero_ok _))
      have o := (checkedSub_exact h4)
      have c := sub_toNat (a := p.cash) (b := least paid p.cash) (by omega)
      have u := sub_toNat (a := x.unpaid) (b := paid) le'
      refine .inr ⟨fun n => ?_, fun _ => ?_⟩
      · have n2 := n.2
        dsimp only at n2
        rw [UInt64.add_zero] at n2
        omega
      · dsimp only
        omega
  · have none : paid = 0 := eq_zero (by
      rw [part, ite_eq_right (fun h => active h.1), ite_eq_right (fun h => active h.1)])
    have c : ¬ CanPay t { p with owed := owed } → True := fun _ => trivial
    exact .inr ⟨fun n => active n.1, fun y => absurd y active⟩

/-- If nothing of the gain is payable, paying gains changes nothing. -/
theorem payGains_none {inPart : Bool} {t : Terms} {p : Pool} {x : Trader} (big : p.cash.toNat +
    p.crossMarginBuffer.toNat < 2 ^ 64)
    (hb : t.lendBps.toNat ≤ 10000)
    (h : Waits t p x.unpaid) : (payGains inPart t p x).eval = .ok (p, x) := by
  have b := p.crossMarginBuffer.toNat_lt
  have m := sub_toNat (a := most) (b := p.crossMarginBuffer) (by rw [most_toNat]; omega)
  rw [most_toNat] at m
  have l := least_toNat p.lent (most - p.crossMarginBuffer)
  have a := add_toNat (a := p.crossMarginBuffer) (b := least p.lent (most - p.crossMarginBuffer)) (by omega)
  have full : (p.crossMarginBuffer + least p.lent (most - p.crossMarginBuffer)).toNat =
      min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) := by omega
  have le : min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 ≤
      min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000]; exact Nat.mul_le_mul_left _ hb)
  obtain ⟨limit, hl⟩ : ∃ q, (bpsFloor (p.crossMarginBuffer + least p.lent (most - p.crossMarginBuffer)) t.lendBps).eval
      = .ok q :=
    ⟨_, (bpsFloor_eval_ok_iff _ _ _).mpr ⟨by rw [full]; omega, rfl, by
      rw [full, UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)]⟩⟩
  have e1 := (bpsFloor_exact hl).2.1
  rw [full] at e1
  have e3 := least_toNat p.crossMarginBuffer (excess limit p.lent)
  have e4 := excess_toNat limit p.lent
  have e2 := add_ok (x := p.cash) (y := least p.crossMarginBuffer (excess limit p.lent)) (by omega)
  have e5 := (checkedAdd_exact e2).2.2
  simp only [payGains, Impl.Settle.poolFunds, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
  refine ⟨_, ⟨limit, hl, e2⟩, ?_⟩
  have none : payable inPart t.active p (p.cash + least p.crossMarginBuffer (excess limit p.lent)) x.unpaid = 0 := by
    refine eq_zero ?_
    rw [payable_toNat]
    have u : x.unpaid = 0 → x.unpaid.toNat = 0 := fun z => by rw [z]; rfl
    split
    · rename_i c
      rcases h with h | ⟨n, -⟩
      · exact u h
      · exact absurd ⟨c.1, by omega⟩ n
    split
    · rename_i no c
      rcases h with h | ⟨-, little⟩
      · have := u h
        have : ¬ p.owed.toNat ≤ (p.cash + least p.crossMarginBuffer (excess limit p.lent)).toNat := fun y => no ⟨c.1, y⟩
        omega
      · have := little c.1
        omega
    · rfl
  simp only [none, least_zero, UInt64.sub_zero, UInt64.add_zero]
  exact ⟨_, sub_zero_ok _, _, sub_zero_ok _, _, add_zero_ok _, rfl, rfl⟩

/-- An index that did not move books nothing. -/
theorem settle_same {p : Pool} {x : Trader} : (settle x.entryK p x).eval = .ok (p, x, 0) := by
  have z : excess x.entryK x.entryK = 0 := eq_zero (by rw [excess_toNat]; omega)
  have hd : 0 < (POS_SCALE * K_SCALE).toNat := by decide
  have down : (shareDown x.units 0 (POS_SCALE * K_SCALE)).eval = .ok 0 := by
    have h : (mulDivFloor x.units 0 (POS_SCALE * K_SCALE)).eval = .ok 0 :=
      (mulDivFloor_eval_ok_iff _ _ _ _).mpr (by simp; decide)
    rw [shareDown, Scalar.eval_ite]
    split
    · rename_i c
      rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, mulHi64_toNat, zero_toNat, Nat.mul_zero, Nat.zero_div] at c
      omega
    · exact h
  have up : (shareUp x.units 0 (POS_SCALE * K_SCALE)).eval = .ok 0 := by
    simp only [shareUp, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨0, down, by simp⟩
  simp only [settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure, z]
  refine ⟨0, down, 0, up, ?_⟩
  simp only [least_zero, UInt64.add_zero, UInt64.sub_zero]
  exact ⟨_, sub_zero_ok _, _, collect_zero _, rfl⟩

/-! ### After a refresh the portfolio is up to date -/

/-- A settled position, before the debts are paid. -/
structure Settled (q : Position) : Prop where
  index : q.trader.entryK = q.side.k
  margins : (setMargins q.terms q.side q.trader).eval = .ok q.trader
  lock : q.trader.cash.toNat ≤ q.trader.mm.toNat
  gain : q.trader.unpaid = 0 ∨ (q.debt = 0 ∧ Waits q.terms q.pool q.trader.unpaid)

theorem settleOne_settled {w w' : Purse} {q q' : Position} (le : q.trader.unpaid.toNat ≤ q.pool.owed.toNat)
    (h : (settleOne w q).eval = .ok (w', q')) : Settled q' := by
  simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d⟩, h1, x2, h2, ⟨p2, x3⟩, h3, f1, -, f2, -, -, rfl⟩ := h
  dsimp only at *
  obtain ⟨m1, k1, b1⟩ := settle_ok q.terms.lendBps h1
  obtain ⟨e, -, -⟩ := setMargins_ok h2
  have hu : x2.unpaid = x1.unpaid := by rw [e]
  have hn : x2.units = x1.units := by rw [e]
  have hk : x2.entryK = x1.entryK := by rw [e]
  have le2 : x2.unpaid.toNat ≤ p1.owed.toNat := by
    have o := m1.owed
    rw [hu]
    omega
  obtain ⟨k3, u3, mm3, im3, g3⟩ := payGains_waits (x := { x2 with cash := 0 }) le2 h3
  dsimp only at k3 u3 mm3 im3
  refine ⟨k3.trans (hk.trans k1), ?_, ?_, ?_⟩ <;> dsimp only
  · rw [setMargins_units h2 (y := { x3 with cash := least x2.cash x2.mm }) (u3.trans hn), ← mm3, ← im3]
  · rw [mm3, least_toNat]
    omega
  · rcases g3 with g | g
    · exact .inl g
    · by_cases hd : 0 < d.toNat
      · refine .inl (eq_zero ?_)
        have := (b1 hd).2
        obtain ⟨m2, -, -⟩ := payGains_ok h3
        have o := m2.claims
        dsimp only at o
        rw [hu] at o
        omega
      · exact .inr ⟨eq_zero (by omega), .inr g⟩

theorem settleAll_settled {l : List Position} : ∀ {w w' : Purse} {r : List Position},
    (∀ q ∈ l, q.trader.unpaid.toNat ≤ q.pool.owed.toNat) → (settleAll w l).eval = .ok (w', r) →
    ∀ q ∈ r, Settled q := by
  induction l with
  | nil =>
    intro w w' r _ h
    simp only [settleAll] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun q hq => absurd hq List.not_mem_nil
  | cons q l ih =>
    intro w w' r owed h
    simp only [settleAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨w1, q1⟩, h1, ⟨w2, r1⟩, h2, -, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact settleOne_settled (owed q List.mem_cons_self) h1
    · exact ih (fun q hq => owed q (List.mem_cons_of_mem _ hq)) h2 x hx

/-- When all debts are paid, every settled position is up to date. -/
theorem payAll_current {l : List Position} : ∀ {free free' : UInt64} {r : List Position}, debts l ≤ free.toNat →
    (∀ q ∈ l, Settled q) → (payAll free l).eval = .ok (free', r) → ∀ q ∈ r, Current q := by
  induction l with
  | nil =>
    intro free free' r _ _ h
    simp only [payAll] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun q hq => absurd hq List.not_mem_nil
  | cons q l ih =>
    intro free free' r hd hs h
    simp only [payAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨f1, q1⟩, h1, ⟨f2, r1⟩, h2, -, rfl⟩ := h
    obtain ⟨a, b, c, e⟩ := payOne_ok h1
    simp only [debts, List.map_cons, List.sum_cons] at hd
    dsimp only at *
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have s := hs q List.mem_cons_self
      have d0 : x.debt = 0 := eq_zero (by omega)
      rw [e]
      refine ⟨s.index, s.margins, s.lock, ?_, d0⟩
      rcases s.gain with g | ⟨g, n⟩
      · exact .inl g
      · rw [g, least_right_zero, collect_zero] at c
        exact Except.ok.inj c ▸ n
    · exact ih (by unfold debts; omega) (fun q hq => hs q (List.mem_cons_of_mem _ hq)) h2 x hx

/-- Filling the locks leaves no free money, or every lock is full. -/
theorem fillLocks_full {l : List Position} : ∀ {free : UInt64}, (∀ q ∈ l, Current q) →
    UpToDate (fillLocks free l).1 (fillLocks free l).2 := by
  induction l with
  | nil => intro free h; exact ⟨h, .inr fun q hq => absurd hq List.not_mem_nil⟩
  | cons q l ih =>
    intro free h
    have c := h q List.mem_cons_self
    have m := least_toNat free (excess q.trader.mm q.trader.cash)
    rw [excess_toNat] at m
    have s := sub_toNat (a := free) (b := least free (excess q.trader.mm q.trader.cash)) (by omega)
    have b1 := q.trader.mm.toNat_lt
    have lk := c.lock
    have a := add_toNat (a := q.trader.cash) (b := least free (excess q.trader.mm q.trader.cash)) (by omega)
    obtain ⟨i1, i2⟩ := ih (free := free - least free (excess q.trader.mm q.trader.cash))
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    have g := (fillLocks_ok l (free - least free (excess q.trader.mm q.trader.cash))).1
    simp only [fillLocks]
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨c.index, setMargins_units c.margins rfl, by dsimp only; omega, c.gain, c.debt⟩
      · exact i1 x hx
    · by_cases full : (q.trader.cash + least free (excess q.trader.mm q.trader.cash)).toNat = q.trader.mm.toNat
      · refine i2.imp id fun r x hx => ?_
        rcases List.mem_cons.mp hx with rfl | hx
        · exact UInt64.toNat_inj.mp full
        · exact r x hx
      · exact .inl (eq_zero (by omega))

/-- After a refresh the portfolio is up to date. -/
theorem refreshAll_upToDate {free free' : UInt64} {l r : List Position}
    (owed : ∀ q ∈ l, q.trader.unpaid.toNat ≤ q.pool.owed.toNat)
    (h : (refreshAll free l).eval = .ok (free', r)) : UpToDate free' r := by
  simp only [refreshAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨w, s⟩, h1, u, h2, ⟨f, t⟩, h3, h4⟩ := h
  have hd := settleAll_debts h1
  have hw := covered h2
  have z := zero_toNat
  have := fillLocks_full (free := f)
    (payAll_current (by dsimp only at *; omega) (settleAll_settled owed h1) h3)
  dsimp only at h4
  rwa [h4] at this

/-! ### A refresh changes nothing if the portfolio is up to date -/

theorem settleOne_same {w : Purse} {q : Position} (f : Fits q) (c : Current q) :
    (settleOne w q).eval = .ok (w, q) := by
  have lk : least q.trader.cash q.trader.mm = q.trader.cash := least_left c.lock
  have pay := payGains_none (inPart := true) (x := { q.trader with cash := 0 }) f.1 f.2 c.gain
  simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
  refine ⟨(q.pool, q.trader, 0), by rw [← c.index]; exact settle_same, q.trader, c.margins,
    (q.pool, { q.trader with cash := 0 }), pay, w.free, ?_, w.free, add_zero_ok _, ?_, ?_⟩
  · rw [lk, UInt64.sub_self]
    exact add_zero_ok _
  · rw [capped, least_zero, UInt64.add_zero]
  · rw [lk, ← c.debt]

theorem settleAll_same {w : Purse} {l : List Position} (f : ∀ q ∈ l, Fits q) (c : ∀ q ∈ l, Current q) :
    (settleAll w l).eval = .ok (w, l) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [settleAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
    exact ⟨_, settleOne_same (f q List.mem_cons_self) (c q List.mem_cons_self), _,
      ih (fun q h => f q (List.mem_cons_of_mem _ h)) (fun q h => c q (List.mem_cons_of_mem _ h)), rfl, rfl⟩

theorem payAll_same {free : UInt64} {l : List Position} (c : ∀ q ∈ l, Current q) :
    (payAll free l).eval = .ok (free, l) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have d := (c q List.mem_cons_self).debt
    simp only [payAll, payOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq, d, least_right_zero,
      UInt64.sub_zero]
    refine ⟨_, ⟨_, collect_zero _, rfl⟩, _, ih fun q h => c q (List.mem_cons_of_mem _ h), rfl, ?_⟩
    rw [← d]

theorem fillLocks_same {free : UInt64} {l : List Position}
    (h : free = 0 ∨ ∀ q ∈ l, q.trader.cash = q.trader.mm) : fillLocks free l = (free, l) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have e : least free (excess q.trader.mm q.trader.cash) = 0 := by
      rcases h with h | h
      · rw [h, least_zero]
      · rw [h q List.mem_cons_self, show excess q.trader.mm q.trader.mm = 0 from
          eq_zero (by rw [excess_toNat]; omega), least_right_zero]
    simp only [fillLocks, e, UInt64.sub_zero, UInt64.add_zero]
    rw [ih (h.imp id fun h q hq => h q (List.mem_cons_of_mem _ hq))]

theorem upToDate_same {free : UInt64} {l : List Position} (f : ∀ q ∈ l, Fits q) (h : UpToDate free l) :
    (refreshAll free l).eval = .ok (free, l) := by
  simp only [refreshAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, settleAll_same f h.1, (), rfl, _, payAll_same h.1,
    fillLocks_same h.2⟩

/-- **Up to date means exactly: a refresh now would change nothing.** -/
theorem upToDate_iff {free : UInt64} {l : List Position} (f : ∀ q ∈ l, Fits q)
    (owed : ∀ q ∈ l, q.trader.unpaid.toNat ≤ q.pool.owed.toNat) :
    UpToDate free l ↔ (refreshAll free l).eval = .ok (free, l) :=
  ⟨upToDate_same f, refreshAll_upToDate owed⟩

/-- Refreshing twice does the same as refreshing once. -/
theorem refreshAll_twice {free free' : UInt64} {l r : List Position}
    (f : ∀ q ∈ r, Fits q) (owed : ∀ q ∈ l, q.trader.unpaid.toNat ≤ q.pool.owed.toNat)
    (h : (refreshAll free l).eval = .ok (free', r)) : (refreshAll free' r).eval = .ok (free', r) :=
  upToDate_same f (refreshAll_upToDate owed h)

end Percolator.Core.Proofs.Portfolio
