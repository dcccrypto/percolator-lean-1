import Percolator.Core.Proofs.PortfolioUpToDate
import Percolator.Core.Proofs.PortfolioClose

/-!
# How much is moved for one position, in plain numbers

`Portfolio.lean` and `Settle.lean` say that nothing is lost. Here every amount is given exactly, so that a promise can
name it: what the position gains or loses, what stays locked, what is paid, and what the market's money is afterwards.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.Portfolio
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Proofs.Settle

/-! ### The amounts, from the numbers before -/

/-- The unpaid gain with the result booked; and the loss that the unpaid gain does not cover. -/
def gain (k : UInt64) (p : Pool) (x : Trader) : Nat := (x.unpaid.toNat + booked k p x).toNat
def loss (k : UInt64) (p : Pool) (x : Trader) : Nat := (-(x.unpaid.toNat + booked k p x)).toNat

/-- The market's money after `paidIn` came in and `paid` went out. Lent insurance is given back first, and insurance is
    lent only for what the pool lacks. -/
structure Flows (p p' : Pool) (paidIn paid : Nat) : Prop where
  cash : p'.cash.toNat = p.cash.toNat + (paidIn - min paidIn p.lent.toNat) - paid
  insurance : p'.insurance.toNat + (paid - (p.cash.toNat + (paidIn - min paidIn p.lent.toNat))) =
    p.insurance.toNat + min paidIn p.lent.toNat
  lent : p'.lent.toNat + min paidIn p.lent.toNat =
    p.lent.toNat + (paid - (p.cash.toNat + (paidIn - min paidIn p.lent.toNat)))

theorem collect_flows {p p' : Pool} {money : UInt64} (h : (collect p money).eval = .ok p') :
    Flows p p' money.toNat 0 ∧ p'.owed = p.owed := by
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨ins, h1, cash, h2, rfl⟩ := h
  have e1 := (checkedAdd_exact h1).2.2
  have e2 := (checkedAdd_exact h2).2.2
  have m := least_toNat money p.lent
  have s1 := sub_toNat (a := money) (b := least money p.lent) (by omega)
  have s2 := sub_toNat (a := p.lent) (b := least money p.lent) (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, rfl⟩ <;> dsimp only
  all_goals omega

/-- Settling: the gain stays unpaid, the loss is paid from the position's own money. -/
theorem settle_exact {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (settle k p x).eval = .ok (p', x', debt)) :
    x'.unpaid.toNat = gain k p x ∧ x'.cash.toNat = x.cash.toNat - loss k p x ∧
    debt.toNat = loss k p x - x.cash.toNat ∧ Flows p p' (min (loss k p x) x.cash.toNat) 0 ∧
    p'.owed.toNat + x.unpaid.toNat = p.owed.toNat + gain k p x ∧ x'.units = x.units ∧ x'.entryK = k := by
  obtain ⟨got, lost, owed, hBooked, hOther, r1, r2, h3, h4, rfl, rfl⟩ := settle_split h
  clear h
  obtain ⟨flows, same⟩ := collect_flows h4
  unfold gain loss
  rw [hBooked]
  have a1 := add_toNat (a := x.unpaid) (b := got) (by omega)
  have a2 := add_toNat (a := p.owed) (b := got) (by omega)
  obtain ⟨l3, -, e3⟩ := checkedSub_exact h3
  have m1 := least_toNat lost (x.unpaid + got)
  have s1 := sub_toNat (a := lost) (b := least lost (x.unpaid + got)) (by omega)
  have s4 := sub_toNat (a := x.unpaid + got) (b := least lost (x.unpaid + got)) (by omega)
  generalize least lost (x.unpaid + got) = fromGains at *
  have m2 := least_toNat (lost - fromGains) x.cash
  have s2 := sub_toNat (a := lost - fromGains) (b := least (lost - fromGains) x.cash) (by omega)
  have s5 := sub_toNat (a := x.cash) (b := least (lost - fromGains) x.cash) (by omega)
  generalize least (lost - fromGains) x.cash = fromCash at *
  have amount : min (-((x.unpaid.toNat : Int) + (got.toNat - lost.toNat))).toNat x.cash.toNat = fromCash.toNat := by
    omega
  refine ⟨?_, ?_, ?_, amount ▸ ⟨flows.1, flows.2, flows.3⟩, ?_, rfl, rfl⟩
  · dsimp only
    omega
  · dsimp only
    omega
  · omega
  · rw [same]
    dsimp only
    omega

/-- What the market can pay now: its pool, and insurance up to the limit. -/
def fundsOf (t : Terms) (p : Pool) : Nat := p.cash.toNat +
  min p.insurance.toNat (min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 - p.lent.toNat)

/-- Paying gains: all of the gain, a part of it, or nothing. -/
theorem payGains_exact {inPart : Bool} {t : Terms} {p p' : Pool} {x x' : Trader} (h : (payGains inPart t p x).eval = .ok (p', x')) :
    let paid := if t.active = true ∧ p.owed.toNat ≤ fundsOf t p then x.unpaid.toNat
      else if t.active = true ∧ inPart = true then p.cash.toNat - (p.owed.toNat - x.unpaid.toNat) else 0
    x' = { x with cash := x'.cash, unpaid := x'.unpaid } ∧ x'.cash.toNat = x.cash.toNat + paid ∧
    x'.unpaid.toNat = x.unpaid.toNat - paid ∧ Flows p p' 0 paid ∧ p'.owed.toNat + paid = p.owed.toNat := by
  intro paid
  simp only [payGains, Impl.Settle.poolFunds, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨funds, ⟨limit, h1, h2⟩, ins, h3, owed, h4, cash, h5, rfl, rfl⟩ := h
  have b := p.insurance.toNat_lt
  have m := sub_toNat (a := most) (b := p.insurance) (by rw [most_toNat]; omega)
  rw [most_toNat] at m
  have l := least_toNat p.lent (most - p.insurance)
  have a := add_toNat (a := p.insurance) (b := least p.lent (most - p.insurance)) (by omega)
  have full : (p.insurance + least p.lent (most - p.insurance)).toNat =
      min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) := by omega
  have e1 := (bpsFloor_exact h1).2.1
  rw [full] at e1
  have e2 := (checkedAdd_exact h2).2.2
  rw [least_toNat, excess_toNat, e1] at e2
  have isFunds : funds.toNat = fundsOf t p := by
    rw [e2]
    rfl
  have same : (payable inPart t.active p funds x.unpaid).toNat = paid := by
    rw [payable_toNat, isFunds]
  have cashLe : p.cash.toNat ≤ fundsOf t p := by
    unfold fundsOf
    omega
  have le : paid ≤ x.unpaid.toNat := by
    simp only [paid]
    split
    · omega
    split
    · rename_i no a
      have : ¬ p.owed.toNat ≤ fundsOf t p := fun h => no ⟨a.1, h⟩
      omega
    · omega
  have enough : 0 < paid → p.owed.toNat ≤ funds.toNat ∨ paid ≤ p.cash.toNat := by
    intro _
    by_cases c : t.active = true ∧ p.owed.toNat ≤ fundsOf t p
    · exact .inl (isFunds ▸ c.2)
    · refine .inr ?_
      simp only [paid, ite_eq_right c]
      split
      · rename_i a
        have : ¬ p.owed.toNat ≤ fundsOf t p := fun h => c ⟨a.1, h⟩
        omega
      · omega
  generalize payable inPart t.active p funds x.unpaid = pays at *
  clear_value paid
  subst same
  have e3 := (checkedSub_exact h3)
  have e4 := (checkedSub_exact h4)
  have e5 := (checkedAdd_exact h5).2.2
  have m2 := least_toNat pays p.cash
  have s1 := sub_toNat (a := pays) (b := least pays p.cash) (by omega)
  have s2 := sub_toNat (a := p.cash) (b := least pays p.cash) (by omega)
  have s3 := sub_toNat (a := x.unpaid) (b := pays) le
  have room : p.lent.toNat + (pays.toNat - p.cash.toNat) < 2 ^ 64 := by
    have := p.lent.toNat_lt
    have := limit.toNat_lt
    by_cases none : pays.toNat = 0
    · omega
    · rcases enough (Nat.pos_of_ne_zero none) with h | h <;> omega
  have s4 := add_toNat (a := p.lent) (b := pays - least pays p.cash) (by omega)
  refine ⟨rfl, e5, s3, ⟨?_, ?_, ?_⟩, ?_⟩ <;> dsimp only
  all_goals omega

/-- Two flows, one after the other. Money never flows in and out for the same position. -/
theorem Flows.trans {p p1 p2 : Pool} {a b c d : Nat} (h : Flows p p1 a b) (h' : Flows p1 p2 c d)
    (_ : a + c = 0 ∨ b + d = 0) : Flows p p2 (a + c) (b + d) := by
  obtain ⟨c1, i1, l1⟩ := h
  obtain ⟨c2, i2, l2⟩ := h'
  exact ⟨by omega, by omega, by omega⟩

/-! ### One position -/

def gainOf (q : Position) : Nat := gain q.side.k q.pool q.trader
def lossOf (q : Position) : Nat := loss q.side.k q.pool q.trader
/-- The maintenance margin that the market asks for now, and the initial margin. -/
def needOf (q : Position) : Nat := marginNat q.terms q.side q.trader.units q.terms.mmBps
def openOf (q : Position) : Nat := marginNat q.terms q.side q.trader.units q.terms.imBps
/-- What stays locked of the position's own money, and what the loss needs from the free money. -/
def keptOf (q : Position) : Nat := min (q.trader.cash.toNat - lossOf q) (needOf q)
def debtOf (q : Position) : Nat := lossOf q - q.trader.cash.toNat
/-- The gain that is paid now. -/
def paidOf (q : Position) : Nat :=
  if q.terms.active = true ∧ q.pool.owed.toNat + gainOf q - q.trader.unpaid.toNat ≤ fundsOf q.terms q.pool then gainOf q
  else if q.terms.active = true then
    q.pool.cash.toNat - (q.pool.owed.toNat + gainOf q - q.trader.unpaid.toNat - gainOf q)
  else 0
def freedOf (q : Position) : Nat := q.trader.cash.toNat - lossOf q - keptOf q + paidOf q
/-- What the lock lacks up to the maintenance margin. -/
def lacksOf (q : Position) : Nat := needOf q - keptOf q

/-- `q'` is `q` after its result was booked: `paidIn` of the loss is paid, and `lock` is locked now. -/
structure BookedTo (q q' : Position) (paidIn lock : Nat) : Prop where
  flows : Flows q.pool q'.pool paidIn (paidOf q)
  owed : q'.pool.owed.toNat + q.trader.unpaid.toNat + paidOf q = q.pool.owed.toNat + gainOf q
  unpaid : q'.trader.unpaid.toNat = gainOf q - paidOf q
  lock : q'.trader.cash.toNat = lock
  mm : q'.trader.mm.toNat = needOf q
  im : q'.trader.im.toNat = openOf q
  index : q'.trader.entryK = q.side.k
  same : q'.terms = q.terms ∧ q'.side = q.side ∧ q'.rest = q.rest ∧ q'.trader.units = q.trader.units

theorem gain_or_loss (q : Position) : gainOf q = 0 ∨ lossOf q = 0 := by
  unfold gainOf lossOf gain loss
  omega

theorem paid_le (q : Position) : paidOf q ≤ gainOf q := by
  unfold paidOf
  split
  · omega
  split
  · rename_i no a
    have : q.pool.cash.toNat ≤ fundsOf q.terms q.pool := by
      unfold fundsOf
      omega
    have : ¬ q.pool.owed.toNat + gainOf q - q.trader.unpaid.toNat ≤ fundsOf q.terms q.pool := fun h => no ⟨a, h⟩
    omega
  · omega

theorem settleOne_exact {w w' : Purse} {q q' : Position} (h : (settleOne w q).eval = .ok (w', q')) :
    w'.free.toNat = w.free.toNat + freedOf q ∧ q'.debt.toNat = debtOf q ∧
    BookedTo q q' (min (lossOf q) q.trader.cash.toNat) (keptOf q) := by
  simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, debt⟩, h1, x2, h2, ⟨p2, x3⟩, h3, f1, h4, f2, h5, rfl, rfl⟩ := h
  dsimp only at *
  obtain ⟨unpaid, cash, isDebt, flows, owed, units, index⟩ := settle_exact h1
  obtain ⟨x2Is, mm, im⟩ := setMargins_ok h2
  obtain ⟨x3Is, got, left, flows', owed'⟩ := payGains_exact h3
  have sameCash : x2.cash = x1.cash := by rw [x2Is]
  have sameUnpaid : x2.unpaid = x1.unpaid := by rw [x2Is]
  have paid : (if q.terms.active = true ∧ p1.owed.toNat ≤ fundsOf q.terms p1 then x2.unpaid.toNat
      else if q.terms.active = true ∧ true = true then p1.cash.toNat - (p1.owed.toNat - x2.unpaid.toNat) else 0) =
      paidOf q := by
    rw [sameUnpaid, unpaid]
    change (if _ then gainOf q else if _ then p1.cash.toNat - (p1.owed.toNat - gainOf q) else 0) = _
    simp only [and_true]
    have cashLe (p : Pool) : p.cash.toNat ≤ fundsOf q.terms p := by
      unfold fundsOf
      omega
    rcases gain_or_loss q with none | none
    · have z : paidOf q = 0 := by have := paid_le q; omega
      rw [z, none]
      split
      · rfl
      split
      · rename_i no a
        have : ¬ p1.owed.toNat ≤ fundsOf q.terms p1 := fun h => no ⟨a, h⟩
        have := cashLe p1
        exact Nat.sub_eq_zero_of_le (by omega)
      · rfl
    · obtain ⟨c1, i1, l1⟩ := flows
      change lossOf q = 0 at none
      change p1.cash.toNat = q.pool.cash.toNat + (min (lossOf q) _ - _) - 0 at c1
      change _ = _ + min (min (lossOf q) _) _ at i1
      change _ + min (min (lossOf q) _) _ = _ at l1
      rw [none] at c1 i1 l1
      have pool : p1.cash.toNat = q.pool.cash.toNat := by omega
      have still : fundsOf q.terms p1 = fundsOf q.terms q.pool := by
        unfold fundsOf
        rw [pool, show p1.insurance.toNat = q.pool.insurance.toNat by omega,
          show p1.lent.toNat = q.pool.lent.toNat by omega]
      have here : p1.owed.toNat = q.pool.owed.toNat + gainOf q - q.trader.unpaid.toNat := by
        change _ = _ + gainOf q at owed
        omega
      rw [still, here, pool]
      rfl
  dsimp only at got left flows' owed'
  rw [paid] at got left flows' owed'
  have need : x2.mm.toNat = needOf q := mm.trans (by rw [units]; rfl)
  have l := least_toNat x2.cash x2.mm
  have s := sub_toNat (a := x2.cash) (b := least x2.cash x2.mm) (by omega)
  have a4 := (checkedAdd_exact h4).2.2
  have a5 := (checkedAdd_exact h5).2.2
  have z := zero_toNat
  have kept : keptOf q = (least x2.cash x2.mm).toNat := by
    rw [l, need, sameCash, cash]
    rfl
  have p := paid_le q
  change _ = _ - lossOf q at cash
  refine ⟨?_, isDebt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩ <;> try dsimp only
  · unfold freedOf
    rw [kept, ← cash, ← sameCash]
    omega
  · have both := flows.trans flows' (by
      change min (lossOf q) _ + 0 = 0 ∨ 0 + paidOf q = 0
      rcases gain_or_loss q with none | none <;> omega)
    rw [Nat.add_zero, Nat.zero_add] at both
    exact both
  · change _ = _ + gainOf q at owed
    omega
  · rw [left, sameUnpaid, unpaid]
    rfl
  · exact kept.symm
  · rw [x3Is]
    exact need
  · rw [x3Is]
    exact im.trans (by rw [units]; rfl)
  · rw [x3Is, x2Is]
    exact index
  · rw [x3Is, x2Is]
    exact units

/-- Paying `money` of the debt of a position that was booked. -/
theorem payOne_exact {free free' : UInt64} {q0 q q' : Position} {lock : Nat}
    (b : BookedTo q0 q (min (lossOf q0) q0.trader.cash.toNat) lock) (owes : q.debt.toNat = debtOf q0)
    (h : (payOne free q).eval = .ok (free', q')) :
    free'.toNat = free.toNat - debtOf q0 ∧ q'.debt.toNat = debtOf q0 - free.toNat ∧
    BookedTo q0 q' (min (lossOf q0) q0.trader.cash.toNat + min free.toNat (debtOf q0)) lock := by
  obtain ⟨left, debt, paid, same⟩ := payOne_ok h
  obtain ⟨flows, owed⟩ := collect_flows paid
  have m := least_toNat free q.debt
  rw [owes] at left debt m
  rw [m] at flows
  refine ⟨left, debt, ?_⟩
  obtain ⟨f, o, u, l, mm, im, k, s⟩ := b
  rw [same]
  refine ⟨?_, ?_, u, l, mm, im, k, s⟩ <;> dsimp only
  · have both := f.trans flows (by
      have := paid_le q0
      have := gain_or_loss q0
      unfold debtOf
      omega)
    rwa [Nat.add_zero] at both
  · rw [owed]
    exact o

/-! ### The whole list -/

def total (f : Position → Nat) (l : List Position) : Nat := (l.map f).sum

theorem total_cons (f : Position → Nat) (q : Position) (l : List Position) : total f (q :: l) = f q + total f l := rfl

theorem settleAll_exact {l : List Position} : ∀ {w w' : Purse} {s : List Position},
    (settleAll w l).eval = .ok (w', s) → w'.free.toNat = w.free.toNat + total freedOf l ∧
    ∃ same : s.length = l.length, ∀ (i : Nat) (hi : i < l.length), s[i].debt.toNat = debtOf l[i] ∧
      BookedTo l[i] s[i] (min (lossOf l[i]) l[i].trader.cash.toNat) (keptOf l[i]) := by
  induction l with
  | nil =>
    intro w w' s h
    simp only [settleAll] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons q l ih =>
    intro w w' s h
    simp only [settleAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨w1, q1⟩, h1, ⟨w2, r⟩, h2, rfl, rfl⟩ := h
    obtain ⟨free, debt, booked⟩ := settleOne_exact h1
    obtain ⟨frees, same, each⟩ := ih h2
    refine ⟨?_, congrArg (· + 1) same, fun i hi => ?_⟩
    · rw [total_cons]
      dsimp only at *
      omega
    · cases i with
      | zero => exact ⟨debt, booked⟩
      | succ i => exact each i (Nat.lt_of_succ_lt_succ hi)

/-- Each debt is paid from what the debts before it left. -/
theorem payAll_exact {s : List Position} : ∀ {free free' : UInt64} {t : List Position},
    (payAll free s).eval = .ok (free', t) → free'.toNat = free.toNat - debts s ∧
    ∃ same : t.length = s.length, ∀ (i : Nat) (hi : i < s.length), ∃ now next : UInt64,
      now.toNat = free.toNat - debts (s.take i) ∧ (payOne now s[i]).eval = .ok (next, t[i]) := by
  induction s with
  | nil =>
    intro free free' t h
    simp only [payAll] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons q s ih =>
    intro free free' t h
    simp only [payAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨f1, q1⟩, h1, ⟨f2, r⟩, h2, rfl, rfl⟩ := h
    have left := (payOne_ok h1).1
    obtain ⟨frees, same, each⟩ := ih h2
    dsimp only at *
    refine ⟨?_, congrArg (· + 1) same, fun i hi => ?_⟩
    · simp only [debts, List.map_cons, List.sum_cons] at frees ⊢
      omega
    · cases i with
      | zero => exact ⟨free, f1, by simp [debts], h1⟩
      | succ i =>
        obtain ⟨now, next, isNow, one⟩ := each i (Nat.lt_of_succ_lt_succ hi)
        refine ⟨now, next, ?_, one⟩
        simp only [debts, List.take_succ_cons, List.map_cons, List.sum_cons] at isNow ⊢
        omega

theorem fillLocks_exact {t : List Position} : ∀ {free : UInt64}, (∀ q ∈ t, q.trader.cash.toNat ≤ q.trader.mm.toNat) →
    ∃ same : (fillLocks free t).2.length = t.length, ∀ (i : Nat) (hi : i < t.length), ∃ cash : UInt64,
      (fillLocks free t).2[i] = { t[i] with trader := { t[i].trader with cash } } ∧
      cash.toNat = t[i].trader.cash.toNat +
        min (t[i].trader.mm.toNat - t[i].trader.cash.toNat) (free.toNat - lacking (t.take i)) := by
  induction t with
  | nil => exact fun _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons q t ih =>
    intro free fits
    have m := least_toNat free (excess q.trader.mm q.trader.cash)
    rw [excess_toNat] at m
    have s := sub_toNat (a := free) (b := least free (excess q.trader.mm q.trader.cash)) (by omega)
    obtain ⟨same, each⟩ := ih (free := free - least free (excess q.trader.mm q.trader.cash))
      fun x hx => fits x (List.mem_cons_of_mem _ hx)
    refine ⟨congrArg (· + 1) same, fun i hi => ?_⟩
    cases i with
    | zero =>
      have fit := fits q List.mem_cons_self
      have := q.trader.mm.toNat_lt
      refine ⟨q.trader.cash + least free (excess q.trader.mm q.trader.cash), rfl, ?_⟩
      rw [add_toNat (by omega), m]
      simp only [List.getElem_cons_zero, lacking, List.take_zero, List.map_nil, List.sum_nil]
      omega
    | succ i =>
      obtain ⟨cash, is, amount⟩ := each i (Nat.lt_of_succ_lt_succ hi)
      refine ⟨cash, is, ?_⟩
      simp only [List.getElem_cons_succ, lacking, List.take_succ_cons, List.map_cons, List.sum_cons] at amount ⊢
      omega

/-- The free money: what was free, what no position needs any more, and the gains that are paid now. -/
def freeOf (free : UInt64) (l : List Position) : Nat := free.toNat + total freedOf l
/-- The part of the `i`-th loss that nobody pays, if the free money pays the debts in the order of the list. -/
def missingOf (free : UInt64) (l : List Position) (i : Nat) (hi : i < l.length) : Nat :=
  debtOf l[i] - (freeOf free l - total debtOf (l.take i))

theorem total_eq {f g : Position → Nat} {l r : List Position} (same : r.length = l.length)
    (each : ∀ (i : Nat) (hi : i < l.length), f r[i] = g l[i]) (n : Nat) : total f (r.take n) = total g (l.take n) := by
  have lists : r.map f = l.map g := List.ext_getElem (by simp [same]) fun i h _ => by
    rw [List.getElem_map, List.getElem_map]
    exact each i (by simpa [same] using h)
  unfold total
  rw [List.map_take, List.map_take, lists]

/-- Nothing is missing if the free money covers all debts. -/
theorem missing_none {free : UInt64} {l : List Position} (enough : total debtOf l ≤ freeOf free l) (i : Nat)
    (hi : i < l.length) : missingOf free l i hi = 0 := by
  have parts := congrArg (total debtOf) (List.take_append_drop i l)
  rw [List.drop_eq_getElem_cons hi] at parts
  unfold total at parts
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at parts
  unfold missingOf total at *
  omega

/-- If the free money does not cover all debts, a part of some debt is missing. -/
theorem missing_some {free : UInt64} {l : List Position} (short : freeOf free l < total debtOf l) :
    ∃ (i : Nat) (hi : i < l.length), 0 < missingOf free l i hi := by
  refine Classical.byContradiction fun none => ?_
  have covered : ∀ n ≤ l.length, total debtOf (l.take n) ≤ freeOf free l := by
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro le
      have before := ih (Nat.le_of_succ_le le)
      have here : missingOf free l n le = 0 := Nat.eq_zero_of_not_pos fun h => none ⟨n, le, h⟩
      unfold missingOf at here
      unfold total at *
      rw [List.take_succ_eq_append_getElem le, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  have all := covered l.length (Nat.le_refl _)
  rw [List.take_length] at all
  omega

/-- After settling and paying, for every position. -/
theorem paid_exact {free free' : UInt64} {l s t : List Position} {w : Purse}
    (h1 : (settleAll ⟨free, 0⟩ l).eval = .ok (w, s)) (h2 : (payAll w.free s).eval = .ok (free', t)) :
    w.free.toNat = freeOf free l ∧ debts s = total debtOf l ∧ free'.toNat = freeOf free l - total debtOf l ∧
    ∃ same : t.length = l.length, ∀ (i : Nat) (hi : i < l.length), t[i].debt.toNat = missingOf free l i hi ∧
      BookedTo l[i] t[i] (lossOf l[i] - missingOf free l i hi) (keptOf l[i]) := by
  obtain ⟨isFree, len1, settled⟩ := settleAll_exact h1
  obtain ⟨left, len2, paid⟩ := payAll_exact h2
  have owes (n : Nat) : debts (s.take n) = total debtOf (l.take n) :=
    total_eq (f := (·.debt.toNat)) len1 (fun i hi => (settled i hi).1) n
  have all := owes l.length
  rw [List.take_length, ← len1, List.take_length] at all
  refine ⟨isFree, all, ?_, len2.trans len1, fun i hi => ?_⟩
  · rw [left, all, isFree]
    rfl
  · obtain ⟨debt, booked⟩ := settled i hi
    obtain ⟨now, next, isNow, one⟩ := paid i (len1 ▸ hi)
    obtain ⟨-, rest, done⟩ := payOne_exact booked debt one
    rw [owes, isFree] at isNow
    have missing : debtOf l[i] - now.toNat = missingOf free l i hi := by
      rw [isNow]
      rfl
    refine ⟨rest.trans missing, ?_⟩
    have amount : min (lossOf l[i]) l[i].trader.cash.toNat + min now.toNat (debtOf l[i]) =
        lossOf l[i] - missingOf free l i hi := by
      rw [← missing]
      unfold debtOf
      omega
    exact amount ▸ done

/-- What the buffer pays for the part of a debt that is missing when a position is closed. -/
theorem close_exact {q q' : Position} (h : (close q).eval = .ok q') :
    let paid := min q.debt.toNat q.rest.buffer.toNat
    Flows q.pool q'.pool paid 0 ∧ q'.pool.owed = q.pool.owed ∧ q'.rest.buffer.toNat + paid = q.rest.buffer.toNat := by
  simp only [close, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨_, -, p, h1, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  obtain ⟨flows, owed⟩ := collect_flows h1
  have m := least_toNat q.debt q.rest.buffer
  have s := sub_toNat (a := q.rest.buffer) (b := least q.debt q.rest.buffer) (by omega)
  refine ⟨m ▸ flows, owed, ?_⟩
  dsimp only
  omega

/-- The same for a position that may still have something: it has no debt, or no locked money. -/
theorem closeNow_exact {q q' : Position} (one : q.debt.toNat = 0 ∨ q.trader.cash.toNat = 0)
    (h : (closeNow q).eval = .ok q') :
    let paid := min q.debt.toNat q.rest.buffer.toNat
    Flows q.pool q'.pool paid 0 ∧ q'.pool.owed = q.pool.owed ∧
    q'.rest.buffer.toNat + paid = q.rest.buffer.toNat + q.trader.cash.toNat := by
  simp only [closeNow, Scalar.eval_ok_bind] at h
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨is, more⟩ := giveUp_ok h1
  obtain ⟨flows, owed, buffer⟩ := close_exact h2
  have debt : g.debt = q.debt := by rw [is]
  have pool : g.pool = q.pool := by rw [is]
  have same : min g.debt.toNat g.rest.buffer.toNat = min q.debt.toNat q.rest.buffer.toNat := by
    rw [debt, more]
    omega
  rw [same, pool] at flows
  rw [pool] at owed
  exact ⟨flows, owed, by omega⟩

/-- **The refresh in plain numbers.** All debts are paid. What is left fills the locks in the order of the list. -/
theorem refreshAll_exact {free free' : UInt64} {l r : List Position} (h : (refreshAll free l).eval = .ok (free', r)) :
    let spare := freeOf free l - total debtOf l
    total debtOf l ≤ freeOf free l ∧ free'.toNat = spare - total lacksOf l ∧
    ∃ same : r.length = l.length, ∀ (i : Nat) (hi : i < l.length), r[i].debt.toNat = 0 ∧
      BookedTo l[i] r[i] (lossOf l[i]) (keptOf l[i] + min (lacksOf l[i]) (spare - total lacksOf (l.take i))) := by
  intro spare
  simp only [refreshAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨w, s⟩, h1, u, h2, ⟨f, t⟩, h3, h4⟩ := h
  have cover := (covered h2).1
  have exact := settleAll_debts h1
  have limit := (covered h2).2
  have z := zero_toNat
  dsimp only at *
  obtain ⟨isFree, owes, left, len, each⟩ := paid_exact h1 h3
  have enough : total debtOf l ≤ freeOf free l := by omega
  have fits : ∀ q ∈ t, q.trader.cash.toNat ≤ q.trader.mm.toNat := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    obtain ⟨-, b⟩ := each i (len ▸ hi)
    rw [b.lock, b.mm]
    exact Nat.min_le_right ..
  have lacks (n : Nat) : lacking (t.take n) = total lacksOf (l.take n) :=
    total_eq (f := fun q => q.trader.mm.toNat - q.trader.cash.toNat) len (fun i hi => by
      obtain ⟨-, b⟩ := each i hi
      rw [b.lock, b.mm]
      rfl) n
  have all := lacks l.length
  rw [List.take_length, ← len, List.take_length] at all
  obtain rfl : (fillLocks f t).1 = free' := congrArg Prod.fst h4
  obtain rfl : (fillLocks f t).2 = r := congrArg Prod.snd h4
  obtain ⟨filled, locks⟩ := fillLocks_exact (free := f) fits
  have rest := (fillLocks_ok t f).1
  refine ⟨enough, by rw [rest, left, all], filled.trans len, fun i hi => ?_⟩
  obtain ⟨debt, b⟩ := each i hi
  obtain ⟨cash, is, amount⟩ := locks i (len ▸ hi)
  rw [missing_none enough i hi] at debt b
  obtain ⟨flows, owed, unpaid, lock, mm, im, index, same⟩ := b
  dsimp only at is
  rw [is]
  refine ⟨debt, flows, owed, unpaid, ?_, mm, im, index, same⟩
  rw [amount, lock, mm, left, lacks]
  rfl

/-- **Closing in plain numbers.** The debts take all free money. A position with a missing part and a spent one are
    closed, every other one is as `paid_exact` says. -/
theorem closeAll_exact {free free' : UInt64} {l r : List Position} (h : (closeAll free l).eval = .ok (free', r)) :
    freeOf free l ≤ total debtOf l ∧ free' = 0 ∧ ∃ same : r.length = l.length, ∀ (i : Nat) (hi : i < l.length),
      ∃ q : Position, q.debt.toNat = missingOf free l i hi ∧
        BookedTo l[i] q (lossOf l[i] - missingOf free l i hi) (keptOf l[i]) ∧
        (closes q = false → r[i] = q) ∧ (closes q = true → (closeNow q).eval = .ok r[i]) := by
  obtain ⟨none, w, s, t, h1, h2, -, broke, h3⟩ := closeAll_ok h
  obtain ⟨isFree, owes, left, len, each⟩ := paid_exact h1 h2
  obtain ⟨len', closed⟩ := closeBroke_ok h3
  refine ⟨by omega, none, len'.trans len, fun i hi => ?_⟩
  · obtain ⟨debt, b⟩ := each i hi
    obtain ⟨stays, closes⟩ := closed i (len ▸ hi)
    exact ⟨t[i], debt, b, stays, closes⟩

end Percolator.Core.Proofs.Portfolio
