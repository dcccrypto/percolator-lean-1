import Percolator.Core.Proofs.TradeBatch
import Percolator.Core.Proofs.TradeFillKeeps
import Percolator.Core.Proofs.TradePurseWorks
import Percolator.Core.Proofs.TradeEffects

/-! # A trade over several markets that both can afford is never refused (Op 23, on the calculation)

`batch_works`: if every fill works by itself, and both traders can pay for all fills together, the whole trade works.
Everything that a trader has to pay is known before the trade (`Share`). Of unpaid gains only the part counts that the
market can pay before the trade, and only towards the initial margins.

That one fill works, with the margins and the cost known beforehand, is a hypothesis here (`Deal.Works`).
`TradeManyWorks` proves it. -/
namespace Percolator.Core.Proofs.TradeBatch

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradePurse
open Percolator.Core.Proofs.TradeFillKeeps (Kept fill_keeps)
open Percolator.Core.Proofs.TradeWorks (lossOf)
open Percolator.Core.Proofs.TradeReduces (asTrader)

/-- What one fill means for one trader. All of it is known before the trade. -/
structure Share where
  /-- His position in this market before, and what he has lost there since it was last settled. -/
  (old : Position) (loss : Nat)
  /-- What the margins of the position that the fill leaves are at most. -/
  (mm im : Nat)
  /-- What he gets for the price, and what the fill costs him in all: negative if he gets more than he pays. -/
  (gets : Nat) (cost : Int)
  /-- What his unpaid gain counts towards the initial margins, told before the fill. -/
  credit : Nat
  /-- They need initial margin: they open or take over contracts, or pay a price outside the band. -/
  needs : Bool

/-- One fill of the list, with what it means for both. -/
structure Deal where
  (offer : Offer) (taker lp : Share)

/-- The loss that is not settled yet of a trader who holds `x` in this market. -/
def Offer.lossOf (f : Offer) (x : Position) : Nat :=
  TradeWorks.lossOf (pick x.long f.book.long.k f.book.short.k) f.book.pool (asTrader x)

/-- The fill left this position and these numbers, as it was known before. -/
structure AsKnown (w : Share) (y : Position) (n : Tally) : Prop where
  mm : y.mm.toNat ≤ w.mm ∧ y.mm.toNat ≤ 2 ^ 57
  im : y.im.toNat ≤ w.im ∧ y.im.toNat ≤ 2 ^ 57
  gets : n.gets.toNat = w.gets
  cost : (n.pays.toNat : Int) - n.gets.toNat = w.cost
  needs : n.needsInitial = w.needs

/-- What the unpaid gain of a position counts after its fill. -/
def Result.credit (r : Result) (f : Offer) (x : Position) : Scalar UInt64 :=
  Impl.Settle.credit f.terms.toTerms r.book.pool x.unpaid

/-- **The credit that the check of a trader gets**: what he has in other markets, and what his gains in the traded
    markets count after the fills. `side` is his position in a result. -/
def credits (side : Result → Position) (other : UInt64) : List (Offer × Result) → Scalar UInt64
  | [] => return other
  | (f, r) :: rs => do
    let c ← r.credit f (side r)
    let sum ← checkedAdd other c
    credits side sum rs

/-- The credit `c` after the fill, with what stays of the money of this position, is worth what was told before. -/
def Counted (w : Share) (x y : Position) (n : Tally) (c : UInt64) : Prop :=
  w.credit + x.lock.toNat + n.debt.toNat ≤ n.freed.toNat + y.lock.toNat + w.loss + c.toNat

/-- **This fill works by itself**, in its own market, and does what was known before. -/
structure Deal.Works (d : Deal) : Prop where
  taker : d.taker.old = d.offer.x ∧ d.taker.loss = d.offer.lossOf d.offer.x
  lp : d.lp.old = d.offer.y ∧ d.lp.loss = d.offer.lossOf d.offer.y
  runs : ∃ r c k, d.offer.run.eval = .ok r ∧ AsKnown d.taker r.x r.taker ∧ AsKnown d.lp r.y r.lp ∧
    ((r.credit d.offer r.x).eval = .ok c ∧ Counted d.taker d.offer.x r.x r.taker c) ∧
    ((r.credit d.offer r.y).eval = .ok k ∧ Counted d.lp d.offer.y r.y r.lp k) ∧
    c.toNat ≤ r.book.pool.cash.toNat + r.book.pool.crossMarginBuffer.toNat ∧
    k.toNat ≤ r.book.pool.cash.toNat + r.book.pool.crossMarginBuffer.toNat

/-- One number of every fill, added up. -/
def sumOf (l : List Share) (f : Share → Nat) : Nat := (l.map f).sum

theorem sumOf_cons (w : Share) (l : List Share) (f : Share → Nat) : sumOf (w :: l) f = f w + sumOf l f := rfl

/-- **One trader can pay for all fills together.** `other` is what his unpaid gains in other markets count. -/
structure CanPay (p : Purse) (l : List Share) (young : Bool) (other : UInt64) : Prop where
  /-- The sums of the portfolio contain the traded positions, and nothing is added up yet. -/
  parts : sumOf l (·.old.lock.toNat) ≤ p.locked.toNat ∧ sumOf l (·.old.mm.toNat) ≤ p.allMm.toNat ∧
    sumOf l (·.old.im.toNat) ≤ p.allIm.toNat
  small : p.allMm.toNat ≤ 2 ^ 62 ∧ p.allIm.toNat ≤ 2 ^ 62
  start : p.sum = ⟨0, 0, 0, 0, false⟩
  /-- The free money covers what the locks do not cover of each loss. A lock does not help in another market. -/
  losses : sumOf l (fun w => w.loss - w.old.lock.toNat) ≤ p.free.toNat
  /-- Only who needs initial margin, or pays on balance, needs young prices and full locks; initial margin only the
      first. -/
  afford : (∃ w ∈ l, w.needs = true) ∨ 0 < (l.map (·.cost)).sum → young = true ∧
    -- the locks of the positions that are not traded are full
    p.allMm.toNat + sumOf l (·.old.lock.toNat) = p.locked.toNat + sumOf l (·.old.mm.toNat) ∧
    (sumOf l (·.loss) : Int) + (l.map (·.cost)).sum + sumOf l (·.mm) ≤
      p.free.toNat + sumOf l (·.old.lock.toNat) ∧
    ((∃ w ∈ l, w.needs = true) → (sumOf l (·.loss) : Int) + (l.map (·.cost)).sum + sumOf l (·.im) + p.allIm.toNat ≤
      p.free.toNat + p.locked.toNat + sumOf l (·.old.im.toNat) + other.toNat + sumOf l (·.credit))

/-- One trader's side of one fill, before and after. -/
structure Went (w : Share) (x : Fill) : Prop where
  old : x.old = w.old
  kept : Kept w.loss x.old x.new x.tally
  known : AsKnown w x.new x.tally

/-- What was known of each fill, added up. -/
structure Sums (l : List Share) (rs : List Fill) : Prop where
  lock : total rs (·.old.lock) = sumOf l (·.old.lock.toNat)
  oldMm : total rs (·.old.mm) = sumOf l (·.old.mm.toNat)
  oldIm : total rs (·.old.im) = sumOf l (·.old.im.toNat)
  mm : total rs (·.new.mm) ≤ sumOf l (·.mm) ∧ total rs (·.new.mm) ≤ l.length * 2 ^ 57
  im : total rs (·.new.im) ≤ sumOf l (·.im) ∧ total rs (·.new.im) ≤ l.length * 2 ^ 57
  debt : total rs (·.tally.debt) = sumOf l (fun w => w.loss - w.old.lock.toNat)
  gets : total rs (·.tally.gets) = sumOf l (·.gets)
  cost : (total rs (·.tally.pays) : Int) - total rs (·.tally.gets) = (l.map (·.cost)).sum
  kept : total rs (·.old.lock) + total rs (·.tally.debt) ≤
    total rs (·.tally.freed) + total rs (·.new.lock) + sumOf l (·.loss)
  needs : (∃ x ∈ rs, x.tally.needsInitial = true) → ∃ w ∈ l, w.needs = true
  locks : ∀ x ∈ rs, x.new.lock.toNat ≤ x.old.lock.toNat ∧ x.new.lock.toNat ≤ x.new.mm.toNat

theorem sums {α : Type} {f : α → Share} {g : α → Fill} {l : List α} (each : ∀ d ∈ l, Went (f d) (g d)) :
    Sums (l.map f) (l.map g) := by
  induction l with
  | nil =>
    refine ⟨rfl, rfl, rfl, ⟨Nat.le_refl _, Nat.zero_le _⟩, ⟨Nat.le_refl _, Nat.zero_le _⟩, rfl, rfl, rfl,
      Nat.le_refl _, ?_, ?_⟩
    · exact fun ⟨_, h, _⟩ => absurd h List.not_mem_nil
    · exact fun _ h => absurd h List.not_mem_nil
  | cons d l ih =>
    have s := ih fun x hx => each x (List.mem_cons_of_mem _ hx)
    obtain ⟨old, ⟨k1, k2, k3⟩, ⟨m1, m2⟩, ⟨i1, i2⟩, g1, c1, a1⟩ := each d List.mem_cons_self
    obtain ⟨h1, h2, h3, ⟨h4, h5⟩, ⟨h6, h7⟩, h8, h9, h10, h11, h12, h13⟩ := s
    rw [old] at k1 k2 k3
    constructor
    case needs =>
      rintro ⟨x, hx, yes⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨f d, List.mem_cons_self, a1 ▸ yes⟩
      · obtain ⟨w, hw, yes⟩ := h12 ⟨x, hx, yes⟩
        exact ⟨w, List.mem_cons_of_mem _ hw, yes⟩
    case locks =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [old]
        exact k3
      · exact h13 x hx
    all_goals simp only [sumOf_cons, List.map_cons, total_cons, List.sum_cons, List.length_cons, old]
    all_goals omega

/-- One trader passes the money checks if he can pay and his money fits in 64 bits. -/
theorem pays {p : Purse} {l : List Share} {rs : List Fill} {young : Bool} {other credit : UInt64}
    (can : CanPay p l young other) (s : Sums l rs) (few : l.length ≤ 8)
    (worth : total rs (·.old.lock) + total rs (·.tally.debt) + (other.toNat + sumOf l (·.credit)) ≤
      total rs (·.tally.freed) + total rs (·.new.lock) + sumOf l (·.loss) + credit.toNat ∨
      credit = Impl.Settle.most)
    (money : p.free.toNat + p.locked.toNat + total rs (·.tally.freed) + total rs (·.new.lock) +
      sumOf l (·.gets) < 2 ^ 64 + total rs (·.tally.debt) + total rs (·.old.lock)) :
    ∃ p1 p2, (addAll p rs).eval = .ok p1 ∧ p1.settled.eval = .ok p2 ∧
      ((topAll p2 (rs.map (·.new))).1.check young credit).eval = .ok () ∧
      total rs (·.old.lock) + total rs (·.tally.debt) + total rs (·.tally.pays) ≤
        p.free.toNat + p.locked.toNat + total rs (·.tally.freed) + total rs (·.tally.gets) := by
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, start, losses, afford⟩ := can
  obtain ⟨h1, h2, h3, ⟨h4, h5⟩, ⟨h6, h7⟩, h8, h9, h10, h11, h12, h13⟩ := s
  have within : Within p rs :=
    ⟨by omega, by omega, by omega, fun x hx => (h13 x hx).1, by omega, by omega⟩
  obtain ⟨p1, p2, add, settled, checked⟩ := affords_works (lost := sumOf l (·.loss)) (young := young)
    (credit := credit) within start (fun x hx => (h13 x hx).2) h11 worth (by omega) (by omega) fun more => by
      obtain ⟨yes, a1, a2, a3⟩ := afford (more.imp h12 fun h => by omega)
      refine ⟨yes, by omega, by omega, fun need => ?_⟩
      have := a3 (h12 need)
      omega
  refine ⟨p1, p2, add, settled, checked, ?_⟩
  have sums := (addAll_iff within).mp add
  have left := (settled_iff.mp settled).2.2.2.2
  have z : (0 : UInt64).toNat = 0 := rfl
  have f := congrArg UInt64.toNat sums.free
  have d := sums.debt
  have fr := sums.freed
  have g := sums.gets
  have py := sums.pays
  simp only [start, z, Nat.zero_add] at d fr g py
  omega

theorem plus_toNat (x y : UInt64) : (Impl.Settle.plus x y).toNat = min (x.toNat + y.toNat) (2 ^ 64 - 1) := by
  have top : Impl.Settle.most.toNat = 2 ^ 64 - 1 := rfl
  have := x.toNat_lt
  have s := Settle.sub_toNat (a := Impl.Settle.most) (b := x) (by omega)
  have l := Settle.least_toNat y (Impl.Settle.most - x)
  unfold Impl.Settle.plus
  rw [Settle.add_toNat (by omega)]
  omega

/-- If the credit of every fill can be computed and all of them fit, so does the sum. -/
theorem credits_works {side : Result → Position} {α : Type} {f : α → Offer × Result} {g : α → UInt64} {rs : List α}
    (each : ∀ x ∈ rs, ((f x).2.credit (f x).1 (side (f x).2)).eval = .ok (g x)) (other : UInt64)
    (fits : other.toNat + (rs.map fun x => (g x).toNat).sum < 2 ^ 64) :
    ∃ c, (credits side other (rs.map f)).eval = .ok c ∧
      c.toNat = other.toNat + (rs.map fun x => (g x).toNat).sum := by
  induction rs generalizing other with
  | nil => exact ⟨other, rfl, by simp⟩
  | cons x rs ih =>
    rw [List.map_cons, List.sum_cons] at fits
    have one : other.toNat + (g x).toNat < 2 ^ 64 := by omega
    have e : (other + g x).toNat = other.toNat + (g x).toNat := Settle.add_toNat one
    obtain ⟨c, h, value⟩ := ih (fun y hy => each y (List.mem_cons_of_mem _ hy)) (other + g x) (by rw [e]; omega)
    refine ⟨c, Scalar.eval_ok_bind.mpr ⟨g x, each x List.mem_cons_self, Scalar.eval_ok_bind.mpr
      ⟨other + g x, (checkedAdd_eval_ok_iff ..).mpr ⟨one, rfl, e⟩, h⟩⟩, ?_⟩
    rw [value, e, List.map_cons, List.sum_cons]
    omega

theorem sum_below {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, le => by
    have one := le a List.mem_cons_self
    have rest := sum_below (l := l) fun x m => le x (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- What was told of the credits before the trade, added up. -/
theorem counted {α : Type} {f : α → Share} {g : α → Fill} {c : α → UInt64} {rs : List α}
    (each : ∀ x ∈ rs, Counted (f x) (g x).old (g x).new (g x).tally (c x)) :
    sumOf (rs.map f) (·.credit) + total (rs.map g) (·.old.lock) + total (rs.map g) (·.tally.debt) ≤
      total (rs.map g) (·.tally.freed) + total (rs.map g) (·.new.lock) + sumOf (rs.map f) (·.loss) +
        (rs.map fun x => (c x).toNat).sum := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons x rs ih =>
    have h := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
    have one := each x List.mem_cons_self
    unfold Counted at one
    simp only [List.map_cons, sumOf_cons, total_cons, List.sum_cons]
    omega

/-- What both traders and the traded markets hold together, and what the prices move between the two. -/
def allMoney (p q : Purse) (l : List Deal) : Nat :=
  (l.map fun d => d.offer.book.pool.crossMarginBuffer.toNat + d.offer.book.pool.cash.toNat).sum +
    p.free.toNat + p.locked.toNat + q.free.toNat + q.locked.toNat +
    sumOf (l.map (·.taker)) (·.gets) + sumOf (l.map (·.lp)) (·.gets)

theorem run_keeps {f : Offer} {r : Result} (h : f.run.eval = .ok r) :
    Kept (f.lossOf f.x) f.x r.x r.taker ∧ Kept (f.lossOf f.y) f.y r.y r.lp ∧
    r.taker.freed.toNat + r.x.lock.toNat + r.lp.freed.toNat + r.y.lock.toNat ≤
      f.book.pool.crossMarginBuffer.toNat + f.book.pool.cash.toNat + f.x.lock.toNat + r.taker.debt.toNat +
        f.y.lock.toNat + r.lp.debt.toNat := by
  have done := run_ok h
  cases e : f.buys
  · rw [e] at done
    obtain ⟨a, b, c⟩ := fill_keeps done
    exact ⟨b, a, by omega⟩
  · rw [e] at done
    exact fill_keeps done

/-- One fill makes no money: what the market and the two traders have is what they had. -/
theorem run_conserves {f : Offer} {r : Result} (h : f.run.eval = .ok r) :
    r.book.pool.cash.toNat + r.book.pool.crossMarginBuffer.toNat + r.book.fees.toNat + r.x.lock.toNat +
        r.taker.freed.toNat +
        r.taker.gets.toNat + r.y.lock.toNat + r.lp.freed.toNat + r.lp.gets.toNat =
      f.book.pool.cash.toNat + f.book.pool.crossMarginBuffer.toNat + f.book.fees.toNat + f.x.lock.toNat +
          r.taker.debt.toNat +
        r.taker.pays.toNat + f.y.lock.toNat + r.lp.debt.toNat + r.lp.pays.toNat := by
  unfold Offer.run at h
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, Proofs.TradeFill.fillTaker_eq] at h
  obtain ⟨_, ⟨⟨m', u, v⟩, run_, e1⟩, e2⟩ := h
  have kept := Proofs.TradeEffects.fill_conserves run_
  unfold Proofs.TradeEffects.Conserved at kept
  subst e1
  rw [← e2]
  cases buys : f.buys
  · simp only [buys, Bool.false_eq_true, ite_false] at kept ⊢
    omega
  · simp only [buys, ite_true] at kept ⊢
    omega

/-- The money of a call: that of the traded markets, with the fees waiting there, and of both traders. -/
def held (p q : Purse) (l : List Deal) : Nat :=
  (l.map fun d => d.offer.book.pool.cash.toNat + d.offer.book.pool.crossMarginBuffer.toNat +
      d.offer.book.fees.toNat).sum +
    p.free.toNat + p.locked.toNat + q.free.toNat + q.locked.toNat

/-- What the markets hold after all fills comes from what they held and from what the two traders had and paid. -/
theorem money_after : ∀ (rs : List (Offer × Result)), (∀ r ∈ rs, r.1.run.eval = .ok r.2) →
    (rs.map fun r => r.2.book.pool.cash.toNat + r.2.book.pool.crossMarginBuffer.toNat).sum +
        total (takers rs) (·.tally.freed) + total (takers rs) (·.tally.gets) +
        total (lps rs) (·.tally.freed) + total (lps rs) (·.tally.gets) ≤
      (rs.map fun r => r.1.book.pool.cash.toNat + r.1.book.pool.crossMarginBuffer.toNat + r.1.book.fees.toNat).sum +
        total (takers rs) (·.old.lock) + total (takers rs) (·.tally.debt) + total (takers rs) (·.tally.pays) +
        total (lps rs) (·.old.lock) + total (lps rs) (·.tally.debt) + total (lps rs) (·.tally.pays)
  | [], _ => Nat.le_refl _
  | r :: rs, h => by
    have h1 := money_after rs fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := run_conserves (h r List.mem_cons_self)
    simp only [takers, lps, List.map_cons, total_cons, List.sum_cons] at h1 ⊢
    omega

/-- **The whole trade with its credits.** `otherTaker` and `otherLp` are what the unpaid gains of the two in other
    markets count. Both checks get this with the credit that the traded markets give after the fills. -/
def whole (youngTaker youngLp : Bool) (otherTaker otherLp : UInt64) (p q : Purse) (l : List Offer) :
    Scalar (List (Offer × Result) × (Purse × List Position) × (Purse × List Position)) := do
  let (rs, _, _) ← fills p q l
  let creditTaker ← credits (·.x) otherTaker rs
  let creditLp ← credits (·.y) otherLp rs
  batch youngTaker youngLp creditTaker creditLp p q l

/-- **If each fill works and both can pay for all of them, the whole trade works.** -/
theorem batch_works {youngTaker youngLp : Bool} {otherTaker otherLp : UInt64} {p q : Purse} {l : List Deal}
    (few : l.length ≤ 8) (each : ∀ d ∈ l, d.Works) (taker : CanPay p (l.map (·.taker)) youngTaker otherTaker)
    (lp : CanPay q (l.map (·.lp)) youngLp otherLp) (fits : allMoney p q l < 2 ^ 64)
    (roomT : otherTaker.toNat + held p q l < 2 ^ 64) (roomL : otherLp.toNat + held p q l < 2 ^ 64) :
    ∃ r, (whole youngTaker youngLp otherTaker otherLp p q (l.map (·.offer))).eval = .ok r := by
  -- the results, one for each fill, with the credit of both
  obtain ⟨rs, all, mapped⟩ : ∃ rs : List (Deal × Result × UInt64 × UInt64), (∀ r ∈ rs, r.1.Works ∧
      r.1.offer.run.eval = .ok r.2.1 ∧ AsKnown r.1.taker r.2.1.x r.2.1.taker ∧ AsKnown r.1.lp r.2.1.y r.2.1.lp ∧
      ((r.2.1.credit r.1.offer r.2.1.x).eval = .ok r.2.2.1 ∧
        Counted r.1.taker r.1.offer.x r.2.1.x r.2.1.taker r.2.2.1) ∧
      ((r.2.1.credit r.1.offer r.2.1.y).eval = .ok r.2.2.2 ∧
        Counted r.1.lp r.1.offer.y r.2.1.y r.2.1.lp r.2.2.2) ∧
      r.2.2.1.toNat ≤ r.2.1.book.pool.cash.toNat + r.2.1.book.pool.crossMarginBuffer.toNat ∧
      r.2.2.2.toNat ≤ r.2.1.book.pool.cash.toNat + r.2.1.book.pool.crossMarginBuffer.toNat) ∧ rs.map (·.1) = l := by
    clear few taker lp fits roomT roomL
    induction l with
    | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩
    | cons d l ih =>
      obtain ⟨rs, h1, h2⟩ := ih fun x hx => each x (List.mem_cons_of_mem _ hx)
      have w := each d List.mem_cons_self
      obtain ⟨r, c, k, h3⟩ := w.runs
      refine ⟨(d, r, c, k) :: rs, fun x hx => ?_, by rw [List.map_cons, h2]⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨w, h3⟩
      · exact h1 x hx
  subst mapped
  let sideT (r : Deal × Result × UInt64 × UInt64) : Fill := ⟨r.1.offer.x, r.2.1.x, r.2.1.taker⟩
  let sideL (r : Deal × Result × UInt64 × UInt64) : Fill := ⟨r.1.offer.y, r.2.1.y, r.2.1.lp⟩
  have sT : Sums ((rs.map (·.1)).map (·.taker)) (rs.map sideT) := by
    rw [List.map_map]
    refine sums fun r hr => ?_
    obtain ⟨w, run, known, -⟩ := all r hr
    refine ⟨w.taker.1.symm, ?_, known⟩
    dsimp only [Function.comp, sideT]
    rw [w.taker.2]
    exact (run_keeps run).1
  have sL : Sums ((rs.map (·.1)).map (·.lp)) (rs.map sideL) := by
    rw [List.map_map]
    refine sums fun r hr => ?_
    obtain ⟨w, run, -, known, -⟩ := all r hr
    refine ⟨w.lp.1.symm, ?_, known⟩
    dsimp only [Function.comp, sideL]
    rw [w.lp.2]
    exact (run_keeps run).2.1
  -- no market pays more than it has
  have room : total (rs.map sideT) (·.tally.freed) + total (rs.map sideT) (·.new.lock) +
      total (rs.map sideL) (·.tally.freed) + total (rs.map sideL) (·.new.lock) ≤
      ((rs.map (·.1)).map fun d => d.offer.book.pool.crossMarginBuffer.toNat + d.offer.book.pool.cash.toNat).sum +
        total (rs.map sideT) (·.old.lock) + total (rs.map sideT) (·.tally.debt) +
        total (rs.map sideL) (·.old.lock) + total (rs.map sideL) (·.tally.debt) := by
    clear sT sL few each taker lp fits roomT roomL
    induction rs with
    | nil => exact Nat.le_refl _
    | cons r rs ih =>
      have h1 := ih fun x hx => all x (List.mem_cons_of_mem _ hx)
      have h2 := (run_keeps (all r List.mem_cons_self).2.1).2.2
      simp only [List.map_cons, total_cons, List.sum_cons] at h1 ⊢
      dsimp only [sideT, sideL] at h1 ⊢
      omega
  let result (r : Deal × Result × UInt64 × UInt64) : Offer × Result := (r.1.offer, r.2.1)
  have wT := counted (f := fun r => r.1.taker) (g := sideT) (c := (·.2.2.1)) (rs := rs)
    fun r hr => (all r hr).2.2.2.2.1.2
  have wL := counted (f := fun r => r.1.lp) (g := sideL) (c := (·.2.2.2)) (rs := rs)
    fun r hr => (all r hr).2.2.2.2.2.1.2
  have sameT : rs.map (fun r => r.1.taker) = (rs.map (·.1)).map (·.taker) := List.map_map.symm
  have sameL : rs.map (fun r => r.1.lp) = (rs.map (·.1)).map (·.lp) := List.map_map.symm
  rw [sameT] at wT
  rw [sameL] at wL
  have lockT := sT.lock
  have lockL := sL.lock
  have debtT := sT.debt
  have debtL := sL.debt
  have t1 := taker.parts.1
  have t2 := taker.losses
  have l1 := lp.parts.1
  have l2 := lp.losses
  -- what the markets hold afterwards, all together
  have after := money_after (rs.map result) fun r hr => by
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact (all r' hr').2.1
  have m1 : ((rs.map result).map fun r => r.2.book.pool.cash.toNat + r.2.book.pool.crossMarginBuffer.toNat).sum =
      (rs.map fun r => r.2.1.book.pool.cash.toNat + r.2.1.book.pool.crossMarginBuffer.toNat).sum := by
    rw [List.map_map]
    rfl
  have m2 : ((rs.map result).map fun r => r.1.book.pool.cash.toNat + r.1.book.pool.crossMarginBuffer.toNat +
        r.1.book.fees.toNat).sum = ((rs.map (·.1)).map fun d => d.offer.book.pool.cash.toNat +
        d.offer.book.pool.crossMarginBuffer.toNat + d.offer.book.fees.toNat).sum := by
    rw [List.map_map, List.map_map]
    rfl
  have m3 : takers (rs.map result) = rs.map sideT := by
    rw [takers, List.map_map]
    rfl
  have m4 : lps (rs.map result) = rs.map sideL := by
    rw [lps, List.map_map]
    rfl
  rw [m1, m2, m3, m4] at after
  -- so the credits of all fills together are at most the money of the call
  have creditsT : (rs.map fun r => r.2.2.1.toNat).sum ≤
      (rs.map fun r => r.2.1.book.pool.cash.toNat + r.2.1.book.pool.crossMarginBuffer.toNat).sum :=
    sum_below fun r hr => (all r hr).2.2.2.2.2.2.1
  have creditsL : (rs.map fun r => r.2.2.2.toNat).sum ≤
      (rs.map fun r => r.2.1.book.pool.cash.toNat + r.2.1.book.pool.crossMarginBuffer.toNat).sum :=
    sum_below fun r hr => (all r hr).2.2.2.2.2.2.2
  unfold allMoney at fits
  unfold held at roomT roomL
  -- what each of the two pays comes from their own money or from what a fill gives them
  have paysT : total (rs.map sideT) (·.old.lock) + total (rs.map sideT) (·.tally.debt) +
      total (rs.map sideT) (·.tally.pays) ≤ p.free.toNat + p.locked.toNat +
      total (rs.map sideT) (·.tally.freed) + total (rs.map sideT) (·.tally.gets) := by
    obtain ⟨_, _, -, -, -, paid⟩ := pays (credit := Impl.Settle.most) taker sT
      (Nat.le_trans (Nat.le_of_eq (List.length_map ..)) few)
      (.inr rfl) (by omega)
    exact paid
  have paysL : total (rs.map sideL) (·.old.lock) + total (rs.map sideL) (·.tally.debt) +
      total (rs.map sideL) (·.tally.pays) ≤ q.free.toNat + q.locked.toNat +
      total (rs.map sideL) (·.tally.freed) + total (rs.map sideL) (·.tally.gets) := by
    obtain ⟨_, _, -, -, -, paid⟩ := pays (credit := Impl.Settle.most) lp sL
      (Nat.le_trans (Nat.le_of_eq (List.length_map ..)) few)
      (.inr rfl) (by omega)
    exact paid
  obtain ⟨cT, hT, eT'⟩ := credits_works (side := (·.x)) (f := result) (g := (·.2.2.1)) (rs := rs)
    (fun r hr => (all r hr).2.2.2.2.1.1) otherTaker (by omega)
  obtain ⟨cL, hL, eL'⟩ := credits_works (side := (·.y)) (f := result) (g := (·.2.2.2)) (rs := rs)
    (fun r hr => (all r hr).2.2.2.2.2.1.1) otherLp (by omega)
  obtain ⟨p1, p2, a1, a2, a3, -⟩ := pays (credit := cT) taker sT (Nat.le_trans (Nat.le_of_eq (List.length_map ..)) few)
    (.inl (by omega)) (by omega)
  obtain ⟨q1, q2, b1, b2, b3, -⟩ := pays (credit := cL) lp sL (Nat.le_trans (Nat.le_of_eq (List.length_map ..)) few)
    (.inl (by omega)) (by omega)
  have eT : takers (rs.map result) = rs.map sideT := by
    rw [takers, List.map_map]
    rfl
  have eL : lps (rs.map result) = rs.map sideL := by
    rw [lps, List.map_map]
    rfl
  have eO : (rs.map result).map (·.1) = (rs.map (·.1)).map (·.offer) := by
    rw [List.map_map, List.map_map]
    rfl
  have eX : (rs.map result).map (·.2.x) = (rs.map sideT).map (·.new) := by
    rw [List.map_map, List.map_map]
    rfl
  have eY : (rs.map result).map (·.2.y) = (rs.map sideL).map (·.new) := by
    rw [List.map_map, List.map_map]
    rfl
  have ran : ∀ r ∈ rs.map result, r.1.run.eval = .ok r.2 := by
    intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact (all r' hr').2.1
  have done := batch_iff.mpr ⟨eO, ran, ⟨p1, p2, eT ▸ a1, a2, rfl, eX ▸ a3⟩, q1, q2, eL ▸ b1, b2, rfl, eY ▸ b3⟩
  simp only [whole, Scalar.eval_ok_bind]
  exact ⟨_, _, fills_iff.mpr ⟨eO, ran, eT ▸ a1, eL ▸ b1⟩, cT, hT, cL, hL, done⟩

end Percolator.Core.Proofs.TradeBatch
