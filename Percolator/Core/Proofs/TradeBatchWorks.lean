import Percolator.Core.Proofs.TradeBatch
import Percolator.Core.Proofs.TradeFillKeeps
import Percolator.Core.Proofs.TradePurseWorks
import Percolator.Core.Proofs.TradeEffects

/-! # A trade over several markets that both can afford is never refused (Op 23, on the calculation)

`batch_works`: if every fill works by itself, and both traders can pay for all fills together, the whole trade works.
Everything that a trader has to pay is known before the trade (`Share`). Unpaid gains count for nothing.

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

/-- **This fill works by itself**, in its own market, and does what was known before. -/
structure Deal.Works (d : Deal) : Prop where
  taker : d.taker.old = d.offer.x ∧ d.taker.loss = d.offer.lossOf d.offer.x
  lp : d.lp.old = d.offer.y ∧ d.lp.loss = d.offer.lossOf d.offer.y
  runs : ∃ r, d.offer.run.eval = .ok r ∧ AsKnown d.taker r.x r.taker ∧ AsKnown d.lp r.y r.lp

/-- One number of every fill, added up. -/
def sumOf (l : List Share) (f : Share → Nat) : Nat := (l.map f).sum

theorem sumOf_cons (w : Share) (l : List Share) (f : Share → Nat) : sumOf (w :: l) f = f w + sumOf l f := rfl

/-- **One trader can pay for all fills together.** -/
structure CanPay (p : Purse) (l : List Share) (young : Bool) : Prop where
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
      p.free.toNat + p.locked.toNat + sumOf l (·.old.im.toNat))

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
theorem pays {p : Purse} {l : List Share} {rs : List Fill} {young : Bool}
    (can : CanPay p l young) (s : Sums l rs) (few : l.length ≤ 8)
    (money : p.free.toNat + p.locked.toNat + total rs (·.tally.freed) + total rs (·.new.lock) +
      sumOf l (·.gets) < 2 ^ 64 + total rs (·.tally.debt) + total rs (·.old.lock)) :
    ∃ p1 p2, (addAll p rs).eval = .ok p1 ∧ p1.settled.eval = .ok p2 ∧
      ((topAll p2 (rs.map (·.new))).1.check young).eval = .ok () ∧
      total rs (·.old.lock) + total rs (·.tally.debt) + total rs (·.tally.pays) ≤
        p.free.toNat + p.locked.toNat + total rs (·.tally.freed) + total rs (·.tally.gets) := by
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, start, losses, afford⟩ := can
  obtain ⟨h1, h2, h3, ⟨h4, h5⟩, ⟨h6, h7⟩, h8, h9, h10, h11, h12, h13⟩ := s
  have within : Within p rs :=
    ⟨by omega, by omega, by omega, fun x hx => (h13 x hx).1, by omega, by omega⟩
  obtain ⟨p1, p2, add, settled, checked⟩ := affords_works (lost := sumOf l (·.loss)) (young := young) within start
    (fun x hx => (h13 x hx).2) h11 (by omega) (by omega) fun more => by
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

/-- What both traders and the traded markets hold together, and what the prices move between the two. -/
def allMoney (p q : Purse) (l : List Deal) : Nat :=
  (l.map fun d => d.offer.book.pool.insurance.toNat + d.offer.book.pool.cash.toNat).sum +
    p.free.toNat + p.locked.toNat + q.free.toNat + q.locked.toNat +
    sumOf (l.map (·.taker)) (·.gets) + sumOf (l.map (·.lp)) (·.gets)

theorem run_keeps {f : Offer} {r : Result} (h : f.run.eval = .ok r) :
    Kept (f.lossOf f.x) f.x r.x r.taker ∧ Kept (f.lossOf f.y) f.y r.y r.lp ∧
    r.taker.freed.toNat + r.x.lock.toNat + r.lp.freed.toNat + r.y.lock.toNat ≤
      f.book.pool.insurance.toNat + f.book.pool.cash.toNat + f.x.lock.toNat + r.taker.debt.toNat +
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
    r.book.pool.cash.toNat + r.book.pool.insurance.toNat + r.book.fees.toNat + r.x.lock.toNat + r.taker.freed.toNat +
        r.taker.gets.toNat + r.y.lock.toNat + r.lp.freed.toNat + r.lp.gets.toNat =
      f.book.pool.cash.toNat + f.book.pool.insurance.toNat + f.book.fees.toNat + f.x.lock.toNat + r.taker.debt.toNat +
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

/-- **If each fill works and both can pay for all of them, the whole trade works.** -/
theorem batch_works {youngTaker youngLp : Bool} {p q : Purse} {l : List Deal} (few : l.length ≤ 8)
    (each : ∀ d ∈ l, d.Works) (taker : CanPay p (l.map (·.taker)) youngTaker)
    (lp : CanPay q (l.map (·.lp)) youngLp) (fits : allMoney p q l < 2 ^ 64) :
    ∃ r, (batch youngTaker youngLp p q (l.map (·.offer))).eval = .ok r := by
  -- the results, one for each fill
  obtain ⟨rs, all, mapped⟩ : ∃ rs : List (Deal × Result), (∀ r ∈ rs, r.1.Works ∧ r.1.offer.run.eval = .ok r.2 ∧
      AsKnown r.1.taker r.2.x r.2.taker ∧ AsKnown r.1.lp r.2.y r.2.lp) ∧ rs.map (·.1) = l := by
    clear few taker lp fits
    induction l with
    | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩
    | cons d l ih =>
      obtain ⟨rs, h1, h2⟩ := ih fun x hx => each x (List.mem_cons_of_mem _ hx)
      have w := each d List.mem_cons_self
      obtain ⟨r, h3⟩ := w.runs
      refine ⟨(d, r) :: rs, fun x hx => ?_, by rw [List.map_cons, h2]⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨w, h3⟩
      · exact h1 x hx
  subst mapped
  let sideT (r : Deal × Result) : Fill := ⟨r.1.offer.x, r.2.x, r.2.taker⟩
  let sideL (r : Deal × Result) : Fill := ⟨r.1.offer.y, r.2.y, r.2.lp⟩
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
    obtain ⟨w, run, -, known⟩ := all r hr
    refine ⟨w.lp.1.symm, ?_, known⟩
    dsimp only [Function.comp, sideL]
    rw [w.lp.2]
    exact (run_keeps run).2.1
  -- no market pays more than it has
  have room : total (rs.map sideT) (·.tally.freed) + total (rs.map sideT) (·.new.lock) +
      total (rs.map sideL) (·.tally.freed) + total (rs.map sideL) (·.new.lock) ≤
      ((rs.map (·.1)).map fun d => d.offer.book.pool.insurance.toNat + d.offer.book.pool.cash.toNat).sum +
        total (rs.map sideT) (·.old.lock) + total (rs.map sideT) (·.tally.debt) +
        total (rs.map sideL) (·.old.lock) + total (rs.map sideL) (·.tally.debt) := by
    clear sT sL few each taker lp fits
    induction rs with
    | nil => exact Nat.le_refl _
    | cons r rs ih =>
      have h1 := ih fun x hx => all x (List.mem_cons_of_mem _ hx)
      have h2 := (run_keeps (all r List.mem_cons_self).2.1).2.2
      simp only [List.map_cons, total_cons, List.sum_cons] at h1 ⊢
      dsimp only [sideT, sideL] at h1 ⊢
      omega
  let result (r : Deal × Result) : Offer × Result := (r.1.offer, r.2)
  have lockT := sT.lock
  have lockL := sL.lock
  have debtT := sT.debt
  have debtL := sL.debt
  have t1 := taker.parts.1
  have t2 := taker.losses
  have l1 := lp.parts.1
  have l2 := lp.losses
  unfold allMoney at fits
  obtain ⟨p1, p2, a1, a2, a3, -⟩ := pays taker sT (Nat.le_trans (Nat.le_of_eq (List.length_map ..)) few) (by omega)
  obtain ⟨q1, q2, b1, b2, b3, -⟩ := pays lp sL (Nat.le_trans (Nat.le_of_eq (List.length_map ..)) few) (by omega)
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
  exact ⟨_, batch_iff.mpr ⟨eO, ran, ⟨p1, p2, eT ▸ a1, a2, rfl, eX ▸ a3⟩, q1, q2, eL ▸ b1, b2, rfl, eY ▸ b3⟩⟩

end Percolator.Core.Proofs.TradeBatch
