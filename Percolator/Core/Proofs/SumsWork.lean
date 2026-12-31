import Percolator.Core.Proofs.TradeSums

/-!
# What the calculation accepts, the program's sums accept

The other direction of `TradeSums.whole_ok`, for Op 11 and Op 23. `whole_works`: if the calculation (`TradeBatch.whole`)
succeeds, then every sum that the program carries fits, both settlements succeed, and both checks succeed on what the
records hold at the end. No account and no byte is in here.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.SumsWork

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.TradeRecords (St Filled settled check)
open Percolator.Core.Proofs.TradePurse
open Percolator.Core.Proofs.TradeBatch (Offer Result credits whole takers lps batch_iff fills_iff run_conserves)
open Percolator.Core.Proofs.TradeSums
open Percolator.Core.Proofs.Settle (sub_toNat add_toNat)

/-! ### One trader -/

/-- What one trader's purse `x` holds after the trade, in the program's words. `t` is the settled free money. -/
structure Side (p : Purse) (l : List Fill) (young : Bool) (credit t : UInt64) (x : Purse) : Prop where
  fits : total l (·.tally.debt) < 2 ^ 64 ∧ total l (·.tally.freed) < 2 ^ 64 ∧ total l (·.tally.gets) < 2 ^ 64 ∧
    total l (·.tally.pays) < 2 ^ 64
  settle : ∀ debt freed gets pays : UInt64, debt.toNat = total l (·.tally.debt) →
    freed.toNat = total l (·.tally.freed) → gets.toNat = total l (·.tally.gets) →
    pays.toNat = total l (·.tally.pays) → (settled p.free debt freed gets pays).eval = .ok t
  /-- The check succeeds on the sums over the records. -/
  check : ∀ (gets pays lock mm im : UInt64) (need : Bool), gets.toNat = total l (·.tally.gets) →
    pays.toNat = total l (·.tally.pays) → (need = true ↔ ∃ w ∈ l, w.tally.needsInitial = true) →
    Records p l t lock mm im →
    (Purse.check ⟨(topAll (loose t) (l.map (·.new))).1.free, lock, mm, im, ⟨0, 0, gets, pays, need⟩⟩ young
      credit).eval = .ok ()
  /-- These sums fit. -/
  lock : x.locked.toNat + total l (·.old.lock) = p.locked.toNat + locks (topAll (loose t) (l.map (·.new))).2
  mm : x.allMm.toNat + total l (·.old.mm) = p.allMm.toNat + total l (·.new.mm)
  im : x.allIm.toNat + total l (·.old.im) = p.allIm.toNat + total l (·.new.im)

theorem side_works {p p1 p2 : Purse} {l : List Fill} {young : Bool} {credit : UInt64}
    (start : p.sum = ⟨0, 0, 0, 0, false⟩) (within : Within p l) (short : ∀ x ∈ l, x.new.lock ≤ x.new.mm)
    (added : (addAll p l).eval = .ok p1) (done : p1.settled.eval = .ok p2)
    (small : p2.free.toNat + p1.locked.toNat < 2 ^ 64)
    (checked : ((topAll p2 (l.map (·.new))).1.check young credit).eval = .ok ()) :
    Side p l young credit p2.free (topAll p2 (l.map (·.new))).1 := by
  have z : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨free, locked, allMm, allIm, debt, freed, gets, pays, need⟩ := (addAll_iff within).mp added
  rw [start] at debt freed gets pays need
  rw [z, Nat.zero_add] at debt freed gets pays
  simp only [Bool.false_eq_true, false_or] at need
  obtain ⟨h1, h2, h3, is, -⟩ := settled_iff.mp done
  have short' : ∀ x ∈ l.map (·.new), x.lock ≤ x.mm := by simpa using short
  have news : locks (l.map (·.new)) = total l (·.new.lock) := by
    simp only [locks, total, List.map_map]
    rfl
  have same := topAll_free (l := l.map (·.new)) (p := p2) (q := loose p2.free) rfl
  have rest : p2.locked = p1.locked ∧ p2.allMm = p1.allMm ∧ p2.allIm = p1.allIm ∧ p2.sum = p1.sum := by
    rw [is]
    exact ⟨rfl, rfl, rfl, rfl⟩
  rw [← rest.1] at small
  have grown := topAll_locks short' small
  have shape := (topAll_ok short' small).1
  rw [news, same.2, rest.1] at grown
  have xMm := (congrArg Purse.allMm shape).trans rest.2.1
  have xIm := (congrArg Purse.allIm shape).trans rest.2.2.1
  have xSum := (congrArg Purse.sum shape).trans rest.2.2.2
  have b1 := p1.sum.debt.toNat_lt
  have b2 := p1.sum.freed.toNat_lt
  have b3 := p1.sum.gets.toNat_lt
  have b4 := p1.sum.pays.toNat_lt
  have lock : (topAll p2 (l.map (·.new))).1.locked.toNat + total l (·.old.lock) =
      p.locked.toNat + locks (topAll (loose p2.free) (l.map (·.new))).2 := by omega
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun d f g y hd hf hg hy => ?_,
    fun g y lk m i n hg hy hn recs => ?_, lock, by rw [xMm]; exact allMm, by rw [xIm]; exact allIm⟩
  · have e1 : d = p1.sum.debt := UInt64.toNat_inj.mp (hd.trans debt.symm)
    have e2 : f = p1.sum.freed := UInt64.toNat_inj.mp (hf.trans freed.symm)
    have e3 : g = p1.sum.gets := UInt64.toNat_inj.mp (hg.trans gets.symm)
    have e4 : y = p1.sum.pays := UInt64.toNat_inj.mp (hy.trans pays.symm)
    subst e1 e2 e3 e4
    simp only [settled, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    rw [free] at h1 h2 h3
    refine ⟨_, settled_iff.mpr ⟨h1, h2, h3, rfl, ?_⟩, ?_⟩
    · have := (settled_iff.mp done).2.2.2.2
      rw [is, free] at this
      exact this
    · rw [is, free]
  · obtain ⟨c1, c2⟩ := check_iff.mp checked
    have e1 : lk = (topAll p2 (l.map (·.new))).1.locked := UInt64.toNat_inj.mp (by
      have := recs.lock
      omega)
    have e2 : m = (topAll p2 (l.map (·.new))).1.allMm := UInt64.toNat_inj.mp (by
      rw [xMm]
      have := recs.mm
      omega)
    have e3 : i = (topAll p2 (l.map (·.new))).1.allIm := UInt64.toNat_inj.mp (by
      rw [xIm]
      have := recs.im
      omega)
    have e4 : n = (topAll p2 (l.map (·.new))).1.sum.needsInitial := by
      rw [xSum, Bool.eq_iff_iff, hn, need]
    have e5 : g = (topAll p2 (l.map (·.new))).1.sum.gets := by
      rw [xSum]
      exact UInt64.toNat_inj.mp (hg.trans gets.symm)
    have e6 : y = (topAll p2 (l.map (·.new))).1.sum.pays := by
      rw [xSum]
      exact UInt64.toNat_inj.mp (hy.trans pays.symm)
    rw [← same.1, e1, e2, e3, e4, e5, e6]
    exact check_iff.mpr ⟨c1, c2⟩

/-! ### Both traders -/

/-- The credits of all fills exist, and their sum fits. -/
theorem credits_exist {side : Result → Position} : ∀ {rs : List (Offer × Result)} {other all : UInt64},
    (credits side other rs).eval = .ok all → ∃ c : Offer × Result → UInt64,
      (∀ r ∈ rs, (r.2.credit r.1 (side r.2)).eval = .ok (c r)) ∧
      all.toNat = other.toNat + (rs.map fun r => (c r).toNat).sum
  | rs, other, all, ok => by
    refine ⟨fun r => ((r.2.credit r.1 (side r.2)).eval).toOption.getD 0, ?_⟩
    induction rs generalizing other with
    | nil =>
      simp only [credits, Scalar.eval_ok_pure] at ok
      subst ok
      exact ⟨fun _ no => absurd no List.not_mem_nil, by simp⟩
    | cons r rs ih =>
      simp only [credits, Scalar.eval_ok_bind] at ok
      obtain ⟨c, one, s, sum, rest⟩ := ok
      obtain ⟨each, total_⟩ := ih _ rest
      obtain ⟨-, -, e⟩ := checkedAdd_exact sum
      have is : ((r.2.credit r.1 (side r.2)).eval).toOption.getD 0 = c := by rw [one]; rfl
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact one.trans (congrArg Except.ok is.symm)
        · exact each x hx
      · rw [List.map_cons, List.sum_cons]
        dsimp only at total_ ⊢
        rw [is]
        omega

/-- What the two traders have afterwards, locks included, comes from the markets and from what they had. -/
theorem money_after : ∀ (rs : List (Offer × Result)), (∀ r ∈ rs, r.1.run.eval = .ok r.2) →
    total (takers rs) (·.new.lock) + total (takers rs) (·.tally.freed) + total (takers rs) (·.tally.gets) +
        total (lps rs) (·.new.lock) + total (lps rs) (·.tally.freed) + total (lps rs) (·.tally.gets) ≤
      (rs.map fun r => r.1.book.pool.cash.toNat + r.1.book.pool.crossMarginBuffer.toNat + r.1.book.fees.toNat).sum +
        total (takers rs) (·.old.lock) + total (takers rs) (·.tally.debt) + total (takers rs) (·.tally.pays) +
        total (lps rs) (·.old.lock) + total (lps rs) (·.tally.debt) + total (lps rs) (·.tally.pays)
  | [], _ => Nat.le_refl _
  | r :: rs, h => by
    have h1 := money_after rs fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := run_conserves (h r List.mem_cons_self)
    simp only [takers, lps, List.map_cons, total_cons, List.sum_cons] at h1 ⊢
    omega

/-- A fill of the calculation, with the credits that both gains count, as the program carries it. -/
def filledOf (r : Result) (a b : UInt64) : Filled := ⟨r.book, r.x, r.y, r.taker, r.lp, a, b⟩

/-- **What the calculation accepts, the program's sums accept.** `held`: the money of the traded markets and of the two
traders fits in 64 bits, because it is in one vault. -/
theorem whole_works {p q : Purse} {l : List Offer} {youngT youngM : Bool} {otherT otherM : UInt64}
    {rs : List (Offer × Result)} {x y : Purse × List Position}
    (ok : (whole youngT youngM otherT otherM p q l).eval = .ok (rs, x, y))
    (startT : p.sum = ⟨0, 0, 0, 0, false⟩) (startM : q.sum = ⟨0, 0, 0, 0, false⟩)
    (inT : Within p (takers rs)) (inM : Within q (lps rs))
    (held : (l.map fun f => f.book.pool.cash.toNat + f.book.pool.crossMarginBuffer.toNat + f.book.fees.toNat).sum +
      p.free.toNat + p.locked.toNat + q.free.toNat + q.locked.toNat < 2 ^ 64) :
    ∃ (vs : List (Offer × Filled)) (creditT creditM t u : UInt64), vs.map (·.1) = l ∧ results vs = rs ∧
      (∀ v ∈ vs, v.1.run.eval = .ok (resultOf v.2) ∧
        ((resultOf v.2).credit v.1 v.2.a).eval = .ok v.2.creditA ∧
        ((resultOf v.2).credit v.1 v.2.b).eval = .ok v.2.creditB) ∧
      creditT.toNat = otherT.toNat + (vs.map (·.2.creditA.toNat)).sum ∧
      creditM.toNat = otherM.toNat + (vs.map (·.2.creditB.toNat)).sum ∧
      Side p (takers rs) youngT creditT t x.1 ∧ Side q (lps rs) youngM creditM u y.1 := by
  simp only [whole, Scalar.eval_ok_bind] at ok
  obtain ⟨⟨rs', p0, q0⟩, first, cT, credT, cM, credM, all⟩ := ok
  obtain ⟨names, runs, ⟨p1, p2, h1, h2, h3, h4⟩, q1, q2, k1, k2, k3, k4⟩ := batch_iff.mp all
  have again := fills_iff.mpr ⟨names, runs, h1, k1⟩
  rw [first] at again
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj again)
  obtain ⟨a, eachA, sumA⟩ := credits_exist credT
  obtain ⟨b, eachB, sumB⟩ := credits_exist credM
  have newT : (takers rs').map (·.new) = rs'.map (·.2.x) := by
    simp only [takers, List.map_map]
    rfl
  have newM : (lps rs').map (·.new) = rs'.map (·.2.y) := by
    simp only [lps, List.map_map]
    rfl
  have shortT : ∀ w ∈ takers rs', w.new.lock ≤ w.new.mm := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    exact (run_short (runs r hr)).1
  have shortM : ∀ w ∈ lps rs', w.new.lock ≤ w.new.mm := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    exact (run_short (runs r hr)).2
  have after := money_after rs' runs
  rw [← names, List.map_map] at held
  simp only [Function.comp_def] at held
  have sT := (addAll_iff inT).mp h1
  have sM := (addAll_iff inM).mp k1
  have eT := (settled_iff.mp h2).2.2.2.2
  have eM := (settled_iff.mp k2).2.2.2.2
  have z : (0 : UInt64).toNat = 0 := rfl
  have t1 := sT.debt
  have t2 := sT.freed
  have t3 := sT.gets
  have t4 := sT.pays
  have t5 := sT.locked
  have t6 := sT.free
  have m1 := sM.debt
  have m2 := sM.freed
  have m3 := sM.gets
  have m4 := sM.pays
  have m5 := sM.locked
  have m6 := sM.free
  rw [startT] at t1 t2 t3 t4
  rw [startM] at m1 m2 m3 m4
  dsimp only at t1 t2 t3 t4 m1 m2 m3 m4
  rw [t6] at eT
  rw [m6] at eM
  refine ⟨rs'.map fun r => (r.1, filledOf r.2 (a r) (b r)), cT, cM, p2.free, q2.free, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_map, ← names]
    rfl
  · simp only [results, List.map_map]
    exact List.map_id _
  · intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    exact ⟨runs r hr, eachA r hr, eachB r hr⟩
  · rw [sumA, List.map_map]
    rfl
  · rw [sumB, List.map_map]
    rfl
  · rw [← h3, ← newT]
    exact side_works startT inT shortT h1 h2 (by omega) (by rw [newT, h3]; exact h4)
  · rw [← k3, ← newM]
    exact side_works startM inM shortM k1 k2 (by omega) (by rw [newM, k3]; exact k4)

end Percolator.Core.Proofs.SumsWork

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.SumsWork."
