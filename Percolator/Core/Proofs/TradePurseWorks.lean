import Percolator.Core.Proofs.TradePurse

/-! # A trader who can afford all fills of a trade passes the money checks

`TradePurse` says exactly when the checks pass. Here that is turned into what a trader can count beforehand: his losses,
what the fills cost, and the margins of the positions that they leave. Gains need not be counted. -/
namespace Percolator.Core.Proofs.TradePurse

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill

/-- After losses of `lost` in the traded markets, the costs and the maintenance margins of all positions are there, and
    for who needs initial margin, the initial margins too. The locks of the positions that are not traded are full
    already. -/
structure Affords (p : Purse) (l : List Fill) (lost : Nat) : Prop where
  others : p.allMm.toNat + total l (·.old.lock) = p.locked.toNat + total l (·.old.mm)
  mm : lost + total l (·.tally.pays) + total l (·.new.mm) ≤
    p.free.toNat + total l (·.old.lock) + total l (·.tally.gets)
  im : (∃ x ∈ l, x.tally.needsInitial = true) → lost + total l (·.tally.pays) + total l (·.new.im) + p.allIm.toNat ≤
    p.free.toNat + p.locked.toNat + total l (·.old.im) + total l (·.tally.gets)

/-- What the new locks miss is the margin that they do not hold. -/
theorem missing_all {l : List Fill} (short : ∀ x ∈ l, x.new.lock.toNat ≤ x.new.mm.toNat) :
    missing (l.map (·.new)) + total l (·.new.lock) = total l (·.new.mm) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h1 := ih fun y hy => short y (List.mem_cons_of_mem _ hy)
    have h2 := short x List.mem_cons_self
    have e : missing ((x :: l).map (·.new)) = x.new.mm.toNat - x.new.lock.toNat + missing (l.map (·.new)) := rfl
    simp only [total_cons, e]
    omega

theorem locks_shrink {l : List Fill} (h : ∀ x ∈ l, x.new.lock.toNat ≤ x.old.lock.toNat) :
    total l (·.new.lock) ≤ total l (·.old.lock) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have now := h x List.mem_cons_self
    have rest := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [total_cons]
    omega

/-- Adding all fills works if the four sums of the tallies fit. -/
theorem addAll_works {p : Purse} {l : List Fill} (w : Within p l) (start : p.sum = ⟨0, 0, 0, 0, false⟩)
    (debt : total l (·.tally.debt) < 2 ^ 64) (freed : total l (·.tally.freed) < 2 ^ 64)
    (gets : total l (·.tally.gets) < 2 ^ 64) (pays : total l (·.tally.pays) < 2 ^ 64) :
    ∃ r, (addAll p l).eval = .ok r := by
  have of {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt h
  have shrink := locks_shrink w.lock'
  obtain ⟨w1, w2, w3, -, w5, w6⟩ := id w
  have b := p.locked.toNat_lt
  refine ⟨⟨p.free, .ofNat (p.locked.toNat - total l (·.old.lock) + total l (·.new.lock)),
    .ofNat (p.allMm.toNat - total l (·.old.mm) + total l (·.new.mm)),
    .ofNat (p.allIm.toNat - total l (·.old.im) + total l (·.new.im)),
    ⟨.ofNat (total l (·.tally.debt)), .ofNat (total l (·.tally.freed)), .ofNat (total l (·.tally.gets)),
      .ofNat (total l (·.tally.pays)), l.any (·.tally.needsInitial)⟩⟩, (addAll_iff w).mpr ?_⟩
  have z : (0 : UInt64).toNat = 0 := rfl
  constructor
  all_goals simp only [start, z, Nat.zero_add, Bool.false_eq_true, false_or, List.any_eq_true]
  all_goals
    rw [of (by omega)]
    try omega

/-- **Who can afford all fills passes.** Whoever needs no initial margin and pays nothing on balance needs only the
    money for their losses. Loss by loss: what is left in the lock of one position does not pay the loss of another. -/
theorem affords_works {p : Purse} {l : List Fill} {lost : Nat} {young : Bool} (w : Within p l)
    (start : p.sum = ⟨0, 0, 0, 0, false⟩) (short : ∀ x ∈ l, x.new.lock.toNat ≤ x.new.mm.toNat)
    (kept : total l (·.old.lock) + total l (·.tally.debt) ≤
      total l (·.tally.freed) + total l (·.new.lock) + lost)
    (can : total l (·.tally.debt) ≤ p.free.toNat)
    (money : p.free.toNat + p.locked.toNat + total l (·.tally.freed) + total l (·.new.lock) + total l (·.tally.gets) <
      2 ^ 64 + total l (·.tally.debt) + total l (·.old.lock))
    (afford : (∃ x ∈ l, x.tally.needsInitial = true) ∨ total l (·.tally.gets) < total l (·.tally.pays) →
      young = true ∧ Affords p l lost) :
    ∃ p1 p2, (addAll p l).eval = .ok p1 ∧ p1.settled.eval = .ok p2 ∧
      ((topAll p2 (l.map (·.new))).1.check young).eval = .ok () := by
  have lack := missing_all short
  have b := p.free.toNat_lt
  have w1 := w.lock
  have w2 := w.mm
  have w3 := w.im
  have enough : total l (·.tally.pays) + total l (·.tally.debt) ≤
      p.free.toNat + total l (·.tally.freed) + total l (·.tally.gets) := by
    by_cases more : total l (·.tally.gets) < total l (·.tally.pays)
    · have := (afford (.inr more)).2.mm
      have : total l (·.new.lock) ≤ total l (·.new.mm) := by omega
      omega
    · omega
  obtain ⟨p1, h1⟩ := addAll_works w start (by omega) (by omega) (by omega) (by omega)
  obtain ⟨f, k1, k2, k3, k4, k5, k6, k7, k8⟩ := (addAll_iff w).mp h1
  have z : (0 : UInt64).toNat = 0 := rfl
  simp only [start, z, Nat.zero_add, Bool.false_eq_true, false_or] at k4 k5 k6 k7 k8
  have f' := congrArg UInt64.toNat f
  obtain ⟨p2, h2, e2, h3⟩ : ∃ p2, p1.settled.eval = .ok p2 ∧ p2 = { p1 with free := p2.free } ∧
      p2.free.toNat + p1.sum.debt.toNat + p1.sum.pays.toNat =
        p1.free.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
    have s1 := Settle.sub_toNat (a := p1.free) (b := p1.sum.debt) (by omega)
    have s2 := Settle.add_toNat (a := p1.free - p1.sum.debt) (b := p1.sum.freed) (by omega)
    have s3 := Settle.add_toNat (a := p1.free - p1.sum.debt + p1.sum.freed) (b := p1.sum.gets) (by omega)
    have s4 := Settle.sub_toNat (a := p1.free - p1.sum.debt + p1.sum.freed + p1.sum.gets) (b := p1.sum.pays) (by omega)
    have e : ({ p1 with free := p1.free - p1.sum.debt + p1.sum.freed + p1.sum.gets - p1.sum.pays } : Purse).free.toNat +
        p1.sum.debt.toNat + p1.sum.pays.toNat = p1.free.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
      dsimp only
      omega
    exact ⟨_, settled_iff.mpr ⟨by omega, by omega, by omega, rfl, e⟩, rfl, e⟩
  refine ⟨p1, p2, h1, h2, ?_⟩
  have q1 : p2.locked = p1.locked := by rw [e2]
  have q2 : p2.allMm = p1.allMm := by rw [e2]
  have q3 : p2.allIm = p1.allIm := by rw [e2]
  have q4 : p2.sum = p1.sum := by rw [e2]
  have fits : p2.free.toNat + p2.locked.toNat < 2 ^ 64 := by
    rw [q1]
    omega
  have short' : ∀ y ∈ l.map (·.new), y.lock ≤ y.mm := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact UInt64.le_iff_toNat_le.mpr (short x hx)
  obtain ⟨t1, t2, t3, -, -⟩ := topAll_ok short' fits
  refine check_iff.mpr ⟨by omega, fun more => ?_⟩
  rw [t1] at more
  dsimp only at more
  rw [q4, k6, k7, k8] at more
  obtain ⟨yes, a1, a2, a3⟩ := afford more
  have m2 : (topAll p2 (l.map (·.new))).1.allMm = p1.allMm := by rw [t1, ← q2]
  have m3 : (topAll p2 (l.map (·.new))).1.allIm = p1.allIm := by rw [t1, ← q3]
  rw [q1] at t3
  refine ⟨yes, ?_, ?_⟩
  · rw [m2]
    exact UInt64.toNat_inj.mp (by omega)
  · intro need
    have need : p1.sum.needsInitial = true := by rw [t1] at need; dsimp only at need; rwa [q4] at need
    rw [k8] at need
    have a3 := a3 need
    rw [m3]
    omega

end Percolator.Core.Proofs.TradePurse
