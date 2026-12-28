import Percolator.Core.Proofs.TradeFill

/-! # The money and the margins of a trader over all fills of a trade

`addAll` adds the fills of a list to a purse. `addAll_iff` says exactly when that works and what comes out: sums over
the list, so the order of the fills does not matter (`order_free`). Then the purse is settled, the locks are filled up,
and who added contracts or paid for the trade is checked. This is the arithmetic of the trade sentences 2b, 3 and 9. -/
namespace Percolator.Core.Proofs.TradePurse

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.Settle (sub_toNat add_toNat least_toNat)

/-- One fill for one trader: the position before and after, and the tally. -/
structure Fill where
  (old new : Position) (tally : Tally)

def total (l : List Fill) (f : Fill → UInt64) : Nat := (l.map fun x => (f x).toNat).sum

@[simp] theorem total_nil (f : Fill → UInt64) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : Fill) (l : List Fill) (f : Fill → UInt64) :
    total (x :: l) f = (f x).toNat + total l f := rfl

theorem total_perm {l l' : List Fill} (h : l.Perm l') (f : Fill → UInt64) : total l f = total l' f :=
  (h.map _).sum_nat

/-- Add all fills to the purse, one after the other. -/
def addAll (p : Purse) : List Fill → Scalar Purse
  | [] => return p
  | x :: l => do
    let p ← p.add x.old x.new x.tally
    addAll p l

/-- The purse contains the traded positions, and the new margins fit. Both follow from `Sane`. And a fill never locks
    more (`Placed`). -/
structure Within (p : Purse) (l : List Fill) : Prop where
  lock : total l (·.old.lock) ≤ p.locked.toNat
  mm : total l (·.old.mm) ≤ p.allMm.toNat
  im : total l (·.old.im) ≤ p.allIm.toNat
  lock' : ∀ x ∈ l, x.new.lock.toNat ≤ x.old.lock.toNat
  mm' : p.allMm.toNat + total l (·.new.mm) < 2 ^ 64
  im' : p.allIm.toNat + total l (·.new.im) < 2 ^ 64

/-- What comes out: every number is a sum over the fills. -/
structure Summed (p : Purse) (l : List Fill) (r : Purse) : Prop where
  free : r.free = p.free
  locked : r.locked.toNat + total l (·.old.lock) = p.locked.toNat + total l (·.new.lock)
  allMm : r.allMm.toNat + total l (·.old.mm) = p.allMm.toNat + total l (·.new.mm)
  allIm : r.allIm.toNat + total l (·.old.im) = p.allIm.toNat + total l (·.new.im)
  debt : r.sum.debt.toNat = p.sum.debt.toNat + total l (·.tally.debt)
  freed : r.sum.freed.toNat = p.sum.freed.toNat + total l (·.tally.freed)
  gets : r.sum.gets.toNat = p.sum.gets.toNat + total l (·.tally.gets)
  pays : r.sum.pays.toNat = p.sum.pays.toNat + total l (·.tally.pays)
  needs : r.sum.needsInitial = true ↔ p.sum.needsInitial = true ∨ ∃ x ∈ l, x.tally.needsInitial = true

theorem add_iff {p r : Purse} {x : Fill} (w : Within p [x]) :
    (p.add x.old x.new x.tally).eval = .ok r ↔ Summed p [x] r := by
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := w
  simp only [total_cons, total_nil, Nat.add_zero] at w1 w2 w3 w5 w6
  have w4 := w4 x List.mem_cons_self
  have b0 := p.locked.toNat_lt
  have s1 := sub_toNat w1
  have s2 := sub_toNat w2
  have s3 := sub_toNat w3
  have works {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) (e : UInt64) : (checkedAdd a b e).eval = .ok (a + b) :=
    (checkedAdd_eval_ok_iff ..).mpr ⟨h, rfl, add_toNat h⟩
  simp only [Purse.add, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  constructor
  · rintro ⟨locked, h1, allMm, h2, allIm, h3, debt, h4, freed, h5, gets, h6, pays, h7, rfl⟩
    have e1 := (checkedAdd_exact h1).2.2
    have e2 := (checkedAdd_exact h2).2.2
    have e3 := (checkedAdd_exact h3).2.2
    have e4 := (checkedAdd_exact h4).2.2
    have e5 := (checkedAdd_exact h5).2.2
    have e6 := (checkedAdd_exact h6).2.2
    have e7 := (checkedAdd_exact h7).2.2
    constructor <;> simp only [total_cons, total_nil, Nat.add_zero, List.mem_singleton, exists_eq_left, Bool.or_eq_true]
      <;> omega
  · rintro ⟨f, h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only [total_cons, total_nil, Nat.add_zero, List.mem_singleton, exists_eq_left] at h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨free, locked, allMm, allIm, ⟨debt, freed, gets, pays, needs⟩⟩ := r
    dsimp only at f h1 h2 h3 h4 h5 h6 h7 h8
    have b4 := debt.toNat_lt
    have b5 := freed.toNat_lt
    have b6 := gets.toNat_lt
    have b7 := pays.toNat_lt
    have a1 := add_toNat (a := p.locked - x.old.lock) (b := x.new.lock) (by omega)
    have a2 := add_toNat (a := p.allMm - x.old.mm) (b := x.new.mm) (by omega)
    have a3 := add_toNat (a := p.allIm - x.old.im) (b := x.new.im) (by omega)
    have a4 := add_toNat (a := p.sum.debt) (b := x.tally.debt) (by omega)
    have a5 := add_toNat (a := p.sum.freed) (b := x.tally.freed) (by omega)
    have a6 := add_toNat (a := p.sum.gets) (b := x.tally.gets) (by omega)
    have a7 := add_toNat (a := p.sum.pays) (b := x.tally.pays) (by omega)
    refine ⟨_, works (by omega) _, _, works (by omega) _, _, works (by omega) _, _, works (by omega) _, _,
      works (by omega) _, _, works (by omega) _, _, works (by omega) _, ?_⟩
    simp only [Purse.mk.injEq, Tally.mk.injEq]
    refine ⟨f.symm, UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega),
      UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega),
      UInt64.toNat_inj.mp (by omega), ?_⟩
    rw [Bool.eq_iff_iff, Bool.or_eq_true]
    exact h8.symm

/-- **Adding all fills works exactly if the sums fit, and gives the sums.** -/
theorem addAll_iff {p r : Purse} {l : List Fill} (w : Within p l) : (addAll p l).eval = .ok r ↔ Summed p l r := by
  induction l generalizing p with
  | nil =>
    simp only [addAll, Scalar.eval_ok_pure]
    constructor
    · rintro rfl
      constructor <;> simp
    · rintro ⟨f, h1, h2, h3, h4, h5, h6, h7, h8⟩
      simp only [total_nil, Nat.add_zero] at h1 h2 h3 h4 h5 h6 h7
      simp only [List.not_mem_nil, false_and, exists_false, or_false] at h8
      obtain ⟨free, locked, allMm, allIm, ⟨debt, freed, gets, pays, needs⟩⟩ := r
      obtain ⟨free', locked', allMm', allIm', ⟨debt', freed', gets', pays', adds'⟩⟩ := p
      simp only [UInt64.toNat_inj] at f h1 h2 h3 h4 h5 h6 h7 h8
      rw [← Bool.eq_iff_iff] at h8
      subst f h1 h2 h3 h4 h5 h6 h7 h8
      rfl
  | cons x l ih =>
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := w
    simp only [total_cons] at w1 w2 w3 w5 w6
    have now := w4 x List.mem_cons_self
    have b0 := p.locked.toNat_lt
    have one : Within p [x] := by
      refine ⟨?_, ?_, ?_, fun y hy => List.mem_singleton.mp hy ▸ now, ?_, ?_⟩ <;>
        simp only [total_cons, total_nil] <;> omega
    have rest {q : Purse} (s : Summed p [x] q) : Within q l := by
      obtain ⟨-, h1, h2, h3, -, -, -, -, -⟩ := s
      simp only [total_cons, total_nil, Nat.add_zero] at h1 h2 h3
      exact ⟨by omega, by omega, by omega, fun y hy => w4 y (List.mem_cons_of_mem _ hy), by omega, by omega⟩
    simp only [addAll]
    rw [Scalar.eval_ok_bind]
    constructor
    · rintro ⟨q, h, h'⟩
      have s := (add_iff one).mp h
      have s' := (ih (rest s)).mp h'
      obtain ⟨f, h1, h2, h3, h4, h5, h6, h7, h8⟩ := s
      obtain ⟨g, k1, k2, k3, k4, k5, k6, k7, k8⟩ := s'
      simp only [total_cons, total_nil, Nat.add_zero, List.mem_singleton, exists_eq_left] at h1 h2 h3 h4 h5 h6 h7 h8
      refine ⟨g.trans f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      case refine_8 => simp only [k8, h8, List.mem_cons, exists_eq_or_imp, or_assoc]
      all_goals
        simp only [total_cons]
        omega
    · intro s
      obtain ⟨f, h1, h2, h3, h4, h5, h6, h7, h8⟩ := s
      simp only [total_cons] at h1 h2 h3 h4 h5 h6 h7
      have b4 := r.sum.debt.toNat_lt
      have b5 := r.sum.freed.toNat_lt
      have b6 := r.sum.gets.toNat_lt
      have b7 := r.sum.pays.toNat_lt
      have of {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt h
      let q : Purse := {
        free := p.free
        locked := .ofNat (p.locked.toNat - x.old.lock.toNat + x.new.lock.toNat)
        allMm := .ofNat (p.allMm.toNat - x.old.mm.toNat + x.new.mm.toNat)
        allIm := .ofNat (p.allIm.toNat - x.old.im.toNat + x.new.im.toNat)
        sum := ⟨.ofNat (p.sum.debt.toNat + x.tally.debt.toNat), .ofNat (p.sum.freed.toNat + x.tally.freed.toNat),
          .ofNat (p.sum.gets.toNat + x.tally.gets.toNat), .ofNat (p.sum.pays.toNat + x.tally.pays.toNat),
          p.sum.needsInitial || x.tally.needsInitial⟩ }
      have s : Summed p [x] q := by
        constructor <;> simp only [q, total_cons, total_nil, Nat.add_zero, List.mem_singleton, exists_eq_left,
          Bool.or_eq_true]
        all_goals
          rw [of (by omega)]
          try omega
      refine ⟨q, (add_iff one).mpr s, (ih (rest s)).mpr ?_⟩
      obtain ⟨-, k1, k2, k3, k4, k5, k6, k7, k8⟩ := s
      simp only [total_cons, total_nil, Nat.add_zero, List.mem_singleton, exists_eq_left] at k1 k2 k3 k4 k5 k6 k7 k8
      refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      case refine_8 => simp only [h8, k8, List.mem_cons, exists_eq_or_imp, or_assoc]
      all_goals omega

/-- **The order of the fills does not matter**: neither whether the trade works, nor what the purse is afterwards. -/
theorem order_free {p r : Purse} {l l' : List Fill} (same : l.Perm l') (w : Within p l) :
    (addAll p l).eval = .ok r ↔ (addAll p l').eval = .ok r := by
  have t := total_perm same
  have w' : Within p l' := by
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := w
    rw [t] at w1 w2 w3 w5 w6
    exact ⟨w1, w2, w3, fun x hx => w4 x (same.mem_iff.mpr hx), w5, w6⟩
  rw [addAll_iff w, addAll_iff w']
  constructor
  · rintro ⟨f, h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only [t, same.mem_iff] at h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨f, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨f, h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only [← t, ← same.mem_iff] at h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨f, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ### After the last fill -/

/-- Settling: the debts come out of the free money from before the trade (2b), then everything is paid (3). -/
theorem settled_iff {p r : Purse} : p.settled.eval = .ok r ↔ p.sum.debt.toNat ≤ p.free.toNat ∧
    p.free.toNat - p.sum.debt.toNat + p.sum.freed.toNat + p.sum.gets.toNat < 2 ^ 64 ∧
    p.sum.pays.toNat ≤ p.free.toNat - p.sum.debt.toNat + p.sum.freed.toNat + p.sum.gets.toNat ∧
    r = { p with free := p.free - p.sum.debt + p.sum.freed + p.sum.gets - p.sum.pays } ∧
    r.free.toNat + p.sum.debt.toNat + p.sum.pays.toNat = p.free.toNat + p.sum.freed.toNat + p.sum.gets.toNat := by
  simp only [Purse.settled, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  constructor
  · rintro ⟨f1, h1, f2, h2, f3, h3, f4, h4, rfl⟩
    obtain ⟨l1, rfl, e1⟩ := checkedSub_exact h1
    obtain ⟨l2, rfl, e2⟩ := checkedAdd_exact h2
    obtain ⟨l3, rfl, e3⟩ := checkedAdd_exact h3
    obtain ⟨l4, rfl, e4⟩ := checkedSub_exact h4
    exact ⟨l1, by omega, by omega, rfl, by dsimp only; omega⟩
  · rintro ⟨l1, l2, l3, rfl, -⟩
    have e1 := sub_toNat l1
    have e2 := add_toNat (a := p.free - p.sum.debt) (b := p.sum.freed) (by omega)
    have e3 := add_toNat (a := p.free - p.sum.debt + p.sum.freed) (b := p.sum.gets) (by omega)
    exact ⟨_, (checkedSub_eval_ok_iff ..).mpr ⟨l1, rfl, e1⟩, _, (checkedAdd_eval_ok_iff ..).mpr ⟨by omega, rfl, e2⟩, _,
      (checkedAdd_eval_ok_iff ..).mpr ⟨by omega, rfl, e3⟩, _,
      (checkedSub_eval_ok_iff ..).mpr ⟨by omega, rfl, sub_toNat (by omega)⟩, rfl⟩

/-- Fill up the locks of all traded positions, one after the other. -/
def topAll (p : Purse) : List Position → Purse × List Position
  | [] => (p, [])
  | x :: l =>
    let (p, x) := topUp p x
    let (p, l) := topAll p l
    (p, x :: l)

/-- What the locks of these positions miss. -/
def missing (l : List Position) : Nat := (l.map fun x => x.mm.toNat - x.lock.toNat).sum

/-- Filling up only moves free money into short locks. How much does not depend on the order. If the free money is
    enough, all of them are full afterwards. -/
theorem topAll_ok {p : Purse} {l : List Position} (short : ∀ x ∈ l, x.lock ≤ x.mm)
    (fits : p.free.toNat + p.locked.toNat < 2 ^ 64) : let r := topAll p l
    r.1 = { p with free := r.1.free, locked := r.1.locked } ∧
    r.1.free.toNat = p.free.toNat - missing l ∧ r.1.free.toNat + r.1.locked.toNat = p.free.toNat + p.locked.toNat ∧
    r.2.length = l.length ∧ (∀ i (h : i < l.length) (h' : i < r.2.length),
      r.2[i] = { l[i] with lock := r.2[i].lock } ∧ l[i].lock ≤ r.2[i].lock ∧ r.2[i].lock ≤ l[i].mm ∧
      (missing l ≤ p.free.toNat → r.2[i].lock = l[i].mm)) := by
  induction l generalizing p with
  | nil => exact ⟨rfl, rfl, rfl, rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | cons x l ih =>
    have le := UInt64.le_iff_toNat_le.mp (short x List.mem_cons_self)
    have s := sub_toNat le
    have m := least_toNat (x.mm - x.lock) p.free
    have b := x.mm.toNat_lt
    have a1 := sub_toNat (a := p.free) (b := Impl.Settle.least (x.mm - x.lock) p.free) (by omega)
    have a2 := add_toNat (a := p.locked) (b := Impl.Settle.least (x.mm - x.lock) p.free) (by omega)
    have a3 := add_toNat (a := x.lock) (b := Impl.Settle.least (x.mm - x.lock) p.free) (by omega)
    have go := ih (p := (topUp p x).1) (fun y hy => short y (List.mem_cons_of_mem _ hy)) (by
      dsimp only [topUp]
      omega)
    obtain ⟨g1, g2, g3, g4, g5⟩ := go
    have lack : missing (x :: l) = x.mm.toNat - x.lock.toNat + missing l := rfl
    dsimp only [topUp] at g1 g2 g3 g4 g5
    dsimp only [topAll, topUp]
    refine ⟨?_, by omega, by omega, by simp only [List.length_cons, g4], fun i h h' => ?_⟩
    · rw [g1]
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero, UInt64.le_iff_toNat_le]
        exact ⟨trivial, by omega, by omega, fun _ => UInt64.toNat_inj.mp (by omega)⟩
      | succ i =>
        simp only [List.getElem_cons_succ]
        obtain ⟨k1, k2, k3, k4⟩ := g5 i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
        exact ⟨k1, k2, k3, fun _ => k4 (by omega)⟩

/-- **Not short**: every maintenance lock is full, and for who needs initial margin all money covers the
    initial margin of all positions. -/
def NotShort (p : Purse) : Prop :=
  p.locked = p.allMm ∧ (p.sum.needsInitial = true → p.allIm.toNat ≤ p.free.toNat + p.locked.toNat)

/-- **At the mark one can always get out; for everything else the whole portfolio must be priced and not short** (9). -/
theorem check_iff {p : Purse} {young : Bool} : (p.check young).eval = .ok () ↔
    p.free.toNat + p.locked.toNat < 2 ^ 64 ∧
    (p.sum.needsInitial = true ∨ p.sum.gets.toNat < p.sum.pays.toNat → young = true ∧ NotShort p) := by
  have free : (!(p.sum.needsInitial || decide (p.sum.gets < p.sum.pays))) = true ↔
      ¬(p.sum.needsInitial = true ∨ p.sum.gets.toNat < p.sum.pays.toNat) := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
  simp only [Purse.check, Scalar.eval_ok_bind, Scalar.eval_ok_require, NotShort]
  constructor
  · rintro ⟨money, h1, _, h2, _, h3, h4⟩
    obtain ⟨l, -, e⟩ := checkedAdd_exact h1
    rw [Bool.or_eq_true, free] at h2
    refine ⟨l, fun more => ⟨h2.resolve_left (absurd more), ?_⟩⟩
    rw [Bool.or_eq_true, free] at h3
    have locked := h3.resolve_left (absurd more)
    refine ⟨of_decide_eq_true locked, fun need => ?_⟩
    rw [need, Bool.not_true, Bool.false_or, decide_eq_true_eq, UInt64.le_iff_toNat_le, e] at h4
    omega
  · rintro ⟨l, h⟩
    refine ⟨_, (checkedAdd_eval_ok_iff ..).mpr ⟨l, rfl, add_toNat l⟩, (), ?_, (), ?_, ?_⟩
    · rw [Bool.or_eq_true, free]
      exact (Classical.em _).symm.imp_right fun more => (h more).1
    · rw [Bool.or_eq_true, free]
      exact (Classical.em _).symm.imp_right fun more => decide_eq_true (h more).2.1
    · cases need : p.sum.needsInitial
      · rfl
      · have := (h (.inl need)).2.2 need
        rw [Bool.not_true, Bool.false_or, decide_eq_true_eq, UInt64.le_iff_toNat_le, add_toNat l]
        omega

end Percolator.Core.Proofs.TradePurse
