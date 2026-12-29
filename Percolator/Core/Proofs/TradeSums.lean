import Percolator.Core.Impl.TradeRecords
import Percolator.Core.Proofs.TradeBatchWorks

/-!
# The sums of the two trades are the purses of the calculation

Op 11 and Op 23 carry the tallies of both traders from market to market as plain words (`TradeRecords.St`), and add up
the locks and margins over the records only at the end. The calculation (`TradeBatch.batch`) carries two purses.
`whole_ok`: if the program's sums, settlement and checks succeed, the calculation succeeds with the same numbers.
No account and no byte is in here.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSums

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.TradeRecords (St Filled Stepped tally settled check)
open Percolator.Core.Proofs.TradePurse
open Percolator.Core.Proofs.TradeBatch (Offer Result batch takers lps batch_iff fills_iff)
open Percolator.Core.Proofs.Settle (sub_toNat add_toNat least_toNat)

/-! ### One trader -/

/-- Filling up looks only at the free money, not at the sums. -/
theorem topAll_free {l : List Position} : ∀ {p q : Purse}, p.free = q.free →
    (topAll p l).1.free = (topAll q l).1.free ∧ (topAll p l).2 = (topAll q l).2 := by
  induction l with
  | nil => exact fun same => ⟨same, rfl⟩
  | cons x l ih =>
    intro p q same
    have first : (topUp p x).1.free = (topUp q x).1.free := by simp only [topUp, same]
    have pos : (topUp p x).2 = (topUp q x).2 := by simp only [topUp, same]
    obtain ⟨h1, h2⟩ := ih first
    exact ⟨h1, by simp only [topAll, pos, h2]⟩

def locks (l : List Position) : Nat := (l.map (·.lock.toNat)).sum

/-- The locked money grows by what the locks grow. -/
theorem topAll_locks {l : List Position} : ∀ {p : Purse}, (∀ x ∈ l, x.lock ≤ x.mm) →
    p.free.toNat + p.locked.toNat < 2 ^ 64 →
    (topAll p l).1.locked.toNat + locks l = p.locked.toNat + locks (topAll p l).2 := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x l ih =>
    intro p short fits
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
    simp only [topAll, topUp, locks, List.map_cons, List.sum_cons] at go ⊢
    omega

/-- What the program has added up for one trader. -/
structure Sums (l : List Fill) (debt freed gets pays : UInt64) (need : Bool) : Prop where
  debt : debt.toNat = total l (·.tally.debt)
  freed : freed.toNat = total l (·.tally.freed)
  gets : gets.toNat = total l (·.tally.gets)
  pays : pays.toNat = total l (·.tally.pays)
  need : need = true ↔ ∃ x ∈ l, x.tally.needsInitial = true

/-- **One trader**: the settlement and the check of the program are those of the purse. `t` is the free money after
settling, `lock`, `mm` and `im` are the sums over the records at the end. -/
theorem side_ok {p : Purse} {l : List Fill} {debt freed gets pays t lock mm im : UInt64} {need young : Bool}
    (start : p.sum = ⟨0, 0, 0, 0, false⟩) (within : Within p l) (short : ∀ x ∈ l, x.new.lock ≤ x.new.mm)
    (sums : Sums l debt freed gets pays need)
    (settle : (settled p.free debt freed gets pays).eval = .ok t)
    (lockSum : lock.toNat + total l (·.old.lock) =
      p.locked.toNat + locks (topAll ⟨t, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩ (l.map (·.new))).2)
    (mmSum : mm.toNat + total l (·.old.mm) = p.allMm.toNat + total l (·.new.mm))
    (imSum : im.toNat + total l (·.old.im) = p.allIm.toNat + total l (·.new.im))
    (checked : (Purse.check ⟨(topAll ⟨t, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩ (l.map (·.new))).1.free, lock, mm, im,
      ⟨0, 0, gets, pays, need⟩⟩ young).eval = .ok ()) :
    ∃ p1 p2, (addAll p l).eval = .ok p1 ∧ p1.settled.eval = .ok p2 ∧
      ((topAll p2 (l.map (·.new))).1.check young).eval = .ok () ∧
      topAll p2 (l.map (·.new)) = (⟨(topAll ⟨t, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩ (l.map (·.new))).1.free, lock, mm, im,
        ⟨debt, freed, gets, pays, need⟩⟩, (topAll ⟨t, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩ (l.map (·.new))).2) := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have inside := within.lock
  have bound := t.toNat_lt
  have short' : ∀ x ∈ l.map (·.new), x.lock ≤ x.mm := by simpa using short
  have news : locks (l.map (·.new)) = total l (·.new.lock) := by
    simp only [locks, total, List.map_map]
    rfl
  -- what the top-up moves, seen from a purse with nothing locked
  have fits : t.toNat + p.locked.toNat + total l (·.new.lock) < 2 ^ 64 + total l (·.old.lock) := by
    have empty : (⟨t, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩ : Purse).free.toNat +
        (⟨t, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩ : Purse).locked.toNat < 2 ^ 64 := by
      change t.toNat + 0 < _
      omega
    have moved := (topAll_ok short' empty).2.2.1
    have grown := topAll_locks short' empty
    have room := (check_iff.mp checked).1
    dsimp only at moved grown room
    omega
  let p1 : Purse := ⟨p.free, .ofNat (p.locked.toNat - total l (·.old.lock) + total l (·.new.lock)), mm, im,
    ⟨debt, freed, gets, pays, need⟩⟩
  have locked : p1.locked.toNat = p.locked.toNat - total l (·.old.lock) + total l (·.new.lock) := by
    change (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have added : (addAll p l).eval = .ok p1 := by
    refine (addAll_iff within).mpr ⟨rfl, by omega, mmSum, imSum, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [start]
    · simpa only [z, Nat.zero_add] using sums.debt
    · simpa only [z, Nat.zero_add] using sums.freed
    · simpa only [z, Nat.zero_add] using sums.gets
    · simpa only [z, Nat.zero_add] using sums.pays
    · simpa only [Bool.false_eq_true, false_or] using sums.need
  simp only [settled, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at settle
  obtain ⟨w, settle, rfl⟩ := settle
  obtain ⟨h1, h2, h3, rfl, -⟩ := settled_iff.mp settle
  have done : p1.settled.eval = .ok { p1 with free := p.free - debt + freed + gets - pays } :=
    settled_iff.mpr ⟨h1, h2, h3, rfl, (settled_iff.mp settle).2.2.2.2⟩
  dsimp only at lockSum fits checked ⊢
  let p2 : Purse := { p1 with free := p.free - debt + freed + gets - pays }
  have same := topAll_free (l := l.map (·.new)) (p := p2)
    (q := ⟨p.free - debt + freed + gets - pays, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩) rfl
  have small : p2.free.toNat + p2.locked.toNat < 2 ^ 64 := by
    change (p.free - debt + freed + gets - pays).toNat + p1.locked.toNat < _
    omega
  have grown := topAll_locks short' small
  have shape := (topAll_ok short' small).1
  rw [news, same.2] at grown
  have lock_is : (topAll p2 (l.map (·.new))).1.locked = lock := by
    refine UInt64.toNat_inj.mp ?_
    have : p2.locked.toNat = p1.locked.toNat := rfl
    omega
  have all : topAll p2 (l.map (·.new)) = (⟨(topAll ⟨p.free - debt + freed + gets - pays, 0, 0, 0,
      ⟨0, 0, 0, 0, false⟩⟩ (l.map (·.new))).1.free, lock, mm, im, ⟨debt, freed, gets, pays, need⟩⟩,
      (topAll ⟨p.free - debt + freed + gets - pays, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩ (l.map (·.new))).2) := by
    refine Prod.ext ?_ same.2
    rw [shape, lock_is, same.1]
  refine ⟨p1, p2, added, done, ?_, all⟩
  rw [all]
  exact check_iff.mpr (check_iff.mp checked)

/-! ### The sums over the fills -/

def ofBool (b : Bool) : Nat := if b then 1 else 0

/-- From `s` to `s'` the program has added these fills. -/
structure Added (s s' : St) (vs : List Filled) : Prop where
  dT : s'.dT.toNat = s.dT.toNat + (vs.map (·.n.debt.toNat)).sum
  fT : s'.fT.toNat = s.fT.toNat + (vs.map (·.n.freed.toNat)).sum
  gT : s'.gT.toNat = s.gT.toNat + (vs.map (·.n.gets.toNat)).sum
  pT : s'.pT.toNat = s.pT.toNat + (vs.map (·.n.pays.toNat)).sum
  counts : s'.counts.toNat = s.counts.toNat + (vs.map (ofBool ·.n.needsInitial)).sum +
    65536 * (vs.map (ofBool ·.k.needsInitial)).sum
  dM : s'.dM.toNat = s.dM.toNat + (vs.map (·.k.debt.toNat)).sum
  fM : s'.fM.toNat = s.fM.toNat + (vs.map (·.k.freed.toNat)).sum
  gM : s'.gM.toNat = s.gM.toNat + (vs.map (·.k.gets.toNat)).sum
  pM : s'.pM.toNat = s.pM.toNat + (vs.map (·.k.pays.toNat)).sum
  slot : s'.slot = s.slot

theorem Added.refl (s : St) : Added s s [] := by constructor <;> rfl

theorem Added.trans {s s' s'' : St} {v : Filled} {vs : List Filled} (one : Added s s' [v]) (rest : Added s' s'' vs) :
    Added s s'' (v :: vs) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := one
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := rest
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at a1 a2 a3 a4 a5 a6
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at a7 a8 a9
  constructor
  case slot => exact b10.trans a10
  all_goals
    simp only [List.map_cons, List.sum_cons]
    omega

theorem tally_ok {s : St} {v : Filled} {r : Stepped} (h : (tally s v).eval = .ok r) :
    r.filled = v ∧ Added s r.next [v] := by
  simp only [tally, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _, h7, _, h8, _, h9, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  have e5 := (checkedAdd_exact h5).2.2
  have word : ((if v.n.needsInitial then (1 : UInt64) else 0) + (if v.k.needsInitial then 65536 else 0)).toNat =
      ofBool v.n.needsInitial + 65536 * ofBool v.k.needsInitial := by
    cases v.n.needsInitial <;> cases v.k.needsInitial <;> rfl
  rw [word] at e5
  constructor
  all_goals simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  case counts => omega
  · exact (checkedAdd_exact h1).2.2
  · exact (checkedAdd_exact h2).2.2
  · exact (checkedAdd_exact h3).2.2
  · exact (checkedAdd_exact h4).2.2
  · exact (checkedAdd_exact h6).2.2
  · exact (checkedAdd_exact h7).2.2
  · exact (checkedAdd_exact h8).2.2
  · exact (checkedAdd_exact h9).2.2

theorem flags_le {vs : List Filled} (f : Filled → Bool) : (vs.map (ofBool ∘ f)).sum ≤ vs.length := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons v vs ih =>
    have : ofBool (f v) ≤ 1 := by cases f v <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
    omega

theorem flags_pos {vs : List Filled} (f : Filled → Bool) :
    (vs.map (ofBool ∘ f)).sum ≠ 0 ↔ ∃ v ∈ vs, f v = true := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, exists_eq_or_imp, ← ih, Function.comp_apply]
    cases f v <;> simp [ofBool]

theorem any_map {α β : Type} {f : α → β} {l : List α} {p : β → Prop} : (∃ y ∈ l.map f, p y) ↔ ∃ x ∈ l, p (f x) := by
  constructor
  · rintro ⟨_, h, hp⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨x, hx, hp⟩
  · exact fun ⟨x, hx, hp⟩ => ⟨_, List.mem_map_of_mem hx, hp⟩

/-- The four numbers that are packed into `counts`. -/
theorem counts_are {w : UInt64} {a b s r : Nat} (ha : a ≤ 8) (hb : b ≤ 8) (hs : s ≤ 1) (hr : r ≤ 1)
    (h : w.toNat = 2 ^ 32 * s + 2 ^ 33 * r + a + 65536 * b) :
    (w &&& 0xFFFF).toNat = a ∧ ((w >>> 16) &&& 0xFFFF).toNat = b ∧ ((w >>> 32) &&& 1).toNat = s ∧
      ((w >>> 33) &&& 1).toNat = r := by
  have m16 (n : Nat) : n &&& 65535 = n % 65536 := Nat.and_two_pow_sub_one_eq_mod n 16
  have m1 (n : Nat) : n &&& 1 = n % 2 := Nat.and_two_pow_sub_one_eq_mod n 1
  have t : (0xFFFF : UInt64).toNat = 65535 := rfl
  have o : (1 : UInt64).toNat = 1 := rfl
  have s16 : (16 : UInt64).toNat % 64 = 16 := rfl
  have s32 : (32 : UInt64).toNat % 64 = 32 := rfl
  have s33 : (33 : UInt64).toNat % 64 = 33 := rfl
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, t, o, s16, s32, s33, m16, m1, Nat.shiftRight_eq_div_pow, h]
  omega

/-! ### The whole calculation -/

/-- What the program has after a fill, as a result of the calculation. -/
def resultOf (v : Filled) : Result := ⟨v.book, v.a, v.b, v.n, v.k⟩

/-- The fills of the calculation, from those of the program. -/
def results (vs : List (Offer × Filled)) : List (Offer × Result) := vs.map fun v => (v.1, resultOf v.2)

/-- No fill leaves a lock above the maintenance margin. -/
theorem run_short {f : Offer} {r : Result} (h : f.run.eval = .ok r) : r.x.lock ≤ r.x.mm ∧ r.y.lock ≤ r.y.mm := by
  have done := TradeBatch.run_ok h
  simp only [UInt64.le_iff_toNat_le]
  cases e : f.buys
  all_goals
    simp only [e, ite_true, ite_false, Bool.false_eq_true] at done
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, pa, pb, -⟩ := done
    have la := pa.lock
    have lb := pb.lock
    omega

/-- A purse with free money `t` and nothing else: what the top-up of the program works on. -/
def loose (t : UInt64) : Purse := ⟨t, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩

/-- The sums that the program finds in the records at the end belong to the purse `p` and these fills. -/
structure Records (p : Purse) (l : List Fill) (t lock mm im : UInt64) : Prop where
  lock : lock.toNat + total l (·.old.lock) = p.locked.toNat + locks (topAll (loose t) (l.map (·.new))).2
  mm : mm.toNat + total l (·.old.mm) = p.allMm.toNat + total l (·.new.mm)
  im : im.toNat + total l (·.old.im) = p.allIm.toNat + total l (·.new.im)

/-- **What the program accepts, the calculation accepts, with the same numbers.** `s₀` is the state after the first
pass, `s` after the last fill, `t` and `u` the settled free money of taker and maker. -/
theorem whole_ok {p q : Purse} {vs : List (Offer × Filled)} {s₀ s : St} {oldT oldM : Bool}
    {t u lockT mmT imT lockM mmM imM : UInt64} (few : vs.length ≤ 8)
    (each : ∀ v ∈ vs, v.1.run.eval = .ok (resultOf v.2))
    (added : Added s₀ s (vs.map (·.2)))
    (zero : s₀.dT = 0 ∧ s₀.fT = 0 ∧ s₀.gT = 0 ∧ s₀.pT = 0 ∧ s₀.dM = 0 ∧ s₀.fM = 0 ∧ s₀.gM = 0 ∧ s₀.pM = 0)
    (counts : s₀.counts.toNat = 2 ^ 32 * ofBool oldT + 2 ^ 33 * ofBool oldM)
    (startT : p.sum = ⟨0, 0, 0, 0, false⟩) (startM : q.sum = ⟨0, 0, 0, 0, false⟩)
    (inT : Within p (takers (results vs))) (inM : Within q (lps (results vs)))
    (settleT : (settled p.free s.dT s.fT s.gT s.pT).eval = .ok t)
    (settleM : (settled q.free s.dM s.fM s.gM s.pM).eval = .ok u)
    (recT : Records p (takers (results vs)) t lockT mmT imT) (recM : Records q (lps (results vs)) u lockM mmM imM)
    (checkT : (check (s.counts &&& 0xFFFF) s.gT s.pT ((s.counts >>> 32) &&& 1)
      (topAll (loose t) ((results vs).map (·.2.x))).1.free lockT mmT imT).eval = .ok ())
    (checkM : (check ((s.counts >>> 16) &&& 0xFFFF) s.gM s.pM ((s.counts >>> 33) &&& 1)
      (topAll (loose u) ((results vs).map (·.2.y))).1.free lockM mmM imM).eval = .ok ()) :
    ∃ x y, (batch (!oldT) (!oldM) p q (vs.map (·.1))).eval = .ok (results vs, x, y) ∧
      (x.1.free = (topAll (loose t) ((results vs).map (·.2.x))).1.free ∧ x.1.locked = lockT ∧ x.1.allMm = mmT ∧
        x.1.allIm = imT ∧ x.2 = (topAll (loose t) ((results vs).map (·.2.x))).2) ∧
      (y.1.free = (topAll (loose u) ((results vs).map (·.2.y))).1.free ∧ y.1.locked = lockM ∧ y.1.allMm = mmM ∧
        y.1.allIm = imM ∧ y.2 = (topAll (loose u) ((results vs).map (·.2.y))).2) := by
  have newT : (takers (results vs)).map (·.new) = (results vs).map (·.2.x) := by
    simp only [takers, List.map_map]
    rfl
  have newM : (lps (results vs)).map (·.new) = (results vs).map (·.2.y) := by
    simp only [lps, List.map_map]
    rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := zero
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := added
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [z1, z, Nat.zero_add] at a1
  rw [z2, z, Nat.zero_add] at a2
  rw [z3, z, Nat.zero_add] at a3
  rw [z4, z, Nat.zero_add] at a4
  rw [z5, z, Nat.zero_add] at a6
  rw [z6, z, Nat.zero_add] at a7
  rw [z7, z, Nat.zero_add] at a8
  rw [z8, z, Nat.zero_add] at a9
  simp only [List.map_map] at a1 a2 a3 a4 a5 a6 a7 a8 a9
  have flagT := flags_le (vs := vs.map (·.2)) (·.n.needsInitial)
  have flagM := flags_le (vs := vs.map (·.2)) (·.k.needsInitial)
  have posT := flags_pos (vs := vs.map (·.2)) (·.n.needsInitial)
  have posM := flags_pos (vs := vs.map (·.2)) (·.k.needsInitial)
  simp only [List.map_map, List.length_map] at flagT flagM posT posM
  have one (b : Bool) : ofBool b ≤ 1 := by cases b <;> decide
  obtain ⟨c1, c2, c3, c4⟩ := counts_are (w := s.counts) (Nat.le_trans flagT few) (Nat.le_trans flagM few) (one oldT)
    (one oldM) (by rw [a5, counts]; rfl)
  have needs {w : UInt64} {k : Nat} (h : w.toNat = k) : (w != 0) = true ↔ k ≠ 0 := by
    rw [bne_iff_ne, ← h, ne_eq, ne_eq, ← UInt64.toNat_inj]
    rfl
  have flag {w : UInt64} {b : Bool} (h : w.toNat = ofBool b) : (w == 0) = !b := by
    cases b
    · exact beq_iff_eq.mpr (UInt64.toNat_inj.mp h)
    · refine beq_eq_false_iff_ne.mpr fun e => ?_
      rw [e] at h
      exact absurd h (by decide)
  have shortT : ∀ x ∈ takers (results vs), x.new.lock ≤ x.new.mm := by
    intro x hx
    simp only [takers, results, List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact (run_short (each v hv)).1
  have shortM : ∀ x ∈ lps (results vs), x.new.lock ≤ x.new.mm := by
    intro x hx
    simp only [lps, results, List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact (run_short (each v hv)).2
  have sumsT : Sums (takers (results vs)) s.dT s.fT s.gT s.pT (s.counts &&& 0xFFFF != 0) := by
    constructor
    case need =>
      rw [needs c1]
      refine posT.trans ?_
      simp only [takers, results, List.map_map, any_map]
      rfl
    all_goals
      simp only [total, takers, results, List.map_map]
      assumption
  have sumsM : Sums (lps (results vs)) s.dM s.fM s.gM s.pM ((s.counts >>> 16) &&& 0xFFFF != 0) := by
    constructor
    case need =>
      rw [needs c2]
      refine posM.trans ?_
      simp only [lps, results, List.map_map, any_map]
      rfl
    all_goals
      simp only [total, lps, results, List.map_map]
      assumption
  simp only [Impl.TradeRecords.check, flag c3] at checkT
  simp only [Impl.TradeRecords.check, flag c4] at checkM
  rw [← newT] at checkT ⊢
  rw [← newM] at checkM ⊢
  obtain ⟨p1, p2, h1, h2, h3, h4⟩ := side_ok startT inT shortT sumsT settleT recT.lock recT.mm recT.im checkT
  obtain ⟨q1, q2, k1, k2, k3, k4⟩ := side_ok startM inM shortM sumsM settleM recM.lock recM.mm recM.im checkM
  have names : (results vs).map (·.1) = vs.map (·.1) := by
    simp only [results, List.map_map]
    rfl
  have runs : ∀ r ∈ results vs, r.1.run.eval = .ok r.2 := by
    intro r hr
    simp only [results, List.mem_map] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    exact each v hv
  refine ⟨topAll p2 ((takers (results vs)).map (·.new)), topAll q2 ((lps (results vs)).map (·.new)), ?_, ?_, ?_⟩
  · exact batch_iff.mpr ⟨names, runs, ⟨p1, p2, h1, h2, by rw [newT], h3⟩, q1, q2, k1, k2, by rw [newM], k3⟩
  · rw [h4]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [k4]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Core.Proofs.TradeSums
