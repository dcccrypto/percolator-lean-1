import Percolator.Core.Proofs.CrossMarginWorth

/-!
# Cross margin in full (5): `EveryGainBecomesCash` (`Audit/Headline.lean`)
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exit (Unsigned)
open Percolator.Core.Audit.PortfolioText (Call)

/-! ### Closing `everyGainBecomesCash_of`: `Balanced` + `PaysOwnLosses` + `VaultCovers` bounds `openResult` -/

theorem scale_pos : (0 : Int) < (POS_SCALE.toNat * K_SCALE.toNat : Nat) := by
  simp_all only [POS_SCALE, UInt64.reduceToNat, K_SCALE, Nat.reduceMul, Int.cast_ofNat_Int,
    Int.reduceLT]

theorem int_scale_mul_ediv_le (x : Int) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (x / (POS_SCALE.toNat * K_SCALE.toNat : Nat)) ≤ x := by
  have hd : (0 : Int) < (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_lem := @scale_pos
    simp_all only [Int.natCast_mul]
  have h_lem := @Int.mul_ediv_self_le
  simp_all only [Int.natCast_mul, ne_eq, ge_iff_le]
  apply @h_lem
  simp_all only [Int.mul_ne_zero_iff, ne_eq, Int.natCast_eq_zero]
  decide

theorem leg_due_lower_bound_mkt_pos {c : Chain} {l : Rec.Leg}
    (hne : l.side ≠ SIDE_FLAT) (hpos : (0 : Int) ≤ Lent.open_ (marketAt c l.market) l) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c l : Int) ≤
      Lent.open_ (marketAt c l.market) l +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) := by
  have hd : (0 : Int) < (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_lem := @scale_pos
    simp_all only [ne_eq, Int.natCast_mul]
  have hdiv : 0 ≤ Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_use := Int.ediv_nonneg hpos (Int.le_of_lt hd)
    simp_all only [ne_eq, Int.natCast_mul]
  have hop :
    (openResult c l : Int) =
      Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_use := hdiv
    simp_all only [ne_eq, Lent.open_, Int.natCast_mul, openResult, rawResult, ↓reduceIte,
      Int.ofNat_toNat]
    (omega)
  have hmul :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c l : Int) ≤
      Lent.open_ (marketAt c l.market) l :=
    by
    have h_use := hop
    have h_lem := @int_scale_mul_ediv_le
    simp_all only [ne_eq, Int.natCast_mul]
  have hnn :
    (0 : Int) ≤
      (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) :=
    by
    have h_use := hd
    simp_all only [ne_eq, Int.natCast_mul, ge_iff_le]
    (grind [])
  simp_all only [ne_eq, Int.natCast_mul, ge_iff_le]
  (omega)

theorem leg_due_lower_bound_mkt_neg {c : Chain} {l : Rec.Leg}
    (hne : l.side ≠ SIDE_FLAT) (fit : -(most : Int) ≤ rawResult c l)
    (hneg : Lent.open_ (marketAt c l.market) l < 0) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c l : Int) ≤
      Lent.open_ (marketAt c l.market) l +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) := by
  have hd : (0 : Int) < (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_lem := @scale_pos
    simp_all only [ne_eq, Int.natCast_mul]
  have hmul_le :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        (Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat)) ≤
      Lent.open_ (marketAt c l.market) l :=
    by
    have h_lem := @int_scale_mul_ediv_le
    simp_all only [ne_eq, Int.natCast_mul]
  have hdiv_le : Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat) ≤ 0 :=
    by
    have h_use := hmul_le
    have h_use_1 := hneg
    have h_use_2 := hd
    have h_lem := @Int.le_of_mul_le_mul_left
    simp_all only [ne_eq, Int.natCast_mul, ge_iff_le]
    apply @h_lem
    simp_all only [Int.mul_zero]
    (rotate_left 1;
      (focus { exact hd
        });
      rotate_right 1)
    (omega)
  have hop0 : openResult c l = 0 := by
    have h_use := hdiv_le
    simp_all only [ne_eq, rawResult, ↓reduceIte, Lent.open_, Int.natCast_mul, openResult,
      Int.toNat_eq_zero]
  have hres :
    result c l = Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_use := hdiv_le
    have h_use_1 := fit
    simp_all only [ne_eq, rawResult, ↓reduceIte, Lent.open_, Int.natCast_mul, result,
      PortfolioText.resultOf]
    (omega)
  have hsb :
    -(Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat)) ≤
      (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) :=
    by
    have h_use := hres
    simp_all only [ne_eq, Int.natCast_mul, shortBy, booked, ge_iff_le]
    (omega)
  have hmul_sb :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        (-(Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat))) ≤
      (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) :=
    by
    have h_use :
      ∀ {x_0 : Int},
        0 ≤ x_0 →
          x_0 * -(Lent.open_ (marketAt c l.market) l / (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int)) ≤
            x_0 * ((↑(shortBy c l) : Int) + (↑l.lockedMm.toNat : Int) + (↑l.posPnl.toNat : Int)) :=
      Int.mul_le_mul_of_nonneg_left hsb
    simp_all only [ne_eq, Int.natCast_mul, Int.mul_le_mul_left]
  (grind [])

theorem leg_due_lower_bound_mkt {c : Chain} {l : Rec.Leg}
    (hne : l.side ≠ SIDE_FLAT) (fit : -(most : Int) ≤ rawResult c l) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c l : Int) ≤
      Lent.open_ (marketAt c l.market) l +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) := by
  by_cases h_case_39 : (0 : Int) ≤ Lent.open_ (marketAt c l.market) l
  · have fwd :
      HMul.hMul (α := Int) (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) (↑(openResult c l) : Int) ≤
        Lent.open_ (marketAt c l.market) l +
          (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
            (HAdd.hAdd (α := Int) (↑(shortBy c l) : Int) (↑l.lockedMm.toNat : Int) +
              (↑l.posPnl.toNat : Int)) :=
      leg_due_lower_bound_mkt_pos hne h_case_39
    simp_all only [ne_eq, Int.natCast_mul]
  · have h_lem_1 := @leg_due_lower_bound_mkt_neg
    simp_all only [ne_eq, Int.not_le, Int.natCast_mul, not_false_eq_true]

theorem leg_due_lower_bound {c : Chain} {k : Pubkey} {l : Rec.Leg}
    (hlm : l.market = k) (hne : l.side ≠ SIDE_FLAT) (fit : -(most : Int) ≤ rawResult c l) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c l : Int) ≤
      Lent.open_ (marketAt c k) l +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) := by
  have h_use := leg_due_lower_bound_mkt hne fit
  subst hlm
  simp_all only [ne_eq, Int.natCast_mul]

theorem held_due_lower_bound_cons {c : Chain} {k : Pubkey} (head : Rec.Leg) (tail : List Rec.Leg)
    (hlm : head.market = k) (hne : head.side ≠ SIDE_FLAT) (hfit : -(most : Int) ≤ rawResult c head)
    (ih : (POS_SCALE.toNat * K_SCALE.toNat : Nat) * ((tail.map (openResult c)).sum : Int) ≤
      (tail.map (Lent.open_ (marketAt c k))).sum +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          ((tail.map (shortBy c)).sum + (tail.map (·.lockedMm.toNat)).sum + (tail.map (·.posPnl.toNat)).sum : Int)) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (((head :: tail).map (openResult c)).sum : Int) ≤
      ((head :: tail).map (Lent.open_ (marketAt c k))).sum +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((head :: tail).map (shortBy c)).sum + ((head :: tail).map (·.lockedMm.toNat)).sum +
            ((head :: tail).map (·.posPnl.toNat)).sum : Int) := by
  have h1 :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c head : Int) ≤
      Lent.open_ (marketAt c k) head +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (shortBy c head + head.lockedMm.toNat + head.posPnl.toNat : Int) :=
    by
    have h_use := leg_due_lower_bound hlm hne hfit
    subst hlm
    simp_all only [ne_eq, Int.natCast_mul, Int.mul_add]
  subst hlm
  simp_all only [ne_eq, Int.natCast_mul, Int.mul_add, List.map_cons, List.sum_cons, Int.natCast_add,
    ge_iff_le]
  (omega)

theorem held_due_lower_bound {c : Chain} {k : Pubkey} : ∀ (ls : List Rec.Leg),
    (∀ l ∈ ls, l.market = k ∧ l.side ≠ SIDE_FLAT ∧ -(most : Int) ≤ rawResult c l) →
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * ((ls.map (openResult c)).sum : Int) ≤
      (ls.map (Lent.open_ (marketAt c k))).sum +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          ((ls.map (shortBy c)).sum + (ls.map (·.lockedMm.toNat)).sum + (ls.map (·.posPnl.toNat)).sum : Int) := by
  intro ls
  intro _
  set_option tactic.hygienic false in induction ls
  ·
    simp_all only [List.not_mem_nil, ne_eq, false_implies, implies_true, Int.natCast_mul,
      List.map_nil, List.sum_nil, Int.cast_ofNat_Int, Int.mul_zero, Int.add_zero, Std.le_refl]
  · rename_i a
    simp_all only [List.mem_cons, or_true, ne_eq, not_false_eq_true, and_self, implies_true,
      Int.natCast_mul, forall_const, forall_eq_or_imp, List.map_cons, List.sum_cons,
      Int.natCast_add]
    obtain ⟨left, right⟩ := a
    obtain ⟨left, right_1⟩ := left
    obtain ⟨left_1, right_1⟩ := right_1
    subst left
    apply
      (id (by simpa [List.mem_cons] using @held_due_lower_bound_cons) :
        ∀ {c : Chain} {k : Pubkey} (head : Rec.Leg) (tail : List Rec.Leg),
          head.market = k →
            ¬head.side = SIDE_FLAT →
              -(↑most : Int) ≤ rawResult c head →
                (↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int) *
                      (↑(List.map (openResult c) tail).sum : Int) ≤
                    (List.map (Lent.open_ (marketAt c k)) tail).sum +
                      (↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int) *
                        ((↑(List.map (shortBy c) tail).sum : Int) +
                            (↑(List.map (fun (x : Rec.Leg) => x.lockedMm.toNat) tail).sum : Int) +
                          (↑(List.map (fun (x : Rec.Leg) => x.posPnl.toNat) tail).sum : Int)) →
                  (↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int) *
                      ((↑(openResult c head) : Int) + (↑(List.map (openResult c) tail).sum : Int)) ≤
                    Lent.open_ (marketAt c k) head +
                        (List.map (Lent.open_ (marketAt c k)) tail).sum +
                      (↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int) *
                        ((↑(shortBy c head) : Int) + (↑(List.map (shortBy c) tail).sum : Int) +
                            ((↑head.lockedMm.toNat : Int) +
                              (↑(List.map (fun (x : Rec.Leg) => x.lockedMm.toNat) tail).sum :
                                Int)) +
                          ((↑head.posPnl.toNat : Int) +
                            (↑(List.map (fun (x : Rec.Leg) => x.posPnl.toNat) tail).sum : Int))))
    · simp_all only
    · simp_all only [not_false_eq_true]
    · simp_all only
    · simp_all only

theorem held_sum_eq_filter (f : Rec.Leg → Nat) (k : Pubkey) : ∀ (ls : List Rec.Leg),
    (∀ l ∈ ls, l.side = SIDE_FLAT → f l = 0) →
    (((ls.filter (·.side ≠ SIDE_FLAT)).filter (·.market = k)).map f).sum =
      ((ls.filter (·.market = k)).map f).sum := by
  intro ls
  intro _
  set_option tactic.hygienic false in induction ls
  ·
    simp_all only [List.not_mem_nil, false_implies, implies_true, ne_eq, decide_not,
      List.filter_nil, List.map_nil, List.sum_nil]
  · rename_i a
    simp_all only [List.mem_cons, or_true, implies_true, ne_eq, decide_not, List.filter_filter,
      forall_const, forall_eq_or_imp]
    obtain ⟨left, right⟩ := a
    (grind [])

theorem held_sum_le_all (f : Rec.Leg → Nat) (k : Pubkey) (ls : List Rec.Leg) :
    (((ls.filter (·.side ≠ SIDE_FLAT)).filter (·.market = k)).map f).sum ≤ (ls.map f).sum := by
  simp_all only [ne_eq, decide_not, List.filter_filter]
  apply Percolator.Core.Proofs.CrossMarginFull.sum_filter_le

theorem held_sum_le_filter (f : Rec.Leg → Nat) (k : Pubkey) : ∀ (ls : List Rec.Leg),
    (((ls.filter (·.side ≠ SIDE_FLAT)).filter (·.market = k)).map f).sum ≤
      ((ls.filter (·.market = k)).map f).sum := by
  intro ls
  set_option tactic.hygienic false in induction ls
  · simp_all only [ne_eq, decide_not, List.filter_nil, List.map_nil, List.sum_nil, Std.le_refl]
  · simp_all only [ne_eq, decide_not, List.filter_filter]
    (grind [])

theorem lent_held_sum_eq_filter (c : Chain) (q k : Pubkey) (f : Rec.Leg → Nat)
    (hz : ∀ l ∈ positions c q, l.side = SIDE_FLAT → f l = 0) :
    ((Lent.held c q k).map f).sum = (((positions c q).filter (·.market = k)).map f).sum := by
  have fwd :
    (List.map f
          (List.filter (fun (x : Rec.Leg) => decide (x.market = k))
            (List.filter (fun (x : Rec.Leg) => decide (x.side ≠ SIDE_FLAT)) (positions c q)))).sum =
      (List.map f (List.filter (fun (x : Rec.Leg) => decide (x.market = k)) (positions c q))).sum :=
    held_sum_eq_filter f k (positions c q) hz
  have fwd_1 :
    (List.map f
          (List.filter (fun (x : Rec.Leg) => decide (x.market = q))
            (List.filter (fun (x : Rec.Leg) => decide (x.side ≠ SIDE_FLAT)) (positions c q)))).sum =
      (List.map f (List.filter (fun (x : Rec.Leg) => decide (x.market = q)) (positions c q))).sum :=
    held_sum_eq_filter f q (positions c q) hz
  simp_all only [ne_eq, decide_not, List.filter_filter, Lent.held, sided]

theorem held_sum_le_all_and (f : Rec.Leg → Nat) (k : Pubkey) (ls : List Rec.Leg) :
    ((ls.filter (fun l => decide (l.market = k) && !decide (l.side = SIDE_FLAT))).map f).sum ≤
      (ls.map f).sum := by
  apply Percolator.Core.Proofs.CrossMarginFull.sum_filter_le

theorem held_sum_le_filter_and (f : Rec.Leg → Nat) (k : Pubkey) : ∀ (ls : List Rec.Leg),
    ((ls.filter (fun l => decide (l.market = k) && !decide (l.side = SIDE_FLAT))).map f).sum ≤
      ((ls.filter (·.market = k)).map f).sum := by
  intro ls
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.filter_nil, List.map_nil, List.sum_nil, Std.le_refl]
  · (grind [])

theorem openResult_flat_zero (c : Chain) (l : Rec.Leg) (hz : l.side = SIDE_FLAT) :
    openResult c l = 0 := by
  simp_all only [openResult, rawResult, ↓reduceIte, Int.toNat_zero]

theorem sumOf_eq_positions (f : Rec.Leg → UInt64) (c : Chain) (q : Pubkey) :
    sumOf f (c.acctOrEmpty q).data = ((positions c q).map (fun l => (f l).toNat)).sum := by
  have h_use := Proofs.PortfolioThen.active_sum f (c.acctOrEmpty q).data
  simp_all only [Call.sum, ne_eq, decide_not, positions]

theorem lockedMm_sum_eq_totalLockedMm {c : Chain} {pid dex q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) :
    ((positions c q).map (·.lockedMm.toNat)).sum = (portfolioAt c q).totalLockedMm.toNat := by
  have se : (portfolioAt c q).totalLockedMm.toNat = sumOf Rec.Leg.lockedMm (c.acctOrEmpty q).data :=
    by
    have h_use := sane.2.1 q isQ
    simp_all only [SumsExact, ne_eq, Nat.reducePow, portfolioAt]
  have h_use := sumOf_eq_positions Rec.Leg.lockedMm c q
  have h_use_1 := se
  simp_all only

theorem lent_held_sum_le_all (c : Chain) (q k : Pubkey) (f : Rec.Leg → Nat) :
    ((Lent.held c q k).map f).sum ≤ ((positions c q).map f).sum := by
  have h_use := held_sum_le_all_and f k (positions c q)
  simp_all only [Lent.held, sided, ne_eq, decide_not, List.filter_filter]

theorem lent_held_sum_le_filter (c : Chain) (q k : Pubkey) (f : Rec.Leg → Nat) :
    ((Lent.held c q k).map f).sum ≤ (((positions c q).filter (·.market = k)).map f).sum := by
  have h_use := held_sum_le_filter_and f k (positions c q)
  simp_all only [Lent.held, sided, ne_eq, decide_not, List.filter_filter]

theorem int_scale_three_le {s : Int} {a b c A B C : Nat} (hs : 0 < s)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    s * ((a : Int) + (b : Int) + (c : Int)) ≤ s * (((A + B : Nat) : Int) + (C : Int)) := by
  simp_all only [Int.natCast_add, Int.mul_le_mul_left]
  (omega)

theorem int_due_combine {s op due : Int} {a b c A B C : Nat} (hs : 0 < s)
    (h1 : s * op ≤ due + s * ((a : Int) + (b : Int) + (c : Int)))
    (h2 : (a : Int) + (b : Int) + (c : Int) ≤ (A : Int) + (B : Int) + (C : Int)) :
    s * op ≤ due + s * (((A + B : Nat) : Int) + (C : Int)) := by
  have mul_h : s * ((a : Int) + (b : Int) + (c : Int)) ≤ s * ((A : Int) + (B : Int) + (C : Int)) :=
    by
    have h_use := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hs)
    simp_all only [Int.mul_le_mul_left]
  (grind [Int.natCast_add])

theorem int_due_combine_nat {s op due : Int} {a b c A B C : Nat} (hs : 0 < s)
    (h1 : s * op ≤ due + s * ((a + b + c : Nat) : Int))
    (h2 : (a : Int) + (b : Int) + (c : Int) ≤ (A : Int) + (B : Int) + (C : Int)) :
    s * op ≤ due + s * (((A + B : Nat) : Int) + (C : Int)) := by
  have h_use :
    ∀ {x_0 x_1 : Int} {x_2 x_3 x_4 x_5 x_6 x_7 : Nat},
      s * x_0 ≤ x_1 + s * ((↑x_2 : Int) + (↑x_3 : Int) + (↑x_4 : Int)) →
        (↑x_2 : Int) + (↑x_3 : Int) + (↑x_4 : Int) ≤ (↑x_5 : Int) + (↑x_6 : Int) + (↑x_7 : Int) →
          s * x_0 ≤ x_1 + s * ((↑(x_5 + x_6) : Int) + (↑x_7 : Int)) :=
    int_due_combine hs
  simp_all only [Int.natCast_add, ge_iff_le]
  have fwd : s * op ≤ due + s * (HAdd.hAdd (α := Int) (↑A : Int) (↑B : Int) + (↑C : Int)) :=
    h_use h1 h2
  simp_all only


theorem portfolio_due_lower_bound_held {c : Chain} {pid dex k q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q)
    (fit : ∀ l ∈ positions c q, LossesFit c pid dex l.market) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (((Lent.held c q k).map (openResult c)).sum : Int) ≤
      Lent.due c q k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((Lent.held c q k).map (shortBy c)).sum + ((Lent.held c q k).map (·.lockedMm.toNat)).sum +
            ((Lent.held c q k).map (·.posPnl.toNat)).sum : Int) := by
  have h_sub :
    ∀ l ∈ Lent.held c q k, l.market = k ∧ l.side ≠ SIDE_FLAT ∧ -(most : Int) ≤ rawResult c l :=
    by
    intro l
    intro _
    have h_use : ∀ {x_0 : Rec.Leg}, x_0 ∈ positions c q → -(↑most : Int) ≤ rawResult c x_0 :=
      lossesFit_rawResult sane isQ fit
    simp_all only [Lent.held, sided, ne_eq, decide_not, List.filter_filter, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      List.mem_filter, not_false_eq_true, and_self]
  have h_use := held_due_lower_bound (Lent.held c q k) h_sub
  simp_all only [ne_eq, Int.natCast_mul, Lent.due]

theorem portfolio_due_lower_bound_held_eq {c : Chain} {pid dex k q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q)
    (fit : ∀ l ∈ positions c q, LossesFit c pid dex l.market) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        ((((positions c q).filter (·.market = k)).map (openResult c)).sum : Int) ≤
      Lent.due c q k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((Lent.held c q k).map (shortBy c)).sum + ((Lent.held c q k).map (·.lockedMm.toNat)).sum +
            ((Lent.held c q k).map (·.posPnl.toNat)).sum : Int) := by
  have eq_op :
    ((Lent.held c q k).map (openResult c)).sum =
      (((positions c q).filter (·.market = k)).map (openResult c)).sum :=
    by
    have h_use := lent_held_sum_eq_filter c q k (openResult c)
    simp_all only [implies_true, forall_const, openResult_flat_zero]
  have h_use := portfolio_due_lower_bound_held (k := k) sane isQ fit
  simp_all only [Int.natCast_mul]

theorem portfolio_due_lower_bound_sum {c : Chain} {pid dex k q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) (pays : PaysOwnLosses c q) :
    (((Lent.held c q k).map (shortBy c)).sum : Int) + (((Lent.held c q k).map (·.lockedMm.toNat)).sum : Int) +
      (((Lent.held c q k).map (·.posPnl.toNat)).sum : Int) ≤
    ((portfolioAt c q).capital.toNat : Int) + ((portfolioAt c q).totalLockedMm.toNat : Int) +
      ((((positions c q).filter (·.market = k)).map (·.posPnl.toNat)).sum : Int) := by
  have le_sb : ((Lent.held c q k).map (shortBy c)).sum ≤ (portfolioAt c q).capital.toNat :=
    by
    have h_use := Nat.le_trans (lent_held_sum_le_all c q k (shortBy c)) pays
    simp_all only [PaysOwnLosses]
  have le_mm :
    ((Lent.held c q k).map (·.lockedMm.toNat)).sum ≤ (portfolioAt c q).totalLockedMm.toNat :=
    by
    have h_use :=
      Nat.le_trans (lent_held_sum_le_all c q k (·.lockedMm.toNat))
        (Nat.le_of_eq (lockedMm_sum_eq_totalLockedMm sane isQ))
    simp_all only
  have le_pnl :
    ((Lent.held c q k).map (·.posPnl.toNat)).sum ≤
      (((positions c q).filter (·.market = k)).map (·.posPnl.toNat)).sum :=
    by
    have h_use := lent_held_sum_le_filter c q k (·.posPnl.toNat)
    simp_all only
  have le_mm_int :
    ((Lent.held c q k).map (fun x => (x.lockedMm.toNat : Int))).sum ≤
      (portfolioAt c q).totalLockedMm.toNat :=
    by
    have h_use := le_mm
    simp_all only [list_map_natCast_sum, Int.ofNat_le]
  have le_pnl_int :
    ((Lent.held c q k).map (fun x => (x.posPnl.toNat : Int))).sum ≤
      (((positions c q).filter (·.market = k)).map (fun x => (x.posPnl.toNat : Int))).sum :=
    by
    have h_use := le_pnl
    simp_all only [Int.ofNat_le, list_map_natCast_sum]
  have h_use := Int.add_le_add (Int.add_le_add (Int.ofNat_le.mpr le_sb) le_mm_int) le_pnl_int
  simp_all only

theorem portfolio_due_lower_bound_sum_nat {c : Chain} {pid dex k q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) (pays : PaysOwnLosses c q) :
    ((((Lent.held c q k).map (shortBy c)).sum : Nat) : Int) +
        ((((Lent.held c q k).map (·.lockedMm.toNat)).sum : Nat) : Int) +
      ((((Lent.held c q k).map (·.posPnl.toNat)).sum : Nat) : Int) ≤
    ((portfolioAt c q).capital.toNat : Int) + ((portfolioAt c q).totalLockedMm.toNat : Int) +
      (((((positions c q).filter (·.market = k)).map (·.posPnl.toNat)).sum : Nat) : Int) := by
  have h_use := portfolio_due_lower_bound_sum (k := k) sane isQ pays
  simp_all only [list_map_natCast_sum]

theorem portfolio_due_lower_bound {c : Chain} {pid dex k q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) (pays : PaysOwnLosses c q)
    (fit : ∀ l ∈ positions c q, LossesFit c pid dex l.market) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        ((((positions c q).filter (·.market = k)).map (openResult c)).sum : Int) ≤
      Lent.due c q k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat : Nat) +
            (((positions c q).filter (·.market = k)).map (·.posPnl.toNat)).sum : Int) := by
  have h_use :=
    int_due_combine_nat scale_pos (portfolio_due_lower_bound_held_eq (k := k) sane isQ fit)
      (portfolio_due_lower_bound_sum_nat (k := k) sane isQ pays)
  simp_all only [Int.natCast_mul, Int.natCast_add]

theorem int_scale_add_comb {s a b c d e f g h : Int}
    (h1 : s * a ≤ c + s * (e + g)) (h2 : s * b ≤ d + s * (f + h)) :
    s * (a + b) ≤ (c + d) + s * ((e + f) + (g + h)) := by
  simp_all only [Int.mul_add]
  (omega)

theorem dues_traders_lower_bound_cons {c : Chain} {pid dex k : Pubkey}
    (sane : Sane c pid dex) (head : Pubkey) (tail : List Pubkey)
    (isH : PortfolioOf c pid dex head) (paysH : PaysOwnLosses c head)
    (fitH : ∀ l ∈ positions c head, LossesFit c pid dex l.market)
    (fitT : ∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market)
    (ih : (∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market) →
      (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c tail k (openResult c) : Int) ≤
        Lent.dues c tail k +
          (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
            ((tail.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c tail k (·.posPnl.toNat) : Int)) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c (head :: tail) k (openResult c) : Int) ≤
      Lent.dues c (head :: tail) k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((head :: tail).map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
            heldIn c (head :: tail) k (·.posPnl.toNat) : Int) := by
  have h_ih :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c tail k (openResult c) : Int) ≤
      Lent.dues c tail k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          ((tail.map fun q =>
                  (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c tail k (·.posPnl.toNat) :
            Int) :=
    by
    have h_use := ih fitT
    simp_all only [Int.natCast_mul, heldIn, Lent.dues]
  have h1 :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        ((((positions c head).filter (·.market = k)).map (openResult c)).sum : Int) ≤
      Lent.due c head k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((portfolioAt c head).capital.toNat + (portfolioAt c head).totalLockedMm.toNat : Nat) +
              (((positions c head).filter (·.market = k)).map (·.posPnl.toNat)).sum :
            Int) :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
            (↑(List.map (openResult c)
                    (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                      (positions c head))).sum :
              Int) ≤
          Lent.due c head x_0 +
            (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
              ((↑((portfolioAt c head).capital.toNat + (portfolioAt c head).totalLockedMm.toNat) :
                  Int) +
                (↑(List.map (fun (x : Rec.Leg) => x.posPnl.toNat)
                        (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                          (positions c head))).sum :
                  Int)) :=
      portfolio_due_lower_bound sane isH paysH fitH
    simp_all only [Int.natCast_mul, heldIn, Lent.dues, Int.natCast_add]
  have h_use := int_scale_add_comb h1 h_ih
  simp_all only [Int.natCast_mul, heldIn, Lent.dues, Int.natCast_add, List.map_cons, List.sum_cons]

theorem dues_traders_lower_bound_step {c : Chain} {pid dex k : Pubkey}
    (sane : Sane c pid dex) (head : Pubkey) (tail : List Pubkey)
    (isH : PortfolioOf c pid dex head) (paysH : PaysOwnLosses c head)
    (fitH : ∀ l ∈ positions c head, LossesFit c pid dex l.market)
    (fitT : ∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market)
    (ih : (∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market) →
      (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c tail k (openResult c) : Int) ≤
        Lent.dues c tail k +
          (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
            ((tail.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c tail k (·.posPnl.toNat) : Int)) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c (head :: tail) k (openResult c) : Int) ≤
      Lent.dues c (head :: tail) k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((portfolioAt c head).capital.toNat : Int) + (portfolioAt c head).totalLockedMm.toNat +
              (tail.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
            heldIn c (head :: tail) k (·.posPnl.toNat) : Int) := by
  have h :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c (head :: tail) k (openResult c) : Int) ≤
      Lent.dues c (head :: tail) k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((head :: tail).map fun q =>
                  (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c (head :: tail) k (·.posPnl.toNat) :
            Int) :=
    by
    have h_use := dues_traders_lower_bound_cons sane head tail isH paysH fitH fitT ih
    have fwd :
      HMul.hMul (α := Int) (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int)
          (↑(heldIn c tail k (openResult c)) : Int) ≤
        Lent.dues c tail k +
          (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
            HAdd.hAdd (α := Int)
              (↑(List.sum
                    (List.map
                      (fun (q : Pubkey) =>
                        (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                      tail)) :
                Int)
              (↑(heldIn c tail k fun (x : Rec.Leg) => x.posPnl.toNat) : Int) :=
      ih fitT
    simp_all only [Int.natCast_mul, List.map_cons, List.sum_cons, Int.natCast_add]
  have fwd :
    HMul.hMul (α := Int) (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int)
        (↑(heldIn c tail k (openResult c)) : Int) ≤
      Lent.dues c tail k +
        (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
          HAdd.hAdd (α := Int)
            (↑(List.sum
                  (List.map
                    (fun (q : Pubkey) =>
                      (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                    tail)) :
              Int)
            (↑(heldIn c tail k fun (x : Rec.Leg) => x.posPnl.toNat) : Int) :=
    ih fitT
  simp_all only [Int.natCast_mul, List.map_cons, List.sum_cons, Int.natCast_add]

theorem dues_traders_lower_bound_step2 {c : Chain} {pid dex k : Pubkey}
    (sane : Sane c pid dex) (head : Pubkey) (tail : List Pubkey)
    (isH : PortfolioOf c pid dex head) (paysH : PaysOwnLosses c head)
    (fitH : ∀ l ∈ positions c head, LossesFit c pid dex l.market)
    (fitT : ∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market)
    (ih : (∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market) →
      ((POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int)) * (heldIn c tail k (openResult c) : Int) ≤
        Lent.dues c tail k +
          ((POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int)) *
            ((tail.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c tail k (·.posPnl.toNat) : Int)) :
    ((POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int)) * (heldIn c (head :: tail) k (openResult c) : Int) ≤
      Lent.dues c (head :: tail) k +
        ((POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int)) *
          (((portfolioAt c head).capital.toNat : Int) + (portfolioAt c head).totalLockedMm.toNat +
              (tail.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
            heldIn c (head :: tail) k (·.posPnl.toNat) : Int) := by
  have h_use :
    ∀ {x_0 : Pubkey},
      ((∀ (q : Pubkey),
            q ∈ tail → ∀ (l : Rec.Leg), l ∈ positions c q → LossesFit c pid dex l.market) →
          (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) * (↑(heldIn c tail x_0 (openResult c)) : Int) ≤
            Lent.dues c tail x_0 +
              (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
                ((↑(List.map
                          (fun (q : Pubkey) =>
                            (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                          tail).sum :
                    Int) +
                  (↑(heldIn c tail x_0 fun (x : Rec.Leg) => x.posPnl.toNat) : Int))) →
        (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
            (↑(heldIn c (head :: tail) x_0 (openResult c)) : Int) ≤
          Lent.dues c (head :: tail) x_0 +
            (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
              ((↑(portfolioAt c head).capital.toNat : Int) +
                    (↑(portfolioAt c head).totalLockedMm.toNat : Int) +
                  (↑(List.map
                          (fun (q : Pubkey) =>
                            (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                          tail).sum :
                    Int) +
                (↑(heldIn c (head :: tail) x_0 fun (x : Rec.Leg) => x.posPnl.toNat) : Int)) :=
    dues_traders_lower_bound_step sane head tail isH paysH fitH fitT
  have fwd :
    HMul.hMul (α := Int) (↑POS_SCALE.toNat : Int) (↑K_SCALE.toNat : Int) *
        (↑(heldIn c tail k (openResult c)) : Int) ≤
      Lent.dues c tail k +
        HMul.hMul (α := Int) (↑POS_SCALE.toNat : Int) (↑K_SCALE.toNat : Int) *
          HAdd.hAdd (α := Int)
            (↑(List.sum
                  (List.map
                    (fun (q : Pubkey) =>
                      (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                    tail)) :
              Int)
            (↑(heldIn c tail k fun (x : Rec.Leg) => x.posPnl.toNat) : Int) :=
    ih fitT
  simp_all only [implies_true, Int.natCast_mul]

theorem dues_traders_lower_bound {c : Chain} {pid dex k : Pubkey}
    (sane : Sane c pid dex) : ∀ (ps : List Pubkey),
    (∀ q ∈ ps, PortfolioOf c pid dex q ∧ PaysOwnLosses c q) →
    (∀ q ∈ ps, ∀ l ∈ positions c q, LossesFit c pid dex l.market) →
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c ps k (openResult c) : Int) ≤
      Lent.dues c ps k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          ((ps.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
            heldIn c ps k (·.posPnl.toNat) : Int) := by
  intro ps
  intro _
  intro _
  have nil_case :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c [] k (openResult c) : Int) ≤
      Lent.dues c [] k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((([] : List Pubkey).map fun q =>
                  (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum) +
              heldIn c [] k (·.posPnl.toNat) :
            Int) :=
    by
    simp_all only [Int.natCast_mul, heldIn, List.map_nil, List.sum_nil, Int.cast_ofNat_Int,
      Int.mul_zero, Lent.dues, Int.add_zero, Std.le_refl]
  have h_use := nil_case
  set_option tactic.hygienic false in induction ps
  ·
    simp_all only [Int.natCast_mul, List.map_nil, List.sum_nil, Int.cast_ofNat_Int, Int.zero_add,
      List.not_mem_nil, false_implies, implies_true]
  · rename_i a a_1
    simp_all only [Int.natCast_mul, List.map_nil, List.sum_nil, Int.cast_ofNat_Int, Int.zero_add,
      List.mem_cons, or_true, and_self, implies_true, ge_iff_le, forall_const, forall_eq_or_imp,
      List.map_cons, List.sum_cons, Int.natCast_add]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right_1⟩ := a_1
    obtain ⟨left, right_2⟩ := left
    have fwd :
      HMul.hMul (α := Int) (↑POS_SCALE.toNat : Int) (↑K_SCALE.toNat : Int) *
          (↑(heldIn c (head :: tail) k (openResult c)) : Int) ≤
        Lent.dues c (head :: tail) k +
          HMul.hMul (α := Int) (↑POS_SCALE.toNat : Int) (↑K_SCALE.toNat : Int) *
            (HAdd.hAdd (α := Int) (↑(portfolioAt c head).capital.toNat : Int)
                  (↑(portfolioAt c head).totalLockedMm.toNat : Int) +
                (↑(List.sum
                      (List.map
                        (fun (q : Pubkey) =>
                          (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                        tail)) :
                  Int) +
              (↑(heldIn c (head :: tail) k fun (x : Rec.Leg) => x.posPnl.toNat) : Int)) :=
      dues_traders_lower_bound_step2 sane head tail left right_2 left_1 right_1 tail_ih
    simp_all only

theorem owedBy_market_ge_pool {c : Chain} {pid dex k : Pubkey} (mk : MarketOf c pid dex k) :
    (marketAt c k).realizedPool.toNat ≤ owedBy c pid dex k := by
  simp_all only [owedBy, ↓reduceIte]
  (omega)

theorem owedBy_portfolio_ge_money {c : Chain} {pid dex q : Pubkey} (isQ : PortfolioOf c pid dex q) :
    (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat ≤ owedBy c pid dex q := by
  simp_all only [owedBy, ↓reduceIte]
  (grind [owedBy, market_ne_portfolio])

theorem owedByAll_traders_ge_moneys {c : Chain} {pid dex : Pubkey} : ∀ (ps : List Pubkey),
    (∀ q ∈ ps, PortfolioOf c pid dex q) →
    (ps.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum ≤
      owedByAll c pid dex ps := by
  intro ps
  intro _
  set_option tactic.hygienic false in induction ps
  ·
    simp_all only [List.not_mem_nil, false_implies, implies_true, List.map_nil, List.sum_nil,
      owedByAll, Std.le_refl]
  · rename_i a
    simp_all only [List.mem_cons, or_true, implies_true, owedByAll, forall_const, forall_eq_or_imp,
      List.map_cons, List.sum_cons]
    obtain ⟨left, right⟩ := a
    have fwd :
      (portfolioAt c head).capital.toNat + (portfolioAt c head).totalLockedMm.toNat ≤
        owedBy c pid dex head :=
      owedBy_portfolio_ge_money left
    (omega)

theorem vault_covers_pool_moneys {c : Chain} {pid dex vault k : Pubkey} {traders : List Pubkey}
    (backed : VaultCovers c pid dex vault) (mk : MarketOf c pid dex k)
    (once : traders.Nodup) (are : ∀ q ∈ traders, PortfolioOf c pid dex q) :
    (marketAt c k).realizedPool.toNat +
        (traders.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum ≤
      tokens c vault := by
  have notMem : k ∉ traders := by
    have h_use := are
    simp_all only [implies_true]
    apply Not.intro
    intro a
    have fwd : PortfolioOf c pid dex k := h_use k a
    have fwd_1 : k ≠ k := market_ne_portfolio mk fwd
    simp_all only [ne_eq, not_true_eq_false]
  have nd : (k :: traders).Nodup := by
    have h_use := notMem
    have h_use_1 := once
    simp_all only [not_false_eq_true, List.nodup_cons, and_self]
  have cov : owedByAll c pid dex (k :: traders) ≤ tokens c vault :=
    by
    have h_use := backed (k :: traders) nd
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, owedByAll, List.map_cons,
      List.sum_cons]
  have h_use := owedBy_market_ge_pool mk
  have h_use_1 := owedByAll_traders_ge_moneys traders are
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, owedByAll, List.map_cons,
    List.sum_cons, ge_iff_le]
  (omega)

theorem heldIn_zero_of_no_leg_in_list (f : Rec.Leg → Nat) (k : Pubkey) : ∀ (ls : List Rec.Leg),
    (∀ l ∈ ls, l.market ≠ k) → ((ls.filter (·.market = k)).map f).sum = 0 := by
  intro ls
  intro _
  set_option tactic.hygienic false in induction ls
  ·
    simp_all only [List.not_mem_nil, ne_eq, false_implies, implies_true, List.filter_nil,
      List.map_nil, List.sum_nil]
  ·
    simp_all only [ne_eq, List.mem_cons, or_true, not_false_eq_true, implies_true, forall_const,
      forall_eq_or_imp, decide_false, Bool.false_eq_true, List.filter_cons_of_neg]

theorem heldIn_zero_of_no_leg {c : Chain} {k : Pubkey} (f : Rec.Leg → Nat) : ∀ (ps : List Pubkey),
    (¬ ∃ p ∈ ps, ∃ l ∈ positions c p, l.market = k) → heldIn c ps k f = 0 := by
  intro ps
  intro _
  set_option tactic.hygienic false in induction ps
  ·
    simp_all only [List.not_mem_nil, false_and, exists_const, not_false_eq_true, heldIn,
      List.map_nil, List.sum_nil]
  · rename_i a
    simp_all only [not_exists, not_and, heldIn, List.mem_cons, exists_eq_or_imp, not_or,
      List.map_cons, ne_eq, not_false_eq_true, implies_true, heldIn_zero_of_no_leg_in_list,
      List.sum_cons, Nat.zero_add]
    obtain ⟨left, right⟩ := a
    have fwd :
      (List.map f
            (List.filter (fun (x : Rec.Leg) => decide (x.market = k)) (positions c head))).sum =
        0 :=
      heldIn_zero_of_no_leg_in_list f k (positions c head) left
    simp_all only [ne_eq, not_false_eq_true, implies_true, heldIn_zero_of_no_leg_in_list]
    (grind [heldIn])

theorem int_mul_le_div_pos {d : Int} {a b : Nat} (hd : 0 < d) (h : d * (a : Int) ≤ d * (b : Int)) :
    a ≤ b := by
  have fwd : LE.le (α := Int) (↑a : Int) (↑b : Int) := Int.le_of_mul_le_mul_left h hd
  simp_all only [Int.mul_le_mul_left, Int.ofNat_le]

theorem dues_traders_le_room {c : Chain} {pid dex k : Pubkey} {traders : List Pubkey}
    (once : traders.Nodup) (are : ∀ q ∈ traders, PortfolioOf c pid dex q)
    (allTraders : ∀ p, PortfolioOf c pid dex p → positions c p ≠ [] → p ∈ traders)
    (bal : Lent.Balanced c pid dex k) :
    Lent.dues c traders k ≤ Lent.room (marketAt c k) := by
  have h_use :
    ∀ {x_0 : List Pubkey} {x_1 : Pubkey → Int},
      x_0.Nodup →
        (∀ (a : Pubkey), a ∈ traders → x_1 a ≠ 0 → a ∈ x_0) →
          (∀ (a : Pubkey), a ∈ x_0 → x_1 a ≠ 0 → a ∈ traders) →
            (List.map x_1 traders).sum = (List.map x_1 x_0).sum :=
    Lent.sums_agree once
  have h_use_1 := allTraders
  set_option tactic.hygienic false in cases h_case_145 : bal
  subst h_case_145
  simp_all only [ne_eq, not_false_eq_true, implies_true, Lent.dues, ge_iff_le]
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  (grind [Lent.dues, Lent.due_none])

theorem balanced_room_combine {s : Int} {op cap pnl pool lent owed : Nat} {d : Int}
    (hs : 0 < s) (dl : s * (op : Int) ≤ d + s * (cap + pnl : Int))
    (dues_le : d ≤ s * ((pool : Int) - lent - owed)) (pnl_le : pnl ≤ owed) :
    s * (op : Int) ≤ s * (pool + cap : Int) := by
  have h_sub :
    s * ((pool : Int) - lent - owed) = s * (pool : Int) - s * (lent : Int) - s * (owed : Int) := by
    simp_all only [Int.mul_sub]
  have h_pnl : s * (pnl : Int) ≤ s * (owed : Int) :=
    by
    have h_use := hs
    simp_all only [Int.mul_le_mul_left, Int.ofNat_le]
  have h_lent : (0 : Int) ≤ s * (lent : Int) :=
    by
    have h_use := hs
    simp_all only [Int.mul_le_mul_left, Int.ofNat_le, ge_iff_le]
    apply Int.mul_nonneg
    · (omega)
    · simp_all only [Int.natCast_nonneg]
  (grind [])

theorem balanced_noGainCap_in {c : Chain} {pid dex vault k : Pubkey} {traders : List Pubkey}
    (sane : Sane c pid dex) (backed : VaultCovers c pid dex vault)
    (once : traders.Nodup) (are : ∀ q ∈ traders, PortfolioOf c pid dex q)
    (allTraders : ∀ p, PortfolioOf c pid dex p → positions c p ≠ [] → p ∈ traders)
    (pays : ∀ q ∈ traders, PaysOwnLosses c q)
    (active_fit_owes : ∀ q ∈ traders, ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (mk : MarketOf c pid dex k)
    (capPrem : ∀ p ∈ traders, ∀ l ∈ positions c p, (marketAt c l.market).totalPosPnl.toNat + tokens c vault ≤ most)
    (hex : ∃ p ∈ traders, ∃ l ∈ positions c p, l.market = k) :
    (marketAt c k).totalPosPnl.toNat + heldIn c traders k (openResult c) ≤ most := by
  have active_fit_owes_k :
    (marketAt c k).status = STATUS_ACTIVE ∧ LossesFit c pid dex k ∧ Lent.Owes c pid dex k :=
    by
    have h_use := active_fit_owes
    simp_all only [ne_eq]
    obtain ⟨w, h⟩ := hex
    obtain ⟨left, right⟩ := h
    obtain ⟨w_1, h⟩ := right
    obtain ⟨left_1, right⟩ := h
    subst right
    have fwd :
      (marketAt c w_1.market).status = STATUS_ACTIVE ∧
        LossesFit c pid dex w_1.market ∧ Lent.Owes c pid dex w_1.market :=
      active_fit_owes w left w_1 left_1
    have fwd_1 : (marketAt c w_1.market).totalPosPnl.toNat + tokens c vault ≤ most :=
      capPrem w left w_1 left_1
    have fwd_2 : PaysOwnLosses c w := pays w left
    simp_all only [and_self]
  have bal : Lent.Balanced c pid dex k :=
    by
    have h_use := active_fit_owes_k.2.2 mk active_fit_owes_k.1
    simp_all only [ne_eq]
  have dues_le : Lent.dues c traders k ≤ Lent.room (marketAt c k) :=
    by
    have h_use := dues_traders_le_room once are allTraders bal
    simp_all only [ne_eq]
  have pnl_le : heldIn c traders k (·.posPnl.toNat) ≤ (marketAt c k).totalPosPnl.toNat :=
    by
    have h_use := sane.1 traders once are k mk
    simp_all only [ne_eq]
  have dl :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c traders k (openResult c) : Int) ≤
      Lent.dues c traders k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          ((traders.map fun q =>
                  (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c traders k (·.posPnl.toNat) :
            Int) :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        (∀ (q : Pubkey), q ∈ traders → PortfolioOf c pid dex q ∧ PaysOwnLosses c q) →
          (∀ (q : Pubkey),
              q ∈ traders → ∀ (l : Rec.Leg), l ∈ positions c q → LossesFit c pid dex l.market) →
            (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
                (↑(heldIn c traders x_0 (openResult c)) : Int) ≤
              Lent.dues c traders x_0 +
                (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
                  ((↑(List.map
                            (fun (q : Pubkey) =>
                              (portfolioAt c q).capital.toNat +
                                (portfolioAt c q).totalLockedMm.toNat)
                            traders).sum :
                      Int) +
                    (↑(heldIn c traders x_0 fun (x : Rec.Leg) => x.posPnl.toNat) : Int)) :=
      dues_traders_lower_bound sane traders
    have h_use_1 := are
    have h_use_2 := pays
    have h_use_3 := active_fit_owes
    simp_all only [implies_true, ne_eq, and_self, Int.natCast_mul, forall_const, ge_iff_le]
    obtain ⟨w, h⟩ := hex
    obtain ⟨left, right⟩ := active_fit_owes_k
    obtain ⟨left_1, right_1⟩ := h
    obtain ⟨left_2, right⟩ := right
    obtain ⟨w_1, h⟩ := right_1
    obtain ⟨left_3, right_1⟩ := h
    subst right_1
    have fwd :
      (marketAt c w_1.market).status = STATUS_ACTIVE ∧
        LossesFit c pid dex w_1.market ∧ Lent.Owes c pid dex w_1.market :=
      active_fit_owes w left_1 w_1 left_3
    have fwd_1 : (marketAt c w_1.market).totalPosPnl.toNat + tokens c vault ≤ most :=
      capPrem w left_1 w_1 left_3
    have fwd_2 : PaysOwnLosses c w := h_use_2 w left_1
    simp_all only
    obtain ⟨left, right⟩ := fwd
    obtain ⟨left_2, right⟩ := right
    (grind [])
  have mul_le :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c traders k (openResult c) : Int) ≤
      (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        ((marketAt c k).realizedPool.toNat +
            (traders.map fun q =>
                (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum :
          Int) :=
    by
    -- the two remainders only make the room smaller
    have whole : Lent.dues c traders k ≤ ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) *
        (((marketAt c k).realizedPool.toNat : Int) - (marketAt c k).crossMarginLent.toNat -
          (marketAt c k).totalPosPnl.toNat) := by
      have := dues_le
      unfold Lent.room at this
      omega
    have h_use := balanced_room_combine scale_pos dl whole pnl_le
    simp_all only [ne_eq, Lent.room, Int.natCast_mul]
  have le_pool_cap :
    heldIn c traders k (openResult c) ≤
      (marketAt c k).realizedPool.toNat +
        (traders.map fun q =>
            (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum :=
    by
    have h_use := int_mul_le_div_pos scale_pos mul_le
    simp_all only [ne_eq, Int.natCast_mul]
  have le_tok : heldIn c traders k (openResult c) ≤ tokens c vault :=
    by
    have h_use := le_pool_cap
    have h_use_1 := vault_covers_pool_moneys backed mk once are
    simp_all only [ne_eq, Int.natCast_mul, ge_iff_le]
    obtain ⟨w, h⟩ := hex
    obtain ⟨left, right⟩ := active_fit_owes_k
    obtain ⟨left_1, right_1⟩ := h
    obtain ⟨left_2, right⟩ := right
    obtain ⟨w_1, h⟩ := right_1
    obtain ⟨left_3, right_1⟩ := h
    subst right_1
    have fwd :
      (marketAt c w_1.market).status = STATUS_ACTIVE ∧
        LossesFit c pid dex w_1.market ∧ Lent.Owes c pid dex w_1.market :=
      active_fit_owes w left_1 w_1 left_3
    have fwd_1 : (marketAt c w_1.market).totalPosPnl.toNat + tokens c vault ≤ most :=
      capPrem w left_1 w_1 left_3
    have fwd_2 : PaysOwnLosses c w := pays w left_1
    simp_all only
    obtain ⟨left, right⟩ := fwd
    obtain ⟨left_2, right⟩ := right
    (omega)
  have h_use := capPrem
  have h_use_1 := le_tok
  simp_all only [ne_eq, Int.natCast_mul, ge_iff_le]
  obtain ⟨w, h⟩ := hex
  obtain ⟨left, right⟩ := active_fit_owes_k
  obtain ⟨left_1, right_1⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨w_1, h⟩ := right_1
  obtain ⟨left_3, right_1⟩ := h
  subst right_1
  have fwd :
    (marketAt c w_1.market).status = STATUS_ACTIVE ∧
      LossesFit c pid dex w_1.market ∧ Lent.Owes c pid dex w_1.market :=
    active_fit_owes w left_1 w_1 left_3
  have fwd_1 : (marketAt c w_1.market).totalPosPnl.toNat + tokens c vault ≤ most :=
    capPrem w left_1 w_1 left_3
  have fwd_2 : PaysOwnLosses c w := pays w left_1
  simp_all only
  obtain ⟨left, right⟩ := fwd
  obtain ⟨left_2, right⟩ := right
  (omega)

theorem balanced_noGainCap_out {c : Chain} {k : Pubkey} {traders : List Pubkey}
    (hno : ¬ ∃ p ∈ traders, ∃ l ∈ positions c p, l.market = k) :
    (marketAt c k).totalPosPnl.toNat + heldIn c traders k (openResult c) ≤ most := by
  have hz : heldIn c traders k (openResult c) = 0 :=
    by
    have h_use := heldIn_zero_of_no_leg (openResult c) traders hno
    simp_all only [not_exists, not_and]
  have hle : (marketAt c k).totalPosPnl.toNat ≤ most :=
    by
    simp_all only [not_exists, not_and, most, Nat.reducePow, Nat.add_one_sub_one]
    (grind [most, UInt64.toNat_lt_size])
  simp_all only [not_exists, not_and, Nat.add_zero]

theorem balanced_noGainCap {c : Chain} {pid dex vault : Pubkey} {traders : List Pubkey}
    (sane : Sane c pid dex) (backed : VaultCovers c pid dex vault)
    (once : traders.Nodup) (are : ∀ q ∈ traders, PortfolioOf c pid dex q)
    (allTraders : ∀ p, PortfolioOf c pid dex p → positions c p ≠ [] → p ∈ traders)
    (pays : ∀ q ∈ traders, PaysOwnLosses c q)
    (active_fit_owes : ∀ q ∈ traders, ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (capPrem : ∀ p ∈ traders, ∀ l ∈ positions c p, (marketAt c l.market).totalPosPnl.toNat + tokens c vault ≤ most) :
    NoGainCap c pid dex traders := by
  intro k
  intro _
  set_option tactic.hygienic false in
    cases h_case_166 : Classical.em (∃ p ∈ traders, ∃ l ∈ positions c p, l.market = k)
  · rename_i a
    have fwd : (marketAt c k).totalPosPnl.toNat + heldIn c traders k (openResult c) ≤ most :=
      balanced_noGainCap_in sane backed once are allTraders pays active_fit_owes a capPrem h
    simp_all only [ne_eq, not_true_eq_false, or_false]
  · have fwd : (marketAt c k).totalPosPnl.toNat + heldIn c traders k (openResult c) ≤ most :=
      balanced_noGainCap_out h
    simp_all only [ne_eq, not_false_eq_true, or_true]

theorem everyGainBecomesCash_finish {pid dex vault : Pubkey} {traders : List Pubkey} {c c1 c2 : Chain} {n1 n2 : Nat}
    (hn1 : n1 ≤ traders.length)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n1 + m) c'')
    (out1 : RoundOneOut c c1 pid dex vault traders)
    (w1 : ∀ p ∈ traders, worthNow c1 p = worthNow c p)
    (hn2 : n2 ≤ traders.length)
    (step2 : ∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c1 (n2 + m) c'')
    (out2 : RoundTwoOut c1 c2 pid dex vault traders) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned pid c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have u2 : Unsigned pid c1 n2 c2 :=
    by
    have h_use := Nat.add_zero n2 ▸ step2 0 c2 (Unsigned.done c2)
    have fwd : Unsigned pid c (n1 + n2) c2 := step1 n2 c2 h_use
    simp_all only
  have u : Unsigned pid c (n1 + n2) c2 :=
    by
    have h_use := step1 n2 c2 u2
    simp_all only
  have stayAll :
    ∀ p ∈ traders,
      ∀ l ∈ sided c p,
        ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro p
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ traders →
          ∀ {l : Rec.Leg},
            l ∈ sided c x_0 →
              ∃ (l2 : Rec.Leg),
                l2 ∈ positions c2 x_0 ∧
                  l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis :=
      everyGainPaid_stay out1.stayFwd out2.done
    rename_i a a_1
    have fwd : worthNow c1 p = worthNow c p := w1 p a
    have fwd_1 :
      ∃ (l2 : Rec.Leg),
        l2 ∈ positions c2 p ∧ l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis :=
      h_use a a_1
    simp_all only
  have h_use := out2.done
  have h_use_1 := w1
  simp_all only [implies_true, exists_and_left]
  (grind [])

theorem everyGainBecomesCash_combine {pid dex vault : Pubkey} {traders : List Pubkey} {c c1 : Chain} {n1 : Nat}
    (once : traders.Nodup) (are : ∀ p ∈ traders, PortfolioOf c pid dex p)
    (hn1 : n1 ≤ traders.length)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n1 + m) c'')
    (out1 : RoundOneOut c c1 pid dex vault traders)
    (w1 : ∀ p ∈ traders, worthNow c1 p = worthNow c p) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned pid c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have can1 : ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q, CanPay (marketAt c1 l.market) :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := round_one_canPay out1.ready.sane out1.settled out1.all
    rename_i a a_1
    have fwd : Positions.CanPay (marketAt c1 l.market) := h_use q a l a_1
    simp_all only
  have are1 : ∀ p ∈ traders, PortfolioOf c1 pid dex p :=
    by
    intro p
    intro _
    have h_use := out1.portfolios
    have h_use_1 := are
    rename_i a
    have fwd : PortfolioOf c pid dex p := are p a
    have fwd_1 : worthNow c1 p = worthNow c p := w1 p a
    simp_all only [implies_true]
  set_option tactic.hygienic false in
    cases h_case_183 :
      round_two traders once out1.ready out1.there out1.lives out1.numbers are1 can1 out1.settled
  simp_all only [exists_and_left]
  simp_all only [exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  have fwd :
    ∃ (calls : Nat),
      ∃ (c' : Chain),
        calls ≤ 2 * traders.length ∧
          Unsigned pid c calls c' ∧
            ∀ (p : Pubkey),
              p ∈ traders →
                UpToDate c' p ∧
                  (∀ (l : Rec.Leg), l ∈ positions c' p → l.posPnl = 0) ∧
                    (↑(money c' p) : Int) = worthNow c p ∧
                      ∀ (l : Rec.Leg),
                        l ∈ sided c p →
                          ∃ (l' : Rec.Leg),
                            l' ∈ positions c' p ∧
                              l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    everyGainBecomesCash_finish hn1 step1 out1 w1 left left_1 right
  simp_all only [exists_and_left]

theorem everyGainBecomesCash_of (dep : Deployment) (c : Chain) (dex : Pubkey) (traders : List Pubkey)
    (reached : Reached Percolator.Core.program dep c) (there : DexOf c dep.progId dex)
    (only : OnlyItSigns dep (dexAt c dex).vaultPda)
    (few : tokens c (dexAt c dex).vaultPda < most)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (once : traders.Nodup) (are : ∀ p ∈ traders, PortfolioOf c dep.progId dex p)
    (allTraders : ∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders)
    (good : ∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
      ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market)
    (noCap : ∀ p ∈ traders, ∀ l ∈ positions c p,
      (marketAt c l.market).totalPosPnl.toNat + tokens c (dexAt c dex).vaultPda ≤ most) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned dep.progId c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have rdy :
    Exit.Ready c dep.progId dex (dexAt c dex).vaultPda ∧
      (c.acctOrEmpty dex).lamports ≠ 0 ∧
        Exit.Numbers c dep.progId dex ∧
          (∀ p,
              PortfolioOf c dep.progId dex p →
                p ∉ traders → ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) ∧
            (∀ q,
              PortfolioOf c dep.progId dex q →
                ∀ l ∈ positions c q,
                  (marketAt c l.market).status = STATUS_ACTIVE ∧
                    LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market) :=
    by
    have h_use := everyGainPaid_ready reached there only few sizes allTraders good
    simp_all only [ne_eq, not_false_eq_true, true_and]
    obtain ⟨left, right⟩ := h_use
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    (grind [everyGainBecomesCash_combine])
  have each : ∀ p ∈ traders, PortfolioOf c dep.progId dex p ∧ PaysOwnLosses c p :=
    by
    intro p
    intro _
    have h_use := are
    have h_use_1 := good
    rename_i a
    have fwd :
      PaysOwnLosses c p ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c p →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good p a
    simp_all only [implies_true, ne_eq, true_and, and_self]
  have all_tr :
    ∀ q ∈ traders,
      ∀ l ∈ positions c q,
        (marketAt c l.market).status = STATUS_ACTIVE ∧
          LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := good
    rename_i a a_1
    have fwd :
      PaysOwnLosses c q ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c q →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good q a
    have fwd_1 : (marketAt c l.market).totalPosPnl.toNat + tokens c (dexAt c dex).vaultPda ≤ most :=
      noCap q a l a_1
    simp_all only [implies_true, ne_eq, true_and, and_true]
    have fwd_2 :
      PaysOwnLosses c q ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c q →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      h_use q a
    simp_all only [and_self, implies_true, true_and]
    obtain ⟨left, right⟩ := rdy
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    (grind [owes_of_active_good, everyGainBecomesCash_combine])
  have cap : NoGainCap c dep.progId dex traders :=
    by
    have h_use := balanced_noGainCap rdy.1.sane rdy.1.backed once are allTraders
    have h_use_1 := good
    have h_use_2 := all_tr
    have h_use_3 := noCap
    simp_all only [implies_true, ne_eq, true_and, and_true, forall_const]
    obtain ⟨left, right⟩ := rdy
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    (grind [everyGainBecomesCash_combine])
  set_option tactic.hygienic false in
    cases h_case_195 :
      round_one_worth traders once rdy.1 there rdy.2.1 rdy.2.2.1 each rdy.2.2.2.1 rdy.2.2.2.2 cap
  simp_all only [implies_true, ne_eq, true_and, exists_and_left]
  simp_all only [ne_eq, exists_and_left]
  obtain ⟨left, right⟩ := rdy
  obtain ⟨left_1, right_1⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨w_1, h⟩ := right_1
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right_1⟩ := h
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right_1⟩ := right_1
  (grind [everyGainBecomesCash_combine])

theorem everyGainBecomesCash : EveryGainBecomesCash := by
  intro dep c dex traders reached is _ signs tokensFit sizes once are all each noCap
  exact everyGainBecomesCash_of dep c dex traders reached is signs tokensFit sizes once are all each noCap

end Percolator.Core.Proofs.CrossMarginFull
