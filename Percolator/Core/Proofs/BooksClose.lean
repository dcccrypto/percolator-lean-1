import Percolator.Core.Proofs.LentSteps

/-!
# The books close (`Audit/BooksClose.lean`)

What a market lacks is covered by its unpaid debts and the ROUNDING WON in every history (`Lent.Kept`). Here are the
sentences that follow: Op 16 fixes a ratio that lacks no more than that, and a payout at a ratio is rounded down once.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Books

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline Percolator.Core.Audit.Books
open Percolator.Core.Audit.Resolve Percolator.Core.Proofs.Lent

theorem everyHistoryHasItsDebts : EveryHistoryHasItsDebts := fun _ _ _ _ _ _ =>
  ⟨unpaid_of_history, fun ⟨_, entry, ne, ps, c₀, es, way, once, fresh, _⟩ => ⟨entry, ne, ps, c₀, es, once, fresh, way⟩⟩

theorem noDebtWhileActive : NoDebtWhileActive := fun _ _ _ _ _ _ _ unpaid => (kept_unpaid unpaid).active

/-! ## The arithmetic of a ratio: each gain is rounded down by itself -/

/-- One gain at `num / den`. -/
private theorem one_misses {num den : Nat} (pos : 0 < den) (le : num ≤ den) (gain : Nat) :
    (gain - gain * num / den) * den + gain * num ≤ gain * den + if gain = 0 then 0 else den := by
  split
  · next none => simp [none]
  have cut := Nat.div_add_mod (gain * num) den
  have small := Nat.mod_lt (gain * num) pos
  have most : den * (gain * num / den) ≤ gain * den := by
    have := Nat.mul_le_mul_left gain le
    omega
  rw [Nat.sub_mul, Nat.mul_comm (gain * num / den) den]
  omega

/-- All gains at `num / den`, when they are at most `den` together: `den - num`, and one more unit for each at most. -/
private theorem all_miss {num den : Nat} (le : num ≤ den) (c : Chain) (ps : List Pubkey) (k : Pubkey)
    (sum : heldIn c ps k (·.posPnl.toNat) ≤ den) :
    heldIn c ps k (fun l => l.posPnl.toNat - l.posPnl.toNat * num / den) ≤
      den - num + heldIn c ps k fun l => if l.posPnl = 0 then 0 else 1 := by
  let legs := ps.flatMap fun p => (positions c p).filter (·.market = k)
  have flat (f : Rec.Leg → Nat) : heldIn c ps k f = (legs.map f).sum := by
    unfold heldIn legs
    clear sum
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [flat] at sum
  rw [flat, flat]
  rcases Nat.eq_zero_or_pos den with zero | pos
  · have least : ∀ L : List Rec.Leg, (L.map fun l => l.posPnl.toNat - l.posPnl.toNat * num / den).sum ≤
        (L.map (·.posPnl.toNat)).sum := by
      intro L
      induction L with
      | nil => exact Nat.le_refl _
      | cons l L ih =>
        have := Nat.sub_le l.posPnl.toNat (l.posPnl.toNat * num / den)
        simp only [List.map_cons, List.sum_cons]
        omega
    have := least legs
    omega
  have each : ∀ L : List Rec.Leg, (L.map fun l => l.posPnl.toNat - l.posPnl.toNat * num / den).sum * den +
      (L.map (·.posPnl.toNat)).sum * num ≤
      (L.map (·.posPnl.toNat)).sum * den + (L.map fun l => if l.posPnl = 0 then 0 else 1).sum * den := by
    intro L
    induction L with
    | nil => simp
    | cons l L ih =>
      have one := one_misses pos le l.posPnl.toNat
      have same : (if l.posPnl.toNat = 0 then 0 else den) = (if l.posPnl = 0 then 0 else 1) * den := by
        by_cases none : l.posPnl = 0
        · simp [none]
        · have some : l.posPnl.toNat ≠ 0 := fun e => none (UInt64.toNat_inj.mp e)
          rw [ite_eq_right none, ite_eq_right some, Nat.one_mul]
      rw [same] at one
      simp only [List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
      omega
  have h := each legs
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  refine Nat.le_of_mul_le_mul_right ?_ pos
  have small := Nat.mul_le_mul_right gap sum
  simp only [Nat.mul_add, Nat.add_mul] at h small ⊢
  rw [Nat.mul_comm gap num, Nat.mul_comm gap gap] at *
  omega

/-- What one claim pays, when the ratio lacks at most `X`. -/
private theorem claim_least (gain num den X : Nat) (one : gain ≤ den) (lacks : den ≤ num + X) :
    gain ≤ (if den = 0 then 0 else gain * num / den) + X := by
  split
  · omega
  next some =>
  by_cases all : gain ≤ X
  · exact Nat.le_trans all (Nat.le_add_left _ _)
  have floor : gain - X ≤ gain * num / den := by
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero some)]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le all)
    obtain ⟨t, same⟩ := Nat.exists_eq_add_of_le one
    rw [Nat.add_sub_cancel_left]
    calc r * den = r * (r + t) + X * r := by rw [same, ← Nat.mul_comm r X, ← Nat.mul_add]; congr 1; omega
      _ ≤ r * (r + t) + X * (r + t) := Nat.add_le_add_left (Nat.mul_le_mul_left X (Nat.le_add_right r t)) _
      _ = (X + r) * (r + t) := by rw [Nat.add_mul, Nat.add_comm]
      _ ≤ (X + r) * num := Nat.mul_le_mul_left _ (by omega)
  omega

/-! ## The sentences -/

theorem whatAllWinnersMiss : WhatAllWinnersMiss := by
  intro dep d w cut X pid ok unpaid
  have allowed := resolve_onlyIf d ok
  have old := allowed.2.2.2.1
  have is : MarketOf d.c d.pid d.mkt.before.dex d.mkt.key := ⟨old.2.1, old.2.2.1, old.2.2.2, rfl⟩
  have kept := kept_unpaid unpaid
  have owes := kept.owes
  have sane := (Never.reached_sane Never.opsStep kept.reached).2 d.mkt.before.dex
  obtain ⟨⟨ps, once, are, every, -⟩, -⟩ := Exact.reached_exact_of Never.opsStep kept.reached d.mkt.before.dex
  rw [← pid] at sane owes are every
  have status : (marketAt d.c d.mkt.key).status = STATUS_WINDDOWN := allowed.2.2.2.2.1
  have lacks : (d.mkt.before.crossMarginLent.toNat + d.mkt.before.totalPosPnl.toNat : Rat) ≤
      d.mkt.before.realizedPool.toNat + (X + w) :=
    nothing_open sane is allowed.2.2.2.2.2.2.2.2.2.1 (owes is (by rw [status]; decide))
  obtain ⟨now, -⟩ := resolve_effect d ok
  have all : d.mkt.after.resolvedNum = min d.mkt.before.realizedPool d.mkt.before.totalPosPnl ∧
      d.mkt.after.resolvedDen = d.mkt.before.totalPosPnl := by
    rw [now]
    unfold settled handOn ResolveCall.resolved
    split <;> (try split) <;> exact ⟨rfl, rfl⟩
  have num : d.mkt.after.resolvedNum.toNat =
      min d.mkt.before.realizedPool.toNat d.mkt.before.totalPosPnl.toNat := by
    rw [all.1]
    change (if _ then _ else _ : UInt64).toNat = _
    split
    · next le => exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp le)).symm
    · next le => exact (Nat.min_eq_right (Nat.le_of_not_le fun h => le (UInt64.le_iff_toNat_le.mpr h))).symm
  have den := congrArg UInt64.toNat all.2
  have owed : heldIn d.c ps d.mkt.key (·.posPnl.toNat) ≤ d.mkt.before.totalPosPnl.toNat :=
    (sane.1 ps once are _ is).2.2.2.2.1
  -- buffer is lent only while the pool is empty
  have lending := (sane.2.2.1 _ is).1
  have lent : d.mkt.before.realizedPool = 0 ∨ d.mkt.before.crossMarginLent = 0 :=
    lending.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lent : d.mkt.before.realizedPool.toNat = 0 ∨ d.mkt.before.crossMarginLent.toNat = 0 :=
    lent.imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl
  have miss := all_miss (num := d.mkt.after.resolvedNum.toNat) (den := d.mkt.after.resolvedDen.toNat) (by omega) d.c ps
    d.mkt.key (by omega)
  refine ⟨ps, once, are, every, ?_⟩
  dsimp only
  have whole : heldIn d.c ps d.mkt.key (fun l => missed d.mkt.after l.posPnl.toNat) +
      d.mkt.before.crossMarginLent.toNat ≤ (d.mkt.before.crossMarginLent.toNat + d.mkt.before.totalPosPnl.toNat -
        d.mkt.before.realizedPool.toNat) + heldIn d.c ps d.mkt.key fun l => if l.posPnl = 0 then 0 else 1 := by
    unfold missed
    omega
  refine Rat.le_trans (Rat.natCast_le_natCast.mpr whole) ?_
  rw [Rat.natCast_add]
  refine Rat.add_le_add_right.mpr ?_
  rcases Nat.le_total (d.mkt.before.crossMarginLent.toNat + d.mkt.before.totalPosPnl.toNat)
    d.mkt.before.realizedPool.toNat with less | more
  · rw [Nat.sub_eq_zero_of_le less]
    exact show (0 : Rat) ≤ max _ 0 by grind
  · obtain ⟨gap, same⟩ := Nat.exists_eq_add_of_le more
    rw [same, Nat.add_sub_cancel_left]
    have cast : (d.mkt.before.crossMarginLent.toNat + d.mkt.before.totalPosPnl.toNat : Rat) =
        d.mkt.before.realizedPool.toNat + gap := by
      rw [← Rat.natCast_add, same, Rat.natCast_add]
    grind

theorem whatEachWinnerMisses : WhatEachWinnerMisses := by
  intro dep d w cut X pid ok unpaid
  have allowed := claim_onlyIf d ok
  have old := allowed.2.2.2.2.2.1
  have is : MarketOf d.c dep.progId d.mkt.before.dex d.mkt.key := ⟨pid ▸ old.2.1, old.2.2.1, old.2.2.2, rfl⟩
  have kept := kept_unpaid unpaid
  have now : d.mkt.before.totalPosPnl ≤ d.mkt.before.resolvedDen ∧
    (d.mkt.before.resolvedDen.toNat : Rat) ≤ d.mkt.before.resolvedNum.toNat + max (X + w) 0 :=
    kept.ratio is allowed.2.2.2.2.2.2.2.2.1
  have mine := UInt64.le_iff_toNat_le.mp allowed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ratio := UInt64.le_iff_toNat_le.mp
    ((Exact.reached_exact_of Never.opsStep kept.reached d.mkt.before.dex).2 _ is allowed.2.2.2.2.2.2.2.2.1).2
  obtain ⟨gap, same_⟩ := Nat.exists_eq_add_of_le ratio
  change d.mkt.before.resolvedDen.toNat = d.mkt.before.resolvedNum.toNat + gap at same_
  have least := claim_least d.leg.posPnl.toNat d.mkt.before.resolvedNum.toNat d.mkt.before.resolvedDen.toNat gap
    (Nat.le_trans mine (UInt64.le_iff_toNat_le.mp now.1)) (Nat.le_of_eq same_)
  have same : d.pay = if d.mkt.before.resolvedDen.toNat = 0 then 0 else
      d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat / d.mkt.before.resolvedDen.toNat := by
    unfold ClaimCall.pay
    by_cases zero : d.mkt.before.resolvedDen = 0
    · rw [ite_eq_left zero, ite_eq_left (by rw [zero]; rfl)]
    · have some : d.mkt.before.resolvedDen.toNat ≠ 0 := fun e => zero (UInt64.toNat_inj.mp e)
      rw [ite_eq_right zero, ite_eq_right some]
  rw [← same] at least
  have small : (gap : Rat) ≤ max (X + w) 0 := by
    have short := now.2
    rw [same_, Rat.natCast_add] at short
    grind
  refine ⟨?_, ?_⟩
  · rw [same]
    split
    · exact Nat.zero_le _
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ ratio)
  · have cast := Rat.natCast_le_natCast.mpr least
    rw [Rat.natCast_add] at cast
    grind

end Percolator.Core.Proofs.Books

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Books."
