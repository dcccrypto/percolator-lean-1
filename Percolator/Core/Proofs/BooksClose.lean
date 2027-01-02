import Percolator.Core.Proofs.LentSteps
import Percolator.Core.Proofs.MarketHistory
import Percolator.Core.Proofs.RowTables

/-!
# The books close (`Audit/BooksClose.lean`), and 4b of the headline page

The unpaid debts cover what a market lacks in every history (`Lent.books_reached`). An unpaid debt winds the market
down, so there is none while it is active: that case is 4b.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline Percolator.Core.Audit.Books
open Percolator.Core.Audit.PortfolioText

/-- **An unpaid debt ends the market.** -/
theorem debt_ends (r : PortfolioText.Call IxOp.liquidate) (h : r.Happened) {k : Pubkey}
    (more : 0 < debt r.c r.portfolio.key k) : (marketAt r.after k).status = STATUS_WINDDOWN := by
  obtain ⟨n, inside, pos⟩ := pos_of_sum more
  obtain ⟨l, member, rfl⟩ := List.mem_map.mp inside
  obtain ⟨mine, at_⟩ := List.mem_filter.mp member
  obtain rfl : l.market = k := of_decide_eq_true at_
  have pos : 0 < r.missing l - (r.m l).bankruptcyBuffer.toNat := pos
  have broke : r.Broke l := by
    unfold Call.Broke
    omega
  have spent : ¬ r.Spent l := fun s => by
    have := s.2.1.2.1
    omega
  obtain ⟨-, -, -, buffer, -⟩ := PortfolioMoney.marketMoney r (.inr rfl) h l mine
  have buffer := buffer spent
  have empty : (marketAt r.after l.market).bankruptcyBuffer = 0 := UInt64.toNat_inj.mp (by
    change _ = 0
    omega)
  exact (PortfolioMoney.othersInTheMarket r rfl h l mine (.inl ⟨rfl, broke⟩)).2.2.2.2.1.mpr (.inr empty)

theorem newDebt_ends {dep : Deployment} {dex k : Pubkey} {a b : Chain} {e : TxEntry}
    (entry : dep.entrypoint = Percolator.Core.program) (sane : ∀ x, Sane a dep.progId x)
    (sane' : ∀ x, Sane b dep.progId x) (step : EntryStep dep a e b) (is : MarketOf b dep.progId dex k)
    (more : newDebt k a e ≠ 0) : (marketAt b k).status = STATUS_WINDDOWN := by
  cases e with
  | other p => exact absurd rfl more
  | ours metas sg data calls =>
    by_cases op : byteArrayRead data 0 = IxOp.liquidate
    rotate_left
    · exact absurd (by simp only [newDebt, op, ↓reduceIte]) more
    refine Pays.of_call Percolator.Core.itself (Q := fun b => (∀ x, Sane b dep.progId x) →
      MarketOf b dep.progId dex k → (marketAt b k).status = STATUS_WINDDOWN) entry op step
      (fun d ok pid same passed _ saneAfter now => ?_) sane' is
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    have two : 2 ≤ r.metas.length := r.enough
    have key : metas[1]? = some (r.metas[1]'two) := by
      rw [← passed]
      exact List.getElem?_eq_getElem two
    have more : 0 < debt r.c r.portfolio.key k := by
      refine Nat.pos_of_ne_zero fun none => more ?_
      simp only [newDebt, op, key, ↓reduceIte, Option.elim_some]
      rw [← show r.c = a from same]
      exact none
    have ends := debt_ends r ⟨ok, by
      rw [show r.pid = dep.progId from pid, show r.c = a from same]
      exact sane _⟩ more
    have lives : (d.committed.acctOrEmpty k).lamports ≠ 0 := (saneAfter dex).2.2.2 k (.inr (.inl now))
    have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := d.after_acct ok (.inl lives)
    have view : marketAt d.committed k = marketAt r.after k := by
      unfold marketAt
      rw [← eq]
      rfl
    rw [view]
    exact ends

/-- Where there is no market there is no debt, and where it is active there is none either. -/
private theorem no_debt {dep : Deployment} {dex k : Pubkey} {c : Chain} {X : Nat} (way : Unpaid dep dex k c X)
    (active : MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_ACTIVE) : X = 0 := by
  induction way with
  | start _ _ _ => rfl
  | @step a b e X before fits one ih =>
    by_cases is : MarketOf b dep.progId dex k
    rotate_left
    · exact ite_eq_right is
    rw [ite_eq_left is]
    have reached := (books_reached lentOpSteps before).1
    have after := Never.reached_entry reached one
    have last := Never.marketsLast_entry MarketEach.marketOpSteps reached
      (Never.reached_statuses MarketEach.marketOpSteps reached) one
    have none_ : newDebt k a e = 0 := Decidable.byContradiction fun some_ => absurd ((active is).symm.trans
      (newDebt_ends reached.1 (Never.reached_sane Never.opsStep reached).2 (Never.reached_sane Never.opsStep after).2
        one is some_)) (by decide)
    rw [none_, Nat.add_zero]
    refine ih fun was => ?_
    rcases last.stays dex k was with ⟨-, -, up, -⟩ | ⟨-, gone⟩
    · rw [active is] at up
      exact UInt8.le_antisymm up UInt8.zero_le
    · exact absurd (gone.symm.trans is.2.1) (by decide)
  | @reap a _ before ih =>
    have reached := (books_reached lentOpSteps before).1
    have sane := (Never.reached_sane Never.opsStep reached).2 dex
    refine ih fun is => ?_
    obtain ⟨owner, data, -⟩ := (Never.quiet_reap reached.2.1).stays k is.1 (sane.2.2.2 k (.inr (.inl is)))
    have same : marketAt (reapZeroLamportAccounts a) k = marketAt a k := by
      unfold marketAt
      rw [data]
    exact same ▸ active ⟨owner, by rw [data]; exact is.2.1, by rw [data]; exact is.2.2.1, same ▸ is.2.2.2⟩
  | @time x y _ _ _ accts ih =>
    have same := Never.view_of_accounts (a := x) (b := y) (fun a => by unfold Chain.acctOrEmpty; rw [accts])
      dep.progId dex k
    exact ih fun is => same.1 ▸ active (same.2.mpr is)

theorem noDebtWhileActive : NoDebtWhileActive := fun _ _ _ _ _ way _ active => no_debt way fun _ => active

/-- On a way where every loss fits, an active market's money covers what is owed and not yet booked. -/
theorem owes_reached {dep : Deployment} {dex k : Pubkey} {c : Chain} (way : ReachedWithLossesInFull dep dex k c) :
    Reached Percolator.Core.program dep c ∧ Owes c dep.progId dex k := by
  obtain ⟨X, way⟩ := unpaid_of_reached way
  obtain ⟨reached, books⟩ := books_reached lentOpSteps way
  refine ⟨reached, fun is active => ?_⟩
  obtain rfl := noDebtWhileActive _ _ _ _ _ way is active
  exact books.live is (by rw [active]; decide)

/-- **4b of the headline page.** -/
theorem lentCrossMarginBufferComesBack_holds : LentCrossMarginBufferComesBack := by
  intro dep dex k c way is active settled
  obtain ⟨reached, owes⟩ := owes_reached way
  have held := (owes is active).covers fun p isP => due_settled (settled p isP)
  have lending := (((Never.reached_sane Never.opsStep reached).2 dex).2.2.1 k is).1
  have nothing : (marketAt c k).realizedPool = 0 ∨ (marketAt c k).crossMarginLent = 0 :=
    lending.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases nothing with empty | done
  · rw [empty, UInt64.toNat_zero] at held
    exact UInt64.toNat_inj.mp (show (marketAt c k).crossMarginLent.toNat = 0 by omega)
  · exact done

end Percolator.Core.Proofs.Lent

namespace Percolator.Core.Proofs.Books

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline Percolator.Core.Audit.Books
open Percolator.Core.Audit.Resolve Percolator.Core.Proofs.Lent

private theorem reached_of_unpaid {dep : Deployment} {dex k : Pubkey} {c : Chain} {X : Nat}
    (way : Unpaid dep dex k c X) : ReachedWithLossesInFull dep dex k c := by
  induction way with
  | start entry ne new => exact ⟨entry, ne, _, [], new, .nil _⟩
  | step _ fits one ih =>
    obtain ⟨entry, ne, _, _, fresh, path⟩ := ih
    exact ⟨entry, ne, _, _, fresh, Never.path_append path (.entry ⟨fits, one⟩ (.nil _))⟩
  | reap _ ih =>
    obtain ⟨entry, ne, _, _, fresh, path⟩ := ih
    exact ⟨entry, ne, _, _, fresh, Never.path_append path (.reap (.nil _))⟩
  | time _ slot accts ih =>
    obtain ⟨entry, ne, _, _, fresh, path⟩ := ih
    exact ⟨entry, ne, _, _, fresh, Never.path_append path (.time slot accts (.nil _))⟩

theorem everyHistoryHasItsDebts : EveryHistoryHasItsDebts := fun _ _ _ _ =>
  ⟨unpaid_of_reached, fun ⟨_, way⟩ => reached_of_unpaid way⟩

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

/-- All gains at `num / den`, when they are `den` together: `den - num`, and one more unit for each at most. -/
private theorem all_miss {num den : Nat} (le : num ≤ den) (c : Chain) (ps : List Pubkey) (k : Pubkey)
    (sum : heldIn c ps k (·.posPnl.toNat) = den) :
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
  rw [sum] at h
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  refine Nat.le_of_mul_le_mul_right ?_ pos
  simp only [Nat.mul_add, Nat.add_mul] at h ⊢
  rw [Nat.mul_comm num gap] at h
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

theorem theWinnersMissOnlyDebts : TheWinnersMissOnlyDebts := by
  intro dep d X pid ok way
  have allowed := resolve_onlyIf d ok
  have old := allowed.2.2.2.1
  have is : MarketOf d.c d.pid d.mkt.before.dex d.mkt.key := ⟨old.2.1, old.2.2.1, old.2.2.2, rfl⟩
  obtain ⟨reached, books⟩ := books_reached lentOpSteps way
  rw [← pid] at books
  have sane := (Never.reached_sane Never.opsStep reached).2 d.mkt.before.dex
  have exact_ := Exact.reached_exact_of Never.opsStep reached d.mkt.before.dex
  rw [← pid] at sane exact_
  have status : (marketAt d.c d.mkt.key).status = STATUS_WINDDOWN := allowed.2.2.2.2.1
  have lacks : d.mkt.before.crossMarginLent.toNat + d.mkt.before.totalPosPnl.toNat ≤
      d.mkt.before.realizedPool.toNat + X :=
    nothing_open sane is allowed.2.2.2.2.2.2.2.2.2.1 (books.live is (by rw [status]; decide))
  obtain ⟨now, -⟩ := resolve_effect d ok
  have all : d.mkt.after.resolvedNum = min d.mkt.before.realizedPool d.mkt.before.totalPosPnl ∧
      d.mkt.after.resolvedDen = d.mkt.before.totalPosPnl := by
    rw [now]
    unfold settled handOn ResolveCall.resolved
    split <;> (try split) <;> exact ⟨rfl, rfl⟩
  have num := congrArg UInt64.toNat all.1
  rw [min_nat] at num
  have den := congrArg UInt64.toNat all.2
  obtain ⟨⟨ps, once, are, every, counted⟩, -⟩ := exact_
  have owed : heldIn d.c ps d.mkt.key (·.posPnl.toNat) = d.mkt.before.totalPosPnl.toNat := (counted _ is).2.2.2
  -- buffer is lent only while the pool is empty
  have lent : d.mkt.before.realizedPool = 0 ∨ d.mkt.before.crossMarginLent = 0 := by
    have limits := (sane.2.2.1 _ is).1
    unfold Limits Lending at limits
    grind
  have lent : d.mkt.before.realizedPool.toNat = 0 ∨ d.mkt.before.crossMarginLent.toNat = 0 :=
    lent.imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl
  have miss := all_miss (num := d.mkt.after.resolvedNum.toNat) (den := d.mkt.after.resolvedDen.toNat) (by omega) d.c ps
    d.mkt.key (by omega)
  refine ⟨ps, once, are, every, ?_⟩
  dsimp only
  unfold missed
  omega

theorem eachWinnerMissesOnlyDebts : EachWinnerMissesOnlyDebts := by
  intro dep d X pid ok way
  have allowed := claim_onlyIf d ok
  have old := allowed.2.2.2.2.2.1
  have is : MarketOf d.c dep.progId d.mkt.before.dex d.mkt.key := ⟨pid ▸ old.2.1, old.2.2.1, old.2.2.2, rfl⟩
  obtain ⟨reached, books⟩ := books_reached lentOpSteps way
  have now : d.mkt.before.totalPosPnl.toNat ≤ d.mkt.before.resolvedDen.toNat ∧
    d.mkt.before.resolvedDen.toNat ≤ d.mkt.before.resolvedNum.toNat + X := (books is).2 allowed.2.2.2.2.2.2.2.2.1
  have mine := UInt64.le_iff_toNat_le.mp allowed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ratio := UInt64.le_iff_toNat_le.mp
    ((Exact.reached_exact_of Never.opsStep reached d.mkt.before.dex).2 _ is allowed.2.2.2.2.2.2.2.2.1).2
  have least := claim_least d.leg.posPnl.toNat d.mkt.before.resolvedNum.toNat d.mkt.before.resolvedDen.toNat X
    (Nat.le_trans mine now.1) now.2
  have same : d.pay = if d.mkt.before.resolvedDen.toNat = 0 then 0 else
      d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat / d.mkt.before.resolvedDen.toNat := by
    unfold ClaimCall.pay
    by_cases zero : d.mkt.before.resolvedDen = 0
    · rw [ite_eq_left zero, ite_eq_left (by rw [zero]; rfl)]
    · have some : d.mkt.before.resolvedDen.toNat ≠ 0 := fun e => zero (UInt64.toNat_inj.mp e)
      rw [ite_eq_right zero, ite_eq_right some]
  rw [same]
  refine ⟨?_, least⟩
  split
  · exact Nat.zero_le _
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ ratio)

end Percolator.Core.Proofs.Books

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Books."
