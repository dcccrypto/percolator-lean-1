import Percolator.Core.Proofs.PortfolioSane
import Percolator.Core.Proofs.PortfolioWorks
import Percolator.Core.Proofs.MoneyFits

/-! # Refresh and Op 12: one of the two calls always works (sentence 15) -/
namespace Percolator.Core.Proofs.PortfolioWorkable
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit (positionIn sideContracts sideUnits)
open Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.PortfolioLegs
open Percolator.Core.Proofs.PortfolioBooked (mine tableOf)
open Percolator.Core.Proofs.PortfolioAttempt (seenBy)
open Percolator.Core.Proofs.PortfolioRoom Percolator.Core.Proofs.PortfolioPasses Percolator.Core.Proofs.PortfolioWorks
open Percolator.Core.Audit.PortfolioText.Call (sum)
open Percolator.Core.Proofs.PortfolioRan (refresh_start close_start)
open Percolator.Core.Proofs.PortfolioMoney Percolator.Core.Proofs.PortfolioThen
open Percolator.Core.Proofs.PortfolioAgain Percolator.Core.Proofs.PortfolioSane

variable {op : UInt8} {r : Call op}

/-- What sentence 15 needs of the accounts. -/
structure Good (r : Call op) (vault : Pubkey) : Prop where
  ready : Ready r
  backed : VaultCovers r.c r.pid r.dex.key vault
  few : tokens r.c vault < Positions.most

variable {vault : Pubkey}

theorem Good.sane (g : Good r vault) : Sane r.c r.pid r.dex.key := g.ready.sane
theorem Good.isP (g : Good r vault) : PortfolioOf r.c r.pid r.dex.key r.portfolio.key := g.ready.pfl

/-! ### The money of a portfolio and its markets -/

theorem sum_le {f g : Rec.Leg → Nat} : ∀ (ls : List Rec.Leg), (∀ x ∈ ls, f x ≤ g x) → (ls.map f).sum ≤ (ls.map g).sum
  | [], _ => Nat.le_refl _
  | a :: ls, le => by
    have one := le a (List.mem_cons_self ..)
    have rest := sum_le ls fun x m => le x (List.mem_cons_of_mem _ m)
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    omega

/-- What one position and its market record. -/
def part (r : Call op) (l : Rec.Leg) : Nat :=
  l.lockedMm.toNat + (r.m l).realizedPool.toNat + (r.m l).insurance.toNat + (r.m l).buffer.toNat

theorem Good.all (g : Good r vault) : r.h.capital.toNat + sum (part r) r.mine ≤ tokens r.c vault := by
  have totals := ((g.sane.2.1 _ g.isP).1).1
  rw [active_sum] at totals
  change r.h.totalLockedMm.toNat = sum (·.lockedMm.toNat) r.mine at totals
  have once : (r.portfolio.key :: r.markets.map (·.key)).Nodup := List.nodup_cons.mpr ⟨fun m =>
    absurd (g.isP.2.1.symm.trans (g.ready.market m).2.1) (by decide), g.ready.keysOnce⟩
  have h := g.backed _ once
  have notM : ¬ MarketOf r.c r.pid r.dex.key r.portfolio.key := fun x =>
    absurd (g.isP.2.1.symm.trans x.2.1) (by decide)
  have mineIs : owedBy r.c r.pid r.dex.key r.portfolio.key = r.h.capital.toNat + r.h.totalLockedMm.toNat := by
    unfold owedBy
    dsimp only
    rw [ite_eq_right notM, ite_eq_left g.isP]
    rfl
  have markets : ((r.markets.map (·.key)).map (owedBy r.c r.pid r.dex.key)).sum =
      sum (fun l => held_ (r.m l)) r.mine := by
    rw [sum_of_keys g.ready.markets]
    refine congrArg List.sum (List.map_congr_left fun l m => ?_)
    unfold owedBy
    dsimp only
    rw [ite_eq_left (show MarketOf r.c r.pid r.dex.key l.market from (g.ready.each m).1)]
    rfl
  unfold owedByAll at h
  rw [List.map_cons, List.sum_cons, mineIs, markets, totals] at h
  have le : sum (part r) r.mine ≤ sum (·.lockedMm.toNat) r.mine + sum (fun l => held_ (r.m l)) r.mine := by
    rw [← sum_add]
    unfold sum
    refine sum_le _ fun l _ => ?_
    unfold part held_
    omega
  omega

/-- Replacing one summand by a larger one. -/
theorem sum_swap {f g : Rec.Leg → Nat} : ∀ {ls : List Rec.Leg} {l : Rec.Leg}, (∀ x ∈ ls, f x ≤ g x) → l ∈ ls →
    sum f ls + (g l - f l) ≤ sum g ls
  | a :: ls, l, le, m => by
    have first := le a (List.mem_cons_self ..)
    have others : sum f ls ≤ sum g ls := sum_le ls fun x m => le x (List.mem_cons_of_mem _ m)
    have whole (h : Rec.Leg → Nat) : sum h (a :: ls) = h a + sum h ls := rfl
    rw [whole, whole]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := sum_swap (fun x m => le x (List.mem_cons_of_mem _ m)) m
      omega

/-! ### Every position has room -/

theorem units_inside (g : Good r vault) {l : Rec.Leg} (m : l ∈ r.mine) :
    l.rawBasis.toNat ≤ (sideUnits l (r.m l)).toNat ∧ (l.side ≠ SIDE_FLAT → 0 < (r.m l).activeLegs.toNat) := by
  obtain ⟨isM, -, -, sides, flat, -⟩ := (g.sane.2.1 _ g.isP).2.2.2 l m
  obtain ⟨long, short, -, some⟩ := g.sane.1 [r.portfolio.key] (by simp) (by simpa using g.isP) l.market isM
  have inside : l ∈ (positions r.c r.portfolio.key).filter (·.market = l.market) :=
    List.mem_filter.mpr ⟨m, by simp⟩
  simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at long short some
  have a := Nat.le_trans (le_sum (f := units SIDE_LONG) inside) long
  have b := Nat.le_trans (le_sum (f := units SIDE_SHORT) inside) short
  have c := Nat.le_trans (le_sum (f := fun l : Rec.Leg => if l.side = SIDE_FLAT then 0 else 1) inside) some
  refine ⟨?_, fun o => ?_⟩
  · unfold units at a b
    unfold sideUnits
    have differ : SIDE_SHORT ≠ SIDE_LONG := by decide
    rcases sides with s | s | s
    · rw [flat.mp s]
      exact Nat.zero_le _
    · simpa [s, Call.m] using a
    · simpa [s, differ, Call.m] using b
  · rw [ite_eq_right o] at c
    exact c

theorem Good.room (g : Good r vault) {l : Rec.Leg} (m : l ∈ r.mine) (slot : UInt64) :
    Room (positionOf l (r.m l) slot) := by
  obtain ⟨-, oiL, oiS, wholeL, wholeS, -, -, value, ⟨fee, mm⟩, im, -, lend, floor, step, -⟩ :=
    (g.sane.2.2.1 _ (g.ready.each m).1).1
  have most_ := g.few
  have le := Nat.le_trans (Nat.le_trans (le_sum (f := part r) m) (Nat.le_add_left ..)) g.all
  unfold part at le
  unfold Positions.most at most_
  rw [UInt64.le_iff_toNat_le] at oiL oiS wholeL wholeS fee mm im floor step
  have bps : BPS_DEN.toNat = 10000 := rfl
  have oi : (sideContracts l (r.m l)).toNat ≤ max (r.m l).oiLong.toNat (r.m l).oiShort.toNat ∧
      (sideContracts l (r.m l)).toNat ≤ (sideUnits l (r.m l)).toNat ∧ (sideContracts l (r.m l)).toNat ≤ 10 ^ 13 := by
    unfold sideContracts sideUnits
    have maxOi : MAX_OI.toNat = 10 ^ 13 := rfl
    split <;> (unfold Call.m; omega)
  refine ⟨(held g.sane g.isP m).1, ?_, ?_, (units_inside g m).1, oi.2.1, oi.2.2, ?_, ?_, ?_, floor,
    Nat.le_trans step (by decide), Nat.le_trans fee (Nat.le_trans mm im)⟩
  · change l.lockedMm.toNat + (r.m l).realizedPool.toNat + (r.m l).insurance.toNat + (r.m l).buffer.toNat < _
    omega
  · change (r.m l).maxFrontBps.toUInt64.toNat ≤ _
    rw [UInt16.toNat_toUInt64]
    exact lend
  · exact Nat.le_trans (Nat.mul_le_mul_right _ oi.1) (Nat.le_trans value (by decide))
  · exact Nat.le_trans mm im
  · exact im

/-! ### The free money, and each turn -/

abbrev legsOf (r : Call op) : List Rec.Leg := legs r

theorem Good.listed (g : Good r vault) : Listed r (legs r) (mine r) := by
  obtain ⟨list, perm, up, -⟩ := legs_of r g.sane g.isP g.ready.markets g.ready.keysOnce g.ready.rising
  exact ⟨perm, up, list⟩

theorem Good.free (g : Good r vault) : freeIn r = r.free := g.listed.free g.sane g.isP

/-- Free money, and everything else that a position and its market hold, fit together. -/
theorem Good.fits (g : Good r vault) {l : Rec.Leg} (m : l ∈ r.mine) :
    r.free + (part r l - freedOf (at_ r l)) ≤ tokens r.c vault := by
  have each : ∀ x ∈ r.mine, freedOf (at_ r x) ≤ part r x := fun x m => by
    have : freedOf (at_ r x) ≤ _ := freed_le (g.room m r.c.slot)
    unfold part
    change _ ≤ x.lockedMm.toNat + (r.m x).realizedPool.toNat + (r.m x).insurance.toNat at this
    omega
  have swap := sum_swap each m
  have all := g.all
  have free : r.free = r.h.capital.toNat + sum (fun l => freedOf (at_ r l)) r.mine := by
    unfold Call.free
    refine congrArg (r.h.capital.toNat + ·) (congrArg List.sum (List.map_congr_left fun x m => ?_))
    exact (same r g.sane g.isP m).freed.symm
  omega

theorem Good.small (g : Good r vault) : r.free < Positions.most := by
  have all := g.all
  have few := g.few
  have le : sum (fun l => freedOf (at_ r l)) r.mine ≤ sum (part r) r.mine := by
    unfold sum
    refine sum_le _ fun x m => ?_
    have : freedOf (at_ r x) ≤ _ := freed_le (g.room m r.c.slot)
    unfold part
    change _ ≤ x.lockedMm.toNat + (r.m x).realizedPool.toNat + (r.m x).insurance.toNat at this
    omega
  have free : r.free = r.h.capital.toNat + sum (fun l => freedOf (at_ r l)) r.mine := by
    unfold Call.free
    refine congrArg (r.h.capital.toNat + ·) (congrArg List.sum (List.map_congr_left fun x m => ?_))
    exact (same r g.sane g.isP m).freed.symm
  omega

/-- The `pre.length`-th market is that of a position, and the ones before are those of older markets. -/
theorem Good.turn (g : Good r vault) {pre post : List TrailEntry} {e : TrailEntry}
    (split : (seenBy r).rest = pre ++ e :: post) : ∃ l ∈ r.mine, entryPosition (tableOf r) r.c.slot e = at_ r l ∧
      total debtOf (pre.map (entryPosition (tableOf r) r.c.slot)) = sum r.debt (r.older l) := by
  have list := (mine_eq (d := r)).symm.trans rfl
  rw [split, List.map_append, List.map_cons] at list
  have whole := list.symm.trans g.listed.list
  have hi : pre.length < (legs r).length := by
    have := congrArg List.length whole
    simp only [List.length_append, List.length_cons, List.length_map] at this
    omega
  have before := g.listed.before (fun l _ => debt_eq r l) pre.length hi
  have m : (legs r)[pre.length] ∈ r.mine := g.listed.perm.mem_iff.mp (List.getElem_mem hi)
  refine ⟨_, m, ?_, ?_⟩
  · have := congrArg (·[pre.length]?) whole
    simp only [List.getElem?_append_right, List.length_map, Nat.le_refl, Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at this
    exact Option.some.inj this
  · rw [← before, list, List.take_append_of_le_length (by rw [List.length_map]; exact Nat.le_refl _)]
    refine congrArg (total debtOf) (List.take_of_length_le ?_).symm
    rw [List.length_map]
    exact Nat.le_refl _

theorem Good.roomIn (g : Good r vault) (e : TrailEntry) (m : e ∈ (seenBy r).rest) (slot : UInt64) :
    Room (entryPosition (tableOf r) slot e) := by
  obtain ⟨pre, post, split⟩ := List.append_of_mem m
  obtain ⟨l, member, here, -⟩ := g.turn split
  have room := g.room member slot
  have acct := (g.ready.sees m).2.1
  unfold entryPosition at here ⊢
  rw [positionAt_eq] at here ⊢
  -- `Room` does not look at the slot
  have same := g.room member r.c.slot
  change Room (at_ r l) at same
  rw [← here] at same
  exact ⟨same.owed, same.money, same.lend, same.units, same.cut, same.few, same.value, same.mmBps, same.imBps,
    same.floor, same.step, same.fee⟩

/-- Settling and paying can be computed in each turn. -/
theorem Good.pays (g : Good r vault) {l : Rec.Leg} (m : l ∈ r.mine) {free spare : UInt64} (le : free.toNat ≤ r.free) :
    ∃ x, (settleAndPayOne free spare (at_ r l)).eval = .ok x := by
  have fits := g.fits m
  have few := g.few
  unfold Positions.most at few
  refine payOne_fits (T := tokens r.c vault) (g.room m r.c.slot) (by omega) ?_
  change _ + (l.lockedMm.toNat + (r.m l).realizedPool.toNat + (r.m l).insurance.toNat - _) ≤ _
  unfold part at fits
  omega

/-! ### Sentence 15 -/

theorem broke_iff (g : Good r vault) : (∃ l ∈ r.mine, r.Broke l) ↔ r.free < sum r.debt r.mine := by
  have sums := g.listed.sums (fun l _ => debt_eq r l)
  have free := g.listed.free g.sane g.isP
  constructor
  · rintro ⟨l, m, broke⟩
    refine Classical.byContradiction fun no => ?_
    obtain ⟨i, hi, hp, rfl, -⟩ := g.listed.at_ m
    have none := missing_none (free := (portfolioAt r.c r.portfolio.key).capital) (l := mine r)
      (by rw [sums, free]; omega) i hp
    rw [g.listed.missing g.sane g.isP i hi hp] at none
    unfold Call.Broke at broke
    omega
  · intro short
    obtain ⟨i, hp, some⟩ := missing_some (free := (portfolioAt r.c r.portfolio.key).capital) (l := mine r)
      (by rw [sums, free]; exact short)
    have hi : i < (legs r).length := by
      have := congrArg List.length g.listed.list
      rw [List.length_map] at this
      omega
    rw [g.listed.missing g.sane g.isP i hi hp] at some
    exact ⟨_, g.listed.perm.mem_iff.mp (List.getElem_mem hi), some⟩

theorem refresh_works {r : Call IxOp.refreshLeg} (g : Good r vault) (ix : r.ix = ⟨#[IxOp.refreshLeg]⟩)
    (none : ∀ l ∈ r.mine, ¬ r.Broke l) : r.ok := by
  have enough : sum r.debt r.mine ≤ r.free := Nat.le_of_not_lt fun short => by
    obtain ⟨l, m, broke⟩ := (broke_iff g).mpr short
    exact none l m broke
  have small := g.small
  have debts_ := g.listed.sums (fun l _ => debt_eq r l)
  refine g.ready.works (top := 2 ^ 64) Percolator.Core.Proofs.PortfolioBooked.pay_turn pure_shrinks
    Impl.PortfolioProgram.refresh.wellFormed ?_ ?_ ?_ (g.roomIn) ?_ ?_ ?_
  · exact refresh_start
  · rw [ix]
    decide
  · have size : (seenBy r).ix.size = 1 := by
      change r.ix.size = 1
      rw [ix]
      rfl
    simp only [query_bind, Query.check, Query.ixLen]
    refine ⟨_, rfl, ?_⟩
    rw [size]
    rfl
  · rw [g.free]
    unfold Positions.most at small
    omega
  · intro s _ a b
    rw [g.free] at a
    rw [debts_] at b
    unfold Positions.most at small
    refine ⟨{ s with c := excess s.a s.b }, ?_, rfl, rfl, Nat.le_of_lt (UInt64.toNat_lt _)⟩
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    refine ⟨(), ?_⟩
    have yes : s.b ≤ s.a ∧ s.b ≠ Percolator.Core.Impl.Settle.most := by
      refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), fun e => ?_⟩
      have := congrArg UInt64.toNat e
      rw [Percolator.Core.Proofs.Settle.most_toNat] at this
      omega
    rw [decide_eq_true yes]
    exact ⟨rfl, trivial⟩
  · intro pre e post split s now free _
    obtain ⟨l, m, here, -⟩ := g.turn split
    refine pay_fits ?_
    rw [now]
    change ∃ x, (settleAndPayOne s.a s.c (entryPosition (tableOf r) r.c.slot e)).eval = .ok x
    rw [here]
    exact g.pays m (by rw [free, g.free]; exact Nat.sub_le ..)

theorem close_works {r : Call IxOp.liquidate} (g : Good r vault) (ix : r.ix = ⟨#[IxOp.liquidate]⟩)
    (some : (∃ l ∈ r.mine, r.Broke l) ∨ r.spare = 0) (may : ∀ l ∈ r.mine, r.Broke l → (r.m l).status = STATUS_WINDDOWN ∨
      ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l))) : r.ok := by
  have short : r.free ≤ sum r.debt r.mine := some.elim (fun b => Nat.le_of_lt ((broke_iff g).mp b)) fun none => by
    unfold Call.spare at none
    omega
  have isC : r.isClose := rfl
  have small := g.small
  have debts_ := g.listed.sums (fun l _ => debt_eq r l)
  refine g.ready.works (top := 0) Percolator.Core.Proofs.PortfolioBooked.payOrClose_turn close_shrinks
    Impl.PortfolioProgram.closeBroken.wellFormed ?_ ?_ ?_ (g.roomIn) ?_ ?_ ?_
  · exact close_start
  · rw [ix]
    decide
  · have is : (seenBy r).ix = ⟨#[IxOp.liquidate]⟩ := ix
    simp only [query_bind, Query.check, Query.ixLen]
    rw [is]
    exact ⟨_, rfl, rfl⟩
  · rw [g.free]
    unfold Positions.most at small
    omega
  · intro s _ a b
    rw [g.free] at a
    rw [debts_] at b
    unfold Positions.most at small
    refine ⟨{ s with c := excess s.a s.b }, ?_, rfl, rfl, by
      dsimp only
      rw [Percolator.Core.Proofs.Settle.excess_toNat]
      omega⟩
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    refine ⟨(), ?_⟩
    have yes : s.a ≤ s.b := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [decide_eq_true yes]
    exact ⟨rfl, trivial⟩
  · intro pre e post split s now free spare
    obtain ⟨l, m, here, older⟩ := g.turn split
    rw [older, g.free] at free
    obtain ⟨⟨f, p, q⟩, h⟩ := g.pays m (free := s.a) (spare := s.c) (by omega)
    have turn : (settleAndPayOne s.a s.c (entryPosition (tableOf r) s.d e)).eval = .ok (f, p, q) := by
      rw [now]
      change (settleAndPayOne s.a s.c (entryPosition (tableOf r) r.c.slot e)).eval = _
      rw [here]
      exact h
    simp only [settleAndPayOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨w, q1⟩, h1, ⟨f', q2⟩, h2, rfl, rfl, rfl⟩ := h
    obtain ⟨-, owes, b⟩ := settleOne_exact h1
    obtain ⟨-, rest, b2⟩ := payOne_exact b owes h2
    rw [debt_eq] at rest
    obtain ⟨terms, side, rst, units⟩ := b2.same
    have room := g.room m r.c.slot
    have limits := (g.sane.2.2.1 _ (g.ready.each m).1).1
    -- the free money that the lock still gets is none
    generalize isQ : ({ q2 with trader := { q2.trader with
      cash := q2.trader.cash + least s.c (excess q2.trader.mm q2.trader.cash) } } : Position) = q at turn
    have none_ : s.c = 0 := eq_zero (Nat.le_zero.mp spare)
    have q_is : q = q2 := by
      rw [← isQ, none_, Percolator.Core.Proofs.Settle.least_zero, UInt64.add_zero]
    subst q_is
    obtain ⟨gone, must⟩ := mustClose_fits (q := q) (by rw [units, side]; exact room.units)
      (by rw [side, terms]; exact room.value) (by rw [rst]; exact room.step) (by rw [rst]; exact room.fee)
    refine payOrClose_fits turn must fun yes => ?_
    have goes := (closes_iff (side ▸ Nat.lt_of_le_of_lt room.few (by decide)) must).mp ((closes_of must).trans yes)
    have s_ := same r g.sane g.isP m
    have owed_ : q.debt.toNat = r.missing l := by
      rw [rest]
      unfold Call.missing
      omega
    have mm_ : q.trader.mm.toNat = mm l (r.m l) := b2.mm.trans s_.need
    have open_ : l.side ≠ SIDE_FLAT := by
      rcases goes with debt | spent
      · refine broke_open (r := r) ?_
        unfold Call.Broke
        rw [← owed_]
        exact Nat.pos_of_ne_zero fun z => debt (eq_zero z)
      · intro flat
        have raw := ((g.sane.2.1 _ g.isP).2.2.2 l m).2.2.2.2.1.mp flat
        exact spent.2.2.1 (eq_zero (mm_.trans (PortfolioThen.flat_mm raw _)))
    have mayClose : q.rest.mayClose = true := by
      rcases goes with debt | spent
      rotate_left
      · exact spent.2.1
      have broke : r.Broke l := by
        unfold Call.Broke
        rw [← owed_]
        exact Nat.pos_of_ne_zero fun z => debt (eq_zero z)
      rw [show q.rest = (at_ r l).rest from rst]
      change ((r.m l).status == STATUS_WINDDOWN || ((r.m l).status == STATUS_ACTIVE &&
        young (r.m l).markPrice r.c.slot (r.m l).lastOracleSlot (r.m l).maxStaleness)) = true
      rcases may l m broke with w | ⟨a, isYoung⟩
      · rw [w]
        rfl
      · rw [a, young_iff.mpr isYoung]
        rfl
    refine closeNow_fits mayClose ?_ ?_ ?_ ?_
    · have same := same_money b2
      have fits := g.fits m
      have few := g.few
      have buffer : q.rest.buffer.toNat = (r.m l).buffer.toNat := by rw [rst]; rfl
      have lock := b2.lock
      have paid := paid_le (at_ r l)
      rw [debt_eq] at same
      have cash : (at_ r l).trader.cash.toNat = l.lockedMm.toNat := rfl
      have pool : (at_ r l).pool.cash.toNat = (r.m l).realizedPool.toNat := rfl
      have ins : (at_ r l).pool.insurance.toNat = (r.m l).insurance.toNat := rfl
      unfold Positions.most at few
      unfold part freedOf keptOf at fits
      unfold keptOf at lock
      rw [cash, pool, ins] at same
      rw [cash] at fits lock
      change q.pool.cash.toNat + q.pool.insurance.toNat + (q.rest.buffer.toNat + q.trader.cash.toNat) < _
      omega
    · change q.trader.units.toNat ≤ q.side.units.toNat
      rw [units, side]
      exact room.units
    · change 0 < q.rest.openPositions.toNat
      rw [rst]
      exact (units_inside g m).2 open_
    · intro active
      change q.terms.active = true at active
      change q.rest.contracts = q.side.contracts
      rw [terms] at active
      rw [rst, side]
      have both := limits.1 (beq_iff_eq.mp active)
      change (if l.side = SIDE_LONG then (r.m l).oiShort else (r.m l).oiLong) = sideContracts l (r.m l)
      unfold sideContracts
      change (r.m l).oiLong = (r.m l).oiShort at both
      by_cases long : l.side = SIDE_LONG <;> simp [long, both]

theorem oneOfThemWorks : OneOfThemWorks := by
  intro op r vault sane backed few dex isP perm up wp each
  have there := sane.2.2.2 r.dex.key (.inl ⟨rfl, dex⟩)
  have ready : Ready r := ⟨sane, dex, there, isP, wp, perm, up, each, fun a m => by
    obtain ⟨l, held, same⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem (f := (·.key)) m))
    exact same ▸ numbered sane ((sane.2.1 _ isP).2.2.2 l held).1⟩
  have g : Good r vault := ⟨ready, backed, few⟩
  refine ⟨fun ix none => ?_, fun ix some may => ?_⟩
  · have isOp : op = IxOp.refreshLeg := by
      have := r.opcode.2
      rw [ix] at this
      exact this.symm
    subst isOp
    exact refresh_works g ix none
  · have isOp : op = IxOp.liquidate := by
      have := r.opcode.2
      rw [ix] at this
      exact this.symm
    subst isOp
    exact close_works g ix some may

end Percolator.Core.Proofs.PortfolioWorkable
