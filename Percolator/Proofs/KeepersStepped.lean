import Percolator.Proofs.KeepersNext

/-! # The step: one more refresh keeps the invariant -/
set_option autoImplicit false

namespace Percolator.Proofs.Keepers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions Percolator.Audit.Keepers
open Percolator.Core.Audit.PortfolioText (Call resultOf)
open Percolator.Core.Proofs.Words Percolator.Core.Proofs.PortfolioThen
open Percolator.Core.Proofs.PortfolioMoney (at_)

attribute [local irreducible] positionIn

/-- The portfolios refreshed so far, with `p`. -/
def add (S : List Pubkey) (p : Pubkey) : List Pubkey := if p ∈ S then S else p :: S

theorem mem_add {S : List Pubkey} {p q : Pubkey} : q ∈ add S p ↔ q = p ∨ q ∈ S := by
  unfold add
  split
  · exact ⟨.inr, fun h => h.elim (fun e => e ▸ ‹_›) id⟩
  · exact List.mem_cons

theorem refreshed_congr {pid dex p : Pubkey} {c d d' : Chain} (same : d'.acctOrEmpty p = d.acctOrEmpty p)
    (h : Refreshed pid dex c d p) : Refreshed pid dex c d' p := by
  have s (j : Nat) : slot d' p j = slot d p j := by unfold slot; rw [same]
  have u (j : Nat) : unpaid d' p j = unpaid d p j := by unfold unpaid; rw [s]
  have ps : paidSoFar c d' p = paidSoFar c d p := by funext j; unfold paidSoFar; rw [u]
  have sp : spare c d' p = spare c d p := by unfold spare; rw [ps]
  have hd : portfolioAt d' p = portfolioAt d p := by unfold portfolioAt; rw [same]
  have af (j : Nat) : slotAfter c d' p j = slotAfter c d p j := by unfold slotAfter; rw [u, s, sp]
  refine ⟨?_, hd ▸ h.header, fun j lt t => u j ▸ h.le j lt t, fun j lt t a => u j ▸ h.inactive j lt t a,
    fun j lt => by rw [s, af]; exact h.slots j lt, h.fits, by rw [ps]; exact h.covered,
    by rw [hd, sp]; exact h.capital, ?_, ?_, ?_⟩
  · have := h.isP
    unfold PortfolioOf portfolioAt at this ⊢
    rw [same]
    exact this
  · rw [hd]; simp only [s]; exact h.locked
  · rw [hd]; simp only [s]; exact h.totalMm
  · rw [hd]; simp only [s]; exact h.totalIm

theorem next {pid dex : Pubkey} {c : Chain} {S : List Pubkey} {r : Call IxOp.refreshLeg} (start : Sane c pid dex)
    (inv : Inv pid dex c r.c S) (h : r.Happened) (hpid : r.pid = pid) (hdex : r.dex.key = dex)
    (isP0 : PortfolioOf c pid dex r.portfolio.key)
    (room : ∀ k, (marketAt c k).totalPosPnl.toNat +
      heldIn c (add S r.portfolio.key) k (rawGain (marketAt c k)) ≤ Positions.most) :
    Inv pid dex c r.after (add S r.portfolio.key) := by
  have sane : Sane r.c pid dex := hpid ▸ hdex ▸ h.2
  obtain ⟨frame, outside, marketBytes⟩ := refresh_frame h
  obtain ⟨-, isP, -⟩ := Percolator.Core.Proofs.PortfolioRan.wholePortfolio r (.inl rfl) h
  obtain ⟨marked, -, unmarked, isP', -⟩ := Percolator.Core.Proofs.PortfolioSane.headerStays r (.inl rfl) h
  -- a refresh closes nothing, so it leaves the mark of a bankruptcy
  have headerOnly : OnlySums r.h r.h' := by
    have mark : r.h'.bankrupt = r.h.bankrupt := unmarked fun l _ goes => by
      rcases goes with ⟨close, -⟩ | ⟨close, -⟩ <;> exact absurd close (by decide : IxOp.refreshLeg ≠ IxOp.liquidate)
    have same : ({ r.h' with bankrupt := r.h.bankrupt } : Rec.Portfolio) = r.h' := by rw [← mark]
    exact same ▸ marked
  rw [hpid, hdex] at isP isP'
  obtain ⟨L, A, table⟩ := refresh_table h
  have notBroke (l) (m : l ∈ r.mine) : ¬ r.Broke l :=
    Percolator.Core.Proofs.PortfolioMoney.brokeIsRefused r rfl h l m
  have notSpent (l : Rec.Leg) : ¬ r.Spent l := fun spent =>
    absurd spent.1 (by decide : IxOp.refreshLeg ≠ IxOp.liquidate)
  have covered := (Percolator.Core.Proofs.PortfolioMoney.refresh_each h).1
  obtain ⟨p, hp⟩ : ∃ p, p = r.portfolio.key := ⟨_, rfl⟩
  rw [← hp] at isP isP' isP0 room ⊢
  have mineP : r.mine = positions r.c p := by rw [hp]; rfl
  -- a portfolio that was not refreshed yet still has the data of the start
  have fresh (new : p ∉ S) : (r.c.acctOrEmpty p).data = (c.acctOrEmpty p).data := by
    refine inv.other p new fun q m j lt => ?_
    refine Bool.eq_false_iff.mpr fun at_ => ?_
    have at_ : (slot c q j).active ≠ 0 ∧ (slot c q j).market = p := by simpa [inMarket] using at_
    have member : slot c q j ∈ positions c q := mine_slot.mpr ⟨j, lt, rfl, at_.1⟩
    have isM := ((start.2.1 q (inv.started q m)).2.2.2 _ member).1
    rw [at_.2] at isM
    have size := isM.2.1
    rw [isP0.2.1] at size
    exact absurd size (by decide)
  have freshSlot (new : p ∉ S) (j : Nat) : slot r.c p j = slot c p j := by unfold slot; rw [fresh new]
  have old (again : p ∈ S) := inv.port p again
  -- what a taken place of the call has in common with the start
  have keeps (j : Nat) (lt : j < 8) (t : (slot r.c p j).active ≠ 0) :
      (slot c p j).active ≠ 0 ∧ (slot r.c p j).market = (slot c p j).market ∧
      (slot r.c p j).side = (slot c p j).side ∧ (slot r.c p j).rawBasis = (slot c p j).rawBasis ∧
      (slot r.c p j).marketId = (slot c p j).marketId ∧ (slot r.c p j).active = (slot c p j).active := by
    by_cases again : p ∈ S
    · have is := (old again).slots j lt
      by_cases t0 : (slot c p j).active ≠ 0
      · rw [ite_eq_left t0] at is
        unfold slotAfter at is
        split at is
        · exact absurd (is ▸ rfl) t
        · exact ⟨t0, by rw [is], by rw [is], by rw [is], by rw [is], by rw [is]⟩
      · rw [ite_eq_right t0] at is
        exact absurd (is ▸ Classical.not_not.mp t0) t
    · rw [freshSlot again] at t ⊢
      exact ⟨t, rfl, rfl, rfl, rfl, rfl⟩
  have member (j : Nat) (lt : j < 8) (t : (slot r.c p j).active ≠ 0) : slot r.c p j ∈ r.mine := by
    rw [mineP]
    exact mine_slot.mpr ⟨j, lt, rfl, t⟩
  have marketOf (j : Nat) (lt : j < 8) (t : (slot c p j).active ≠ 0) : MarketOf c pid dex (slot c p j).market :=
    ((start.2.1 p isP0).2.2.2 _ (mine_slot.mpr ⟨j, lt, rfl, t⟩)).1
  have notPortfolio (l : Rec.Leg) (m : l ∈ r.mine) (q : Pubkey) (isQ : PortfolioOf c pid dex q) : l.market ≠ q := by
    intro same
    rw [mineP] at m
    obtain ⟨j, lt, is, t⟩ := mine_slot.mp m
    obtain ⟨t0, market, -⟩ := keeps j lt (is ▸ t)
    have isM := marketOf j lt t0
    rw [← market, is, same] at isM
    have size := isM.2.1
    rw [isQ.2.1] at size
    exact absurd size (by decide)
  have others (q : Pubkey) (isQ : PortfolioOf c pid dex q) (ne : q ≠ p) : r.after.acctOrEmpty q = r.c.acctOrEmpty q :=
    outside q (hp ▸ ne) fun l m => notPortfolio l m q isQ
  -- the money of a market that is not a portfolio of the run
  have notS (k : Pubkey) (out : k ∉ add S p) : k ∉ S ∧ k ≠ p :=
    ⟨fun m => out (mem_add.mpr (.inr m)), fun e => out (mem_add.mpr (.inl e))⟩
  have movedNow (k : Pubkey) (out : k ∉ add S p) : OnlyMoneyMoved (marketAt r.c k) (marketAt r.after k) := by
    by_cases hit : ∃ l ∈ r.mine, l.market = k
    · obtain ⟨l, m, rfl⟩ := hit
      exact ((positionsStay r (.inl rfl) h).1 l m (notBroke l m) (notSpent l)).1
    · have same : r.after.acctOrEmpty k = r.c.acctOrEmpty k :=
        outside k (hp ▸ (notS k out).2) fun l m e => hit ⟨l, m, e⟩
      unfold marketAt OnlyMoneyMoved
      rw [same]
  -- no gain is cut
  have sameResult (new : p ∉ S) (j : Nat) (lt : j < 8) (t : (slot c p j).active ≠ 0) :
      r.result (slot c p j) = result c p j := by
    have rt : (slot r.c p j).active ≠ 0 := by rw [freshSlot new]; exact t
    have mem := member j lt rt
    rw [freshSlot new] at mem
    have isM := marketOf j lt t
    obtain ⟨k, hk⟩ : ∃ k, k = (slot c p j).market := ⟨_, rfl⟩
    have out : k ∉ S := by
      intro m
      have size := isM.2.1
      rw [← hk, (inv.started k m).2.1] at size
      exact absurd size (by decide)
    have money := inv.money k out
    have le := (Percolator.Core.Proofs.PortfolioMoney.held start isP0
      (mine_slot.mpr ⟨j, lt, rfl, t⟩ : slot c p j ∈ positions c p)).1
    have le' := (Percolator.Core.Proofs.PortfolioMoney.held sane isP (mineP ▸ mem)).1
    have all := room k
    have add_ : add S p = p :: S := by unfold add; rw [ite_eq_right new]
    rw [add_, held_total, total_cons] at all
    have one : rawGain (marketAt c k) (slot c p j) ≤
        over (inMarket c p k) (fun i => rawGain (marketAt c k) (slot c p i)) (List.range 8) := by
      have at_ : inMarket c p k j = true := by simp [inMarket, t, hk]
      rw [over_split List.nodup_range (List.mem_range.mpr lt) at_]
      omega
    have others_ : total c k S (unpaid r.c) ≤
        total c k S (unpaid c) + total c k S (fun q i => rawGain (marketAt c k) (slot c q i)) := by
      rw [← total_add]
      refine total_le fun q m i li at_ => ?_
      have at_ : (slot c q i).active ≠ 0 ∧ (slot c q i).market = k := by simpa [inMarket] using at_
      refine Nat.le_trans ((inv.port q m).le i li at_.1) ?_
      have := result_le_raw (place c q i) (place c q i).totalPosPnl.toNat (slot c q i)
      have is : place c q i = marketAt c k := by unfold place; rw [at_.2]
      rw [is] at this
      unfold gain unpaid result
      rw [is]
      omega
    have owed := money.owed
    have roomNow : (marketAt r.c k).totalPosPnl.toNat + rawGain (marketAt c k) (slot c p j) ≤ Positions.most := by
      omega
    have roomStart : (marketAt c k).totalPosPnl.toNat + rawGain (marketAt c k) (slot c p j) ≤ Positions.most := by
      omega
    rw [← hk] at le le'
    unfold Call.result Call.m result place
    rw [← hk, (money_only money.only _ _).1]
    exact result_indep le' le roomNow roomStart
  -- the numbers of a taken place of the call
  have old_fits (j : Nat) (lt : j < 8) (t : (slot c p j).active ≠ 0) (again : p ∈ S) := (old again).fits j lt t
  have numbers (j : Nat) (lt : j < 8) (t : (slot r.c p j).active ≠ 0) :
      let l := slot r.c p j
      mm l (r.m l) = mm (slot c p j) (place c p j) ∧ im l (r.m l) = im (slot c p j) (place c p j) ∧
      (at_ r l).side.k = (if (slot c p j).side = SIDE_FLAT then (slot c p j).entryK
        else index (place c p j) (slot c p j).side) ∧
      r.gain l = (if p ∈ S then unpaid r.c p j else gain c p j) ∧
      r.loss l = (if p ∈ S then 0 else loss c p j) ∧
      r.debt l = (if p ∈ S then 0 else debt c p j) ∧
      r.kept l = (if p ∈ S then kept c p j + filled c p (spare c r.c p) j else kept c p j) ∧
      r.lacks l = (if p ∈ S then lacks c p j - filled c p (spare c r.c p) j else lacks c p j) ∧
      r.left l - r.kept l = (if p ∈ S then 0 else left c p j - kept c p j) := by
    intro l
    obtain ⟨t0, market, side, raw, -, -⟩ := keeps j lt t
    have out : (slot c p j).market ∉ S := by
      intro m
      have size := (marketOf j lt t0).2.1
      rw [(inv.started _ m).2.1] at size
      exact absurd size (by decide)
    have moved := (inv.money _ out).only
    have same (bps : Rec.Leg → Rec.Market → Nat) (f : ∀ m, bps l m = bps (slot c p j) m) :
        bps l (marketAt r.c (slot c p j).market) = bps (slot c p j) (marketAt r.c (slot c p j).market) := f _
    have margins (bps : UInt64) (m : Rec.Market) : marginNeeded l m bps = marginNeeded (slot c p j) m bps := by
      have a : l.side = (slot c p j).side := side
      have b : l.rawBasis = (slot c p j).rawBasis := raw
      unfold marginNeeded contractsUp sideContracts sideUnits
      rw [a, b]
    have mk : r.m l = marketAt r.c (slot c p j).market := by
      unfold Call.m
      rw [show l.market = (slot c p j).market from market]
    have mmIs : mm l (r.m l) = mm (slot c p j) (place c p j) := by
      rw [mk]
      exact (show _ = mm (slot c p j) _ from margins _ _).trans (money_only moved _ 0).2.1
    have imIs : im l (r.m l) = im (slot c p j) (place c p j) := by
      rw [mk]
      exact (show _ = im (slot c p j) _ from margins _ _).trans (money_only moved _ 0).2.2.1
    have indexIs : index (r.m l) (slot c p j).side = index (place c p j) (slot c p j).side := by
      rw [mk]
      exact (money_only moved _ 0).2.2.2.1
    have kk : (at_ r l).side.k = if l.side = SIDE_FLAT then l.entryK else index (r.m l) l.side := rfl
    have entry : (at_ r l).side.k = (if (slot c p j).side = SIDE_FLAT then (slot c p j).entryK
        else index (place c p j) (slot c p j).side) := by
      rw [kk, show l.side = (slot c p j).side from side, indexIs]
      by_cases flat : (slot c p j).side = SIDE_FLAT
      · simp only [flat, ↓reduceIte]
        change (slot r.c p j).entryK = _
        by_cases again : p ∈ S
        · have is := (old again).slots j lt
          rw [ite_eq_left t0] at is
          unfold slotAfter at is
          split at is
          · exact absurd (is ▸ rfl) t
          rw [is]
        · exact congrArg Rec.Leg.entryK (freshSlot again j)
      · simp only [flat, ↓reduceIte]
    refine ⟨mmIs, imIs, entry, ?_⟩
    by_cases again : p ∈ S
    · simp only [again, ↓reduceIte]
      have is := (old again).slots j lt
      rw [ite_eq_left t0] at is
      unfold slotAfter at is
      split at is
      · exact absurd (is ▸ rfl) t
      have settled : l.side ≠ SIDE_FLAT → l.entryK = index (r.m l) l.side := by
        intro live
        have live : (slot c p j).side ≠ SIDE_FLAT := side ▸ live
        rw [show l.side = (slot c p j).side from side, indexIs]
        change (slot r.c p j).entryK = _
        rw [is]
        exact ite_eq_right live
      have zero : r.result l = 0 := result_zero settled
      have gainIs : r.gain l = unpaid r.c p j := by
        unfold Call.gain unpaid
        rw [zero, Int.add_zero, Int.toNat_natCast]
      have lossIs : r.loss l = 0 := by
        unfold Call.loss
        rw [zero, Int.add_zero]
        omega
      have mm64 := (old_fits j lt t0 again).1
      have le : kept c p j + filled c p (spare c r.c p) j ≤ mm (slot c p j) (place c p j) := by
        unfold filled lacks kept
        omega
      have lockIs : l.lockedMm.toNat = kept c p j + filled c p (spare c r.c p) j := by
        change (slot r.c p j).lockedMm.toNat = _
        rw [is]
        exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt le mm64)
      have keptIs : r.kept l = kept c p j + filled c p (spare c r.c p) j := by
        unfold Call.kept Call.left
        rw [lossIs, Nat.sub_zero, lockIs, mmIs, Nat.min_eq_left le]
      refine ⟨gainIs, lossIs, ?_, keptIs, ?_, ?_⟩
      · unfold Call.debt
        rw [lossIs, Nat.zero_sub]
      · unfold Call.lacks
        rw [mmIs, keptIs]
        unfold lacks
        omega
      · unfold Call.left
        rw [lossIs, Nat.sub_zero, lockIs, keptIs, Nat.sub_self]
    · simp only [again, ↓reduceIte]
      have is : l = slot c p j := freshSlot again j
      have res : r.result l = result c p j := by rw [is]; exact sameResult again j lt t0
      have gainIs : r.gain l = gain c p j := by
        unfold Call.gain gain
        rw [res, is]
      have lossIs : r.loss l = loss c p j := by
        unfold Call.loss loss
        rw [res, is]
      have keptIs : r.kept l = kept c p j := by
        unfold Call.kept Call.left kept left
        rw [lossIs, mmIs, is]
      refine ⟨gainIs, lossIs, ?_, keptIs, ?_, ?_⟩
      · unfold Call.debt debt
        rw [lossIs, is]
      · unfold Call.lacks lacks
        rw [mmIs, keptIs]
      · unfold Call.left left
        rw [lossIs, keptIs, is]
  have untaken (j : Nat) (lt : j < 8) (t : (slot c p j).active ≠ 0) (gone : ¬(slot r.c p j).active ≠ 0) :
      p ∈ S ∧ (slot c p j).side = SIDE_FLAT ∧ unpaid r.c p j = 0 ∧ slot r.c p j = noPosition ∧ lacks c p j = 0 ∧
      mm (slot c p j) (place c p j) = 0 ∧ im (slot c p j) (place c p j) = 0 := by
    have again : p ∈ S := Classical.byContradiction fun new => gone (by rw [freshSlot new]; exact t)
    have is := (old again).slots j lt
    rw [ite_eq_left t] at is
    unfold slotAfter at is
    split at is
    · rename_i x
      have none : unpaid r.c p j = 0 := x.2
      have raw : (slot c p j).rawBasis = 0 :=
        (((start.2.1 p isP0).2.2.2 _ (mine_slot.mpr ⟨j, lt, rfl, t⟩)).2.2.2.2.1).mp x.1
      exact ⟨again, x.1, none, is, (flat_lacks start isP0 lt t x.1).2.1, flat_mm raw _, flat_mm raw _⟩
    · exact absurd (by rw [is]; exact t) gone
  -- sums over the positions of the call, as sums over the places of the start
  have sumRc (f : Rec.Leg → Nat) (g : Nat → Nat)
      (on : ∀ j < 8, (slot r.c p j).active ≠ 0 → f (slot r.c p j) = g j)
      (off : ∀ j < 8, (slot c p j).active ≠ 0 → ¬(slot r.c p j).active ≠ 0 → g j = 0) :
      PortfolioText.Call.sum f r.mine = all c p g := by
    rw [mineP, sum_mine]
    unfold all over
    congr 1
    refine List.map_congr_left fun j m => ?_
    have lt := List.mem_range.mp m
    by_cases t : (slot r.c p j).active ≠ 0
    · have t0 := (keeps j lt t).1
      simp only [taken, t, t0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact on j lt t
    · have no : taken r.c p j = false := by simp [taken, Classical.not_not.mp t]
      rw [no]
      by_cases t0 : (slot c p j).active ≠ 0
      · simp [taken, t0, off j lt t0 t]
      · simp [taken, Classical.not_not.mp t0]
  obtain ⟨paidNow, hPaidNow⟩ : ∃ f : Nat → Nat, f = fun j =>
      if (slot r.c p j).active ≠ 0 then r.paid (slot r.c p j) else 0 := ⟨_, rfl⟩
  have paidOn (j : Nat) (t : (slot r.c p j).active ≠ 0) : paidNow j = r.paid (slot r.c p j) := by
    rw [hPaidNow]; exact ite_eq_left t
  have paidOff (j : Nat) (t : ¬(slot r.c p j).active ≠ 0) : paidNow j = 0 := by
    rw [hPaidNow]; exact ite_eq_right t
  -- what stands in a taken place afterwards
  have afterSlot (j : Nat) (lt : j < 8) (t : (slot r.c p j).active ≠ 0) :
      (r.Done (slot r.c p j) ∧ slot r.after p j = noPosition) ∨
      (¬r.Done (slot r.c p j) ∧ Now r (slot r.c p j) (slot r.after p j)) := by
    have records := table.records j lt
    rw [← hp] at records
    obtain ⟨i, hi, ha, isL, isA⟩ := records t
    have mem : L[i] ∈ r.mine := table.perm.mem_iff.mp (List.getElem_mem hi)
    by_cases done : r.Done (slot r.c p j)
    · exact .inl ⟨done, (isA.symm).trans (table.gone i hi ha (.inr (isL ▸ done)))⟩
    · have now := table.stays i hi ha (Percolator.Core.Proofs.PortfolioThen.goes_not (notBroke _ mem) (notSpent _))
        (isL ▸ done)
      have a : A[i] = slot r.after p j := isA
      have b : L[i] = slot r.c p j := isL
      rw [a, b] at now
      exact .inr ⟨done, now⟩
  have stillSlot (j : Nat) (lt : j < 8) (t : ¬(slot r.c p j).active ≠ 0) : slot r.after p j = slot r.c p j := by
    have free := table.free j lt
    rw [← hp] at free
    exact free (Classical.not_not.mp t)
  have unpaidAfter (j : Nat) (lt : j < 8) (t : (slot r.c p j).active ≠ 0) :
      unpaid r.after p j = r.gain (slot r.c p j) - r.paid (slot r.c p j) := by
    rcases afterSlot j lt t with ⟨done, is⟩ | ⟨-, now⟩
    · unfold unpaid
      rw [is, done.2, Nat.sub_self]
      rfl
    · exact now.unpaid
  have leNow (j : Nat) (lt : j < 8) (t : (slot c p j).active ≠ 0) :
      unpaid r.after p j ≤ gain c p j ∧
      paidSoFar c r.after p j = (if p ∈ S then paidSoFar c r.c p j else 0) + paidNow j ∧
      ((place c p j).status ≠ STATUS_ACTIVE → unpaid r.after p j = gain c p j) := by
    by_cases rt : (slot r.c p j).active ≠ 0
    · have u := unpaidAfter j lt rt
      have le := paid_le_gain r (slot r.c p j)
      have g := (numbers j lt rt).2.2.2.1
      have was : p ∈ S → unpaid r.c p j ≤ gain c p j := fun again => (old again).le j lt t
      have idle : (place c p j).status ≠ STATUS_ACTIVE → r.paid (slot r.c p j) = 0 ∧
          (p ∈ S → unpaid r.c p j = gain c p j) := by
        intro stopped
        refine ⟨?_, fun again => (old again).inactive j lt t stopped⟩
        have out : (slot c p j).market ∉ S := by
          intro m
          have size := (marketOf j lt t).2.1
          rw [(inv.started _ m).2.1] at size
          exact absurd size (by decide)
        have status : (r.m (slot r.c p j)).status = (place c p j).status := by
          unfold Call.m
          rw [(keeps j lt rt).2.1]
          exact (money_only (inv.money _ out).only (slot c p j) 0).2.2.2.2.1
        unfold Call.paid Positions.payable
        dsimp only
        rw [ite_eq_left (by rw [status]; exact stopped)]
      unfold paidSoFar
      rw [paidOn j rt]
      by_cases again : p ∈ S
      · rw [ite_eq_left again] at g ⊢
        have := was again
        refine ⟨by omega, by omega, fun stopped => ?_⟩
        obtain ⟨a, b⟩ := idle stopped
        have := b again
        omega
      · rw [ite_eq_right again] at g ⊢
        refine ⟨by omega, by omega, fun stopped => ?_⟩
        have := (idle stopped).1
        omega
    · obtain ⟨again, -, none, is, -⟩ := untaken j lt t rt
      have now : unpaid r.after p j = 0 := by
        unfold unpaid
        rw [stillSlot j lt rt, is]
        rfl
      unfold paidSoFar
      rw [paidOff j rt, ite_eq_left again, now, none]
      refine ⟨Nat.zero_le _, rfl, fun stopped => ?_⟩
      have := (old again).inactive j lt t stopped
      omega
  -- the free money
  have debtSum : PortfolioText.Call.sum r.debt r.mine = if p ∈ S then 0 else all c p (debt c p) := by
    rw [sumRc r.debt (fun j => if p ∈ S then 0 else debt c p j) (fun j lt t => (numbers j lt t).2.2.2.2.2.1)
      (fun j lt t0 t => by simp [(untaken j lt t0 t).1])]
    split
    · exact over_none fun _ _ _ => rfl
    · rfl
  have freeSum : PortfolioText.Call.sum (fun l => r.left l - r.kept l + r.paid l) r.mine =
      all c p (fun j => (if p ∈ S then 0 else left c p j - kept c p j) + paidNow j) := by
    refine sumRc _ _ (fun j lt t => ?_) (fun j lt t0 t => ?_)
    · rw [paidOn j t, (numbers j lt t).2.2.2.2.2.2.2.2]
    · simp [(untaken j lt t0 t).1, paidOff j t]
  obtain ⟨P, hP⟩ : ∃ P, P = all c p paidNow := ⟨_, rfl⟩
  have spareAfter : spare c r.after p = (portfolioAt c p).capital.toNat +
      (all c p (fun j => left c p j - kept c p j + (if p ∈ S then paidSoFar c r.c p j else 0)) + P) -
      all c p (debt c p) := by
    unfold spare
    rw [hP]
    unfold all
    rw [← over_add]
    congr 2
    refine over_congr fun j m => ?_
    split
    · rename_i t
      have t : (slot c p j).active ≠ 0 := by simpa [taken] using t
      have := (leNow j (List.mem_range.mp m) t).2.1
      omega
    · rfl
  have coveredAfter : all c p (debt c p) ≤ (portfolioAt c p).capital.toNat +
      (all c p (fun j => left c p j - kept c p j + (if p ∈ S then paidSoFar c r.c p j else 0)) + P) := by
    by_cases again : p ∈ S
    · have := (old again).covered
      simp only [again, ↓reduceIte]
      omega
    · simp only [again, ↓reduceIte, Nat.add_zero]
      have h0 : r.h.capital = (portfolioAt c p).capital := by
        change (portfolioAt r.c r.portfolio.key).capital = _
        rw [← hp]; unfold portfolioAt; rw [fresh again]
      have c' := covered
      unfold Call.free at c'
      rw [debtSum, freeSum, h0] at c'
      simp only [again, ↓reduceIte] at c'
      rw [hP]
      unfold all at c' ⊢
      rw [← over_add]
      exact c'
  have rSpare : r.spare = if p ∈ S then spare c r.c p - lacksAll c p + P else spare c r.after p := by
    have cap : r.h.capital = (portfolioAt r.c p).capital := by
      change (portfolioAt r.c r.portfolio.key).capital = _
      rw [← hp]
    unfold Call.spare Call.free
    rw [debtSum, freeSum, cap]
    by_cases again : p ∈ S
    · simp only [again, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
      rw [(old again).capital, hP]
    · simp only [again, ↓reduceIte]
      rw [spareAfter]
      simp only [again, ↓reduceIte, Nat.add_zero]
      have h0 : (portfolioAt r.c p).capital = (portfolioAt c p).capital := by
        unfold portfolioAt; rw [fresh again]
      rw [h0, hP]
      unfold all
      rw [← over_add]
  -- what the locks lack, up to a market number
  obtain ⟨E, hE⟩ : ∃ E, E = spare c r.c p := ⟨_, rfl⟩
  obtain ⟨lacksNow, hLacks⟩ : ∃ f : Nat → Nat, f = fun j =>
      if p ∈ S then lacks c p j - filled c p E j else lacks c p j := ⟨_, rfl⟩
  have lacksOn (j : Nat) (lt : j < 8) (t : (slot r.c p j).active ≠ 0) : r.lacks (slot r.c p j) = lacksNow j := by
    rw [hLacks, hE]
    exact (numbers j lt t).2.2.2.2.2.2.2.1
  have lacksOff (j : Nat) (lt : j < 8) (t0 : (slot c p j).active ≠ 0) (t : ¬(slot r.c p j).active ≠ 0) :
      lacksNow j = 0 := by
    have := (untaken j lt t0 t).2.2.2.2.1
    rw [hLacks]
    simp only [this, Nat.zero_sub, ite_self]
  have belowNow (bound : Nat) : below (number c p) (fun i => if taken c p i then lacksNow i else 0)
      (List.range 8) bound =
      if p ∈ S then lacksBelow c p bound - min E (lacksBelow c p bound) else lacksBelow c p bound := by
    by_cases again : p ∈ S
    · rw [ite_eq_left again]
      have g := greedy (key := number c p) (a := fun i => if taken c p i then lacks c p i else 0)
        (l := List.range 8) List.nodup_range E (by
          intro i mi j mj same ai aj
          have ti : (slot c p i).active ≠ 0 := by
            simp only [taken, ne_eq, decide_eq_true_eq, ite_eq_right_iff, Classical.not_imp] at ai
            exact ai.1
          have tj : (slot c p j).active ≠ 0 := by
            simp only [taken, ne_eq, decide_eq_true_eq, ite_eq_right_iff, Classical.not_imp] at aj
            exact aj.1
          exact one_each start isP0 (List.mem_range.mp mi) (List.mem_range.mp mj) ti tj same) bound
      have sum : below (number c p) (fun i => if taken c p i then lacksNow i else 0) (List.range 8) bound +
          below (number c p) (fun i => min (if taken c p i then lacks c p i else 0)
            (E - below (number c p) (fun i => if taken c p i then lacks c p i else 0) (List.range 8)
              (number c p i))) (List.range 8) bound = lacksBelow c p bound := by
        unfold lacksBelow below
        rw [← over_add]
        refine over_congr fun i _ => ?_
        split
        · rw [hLacks]
          simp only [again, ↓reduceIte]
          by_cases t : taken c p i = true
          · simp only [t, ↓reduceIte]
            unfold filled lacksBelow below
            omega
          · simp only [t, Bool.false_eq_true, ↓reduceIte, Nat.zero_min]
        · rfl
      have g' : below (number c p) (fun i => min (if taken c p i then lacks c p i else 0)
            (E - below (number c p) (fun i => if taken c p i then lacks c p i else 0) (List.range 8)
              (number c p i))) (List.range 8) bound = min E (lacksBelow c p bound) := g
      omega
    · rw [ite_eq_right again]
      unfold lacksBelow
      rw [hLacks]
      simp only [again, ↓reduceIte]
  have lacksSum : PortfolioText.Call.sum r.lacks r.mine =
      if p ∈ S then lacksAll c p - min E (lacksAll c p) else lacksAll c p := by
    rw [sumRc r.lacks lacksNow lacksOn lacksOff, ← lacks_below_all]
    have := belowNow (2 ^ 64)
    rw [← this]
    unfold all below
    refine over_congr fun i _ => ?_
    have lt : number c p i < 2 ^ 64 := (slot c p i).marketId.toNat_lt
    simp only [lt, decide_true, ↓reduceIte]
  have olderSum (j : Nat) (lt : j < 8) (t : (slot r.c p j).active ≠ 0) :
      PortfolioText.Call.sum r.lacks (r.older (slot r.c p j)) =
      if p ∈ S then lacksBelow c p (number c p j) - min E (lacksBelow c p (number c p j))
      else lacksBelow c p (number c p j) := by
    rw [← belowNow]
    have filtered : PortfolioText.Call.sum r.lacks (r.older (slot r.c p j)) =
        PortfolioText.Call.sum (fun l => if l.marketId < (slot r.c p j).marketId then r.lacks l else 0) r.mine := by
      unfold Call.older PortfolioText.Call.sum
      generalize r.mine = ls
      induction ls with
      | nil => rfl
      | cons a ls ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
        by_cases x : a.marketId < (slot r.c p j).marketId
        · simp only [x, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
        · simp only [x, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have idj : (slot r.c p j).marketId = (slot c p j).marketId := (keeps j lt t).2.2.2.2.1
    rw [filtered, sumRc _ (fun i => if number c p i < number c p j then lacksNow i else 0)
      (fun i li ti => ?_) (fun i li t0 ti => by simp only [lacksOff i li t0 ti, ite_self])]
    · unfold all below over
      congr 1
      refine List.map_congr_left fun i _ => ?_
      by_cases x : number c p i < number c p j <;> simp [x]
    · have idi : (slot r.c p i).marketId = (slot c p i).marketId := (keeps i li ti).2.2.2.2.1
      rw [lacksOn i li ti, idi, idj]
      unfold number
      simp only [UInt64.lt_iff_toNat_lt]
  have roomOlder (j : Nat) (lt : j < 8) (t : (slot c p j).active ≠ 0) :
      lacksBelow c p (number c p j) + lacks c p j ≤ lacksAll c p := by
    have tk : taken c p j = true := by simp [taken, t]
    have split := over_split (q := taken c p) (f := lacks c p) List.nodup_range (List.mem_range.mpr lt) tk
    unfold lacksAll all
    rw [split]
    refine Nat.add_le_add_right ?_ _
    unfold lacksBelow below over
    have le : ∀ l : List Nat, (l.map fun i => if decide (number c p i < number c p j) = true then
          (if taken c p i then lacks c p i else 0) else 0).sum ≤
        (l.map fun i => if (taken c p i && i != j) = true then lacks c p i else 0).sum := by
      intro l
      induction l with
      | nil => exact Nat.le_refl _
      | cons a l ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        refine Nat.add_le_add ?_ ih
        by_cases low : number c p a < number c p j
        · have ne : a ≠ j := fun e => by rw [e] at low; exact Nat.lt_irrefl _ low
          simp [low, ne]
        · simp [low]
    exact le _
  have lockNow (j : Nat) (lt : j < 8) (t : (slot r.c p j).active ≠ 0) :
      lockOf r (slot r.c p j) = kept c p j + filled c p (spare c r.after p) j := by
    have t0 := (keeps j lt t).1
    have k := (numbers j lt t).2.2.2.2.2.2.1
    have l := lacksOn j lt t
    have o := olderSum j lt t
    unfold lockOf
    rw [k, l, o, rSpare, hLacks, hE]
    by_cases again : p ∈ S
    · simp only [again, ↓reduceIte]
      have eAfter : spare c r.after p = spare c r.c p + P := by
        have cov := (old again).covered
        rw [spareAfter]
        unfold spare
        simp only [again, ↓reduceIte]
        omega
      have below := roomOlder j lt t0
      have := fill_again (spare c r.c p) (lacksAll c p) P (lacksBelow c p (number c p j)) (lacks c p j) below
      rw [eAfter]
      unfold filled
      omega
    · simp only [again, ↓reduceIte]
      rfl
  have capitalNow : (portfolioAt r.after p).capital.toNat = spare c r.after p - lacksAll c p := by
    have cap : r.h'.capital = (portfolioAt r.after p).capital := by
      change (portfolioAt r.after r.portfolio.key).capital = _
      rw [← hp]
    rw [← cap, table.capital, rSpare, lacksSum, hE]
    by_cases again : p ∈ S
    · simp only [again, ↓reduceIte]
      have eAfter : spare c r.after p = spare c r.c p + P := by
        have cov := (old again).covered
        rw [spareAfter]
        unfold spare
        simp only [again, ↓reduceIte]
        omega
      omega
    · simp only [again, ↓reduceIte]
  have slotsNow (j : Nat) (lt : j < 8) :
      (slot r.after p j = if (slot c p j).active ≠ 0 then slotAfter c r.after p j else slot c p j) ∧
      ((slot c p j).active ≠ 0 →
        mm (slot c p j) (place c p j) < 2 ^ 64 ∧ im (slot c p j) (place c p j) < 2 ^ 64) := by
    by_cases z0 : (slot c p j).active = 0
    · have t0 : ¬(slot c p j).active ≠ 0 := fun x => x z0
      have rt : ¬(slot r.c p j).active ≠ 0 := fun t => t0 (keeps j lt t).1
      refine ⟨?_, fun t => absurd t t0⟩
      rw [ite_eq_right t0, stillSlot j lt rt]
      by_cases again : p ∈ S
      · have is := (old again).slots j lt
        rwa [ite_eq_right t0] at is
      · exact freshSlot again j
    have t0 : (slot c p j).active ≠ 0 := z0
    rw [ite_eq_left t0]
    by_cases z1 : (slot r.c p j).active = 0
    · have rt : ¬(slot r.c p j).active ≠ 0 := fun x => x z1
      obtain ⟨-, flat, -, is, -, mm0, im0⟩ := untaken j lt t0 rt
      refine ⟨?_, fun _ => by rw [mm0, im0]; decide⟩
      have now : slot r.after p j = noPosition := (stillSlot j lt rt).trans is
      have none : unpaid r.after p j = 0 := by
        unfold unpaid
        rw [now]
        rfl
      rw [now]
      unfold slotAfter
      rw [ite_eq_left ⟨flat, none⟩]
    have rt : (slot r.c p j).active ≠ 0 := z1
    have u := unpaidAfter j lt rt
    have le := paid_le_gain r (slot r.c p j)
    have side : (slot r.c p j).side = (slot c p j).side := (keeps j lt rt).2.2.1
    rcases afterSlot j lt rt with ⟨done, is⟩ | ⟨notDone, now⟩
    · have flat : (slot c p j).side = SIDE_FLAT := side ▸ done.1
      have raw : (slot c p j).rawBasis = 0 :=
        (((start.2.1 p isP0).2.2.2 _ (mine_slot.mpr ⟨j, lt, rfl, t0⟩)).2.2.2.2.1).mp flat
      have mm0 : mm (slot c p j) (place c p j) = 0 := flat_mm raw _
      have im0 : im (slot c p j) (place c p j) = 0 := flat_mm raw _
      refine ⟨?_, fun _ => by rw [mm0, im0]; decide⟩
      have none : unpaid r.after p j = 0 := by rw [u, done.2, Nat.sub_self]
      rw [is]
      unfold slotAfter
      rw [ite_eq_left ⟨flat, none⟩]
    have n := numbers j lt rt
    have mmIs : (slot r.after p j).cachedMm.toNat = mm (slot c p j) (place c p j) := now.mm.trans n.1
    have imIs : (slot r.after p j).cachedIm.toNat = im (slot c p j) (place c p j) := now.im.trans n.2.1
    have mm64 : mm (slot c p j) (place c p j) < 2 ^ 64 := mmIs ▸ UInt64.toNat_lt _
    have im64 : im (slot c p j) (place c p j) < 2 ^ 64 := imIs ▸ UInt64.toNat_lt _
    refine ⟨?_, fun _ => ⟨mm64, im64⟩⟩
    have live : ¬((slot c p j).side = SIDE_FLAT ∧ unpaid r.after p j = 0) := by
      rintro ⟨flat, none⟩
      exact notDone ⟨side.trans flat, by omega⟩
    have before : slot r.c p j = { slot c p j with
        entryK := (slot r.c p j).entryK, posPnl := (slot r.c p j).posPnl, cachedMm := (slot r.c p j).cachedMm,
        cachedIm := (slot r.c p j).cachedIm, lockedMm := (slot r.c p j).lockedMm } := by
      by_cases again : p ∈ S
      · have is := (old again).slots j lt
        rw [ite_eq_left t0] at is
        unfold slotAfter at is
        split at is
        · exact absurd (is ▸ rfl) rt
        · rw [is]
      · rw [freshSlot again]
    have after : slot r.after p j = { slot c p j with
        entryK := (slot r.after p j).entryK, posPnl := (slot r.after p j).posPnl,
        cachedMm := (slot r.after p j).cachedMm, cachedIm := (slot r.after p j).cachedIm,
        lockedMm := (slot r.after p j).lockedMm } := by
      have same := now.same
      rw [before] at same
      exact same
    have entry : (slot r.after p j).entryK = if (slot c p j).side = SIDE_FLAT then (slot c p j).entryK
        else index (place c p j) (slot c p j).side := now.index.trans n.2.2.1
    have mmW : (slot r.after p j).cachedMm = UInt64.ofNat (mm (slot c p j) (place c p j)) :=
      UInt64.toNat_inj.mp (mmIs.trans (UInt64.toNat_ofNat_of_lt' mm64).symm)
    have imW : (slot r.after p j).cachedIm = UInt64.ofNat (im (slot c p j) (place c p j)) :=
      UInt64.toNat_inj.mp (imIs.trans (UInt64.toNat_ofNat_of_lt' im64).symm)
    have lockIs : (slot r.after p j).lockedMm.toNat = kept c p j + filled c p (spare c r.after p) j :=
      now.lock.trans (lockNow j lt rt)
    have lockW : (slot r.after p j).lockedMm = UInt64.ofNat (kept c p j + filled c p (spare c r.after p) j) :=
      UInt64.toNat_inj.mp (lockIs.trans (UInt64.toNat_ofNat_of_lt' (lockIs ▸ UInt64.toNat_lt _)).symm)
    unfold slotAfter
    rw [ite_eq_right live, ← entry, ← mmW, ← imW, ← lockW]
    exact after
  have refreshed : Refreshed pid dex c r.after p := by
    obtain ⟨locked, totalMm, totalIm⟩ := table.sums
    have h' : r.h' = portfolioAt r.after p := by
      change portfolioAt r.after r.portfolio.key = _
      rw [← hp]
    have mine' : r.mine' = positions r.after p := by
      change positions r.after r.portfolio.key = _
      rw [← hp]
    rw [h', mine', sum_mine] at locked totalMm totalIm
    refine ⟨isP', ?_, fun j lt t => (leNow j lt t).1, fun j lt t s => (leNow j lt t).2.2 s,
      fun j lt => (slotsNow j lt).1, fun j lt t => (slotsNow j lt).2 t, ?_, capitalNow, locked, totalMm, totalIm⟩
    · have only : OnlySums r.h (portfolioAt r.after p) := h' ▸ headerOnly
      have was : r.h = portfolioAt r.c p := by
        change portfolioAt r.c r.portfolio.key = _
        rw [← hp]
      rw [was] at only
      by_cases again : p ∈ S
      · have first := (old again).header
        unfold OnlySums at only first ⊢
        rw [only, first]
      · have : portfolioAt r.c p = portfolioAt c p := by unfold portfolioAt; rw [fresh again]
        rwa [this] at only
    · have := coveredAfter
      have sum : all c p (fun j => left c p j - kept c p j + paidSoFar c r.after p j) =
          all c p (fun j => left c p j - kept c p j + (if p ∈ S then paidSoFar c r.c p j else 0)) + P := by
        rw [hP]
        unfold all
        rw [← over_add]
        refine over_congr fun j m => ?_
        split
        · rename_i t
          have t : (slot c p j).active ≠ 0 := by simpa [taken] using t
          have := (leNow j (List.mem_range.mp m) t).2.1
          omega
        · rfl
      omega
  have same (q : Pubkey) (m : q ∈ S) (ne : q ≠ p) : r.after.acctOrEmpty q = r.c.acctOrEmpty q :=
    others q (inv.started q m) ne
  refine ⟨?_, fun q m => ?_, fun k => ?_, fun k out none => ?_, fun k out => ?_, fun k out i off => ?_,
    fun k out => ?_, fun q m => ?_⟩
  · unfold add
    split
    · exact inv.nodup
    · exact List.nodup_cons.mpr ⟨‹_›, inv.nodup⟩
  · rcases mem_add.mp m with rfl | m
    · exact isP0
    · exact inv.started q m
  · have a := frame k
    have b := inv.frame k
    generalize r.after.acctOrEmpty k = x at a ⊢
    generalize r.c.acctOrEmpty k = y at a b
    generalize c.acctOrEmpty k = z at b ⊢
    cases x; cases y; cases z
    simp only [ChainAcct.mk.injEq] at a b ⊢
    obtain ⟨a1, a2, a3, -, a5⟩ := a
    obtain ⟨b1, b2, b3, -, b5⟩ := b
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, trivial, a5.trans b5⟩
  · have noHit : ¬∃ l ∈ r.mine, l.market = k := by
      rintro ⟨l, ml, is⟩
      rw [mineP] at ml
      obtain ⟨j, lt, at_, t⟩ := mine_slot.mp ml
      obtain ⟨t0, market, -⟩ := keeps j lt (at_ ▸ t)
      have x := none p (mem_add.mpr (.inl rfl)) j lt
      rw [at_, is] at market
      simp [inMarket, t0, ← market] at x
    rw [outside k (hp ▸ (notS k out).2) fun l ml e => noHit ⟨l, ml, e⟩]
    exact inv.other k (notS k out).1 fun q mq j lt => none q (mem_add.mpr (.inr mq)) j lt
  · by_cases hit : ∃ l ∈ r.mine, l.market = k
    · obtain ⟨l, ml, rfl⟩ := hit
      exact (marketBytes l ml).2.1.trans (inv.size _ (notS _ out).1)
    · rw [outside k (hp ▸ (notS k out).2) fun l ml e => hit ⟨l, ml, e⟩]
      exact inv.size k (notS k out).1
  · by_cases hit : ∃ l ∈ r.mine, l.market = k
    · obtain ⟨l, ml, rfl⟩ := hit
      exact ((marketBytes l ml).2.2 i off).trans (inv.off _ (notS _ out).1 i off)
    · rw [outside k (hp ▸ (notS k out).2) fun l ml e => hit ⟨l, ml, e⟩]
      exact inv.off k (notS k out).1 i off
  · have money := inv.money k (notS k out).1
    have unpaidSame (q : Pubkey) (m : q ∈ S) (ne : q ≠ p) (i : Nat) :
        unpaid r.after q i = unpaid r.c q i ∧ paidSoFar c r.after q i = paidSoFar c r.c q i := by
      have : unpaid r.after q i = unpaid r.c q i := by unfold unpaid slot; rw [same q m ne]
      exact ⟨this, by unfold paidSoFar; rw [this]⟩
    have inC (i : Nat) (at_ : inMarket c p k i = true) : (slot c p i).active ≠ 0 ∧ (slot c p i).market = k := by
      simpa [inMarket] using at_
    have only := OnlyMoneyMoved.trans money.only (movedNow k out)
    by_cases noHit : ¬∃ j < 8, (slot r.c p j).active ≠ 0 ∧ (slot r.c p j).market = k
    · have hit := noHit
      have market : marketAt r.after k = marketAt r.c k := by
        have : r.after.acctOrEmpty k = r.c.acctOrEmpty k := by
          refine outside k (hp ▸ (notS k out).2) fun l ml e => hit ?_
          rw [mineP] at ml
          obtain ⟨j, lt, at_, t⟩ := mine_slot.mp ml
          exact ⟨j, lt, at_ ▸ t, at_ ▸ e⟩
        unfold marketAt
        rw [this]
      have none (i : Nat) (lt : i < 8) (at_ : inMarket c p k i = true) : ¬(slot r.c p i).active ≠ 0 :=
        fun t => hit ⟨i, lt, t, (keeps i lt t).2.1.trans (inC i at_).2⟩
      have totals : total c k (add S p) (paidSoFar c r.after) = total c k S (paidSoFar c r.c) ∧
          total c k (add S p) (unpaid r.after) = total c k S (unpaid r.c) ∧
          total c k (add S p) (loss c) = total c k S (loss c) ∧
          total c k (add S p) (unpaid c) = total c k S (unpaid c) := by
        by_cases again : p ∈ S
        · have is : add S p = S := ite_eq_left again
          rw [is]
          have each (q : Pubkey) (m : q ∈ S) (i : Nat) (lt : i < 8) (at_ : inMarket c q k i = true) :
              unpaid r.after q i = unpaid r.c q i ∧ paidSoFar c r.after q i = paidSoFar c r.c q i := by
            by_cases ne : q = p
            · subst ne
              have rt := none i lt at_
              have : unpaid r.after q i = unpaid r.c q i := by unfold unpaid; rw [stillSlot i lt rt]
              exact ⟨this, by unfold paidSoFar; rw [this]⟩
            · exact unpaidSame q m ne i
          exact ⟨total_congr fun q m i lt a => (each q m i lt a).2,
            total_congr fun q m i lt a => (each q m i lt a).1, rfl, rfl⟩
        · have is : add S p = p :: S := ite_eq_right again
          have zero (f : Nat → Nat) : over (inMarket c p k) f (List.range 8) = 0 := by
            refine over_none fun i m at_ => ?_
            have lt := List.mem_range.mp m
            exact absurd (by rw [freshSlot again]; exact (inC i at_).1) (none i lt at_)
          have each (q : Pubkey) (m : q ∈ S) (i : Nat) := unpaidSame q m (fun e => again (e ▸ m)) i
          rw [is, total_cons, total_cons, total_cons, total_cons, zero, zero, zero, zero]
          simp only [Nat.zero_add, and_true]
          exact ⟨total_congr fun q m i _ _ => (each q m i).2, total_congr fun q m i _ _ => (each q m i).1⟩
      obtain ⟨a, b, c', d⟩ := totals
      refine ⟨only, ?_, ?_, ?_, ?_⟩
      · rw [market]; exact money.crossMarginBacked
      · rw [market, a, c']; exact money.cash
      · rw [market, b, d]; exact money.owed
      · rw [market]; exact money.lending
    obtain ⟨j, lt, rt, isK⟩ := Classical.not_not.mp noHit
    have t0 := (keeps j lt rt).1
    have k0 : (slot c p j).market = k := ((keeps j lt rt).2.1).symm.trans isK
    have at_ : inMarket c p k j = true := by simp [inMarket, t0, k0]
    have alone (i : Nat) (li : i < 8) (ai : inMarket c p k i = true) : i = j := by
      obtain ⟨ti, mi⟩ := inC i ai
      have a := ((start.2.1 p isP0).2.2.2 _ (mine_slot.mpr ⟨i, li, rfl, ti⟩)).2.1
      have b := ((start.2.1 p isP0).2.2.2 _ (mine_slot.mpr ⟨j, lt, rfl, t0⟩)).2.1
      refine one_each start isP0 li lt ti t0 ?_
      unfold number
      rw [a, b, mi, k0]
    have mem := member j lt rt
    have mm_ := Percolator.Core.Proofs.PortfolioMoney.marketMoney r (.inl rfl) h _ mem
    have noMissing : r.missing (slot r.c p j) = 0 :=
      Nat.eq_zero_of_not_pos (notBroke _ mem)
    have mNow : r.m (slot r.c p j) = marketAt r.c k := by unfold Call.m; rw [isK]
    dsimp only at mm_
    rw [noMissing, mNow, isK] at mm_
    simp only [Nat.zero_min, Nat.sub_zero, Nat.add_zero] at mm_
    obtain ⟨cash, ins, lent, -, owed⟩ := mm_
    have le := paid_le_gain r (slot r.c p j)
    have u := unpaidAfter j lt rt
    have lossIs := (numbers j lt rt).2.2.2.2.1
    have gainIs := (numbers j lt rt).2.2.2.1
    have psf := (leNow j lt t0).2.1
    rw [paidOn j rt] at psf
    have before : (slot r.c p j).posPnl.toNat = unpaid r.c p j := rfl
    have lending := money.lending (k0 ▸ marketOf j lt t0)
    have cashSum := money.cash
    have owedSum := money.owed
    have crossMarginBacked := money.crossMarginBacked
    have z : ∀ x : UInt64, x = 0 ↔ x.toNat = 0 := fun x => by rw [← UInt64.toNat_inj]; rfl
    rw [z, z] at lending
    have lendingNew : MarketOf c pid dex k →
        (marketAt r.after k).realizedPool = 0 ∨ (marketAt r.after k).crossMarginLent = 0 := by
      intro _
      rw [z, z]; omega
    by_cases again : p ∈ S
    · have is : add S p = S := ite_eq_left again
      rw [ite_eq_left again] at psf lossIs gainIs
      have psfTotal : total c k S (paidSoFar c r.after) =
          total c k S (paidSoFar c r.c) + r.paid (slot r.c p j) :=
        total_single lt at_ alone psf inv.nodup again fun q m ne i _ _ => (unpaidSame q m ne i).2
      have uTotal : total c k S (unpaid r.c) = total c k S (unpaid r.after) + r.paid (slot r.c p j) := by
        refine total_single lt at_ alone ?_ inv.nodup again fun q m ne i _ _ => ((unpaidSame q m ne i).1).symm
        omega
      refine ⟨only, ?_, ?_, ?_, lendingNew⟩
      · omega
      · rw [is, psfTotal]; omega
      · rw [is]; omega
    · have is : add S p = p :: S := ite_eq_right again
      rw [ite_eq_right again] at psf lossIs gainIs
      have one (f : Pubkey → Nat → Nat) : over (inMarket c p k) (f p) (List.range 8) = f p j :=
        over_single List.nodup_range (List.mem_range.mpr lt) at_ fun i m => alone i (List.mem_range.mp m)
      have each (q : Pubkey) (m : q ∈ S) (i : Nat) := unpaidSame q m (fun e => again (e ▸ m)) i
      have psfTotal : total c k (p :: S) (paidSoFar c r.after) =
          r.paid (slot r.c p j) + total c k S (paidSoFar c r.c) := by
        rw [total_cons, one, psf, Nat.zero_add]
        congr 1
        exact total_congr fun q m i _ _ => (each q m i).2
      have uTotal : total c k (p :: S) (unpaid r.after) = unpaid r.after p j + total c k S (unpaid r.c) := by
        rw [total_cons, one]
        congr 1
        exact total_congr fun q m i _ _ => (each q m i).1
      have start_ : unpaid c p j = unpaid r.c p j := by unfold unpaid; rw [freshSlot again]
      refine ⟨only, ?_, ?_, ?_, lendingNew⟩
      · omega
      · rw [is, psfTotal, total_cons, one]; omega
      · rw [is, uTotal, total_cons, one]; omega
  · by_cases ne : q = p
    · exact ne ▸ refreshed
    · have m : q ∈ S := (mem_add.mp m).resolve_left ne
      exact refreshed_congr (same q m ne) (inv.port q m)

end Percolator.Proofs.Keepers
