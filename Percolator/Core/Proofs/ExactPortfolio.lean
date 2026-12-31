import Percolator.Core.Proofs.ExactSteps
import Percolator.Core.Proofs.PortfolioSteps
import Percolator.Core.Proofs.SaneStep

/-! # Ops 10 and 12 keep `ExactCounts` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exact
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Resolve (Covered)
open Percolator.Core.Proofs.SaneStep (own)

/-- **One portfolio changes.** The records of the DEX stay the same ones, and every market's three numbers move by
    what that portfolio holds more or less. It gets no first position. -/
theorem of_moved {c c' : Chain} {pid dex : Pubkey} (was : ExactCounts c pid dex) (p : Pubkey)
    (portfolio : ∀ q, PortfolioOf c' pid dex q ↔ PortfolioOf c pid dex q)
    (market : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k)
    (isP : PortfolioOf c pid dex p)
    (others : ∀ q, PortfolioOf c pid dex q → q ≠ p → positions c' q = positions c q)
    (noNew : positions c' p ≠ [] → positions c p ≠ [])
    (moved : ∀ k, MarketOf c pid dex k →
      let m := marketAt c k
      let m' := marketAt c' k
      own c' p k (units SIDE_LONG) + m.rawBasisLong.toNat =
        own c p k (units SIDE_LONG) + m'.rawBasisLong.toNat ∧
      own c' p k (units SIDE_SHORT) + m.rawBasisShort.toNat =
        own c p k (units SIDE_SHORT) + m'.rawBasisShort.toNat ∧
      own c' p k (fun l => if l.side = SIDE_FLAT then 0 else 1) + m.activeLegs.toNat =
        own c p k (fun l => if l.side = SIDE_FLAT then 0 else 1) + m'.activeLegs.toNat)
    (covered : ∀ k, MarketOf c pid dex k → (marketAt c' k).status = STATUS_RESOLVED → Covered (marketAt c' k)) :
    ExactCounts c' pid dex := by
  obtain ⟨⟨ps, once, are, all, counted⟩, -⟩ := was
  refine ⟨⟨ps.filter fun q => !(positions c q).isEmpty, once.filter _, fun q m => ?_, fun q is full => ?_,
    fun k is => ?_⟩, fun k is resolved => covered k ((market k).mp is) resolved⟩
  · exact (portfolio q).mpr (are q (List.mem_filter.mp m).1)
  · have before := (portfolio q).mp is
    have had : positions c q ≠ [] := by
      by_cases e : q = p
      · exact e ▸ noNew (e ▸ full)
      · exact others q before e ▸ full
    exact List.mem_filter.mpr ⟨all q before had, by simpa using had⟩
  have old := (market k).mp is
  have each (f : Rec.Leg → Nat) (n n' : Nat) (held : heldIn c ps k f = n)
      (eq : share c' p k f + n = share c p k f + n') :
      heldIn c' (ps.filter fun q => !(positions c q).isEmpty) k f = n' := by
    have rest : ∀ q ∈ ps.filter (fun q => !(positions c q).isEmpty), q ≠ p → share c' q k f = share c q k f := by
      intro q m ne
      unfold share
      rw [others q (are q (List.mem_filter.mp m).1) ne]
    rw [← heldIn_filter] at held
    by_cases none : positions c p = []
    · have none' : positions c' p = [] := Decidable.byContradiction fun h => noNew h none
      have zero : share c p k f = 0 := by
        unfold share
        rw [none]
        rfl
      have zero' : share c' p k f = 0 := by
        unfold share
        rw [none']
        rfl
      have same : heldIn c' (ps.filter fun q => !(positions c q).isEmpty) k f =
          heldIn c (ps.filter fun q => !(positions c q).isEmpty) k f :=
        congrArg List.sum (List.map_congr_left fun q m => rest q m fun e => by
          have full := (List.mem_filter.mp m).2
          rw [e, none] at full
          exact absurd full (by decide))
      omega
    · have member : p ∈ ps.filter fun q => !(positions c q).isEmpty :=
        List.mem_filter.mpr ⟨all p isP none, by simpa using none⟩
      have sum := heldIn_moved (c := c) (c' := c') (q := k) (g := f) (once.filter _) member rest
      omega
  obtain ⟨long, short, count⟩ := counted k old
  obtain ⟨movedLong, movedShort, movedCount⟩ := moved k old
  change share _ _ _ _ + _ = share _ _ _ _ + _ at movedLong movedShort movedCount
  exact ⟨each _ _ _ long movedLong, each _ _ _ short movedShort, each _ _ _ count movedCount⟩

open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.PortfolioSane
open Percolator.Core.Proofs.PortfolioThen Percolator.Core.Proofs.PortfolioMoney Percolator.Core.Proofs.PortfolioAfter
open Percolator.Core.Proofs.PortfolioAgain

/-- What one market of the DEX counts changes by what my portfolio holds there more or less. -/
private theorem portfolio_moves {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose)
    (h : r.Happened) (k : Pubkey) (isM : MarketOf r.c r.pid r.dex.key k) :
    let m := marketAt r.c k
    let m' := marketAt r.after k
    own r.after r.portfolio.key k (units SIDE_LONG) + m.rawBasisLong.toNat =
      own r.c r.portfolio.key k (units SIDE_LONG) + m'.rawBasisLong.toNat ∧
    own r.after r.portfolio.key k (units SIDE_SHORT) + m.rawBasisShort.toNat =
      own r.c r.portfolio.key k (units SIDE_SHORT) + m'.rawBasisShort.toNat ∧
    own r.after r.portfolio.key k (fun l => if l.side = SIDE_FLAT then 0 else 1) + m.activeLegs.toNat =
      own r.c r.portfolio.key k (fun l => if l.side = SIDE_FLAT then 0 else 1) + m'.activeLegs.toNat := by
  have isP := is_portfolio which h
  obtain ⟨L, A, t⟩ := table which h
  dsimp only
  by_cases mineIs : ∃ l ∈ r.mine, l.market = k
  · obtain ⟨l, m, rfl⟩ := mineIs
    have sides := ((h.2.2.1 _ isP).2.2.2 l m).2.2.2.1
    simp only [own_before which h m]
    by_cases goes : r.Goes l
    · simp only [own_gone which h t m (.inl goes)]
      have isC : r.isClose := goes.elim (·.1) (·.1)
      obtain ⟨-, legs, -, -, -, long, short, -⟩ := othersInTheMarket r isC h l m goes
      change _ + 1 = (marketAt r.c l.market).activeLegs.toNat at legs
      change _ = (marketAt r.c l.market).rawBasisLong.toNat - _ at long
      change _ = (marketAt r.c l.market).rawBasisShort.toNat - _ at short
      have open_ := goes_open goes
      have differ : SIDE_SHORT ≠ SIDE_LONG := by decide
      have held (s : UInt8) (bound : Nat) (le : heldIn r.c [r.portfolio.key] l.market (units s) ≤ bound) :
          units s l ≤ bound := by
        have one : own r.c r.portfolio.key l.market (units s) = units s l := own_before which h m _
        have sum : heldIn r.c [r.portfolio.key] l.market (units s) = own r.c r.portfolio.key l.market (units s) := by
          rw [SaneStep.heldIn_eq]
          exact Nat.add_zero _
        rwa [sum, one] at le
      have each := h.2.1 [r.portfolio.key] (by simp) (fun p mp => List.mem_singleton.mp mp ▸ isP) l.market isM
      have leLong := held SIDE_LONG _ each.1
      have leShort := held SIDE_SHORT _ each.2.1
      unfold units at leLong leShort ⊢
      rw [ite_eq_right open_]
      rcases sides with s | s | s
      · exact absurd s open_
      · simp only [s, ↓reduceIte] at long short leLong ⊢
        simp only [differ.symm, ↓reduceIte]
        omega
      · simp only [s, differ, ↓reduceIte] at long short leShort ⊢
        omega
    · have moved := onlyMoneyMoves which h m goes
      have a : (marketAt r.after l.market).rawBasisLong = (marketAt r.c l.market).rawBasisLong := by
        rw [moved]; rfl
      have b : (marketAt r.after l.market).rawBasisShort = (marketAt r.c l.market).rawBasisShort := by
        rw [moved]; rfl
      have c : (marketAt r.after l.market).activeLegs = (marketAt r.c l.market).activeLegs := by
        rw [moved]; rfl
      rw [a, b, c]
      by_cases done : r.Done l
      · simp only [own_gone which h t m (.inr done)]
        have flat := done.1
        have differ : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT := by decide
        simp [units, flat, differ.1, differ.2]
      · obtain ⟨l', m', n⟩ := t.forth m goes done
        simp only [own_stays which h t m m' n]
        obtain ⟨-, -, side, raw⟩ := n.id
        unfold units
        rw [← side, ← raw]
        exact ⟨rfl, rfl, rfl⟩
  · have no : ∀ l ∈ r.mine, l.market ≠ k := fun l m e => mineIs ⟨l, m, e⟩
    have same : marketAt r.after k = marketAt r.c k := by
      rcases kinds which h k with rfl | some | same
      · exact absurd (isM.2.1.symm.trans isP.2.1) (by decide)
      · exact absurd some mineIs
      · unfold marketAt
        rw [same]
    have before (g : Rec.Leg → Nat) : own r.c r.portfolio.key k g = 0 := by
      have none : (positions r.c r.portfolio.key).filter (·.market = k) = [] :=
        List.filter_eq_nil_iff.mpr fun x mx => by simpa using no x mx
      unfold own
      rw [none]
      rfl
    simp only [own_none t no, before, same, and_self]

/-- A resolved market still covers its gains. -/
private theorem portfolio_covered {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose)
    (h : r.Happened) (k : Pubkey) (isM : MarketOf r.c r.pid r.dex.key k)
    (old : (marketAt r.c k).status = STATUS_RESOLVED → Covered (marketAt r.c k))
    (resolved : (marketAt r.after k).status = STATUS_RESOLVED) : Covered (marketAt r.after k) := by
  have isP := is_portfolio which h
  by_cases mineIs : ∃ l ∈ r.mine, l.market = k
  · obtain ⟨l, m, rfl⟩ := mineIs
    have sides := only_sides which h m
    have num : (marketAt r.after l.market).resolvedNum = (marketAt r.c l.market).resolvedNum := by
      rw [sides]; rfl
    have den : (marketAt r.after l.market).resolvedDen = (marketAt r.c l.market).resolvedDen := by
      rw [sides]; rfl
    have status : (marketAt r.c l.market).status = STATUS_RESOLVED ∧ ¬ r.Goes l := by
      have differ : STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
      by_cases goes : r.Goes l
      · have isC : r.isClose := goes.elim (·.1) (·.1)
        have open_ : (marketAt r.c l.market).status ≠ STATUS_RESOLVED :=
          ((h.2.2.1 _ isP).2.2.2 l m).2.2.2.2.2.1 (goes_open goes)
        rcases (othersInTheMarket r isC h l m goes).2.2.1 with same | down
        · exact absurd (same.symm.trans resolved) open_
        · exact absurd (down.symm.trans resolved) differ
      · rw [onlyMoneyMoves which h m goes] at resolved
        exact ⟨resolved, goes⟩
    obtain ⟨was_, fine⟩ := status
    have flat : l.side = SIDE_FLAT := Decidable.byContradiction fun not =>
      ((h.2.2.1 _ isP).2.2.2 l m).2.2.2.2.2.1 not was_
    have nothing : r.result l = 0 := ite_eq_left flat
    have closed_ : STATUS_RESOLVED ≠ STATUS_ACTIVE := by decide
    have unpaid : r.paid l = 0 := by
      unfold Call.paid Positions.payable Call.m
      exact ite_eq_left fun p => closed_ (was_.symm.trans p)
    have gain : r.gain l = l.posPnl.toNat := by
      unfold Call.gain
      rw [nothing]
      omega
    have loss : r.loss l = 0 := by
      unfold Call.loss
      rw [nothing]
      omega
    have none : r.missing l = 0 := by
      have whole : ¬ r.Broke l := fun broke =>
        fine (.inl ⟨which.resolve_left fun isR => brokeIsRefused r isR h l m broke, broke⟩)
      unfold Call.Broke at whole
      omega
    have money := marketMoney r which h l m
    unfold MarketMoney at money
    obtain ⟨pool, -, -, -, -, owed⟩ := money
    change _ = _ - _ at pool
    change _ + l.posPnl.toNat = (marketAt r.c l.market).totalPosPnl.toNat + _ at owed
    rw [unpaid, loss, none] at pool
    rw [unpaid, gain] at owed
    simp only [Nat.zero_min, Nat.sub_zero, Nat.add_zero] at pool owed
    have owed' : (marketAt r.after l.market).totalPosPnl.toNat = (marketAt r.c l.market).totalPosPnl.toNat := by
      omega
    unfold Covered at old ⊢
    change (marketAt r.after l.market).realizedPool.toNat = (marketAt r.c l.market).realizedPool.toNat at pool
    rw [owed', pool, num, den]
    exact old was_
  · have same : marketAt r.after k = marketAt r.c k := by
      rcases kinds which h k with rfl | some | same
      · exact absurd (isM.2.1.symm.trans isP.2.1) (by decide)
      · exact absurd some mineIs
      · unfold marketAt
        rw [same]
    rw [same] at resolved ⊢
    exact old resolved

/-- A successful refresh or Op 12 keeps the counts of its DEX exact. -/
theorem portfolio_keeps {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (was : ExactCounts r.c r.pid r.dex.key) : ExactCounts r.after r.pid r.dex.key := by
  obtain ⟨L, A, t⟩ := table which h
  refine of_moved was r.portfolio.key (portfolio_iff which h) (market_iff which h) (is_portfolio which h)
    (fun q isQ ne => by unfold positions; rw [other_portfolio which h isQ ne]) (fun full => ?_)
    (portfolio_moves r which h) fun k isM => portfolio_covered r which h k isM (was.2 k isM)
  obtain ⟨l', member⟩ := List.exists_mem_of_ne_nil _ full
  obtain ⟨l, m, -⟩ := t.back member
  exact List.ne_nil_of_mem m

end Percolator.Core.Proofs.Exact
