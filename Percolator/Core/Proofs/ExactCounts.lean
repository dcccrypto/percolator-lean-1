import Percolator.Core.Audit.ExactCounts

/-! # An operation that changes no position and no count keeps `ExactCounts` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exact
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Resolve (Covered)

theorem heldIn_filter (c : Chain) (ps : List Pubkey) (k : Pubkey) (f : Rec.Leg → Nat) :
    heldIn c (ps.filter fun p => !(positions c p).isEmpty) k f = heldIn c ps k f := by
  unfold heldIn
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases h : positions c p <;> simp [List.filter_cons, h, ih]

private theorem heldIn_congr {c c' : Chain} {ps : List Pubkey} {k : Pubkey} {f : Rec.Leg → Nat}
    (same : ∀ p ∈ ps, positions c' p = positions c p) : heldIn c' ps k f = heldIn c ps k f := by
  unfold heldIn
  rw [List.map_congr_left fun p m => by rw [same p m]]

private theorem heldIn_zero {c : Chain} {ps : List Pubkey} {k : Pubkey} {f : Rec.Leg → Nat}
    (none : ∀ p ∈ ps, ∀ l ∈ positions c p, l.market ≠ k) : heldIn c ps k f = 0 := by
  unfold heldIn
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have empty : (positions c p).filter (·.market = k) = [] :=
      List.filter_eq_nil_iff.mpr fun l has => by simpa using none p (List.mem_cons_self ..) l has
    simp only [List.map_cons, List.sum_cons, empty, List.map_nil, List.sum_nil, Nat.zero_add]
    exact ih fun q m => none q (List.mem_cons_of_mem _ m)

/-- What one portfolio adds to a sum of a market. -/
def share (c : Chain) (p k : Pubkey) (f : Rec.Leg → Nat) : Nat := (((positions c p).filter (·.market = k)).map f).sum

private theorem heldIn_shares {c c' : Chain} {ps : List Pubkey} {k : Pubkey} {f : Rec.Leg → Nat}
    (same : ∀ p ∈ ps, share c' p k f = share c p k f) : heldIn c' ps k f = heldIn c ps k f :=
  congrArg List.sum (List.map_congr_left same)

/-- The four sums that `Counted` speaks of are the same. -/
def SameShares (c c' : Chain) (p k : Pubkey) : Prop :=
  ∀ f ∈ [units SIDE_LONG, units SIDE_SHORT, fun l => if l.side = SIDE_FLAT then 0 else 1, (·.posPnl.toNat)],
    share c' p k f = share c p k f

/-- **The counts stay.** No portfolio gets a first position, each one with a position adds the same to every market, and
    each market after the call is one of before with the same four numbers, or a new one with nothing in it. -/
theorem of_shares {c c' : Chain} {pid dex : Pubkey} (was : ExactCounts c pid dex) (sane : Sane c pid dex)
    (holders : ∀ p, PortfolioOf c pid dex p → positions c p ≠ [] →
      PortfolioOf c' pid dex p ∧ ∀ k, SameShares c c' p k)
    (noNew : ∀ p, PortfolioOf c' pid dex p → positions c' p ≠ [] → PortfolioOf c pid dex p ∧ positions c p ≠ [])
    (markets : ∀ k, MarketOf c' pid dex k →
      let m := marketAt c k
      let m' := marketAt c' k
      (MarketOf c pid dex k ∧ m'.rawBasisLong = m.rawBasisLong ∧ m'.rawBasisShort = m.rawBasisShort ∧
        m'.activeLegs = m.activeLegs ∧ m'.totalPosPnl = m.totalPosPnl ∧ (m'.status = STATUS_RESOLVED → Covered m')) ∨
      (¬ MarketOf c pid dex k ∧ m'.rawBasisLong = 0 ∧ m'.rawBasisShort = 0 ∧ m'.activeLegs = 0 ∧
        m'.totalPosPnl = 0 ∧ m'.status ≠ STATUS_RESOLVED)) : ExactCounts c' pid dex := by
  obtain ⟨⟨ps, once, are, all, counted⟩, -⟩ := was
  have held : ∀ p ∈ ps.filter (fun p => !(positions c p).isEmpty), p ∈ ps ∧ positions c p ≠ [] := by
    intro p m
    obtain ⟨mem, full⟩ := List.mem_filter.mp m
    exact ⟨mem, by simpa using full⟩
  refine ⟨⟨ps.filter fun p => !(positions c p).isEmpty, once.filter _, fun p m => ?_, fun p is full => ?_,
    fun k is => ?_⟩, fun k is resolved => ?_⟩
  · exact (holders p (are p (held p m).1) (held p m).2).1
  · obtain ⟨before, had⟩ := noNew p is full
    exact List.mem_filter.mpr ⟨all p before had, by simpa using had⟩
  · have same (f : Rec.Leg → Nat)
        (listed : f ∈ [units SIDE_LONG, units SIDE_SHORT, fun l => if l.side = SIDE_FLAT then 0 else 1,
          (·.posPnl.toNat)]) :
        heldIn c' (ps.filter fun p => !(positions c p).isEmpty) k f = heldIn c ps k f :=
      (heldIn_shares fun p m => (holders p (are p (held p m).1) (held p m).2).2 k f listed).trans
        (heldIn_filter c ps k f)
    unfold Counted
    simp only [same (units SIDE_LONG) (by simp), same (units SIDE_SHORT) (by simp),
      same (fun l => if l.side = SIDE_FLAT then 0 else 1) (by simp), same (·.posPnl.toNat) (by simp)]
    rcases markets k is with ⟨old, long, short, count, owed, -⟩ | ⟨new, long, short, count, owed, -⟩
    · simp only [long, short, count, owed]
      exact counted k old
    · have none : ∀ p ∈ ps, ∀ l ∈ positions c p, l.market ≠ k := by
        intro p m l has eq
        exact new (eq ▸ ((sane.2.1 p (are p m)).2.2.2 l has).1)
      simp only [heldIn_zero none, long, short, count, owed]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases markets k is with ⟨-, -, -, -, -, covered⟩ | ⟨-, -, -, -, -, new⟩
    · exact covered resolved
    · exact absurd resolved new

/-- **The common case.** The portfolios with a position are the same and hold the same. -/
theorem of_unchanged {c c' : Chain} {pid dex : Pubkey} (was : ExactCounts c pid dex) (sane : Sane c pid dex)
    (holders : ∀ p, PortfolioOf c pid dex p → positions c p ≠ [] →
      PortfolioOf c' pid dex p ∧ positions c' p = positions c p)
    (noNew : ∀ p, PortfolioOf c' pid dex p → positions c' p ≠ [] →
      PortfolioOf c pid dex p ∧ positions c' p = positions c p)
    (markets : ∀ k, MarketOf c' pid dex k →
      let m := marketAt c k
      let m' := marketAt c' k
      (MarketOf c pid dex k ∧ m'.rawBasisLong = m.rawBasisLong ∧ m'.rawBasisShort = m.rawBasisShort ∧
        m'.activeLegs = m.activeLegs ∧ m'.totalPosPnl = m.totalPosPnl ∧ (m'.status = STATUS_RESOLVED → Covered m')) ∨
      (¬ MarketOf c pid dex k ∧ m'.rawBasisLong = 0 ∧ m'.rawBasisShort = 0 ∧ m'.activeLegs = 0 ∧
        m'.totalPosPnl = 0 ∧ m'.status ≠ STATUS_RESOLVED)) : ExactCounts c' pid dex :=
  of_shares was sane
    (fun p is full => ⟨(holders p is full).1, fun k f _ => by unfold share; rw [(holders p is full).2]⟩)
    (fun p is full => ⟨(noNew p is full).1, (noNew p is full).2 ▸ full⟩) markets

/-- The markets and portfolios of the DEX are the same, with the same data. -/
theorem of_records {c c' : Chain} {pid dex : Pubkey} (was : ExactCounts c pid dex)
    (market : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k)
    (portfolio : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k)
    (data : ∀ k, MarketOf c pid dex k ∨ PortfolioOf c pid dex k →
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : ExactCounts c' pid dex := by
  obtain ⟨⟨ps, once, are, all, counted⟩, covered⟩ := was
  have positionsSame : ∀ p, PortfolioOf c pid dex p → positions c' p = positions c p := fun p is => by
    unfold positions
    rw [data p (.inr is)]
  have marketSame : ∀ k, MarketOf c pid dex k → marketAt c' k = marketAt c k := fun k is => by
    unfold marketAt
    rw [data k (.inl is)]
  refine ⟨⟨ps, once, fun p m => (portfolio p).mpr (are p m), fun p is full => ?_, fun k is => ?_⟩,
    fun k is resolved => ?_⟩
  · have old := (portfolio p).mp is
    exact all p old (positionsSame p old ▸ full)
  · have old := (market k).mp is
    have held (f : Rec.Leg → Nat) : heldIn c' ps k f = heldIn c ps k f := by
      unfold heldIn
      exact congrArg _ (List.map_congr_left fun p m => by rw [positionsSame p (are p m)])
    have before := counted k old
    unfold Counted at before ⊢
    simp only [held, marketSame k old]
    exact before
  · have old := (market k).mp is
    rw [marketSame k old] at resolved ⊢
    exact covered k old resolved

end Percolator.Core.Proofs.Exact
