import Percolator.Core.Proofs.ExactCounts
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.ClearPositionSane

/-! # Ops 4, 5, 13, 14, 16, 17, 19, 22 and 26 keep `ExactCounts` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exact
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Resolve (Covered ResolveCall ClaimCall settled)

/-- What one account may do without changing a count. -/
structure Keeps (c c' : Chain) (pid dex k : Pubkey) : Prop where
  holder : PortfolioOf c pid dex k → positions c k ≠ [] →
    PortfolioOf c' pid dex k ∧ ∀ q, SameShares c c' k q
  noNew : PortfolioOf c' pid dex k → positions c' k ≠ [] → PortfolioOf c pid dex k ∧ positions c k ≠ []
  market : MarketOf c' pid dex k →
    let m := marketAt c k
    let m' := marketAt c' k
    (MarketOf c pid dex k ∧ m'.rawBasisLong = m.rawBasisLong ∧ m'.rawBasisShort = m.rawBasisShort ∧
      m'.activeLegs = m.activeLegs ∧ m'.totalPosPnl = m.totalPosPnl ∧ (m'.status = STATUS_RESOLVED → Covered m')) ∨
    (¬ MarketOf c pid dex k ∧ m'.rawBasisLong = 0 ∧ m'.rawBasisShort = 0 ∧ m'.activeLegs = 0 ∧
      m'.totalPosPnl = 0 ∧ m'.status ≠ STATUS_RESOLVED)

/-- Only the accounts in `keys` change, and none of them changes a count. -/
theorem of_accounts {c c' : Chain} {pid dex : Pubkey} (was : ExactCounts c pid dex) (sane : Sane c pid dex)
    (keys : List Pubkey) (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k)
    (each : ∀ k ∈ keys, Keeps c c' pid dex k) : ExactCounts c' pid dex := by
  have all : ∀ k, Keeps c c' pid dex k := by
    intro k
    by_cases mine : k ∈ keys
    · exact each k mine
    have eq := rest k mine
    have pfl : PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k := by
      unfold PortfolioOf portfolioAt
      rw [eq]
    have pos : positions c' k = positions c k := by
      unfold positions
      rw [eq]
    have market : marketAt c' k = marketAt c k := by
      unfold marketAt
      rw [eq]
    refine ⟨fun is _ => ⟨pfl.mpr is, fun q f _ => by unfold share; rw [pos]⟩,
      fun is full => ⟨pfl.mp is, pos ▸ full⟩, fun is => .inl ?_⟩
    have old : MarketOf c pid dex k := by
      unfold MarketOf at is ⊢
      rwa [eq, market] at is
    exact ⟨old, by rw [market], by rw [market], by rw [market], by rw [market], fun r => market ▸ was.2 k old (market ▸ r)⟩
  exact of_shares was sane (fun p => (all p).holder) (fun p => (all p).noNew) (fun k => (all k).market)

/-- Neither record afterwards, and no portfolio with a position before. -/
theorem Keeps.gone {c c' : Chain} {pid dex k : Pubkey}
    (before : PortfolioOf c pid dex k → positions c k = [])
    (market : (c'.acctOrEmpty k).data.size ≠ Rec.Market.size.toNat)
    (pfl : (c'.acctOrEmpty k).data.size ≠ Rec.Portfolio.accountSize.toNat) : Keeps c c' pid dex k :=
  ⟨fun is full => absurd (before is) full, fun is _ => absurd is.2.1 pfl, fun is => absurd is.2.1 market⟩

/-- Only lamports moved. -/
theorem Keeps.lamports {c c' : Chain} {pid dex k : Pubkey} (was : ExactCounts c pid dex) {n : UInt64}
    (eq : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := n }) : Keeps c c' pid dex k := by
  have data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by rw [eq]
  have owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := by rw [eq]
  have pfl : PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k := by
    unfold PortfolioOf portfolioAt
    rw [data, owner]
  have pos : positions c' k = positions c k := by
    unfold positions
    rw [data]
  have market : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [data]
  refine ⟨fun is _ => ⟨pfl.mpr is, fun q f _ => by unfold share; rw [pos]⟩,
    fun is full => ⟨pfl.mp is, pos ▸ full⟩, fun is => .inl ?_⟩
  have old : MarketOf c pid dex k := by
    unfold MarketOf at is ⊢
    rwa [data, owner, market] at is
  exact ⟨old, by rw [market], by rw [market], by rw [market], by rw [market], fun r => market ▸ was.2 k old (market ▸ r)⟩

/-- A market before and after, with the same DEX and counts. -/
theorem Keeps.sameCounts {c c' : Chain} {pid dex k : Pubkey}
    (owner : (c.acctOrEmpty k).owner = pid) (size : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (c.acctOrEmpty k).data 0 = Rec.Market.marker)
    (size' : (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (dex' : (marketAt c' k).dex = (marketAt c k).dex)
    (long : (marketAt c' k).rawBasisLong = (marketAt c k).rawBasisLong)
    (short : (marketAt c' k).rawBasisShort = (marketAt c k).rawBasisShort)
    (count : (marketAt c' k).activeLegs = (marketAt c k).activeLegs)
    (owed : (marketAt c' k).totalPosPnl = (marketAt c k).totalPosPnl)
    (covered : MarketOf c pid dex k → (marketAt c' k).status = STATUS_RESOLVED → Covered (marketAt c' k)) :
    Keeps c c' pid dex k := by
  have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
  refine ⟨fun is => absurd (size.symm.trans is.2.1) apart, fun is => absurd (size'.symm.trans is.2.1) apart,
    fun is => .inl ?_⟩
  have old : MarketOf c pid dex k := ⟨owner, size, marker, dex' ▸ is.2.2.2⟩
  exact ⟨old, long, short, count, owed, covered old⟩

/-- A portfolio before and after, with the same DEX and positions. -/
theorem Keeps.samePositions {c c' : Chain} {pid dex k : Pubkey}
    (owner : (c.acctOrEmpty k).owner = pid) (size : (c.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat)
    (marker : byteArrayReadU32 (c.acctOrEmpty k).data 0 = Rec.Portfolio.marker)
    (owner' : (c'.acctOrEmpty k).owner = pid)
    (size' : (c'.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat)
    (marker' : byteArrayReadU32 (c'.acctOrEmpty k).data 0 = Rec.Portfolio.marker)
    (dex' : (portfolioAt c' k).dex = (portfolioAt c k).dex) (same : ∀ q, SameShares c c' k q)
    (full : positions c' k ≠ [] → positions c k ≠ []) : Keeps c c' pid dex k := by
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  refine ⟨fun is _ => ⟨⟨owner', size', marker', dex'.trans is.2.2.2⟩, same⟩,
    fun is has => ⟨⟨owner, size, marker, dex' ▸ is.2.2.2⟩, full has⟩,
    fun is => absurd (size'.symm.trans is.2.1) apart⟩

open Percolator.Core.Audit.Cranks in
theorem price_keeps (d : Price) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have old := (price_checks d ok).2.2.2.2.2.1
  obtain ⟨_, -, now, -, is, only⟩ := price_written d ok
  have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
  have before : marketAt d.c d.mkt.key = d.mkt.before := rfl
  refine of_accounts was sane [d.mkt.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  refine .sameCounts old.2.1 old.2.2.1 old.2.2.2 is.2.2.1 ?_ ?_ ?_ ?_ ?_ fun isM resolved => ?_
  all_goals rw [eq, now]
  all_goals try rfl
  rw [eq, now] at resolved
  exact was.2 _ isM resolved

open Percolator.Core.Audit.Cranks in
theorem windDown_keeps (d : WindDown) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have old := ((windDown_works d).mp ok).2.2.2.1
  obtain ⟨now, -, is, only⟩ := windDown_effect d ok
  have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
  refine of_accounts was sane [d.mkt.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  refine .sameCounts old.2.1 old.2.2.1 old.2.2.2 is.2.2.1 ?_ ?_ ?_ ?_ ?_ fun _ resolved => ?_
  all_goals rw [eq, now] at *
  all_goals try rfl
  exact absurd resolved (by change STATUS_WINDDOWN ≠ STATUS_RESOLVED; decide)

open Percolator.Core.Audit.Cranks in
theorem newPfl_keeps (d : NewPfl) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, unused⟩ := (init_works d).mp ok
  obtain ⟨-, empty, record, -, only⟩ := init_effect d ok
  refine of_accounts was sane [d.pfl.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  have none : positions d.after d.pfl.key = [] := by
    unfold positions
    refine List.filter_eq_nil_iff.mpr fun l has => ?_
    obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
    have zero : positionIn (d.after.acctOrEmpty d.pfl.key).data j = noPosition :=
      empty j (List.mem_range.mp within)
    rw [zero]
    decide
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  refine ⟨fun is => absurd (is.2.2.1.symm.trans unused) (by decide), fun _ full => absurd none full,
    fun is => absurd (record.2.2.1.symm.trans is.2.1) apart⟩

open Percolator.Core.Audit.OwnerOps in
theorem matcher_keeps (d : Matcher) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have old := (matcher_onlyIf d ok).2.2.2.2.2.1
  obtain ⟨now, places, -, is, only⟩ := matcher_effect d ok
  refine of_accounts was sane [d.pfl.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  have each : ∀ j < 8, positionIn (d.after.acctOrEmpty d.pfl.key).data j =
      positionIn (d.c.acctOrEmpty d.pfl.key).data j := fun j within => places j within
  have same : positions d.after d.pfl.key = positions d.c d.pfl.key := by
    unfold positions
    exact congrArg _ (List.map_congr_left fun j within => each j (List.mem_range.mp within))
  have shares : ∀ q, SameShares d.c d.after d.pfl.key q := fun q f _ => by
    unfold share
    rw [same]
  have full : positions d.after d.pfl.key ≠ [] → positions d.c d.pfl.key ≠ [] := fun has => same ▸ has
  have dex' : (portfolioAt d.after d.pfl.key).dex = (portfolioAt d.c d.pfl.key).dex := by
    change d.pfl.after.dex = d.pfl.before.dex
    rw [now]
  exact .samePositions old.2.1 old.2.2.1 old.2.2.2 is.2.1 is.2.2.1 is.2.2.2 dex' shares full

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_keeps (d : ClosePfl) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, free, -⟩ := portfolio_onlyIf d ok
  obtain ⟨closed, paid, -, only⟩ := portfolio_closed d ok
  refine of_accounts was sane [d.pfl.key, d.owner.key] (fun k out => d.after_of_onlyChanges ok only out)
    fun k m => ?_
  rcases List.mem_cons.mp m with rfl | m
  · have size := (gone d ok _ closed.2.1 closed.2.2).1
    refine .gone (fun _ => ?_) (fun h => absurd (size.symm.trans h) (by decide))
      (fun h => absurd (size.symm.trans h) (by decide))
    unfold positions
    refine List.filter_eq_nil_iff.mpr fun l has => ?_
    obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
    have zero : (positionIn (d.c.acctOrEmpty d.pfl.key).data j).active = 0 := free j (List.mem_range.mp within)
    simpa using zero
  obtain rfl := List.mem_singleton.mp m
  exact .lamports was paid

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_keeps (d : CloseMkt) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have old := (market_onlyIf d ok).2.2.2.2.2.1
  obtain ⟨closed, paid, -, only⟩ := market_closed d ok
  refine of_accounts was sane [d.mkt.key, d.dest.key] (fun k out => d.after_of_onlyChanges ok only out)
    fun k m => ?_
  rcases List.mem_cons.mp m with rfl | m
  · have size := (gone d ok _ closed.2.1 closed.2.2).1
    refine .gone (fun is => ?_) (fun h => absurd (size.symm.trans h) (by decide))
      (fun h => absurd (size.symm.trans h) (by decide))
    have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
    exact absurd (old.2.2.1.symm.trans is.2.1) apart
  obtain rfl := List.mem_singleton.mp m
  exact .lamports was paid

open Percolator.Core.Audit.Resolve in
theorem resolve_keeps (d : ResolveCall) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have allowed := resolve_onlyIf d ok
  have old := allowed.2.2.2.1
  obtain ⟨now, -, is, only⟩ := resolve_effect d ok
  have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
  refine of_accounts was sane [d.mkt.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  have moved : d.mkt.after.dex = d.mkt.before.dex ∧ d.mkt.after.rawBasisLong = d.mkt.before.rawBasisLong ∧
      d.mkt.after.rawBasisShort = d.mkt.before.rawBasisShort ∧
      d.mkt.after.activeLegs = d.mkt.before.activeLegs ∧ d.mkt.after.totalPosPnl = d.mkt.before.totalPosPnl := by
    rw [now]
    unfold settled handOn ResolveCall.resolved
    split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact .sameCounts old.2.1 old.2.2.1 old.2.2.2 is.2.2.1 moved.1 moved.2.1 moved.2.2.1 moved.2.2.2.1 moved.2.2.2.2
    fun _ _ => resolve_covers d ok

/-- A position that is flat and empty, or an empty place, adds nothing. -/
private theorem adds_nothing {f : Rec.Leg → Nat}
    (listed : f ∈ [units SIDE_LONG, units SIDE_SHORT, fun l => if l.side = SIDE_FLAT then 0 else 1])
    {l : Rec.Leg} (flat : l.side = SIDE_FLAT) : f l = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  have long : SIDE_FLAT ≠ SIDE_LONG := by decide
  have short : SIDE_FLAT ≠ SIDE_SHORT := by decide
  rcases listed with rfl | rfl | rfl <;> simp [units, flat, long, short]

/-- A share, place by place. -/
theorem share_places (c : Chain) (p k : Pubkey) (f : Rec.Leg → Nat) : share c p k f =
    ((List.range 8).map fun j =>
      let l := positionIn (c.acctOrEmpty p).data j
      if l.active ≠ 0 ∧ l.market = k then f l else 0).sum := by
  unfold share positions
  induction List.range 8 with
  | nil => rfl
  | cons j js ih =>
    by_cases used : (positionIn (c.acctOrEmpty p).data j).active ≠ 0 <;>
      by_cases here : (positionIn (c.acctOrEmpty p).data j).market = k <;>
      simp_all

/-- One portfolio of the list changes what it holds. -/
theorem heldIn_moved {c c' : Chain} {p q : Pubkey} {g : Rec.Leg → Nat} :
    ∀ {ps : List Pubkey}, ps.Nodup → p ∈ ps → (∀ x ∈ ps, x ≠ p → share c' x q g = share c x q g) →
      heldIn c' ps q g + share c p q g = heldIn c ps q g + share c' p q g := by
  intro ps
  induction ps with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | cons x xs ih =>
    intro once member others
    have cons (d : Chain) : heldIn d (x :: xs) q g = share d x q g + heldIn d xs q g := rfl
    rw [cons, cons]
    obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
    by_cases e : x = p
    · subst e
      have rest : heldIn c' xs q g = heldIn c xs q g := congrArg List.sum (List.map_congr_left fun y m =>
        others y (List.mem_cons_of_mem _ m) fun h => fresh (h ▸ m))
      omega
    · have here := others x (List.mem_cons_self ..) e
      have rest := ih once ((List.mem_cons.mp member).resolve_left (Ne.symm e))
        fun y m => others y (List.mem_cons_of_mem _ m)
      omega

/-- **One portfolio changes.** The records of the DEX stay the same ones, and every market's four numbers move by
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
      share c' p k (units SIDE_LONG) + m.rawBasisLong.toNat =
        share c p k (units SIDE_LONG) + m'.rawBasisLong.toNat ∧
      share c' p k (units SIDE_SHORT) + m.rawBasisShort.toNat =
        share c p k (units SIDE_SHORT) + m'.rawBasisShort.toNat ∧
      share c' p k (fun l => if l.side = SIDE_FLAT then 0 else 1) + m.activeLegs.toNat =
        share c p k (fun l => if l.side = SIDE_FLAT then 0 else 1) + m'.activeLegs.toNat ∧
      share c' p k (·.posPnl.toNat) + m.totalPosPnl.toNat = share c p k (·.posPnl.toNat) + m'.totalPosPnl.toNat)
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
  obtain ⟨long, short, count, owed⟩ := counted k old
  obtain ⟨movedLong, movedShort, movedCount, movedOwed⟩ := moved k old
  exact ⟨each _ _ _ long movedLong, each _ _ _ short movedShort, each _ _ _ count movedCount,
    each _ _ _ owed movedOwed⟩

open Percolator.Core.Audit.Resolve in
/-- A claim takes one gain out of a portfolio and out of what the market owes. -/
theorem claim_keeps (d : ClaimCall) (ok : d.ok) (dex : Pubkey)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have allowed := claim_onlyIf d ok
  obtain ⟨-, -, -, -, -, oldM, oldP, home, resolved, within, used, here, flat, -, -, -, le, -⟩ := allowed
  obtain ⟨pflNow, mktNow, taken, others, -, -, mktRec, pflRec, only⟩ := claim_effect d ok
  have rest : ∀ k ∉ [d.mkt.key, d.pfl.key], d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k out =>
    d.after_of_onlyChanges ok only out
  have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
  have moved : d.mkt.after.dex = d.mkt.before.dex ∧ d.mkt.after.rawBasisLong = d.mkt.before.rawBasisLong ∧
      d.mkt.after.rawBasisShort = d.mkt.before.rawBasisShort ∧ d.mkt.after.activeLegs = d.mkt.before.activeLegs ∧
      d.mkt.after.totalPosPnl = d.mkt.before.totalPosPnl - d.leg.posPnl := by
    rw [mktNow]
    unfold settled handOn ClaimCall.paid
    split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have pflDex : d.pfl.after.dex = d.pfl.before.dex := by rw [pflNow]
  have isM : ∀ k, MarketOf d.after d.pid dex k ↔ MarketOf d.c d.pid dex k := fun k => by
    by_cases mine : k ∈ [d.mkt.key, d.pfl.key]
    · rcases List.mem_cons.mp mine with rfl | mine
      · exact ⟨fun h => ⟨oldM.2.1, oldM.2.2.1, oldM.2.2.2, moved.1.symm.trans h.2.2.2⟩,
          fun h => ⟨mktRec.2.1, mktRec.2.2.1, mktRec.2.2.2, moved.1.trans h.2.2.2⟩⟩
      obtain rfl := List.mem_singleton.mp mine
      exact ⟨fun h => absurd (h.2.1.symm.trans pflRec.2.2.1) apart, fun h => absurd (h.2.1.symm.trans oldP.2.2.1) apart⟩
    unfold MarketOf marketAt
    rw [rest k mine]
  have isP : ∀ k, PortfolioOf d.after d.pid dex k ↔ PortfolioOf d.c d.pid dex k := fun k => by
    by_cases mine : k ∈ [d.mkt.key, d.pfl.key]
    · rcases List.mem_cons.mp mine with rfl | mine
      · exact ⟨fun h => absurd (mktRec.2.2.1.symm.trans h.2.1) apart, fun h => absurd (oldM.2.2.1.symm.trans h.2.1) apart⟩
      obtain rfl := List.mem_singleton.mp mine
      exact ⟨fun h => ⟨oldP.2.1, oldP.2.2.1, oldP.2.2.2, pflDex.symm.trans h.2.2.2⟩,
        fun h => ⟨pflRec.2.1, pflRec.2.2.1, pflRec.2.2.2, pflDex.trans h.2.2.2⟩⟩
    unfold PortfolioOf portfolioAt
    rw [rest k mine]
  by_cases mine : d.mkt.before.dex = dex
  rotate_left
  · -- another DEX: none of its records is in the call
    have out : ∀ k, MarketOf d.c d.pid dex k ∨ PortfolioOf d.c d.pid dex k → k ∉ [d.mkt.key, d.pfl.key] := by
      intro k is inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact is.elim (fun h => mine h.2.2.2) fun h => apart (oldM.2.2.1.symm.trans h.2.1)
      obtain rfl := List.mem_singleton.mp inside
      exact is.elim (fun h => apart (h.2.1.symm.trans oldP.2.2.1)) fun h => mine (home.symm.trans h.2.2.2)
    exact of_records was isM isP fun k is => congrArg (·.data) (rest k (out k is))
  have marketIs : MarketOf d.c d.pid dex d.mkt.key := ⟨oldM.2.1, oldM.2.2.1, oldM.2.2.2, mine⟩
  have inside : d.leg ∈ positions d.c d.pfl.key :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d.index, List.mem_range.mpr within, rfl⟩, by simpa using used⟩
  refine of_moved was d.pfl.key isP isM ⟨oldP.2.1, oldP.2.2.1, oldP.2.2.2, home.trans mine⟩ (fun q isQ ne => ?_)
    (fun _ => List.ne_nil_of_mem inside) (fun k isK => ?_) fun k isK now => ?_
  · unfold positions
    rw [rest q (by simpa [ne] using fun e : q = d.mkt.key => apart (oldM.2.2.1.symm.trans (e ▸ isQ).2.1))]
  · have change_ (f : Rec.Leg → Nat) : share d.after d.pfl.key k f + (if d.mkt.key = k then f d.leg else 0) =
        share d.c d.pfl.key k f := by
      rw [share_places, share_places]
      have sums := ClearPosition.sum_change_lt (i := d.index) (n := 8)
        (a := fun j => let l := positionIn (d.c.acctOrEmpty d.pfl.key).data j
          if l.active ≠ 0 ∧ l.market = k then f l else 0)
        (b := fun j => let l := positionIn (d.after.acctOrEmpty d.pfl.key).data j
          if l.active ≠ 0 ∧ l.market = k then f l else 0) within fun j less ne => by
            have same : positionIn (d.after.acctOrEmpty d.pfl.key).data j =
              positionIn (d.c.acctOrEmpty d.pfl.key).data j := others j less ne
            simp only [same]
      have now : positionIn (d.after.acctOrEmpty d.pfl.key).data d.index = noPosition := taken
      have before : positionIn (d.c.acctOrEmpty d.pfl.key).data d.index = d.leg := rfl
      have zero : noPosition.active = 0 := by decide
      simp only [now, before, zero, ne_eq, not_true_eq_false, false_and, ↓reduceIte, used, here, not_false_eq_true,
        true_and] at sums ⊢
      omega
    have long := change_ (units SIDE_LONG)
    have short := change_ (units SIDE_SHORT)
    have count := change_ fun l => if l.side = SIDE_FLAT then 0 else 1
    have owed := change_ (·.posPnl.toNat)
    simp only [adds_nothing (f := units SIDE_LONG) (by simp) flat, ite_self] at long
    simp only [adds_nothing (f := units SIDE_SHORT) (by simp) flat, ite_self] at short
    simp only [flat, ↓reduceIte, ite_self] at count
    by_cases e : d.mkt.key = k
    · subst e
      rw [ite_eq_left rfl] at owed
      have less : d.mkt.after.totalPosPnl.toNat = d.mkt.before.totalPosPnl.toNat - d.leg.posPnl.toNat := by
        rw [moved.2.2.2.2, UInt64.toNat_sub_of_le _ _ le]
      have le := UInt64.le_iff_toNat_le.mp le
      change _ + d.mkt.before.rawBasisLong.toNat = _ + d.mkt.after.rawBasisLong.toNat ∧
        _ + d.mkt.before.rawBasisShort.toNat = _ + d.mkt.after.rawBasisShort.toNat ∧
        _ + d.mkt.before.activeLegs.toNat = _ + d.mkt.after.activeLegs.toNat ∧
        _ + d.mkt.before.totalPosPnl.toNat = _ + d.mkt.after.totalPosPnl.toNat
      rw [moved.2.1, moved.2.2.1, moved.2.2.2.1, less]
      omega
    · rw [ite_eq_right e] at owed
      have same : marketAt d.after k = marketAt d.c k := by
        unfold marketAt
        rw [rest k (by simpa [Ne.symm e] using fun x : k = d.pfl.key => apart ((x ▸ isK).2.1.symm.trans oldP.2.2.1))]
      rw [same]
      omega
  · by_cases e : k = d.mkt.key
    · subst e
      exact claim_keepsCovered d ok (was.2 _ marketIs resolved)
    have same : marketAt d.after k = marketAt d.c k := by
      unfold marketAt
      rw [rest k (by simpa [e] using fun x : k = d.pfl.key => apart ((x ▸ isK).2.1.symm.trans oldP.2.2.1))]
    rw [same] at now ⊢
    exact was.2 k isK now

open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.ClearPosition in
theorem clear_keeps (r : Call) (h : r.Happened) (was : ExactCounts r.c r.pid r.dex) :
    ExactCounts r.after r.pid r.dex := by
  obtain ⟨i, l, n', f⟩ := facts r h
  obtain ⟨⟨ps, once, are, all, counted⟩, covered⟩ := was
  have member := f.member
  have mine : positions r.c r.pfl.key ≠ [] := List.ne_nil_of_mem member
  have held : ∀ p ∈ ps.filter (fun p => !(positions r.c p).isEmpty), p ∈ ps ∧ positions r.c p ≠ [] := by
    intro p m
    obtain ⟨mem, full⟩ := List.mem_filter.mp m
    exact ⟨mem, by simpa using full⟩
  have listed : r.pfl.key ∈ ps.filter fun p => !(positions r.c p).isEmpty :=
    List.mem_filter.mpr ⟨all _ f.ours mine, by simpa using mine⟩
  have rest : ∀ p, PortfolioOf r.c r.pid r.dex p → p ≠ r.pfl.key → positions r.after p = positions r.c p :=
    fun p is ne => by
      unfold positions
      rw [other_portfolio f is ne]
  have others : ∀ q, ∀ g : Rec.Leg → Nat, ∀ p ∈ ps.filter (fun p => !(positions r.c p).isEmpty), p ≠ r.pfl.key →
      share r.after p q g = share r.c p q g := fun q g p m ne => by
    unfold share
    rw [rest p (are p (held p m).1) ne]
  have sum (q : Pubkey) (g : Rec.Leg → Nat) := heldIn_moved (c := r.c) (c' := r.after) (q := q) (g := g)
    (once.filter _) listed (others q g)
  simp only [heldIn_filter] at sum
  have side : ∀ q, MarketOf r.c r.pid r.dex q → q ≠ r.mkt.key → r.after.acctOrEmpty q = r.c.acctOrEmpty q := by
    intro q is ne
    have notPfl : q ≠ r.pfl.key := fun e => by
      have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
      exact apart (is.2.1.symm.trans (e ▸ f.ours).2.1)
    exact f.others q (by simp [ne, notPfl])
  have status : (marketAt r.after r.mkt.key).status ≠ STATUS_RESOLVED := by
    have same : r.m'.status = r.m.status := (market_keeps f).2.2.1
    change r.m'.status ≠ STATUS_RESOLVED
    rw [same]
    rcases f.status with h | h <;> rw [h] <;> decide
  refine ⟨⟨ps.filter fun p => !(positions r.c p).isEmpty, once.filter _, fun p m => ?_, fun p is full => ?_,
    fun q is => ?_⟩, fun q is resolved => ?_⟩
  · exact (portfolio_same f _ _).mpr (are p (held p m).1)
  · have before := (portfolio_same f _ _).mp is
    by_cases e : p = r.pfl.key
    · exact e ▸ listed
    rw [rest p before e] at full
    exact List.mem_filter.mpr ⟨all p before full, by simpa using full⟩
  · have before := (market_same f _ _).mp is
    have old := counted q before
    unfold Counted at old ⊢
    obtain ⟨oldL, oldS, oldN, oldG⟩ := old
    have long := sum q (units SIDE_LONG)
    have short := sum q (units SIDE_SHORT)
    have count := sum q (fun l => if l.side = SIDE_FLAT then 0 else 1)
    have owed := sum q (·.posPnl.toNat)
    by_cases e : q = r.mkt.key
    · subst e
      have t := others_keep f
      unfold OthersKeepTheirs at t
      obtain ⟨-, legs, sides⟩ := t
      have oL : share r.after r.pfl.key r.mkt.key _ + _ = share r.c r.pfl.key r.mkt.key _ + _ :=
        own_here f (units SIDE_LONG)
      have oS : share r.after r.pfl.key r.mkt.key _ + _ = share r.c r.pfl.key r.mkt.key _ + _ :=
        own_here f (units SIDE_SHORT)
      have oN : share r.after r.pfl.key r.mkt.key _ + _ = share r.c r.pfl.key r.mkt.key _ + _ :=
        own_here f (fun l => if l.side = SIDE_FLAT then 0 else 1)
      have oG : share r.after r.pfl.key r.mkt.key _ + _ = share r.c r.pfl.key r.mkt.key _ + _ :=
        own_here f (·.posPnl.toNat)
      have zG : stays l (·.posPnl.toNat) = l.posPnl.toNat := by
        unfold stays
        split
        · next none => rw [none]; rfl
        · rfl
      have zL : stays l (units SIDE_LONG) = 0 := by
        unfold stays units
        split <;> rfl
      have zS : stays l (units SIDE_SHORT) = 0 := by
        unfold stays units
        split <;> rfl
      have zN : stays l (fun l => if l.side = SIDE_FLAT then 0 else 1) = 0 := by
        unfold stays
        split <;> rfl
      rw [zG] at oG
      rw [zL] at oL
      rw [zS] at oS
      rw [zN, ite_eq_right f.open_] at oN
      change _ = r.m.rawBasisLong.toNat at oldL
      change _ = r.m.rawBasisShort.toNat at oldS
      change _ = r.m.activeLegs.toNat at oldN
      change _ = r.m.totalPosPnl.toNat at oldG
      change _ = r.m'.rawBasisLong.toNat ∧ _ = r.m'.rawBasisShort.toNat ∧ _ = r.m'.activeLegs.toNat ∧
        _ = r.m'.totalPosPnl.toNat
      refine ⟨?_, ?_, by omega, by rw [(market_keeps f).2.2.2.2.2.2.2]; omega⟩
      · by_cases s : l.side = SIDE_LONG
        · simp only [s, ↓reduceIte] at sides
          simp only [units, s, ↓reduceIte] at oL long ⊢
          have := sides.2.1
          omega
        · simp only [s, ↓reduceIte] at sides
          simp only [units, s, ↓reduceIte] at oL long ⊢
          rw [sides.2.2.2]
          omega
      · by_cases s : l.side = SIDE_LONG
        · have n : l.side ≠ SIDE_SHORT := by
            rw [s]
            decide
          simp only [s, ↓reduceIte] at sides
          simp only [units, n, ↓reduceIte] at oS short ⊢
          rw [sides.2.2.2]
          omega
        · have n : l.side = SIDE_SHORT :=
            (((f.sane.2.1 r.pfl.key f.ours).2.2.2 l member).2.2.2.1.resolve_left f.open_).resolve_left s
          simp only [s, ↓reduceIte] at sides
          simp only [units, n, ↓reduceIte] at oS short ⊢
          have := sides.2.1
          omega
    · have same : marketAt r.after q = marketAt r.c q := by
        unfold marketAt
        rw [side q before e]
      have mineSame (g : Rec.Leg → Nat) : share r.after r.pfl.key q g = share r.c r.pfl.key q g :=
        own_elsewhere f e g
      rw [mineSame] at long short count owed
      rw [same]
      exact ⟨by omega, by omega, by omega, by omega⟩
  · have before := (market_same f _ _).mp is
    by_cases e : q = r.mkt.key
    · exact absurd resolved (e ▸ status)
    have same : marketAt r.after q = marketAt r.c q := by
      unfold marketAt
      rw [side q before e]
    rw [same] at resolved ⊢
    exact covered q before resolved

end Percolator.Core.Proofs.Exact
