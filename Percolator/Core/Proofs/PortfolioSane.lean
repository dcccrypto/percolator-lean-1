import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.Share
import Percolator.Core.Proofs.PortfolioAgain
import Percolator.Core.Proofs.SaneStep
import Percolator.Core.Proofs.MarginBound

/-! # Refresh and mode 0: the DEX stays sane (sentence 6) -/
namespace Percolator.Core.Proofs.PortfolioSane
open Percolator.Core.Proofs.Share Percolator.Core.Audit.Positions
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit (positionIn sideContracts sideUnits)
open Percolator.Core.Proofs.SaneStep (own held_le side_after)
open Percolator.Core.Proofs.PortfolioBooked (same_of_map)
open Percolator.Core.Audit.PortfolioText.Call (sum)
open Percolator.Core.Proofs.PortfolioMoney Percolator.Core.Proofs.PortfolioThen Percolator.Core.Proofs.PortfolioAgain

variable {op : UInt8} {r : Call op}

/-! ### Which accounts are markets and portfolios -/

theorem market_account (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (m : l ∈ r.mine) :
    (r.after.acctOrEmpty l.market).owner = (r.c.acctOrEmpty l.market).owner ∧
    (r.after.acctOrEmpty l.market).data.size = (r.c.acctOrEmpty l.market).data.size ∧
    (r.after.acctOrEmpty l.market).lamports = (r.c.acctOrEmpty l.market).lamports := by
  obtain ⟨-, -, markets⟩ := PortfolioRan.onlyTheseAccounts r which h.1
  obtain ⟨-, -, perm, -⟩ := PortfolioRan.wholePortfolio r which h
  obtain ⟨a, member, is⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map.mpr ⟨l, m, rfl⟩))
  obtain ⟨-, data, size⟩ := markets a member
  obtain ⟨_, -, -, isAt⟩ := Percolator.Core.Proofs.PortfolioAttempt.mem_passed member
  have old : r.c.acctOrEmpty l.market = a.old := by rw [← is, isAt]; rfl
  have now : r.after.acctOrEmpty l.market = a.new := by rw [← is, isAt]; rfl
  rw [old, now]
  exact ⟨by rw [data], size, by rw [data]⟩

theorem market_marker (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (m : l ∈ r.mine) :
    byteArrayReadU32 (r.after.acctOrEmpty l.market).data 0 = byteArrayReadU32 (r.c.acctOrEmpty l.market).data 0 := by
  obtain ⟨-, -, perm, -⟩ := PortfolioRan.wholePortfolio r which h
  obtain ⟨a, member, is⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map.mpr ⟨l, m, rfl⟩))
  obtain ⟨_, -, -, isAt⟩ := Percolator.Core.Proofs.PortfolioAttempt.mem_passed member
  have now : r.after.acctOrEmpty l.market = a.new := by rw [← is, isAt]; rfl
  rw [now, (markers which h).2 a member]
  exact ((h.2.2.1 _ (is_portfolio which h)).2.2.2 l m).1.2.2.1.symm

/-- An account is the portfolio, the market of a position, or as before. -/
theorem kinds (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (k : Pubkey) :
    k = r.portfolio.key ∨ (∃ l ∈ r.mine, l.market = k) ∨ r.after.acctOrEmpty k = r.c.acctOrEmpty k := by
  obtain ⟨only, -, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
  obtain ⟨-, -, perm, -⟩ := PortfolioRan.wholePortfolio r which h
  by_cases isMine : k = r.portfolio.key
  · exact .inl isMine
  by_cases listed : k ∈ r.markets.map (·.key)
  · exact .inr (.inl (List.mem_map.mp (perm.mem_iff.mp listed)))
  · exact .inr (.inr (r.after_of_onlyChanges h.1 only (by
      rw [List.mem_cons]
      exact fun g => g.elim isMine listed)))

theorem market_iff (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (k : Pubkey) :
    MarketOf r.after r.pid r.dex.key k ↔ MarketOf r.c r.pid r.dex.key k := by
  obtain ⟨-, mine_, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
  have isP := is_portfolio which h
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · have size : (r.after.acctOrEmpty r.portfolio.key).data.size = _ := mine_.2.2
    exact ⟨fun x => absurd ((size.trans isP.2.1).symm.trans x.2.1) (by decide),
      fun x => absurd (isP.2.1.symm.trans x.2.1) (by decide)⟩
  · obtain ⟨owner, size, -⟩ := market_account which h m
    unfold MarketOf
    rw [owner, size, market_marker which h m, only_sides which h m]
    exact Iff.rfl
  · unfold MarketOf marketAt
    rw [same]

theorem portfolio_iff (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (k : Pubkey) :
    PortfolioOf r.after r.pid r.dex.key k ↔ PortfolioOf r.c r.pid r.dex.key k := by
  obtain ⟨-, mine_, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
  have isP := is_portfolio which h
  obtain ⟨L, A, t⟩ := table which h
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · have header : portfolioAt r.after r.portfolio.key = r.h' := rfl
    refine ⟨fun _ => isP, fun _ => ⟨(congrArg ChainAcct.owner mine_.2.1).trans isP.1, mine_.2.2.trans isP.2.1,
      (markers which h).1.trans isP.2.2.1, ?_⟩⟩
    · rw [header, t.header]
      exact isP.2.2.2
  · have isM := ((h.2.2.1 _ isP).2.2.2 l m).1
    obtain ⟨-, size, -⟩ := market_account which h m
    exact ⟨fun x => absurd ((size.trans isM.2.1).symm.trans x.2.1) (by decide),
      fun x => absurd (isM.2.1.symm.trans x.2.1) (by decide)⟩
  · unfold PortfolioOf portfolioAt
    rw [same]

theorem other_portfolio (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {p : Pubkey}
    (isP : PortfolioOf r.c r.pid r.dex.key p) (ne : p ≠ r.portfolio.key) :
    r.after.acctOrEmpty p = r.c.acctOrEmpty p := by
  rcases kinds which h p with e | ⟨l, m, rfl⟩ | same
  · exact absurd e ne
  · have isM := ((h.2.2.1 _ (is_portfolio which h)).2.2.2 l m).1
    exact absurd (isM.2.1.symm.trans isP.2.1) (by decide)
  · exact same

/-- A market keeps its number, and its status or it winds down. -/
theorem rules (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {k : Pubkey}
    (isM : MarketOf r.c r.pid r.dex.key k) :
    (marketAt r.after k).marketId = (marketAt r.c k).marketId ∧
    ((marketAt r.after k).status = (marketAt r.c k).status ∨ (marketAt r.after k).status = STATUS_WINDDOWN) := by
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · exact absurd (isM.2.1.symm.trans (is_portfolio which h).2.1) (by decide)
  · refine ⟨by rw [only_sides which h m]; rfl, ?_⟩
    by_cases broke : r.Closes l
    · exact (othersInTheMarket r (is_close which h m broke) h l m broke).2.2.1
    · exact .inl (by rw [onlyMoneyMoves which h m broke]; rfl)
  · unfold marketAt
    rw [same]
    exact ⟨rfl, .inl rfl⟩

/-! ### What the portfolio holds in one market -/

theorem filter_one {xs : List Rec.Leg} {l : Rec.Leg} {p : Rec.Leg → Bool} (g : Rec.Leg → Nat) (once : xs.Nodup)
    (member : l ∈ xs)
    (only : ∀ x ∈ xs, p x = true ↔ x = l) : ((xs.filter p).map g).sum = g l := by
  have one : (xs.filter p).Perm [l] := by
    refine Percolator.Core.Proofs.PortfolioAttempt.perm_of_subset (by simp) (fun x m => ?_) ?_
    · cases List.mem_singleton.mp m
      exact List.mem_filter.mpr ⟨member, (only _ member).mpr rfl⟩
    · have few : (xs.filter p).length ≤ 1 := by
        have n := once.filter p
        have all : ∀ x ∈ xs.filter p, x = l := fun x m =>
          (only x (List.mem_filter.mp m).1).mp (List.mem_filter.mp m).2
        match h : xs.filter p with
        | [] => exact Nat.zero_le _
        | [_] => exact Nat.le_refl _
        | a :: b :: rest =>
          rw [h] at n all
          have e : a = b := (all a (by simp)).trans (all b (by simp)).symm
          rw [e] at n
          simp at n
      have some := List.length_pos_of_mem (List.mem_filter.mpr ⟨member, (only _ member).mpr rfl⟩)
      exact Nat.le_antisymm few some
  exact (one.map g).sum_nat

theorem once_of {xs : List Rec.Leg} (h : (xs.map (·.marketId)).Nodup) : xs.Nodup :=
  List.Pairwise.of_map _ (fun _ _ ne e => ne (congrArg _ e)) h

/-- Two positions in the same market are the same. -/
theorem by_market (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {a b : Rec.Leg} (ha : a ∈ r.mine) (hb : b ∈ r.mine)
    (same : a.market = b.market) : a = b := by
  have each := (h.2.2.1 _ (is_portfolio which h)).2.2.2
  refine one_market h (is_portfolio which h) ha hb ?_
  rw [(each a ha).2.1, (each b hb).2.1, same]

theorem own_before (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (m : l ∈ r.mine) (g :
    Rec.Leg → Nat) :
    own r.c r.portfolio.key l.market g = g l :=
  filter_one g (once_of (h.2.2.1 _ (is_portfolio which h)).2.2.1) m fun x mx => by
    rw [decide_eq_true_eq]
    exact ⟨fun e => by_market which h mx m e, fun e => by rw [e]⟩

/-- Every position afterwards is in another market. -/
theorem ids_after {L A : List Rec.Leg} (t : Table r L A) : (r.mine'.map (·.marketId)).Nodup := by
  refine ((t.now.map _).nodup_iff).mpr ?_
  rw [List.Nodup, List.pairwise_map, List.pairwise_filter, List.pairwise_iff_getElem]
  intro i j hi hj lt ai aj same
  have now (k : Nat) (hk : k < A.length) (used : decide (A[k].active ≠ 0) = true) :
      A[k].marketId = (L[k]'(t.length ▸ hk)).marketId := by
    have hl : k < L.length := t.length ▸ hk
    have some : ¬ (r.Closes L[k] ∨ r.Done L[k]) := fun g => by
      rw [t.gone k hl hk g] at used
      exact absurd used (by decide)
    have ⟨a, b⟩ := not_or.mp some
    exact (t.stays k hl hk a b).id.1.symm
  have up := List.pairwise_iff_getElem.mp t.up i j (t.length ▸ hi) (t.length ▸ hj) lt
  rw [now i hi ai, now j hj aj] at same
  rw [same] at up
  exact absurd (UInt64.lt_iff_toNat_lt.mp up) (Nat.lt_irrefl _)

theorem own_stays (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {L A : List Rec.Leg} (t : Table r L A) {l l' :
    Rec.Leg}
    (m : l ∈ r.mine) (m' : l' ∈ r.mine') (n : Now r l l') (g : Rec.Leg → Nat) :
    own r.after r.portfolio.key l.market g = g l' :=
  filter_one g (once_of (ids_after t)) m' fun x mx => by
    rw [decide_eq_true_eq]
    refine ⟨fun e => ?_, fun e => by rw [e, n.id.2.1]⟩
    obtain ⟨y, my, -, -, ny⟩ := t.back mx
    have same := by_market which h my m (ny.id.2.1.trans e)
    exact same_of_map (ids_after t) x mx l' m' (ny.id.1.symm.trans ((congrArg _ same).trans n.id.1))

theorem own_gone (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {L A : List Rec.Leg} (t : Table r L A) {l : Rec.Leg}
    (m : l ∈ r.mine) (gone : r.Closes l ∨ r.Done l) (g : Rec.Leg → Nat) :
    own r.after r.portfolio.key l.market g = 0 := by
  have none : (positions r.after r.portfolio.key).filter (·.market = l.market) = [] := by
    refine List.filter_eq_nil_iff.mpr fun x mx => ?_
    rw [decide_eq_true_eq]
    intro e
    obtain ⟨y, my, a, b, ny⟩ := t.back mx
    rw [by_market which h my m (ny.id.2.1.trans e)] at a b
    exact gone.elim a b
  unfold own
  rw [none]
  rfl

theorem own_none {L A : List Rec.Leg} (t : Table r L A) {k : Pubkey} (no : ∀ l ∈ r.mine, l.market ≠ k)
    (g : Rec.Leg → Nat) : own r.after r.portfolio.key k g = 0 := by
  have none : (positions r.after r.portfolio.key).filter (·.market = k) = [] := by
    refine List.filter_eq_nil_iff.mpr fun x mx => ?_
    rw [decide_eq_true_eq]
    intro e
    obtain ⟨y, my, -, -, ny⟩ := t.back mx
    exact no y my (ny.id.2.1.trans e)
  unfold own
  rw [none]
  rfl

/-! ### The sums over all portfolios -/

theorem one_sum (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {k : Pubkey} {g : Rec.Leg → Nat} {T T' : Nat}
    (before : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf r.c r.pid r.dex.key p) → heldIn r.c ps k g ≤ T)
    (change : own r.after r.portfolio.key k g + T ≤ own r.c r.portfolio.key k g + T') (ps : List Pubkey)
    (once : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf r.after r.pid r.dex.key p) : heldIn r.after ps k g ≤ T' :=
  held_le (is_portfolio which h) before (fun q ne isQ => by simp only [positions, other_portfolio which h isQ ne])
    change ps once fun p m => (portfolio_iff which h p).mp (all p m)

theorem broke_open {l : Rec.Leg} (broke : r.Broke l) : l.side ≠ SIDE_FLAT := fun flat => by
  have none : r.result l = 0 := ite_eq_left flat
  unfold Call.Broke Call.missing Call.debt Call.loss at broke
  rw [none] at broke
  omega

/-- Only a position with units is closed. -/
theorem closes_open (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (m : l ∈ r.mine)
    (goes : r.Closes l) : l.side ≠ SIDE_FLAT := by
  rcases goes with broke | ⟨-, spent⟩
  · exact broke_open broke
  · intro flat
    have raw := ((h.2.2.1 _ (is_portfolio which h)).2.2.2 l m).2.2.2.2.1.mp flat
    have some := spent.2.2.1
    unfold Positions.mm at some
    rw [flat_mm raw] at some
    exact Nat.lt_irrefl 0 some

theorem sums_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (ps : List Pubkey) (once : ps.Nodup)
    (all : ∀ p ∈ ps, PortfolioOf r.after r.pid r.dex.key p) (k : Pubkey) (isM : MarketOf r.after r.pid r.dex.key k) :
    let m := marketAt r.after k
    heldIn r.after ps k (units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
    heldIn r.after ps k (units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
    heldIn r.after ps k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn r.after ps k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  have isM := (market_iff which h k).mp isM
  have old := fun ps a b => h.2.1 ps a b k isM
  obtain ⟨L, A, t⟩ := table which h
  dsimp only
  suffices change :
      own r.after r.portfolio.key k (units SIDE_LONG) + (marketAt r.c k).rawBasisLong.toNat ≤
        own r.c r.portfolio.key k (units SIDE_LONG) + (marketAt r.after k).rawBasisLong.toNat ∧
      own r.after r.portfolio.key k (units SIDE_SHORT) + (marketAt r.c k).rawBasisShort.toNat ≤
        own r.c r.portfolio.key k (units SIDE_SHORT) + (marketAt r.after k).rawBasisShort.toNat ∧
      own r.after r.portfolio.key k (·.posPnl.toNat) + (marketAt r.c k).totalPosPnl.toNat ≤
        own r.c r.portfolio.key k (·.posPnl.toNat) + (marketAt r.after k).totalPosPnl.toNat ∧
      own r.after r.portfolio.key k (fun l => if l.side = SIDE_FLAT then 0 else 1) +
        (marketAt r.c k).activeLegs.toNat ≤
        own r.c r.portfolio.key k (fun l => if l.side = SIDE_FLAT then 0 else 1) +
          (marketAt r.after k).activeLegs.toNat from
    ⟨one_sum which h (fun ps a b => (old ps a b).1) change.1 ps once all,
      one_sum which h (fun ps a b => (old ps a b).2.1) change.2.1 ps once all,
      one_sum which h (fun ps a b => (old ps a b).2.2.1) change.2.2.1 ps once all,
      one_sum which h (fun ps a b => (old ps a b).2.2.2) change.2.2.2 ps once all⟩
  by_cases mineIs : ∃ l ∈ r.mine, l.market = k
  · obtain ⟨l, m, rfl⟩ := mineIs
    have owed := (marketMoney r which h l m).2.2.2.2
    change _ = (marketAt r.c l.market).totalPosPnl.toNat + _ at owed
    have sides := ((h.2.2.1 _ (is_portfolio which h)).2.2.2 l m).2.2.2.1
    simp only [own_before which h m]
    by_cases broke : r.Closes l
    · simp only [own_gone which h t m (.inl broke)]
      have isC := is_close which h m broke
      obtain ⟨-, legs, -, -, long, short, -⟩ := othersInTheMarket r isC h l m broke
      change _ + 1 = (marketAt r.c l.market).activeLegs.toNat at legs
      change _ = (marketAt r.c l.market).rawBasisLong.toNat - _ at long
      change _ = (marketAt r.c l.market).rawBasisShort.toNat - _ at short
      have open_ := closes_open which h m broke
      have differ : SIDE_SHORT ≠ SIDE_LONG := by decide
      unfold units
      rw [ite_eq_right open_]
      rcases sides with s | s | s
      · exact absurd s open_
      · simp only [s, ↓reduceIte] at long short ⊢
        simp only [differ.symm, ↓reduceIte]
        omega
      · simp only [s, differ, ↓reduceIte] at long short ⊢
        omega
    · have moved := onlyMoneyMoves which h m broke
      have a : (marketAt r.after l.market).rawBasisLong = (marketAt r.c l.market).rawBasisLong := by rw [moved]; rfl
      have b : (marketAt r.after l.market).rawBasisShort = (marketAt r.c l.market).rawBasisShort := by rw [moved]; rfl
      have c : (marketAt r.after l.market).activeLegs = (marketAt r.c l.market).activeLegs := by rw [moved]; rfl
      rw [a, b, c]
      by_cases done : r.Done l
      · simp only [own_gone which h t m (.inr done)]
        have all := done.2
        omega
      · obtain ⟨l', m', n⟩ := t.forth m broke done
        simp only [own_stays which h t m m' n]
        obtain ⟨-, -, side, raw⟩ := n.id
        have gain := n.unpaid
        unfold units
        rw [← side, ← raw]
        omega
  · have no : ∀ l ∈ r.mine, l.market ≠ k := fun l m e => mineIs ⟨l, m, e⟩
    have same : marketAt r.after k = marketAt r.c k := by
      rcases kinds which h k with rfl | some | same
      · exact absurd (isM.2.1.symm.trans (is_portfolio which h).2.1) (by decide)
      · exact absurd some mineIs
      · unfold marketAt
        rw [same]
    simp only [own_none t no, same, Nat.zero_add]
    exact ⟨Nat.le_add_left .., Nat.le_add_left .., Nat.le_add_left .., Nat.le_add_left ..⟩

/-! ### The portfolios -/

theorem flat_zero {l l' : Rec.Leg} (n : Now r l l') (empty : l.rawBasis = 0) :
    l'.lockedMm = 0 ∧ l'.cachedMm = 0 ∧ l'.cachedIm = 0 := by
  have none : mm l (r.m l) = 0 := flat_mm empty _
  refine ⟨UInt64.toNat_inj.mp (n.lock.trans ?_), UInt64.toNat_inj.mp (n.mm.trans none),
    UInt64.toNat_inj.mp (n.im.trans (flat_mm empty _))⟩
  unfold lockOf Call.lacks Call.kept
  rw [none, Nat.min_zero, Nat.zero_sub, Nat.zero_min]
  rfl

theorem portfolios_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (p : Pubkey)
    (hp : PortfolioOf r.after r.pid r.dex.key p) :
    SumsExact (r.after.acctOrEmpty p).data ∧
    (∀ j < 8, (positionIn (r.after.acctOrEmpty p).data j).active = 0 →
      positionIn (r.after.acctOrEmpty p).data j = noPosition) ∧ ((positions r.after p).map (·.marketId)).Nodup ∧
    ∀ x ∈ positions r.after p, MarketOf r.after r.pid r.dex.key x.market ∧
      x.marketId = (marketAt r.after x.market).marketId ∧ (x.side ≠ SIDE_FLAT ∨ 0 < x.posPnl) ∧
      (x.side = SIDE_FLAT ∨ x.side = SIDE_LONG ∨ x.side = SIDE_SHORT) ∧ (x.side = SIDE_FLAT ↔ x.rawBasis = 0) ∧
      (x.side ≠ SIDE_FLAT → (marketAt r.after x.market).status ≠ STATUS_RESOLVED) ∧
      x.cachedMm.toNat ≤ 2 ^ 57 ∧ x.cachedIm.toNat ≤ 2 ^ 57 := by
  have hp := (portfolio_iff which h p).mp hp
  obtain ⟨totals, free, once, each⟩ := h.2.2.1 p hp
  have differ : STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
  have rule {k : Pubkey} (isM : MarketOf r.c r.pid r.dex.key k) (live : (marketAt r.c k).status ≠ STATUS_RESOLVED) :
      (marketAt r.after k).status ≠ STATUS_RESOLVED := by
    rcases (rules which h isM).2 with s | s
    · rw [s]
      exact live
    · rw [s]
      exact differ
  by_cases mine_ : p = r.portfolio.key
  · subst mine_
    obtain ⟨L, A, t⟩ := table which h
    refine ⟨⟨?_, ?_, ?_, fun j small => ?_⟩, t.empty, ids_after t, fun x mx => ?_⟩
    · rw [active_sum]
      exact t.sums.1
    · rw [active_sum]
      exact t.sums.2.1
    · rw [active_sum]
      exact t.sums.2.2
    · intro x which_
      by_cases none : x.active = 0
      · have : x = noPosition := t.empty j small none
        rw [this]
        exact ⟨rfl, rfl, rfl⟩
      · have flat := which_.resolve_left none
        have mx : x ∈ r.mine' := List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr small, rfl⟩, by simpa using none⟩
        obtain ⟨l, m, -, -, n⟩ := t.back mx
        exact flat_zero n ((each l m).2.2.2.2.1.mp (n.id.2.2.1.trans flat))
    · obtain ⟨l, m, fine, some, n⟩ := t.back mx
      obtain ⟨id, market, side, raw⟩ := n.id
      obtain ⟨isM, name, -, sides, flat, live⟩ := each l m
      rw [← market, ← id, ← side, ← raw, (rules which h isM).1]
      have small := MarginBound.recorded h.2
        (show PortfolioOf r.c r.pid r.dex.key r.portfolio.key from hp) m
      refine ⟨(market_iff which h _).mpr isM, name, ?_, sides, flat, fun o => rule isM (live.1 o),
        by rw [n.mm]; exact small.1, by rw [n.im]; exact small.2⟩
      by_cases f : l.side = SIDE_FLAT
      · refine .inr (UInt64.lt_iff_toNat_lt.mpr ?_)
        rw [n.unpaid]
        have ne : r.gain l ≠ r.paid l := fun e => some ⟨f, e⟩
        have le := paid_le_gain r l
        change 0 < _
        omega
      · exact .inl f
  · have same := other_portfolio which h hp mine_
    have pos : positions r.after p = positions r.c p := by unfold positions; rw [same]
    rw [same, pos]
    refine ⟨totals, free, once, fun x mx => ?_⟩
    obtain ⟨isM, name, a, b, c, live⟩ := each x mx
    rw [(rules which h isM).1]
    exact ⟨(market_iff which h _).mpr isM, name, a, b, c, fun o => rule isM (live.1 o), live.2⟩

/-! ### The limits of the program -/

theorem le_nat {a b : UInt64} : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le

/-- One side of the market after `n` contracts and `mine` units are gone. -/
theorem side_left {oi raw mine : UInt64} (h : oi ≤ raw) (inside : mine.toNat ≤ raw.toNat) :
    oi.toNat - (if raw ≤ oi then mine.toNat else mine.toNat * oi.toNat / raw.toNat) ≤ raw.toNat - mine.toNat := by
  have h := le_nat.mp h
  split
  · omega
  · exact side_after h inside

/-- Lent insurance after a call: the pool is empty, or nothing is lent. -/
theorem lending_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (m : l ∈ r.mine)
    (old : Lending (r.m l)) : Lending (marketAt r.after l.market) := by
  obtain ⟨either, limit, ratio⟩ := old
  have only := only_sides which h m
  have bps : (marketAt r.after l.market).maxFrontBps = (r.m l).maxFrontBps := by rw [only]
  have num : (marketAt r.after l.market).resolvedNum = (r.m l).resolvedNum := by rw [only]
  have den : (marketAt r.after l.market).resolvedDen = (r.m l).resolvedDen := by rw [only]
  obtain ⟨pool, -, lent, -, -⟩ := marketMoney r which h l m
  have zero (x : UInt64) (e : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp e
  have side : (r.m l).realizedPool.toNat = 0 ∨ (r.m l).insFronted.toNat = 0 :=
    either.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)
  refine ⟨?_, fun none_ => ?_, by rw [num, den]; exact ratio⟩
  · by_cases now : (marketAt r.after l.market).insFronted = 0
    · exact .inr now
    · refine .inl (zero _ ?_)
      have some_ : (marketAt r.after l.market).insFronted.toNat ≠ 0 := fun e => now (zero _ e)
      omega
  · rw [bps] at none_
    have was : (r.m l).insFronted.toNat = 0 := by rw [limit none_]; rfl
    have paid : r.paid l ≤ (r.m l).realizedPool.toNat := by
      have nothing : funds (r.m l) = (r.m l).realizedPool.toNat := by
        unfold funds
        rw [none_]
        simp
      unfold Call.paid Positions.payable
      dsimp only
      split
      · exact Nat.zero_le _
      split <;> omega
    exact zero _ (by omega)

theorem limits_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (k : Pubkey)
    (isM : MarketOf r.after r.pid r.dex.key k) : Limits (marketAt r.after k) := by
  have isM := (market_iff which h k).mp isM
  have old := (h.2.2.2.1 k isM).1
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · exact absurd (isM.2.1.symm.trans (is_portfolio which h).2.1) (by decide)
  · have hasPrice : (marketAt r.c l.market).markPrice ≠ 0 :=
      Percolator.Core.Proofs.SaneStep.priced h.2 (is_portfolio which h) m
    by_cases broke : r.Closes l
    · have isC := is_close which h m broke
      have age := closedAtAYoungPrice r isC h l m broke
      obtain ⟨only, -, status, winds, rawL, rawS, downL, downS, keepS, keepL⟩ := othersInTheMarket r isC h l m broke
      have sides := ((h.2.2.1 _ (is_portfolio which h)).2.2.2 l m).2.2.2.1
      have open_ := closes_open which h m broke
      obtain ⟨inL, inS, -⟩ := h.2.1 [r.portfolio.key] (by simp) (by simpa using is_portfolio which h) l.market isM
      have one (g : Rec.Leg → Nat) : heldIn r.c [r.portfolio.key] l.market g = g l := by
        rw [Percolator.Core.Proofs.SaneStep.heldIn_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, own_before which h m]
      rw [one] at inL inS
      have differ : SIDE_SHORT ≠ SIDE_LONG := by decide
      have apart : STATUS_ACTIVE ≠ STATUS_WINDDOWN := by decide
      have lending := lending_after which h m
      have fine : ¬ r.Broke l → ¬ CutsTooFar l (r.m l) := fun b => (broke.resolve_left b).2.2.2.2.2.2
      unfold Call.m at fine age status winds rawL rawS downL downS keepS keepL only lending
      generalize marketAt r.after l.market = m' at *
      generalize marketAt r.c l.market = m0 at *
      obtain ⟨equal, oiL, oiS, wholeL, wholeS, maxL, maxS, value, b1, b2, b3, b4, b5, b6, b7, b8, b9, -, -, -, keys⟩ := old
      have ends : m'.status = STATUS_ACTIVE ∨ m'.status = STATUS_WINDDOWN := by
        rcases status with s | s
        · rw [s]
          exact age.symm.imp (·.1) id
        · exact .inr s
      have was : m'.status = STATUS_ACTIVE → m0.status = STATUS_ACTIVE := fun a =>
        (status.resolve_right fun w => apart (a.symm.trans w)).symm.trans a
      -- the numbers of both sides
      have less : m'.oiLong.toNat ≤ m0.oiLong.toNat ∧ m'.oiShort.toNat ≤ m0.oiShort.toNat ∧
          m'.oiLong.toNat ≤ m'.rawBasisLong.toNat ∧ m'.oiShort.toNat ≤ m'.rawBasisShort.toNat ∧
          (m'.status = STATUS_ACTIVE → m'.oiLong.toNat = m'.oiShort.toNat) := by
        have both : m'.status = STATUS_ACTIVE → m'.oiLong.toNat = m'.oiShort.toNat := fun a => by
          rw [downL (.inr a), downS (.inr a), equal (was a)]
        have wl := le_nat.mp wholeL
        have ws := le_nat.mp wholeS
        rcases sides with s | s | s
        · exact absurd s open_
        · have sideL := downL (.inl s)
          simp only [units, s, ↓reduceIte] at inL rawL rawS
          have left := side_left wholeL inL
          have is : contracts l m0 = if m0.rawBasisLong ≤ m0.oiLong then l.rawBasis.toNat else
              l.rawBasis.toNat * m0.oiLong.toNat / m0.rawBasisLong.toNat := by
            unfold contracts Percolator.Core.Audit.sideUnits Percolator.Core.Audit.sideContracts
            rw [s]
            rfl
          rw [is] at sideL downS
          have sideS : m'.oiShort.toNat ≤ m0.oiShort.toNat := by
            rcases ends with a | w
            · rw [downS (.inr a)]
              exact Nat.sub_le ..
            · rw [keepS s w]
              exact Nat.le_refl _
          exact ⟨by omega, sideS, by omega, by omega, both⟩
        · have no : l.side ≠ SIDE_LONG := by
            rw [s]
            exact differ
          have sideS := downS (.inl no)
          simp only [units, s, differ, ↓reduceIte] at inS rawL rawS
          have left := side_left wholeS inS
          have is : contracts l m0 = if m0.rawBasisShort ≤ m0.oiShort then l.rawBasis.toNat else
              l.rawBasis.toNat * m0.oiShort.toNat / m0.rawBasisShort.toNat := by
            unfold contracts Percolator.Core.Audit.sideUnits Percolator.Core.Audit.sideContracts
            rw [s]
            rfl
          rw [is] at sideS downL
          have sideL : m'.oiLong.toNat ≤ m0.oiLong.toNat := by
            rcases ends with a | w
            · rw [downL (.inr a)]
              exact Nat.sub_le ..
            · rw [keepL no w]
              exact Nat.le_refl _
          exact ⟨sideL, by omega, by omega, by omega, both⟩
      obtain ⟨a, b, c, d, e⟩ := less
      have rl : m'.rawBasisLong.toNat ≤ m0.rawBasisLong.toNat := by rw [rawL]; exact Nat.sub_le ..
      have rs : m'.rawBasisShort.toNat ≤ m0.rawBasisShort.toNat := by rw [rawS]; exact Nat.sub_le ..
      refine ⟨fun s => UInt64.toNat_inj.mp (e s), le_nat.mpr (Nat.le_trans a (le_nat.mp oiL)),
        le_nat.mpr (Nat.le_trans b (le_nat.mp oiS)), le_nat.mpr c, le_nat.mpr d,
        le_nat.mpr (Nat.le_trans rl (le_nat.mp maxL)), le_nat.mpr (Nat.le_trans rs (le_nat.mp maxS)), ?_, ?_⟩
      · have mark : m'.markPrice = m0.markPrice := by rw [only]
        rw [mark]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) value
      · have resolved : STATUS_ACTIVE ≠ STATUS_RESOLVED ∧ STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
        have open_ : m'.status ≠ STATUS_RESOLVED := fun done =>
          ends.elim (fun a => resolved.1 (a.symm.trans done)) (fun w => resolved.2 (w.symm.trans done))
        have kept (act : m'.status = STATUS_ACTIVE) :
            ShareKept m'.oiLong.toNat m'.rawBasisLong.toNat ∧ ShareKept m'.oiShort.toNat m'.rawBasisShort.toNat := by
          have nL := downL (.inr act)
          have nS := downS (.inr act)
          rw [← equal (was act), ← nL] at nS
          have whole : m0.oiLong.toNat - contracts l m0 = m'.oiLong.toNat := nL.symm
          rw [nS]
          by_cases none : (if l.side = SIDE_LONG then m0.oiLong else m0.oiShort) = 0
          · have zero : m'.oiLong.toNat = 0 := by
              have same := equal (was act)
              have z : (0 : UInt64).toNat = 0 := rfl
              by_cases long : l.side = SIDE_LONG
              · simp only [long, ↓reduceIte] at none
                rw [← whole, none, z]
                omega
              · simp only [long, ↓reduceIte] at none
                rw [← whole, same, none, z]
                omega
            exact ⟨.inl zero, .inl zero⟩
          have no : ¬ CutsTooFar l m0 := fun c => by
            by_cases b : r.Broke l
            · exact apart (act.symm.trans (winds.mpr (.inr ⟨b, .inr c⟩)))
            · exact fine b c
          unfold CutsTooFar Percolator.Core.Audit.sideUnits Percolator.Core.Audit.sideContracts at no
          by_cases long : l.side = SIDE_LONG
          · simp only [long, beq_self_eq_true, ↓reduceIte, Nat.sub_zero] at no none rawL rawS
            rw [whole, ← rawL, ← rawS] at no
            exact shareKept_of_not_cut fun c => no ⟨none, c⟩
          · have side : (l.side == SIDE_LONG) = false := beq_eq_false_iff_ne.mpr long
            simp only [long, side, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at no none rawL rawS
            rw [← equal (was act), whole, ← rawL, ← rawS] at no
            exact (shareKept_of_not_cut fun c => no ⟨by rw [equal (was act)]; exact none, c⟩).symm
        rw [only] at kept lending ⊢
        exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, fun z => absurd z hasPrice, fun done => absurd done open_,
          kept, keys.1, keys.2.1, lending keys.2.2⟩
    · have noLoan : (marketAt r.after l.market).status = STATUS_RESOLVED →
          (marketAt r.after l.market).insFronted = 0 := by
        intro done
        have was : (marketAt r.c l.market).status = STATUS_RESOLVED := by
          rw [onlyMoneyMoves which h m broke] at done
          exact done
        have none_ : (marketAt r.c l.market).insFronted = 0 :=
          (old.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1 was
        have unpaid : r.paid l = 0 := by
          have closed_ : STATUS_RESOLVED ≠ STATUS_ACTIVE := by decide
          unfold Call.paid Positions.payable Call.m
          exact ite_eq_left fun p => closed_ (was.symm.trans p)
        have money := (marketMoney r which h l m).2.2.1
        unfold Call.m at money
        rw [unpaid, none_] at money
        apply UInt64.toNat_inj.mp
        change _ = 0
        simp only [Nat.zero_sub, Nat.add_zero, show (0 : UInt64).toNat = 0 from rfl] at money
        omega
      have lending := lending_after which h m
      rw [onlyMoneyMoves which h m broke] at noLoan lending ⊢
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, b1, b2, b3, b4, b5, b6, b7, b8, b9, -, -, kept, keys⟩ := old
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, b1, b2, b3, b4, b5, b6, b7, b8, b9, fun z => absurd z hasPrice,
        noLoan, kept, keys.1, keys.2.1, lending keys.2.2⟩
  · unfold marketAt at old ⊢
    rw [same]
    exact old

/-- No trade, so the premium is as old as before. -/
theorem started_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (k : Pubkey)
    (isM : MarketOf r.after r.pid r.dex.key k) :
    (marketAt r.after k).premiumSlot.toNat ≤ r.after.slot.toNat := by
  refine Nat.le_trans ?_ (Percolator.DexSol.later r h.1)
  have was := (h.2.2.2.1 k ((market_iff which h k).mp isM)).2
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · exact absurd (((market_iff which h _).mp isM).2.1.symm.trans (is_portfolio which h).2.1) (by decide)
  · rw [only_sides which h m]
    exact was
  · unfold marketAt at was ⊢
    rw [same]
    exact was

/-! ### Sentence 6 -/

theorem sane_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) : Sane r.after r.pid r.dex.key := by
  refine ⟨sums_after which h, portfolios_after which h, fun k isM => ⟨limits_after which h k isM,
      started_after which h k isM⟩,
    fun k is => ?_⟩
  rcases is with ⟨eDex, isDex⟩ | is
  · have isP := is_portfolio which h
    rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
    · obtain ⟨-, mine_, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
      exact absurd (isDex.2.1.symm.trans (mine_.2.2.trans isP.2.1)) (by decide)
    · have isM := ((h.2.2.1 _ isP).2.2.2 l m).1
      exact absurd (isDex.2.1.symm.trans ((market_account which h m).2.1.trans isM.2.1)) (by decide)
    · exact dex_rich (h.2.2.2.2 k) eDex isDex same
  have is := is.imp (market_iff which h k).mp (portfolio_iff which h k).mp
  have old := h.2.2.2.2 k (.inr is)
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · obtain ⟨-, mine_, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
    exact fun z => old ((congrArg ChainAcct.lamports mine_.2.1).symm.trans z)
  · rw [(market_account which h m).2.2]
    exact old
  · rw [same]
    exact old

theorem headerStays : HeaderStays := by
  intro op r which h
  obtain ⟨L, A, t⟩ := table which h
  obtain ⟨-, isP, perm, -⟩ := PortfolioRan.wholePortfolio r which h
  refine ⟨t.header, (portfolio_iff which h _).mpr isP, fun a member => (market_iff which h _).mpr ?_⟩
  obtain ⟨l, m, is⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem member))
  exact is ▸ ((h.2.2.1 _ isP).2.2.2 l m).1

end Percolator.Core.Proofs.PortfolioSane
