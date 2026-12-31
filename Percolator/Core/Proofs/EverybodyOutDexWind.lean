import Percolator.Core.Proofs.ExitRelease
import Percolator.Core.Proofs.EverybodyOut

/-! # A whole DEX closes: every market winds down

Step 1 of `EverybodyOutDex.lean` (percolator-lean#442). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOutDex
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exit
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Proofs.Exit (writable)
open Percolator.Core.Audit.Exact
open ConstructiveChainAuto

/-! ### What the calls keep -/

/-- From `c` to `c'` the same accounts are markets and portfolios, and nothing else changes. Portfolios that are not
`holders` do not change either. -/
structure Way (c c' : Chain) (pid dex : Pubkey) (holders : List Pubkey) : Prop where
  slot : c'.slot = c.slot
  markets : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k
  portfolios : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k
  apart : ∀ k, ¬ MarketOf c pid dex k → ¬ PortfolioOf c pid dex k → c'.acctOrEmpty k = c.acctOrEmpty k
  bystanders : ∀ k, PortfolioOf c pid dex k → k ∉ holders → c'.acctOrEmpty k = c.acctOrEmpty k
  owners : ∀ k, PortfolioOf c pid dex k → (portfolioAt c' k).owner = (portfolioAt c k).owner

/-- No position of `p` is open, and no money is locked for one. -/
def Flat (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, l.side = SIDE_FLAT ∧ l.lockedMm = 0

theorem unsigned_trans {pid : Pubkey} {a b d : Chain} {n m : Nat} (x : Unsigned pid a n b) (y : Unsigned pid b m d) :
    Unsigned pid a (n + m) d := by
  induction x with
  | done _ => rwa [Nat.zero_add]
  | step call mine nobody ok _ ih =>
    rw [Nat.add_right_comm]
    exact .step call mine nobody ok (ih y)

theorem Way.trans {a b d : Chain} {pid dex : Pubkey} {holders : List Pubkey} (x : Way a b pid dex holders)
    (y : Way b d pid dex holders) : Way a d pid dex holders where
  slot := y.slot.trans x.slot
  markets k := (y.markets k).trans (x.markets k)
  portfolios k := (y.portfolios k).trans (x.portfolios k)
  apart k m p := (y.apart k (mt (x.markets k).mp m) (mt (x.portfolios k).mp p)).trans (x.apart k m p)
  bystanders k p out := (y.bystanders k ((x.portfolios k).mpr p) out).trans (x.bystanders k p out)
  owners k p := (y.owners k ((x.portfolios k).mpr p)).trans (x.owners k p)

/-! ### Step 1: wind down every market that is not resolved

One Op 14 for each dead market that is still active. Only the status of the market changes. -/

theorem wind_call {c : Chain} {pid dex vault m : Pubkey} (ready : Proofs.Exit.Ready c pid dex vault)
    (is : MarketOf c pid dex m) (active : (marketAt c m).status = STATUS_ACTIVE)
    (stale : (marketAt c m).lastOracleSlot.toNat + (marketAt c m).maxStaleness.toNat < c.slot.toNat) :
    ∃ c', Unsigned pid c 1 c' ∧ Proofs.Exit.Ready c' pid dex vault ∧ c'.slot = c.slot ∧ MarketOf c' pid dex m ∧
      marketAt c' m = { marketAt c m with status := STATUS_WINDDOWN, windDownSlot := c.slot } ∧
      ∀ k, k ≠ m → c'.acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨d, rfl, rfl, nobody, ok, ready', slot, is', now, only⟩ := Proofs.Exit.windDown ready is active stale
  exact ⟨d.after, Proofs.Exit.of_call Percolator.Core.itself d nobody ok (.done _), ready', slot, is', now, only⟩

theorem one_ne {c : Chain} {pid dex m k : Pubkey} (was : MarketOf c pid dex m) (p : PortfolioOf c pid dex k) : k ≠ m := by
  have hm : Rec.Market.marker ≠ Rec.Portfolio.marker :=
    by
    simp_all only [MarketOf, Rec.Market.size, UInt64.reduceToNat, PortfolioOf,
      Rec.Portfolio.accountSize, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      ne_eq]
    obtain ⟨left, right⟩ := was
    obtain ⟨left_1, right_1⟩ := p
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right_1⟩ := right_1
    subst left right
    decide
  simp_all only [MarketOf, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
    Nat.add_mod_mod, ne_eq]
  apply Not.intro
  intro a
  simp_all only
theorem one_kept {c d : Chain} {pid dex m : Pubkey} (slot : d.slot = c.slot) (was : MarketOf c pid dex m) (now : MarketOf d pid dex m) (only : ∀ k, k ≠ m → d.acctOrEmpty k = c.acctOrEmpty k) : Exit.Kept c d pid dex := by
  have h_use :
    ∀ {x_0 x_1 : Pubkey},
      (∀ (k : Pubkey), ¬k ∈ [m] → d.acctOrEmpty k = c.acctOrEmpty k) →
        (∀ (k : Pubkey),
            k ∈ [m] →
              MarketOf c x_0 x_1 k ∧ MarketOf d x_0 x_1 k ∨
                PortfolioOf c x_0 x_1 k ∧
                  PortfolioOf d x_0 x_1 k ∧
                    (portfolioAt d k).owner = (portfolioAt c k).owner ∧
                      ∀ (l' : Rec.Leg),
                        l' ∈ positions d k →
                          ∃ (l : Rec.Leg), l ∈ positions c k ∧ l.market = l'.market) →
          Exit.Kept c d x_0 x_1 :=
    Exit.Kept.of_mine (mine := [m]) slot
  simp_all only [ne_eq, not_false_eq_true, implies_true, forall_eq, forall_const, List.mem_cons,
    List.not_mem_nil, or_false, true_or, and_self]
theorem one_port {c d : Chain} {pid dex m k : Pubkey} (was : MarketOf c pid dex m) (only : ∀ k, k ≠ m → d.acctOrEmpty k = c.acctOrEmpty k) (p : PortfolioOf c pid dex k) : d.acctOrEmpty k = c.acctOrEmpty k := by
  have ne : k ≠ m := by
    have h_use := one_ne was p
    simp_all only [ne_eq, not_false_eq_true]
  simp_all only [ne_eq, not_false_eq_true]

/-- A change to one market only keeps `Way`. -/
theorem way_one {c c' : Chain} {pid dex m : Pubkey} {holders : List Pubkey} (slot : c'.slot = c.slot)
    (was : MarketOf c pid dex m) (now : MarketOf c' pid dex m)
    (only : ∀ k, k ≠ m → c'.acctOrEmpty k = c.acctOrEmpty k) :
    Way c c' pid dex holders ∧ ∀ k, PortfolioOf c pid dex k → c'.acctOrEmpty k = c.acctOrEmpty k := by
  have fwd := one_kept slot was now only
  apply And.intro
  · constructor
    · simp_all only
    · intro k
      with_reducible refine (fwd).market _
    · intro k
      with_reducible refine (fwd).portfolio _
    · grind
    · intro k a a_1
      have fwd_1 := one_port was only a
      simp_all only
    · intro k a
      with_reducible refine (fwd).owner _ ?_
      simp_all only
  · intro k a
    have fwd_1 := one_port was only a
    simp_all only

theorem way_refl {c : Chain} {pid dex : Pubkey} {holders : List Pubkey} : Way c c pid dex holders :=
  ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem wind_active {c : Chain} {pid dex vault m : Pubkey} {holders : List Pubkey}
    (ready : Proofs.Exit.Ready c pid dex vault) (over : MarketOf c pid dex m)
    (hs : (marketAt c m).status = STATUS_ACTIVE ∧
      (marketAt c m).lastOracleSlot.toNat + (marketAt c m).maxStaleness.toNat < c.slot.toNat) :
    ∃ n c', n ≤ 1 ∧ Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex vault ∧ Way c c' pid dex holders ∧
      (∀ k, PortfolioOf c pid dex k → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
      (∀ k, k ≠ m → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
      marketAt c' m = { marketAt c m with
        status := if (marketAt c m).status = STATUS_RESOLVED then STATUS_RESOLVED else STATUS_WINDDOWN
        windDownSlot := if (marketAt c m).status = STATUS_ACTIVE then c.slot else (marketAt c m).windDownSlot } := by
  obtain ⟨c', run, ready', slot, is', now, only⟩ := wind_call ready over hs.1 hs.2
  obtain ⟨way, ports⟩ := way_one (holders := holders) slot over is' only
  refine ⟨1, c', Nat.le_refl _, run, ready', way, ports, only, now.trans ?_⟩
  rw [hs.1, ite_eq_right (by decide : STATUS_ACTIVE ≠ STATUS_RESOLVED), ite_eq_left rfl]

/-- A market that is resolved or winding down already needs no call. -/
theorem status_kept (m : Rec.Market) (h : m.status = STATUS_RESOLVED ∨ m.status = STATUS_WINDDOWN)
    (now : UInt64) :
    m = { m with status := if m.status = STATUS_RESOLVED then STATUS_RESOLVED else STATUS_WINDDOWN
                 windDownSlot := if m.status = STATUS_ACTIVE then now else m.windDownSlot } := by
  have differ : STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
  have idle : STATUS_RESOLVED ≠ STATUS_ACTIVE := by decide
  have down : STATUS_WINDDOWN ≠ STATUS_ACTIVE := by decide
  obtain h | h := h
  · rw [ite_eq_left h, ite_eq_right (h ▸ idle), ← h]
  · rw [ite_eq_right (h ▸ differ), ite_eq_right (h ▸ down), ← h]

/-- One market, at most one call. -/
theorem wind_mkt {c : Chain} {pid dex vault m : Pubkey} {holders : List Pubkey}
    (ready : Proofs.Exit.Ready c pid dex vault)
    (over : MarketOf c pid dex m ∧ ((marketAt c m).status = STATUS_RESOLVED ∨ (marketAt c m).status = STATUS_WINDDOWN ∨
      ((marketAt c m).status = STATUS_ACTIVE ∧
        (marketAt c m).lastOracleSlot.toNat + (marketAt c m).maxStaleness.toNat < c.slot.toNat))) :
    ∃ n c', n ≤ 1 ∧ Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex vault ∧ Way c c' pid dex holders ∧
      (∀ k, PortfolioOf c pid dex k → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
      (∀ k, k ≠ m → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
      marketAt c' m = { marketAt c m with
        status := if (marketAt c m).status = STATUS_RESOLVED then STATUS_RESOLVED else STATUS_WINDDOWN
        windDownSlot := if (marketAt c m).status = STATUS_ACTIVE then c.slot else (marketAt c m).windDownSlot } := by
  obtain ⟨is, st | st | st⟩ := over
  · exact ⟨0, c, Nat.zero_le _, .done _, ready, way_refl, fun _ _ => rfl, fun _ _ => rfl, status_kept _ (.inl st) _⟩
  · exact ⟨0, c, Nat.zero_le _, .done _, ready, way_refl, fun _ _ => rfl, fun _ _ => rfl, status_kept _ (.inr st) _⟩
  · exact wind_active ready is st

theorem mkt_eq {c d : Chain} {m : Pubkey} (h : d.acctOrEmpty m = c.acctOrEmpty m) : marketAt d m = marketAt c m := by
  simp_all only [marketAt]

theorem over_keep {c d : Chain} {pid dex m : Pubkey} (hs : d.slot = c.slot) (h : d.acctOrEmpty m = c.acctOrEmpty m)
    (over : MarketOf c pid dex m ∧ ((marketAt c m).status = STATUS_RESOLVED ∨ (marketAt c m).status = STATUS_WINDDOWN ∨
      ((marketAt c m).status = STATUS_ACTIVE ∧ (marketAt c m).lastOracleSlot.toNat + (marketAt c m).maxStaleness.toNat < c.slot.toNat))) :
    MarketOf d pid dex m ∧ ((marketAt d m).status = STATUS_RESOLVED ∨ (marketAt d m).status = STATUS_WINDDOWN ∨
      ((marketAt d m).status = STATUS_ACTIVE ∧ (marketAt d m).lastOracleSlot.toNat + (marketAt d m).maxStaleness.toNat < d.slot.toNat)) := by
  have fwd := mkt_eq h
  simp_all only [MarketOf, and_self]

/-- The markets one after the other. -/
theorem wind_list {pid dex vault : Pubkey} {holders : List Pubkey} : ∀ (l : List Pubkey) {c : Chain}, l.Nodup →
    Proofs.Exit.Ready c pid dex vault →
    (∀ m ∈ l, MarketOf c pid dex m ∧ ((marketAt c m).status = STATUS_RESOLVED ∨ (marketAt c m).status = STATUS_WINDDOWN ∨
      ((marketAt c m).status = STATUS_ACTIVE ∧
        (marketAt c m).lastOracleSlot.toNat + (marketAt c m).maxStaleness.toNat < c.slot.toNat))) →
    ∃ n c', n ≤ l.length ∧ Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex vault ∧ Way c c' pid dex holders ∧
      (∀ k, PortfolioOf c pid dex k → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
      (∀ k, k ∉ l → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
      ∀ m ∈ l, marketAt c' m = { marketAt c m with
        status := if (marketAt c m).status = STATUS_RESOLVED then STATUS_RESOLVED else STATUS_WINDDOWN
        windDownSlot := if (marketAt c m).status = STATUS_ACTIVE then c.slot else (marketAt c m).windDownSlot } := by
  intro l
  induction l with
  | nil =>
    intro c _ ready _
    exact ⟨0, c, Nat.le_refl _, .done _, ready,
      way_refl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
  | cons head tail ih =>
    intro c nodup ready each
    obtain ⟨hd, nodup'⟩ := List.nodup_cons.mp nodup
    obtain ⟨n1, c1, h1, u1, r1, w1, p1, o1, mh⟩ :=
      wind_mkt (holders := holders) ready (each head List.mem_cons_self)
    have each' := fun m (hm : m ∈ tail) =>
      over_keep w1.slot (o1 m (fun h => hd (h ▸ hm))) (each m (List.mem_cons_of_mem _ hm))
    obtain ⟨n2, c2, h2, u2, r2, w2, p2, o2, m2⟩ := ih nodup' r1 each'
    refine ⟨n1 + n2, c2, Nat.add_comm n1 n2 ▸ Nat.add_le_add h2 h1, unsigned_trans u1 u2, r2, w1.trans w2,
      fun k is => (p2 k ((w1.portfolios k).mpr is)).trans (p1 k is), fun k out => ?_, fun m member => ?_⟩
    · obtain ⟨not_head, not_tail⟩ := not_or.mp (mt List.mem_cons.mpr out)
      exact (o2 k not_tail).trans (o1 k not_head)
    · rcases List.mem_cons.mp member with rfl | there
      · rw [mkt_eq (o2 _ hd), mh]
      · have other : m ≠ head := fun same => hd (same ▸ there)
        rw [m2 m there, mkt_eq (o1 m other), w1.slot]

theorem wind_all {c : Chain} {pid dex : Pubkey} {dep : Deployment} {markets holders : List Pubkey}
    (ready : Proofs.Exit.Ready c pid dex (vaultOf c dex)) (there : DexOf c pid dex) (same : pid = dep.progId)
    (over : AllOver dep c dex markets) :
    ∃ n c', n ≤ markets.length ∧ Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex (vaultOf c dex) ∧
      Way c c' pid dex holders ∧ (∀ k, PortfolioOf c pid dex k → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
      ∀ m ∈ markets, marketAt c' m = { marketAt c m with
        status := if (marketAt c m).status = STATUS_RESOLVED then STATUS_RESOLVED else STATUS_WINDDOWN
        windDownSlot := if (marketAt c m).status = STATUS_ACTIVE then c.slot else (marketAt c m).windDownSlot } := by
  subst same
  have each : ∀ m ∈ markets, MarketOf c dep.progId dex m ∧
      ((marketAt c m).status = STATUS_RESOLVED ∨ (marketAt c m).status = STATUS_WINDDOWN ∨
        ((marketAt c m).status = STATUS_ACTIVE ∧
          (marketAt c m).lastOracleSlot.toNat + (marketAt c m).maxStaleness.toNat < c.slot.toNat)) := by
    intro m mem
    rcases over.2 m mem with ⟨_, _, _, _, _, is, status⟩ | ⟨is, resolved⟩
    · exact ⟨is, .inr status⟩
    · exact ⟨is, .inl resolved⟩
  obtain ⟨n, c', le, run, ready', way, ports, -, moved⟩ := wind_list markets over.1 ready each
  exact ⟨n, c', le, run, ready', way, ports, moved⟩

end Percolator.Core.Proofs.EverybodyOutDex

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.EverybodyOutDex."
