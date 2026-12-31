import Percolator.Core.Proofs.EverybodyOutDexClose

/-! # A whole DEX closes: every market resolves and every gain is claimed

Steps 3 and 4 of `EverybodyOutDex.lean` (percolator-lean#442). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOutDex
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exit
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Proofs.Exit (writable)
open Percolator.Core.Audit.Exact
open ConstructiveChainAuto

/-! ### Step 3: resolve every market

One Op 16 per winding market. No position in it is open, so it has no contracts and no units. With no gain owed, Op 16
also hands the pool on; the ratio is fixed before that. -/

private theorem resolve_list {c : Chain} {pid dex vault : Pubkey} {markets holders : List Pubkey}
    (ready : Proofs.Exit.Ready c pid dex vault) (there : DexOf c pid dex) (once : markets.Nodup)
    (over : ∀ m ∈ markets, MarketOf c pid dex m ∧
      ((marketAt c m).status = STATUS_WINDDOWN ∨ (marketAt c m).status = STATUS_RESOLVED))
    (flat : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ positions c p, l.market ∈ markets → l.side = SIDE_FLAT)
    (dated : ∀ m ∈ markets, (marketAt c m).status = STATUS_WINDDOWN → (marketAt c m).windDownSlot < c.slot) :
    ∃ n c', n ≤ markets.length ∧ Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex vault ∧
      Way c c' pid dex holders ∧ (∀ k, PortfolioOf c pid dex k → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
      (∀ k, k ∉ markets → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
      ∀ m ∈ markets, (marketAt c' m).status = STATUS_RESOLVED ∧
        ((marketAt c m).status = STATUS_RESOLVED → marketAt c' m = marketAt c m) ∧
        ((marketAt c m).status = STATUS_WINDDOWN →
          (marketAt c' m).resolvedDen = (marketAt c m).totalPosPnl ∧
          (marketAt c' m).resolvedNum = min (marketAt c m).realizedPool (marketAt c m).totalPosPnl) := by
  induction markets generalizing c with
  | nil =>
    refine ⟨0, c, Nat.le_refl _, .done _, ready, ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ x => absurd x List.not_mem_nil⟩
  | cons m rest ih =>
    have out : m ∉ rest := (List.nodup_cons.mp once).1
    have isM := (over m List.mem_cons_self).1
    have notPfl : ∀ a : Chain, MarketOf a pid dex m → ∀ b : Chain, b = a → ¬ PortfolioOf a pid dex m := by
      intro a x _ _ q
      have size : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
      exact size (x.2.1.symm.trans q.2.1)
    -- the first market: nothing to do, or one Op 16
    have first : ∃ n c₁, n ≤ 1 ∧ Unsigned pid c n c₁ ∧ Proofs.Exit.Ready c₁ pid dex vault ∧ c₁.slot = c.slot ∧
        MarketOf c₁ pid dex m ∧ (∀ k, k ≠ m → c₁.acctOrEmpty k = c.acctOrEmpty k) ∧
        (marketAt c₁ m).status = STATUS_RESOLVED ∧
        ((marketAt c m).status = STATUS_RESOLVED → marketAt c₁ m = marketAt c m) ∧
        ((marketAt c m).status = STATUS_WINDDOWN →
          (marketAt c₁ m).resolvedDen = (marketAt c m).totalPosPnl ∧
          (marketAt c₁ m).resolvedNum = min (marketAt c m).realizedPool (marketAt c m).totalPosPnl) := by
      rcases (over m List.mem_cons_self).2 with winding | done
      · obtain ⟨ps, -, -, every, -⟩ := ready.exact.1
        have all : ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = m) → p ∈ ps :=
          fun p isP ⟨l, has, _⟩ => every p isP (List.ne_nil_of_mem has)
        obtain ⟨d, rfl, rfl, nobody, ok, ready', is', resolved, -, ⟨num, den⟩, others⟩ :=
          Proofs.Exit.resolve ready isM winding (dated m List.mem_cons_self winding) ps
            all
            (fun p isP l has here => flat p isP l has (here ▸ List.mem_cons_self))
        refine ⟨1, d.after, Nat.le_refl _, unsigned_one_resolve d rfl rfl nobody ok, ready',
          Proofs.Exit.slot_after d ok, is', others, resolved, fun x => ?_, fun _ => ⟨den, num⟩⟩
        exact absurd (winding.symm.trans x) (by decide)
      · refine ⟨0, c, Nat.zero_le _, .done _, ready, rfl, isM, fun _ _ => rfl, done, fun _ => rfl, fun x => ?_⟩
        exact absurd (done.symm.trans x) (by decide)
    obtain ⟨n₁, c₁, few₁, path₁, ready₁, slot₁, isM₁, same, resolved₁, kept₁, ratio₁⟩ := first
    have noP : ¬ PortfolioOf c pid dex m := notPfl c isM c rfl
    have noP₁ : ¬ PortfolioOf c₁ pid dex m := notPfl c₁ isM₁ c₁ rfl
    have markets₁ : ∀ k, MarketOf c₁ pid dex k ↔ MarketOf c pid dex k := fun k => by
      by_cases h : k = m
      · subst h
        exact ⟨fun _ => isM, fun _ => isM₁⟩
      · have rec_ : marketAt c₁ k = marketAt c k := by
          unfold marketAt
          rw [same k h]
        unfold MarketOf
        rw [same k h, rec_]
    have portfolios₁ : ∀ k, PortfolioOf c₁ pid dex k ↔ PortfolioOf c pid dex k := fun k => by
      by_cases h : k = m
      · subst h
        exact ⟨fun x => absurd x noP₁, fun x => absurd x noP⟩
      · have rec_ : portfolioAt c₁ k = portfolioAt c k := by
          unfold portfolioAt
          rw [same k h]
        unfold PortfolioOf
        rw [same k h, rec_]
    have pfl : ∀ k, PortfolioOf c pid dex k → c₁.acctOrEmpty k = c.acctOrEmpty k :=
      fun k x => same k (fun e => noP (e ▸ x))
    have way₁ : Way c c₁ pid dex holders :=
      ⟨slot₁, markets₁, portfolios₁, fun k no _ => same k (fun e => no (e ▸ isM)), fun k x _ => pfl k x,
        fun k x => by
          unfold portfolioAt
          rw [pfl k x]⟩
    have dex₁ : DexOf c₁ pid dex := by
      have ne : dex ≠ m := fun e => by
        have size : Rec.Dex.size.toNat ≠ Rec.Market.size.toNat := by decide
        have at_ := isM
        rw [← e] at at_
        exact size (there.2.1.symm.trans at_.2.1)
      unfold DexOf at there ⊢
      rw [same dex ne]
      exact there
    have market₁ : ∀ x ∈ rest, marketAt c₁ x = marketAt c x := fun x member => by
      unfold marketAt
      rw [same x (fun e => out (e ▸ member))]
    obtain ⟨n₂, c₂, few₂, path₂, ready₂, way₂, pfl₂, others₂, each₂⟩ :=
      ih ready₁ dex₁ (List.nodup_cons.mp once).2
        (fun x member => by
          rw [market₁ x member, markets₁]
          exact over x (List.mem_cons_of_mem _ member))
        (fun p isP l has inside => by
          have old := (portfolios₁ p).mp isP
          have legs : positions c₁ p = positions c p := by
            unfold positions
            rw [pfl p old]
          exact flat p old l (legs ▸ has) (List.mem_cons_of_mem _ inside))
        (fun x member winding => by
          rw [market₁ x member] at winding ⊢
          rw [slot₁]
          exact dated x (List.mem_cons_of_mem _ member) winding)
    have first₂ : marketAt c₂ m = marketAt c₁ m := by
      unfold marketAt
      rw [others₂ m out]
    refine ⟨n₁ + n₂, c₂, by simp only [List.length_cons]; omega, unsigned_trans path₁ path₂, ready₂,
      way₁.trans way₂, fun k x => (pfl₂ k ((portfolios₁ k).mpr x)).trans (pfl k x), fun k no => ?_, fun x member => ?_⟩
    · rw [List.mem_cons, not_or] at no
      exact (others₂ k no.2).trans (same k no.1)
    rcases List.mem_cons.mp member with rfl | member
    · rw [first₂]
      exact ⟨resolved₁, kept₁, ratio₁⟩
    · have := each₂ x member
      rw [market₁ x member] at this
      exact this

/-- One Op 16 per winding market. -/
theorem resolve_all {c : Chain} {pid dex vault : Pubkey} {markets holders : List Pubkey}
    (ready : Proofs.Exit.Ready c pid dex vault) (there : DexOf c pid dex) (once : markets.Nodup)
    (over : ∀ m ∈ markets, MarketOf c pid dex m ∧
      ((marketAt c m).status = STATUS_WINDDOWN ∨ (marketAt c m).status = STATUS_RESOLVED))
    (flat : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ positions c p, l.market ∈ markets → l.side = SIDE_FLAT)
    (dated : ∀ m ∈ markets, (marketAt c m).status = STATUS_WINDDOWN → (marketAt c m).windDownSlot < c.slot) :
    ∃ n c', n ≤ markets.length ∧ Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex vault ∧
      Way c c' pid dex holders ∧ (∀ k, PortfolioOf c pid dex k → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
      ∀ m ∈ markets, (marketAt c' m).status = STATUS_RESOLVED ∧
        ((marketAt c m).status = STATUS_RESOLVED → marketAt c' m = marketAt c m) ∧
        ((marketAt c m).status = STATUS_WINDDOWN →
          (marketAt c' m).resolvedDen = (marketAt c m).totalPosPnl ∧
          (marketAt c' m).resolvedNum = min (marketAt c m).realizedPool (marketAt c m).totalPosPnl) := by
  obtain ⟨n, c', few, path, ready', way, pfl, -, each⟩ :=
    resolve_list (holders := holders) ready there once over flat dated
  exact ⟨n, c', few, path, ready', way, pfl, each⟩

/-! ### Step 4: every gain is claimed

One Op 17 per flat position, at most 8 per holder. A resolved market can pay every gain at its ratio, also after other
claims. A portfolio has one position per market, so paying by position and by market is the same. -/

/-- No position of `p` in `m`: no unpaid gain there. -/
theorem claim_gain_none {c : Chain} {m p : Pubkey} (none : ∀ x ∈ positions c p, x.market ≠ m) :
    gainKept c m p = 0 := by
  unfold gainKept
  rw [List.filter_eq_nil_iff.mpr (fun x member => by simpa using none x member)]
  rfl

/-- The same positions of `p` in `k`, the same unpaid gain there. -/
theorem claim_gain_same {c c' : Chain} {pid dex k p : Pubkey} (sane : Sane c pid dex) (sane' : Sane c' pid dex)
    (is : MarketOf c pid dex k) (is' : MarketOf c' pid dex k) (isP : PortfolioOf c pid dex p)
    (isP' : PortfolioOf c' pid dex p)
    (same : ∀ x, x.market = k → (x ∈ positions c' p ↔ x ∈ positions c p)) :
    gainKept c' k p = gainKept c k p := by
  by_cases held : ∃ l ∈ positions c p, l.market = k
  · obtain ⟨l, has, here⟩ := held
    unfold gainKept
    rw [Exit.one_here sane is isP has here,
      Exit.one_here sane' is' isP' ((same l here).mpr has) here]
  · rw [claim_gain_none (fun x member at_ => held ⟨x, member, at_⟩),
      claim_gain_none (fun x member at_ => held ⟨x, (same x at_).mp member, at_⟩)]

/-- `Proofs.Exit.Kept` gives `Way`, if the portfolios outside `holders` stay. Its fields are those of `Kept`. -/
theorem claim_way {c c' : Chain} {pid dex : Pubkey} {holders : List Pubkey} (kept : Proofs.Exit.Kept c c' pid dex)
    (stay : ∀ q, PortfolioOf c pid dex q → q ∉ holders → c'.acctOrEmpty q = c.acctOrEmpty q) :
    Way c c' pid dex holders := by
  have h_use := kept.slot
  have h_use_1 := kept.market
  have h_use_2 := kept.portfolio
  have h_use_3 := kept.others
  have h_use_4 := kept.owner
  have h_lem := @Way.mk
  simp_all only [not_false_eq_true, implies_true]

theorem claim_unsigned (d : Resolve.ClaimCall) (h3 : d.sg = []) (h4 : Attempt.ok d) :
    Unsigned d.pid d.c 1 (Attempt.after d) := by
  have h_use := fun (x_0 : d.sg = []) =>
    Exit.of_call itself d x_0 h4 (Unsigned.done (Attempt.after d))
  simp_all only [Nat.zero_add]

/-- One Op 17. -/
theorem claim_step {c : Chain} {pid dex vault m p : Pubkey} (ready : Proofs.Exit.Ready c pid dex vault)
    (is : MarketOf c pid dex m) (resolved : (marketAt c m).status = STATUS_RESOLVED)
    (isP : PortfolioOf c pid dex p) {l : Rec.Leg} (has : l ∈ positions c p) (here : l.market = m)
    (flat : l.side = SIDE_FLAT) (free : l.lockedMm = 0) :
    ∃ c', Unsigned pid c 1 c' ∧ Proofs.Exit.Ready c' pid dex vault ∧ Proofs.Exit.Kept c c' pid dex ∧
      (∀ x, x ∈ positions c' p ↔ x ∈ positions c p ∧ x.market ≠ m) ∧
      (∀ k, k ≠ m → k ≠ p → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
      (marketAt c' m).status = STATUS_RESOLVED ∧
      (marketAt c' m).resolvedNum = (marketAt c m).resolvedNum ∧
      (marketAt c' m).resolvedDen = (marketAt c m).resolvedDen ∧
      Headline.money c' p = Headline.money c p +
        gainKept c m p * (marketAt c m).resolvedNum.toNat / (marketAt c m).resolvedDen.toNat := by
  grind [Proofs.Exit.claim, claim_unsigned]

theorem nil_filter_active (d : ByteArray) (h : ∀ (a : Nat), a < 8 → (positionIn d a).active = 0) : List.filter (fun (x : Rec.Leg) => !decide (x.active = 0)) (List.map (positionIn d) (List.range 8)) = [] := by
  simp_all only [List.filter_eq_nil_iff, implies_true, List.mem_map, List.mem_range,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Decidable.not_not,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
theorem sum_nil_legs (f : Rec.Leg → UInt64) : PortfolioText.Call.sum (fun (l : Rec.Leg) => (f l).toNat) [] = 0 := by
  simp_all only [PortfolioText.Call.sum, List.map_nil, List.sum_nil]

theorem sum_helper (c : Chain) (p : Pubkey) (none : ∀ (a : Nat), a < 8 → (positionIn (c.acctOrEmpty p).data a).active = 0) : PortfolioText.Call.sum (fun (l : Rec.Leg) => l.lockedMm.toNat) (List.filter (fun (x : Rec.Leg) => !decide (x.active = 0)) (List.map (positionIn (c.acctOrEmpty p).data) (List.range 8))) = 0 := by
  have h_use := Eq.trans (congrArg _ (nil_filter_active _ none)) (sum_nil_legs Rec.Leg.lockedMm)
  simp_all only

theorem sumOf_locked_nil {c : Chain} {p : Pubkey} (none : positions c p = []) :
    sumOf Rec.Leg.lockedMm (c.acctOrEmpty p).data = 0 := by
  have h_lem := @PortfolioThen.active_sum
  have h_lem_1 := @sum_helper
  simp_all only [positions, ne_eq, decide_not, List.filter_eq_nil_iff, List.mem_map, List.mem_range,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Decidable.not_not,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, implies_true]

theorem uint64_eq_zero_of_toNat_zero (x : UInt64) (h : x.toNat = 0) : x = 0 := by
  grind

/-- Without positions nothing is locked. -/
theorem claim_nothing_locked {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex)
    (isP : PortfolioOf c pid dex p) (none : positions c p = []) : (portfolioAt c p).totalLockedMm = 0 := by
  have h_use := (sane.2.1 p isP).1.1
  have hz : sumOf Rec.Leg.lockedMm (c.acctOrEmpty p).data = 0 :=
    by
    have h_lem := @sumOf_locked_nil
    simp_all only
  have h_lem := @uint64_eq_zero_of_toNat_zero
  simp_all only [portfolioAt, UInt64.toNat_zero]

theorem filter_map_range_le (f : Rec.Leg → Bool) (g : Nat → Rec.Leg) : (List.filter f (List.map g (List.range 8))).length ≤ 8 := by
  grind

theorem positions_length_le (c : Chain) (p : Pubkey) : (positions c p).length ≤ 8 := by
  have h_lem := @filter_map_range_le
  simp_all only [positions, ne_eq, decide_not]

theorem held_filter_sub (c : Chain) (p : Pubkey) (markets : List Pubkey) :
    (markets.filter fun m => (positions c p).any fun l => decide (l.market = m)) ⊆ (positions c p).map Rec.Leg.market := by
  (grind [])

theorem nodup_sub_len {α : Type} [DecidableEq α] : ∀ (l M : List α), l.Nodup → (∀ x ∈ l, x ∈ M) → l.length ≤ M.length := by
  intro l M _ _
  set_option tactic.hygienic false in induction l generalizing M
  ·
    simp_all only [List.nodup_nil, List.not_mem_nil, false_implies, implies_true, List.length_nil,
      Nat.zero_le]
  · have h_lem := @List.length_erase_of_mem.{0}
    (grind [List.length_erase_of_mem, List.nodup_cons])

theorem held_filter_length (c : Chain) (p : Pubkey) (markets : List Pubkey) (once : markets.Nodup) :
    (markets.filter fun m => (positions c p).any fun l => decide (l.market = m)).length ≤ (positions c p).length := by
  exact Nat.le_trans (nodup_sub_len _ _ (once.filter _) (held_filter_sub c p markets))
    (Nat.le_of_eq (List.length_map _))

/-- At most 8 markets of a list without repeats hold a position of `p`. -/
theorem claim_held_le (c : Chain) (p : Pubkey) (markets : List Pubkey) (once : markets.Nodup) :
    (markets.filter fun m => (positions c p).any fun l => decide (l.market = m)).length ≤ 8 := by
  have fwd := held_filter_length c p markets once
  (grind [held_filter_length, positions_length_le])

theorem claim_all {c : Chain} {pid dex vault : Pubkey} {markets holders : List Pubkey}
    (ready : Proofs.Exit.Ready c pid dex vault) (there : DexOf c pid dex) (once : holders.Nodup)
    (apart : markets.Nodup) (are : ∀ p ∈ holders, PortfolioOf c pid dex p)
    (all : ∀ p, PortfolioOf c pid dex p → positions c p ≠ [] → p ∈ holders)
    (over : ∀ m ∈ markets, MarketOf c pid dex m ∧ (marketAt c m).status = STATUS_RESOLVED)
    (inside : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market ∈ markets) (flat : ∀ p ∈ holders, Flat c p) :
    ∃ n c', n ≤ 8 * holders.length ∧ Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex vault ∧
      Way c c' pid dex holders ∧
      (∀ p ∈ holders, positions c' p = [] ∧ (portfolioAt c' p).totalLockedMm = 0 ∧
        Headline.money c p + (markets.map fun m =>
          gainKept c m p * (marketAt c m).resolvedNum.toNat / (marketAt c m).resolvedDen.toNat).sum ≤
            Headline.money c' p) ∧
      ∀ m ∈ markets, (marketAt c' m).status = STATUS_RESOLVED ∧
        (marketAt c' m).resolvedNum = (marketAt c m).resolvedNum ∧
        (marketAt c' m).resolvedDen = (marketAt c m).resolvedDen := by
  have _ := there
  have _ := all
  -- one holder, one market after the other
  have one : ∀ p ∈ holders, ∀ (ms : List Pubkey), ms.Nodup → ∀ {c : Chain}, Proofs.Exit.Ready c pid dex vault →
      PortfolioOf c pid dex p → Flat c p →
      (∀ m ∈ ms, MarketOf c pid dex m ∧ (marketAt c m).status = STATUS_RESOLVED) →
      ∃ n c', n ≤ (ms.filter fun m => (positions c p).any fun l => decide (l.market = m)).length ∧
        Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex vault ∧ Way c c' pid dex holders ∧
        (∀ q, PortfolioOf c pid dex q → q ≠ p → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        (∀ x ∈ positions c' p, x ∈ positions c p ∧ x.market ∉ ms) ∧
        Headline.money c p + (ms.map fun m =>
          gainKept c m p * (marketAt c m).resolvedNum.toNat / (marketAt c m).resolvedDen.toNat).sum =
            Headline.money c' p ∧
        ∀ k, MarketOf c pid dex k → (marketAt c k).status = STATUS_RESOLVED →
          (marketAt c' k).status = STATUS_RESOLVED ∧
          (marketAt c' k).resolvedNum = (marketAt c k).resolvedNum ∧
          (marketAt c' k).resolvedDen = (marketAt c k).resolvedDen := by
    intro p held ms
    induction ms with
    | nil =>
      intro _ c ready _ _ _
      exact ⟨0, c, Nat.le_refl _, .done _, ready, claim_way (.refl ..) (fun _ _ _ => rfl), fun _ _ _ => rfl,
        fun x m => ⟨m, List.not_mem_nil⟩, rfl, fun _ _ r => ⟨r, rfl, rfl⟩⟩
    | cons m rest ih =>
      intro nodup c ready isP flatP over
      obtain ⟨out, nodup⟩ := List.nodup_cons.mp nodup
      obtain ⟨is, resolved⟩ := over m List.mem_cons_self
      by_cases holds : ∃ l ∈ positions c p, l.market = m
      · obtain ⟨l, has, here⟩ := holds
        obtain ⟨c₁, path₁, ready₁, kept₁, legs₁, others₁, resolved₁, num₁, den₁, money₁⟩ :=
          claim_step ready is resolved isP has here (flatP l has).1 (flatP l has).2
        have isP₁ := (kept₁.portfolio p).mpr isP
        have market₁ : ∀ k, MarketOf c pid dex k → k ≠ m → marketAt c₁ k = marketAt c k := fun k isK ne => by
          have np : k ≠ p := fun e => by
            have size : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
            exact size (isK.2.1.symm.trans (e ▸ isP).2.1)
          unfold marketAt
          rw [others₁ k ne np]
        have over₁ : ∀ k ∈ rest, MarketOf c₁ pid dex k ∧ (marketAt c₁ k).status = STATUS_RESOLVED :=
          fun k member => by
            obtain ⟨isK, r⟩ := over k (List.mem_cons_of_mem _ member)
            have ne : k ≠ m := fun e => out (e ▸ member)
            exact ⟨(kept₁.market k).mpr isK, by rw [market₁ k isK ne]; exact r⟩
        obtain ⟨n, c₂, few, path₂, ready₂, way₂, others₂, legs₂, money₂, ratios₂⟩ :=
          ih nodup ready₁ isP₁ (fun x has => flatP x ((legs₁ x).mp has).1) over₁
        have wide : Way c c₁ pid dex holders := claim_way kept₁ (fun q isQ notHeld => by
          have nm : q ≠ m := fun e => by
            have size : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
            exact size (is.2.1.symm.trans (e ▸ isQ).2.1)
          exact others₁ q nm (fun e => notHeld (e ▸ held)))
        have sameHeld : (rest.filter fun k => (positions c₁ p).any fun l => decide (l.market = k)) =
            rest.filter fun k => (positions c p).any fun l => decide (l.market = k) := by
          refine List.filter_congr fun k member => ?_
          have ne : k ≠ m := fun e => out (e ▸ member)
          rw [Bool.eq_iff_iff]
          simp only [List.any_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨x, hx, e⟩
            exact ⟨x, ((legs₁ x).mp hx).1, e⟩
          · rintro ⟨x, hx, e⟩
            exact ⟨x, (legs₁ x).mpr ⟨hx, fun y => ne (e.symm.trans y)⟩, e⟩
        have headHeld : ((positions c p).any fun l => decide (l.market = m)) = true :=
          List.any_eq_true.mpr ⟨l, has, decide_eq_true here⟩
        have sumSame : (rest.map fun k => gainKept c₁ k p * (marketAt c₁ k).resolvedNum.toNat /
              (marketAt c₁ k).resolvedDen.toNat) =
            rest.map fun k => gainKept c k p * (marketAt c k).resolvedNum.toNat /
              (marketAt c k).resolvedDen.toNat := by
          refine List.map_congr_left fun k member => ?_
          have ne : k ≠ m := fun e => out (e ▸ member)
          have isK := (over k (List.mem_cons_of_mem _ member)).1
          have gain : gainKept c₁ k p = gainKept c k p :=
            claim_gain_same ready.sane ready₁.sane isK ((kept₁.market k).mpr isK) isP isP₁ (fun x e => by
              rw [legs₁ x]
              exact ⟨fun h => h.1, fun h => ⟨h, fun y => ne (e.symm.trans y)⟩⟩)
          rw [gain, market₁ k isK ne]
        refine ⟨n + 1, c₂, ?_, unsigned_trans path₁ path₂ |> (Nat.add_comm 1 n ▸ ·), ready₂, wide.trans way₂,
          fun q isQ ne => ?_, fun x has₂ => ?_, ?_, fun k isK r => ?_⟩
        · rw [sameHeld] at few
          rw [List.filter_cons_of_pos (by exact headHeld), List.length_cons]
          omega
        · have nm : q ≠ m := fun e => by
            have size : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
            exact size (is.2.1.symm.trans (e ▸ isQ).2.1)
          exact (others₂ q ((kept₁.portfolio q).mpr isQ) ne).trans (others₁ q nm ne)
        · obtain ⟨h₁, notRest⟩ := legs₂ x has₂
          obtain ⟨h₀, notHead⟩ := (legs₁ x).mp h₁
          exact ⟨h₀, fun y => (List.mem_cons.mp y).elim notHead notRest⟩
        · rw [sumSame] at money₂
          simp only [List.map_cons, List.sum_cons]
          omega
        · have isK₁ := (kept₁.market k).mpr isK
          by_cases e : k = m
          · subst e
            have := ratios₂ k isK₁ resolved₁
            exact ⟨this.1, this.2.1.trans num₁, this.2.2.trans den₁⟩
          · have same := market₁ k isK e
            have := ratios₂ k isK₁ (by rw [same]; exact r)
            rw [same] at this
            exact this
      · have none : ∀ x ∈ positions c p, x.market ≠ m := fun x has e => holds ⟨x, has, e⟩
        obtain ⟨n, c', few, path, ready', way, others, legs, money, ratios⟩ :=
          ih nodup ready isP flatP (fun k member => over k (List.mem_cons_of_mem _ member))
        refine ⟨n, c', ?_, path, ready', way, others, fun x has => ?_, ?_, ratios⟩
        · refine Nat.le_trans few (List.Sublist.length_le (List.Sublist.filter _ (List.sublist_cons_self ..)))
        · obtain ⟨h, notRest⟩ := legs x has
          exact ⟨h, fun y => (List.mem_cons.mp y).elim (none x h) notRest⟩
        · simp only [List.map_cons, List.sum_cons, claim_gain_none none, Nat.zero_mul, Nat.zero_div, Nat.zero_add]
          exact money
  -- all holders, one after the other
  have every : ∀ (todo : List Pubkey), todo.Nodup → (∀ p ∈ todo, p ∈ holders) → ∀ {c : Chain},
      Proofs.Exit.Ready c pid dex vault → (∀ p ∈ todo, PortfolioOf c pid dex p) → (∀ p ∈ todo, Flat c p) →
      (∀ m ∈ markets, MarketOf c pid dex m ∧ (marketAt c m).status = STATUS_RESOLVED) →
      (∀ p ∈ todo, ∀ l ∈ positions c p, l.market ∈ markets) →
      ∃ n c', n ≤ 8 * todo.length ∧ Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex vault ∧
        Way c c' pid dex holders ∧
        (∀ q, PortfolioOf c pid dex q → q ∉ todo → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        (∀ p ∈ todo, positions c' p = [] ∧ Headline.money c p + (markets.map fun m =>
          gainKept c m p * (marketAt c m).resolvedNum.toNat / (marketAt c m).resolvedDen.toNat).sum ≤
            Headline.money c' p) ∧
        ∀ m ∈ markets, (marketAt c' m).status = STATUS_RESOLVED ∧
          (marketAt c' m).resolvedNum = (marketAt c m).resolvedNum ∧
          (marketAt c' m).resolvedDen = (marketAt c m).resolvedDen := by
    intro todo
    induction todo with
    | nil =>
      intro _ _ c ready _ _ over _
      exact ⟨0, c, Nat.le_refl _, .done _, ready, claim_way (.refl ..) (fun _ _ _ => rfl), fun _ _ _ => rfl,
        fun _ x => absurd x List.not_mem_nil, fun m x => ⟨(over m x).2, rfl, rfl⟩⟩
    | cons p rest ih =>
      intro nodup sub c ready are flats over inside
      obtain ⟨out, nodup⟩ := List.nodup_cons.mp nodup
      have isP := are p List.mem_cons_self
      obtain ⟨n₁, c₁, few₁, path₁, ready₁, way₁, others₁, legs₁, money₁, ratios₁⟩ :=
        one p (sub p List.mem_cons_self) markets apart ready isP (flats p List.mem_cons_self) over
      have same : ∀ q ∈ rest, c₁.acctOrEmpty q = c.acctOrEmpty q := fun q member =>
        others₁ q (are q (List.mem_cons_of_mem _ member)) (fun e => out (e ▸ member))
      have over₁ : ∀ m ∈ markets, MarketOf c₁ pid dex m ∧ (marketAt c₁ m).status = STATUS_RESOLVED :=
        fun m member => ⟨(way₁.markets m).mpr (over m member).1,
          (ratios₁ m (over m member).1 (over m member).2).1⟩
      obtain ⟨n₂, c₂, few₂, path₂, ready₂, way₂, others₂, each₂, market₂⟩ :=
        ih nodup (fun q member => sub q (List.mem_cons_of_mem _ member)) ready₁
          (fun q member => (way₁.portfolios q).mpr (are q (List.mem_cons_of_mem _ member)))
          (fun q member x has => flats q (List.mem_cons_of_mem _ member) x
            (positions_same (same q member) ▸ has))
          over₁
          (fun q member x has => inside q (List.mem_cons_of_mem _ member) x
            (positions_same (same q member) ▸ has))
      have stays : c₂.acctOrEmpty p = c₁.acctOrEmpty p := others₂ p ((way₁.portfolios p).mpr isP) out
      refine ⟨n₁ + n₂, c₂, ?_, unsigned_trans path₁ path₂, ready₂, way₁.trans way₂, fun q isQ no => ?_,
        fun q member => ?_, fun m member => ?_⟩
      · have := claim_held_le c p markets apart
        simp only [List.length_cons]
        omega
      · rw [List.mem_cons, not_or] at no
        exact (others₂ q ((way₁.portfolios q).mpr isQ) no.2).trans (others₁ q isQ no.1)
      · rcases List.mem_cons.mp member with rfl | member
        · refine ⟨?_, ?_⟩
          · rw [positions_same stays]
            refine List.eq_nil_iff_forall_not_mem.mpr fun x has => ?_
            obtain ⟨h, no⟩ := legs₁ x has
            exact no (inside q List.mem_cons_self x h)
          · rw [money_same stays]
            omega
        · obtain ⟨gone, money⟩ := each₂ q member
          refine ⟨gone, ?_⟩
          have sumSame : (markets.map fun m => gainKept c₁ m q * (marketAt c₁ m).resolvedNum.toNat /
                (marketAt c₁ m).resolvedDen.toNat) =
              markets.map fun m => gainKept c m q * (marketAt c m).resolvedNum.toNat /
                (marketAt c m).resolvedDen.toNat := by
            refine List.map_congr_left fun m inM => ?_
            have r := ratios₁ m (over m inM).1 (over m inM).2
            rw [kept_same (same q member), r.2.1, r.2.2]
          rw [sumSame, money_same (same q member)] at money
          exact money
      · have r₁ := ratios₁ m (over m member).1 (over m member).2
        have r₂ := market₂ m member
        exact ⟨r₂.1, r₂.2.1.trans r₁.2.1, r₂.2.2.trans r₁.2.2⟩
  obtain ⟨n, c', few, path, ready', way, -, each, market⟩ :=
    every holders once (fun _ h => h) ready are flat over inside
  refine ⟨n, c', few, path, ready', way, fun p held => ?_, market⟩
  obtain ⟨gone, money⟩ := each p held
  exact ⟨gone, claim_nothing_locked ready'.sane ((way.portfolios p).mpr (are p held)) gone, money⟩

end Percolator.Core.Proofs.EverybodyOutDex

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.EverybodyOutDex."
