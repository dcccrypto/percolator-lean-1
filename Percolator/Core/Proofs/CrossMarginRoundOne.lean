import Percolator.Core.Proofs.CrossMarginWorth

/-!
# Cross margin in full (3): one refresh per trader books every price change
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exit (Unsigned)
open Percolator.Core.Audit.PortfolioText (Call)

attribute [local irreducible] openResult positions moved heldIn

/-- Active markets in which every loss fits and the money of the balance is there. -/
def Good (c : Chain) (pid dex : Pubkey) (w : Pubkey → Rat) : Prop :=
  ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
    (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧
      Lent.Owes c pid dex l.market (w l.market)

def SettledAt (c : Chain) (q : Pubkey) : Prop := ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side

/-- What a run of refreshes keeps. -/
structure Kept (c c' : Chain) (pid dex vault : Pubkey) (w : Pubkey → Rat) : Prop where
  ready : Exit.Ready c' pid dex vault
  there : DexOf c' pid dex
  lives : (c'.acctOrEmpty dex).lamports ≠ 0
  numbers : Exit.Numbers c' pid dex
  portfolios : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k
  markets : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k
  idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s
  good : Good c' pid dex w
  stayFwd : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, ∃ l' ∈ positions c' q,
    l'.market = l.market ∧ l'.side = l.side ∧ l'.qty = l.qty ∧ l'.factor = l.factor
  stayBwd : ∀ q, PortfolioOf c pid dex q → ∀ l' ∈ positions c' q, ∃ l ∈ positions c q,
    l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.qty = l'.qty ∧ l.factor = l'.factor

theorem Kept.refl {c : Chain} {pid dex vault : Pubkey} {w : Pubkey → Rat} (ready : Exit.Ready c pid dex vault)
    (there : DexOf c pid dex) (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (good : Good c pid dex w) : Kept c c pid dex vault w :=
  ⟨ready, there, lives, numbers, fun _ => .rfl, fun _ => .rfl, fun _ _ _ => rfl, good,
    fun _ _ l inside => ⟨l, (List.mem_filter.mp inside).1, rfl, rfl, rfl, rfl⟩,
    fun _ _ l inside => ⟨l, inside, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Kept.trans {a b c : Chain} {pid dex vault : Pubkey} {w : Pubkey → Rat} (x : Kept a b pid dex vault w)
    (y : Kept b c pid dex vault w) : Kept a c pid dex vault w := by
  refine ⟨y.ready, y.there, y.lives, y.numbers, fun k => (y.portfolios k).trans (x.portfolios k),
    fun k => (y.markets k).trans (x.markets k),
    fun k m s => (y.idx k ((x.markets k).mpr m) s).trans (x.idx k m s), y.good, fun q is l inside => ?_,
    fun q is l inside => ?_⟩
  · obtain ⟨l1, in1, m1, s1, q1, f1⟩ := x.stayFwd q is l inside
    have side : l1 ∈ sided b q := by
      refine List.mem_filter.mpr ⟨in1, ?_⟩
      rw [s1]
      exact (List.mem_filter.mp inside).2
    obtain ⟨l2, in2, m2, s2, q2, f2⟩ := y.stayFwd q ((x.portfolios q).mpr is) l1 side
    exact ⟨l2, in2, m2.trans m1, s2.trans s1, q2.trans q1, f2.trans f1⟩
  · obtain ⟨l1, in1, i1, m1, s1, q1, f1⟩ := y.stayBwd q ((x.portfolios q).mpr is) l inside
    obtain ⟨l2, in2, i2, m2, s2, q2, f2⟩ := x.stayBwd q is l1 in1
    exact ⟨l2, in2, i2.trans i1, m2.trans m1, s2.trans s1, q2.trans q1, f2.trans f1⟩

/-- What one refresh does to what another portfolio has not paid: nothing. -/
theorem shortBy_eq {c c' : Chain} {l : Rec.Leg}
    (same : index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side) : shortBy c' l = shortBy c l := by
  have x : ∀ owed owed' : Nat,
      (-((l.posPnl.toNat : Int) + PortfolioText.resultOf (marketAt c' l.market) owed' l)).toNat =
      (-((l.posPnl.toNat : Int) + PortfolioText.resultOf (marketAt c l.market) owed l)).toNat := by
    intro owed owed'
    unfold PortfolioText.resultOf
    by_cases flat : l.side = SIDE_FLAT
    · rw [ite_eq_left flat, ite_eq_left flat]
    rw [ite_eq_right flat, ite_eq_right flat, same]
    dsimp only
    generalize (l.qty.toNat : Int) * moved l (index (marketAt c l.market) l.side) /
      (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS) = x
    generalize most = top
    omega
  unfold shortBy booked result
  rw [x (marketAt c l.market).totalPosPnl.toNat (marketAt c' l.market).totalPosPnl.toNat]

/-- Below the cap, what a position has booked does not depend on what its market owes. -/
theorem cap_leg {c : Chain} {pid dex p : Pubkey} {todo : List Pubkey} (sane : Sane c pid dex)
    (isP : PortfolioOf c pid dex p) (member : p ∈ todo) (cap : NoGainCap c pid dex todo) {l : Rec.Leg}
    (inside : l ∈ positions c p) : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := by
  have whole := cap l.market (leg_market sane isP inside)
  have mine : openResult c l ≤ (((positions c p).filter (·.market = l.market)).map (openResult c)).sum :=
    le_sum_of_mem _ (List.mem_filter.mpr ⟨inside, decide_eq_true rfl⟩)
  have one : (((positions c p).filter (·.market = l.market)).map (openResult c)).sum ≤
      heldIn c todo l.market (openResult c) := by
    unfold heldIn
    exact le_sum_of_mem (fun q => (((positions c q).filter (·.market = l.market)).map (openResult c)).sum) member
  omega

theorem booked_eq {c c' : Chain} {pid dex q : Pubkey} (sane : Sane c pid dex) (sane' : Sane c' pid dex)
    (is : PortfolioOf c pid dex q) (is' : PortfolioOf c' pid dex q) (same : c'.acctOrEmpty q = c.acctOrEmpty q)
    {l : Rec.Leg} (idx : index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side)
    (inside : l ∈ positions c q)
    (below : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most)
    (below' : (marketAt c' l.market).totalPosPnl.toNat + openResult c' l ≤ most) :
    booked c' l = booked c l := by
  have held : l.posPnl.toNat ≤ (marketAt c l.market).totalPosPnl.toNat :=
    (Proofs.PortfolioMoney.held sane is inside).1
  have held' : l.posPnl.toNat ≤ (marketAt c' l.market).totalPosPnl.toNat :=
    (Proofs.PortfolioMoney.held sane' is' (by rw [positions_eq_of_acct same]; exact inside)).1
  rw [openResult_eq_of_index idx] at below'
  unfold booked result PortfolioText.resultOf
  unfold openResult rawResult at below below'
  by_cases flat : l.side = SIDE_FLAT
  · rw [ite_eq_left flat, ite_eq_left flat]
  rw [ite_eq_right flat, ite_eq_right flat, idx]
  rw [ite_eq_right flat] at below below'
  dsimp only
  generalize (l.qty.toNat : Int) * moved l (index (marketAt c l.market) l.side) /
    (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS) = x at below below' ⊢
  generalize most = top at below below' ⊢
  omega

theorem booked_sum (c : Chain) : ∀ ls : List Rec.Leg,
    (ls.map fun l => (l.posPnl.toNat : Int) + result c l).sum =
      (ls.map (·.posPnl.toNat)).sum + (ls.map (result c)).sum
  | [] => rfl
  | l :: ls => by
    simp only [List.map_cons, List.sum_cons]
    rw [booked_sum c ls]
    push_cast
    omega

/-- One refresh of a portfolio that pays its own losses. -/
theorem round_one_step {c : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey} {w : Pubkey → Rat}
    (h : Exit.Holder c pid dex vault p) (pays : PaysOwnLosses c p) (notMem : p ∉ rest)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r) (good : Good c pid dex w)
    (cap : NoGainCap c pid dex (p :: rest)) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧ Kept c c' pid dex vault w ∧
      NoGainCap c' pid dex rest ∧ SettledAt c' p ∧
      (money c' p + ((positions c' p).map (·.posPnl.toNat)).sum : Int) = worthNow c p ∧
      (∀ q, q ≠ p → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) := by
  have ok : (refreshCall h).ok := refreshCall_ok h pays
  have none : ∀ l ∈ (refreshCall h).mine, ¬(refreshCall h).Broke l := fun l m => refreshCall_not_broke h pays l m
  have happ : (refreshCall h).Happened := by
    refine ⟨ok, ?_⟩
    rw [refreshCall_c, refreshCall_pid, refreshCall_dex]
    exact h.ready.sane
  have mv := Exit.moved Exit.keepsCounts h (refreshCall h) (.inl rfl) ok (refreshCall_c h) (refreshCall_pid h)
    (refreshCall_dex h) (refreshCall_portfolio h) (refreshCall_keys h) (.inl rfl)
  obtain ⟨ready, move, legs, -⟩ := mv
  have idx := refreshCall_index h ok none
  have holder := h.move ready move h.is
  have done : SettledAt (refreshCall h).after p := fun l inside =>
    (legs l (List.mem_filter.mp inside).1).2 (of_decide_eq_true (List.mem_filter.mp inside).2)
  have bwd := refreshCall_stay_bwd h happ
  have others : ∀ q, q ≠ p → PortfolioOf c pid dex q → positions (refreshCall h).after q = positions c q :=
    fun q ne is => positions_eq_of_acct (move.others q ne is)
  have fits : ∀ k, MarketOf c pid dex k → LossesFit c pid dex k → LossesFit (refreshCall h).after pid dex k := by
    intro k market fit q is l inside here
    by_cases mine : q = p
    · subst mine
      have same := done l inside
      rw [here] at same
      have still : moved l (index (marketAt (refreshCall h).after k) l.side) = 0 := by
        unfold moved
        rw [← same, Int.sub_self, Int.zero_mul, Int.zero_ediv]
        rfl
      rw [still, Int.mul_zero, Int.zero_ediv]
      omega
    · have was := (move.portfolio q).mp is
      rw [sided_eq_of_acct (move.others q mine was)] at inside
      rw [idx k market]
      exact fit q was l inside here
  have good' : Good (refreshCall h).after pid dex w := by
    intro q is l inside
    have was := (move.portfolio q).mp is
    have old : ∃ l0 ∈ positions c q, l0.market = l.market := by
      by_cases mine : q = p
      · subst mine
        obtain ⟨l0, in0, -, same, -⟩ := bwd l inside
        exact ⟨l0, in0, same⟩
      · exact ⟨l, by rw [← others q mine was]; exact inside, rfl⟩
    obtain ⟨l0, in0, same⟩ := old
    obtain ⟨active, fit, owes⟩ := good q was l0 in0
    rw [same] at active fit owes
    have market := same ▸ leg_market h.ready.sane was in0
    have kept := refreshCall_status h ok none l.market market
    refine ⟨kept.trans active, fits _ market fit, ?_⟩
    have := Lent.refresh_owes (refreshCall h) happ dex l.market (w := w l.market)
      (by rw [refreshCall_c, refreshCall_pid]; exact h.ready.sane)
      (by rw [refreshCall_c, refreshCall_pid]; exact fit)
      (by rw [refreshCall_c, refreshCall_pid]; exact owes)
    rwa [refreshCall_pid] at this
  have kept : Kept c (refreshCall h).after pid dex vault w := by
    refine ⟨ready, holder.there, holder.lives, holder.numbered, move.portfolio,
      fun k => ⟨move.back k, fun m => (move.market k m).1⟩, idx, good', fun q is l inside => ?_,
      fun q is l inside => ?_⟩
    · by_cases mine : q = p
      · subst mine
        have fwd := call_positions_stay_fwd (refreshCall h) happ none
        rw [refreshCall_c, refreshCall_portfolio] at fwd
        exact fwd l inside
      · exact ⟨l, by rw [others q mine is]; exact (List.mem_filter.mp inside).1, rfl, rfl, rfl, rfl⟩
    · by_cases mine : q = p
      · subst mine
        exact bwd l inside
      · exact ⟨l, by rw [← others q mine is]; exact inside, rfl, rfl, rfl, rfl, rfl⟩
  have worth : (money (refreshCall h).after p + ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum : Int) =
      worthNow c p := by
    rw [refreshCall_worth h ok none]
    unfold worthNow booked
    rw [booked_sum]
    omega
  exact ⟨_, refreshCall_step h ok, kept, noGainCap_step h ok notMem restAre move idx cap, done, worth, move.others⟩

/-- **Round one.** -/
theorem round_one {pid dex vault : Pubkey} {w : Pubkey → Rat} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Exit.Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
    Exit.Numbers c pid dex → (∀ p ∈ todo, PortfolioOf c pid dex p ∧ PaysOwnLosses c p) →
    (∀ q, PortfolioOf c pid dex q → q ∉ todo → SettledAt c q) → Good c pid dex w → NoGainCap c pid dex todo →
    ∃ n c1, n ≤ todo.length ∧ Unsigned pid c n c1 ∧ (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'') ∧
      Kept c c1 pid dex vault w ∧ (∀ q, PortfolioOf c1 pid dex q → SettledAt c1 q) ∧
      (∀ p ∈ todo, (money c1 p + ((positions c1 p).map (·.posPnl.toNat)).sum : Int) = worthNow c p) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c1.acctOrEmpty q = c.acctOrEmpty q)
  | [], c, _, ready, there, lives, numbers, _, settled, good, _ =>
    ⟨0, c, Nat.le_refl _, Unsigned.done c, fun m c'' next => (Nat.zero_add m).symm ▸ next,
      Kept.refl ready there lives numbers good, fun q is => settled q is List.not_mem_nil,
      fun _ m => absurd m List.not_mem_nil, fun _ _ _ => rfl⟩
  | p :: rest, c, once, ready, there, lives, numbers, each, settled, good, cap => by
    obtain ⟨notMem, once'⟩ := List.nodup_cons.mp once
    have mine := each p List.mem_cons_self
    have restAre : ∀ r ∈ rest, PortfolioOf c pid dex r := fun r m => (each r (List.mem_cons_of_mem _ m)).1
    obtain ⟨c', step, kept, cap', done, worth, others⟩ :=
      round_one_step ⟨ready, mine.1, there, lives, numbers⟩ mine.2 notMem restAre good cap
    have differs : ∀ r ∈ rest, r ≠ p := fun r m e => notMem (e ▸ m)
    have each' : ∀ r ∈ rest, PortfolioOf c' pid dex r ∧ PaysOwnLosses c' r := by
      intro r m
      have is := restAre r m
      have same := others r (differs r m) is
      refine ⟨(kept.portfolios r).mpr is, ?_⟩
      have pays := (each r (List.mem_cons_of_mem _ m)).2
      unfold PaysOwnLosses at pays ⊢
      rw [positions_eq_of_acct same, show portfolioAt c' r = portfolioAt c r by unfold portfolioAt; rw [same]]
      have short : (positions c r).map (shortBy c') = (positions c r).map (shortBy c) :=
        List.map_congr_left fun l inside => shortBy_eq (kept.idx _ (leg_market ready.sane is inside) _)
      rw [short]
      exact pays
    have settled' : ∀ q, PortfolioOf c' pid dex q → q ∉ rest → SettledAt c' q := by
      intro q is out
      by_cases e : q = p
      · exact e ▸ done
      have was := (kept.portfolios q).mp is
      have before := settled q was (fun m => (List.mem_cons.mp m).elim e out)
      intro l inside
      rw [sided_eq_of_acct (others q e was)] at inside
      rw [kept.idx _ (leg_market ready.sane was (List.mem_filter.mp inside).1)]
      exact before l inside
    obtain ⟨n, c1, few, -, path, kept1, all, worths, same1⟩ :=
      round_one rest once' kept.ready kept.there kept.lives kept.numbers each' settled' kept.good cap'
    have both : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + 1 + m) c'' := fun m c'' next => by
      have := step (n + m) c'' (path m c'' next)
      rwa [show n + 1 + m = n + m + 1 by omega]
    refine ⟨n + 1, c1, by rw [List.length_cons]; omega, both 0 c1 (Unsigned.done c1), both, kept.trans kept1, all,
      fun q member => ?_, fun q out is => ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · have same := same1 q notMem ((kept.portfolios q).mpr mine.1)
        rw [money_eq_of_acct same, positions_eq_of_acct same]
        exact worth
      have e := differs q member
      have is := restAre q member
      have same := others q e is
      rw [worths q member]
      unfold worthNow
      rw [money_eq_of_acct same, positions_eq_of_acct same]
      refine congrArg (fun x => (money c q : Int) + x) (congrArg List.sum (List.map_congr_left fun l inside => ?_))
      exact booked_eq ready.sane kept.ready.sane is ((kept.portfolios q).mpr is) same
        (kept.idx _ (leg_market ready.sane is inside) _) inside
        (cap_leg ready.sane is (List.mem_cons_of_mem _ member) cap inside)
        (cap_leg kept.ready.sane ((kept.portfolios q).mpr is) member cap'
          (by rw [positions_eq_of_acct same]; exact inside))
    · have ne : q ≠ p := fun e => out (e ▸ List.mem_cons_self)
      have out' : q ∉ rest := fun m => out (List.mem_cons_of_mem _ m)
      exact (same1 q out' ((kept.portfolios q).mpr is)).trans (others q ne is)

end Percolator.Core.Proofs.CrossMarginFull
