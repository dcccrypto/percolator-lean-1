import Percolator.Proofs.KeepersStepped

/-! # If everybody is paid in the end, the order of the refreshes did not matter -/
set_option autoImplicit false

namespace Percolator.Proofs.Keepers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions Percolator.Audit.Keepers
open Percolator.Core.Audit.PortfolioText (Call SameAccounts)
open Percolator.Core.Proofs.Words

attribute [local irreducible] positionIn

theorem inv_start {pid dex : Pubkey} {c : Chain} (start : Sane c pid dex) : Inv pid dex c c [] := by
  refine ⟨List.nodup_nil, fun _ m => (List.not_mem_nil m).elim, fun k => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl, fun k _ => ?_, fun _ m => (List.not_mem_nil m).elim⟩
  refine ⟨rfl, rfl, by simp only [total_nil]; omega, by simp only [total_nil], fun isM => ?_⟩
  exact (start.2.2.1 k isM).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A portfolio that a call of the run finds was one at the start. -/
theorem was_portfolio {pid dex p : Pubkey} {c d : Chain} {S : List Pubkey} (start : Sane c pid dex)
    (inv : Inv pid dex c d S) (isP : PortfolioOf d pid dex p) : PortfolioOf c pid dex p := by
  by_cases old : p ∈ S
  · exact inv.started p old
  have size : (c.acctOrEmpty p).data.size = Rec.Portfolio.accountSize.toNat := (inv.size p old).symm.trans isP.2.1
  have data : (d.acctOrEmpty p).data = (c.acctOrEmpty p).data := by
    refine inv.other p old fun q m j lt => ?_
    refine Bool.eq_false_iff.mpr fun at_ => ?_
    have at_ : (slot c q j).active ≠ 0 ∧ (slot c q j).market = p := by simpa [inMarket] using at_
    have isM := ((start.2.1 q (inv.started q m)).2.2.2 _ (mine_slot.mpr ⟨j, lt, rfl, at_.1⟩)).1
    rw [at_.2] at isM
    have market := isM.2.1
    rw [size] at market
    exact absurd market (by decide)
  have frame := congrArg ChainAcct.owner (inv.frame p)
  unfold PortfolioOf portfolioAt at isP ⊢
  rw [data] at isP
  exact ⟨frame.symm.trans isP.1, size, isP.2.2⟩

/-- A run of refreshes keeps the invariant, for all portfolios that it refreshes. -/
theorem run {pid dex : Pubkey} {c d d' : Chain} {ps : List Pubkey} (start : Sane c pid dex)
    (refreshes : Refreshes pid dex d ps d') : ∀ S, Inv pid dex c d S →
    (∀ k qs, qs.Nodup → (∀ q ∈ qs, q ∈ S ∨ q ∈ ps) →
      (marketAt c k).totalPosPnl.toNat + heldIn c qs k (rawGain (marketAt c k)) ≤ Positions.most) →
    ∃ T, Inv pid dex c d' T ∧ ∀ q, q ∈ T ↔ q ∈ S ∨ q ∈ ps := by
  induction refreshes with
  | none => exact fun S inv _ => ⟨S, inv, fun q => by simp⟩
  | next r happened hpid hdex _ ih =>
    intro S inv room
    have isP := (Percolator.Core.Proofs.PortfolioRan.wholePortfolio r (.inl rfl) happened).2.1
    rw [hpid, hdex] at isP
    have isP0 := was_portfolio start inv isP
    have members (q : Pubkey) : q ∈ add S r.portfolio.key ↔ q = r.portfolio.key ∨ q ∈ S := mem_add
    have nodup : (add S r.portfolio.key).Nodup := by
      unfold add
      split
      · exact inv.nodup
      · exact List.nodup_cons.mpr ⟨‹_›, inv.nodup⟩
    have now := next start inv happened hpid hdex isP0 fun k => room k _ nodup fun q m => by
      rcases (members q).mp m with rfl | m
      · exact .inr List.mem_cons_self
      · exact .inl m
    obtain ⟨T, after, which⟩ := ih _ now fun k qs n h => room k qs n fun q m => by
      rcases h q m with x | x
      · rcases (members q).mp x with rfl | x
        · exact .inr List.mem_cons_self
        · exact .inl x
      · exact .inr (List.mem_cons_of_mem _ x)
    refine ⟨T, after, fun q => (which q).trans ?_⟩
    rw [members, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => h.elim (fun e => .inr (.inl e)) .inl) (fun h => .inr (.inr h)),
      fun h => h.elim (fun h => .inl (.inr h)) fun h => h.elim (fun e => .inl (.inl e)) .inr⟩

/-- A run of at least one refresh begins in a sane DEX. -/
theorem sane_of {pid dex : Pubkey} {c c' : Chain} {ps : List Pubkey} (refreshes : Refreshes pid dex c ps c')
    (some : ps ≠ []) : Sane c pid dex := by
  cases refreshes with
  | none => exact absurd rfl some
  | next r happened hpid hdex _ => exact hpid ▸ hdex ▸ happened.2

theorem paidMeansSameResult : PaidMeansSameResult := by
  intro pid dex c c₁ c₂ ps qs first second same room paid
  by_cases empty : ps = []
  · have also : qs = [] := List.eq_nil_iff_forall_not_mem.mpr fun q m => by
      have := (same q).mpr m
      rw [empty] at this
      exact List.not_mem_nil this
    subst empty also
    cases first
    cases second
    exact fun _ => rfl
  have start := sane_of first empty
  obtain ⟨S, one, inS⟩ := run start first [] (inv_start start) fun k qs' n h =>
    room k qs' n fun q m => (h q m).resolve_left List.not_mem_nil
  obtain ⟨T, two, inT⟩ := run start second [] (inv_start start) fun k qs' n h =>
    room k qs' n fun q m => (same q).mpr ((h q m).resolve_left List.not_mem_nil)
  have inS (q : Pubkey) : q ∈ S ↔ q ∈ ps := (inS q).trans (or_iff_right List.not_mem_nil)
  have inT (q : Pubkey) : q ∈ T ↔ q ∈ S := by
    rw [inS, inT, or_iff_right List.not_mem_nil, same]
  have perm : S.Perm T := (List.perm_ext_iff_of_nodup one.nodup two.nodup).mpr fun q => (inT q).symm
  -- what is unpaid at the end follows from the start
  have unpaidEnd {d : Chain} {U : List Pubkey} (inv : Inv pid dex c d U) (p : Pubkey) (m : p ∈ U)
      (all : Paid d p) (j : Nat) (lt : j < 8) (t : (slot c p j).active ≠ 0) :
      unpaid d p j = if (place c p j).status = STATUS_ACTIVE then 0 else gain c p j := by
    have port := inv.port p m
    by_cases inactive : (place c p j).status ≠ STATUS_ACTIVE
    · rw [ite_eq_right inactive]
      exact port.inactive j lt t inactive
    have active := Classical.not_not.mp inactive
    rw [ite_eq_left active]
    by_cases none : (slot d p j).active = 0
    · have empty : slot d p j = noPosition := by
        have is := port.slots j lt
        rw [ite_eq_left t] at is
        unfold slotAfter at is
        split at is
        · exact is
        · rw [is] at none
          exact absurd none t
      unfold unpaid
      rw [empty]
      rfl
    have is := port.slots j lt
    rw [ite_eq_left t] at is
    unfold slotAfter at is
    split at is
    · exact absurd (is ▸ rfl) none
    have market : (slot d p j).market = (slot c p j).market := by rw [is]
    have member : slot d p j ∈ positions d p := mine_slot.mpr ⟨j, lt, rfl, none⟩
    have isM := ((start.2.1 p (inv.started p m)).2.2.2 _ (mine_slot.mpr ⟨j, lt, rfl, t⟩)).1
    have out : (slot c p j).market ∉ U := by
      intro x
      have size := isM.2.1
      rw [(inv.started _ x).2.1] at size
      exact absurd size (by decide)
    have status := (money_only (inv.money _ out).only (slot c p j) 0).2.2.2.2.1
    have := all _ member (by rw [market, status]; exact active)
    unfold unpaid
    rw [this]
    rfl
  have unpaidSame (p : Pubkey) (m : p ∈ S) (j : Nat) (lt : j < 8) (t : (slot c p j).active ≠ 0) :
      unpaid c₁ p j = unpaid c₂ p j := by
    have x := paid p ((inS p).mp m)
    rw [unpaidEnd one p m x.1 j lt t, unpaidEnd two p ((inT p).mpr m) x.2 j lt t]
  have paidSame (p : Pubkey) (m : p ∈ S) (j : Nat) (lt : j < 8) (t : (slot c p j).active ≠ 0) :
      paidSoFar c c₁ p j = paidSoFar c c₂ p j := by
    unfold paidSoFar
    rw [unpaidSame p m j lt t]
  have spareSame (p : Pubkey) (m : p ∈ S) : spare c c₁ p = spare c c₂ p := by
    unfold spare all
    congr 2
    refine over_congr fun j x => ?_
    split
    · rename_i t
      have t : (slot c p j).active ≠ 0 := by simpa [taken] using t
      rw [paidSame p m j (List.mem_range.mp x) t]
    · rfl
  -- the portfolios
  have portfolios (p : Pubkey) (m : p ∈ S) : (c₁.acctOrEmpty p).data = (c₂.acctOrEmpty p).data := by
    have a := one.port p m
    have b := two.port p ((inT p).mpr m)
    have slots (j : Nat) (lt : j < 8) : slot c₁ p j = slot c₂ p j := by
      rw [a.slots j lt, b.slots j lt]
      split
      next t =>
        have u := unpaidSame p m j lt t
        have posPnl : (slot c₁ p j).posPnl = (slot c₂ p j).posPnl := UInt64.toNat_inj.mp u
        unfold slotAfter
        rw [u, posPnl, spareSame p m]
      next => rfl
    refine portfolio_ext a.isP.2.1 b.isP.2.1 (a.isP.2.2.1.trans b.isP.2.2.1.symm) ?_
      fun j lt => slots j lt
    have x := a.header
    have y := b.header
    have capital : (portfolioAt c₁ p).capital = (portfolioAt c₂ p).capital :=
      UInt64.toNat_inj.mp (by rw [a.capital, b.capital, spareSame p m])
    have sums (f : Rec.Leg → UInt64) :
        over (fun j => decide ((slot c₁ p j).active ≠ 0)) (fun j => (f (slot c₁ p j)).toNat) (List.range 8) =
        over (fun j => decide ((slot c₂ p j).active ≠ 0)) (fun j => (f (slot c₂ p j)).toNat) (List.range 8) :=
      over_congr fun j x => by rw [slots j (List.mem_range.mp x)]
    have locked : (portfolioAt c₁ p).totalLockedMm = (portfolioAt c₂ p).totalLockedMm :=
      UInt64.toNat_inj.mp (by rw [a.locked, b.locked]; exact sums _)
    have mm : (portfolioAt c₁ p).totalMm = (portfolioAt c₂ p).totalMm :=
      UInt64.toNat_inj.mp (by rw [a.totalMm, b.totalMm]; exact sums _)
    have im : (portfolioAt c₁ p).totalIm = (portfolioAt c₂ p).totalIm :=
      UInt64.toNat_inj.mp (by rw [a.totalIm, b.totalIm]; exact sums _)
    change portfolioAt c₁ p = portfolioAt c₂ p
    unfold OnlySums at x y
    rw [x, y, capital, locked, mm, im]
  -- the markets and everything else
  have data (k : Pubkey) : (c₁.acctOrEmpty k).data = (c₂.acctOrEmpty k).data := by
    by_cases isP : k ∈ S
    · exact portfolios k isP
    have notT : k ∉ T := fun x => isP ((inT k).mp x)
    by_cases noHeld : ¬∃ p ∈ S, ∃ j < 8, inMarket c p k j = true
    · have held := noHeld
      rw [one.other k isP fun p m j lt => Bool.eq_false_iff.mpr fun x => held ⟨p, m, j, lt, x⟩,
        two.other k notT fun p m j lt => Bool.eq_false_iff.mpr fun x => held ⟨p, (inT p).mp m, j, lt, x⟩]
    obtain ⟨p, m, j, lt, at_⟩ := Classical.not_not.mp noHeld
    have at_ : (slot c p j).active ≠ 0 ∧ (slot c p j).market = k := by simpa [inMarket] using at_
    have isM := ((start.2.1 p (one.started p m)).2.2.2 _ (mine_slot.mpr ⟨j, lt, rfl, at_.1⟩)).1
    rw [at_.2] at isM
    have a := one.money k isP
    have b := two.money k notT
    have each (f : Pubkey → Nat → Nat) (g : Pubkey → Nat → Nat)
        (h : ∀ q ∈ S, ∀ i < 8, (slot c q i).active ≠ 0 → f q i = g q i) : total c k T f = total c k S g := by
      rw [← total_perm c k perm]
      refine total_congr fun q mq i li x => h q mq i li ?_
      have x : (slot c q i).active ≠ 0 ∧ (slot c q i).market = k := by simpa [inMarket] using x
      exact x.1
    have psf := each (paidSoFar c c₂) (paidSoFar c c₁) fun q mq i li t => (paidSame q mq i li t).symm
    have u := each (unpaid c₂) (unpaid c₁) fun q mq i li t => (unpaidSame q mq i li t).symm
    have l := each (loss c) (loss c) fun _ _ _ _ _ => rfl
    have u0 := each (unpaid c) (unpaid c) fun _ _ _ _ _ => rfl
    have z : ∀ x : UInt64, x = 0 ↔ x.toNat = 0 := fun x => by rw [← UInt64.toNat_inj]; rfl
    have la := a.lending isM
    have lb := b.lending isM
    rw [z, z] at la lb
    have ci := a.crossMarginBacked
    have di := b.crossMarginBacked
    have cc := a.cash
    have dc := b.cash
    have co := a.owed
    have d_o := b.owed
    rw [psf, l] at dc
    rw [u, u0] at d_o
    have sizes : (c₁.acctOrEmpty k).data.size = (c₂.acctOrEmpty k).data.size :=
      (one.size k isP).trans (two.size k notT).symm
    refine money_ext sizes (fun i o => (one.off k isP i o).trans (two.off k notT i o).symm)
      (?_ : (marketAt c₁ k).realizedPool = (marketAt c₂ k).realizedPool)
      (?_ : (marketAt c₁ k).crossMarginBuffer = (marketAt c₂ k).crossMarginBuffer)
      (?_ : (marketAt c₁ k).totalPosPnl = (marketAt c₂ k).totalPosPnl)
      (?_ : (marketAt c₁ k).crossMarginLent = (marketAt c₂ k).crossMarginLent) <;>
    · refine UInt64.toNat_inj.mp ?_
      omega
  intro k
  have x := one.frame k
  have y := two.frame k
  have d := data k
  generalize c₁.acctOrEmpty k = a at x d ⊢
  generalize c₂.acctOrEmpty k = b at y d ⊢
  generalize c.acctOrEmpty k = z at x y
  cases a; cases b; cases z
  simp only [ChainAcct.mk.injEq] at x y d ⊢
  obtain ⟨x1, x2, x3, -, x5⟩ := x
  obtain ⟨y1, y2, y3, -, y5⟩ := y
  exact ⟨x1.trans y1.symm, x2.trans y2.symm, x3.trans y3.symm, d, x5.trans y5.symm⟩

end Percolator.Proofs.Keepers
