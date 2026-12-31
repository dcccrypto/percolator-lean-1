import Percolator.Core.Audit.Positions

/-! A margin that the program records is at most `2 ^ 57`. -/
namespace Percolator.Core.Proofs.MarginBound

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- A part, rounded up, is at most the whole: a position's contracts are at most its side's. -/
theorem contractsUp_le (l : Rec.Leg) (m : Rec.Market) (inside : l.rawBasis.toNat ≤ (sideUnits l m).toNat) :
    contractsUp l m ≤ (sideContracts l m).toNat := by
  unfold contractsUp
  dsimp only
  split
  · omega
  split
  · omega
  · unfold divUp
    split
    · omega
    · refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
      have := Nat.mul_le_mul_right (sideContracts l m).toNat inside
      rw [Nat.mul_succ]
      omega

/-- The value is at most `MAX_MKT_NOTIONAL` and the rate at most 100%; a cut side adds at most `5 · 10 ^ 6`. -/
theorem needed_le (l : Rec.Leg) (m : Rec.Market) (bps : UInt64) (limits : Limits m) (rate : bps ≤ BPS_DEN)
    (inside : l.rawBasis.toNat ≤ (sideUnits l m).toNat) : marginNeeded l m bps ≤ 2 ^ 57 := by
  obtain ⟨-, oiL, oiS, -, -, -, -, notional, -, -, -, -, minm, -⟩ := limits
  have e1 : MAX_OI.toNat = 10 ^ 13 := rfl
  have e2 : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := rfl
  have e3 : POS_SCALE.toNat = 10 ^ 6 := rfl
  have e4 : BPS_DEN.toNat = 10 ^ 4 := rfl
  have side : (sideContracts l m).toNat ≤ 10 ^ 13 ∧
      (sideContracts l m).toNat * m.markPrice.toNat ≤ 10 ^ 17 * 10 ^ 6 := by
    have a := UInt64.le_iff_toNat_le.mp oiL
    have b := UInt64.le_iff_toNat_le.mp oiS
    have le : (sideContracts l m).toNat ≤ max m.oiLong.toNat m.oiShort.toNat := by
      unfold sideContracts
      split
      · exact Nat.le_max_left ..
      · exact Nat.le_max_right ..
    refine ⟨?_, ?_⟩
    · unfold sideContracts
      split <;> omega
    · rw [e2, e3] at notional
      exact Nat.le_trans (Nat.mul_le_mul_right _ le) notional
  have n := contractsUp_le l m inside
  have value : divUp (contractsUp l m * m.markPrice.toNat) POS_SCALE.toNat ≤ 10 ^ 17 := by
    have := Nat.le_trans (Nat.mul_le_mul_right m.markPrice.toNat n) side.2
    unfold divUp
    rw [e3]
    split
    · omega
    · omega
  have byValue : divUp (divUp (contractsUp l m * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat ≤
      10 ^ 17 := by
    have r := UInt64.le_iff_toNat_le.mp rate
    have := Nat.mul_le_mul value r
    generalize divUp (contractsUp l m * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat = w at *
    unfold divUp
    rw [e4] at this ⊢
    split
    · omega
    · omega
  have cushion : divUp (contractsUp l m) 2000000 ≤ 5000000 := by
    have := Nat.le_trans n side.1
    unfold divUp
    split
    · omega
    · omega
  have floor := UInt64.le_iff_toNat_le.mp minm
  unfold marginNeeded
  dsimp only
  split
  · omega
  split
  · omega
  · omega

/-- Both margins of a position, as the market gives them. -/
theorem margins_le (l : Rec.Leg) (m : Rec.Market) (limits : Limits m)
    (inside : l.rawBasis.toNat ≤ (sideUnits l m).toNat) : mm l m ≤ 2 ^ 57 ∧ im l m ≤ 2 ^ 57 := by
  have h := limits
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, mmim, -⟩, imb, -⟩ := h
  exact ⟨needed_le l m _ limits (UInt64.le_trans mmim imb) inside, needed_le l m _ limits imb inside⟩

/-- A position holds at most the units of its side, if the market counts its holder's units. -/
theorem inside {c : Chain} {p : Pubkey} {l : Rec.Leg} (mine : l ∈ positions c p)
    (sides : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) (flat : l.side = SIDE_FLAT ↔ l.rawBasis = 0)
    (long : heldIn c [p] l.market (units SIDE_LONG) ≤ (marketAt c l.market).rawBasisLong.toNat)
    (short : heldIn c [p] l.market (units SIDE_SHORT) ≤ (marketAt c l.market).rawBasisShort.toNat) :
    l.rawBasis.toNat ≤ (sideUnits l (marketAt c l.market)).toNat := by
  have one (side : UInt8) (is : l.side = side) :
      l.rawBasis.toNat ≤ heldIn c [p] l.market (units side) := by
    have e : units side l = l.rawBasis.toNat := by unfold units; simp [is]
    have mem : units side l ∈ ((positions c p).filter (·.market = l.market)).map (units side) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨mine, decide_eq_true rfl⟩)
    have le : ∀ (xs : List Nat), units side l ∈ xs → units side l ≤ xs.sum := by
      intro xs
      induction xs with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro h
        rw [List.sum_cons]
        rcases List.mem_cons.mp h with h | h
        · omega
        · have := ih h
          omega
    have le := le _ mem
    unfold heldIn
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  rcases sides with h | h | h
  · rw [flat.mp h]
    exact Nat.zero_le _
  · have e : sideUnits l (marketAt c l.market) = (marketAt c l.market).rawBasisLong := by
      unfold sideUnits; simp [h]
    rw [e]
    exact Nat.le_trans (one _ h) long
  · have d : SIDE_SHORT ≠ SIDE_LONG := by decide
    have e : sideUnits l (marketAt c l.market) = (marketAt c l.market).rawBasisShort := by
      unfold sideUnits; simp [h, d]
    rw [e]
    exact Nat.le_trans (one _ h) short

/-- Margins recorded as the market of a sane DEX gives them are small. -/
theorem recorded {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    {l : Rec.Leg} (mine : l ∈ positions c p) :
    mm l (marketAt c l.market) ≤ 2 ^ 57 ∧ im l (marketAt c l.market) ≤ 2 ^ 57 := by
  obtain ⟨-, -, -, each⟩ := sane.2.1 p isP
  obtain ⟨isM, -, -, sides, flat, -⟩ := each l mine
  have sums := sane.1 [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ isP) l.market isM
  exact margins_le l _ (sane.2.2.1 l.market isM).1 (inside mine sides flat sums.1 sums.2.1)

/-- A flat position records no margin. -/
theorem flat_none {c : Chain} {p : Pubkey} {l : Rec.Leg} (sums : SumsExact (c.acctOrEmpty p).data)
    (mine : l ∈ positions c p) (flat : l.side = SIDE_FLAT) : l.cachedMm = 0 ∧ l.cachedIm = 0 := by
  unfold positions at mine
  obtain ⟨j, small, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mine).1
  have h := sums.2.2.2 j (List.mem_range.mp small) (.inr flat)
  exact ⟨h.2.1, h.2.2⟩

private theorem sum_le_each (g : Nat → Nat) (b : Nat) : ∀ js : List Nat, (∀ j ∈ js, g j ≤ b) →
    (js.map g).sum ≤ js.length * b
  | [], _ => Nat.zero_le _
  | j :: js, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have first := h j List.mem_cons_self
    have rest := sum_le_each g b js fun k hk => h k (List.mem_cons_of_mem _ hk)
    omega

/-- The margin sums in a portfolio's header are at most `8 · 2 ^ 57`, so they are far below `2 ^ 64`. -/
theorem header_small {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) :
    (portfolioAt c p).totalMm.toNat ≤ 2 ^ 62 ∧ (portfolioAt c p).totalIm.toNat ≤ 2 ^ 62 := by
  obtain ⟨sums, -, -, each⟩ := sane.2.1 p isP
  unfold portfolioAt
  have all (g : Rec.Leg → UInt64) (small : ∀ l ∈ positions c p, (g l).toNat ≤ 2 ^ 57) :
      sumOf g (c.acctOrEmpty p).data ≤ 2 ^ 62 := by
    refine Nat.le_trans (sum_le_each _ (2 ^ 57) _ fun j hj => ?_) ?_
    · dsimp only
      split
      · exact Nat.zero_le _
      · rename_i taken
        exact small _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, hj, rfl⟩, decide_eq_true taken⟩)
    · rw [List.length_range]
      decide
  refine ⟨?_, ?_⟩
  · rw [sums.2.1]
    exact all _ fun l hl => (each l hl).2.2.2.2.2.2.1
  · rw [sums.2.2.1]
    exact all _ fun l hl => (each l hl).2.2.2.2.2.2.2

end Percolator.Core.Proofs.MarginBound
