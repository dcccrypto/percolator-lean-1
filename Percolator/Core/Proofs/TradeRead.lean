import Percolator.Core.Audit.TradeWords
import Percolator.Core.Proofs.PortfolioWorkable
import Percolator.Core.Proofs.TradeManyWorks

/-! # The numbers of a trade, read from the records

The calculation (`Impl/TradeFill`) sees numbers, the promises speak about accounts (`Audit/TradeWords`). Here is how the
numbers are read, and that every word of the promises means the same number. -/
namespace Percolator.Core.Proofs.TradeRead

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.PortfolioText (resultOf)
open Percolator.Core.Impl.TradeFill (Position Book Order Purse pick)
open Percolator.Core.Impl.TradeMoney (split Split.charged Split.takenOff)
open Percolator.Core.Proofs.Settle (ceilDiv add_toNat sub_toNat)
open Percolator.Core.Proofs.TradeMoney (split_ok)
open Percolator.Core.Proofs.TradeWorks (ofNat_toNat)
open Percolator.Core.Proofs.PortfolioLegs (ceil_same)

/-! ### How the numbers are read -/

def termsOf (m : Rec.Market) : Impl.TradeStep.Terms :=
  ⟨⟨m.markPrice, m.imBps, m.mmBps, m.minMm, m.maxFrontBps.toUInt64, m.status == STATUS_ACTIVE⟩, m.tradeFeeBps, m.maxOi,
    Impl.Funding.top m.fundingCfg m.maxMoveBps,
    Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps), m.lastOracleSlot, m.tradeFeeBps != 0⟩
def bookOf (m : Rec.Market) : Book :=
  ⟨⟨m.kLong, m.oiLong, m.rawBasisLong⟩, ⟨m.kShort, m.oiShort, m.rawBasisShort⟩,
    ⟨m.realizedPool, m.crossMarginBuffer, m.totalPosPnl, m.crossMarginLent⟩, m.activeLegs, m.rewardAccrued,
        m.premiumEwma,
    m.premiumSlot, m.fundingOwed⟩
def holding (l : Rec.Leg) : Position :=
  ⟨if l.side = SIDE_LONG then l.rawBasis else 0, if l.side = SIDE_SHORT then l.rawBasis else 0, l.entryK, l.posPnl,
    l.cachedMm, l.cachedIm, l.lockedMm⟩
def orderOf (f : Fill) : Order := ⟨.ofNat f.qty, .ofNat f.price⟩
/-- The position of `p` in market `k`, or an empty one. -/
def legAt (c : Chain) (p k : Pubkey) : Rec.Leg := (legsIn c p k).headD noPosition
def purseOf (c : Chain) (p : Pubkey) : Purse :=
  let h := portfolioAt c p
  ⟨h.capital, h.totalLockedMm, h.totalMm, h.totalIm, ⟨0, 0, 0, 0, false⟩⟩

variable {c : Chain} {pid dex p k : Pubkey}

/-! ### One position in each market -/

theorem legs_one (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (k : Pubkey) :
    legsIn c p k = [] ∨ ∃ l ∈ positions c p, l.market = k ∧ legsIn c p k = [l] := by
  obtain ⟨-, -, once, each⟩ := sane.2.1 p isP
  match h : legsIn c p k with
  | [] => exact .inl rfl
  | [l] =>
    have := List.mem_filter.mp (h ▸ List.mem_singleton.mpr rfl : l ∈ legsIn c p k)
    exact .inr ⟨l, this.1, by simpa using this.2, rfl⟩
  | a :: b :: rest =>
    have ha := List.mem_filter.mp (h ▸ (by simp) : a ∈ legsIn c p k)
    have hb := List.mem_filter.mp (h ▸ (by simp) : b ∈ legsIn c p k)
    have n := (PortfolioSane.once_of once).filter (·.market = k)
    change (legsIn c p k).Nodup at n
    have e : a = b := PortfolioBooked.same_of_map once a ha.1 b hb.1 (by
      rw [(each a ha.1).2.1, (each b hb.1).2.1, show a.market = k by simpa using ha.2,
        show b.market = k by simpa using hb.2])
    rw [h, e] at n
    simp at n

/-- A sum over the positions in one market is the number of the one position. -/
theorem legs_nat (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (k : Pubkey) (g : Rec.Leg → Nat)
    (zero : g noPosition = 0) : ((legsIn c p k).map g).sum = g (legAt c p k) := by
  unfold legAt
  rcases legs_one sane isP k with h | ⟨l, -, -, h⟩
  · rw [h]
    exact zero.symm
  · rw [h]
    simp
theorem legs_int (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (k : Pubkey) (g : Rec.Leg → Int)
    (zero : g noPosition = 0) : ((legsIn c p k).map g).sum = g (legAt c p k) := by
  unfold legAt
  rcases legs_one sane isP k with h | ⟨l, -, -, h⟩
  · rw [h]
    exact zero.symm
  · rw [h]
    simp

/-- The side and the units of a position belong together. -/
theorem leg_kind (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (k : Pubkey) : let l := legAt c p k
    (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧ (l.side = SIDE_FLAT ↔ l.rawBasis = 0) := by
  dsimp only [legAt]
  rcases legs_one sane isP k with h | ⟨l, m, -, h⟩
  · rw [h]
    exact ⟨.inl rfl, by decide⟩
  · rw [h]
    exact ⟨((sane.2.1 p isP).2.2.2 l m).2.2.2.1, ((sane.2.1 p isP).2.2.2 l m).2.2.2.2.1⟩

theorem one_side (l : Rec.Leg) : (holding l).long = 0 ∨ (holding l).short = 0 := by
  unfold holding
  by_cases h : l.side = SIDE_LONG
  · exact .inr (ite_eq_right (h ▸ by decide))
  · exact .inl (ite_eq_right h)

theorem units_eq (l : Rec.Leg) :
    units SIDE_LONG l = (holding l).long.toNat ∧ units SIDE_SHORT l = (holding l).short.toNat := by
  unfold units holding
  constructor
  · dsimp only
    split
    · rfl
    · rfl
  · dsimp only
    split
    · rfl
    · rfl

/-- What two different traders hold in a market is part of what the market counts. -/
theorem two_inside {a b : Pubkey} (sane : Sane c pid dex) (isA : PortfolioOf c pid dex a)
    (isB : PortfolioOf c pid dex b)
    (two : a ≠ b) (isM : MarketOf c pid dex k) :
    let x := legAt c a k
    let y := legAt c b k
    let m := marketAt c k
    (holding x).long.toNat + (holding y).long.toNat ≤ m.rawBasisLong.toNat ∧
    (holding x).short.toNat + (holding y).short.toNat ≤ m.rawBasisShort.toNat ∧
    x.posPnl.toNat + y.posPnl.toNat ≤ m.totalPosPnl.toNat ∧
    (if x.side = SIDE_FLAT then 0 else 1) + (if y.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  obtain ⟨h1, h2, h3, h4⟩ := sane.1 [a, b] (by simpa using two) (by simpa using ⟨isA, isB⟩) k isM
  have sum (g : Rec.Leg → Nat) (zero : g noPosition = 0) : heldIn c [a, b] k g = g (legAt c a k) + g (legAt c b k) := by
    simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [← legs_nat sane isA k g zero, ← legs_nat sane isB k g zero]
    rfl
  rw [sum _ rfl] at h1 h2 h3 h4
  rw [(units_eq _).1, (units_eq _).1] at h1
  rw [(units_eq _).2, (units_eq _).2] at h2
  exact ⟨h1, h2, h3, h4⟩

/-- What a position is worth in contracts: the words and the calculation mean the same. -/
theorem contracts_held (l : Rec.Leg) (m : Rec.Market) (side : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) :
    contracts l m = if l.side = SIDE_LONG then Proofs.TradeEffects.heldOf (bookOf m).long l.rawBasis
      else Proofs.TradeEffects.heldOf (bookOf m).short l.rawBasis := by
  unfold contracts sideUnits sideContracts Proofs.TradeEffects.heldOf Proofs.TradeSides.worth bookOf
  rcases side with h | h
  · simp only [h, beq_self_eq_true, ite_true, UInt64.le_iff_toNat_le]
  · have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
    simp only [h, beq_eq_false_iff_ne.mpr ne, ne, Bool.false_eq_true, ite_false, UInt64.le_iff_toNat_le]

theorem position_eq (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) :
    position c p k = Proofs.TradeEffects.position (bookOf (marketAt c k)) (holding (legAt c p k)) := by
  unfold position
  rw [legs_int sane isP k _ (by rfl)]
  generalize legAt c p k = l
  unfold Proofs.TradeEffects.position holding
  by_cases h : l.side = SIDE_LONG
  · have n : ¬ l.side = SIDE_SHORT := h ▸ by decide
    simp only [h, ite_true]
    rw [ite_eq_right (by decide), Proofs.TradeEffects.heldOf_zero, contracts_held l _ (.inl h), ite_eq_left h]
    omega
  · by_cases s : l.side = SIDE_SHORT
    · simp only [s, ite_true]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), Proofs.TradeEffects.heldOf_zero,
        contracts_held l _ (.inr s), ite_eq_right h]
      omega
    · simp only [h, s, ite_false, Proofs.TradeEffects.heldOf_zero]
      rfl

end Percolator.Core.Proofs.TradeRead
