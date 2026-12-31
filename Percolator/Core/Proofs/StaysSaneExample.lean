import Percolator.Core.Audit.Headline
import Percolator.Core.Proofs.ClearPositionExamples

/-!
# The first sentence of the headline page says something

One chain with real bytes and money in every place that records some: a market's pool, cross-margin buffer, trading fees
and bankruptcy buffer (1 each), and a portfolio's free money (3) and locks (5). With the 12 tokens in the vault it is
`Sane` and `VaultCovers` holds. With 11 it is still `Sane` and `VaultCovers` fails.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.StaysSaneExample

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.ClearPosition.Examples (key bytes portfolio fast)

def market : ChainAcct :=
  ⟨key 11, key 1, 1, bytes Rec.Market.size.toNat [(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, STATUS_WINDDOWN),
      (8, 7), (16, 10), (112, 9), (256, 1),
    (280, 100), (303, 0x40), (455, 0x40), (320, 1), (328, 1), (336, 1), (344, 1), (352, 1),
    (360, 1), (368, 1), (392, 1), (400, 1)], false⟩

def vault (tokens : UInt8) : ChainAcct := ⟨key 13, splTokenProgId, 1, bytes 165 [(64, tokens)], false⟩

def chain (tokens : UInt8) : Chain := WitnessAuto.mkChain 1 [market, portfolio 0, vault tokens]

variable {t : UInt8}

theorem portfolio_data : ((chain t).acctOrEmpty (key 12)).data = (portfolio 0).data := by
  have h : (key 11 == key 12) = false := by decide
  simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, portfolio, h, beq_self_eq_true]

theorem market_data : ((chain t).acctOrEmpty (key 11)).data = market.data := by
  simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, beq_self_eq_true]

theorem elsewhere {k : Pubkey} (a : k ≠ key 11) (b : k ≠ key 12) : ((chain t).acctOrEmpty k).owner ≠ key 1 := by
  have h1 : (key 11 == k) = false := beq_false_of_ne (Ne.symm a)
  have h2 : (key 12 == k) = false := beq_false_of_ne (Ne.symm b)
  by_cases v : key 13 = k
  · have h3 : (key 13 == k) = true := beq_iff_eq.mpr v
    simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, portfolio, vault, h1, h2, h3]
    decide
  · have h3 : (key 13 == k) = false := beq_false_of_ne v
    simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, portfolio, vault, h1, h2, h3]
    decide

local macro "fast!" : tactic => `(tactic| (
  simp only [SumsExact, sumOf, heldIn, positions, marketAt, List.map_cons, List.map_nil, market_data, portfolio_data,
    portfolio, fast]
  decide +kernel))

theorem isMarket (t : UInt8) (h : t = 12 ∨ t = 11) : MarketOf (chain t) (key 1) (key 10) (key 11) := by
  rcases h with rfl | rfl <;> (unfold MarketOf; decide +kernel)

theorem isPortfolio (t : UInt8) (h : t = 12 ∨ t = 11) : PortfolioOf (chain t) (key 1) (key 10) (key 12) := by
  rcases h with rfl | rfl <;> (unfold PortfolioOf; decide +kernel)

theorem only_market {k : Pubkey} (t12 : t = 12 ∨ t = 11) (h : MarketOf (chain t) (key 1) (key 10) k) : k = key 11 := by
  refine Classical.byContradiction fun a => ?_
  by_cases b : k = key 12
  · have size : ((chain t).acctOrEmpty (key 12)).data.size ≠ Rec.Market.size.toNat := by
      rcases t12 with rfl | rfl <;> decide +kernel
    exact size (b ▸ h.2.1)
  · exact elsewhere a b h.1

theorem only_portfolio {k : Pubkey} (t12 : t = 12 ∨ t = 11) (h : PortfolioOf (chain t) (key 1) (key 10) k) :
    k = key 12 := by
  refine Classical.byContradiction fun b => ?_
  by_cases a : k = key 11
  · have size : ((chain t).acctOrEmpty (key 11)).data.size ≠ Rec.Portfolio.accountSize.toNat := by
      rcases t12 with rfl | rfl <;> decide +kernel
    exact size (a ▸ h.2.1)
  · exact elsewhere a b h.1

theorem rich {k : Pubkey} {a : ChainAcct} (h : (chain t).accts k = some a) : a.lamports = 1 := by
  have h : [market, portfolio 0, vault t].find? (fun a => a.key == k) = some a := h
  have all : ∀ b ∈ [market, portfolio 0, vault t], b.lamports = 1 := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
  exact all a (List.mem_of_find?_eq_some h)

theorem rich_of {k : Pubkey} {n : Nat} (h : ((chain t).acctOrEmpty k).data.size = n + 1) :
    ((chain t).acctOrEmpty k).lamports ≠ 0 := by
  cases e : (chain t).accts k with
  | some a =>
    simp only [Chain.acctOrEmpty, e, rich e]
    decide
  | none =>
    simp only [Chain.acctOrEmpty, e] at h
    exact absurd h (Nat.succ_ne_zero _).symm

theorem sane (t : UInt8) (t12 : t = 12 ∨ t = 11) : Sane (chain t) (key 1) (key 10) := by
  have sums : let m := marketAt (chain t) (key 11)
      heldIn (chain t) [key 12] (key 11) (Positions.units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
      heldIn (chain t) [key 12] (key 11) (Positions.units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
      heldIn (chain t) [key 12] (key 11) (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
      heldIn (chain t) [key 12] (key 11) (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
    fast!
  have totals : SumsExact ((chain t).acctOrEmpty (key 12)).data := by fast!
  have free : ∀ j < 8, (positionIn ((chain t).acctOrEmpty (key 12)).data j).active = 0 →
      positionIn ((chain t).acctOrEmpty (key 12)).data j = noPosition := by fast!
  have one : positions (chain t) (key 12) = [positionIn ((chain t).acctOrEmpty (key 12)).data 0] := by fast!
  have leg : let l := positionIn ((chain t).acctOrEmpty (key 12)).data 0
      l.market = key 11 ∧ l.marketId = (marketAt (chain t) (key 11)).marketId ∧ l.side = SIDE_LONG ∧
      l.rawBasis = 1 ∧ (marketAt (chain t) (key 11)).status ≠ STATUS_RESOLVED := by fast!
  have small : let l := positionIn ((chain t).acctOrEmpty (key 12)).data 0
      l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 := by fast!
  have limits : Limits (marketAt (chain t) (key 11)) := by
    rcases t12 with rfl | rfl <;> (unfold Limits; decide +kernel)
  have started : (marketAt (chain t) (key 11)).premiumSlot.toNat ≤ (chain t).slot.toNat := by
    rcases t12 with rfl | rfl <;> fast!
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain rfl := only_market t12 hk
    match ps, once, all with
    | [], _, _ => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | [p], _, all =>
      obtain rfl := only_portfolio t12 (all p List.mem_cons_self)
      exact sums
    | p :: q :: ps, once, all =>
      have hp := only_portfolio t12 (all p List.mem_cons_self)
      have hq := only_portfolio t12 (all q (List.mem_cons_of_mem _ List.mem_cons_self))
      exact absurd (hp.trans hq.symm) fun e => (List.nodup_cons.mp once).1 (e ▸ List.mem_cons_self)
  · obtain rfl := only_portfolio t12 hp
    obtain ⟨l1, l2, l3, l4, l5⟩ := leg
    refine ⟨totals, free, by rw [one]; simp, fun l hl => ?_⟩
    rw [one] at hl
    obtain rfl := List.mem_singleton.mp hl
    have open_ : SIDE_LONG ≠ SIDE_FLAT := by decide
    rw [l1, l2, l3, l4]
    exact ⟨isMarket t t12, rfl, .inl open_, .inr (.inl rfl), ⟨fun h => absurd h open_, fun h => absurd h (by decide)⟩,
      fun _ => l5, small.1, small.2⟩
  · obtain rfl := only_market t12 hk
    exact ⟨limits, started⟩
  · rcases hk with ⟨-, hk⟩ | hk | hk
    · exact rich_of (n := 79) hk.2.1
    · exact rich_of (n := Rec.Market.size.toNat - 1) hk.2.1
    · exact rich_of (n := 903) hk.2.1

/-- With 12 tokens the vault covers all that is recorded. -/
theorem covered : Sane (chain 12) (key 1) (key 10) ∧ VaultCovers (chain 12) (key 1) (key 10) (key 13) := by
  refine ⟨sane 12 (.inl rfl), fun ks once => ?_⟩
  have owed : owedBy (chain 12) (key 1) (key 10) (key 11) = 4 ∧ owedBy (chain 12) (key 1) (key 10) (key 12) = 8 ∧
      tokens (chain 12) (key 13) = 12 := by unfold owedBy MarketOf PortfolioOf tokens; decide +kernel
  have others : ∀ k ∈ (ks.erase (key 11)).erase (key 12), owedBy (chain 12) (key 1) (key 10) k = 0 := by
    intro k hk
    have once' := once.erase (key 11)
    have ne12 : k ≠ key 12 := fun e => once'.not_mem_erase (e ▸ hk)
    have ne11 : k ≠ key 11 := fun e => once.not_mem_erase (e ▸ List.mem_of_mem_erase hk)
    unfold owedBy
    rw [ite_eq_right fun h => ne11 (only_market (.inl rfl) h),
      ite_eq_right fun h => ne12 (only_portfolio (.inl rfl) h)]
  have first := SaneStep.sum_erase (owedBy (chain 12) (key 1) (key 10)) (key 11) ks
  have second := SaneStep.sum_erase (owedBy (chain 12) (key 1) (key 10)) (key 12) (ks.erase (key 11))
  rw [List.map_congr_left others] at second
  have zero (xs : List Pubkey) : (xs.map fun _ => 0).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.sum_cons, ih]
  rw [zero] at second
  unfold owedByAll
  rw [owed.2.2]
  rw [owed.1] at first
  rw [owed.2.1] at second
  omega

/-- With one token less it does not. -/
theorem short : Sane (chain 11) (key 1) (key 10) ∧ ¬ VaultCovers (chain 11) (key 1) (key 10) (key 13) := by
  refine ⟨sane 11 (.inr rfl), fun covers => ?_⟩
  have both := covers [key 11, key 12] (by decide)
  revert both
  unfold owedByAll owedBy MarketOf PortfolioOf tokens
  decide +kernel

end Percolator.Core.Proofs.StaysSaneExample
