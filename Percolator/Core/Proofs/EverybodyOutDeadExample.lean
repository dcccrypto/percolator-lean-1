import Percolator.Core.Proofs.EverybodyOutDeadMarket
import Percolator.Core.Proofs.StoryCrashEnd
import Percolator.Core.Proofs.StoryNever

/-! # The premises of `EverybodyLeavesADeadMarket` are met

The price of the story's market is too old. Ann and Bob both hold positions there, and no others. Both name Ann's
token account. No gain is cut, so the sentence also says what each of them gets. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.DeadExample
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Audit.Exit (DeadMarket Holders NoGainCut TokenInOrder CanReceive Released)
open Percolator.Core.Proofs.Story

private def late : World := climbed 1200 1010 1080000

private theorem dead : DeadMarket dep (chain late) dex market := by
  have v : (dexAt (chain late) dex).vaultPda = vault := by decide +kernel
  refine ⟨(goes_moved.wait (c := late) (by decide) rfl).reached, by decide +kernel, v ▸ onlyItSigns.1, ?_,
    fun k => Nat.le_trans (size_le (small_climbed _ _ _) k) (by decide), by decide +kernel,
    .inr (by decide +kernel)⟩
  rw [v]
  decide +kernel

private theorem order : TokenInOrder (chain late) dex := by
  have v : vaultOf (chain late) dex = vault := by decide +kernel
  have d : (dexAt (chain late) dex).quoteMint = mint ∧ (dexAt (chain late) dex).decimals = 6 := by decide +kernel
  have m : (chain late).acctOrEmpty mint = (chain ended).acctOrEmpty mint := by decide +kernel
  refine ⟨?_, v ▸ by decide +kernel, v ▸ by decide +kernel, fun k => Nat.le_trans (size_le (small_climbed _ _ _) k) (by decide)⟩
  rw [d.1, d.2, m]
  decide +kernel

private theorem receives (p : Pubkey) (member : p ∈ [ann, bob]) : CanReceive (chain late) dex p annTokens := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ChainAcct.isInitSplTokenV1
    decide +kernel
  · decide +kernel
  · revert p
    decide +kernel

theorem premisesMet : DeadMarket dep (chain late) dex market ∧
    Holders (chain late) dep.progId dex market [ann, bob] ∧
    (∀ p ∈ [ann, bob], ∀ l ∈ positions (chain late) p, l.market = market) ∧ TokenInOrder (chain late) dex ∧
    (∀ p ∈ [ann, bob], CanReceive (chain late) dex p annTokens ∧
      tokens (chain late) annTokens + tokens (chain late) (vaultOf (chain late) dex) < 2 ^ 64) ∧
    NoGainCut (chain late) market [ann, bob] := by
  refine ⟨dead, ⟨by decide +kernel, by decide +kernel, fun p is has => ?_⟩, by decide +kernel, order,
    fun p member => ⟨receives p member, by decide +kernel⟩, by unfold NoGainCut; decide +kernel⟩
  obtain ⟨who, rfl⟩ := who_of (by decide +kernel) is
  revert has
  cases who
  all_goals decide +kernel

/-- The next slot is later: the wind-down starts now, and the market is resolved then. -/
private theorem next : (chain late).slot ≤ (chain late).slot + 1 ∧ (chain late).slot < (chain late).slot + 1 := by
  decide +kernel

/-- The sentence at these premises: after the release, Ann and Bob have no money left in the DEX. -/
theorem bothLeave : ∃ c₁ c', Released c₁ dep.progId dex market ∧
    Headline.money c' ann = 0 ∧ Headline.money c' bob = 0 := by
  obtain ⟨dead, holders, here, order, can, -⟩ := premisesMet
  obtain ⟨-, -, -, c₁, c', -, -, -, -, released, -, -, -, all⟩ := EverybodyOut.everybodyLeavesADeadMarket dep
    (chain late) dex market [ann, bob] (fun _ => annTokens) _ dead holders next.1 (.inl next.2) here order can
  exact ⟨c₁, c', released, (all ann (by decide)).2.1, (all bob (by decide)).2.1⟩

end Percolator.Core.Proofs.DeadExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.DeadExample."
