import Percolator.Core.Proofs.EverybodyOutDex
import Percolator.Core.Proofs.StoryNever

/-! # The premises of `everybodyLeavesTheDex` are met

The story's history at slot 1200: both markets of the DEX have prices that are too old. Ann has a position in each of
the two, so has Cleo, and Bob has one in the first. Nobody else has a position. No gain is cut in either market, so the
sentence also says what each of them gets. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOutDexExample
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exit
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Proofs.Story Percolator.Core.Proofs.EverybodyOutDex

private def into (p : Pubkey) : Pubkey := if p = cleo then cleoTokens else annTokens

private theorem holds (who : Who) : positions (chain silent) who.place =
    legsOf [annSettled, annSecond] [bobLess] [cleoHeld, cleoSecond] who :=
  last_positions (w := silent) rfl rfl rfl who

private theorem reached_silent : Reached Percolator.Core.program dep (chain silent) :=
  reached (way_withMarket.trans way_silent)

private theorem vault_is : vaultOf (chain silent) dex = vault := by decide +kernel

private theorem sizes (k : Pubkey) : ((chain silent).acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH :=
  Nat.le_trans (size_le small_silent k) (by decide)

private theorem dead (m : Pubkey) (member : m ∈ [market, second]) : DeadMarket dep (chain silent) dex m := by
  have v : (dexAt (chain silent) dex).vaultPda = vault := vault_is
  refine ⟨reached_silent, by decide +kernel, v ▸ onlyItSigns.1, v ▸ by decide +kernel, sizes, ?_⟩
  revert m
  decide +kernel

private theorem order : TokenInOrder (chain silent) dex where
  mint := by decide +kernel
  vault := by decide +kernel
  unfrozen := by decide +kernel
  sizes k := Nat.le_trans (size_le small_silent k) (by decide)

private theorem receives (p : Pubkey) (member : p ∈ [ann, bob, cleo]) : CanReceive (chain silent) dex p (into p) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ChainAcct.isInitSplTokenV1
    revert p
    decide +kernel
  all_goals
    revert p
    decide +kernel

/-- Ann and Cleo have positions in two markets each. -/
theorem twoMarkets : ∀ p ∈ [ann, cleo], (∃ l ∈ positions (chain silent) p, l.market = market) ∧
    ∃ l ∈ positions (chain silent) p, l.market = second := by
  have one := holds .one
  have three := holds .three
  unfold Who.place at one three
  dsimp only at one three
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  rw [one, three]
  decide +kernel

theorem premisesMet : Reached Percolator.Core.program dep (chain silent) ∧ DexOf (chain silent) dep.progId dex ∧
    OnlyItSigns dep (vaultOf (chain silent) dex) ∧ tokens (chain silent) (vaultOf (chain silent) dex) < most ∧
    TokenInOrder (chain silent) dex ∧ AllOver dep (chain silent) dex [market, second] ∧
    AllHolders (chain silent) dep.progId dex [market, second] [ann, bob, cleo] ∧
    (∀ p ∈ [ann, bob, cleo], CanReceive (chain silent) dex p (into p) ∧
      tokens (chain silent) (into p) + tokens (chain silent) (vaultOf (chain silent) dex) < 2 ^ 64) ∧
    ∀ m ∈ [market, second], NoGainCut (chain silent) m [ann, bob, cleo] := by
  refine ⟨reached_silent, by decide +kernel, vault_is ▸ onlyItSigns.1, vault_is ▸ by decide +kernel, order,
    ⟨by decide +kernel, fun m member => .inl (dead m member)⟩,
    ⟨by decide +kernel, by decide +kernel, fun p is _ => ?_, fun p member => ?_⟩,
    fun p member => ⟨receives p member, ?_⟩, ?_⟩
  · obtain ⟨who, rfl⟩ := who_of (w := silent) (by decide +kernel) is
    cases who
    all_goals decide +kernel
  · have one := holds .one
    have two := holds .two
    have three := holds .three
    unfold Who.place at one two three
    dsimp only at one two three
    revert p
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [one, two, three]
    decide +kernel
  · rw [vault_is]
    revert p
    decide +kernel
  · unfold NoGainCut
    have one := holds .one
    have two := holds .two
    have three := holds .three
    unfold Who.place at one two three
    dsimp only at one two three
    simp only [List.map_cons, List.map_nil, one, two, three]
    decide +kernel

/-- The next slot is later: the wind-downs start now, and the markets are resolved then. -/
private theorem next : (chain silent).slot ≤ (chain silent).slot + 1 ∧
    (chain silent).slot < (chain silent).slot + 1 := by
  decide +kernel

/-- The sentence at these premises: calls that nobody signs release both markets, one slot apart, then the three
withdraw, and none of them has a position or money left in the DEX. -/
theorem allLeave : ∃ first calls c₀ c₁ c', Unsigned dep.progId (chain silent) first c₀ ∧
    Unsigned dep.progId { c₀ with slot := (chain silent).slot + 1 } calls c₁ ∧
    (∀ m ∈ [market, second], Released c₁ dep.progId dex m) ∧
    Leave dep.progId dex c₁ (asking c₁ ([ann, bob, cleo].map fun p => (p, into p))) c' ∧
    ∀ p ∈ [ann, bob, cleo], positions c' p = [] ∧ Headline.money c' p = 0 := by
  obtain ⟨reached, is, signs, few, order, over, holders, can, -⟩ := premisesMet
  obtain ⟨first, calls, c₀, c₁, c', -, -, wound, run, released, -, leave, -, all⟩ := everybodyLeavesTheDex dep
    (chain silent) dex [market, second] [ann, bob, cleo] into _ reached is signs few order over holders can next.1
    (.inl next.2)
  exact ⟨first, calls, c₀, c₁, c', wound, run, released, leave, fun p member => ⟨(all p member).1, (all p member).2.1⟩⟩

end Percolator.Core.Proofs.EverybodyOutDexExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.EverybodyOutDexExample."
