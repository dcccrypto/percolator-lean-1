import Percolator.Core.Proofs.QuickKeeper
import Percolator.Core.Proofs.LateKeeperShown

/-!
# The premises of `aQuickKeeperSavesTheBankruptcyBuffer` hold together

At `idle` all three have a portfolio, and every position of the first market is settled with a full lock. A margin pays
for five updates there. Then the price goes from 1.08 to 1.10.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.QuickKeeper

theorem idle_full : LocksFull (chain idle) program dex market := by
  intro p is l mem at_
  obtain ⟨who, rfl⟩ := who_of (by decide +kernel) is
  have full : ∀ l ∈ legsOf [annSettled, annSecond] [bobLess] [cleoHeld, cleoSecond] who, l.market = market →
      l.entryK = index (marketAt (chain idle) market) l.side ∧
        mm l (marketAt (chain idle) market) ≤ l.lockedMm.toNat := by
    intro l member there
    rw [idle_market]
    revert l member there
    cases who <;> decide +kernel
  have inside := (List.mem_filter.mp mem).1
  rw [last_positions (w := idle) rfl rfl rfl who] at inside
  exact full l inside at_

/-- All premises at once, with one price update of the market that is free. -/
theorem shown4i : ∃ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (quick : List TxEntry) (value : Nat),
    Reached Percolator.Core.program dep c ∧ MarketOf c dep.progId dex k ∧ LocksFull c dep.progId dex k ∧
    MarginPays (marketAt c k) 5 ∧
    HistoryPath (fun a e b => StepWithin dep k value a e b ∧ Uncut (marketAt a k)) c quick c' ∧
    KeySignsNothing (marketAt c k).bankruptcyBufferAuth quick ∧
    MarketOf c' dep.progId dex k ∧ (marketAt c' k).marketId = (marketAt c k).marketId ∧
    (marketAt c' k).status ≠ STATUS_RESOLVED ∧ updates k quick = 1 := by
  obtain ⟨calls, step⟩ := to_risen
  have bound : sideValue (marketAt (chain idle) market) ≤ 2000000000 := by
    rw [idle_market]
    decide +kernel
  have uncut : Uncut (marketAt (chain idle) market) := by
    rw [idle_market]
    unfold Uncut
    decide +kernel
  refine ⟨dep, dex, market, chain idle, chain risen, _, 2000000000, reached_from way_idle, by decide +kernel,
    idle_full, ?_, .entry ⟨⟨step, fun _ => bound⟩, uncut⟩ (.nil _), ?_, by decide +kernel, ?_, ?_, ?_⟩
  · rw [idle_market]
    unfold MarginPays
    decide +kernel
  · intro metas sg data cs member
    obtain ⟨-, rfl, -, -⟩ := TxEntry.ours.inj (List.mem_singleton.mp member)
    rw [idle_market]
    decide +kernel
  · rw [risen_market, idle_market]
    rfl
  · rw [risen_market]
    decide
  · unfold updates
    rw [List.filter_cons_of_pos]
    · rfl
    · exact decide_eq_true ⟨rfl, _, List.mem_cons_self, rfl⟩

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story.shown4i"
