import Percolator.Core.Proofs.StoryShown
import Percolator.Core.Proofs.Strangers

/-!
# The premises of the page `Strangers` hold together, and its bound is reached

At `moved` the price is 1.08 and Bob has lost 80, which nobody has booked. Then strangers refresh Ann, refresh Bob and
take over a part of his position. His worth falls from 529,000,000 to 528,888,889, by 111,111. The fee on the units that
are gone is 111,111.18 of the smallest unit.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline Percolator.Core.Audit.Strangers

/-- A call that names no matcher of Bob and that he does not sign, while his one position is in the first market. -/
theorem without_bob {w w' : World} {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {l : Rec.Leg}
    {long short legs insurance lent : UInt64}
    (step : Leads w metas sg data w') (unsigned : bobKey ∉ sg) (owner : (portfolioAt (chain w) bob).owner = bobKey)
    (alone : (portfolioAt (chain w) bob).matcherCtx = Pubkey.zero)
    (other : byteArrayRead data 0 ≠ IxOp.updateOracle)
    (held : positions (chain w) bob = [l]) (at_ : l.market = market)
    (is : marketAt (chain w) market = live 1080000 1010 long short legs insurance lent)
    (room : (Exit.rawResult (live 1080000 1010 long short legs insurance lent) l).toNat ≤ 1000000000) :
    ∃ e, StepWithout dep bob (chain w) e (chain w') := by
  obtain ⟨calls, step⟩ := step
  refine ⟨_, step, ?_, fun x mem => ?_⟩
  · rintro ⟨metas', sg', data', calls', same, signs | ⟨named, -⟩⟩
    · cases same
      exact unsigned (owner ▸ signs)
    · exact named alone
  · rw [held] at mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨?_, ?_, ?_⟩
    · simp only [UpdatesPrice, decide_eq_true_eq]
      exact fun h => other h.1
    · rw [at_, is]
      exact show STATUS_ACTIVE ≠ STATUS_RESOLVED by decide
    · unfold Exit.NoGainCut
      rw [at_, is]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, held]
      rw [show [x].filter (·.market = market) = [x] by simp [at_]]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have : (live 1080000 1010 long short legs insurance lent).totalPosPnl.toNat = 0 := rfl
      have : most = 2 ^ 64 - 1 := rfl
      omega

/-- All premises of `atMostOneFee` at once. Bob loses units, his worth falls, and the bound is used up to a part of the
smallest unit. -/
theorem shown_strangers : ∃ es, Reached Percolator.Core.program dep (chain moved) ∧
    PortfolioOf (chain moved) program dex bob ∧
    HistoryPath (StepWithout dep bob) (chain moved) es (chain taken) ∧ es.length = 3 ∧
    worth (chain moved) bob - worth (chain taken) bob = 111111 ∧
    (feeOnAll (chain moved) bob : Int) - feeOnAll (chain taken) bob = 1111111776000000 := by
  obtain ⟨e1, one⟩ := without_bob (l := bobHeld) to_annFresh (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) moved_bob rfl moved_market (by decide +kernel)
  obtain ⟨e2, two⟩ := without_bob (l := bobHeld) to_bobFresh (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) annFresh_bob rfl annFresh_market (by decide +kernel)
  obtain ⟨e3, three⟩ := without_bob (l := bobSettled) to_taken (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) bobFresh_bob rfl bobFresh_market (by decide +kernel)
  refine ⟨[e1, e2, e3], reached_from way_moved, by decide +kernel, .entry one (.entry two (.entry three (.nil _))), rfl,
    ?_, ?_⟩
  · unfold worth money
    rw [moved_bob, taken_bob]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show marketAt (chain moved) bobHeld.market = _ from moved_market,
      show marketAt (chain taken) bobLess.market = _ from taken_market]
    decide +kernel
  · unfold feeOnAll
    rw [moved_bob, taken_bob]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show marketAt (chain moved) bobHeld.market = _ from moved_market,
      show marketAt (chain taken) bobLess.market = _ from taken_market]
    decide +kernel

/-- The first two of these calls take no unit of Bob, and cost him nothing: `allUnitsNoCost` at work. -/
theorem shown_no_cost : ∃ es, HistoryPath (StepWithout dep bob) (chain moved) es (chain bobFresh) ∧
    (∀ l ∈ positions (chain moved) bob, l.side ≠ SIDE_FLAT →
      ∃ l' ∈ positions (chain bobFresh) bob, l'.marketId = l.marketId ∧ l'.rawBasis = l.rawBasis) ∧
    money (chain bobFresh) bob < money (chain moved) bob ∧ worth (chain bobFresh) bob = worth (chain moved) bob := by
  obtain ⟨e1, one⟩ := without_bob (l := bobHeld) to_annFresh (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) moved_bob rfl moved_market (by decide +kernel)
  obtain ⟨e2, two⟩ := without_bob (l := bobHeld) to_bobFresh (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) annFresh_bob rfl annFresh_market (by decide +kernel)
  refine ⟨[e1, e2], .entry one (.entry two (.nil _)), ?_, ?_, ?_⟩
  · rw [moved_bob, bobFresh_bob]
    intro l mem _
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨bobSettled, List.mem_singleton_self _, rfl, rfl⟩
  · unfold money
    decide +kernel
  · unfold worth money
    rw [moved_bob, bobFresh_bob]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show marketAt (chain moved) bobHeld.market = _ from moved_market,
      show marketAt (chain bobFresh) bobSettled.market = _ from bobFresh_market]
    decide +kernel

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story.shown_strangers"
