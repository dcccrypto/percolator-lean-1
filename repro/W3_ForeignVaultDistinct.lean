/-
  toly-f2-recheck W3, percolator-lean ed866f6 (after "discharge ConcreteForeignVaultFrame").
  The new constructors (`compiledCore21_of_foreignDep/Liq`, AbstractCore21TierA.lean:265-290) and the
  `*_foreignVaultFrame` theorems (AbstractCore21ForeignFrame.lean:36-166) need `ForeignVaultDistinct`
  (AbstractCore21ForeignFrame.lean:21-25). Its last conjunct `kTok ≠ (dexOf dA).vaultPda` (line 25) is
  about the counterparty token account `metas[3]` (`metas[5]` for ClaimReward). Op 7 / 9 / 12 / ClaimReward
  reject only `kTok == their OWN vault` (Core/VaultOps.lean:73,156,224,257; TradeAndLiqOps.lean:201), so
  Carol's step (kTok = DEX A's vault PDA) is a real compiled step for which the premise is FALSE.
  (1) w3_distinct_false: with kTok = A's vault the premise is refutable (no hypotheses on the step).
  (2) w3_frame_false_of_inflow: the frame itself is false for such a step (same as W2), so there is no
      other route: the premise cannot be weakened away, only the per-step frame can be replaced.
-/
import Percolator.Verify.AbstractCore21TierA

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21MultiDex Percolator.Verify.AbstractCore21ForeignFrame

namespace TolyF2Recheck.W3

theorem w3_distinct_false {progId dexKey : Pubkey} {c : AccountDb} {kD : Pubkey} {dA : ChainAcct}
    (hA : c.accts dexKey = some dA) (hIs : IsDexAcct progId dA) :
    ¬ ForeignVaultDistinct progId dexKey c kD (dexOf dA).vaultPda := by
  intro h
  exact (h.2 dA hA hIs).2 rfl

theorem w3_frame_false_of_inflow {progId dexKey : Pubkey} {c c' : AccountDb} {dA va va' : ChainAcct}
    (hA : c.accts dexKey = some dA) (hIs : IsDexAcct progId dA) (hA' : c'.accts dexKey = some dA)
    (hv : c.accts (dexOf dA).vaultPda = some va) (hv' : c'.accts (dexOf dA).vaultPda = some va')
    (hne : va'.data ≠ va.data) :
    ¬ ConcreteForeignVaultFrame progId dexKey c c' := by
  intro h
  obtain ⟨h1, _⟩ := h dA hA hIs ⟨dA, hA', hIs, rfl⟩
  obtain ⟨a', ha', _, hd⟩ := h1 va hv
  rw [hv'] at ha'
  cases ha'
  exact hne hd

end TolyF2Recheck.W3

#print axioms TolyF2Recheck.W3.w3_distinct_false
#print axioms TolyF2Recheck.W3.w3_frame_false_of_inflow
