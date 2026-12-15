/-
  toly-newproofs2 W2 (residual of #175), percolator-lean 2608670.
  `CompiledCore21Step.core14` / `.trade` (AbstractCore21TierA.lean:38-43), `Compiled6ProgStep.insLp`/`.bufLp`
  (AbstractComp6Demo.lean:203-208) and `CompiledFullStep.compLp` (AbstractCompLpDemo.lean:226) all require
  `ConcreteForeignVaultFrame progId dexKey c c'` (AbstractCore21MultiDex.lean:23-26). The only discharge in the
  tree is for InitDex (AbstractCore21TierA.lean:124). This lemma: any step that leaves DEX `dexKey`'s record
  unchanged but changes the bytes of its vault PDA account falsifies the premise; F2_ForeignInflowGenesis.lean
  runs such a compiled Op 7 (Carol withdraws 1 atom on DEX B into DEX A's vault).
  The Layer-2 isolation it is lifted to (`ForeignVaultIsolated`, AbstractCore21Helpers.lean:56-73) only
  forbids foreign steps that DEBIT the vault, so the concrete premise is strictly stronger than what Layer 2 uses.
-/
import Percolator.Verify.AbstractCore21TierA

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21MultiDex

namespace TolyNewproofs2.W2

theorem inflow_falsifies_foreign_frame {progId dexKey : Pubkey} {c c' : AccountDb} {dA va va' : ChainAcct}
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

/-- Hence such a step can never be fed to `CompiledCore21Step.core14` (the only constructor whose
    compiled slice contains Op 7 WithdrawCollateral). -/
theorem inflow_blocks_core14_ctor {progId dexKey : Pubkey} {hCpi : VerifyCpiHandler} {c c' : AccountDb}
    {dA va va' : ChainAcct}
    (hA : c.accts dexKey = some dA) (hIs : IsDexAcct progId dA) (hA' : c'.accts dexKey = some dA)
    (hv : c.accts (dexOf dA).vaultPda = some va) (hv' : c'.accts (dexOf dA).vaultPda = some va')
    (hne : va'.data ≠ va.data) :
    ¬ (Percolator.Verify.AbstractCore14Demo.CompiledCore14Step progId dexKey hCpi c c' ∧
        ConcreteForeignVaultFrame progId dexKey c c') :=
  fun h => inflow_falsifies_foreign_frame hA hIs hA' hv hv' hne h.2

end TolyNewproofs2.W2

#print axioms TolyNewproofs2.W2.inflow_falsifies_foreign_frame
#print axioms TolyNewproofs2.W2.inflow_blocks_core14_ctor
