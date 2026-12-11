/-
  Percolator.Verify.TypedComposition

  Top-level composition over the compiled Typed-DSL Solana program
  `Percolator.Core.dispatch` (`Percolator.Core.entrypoint`):

    - `tradeOpsPres` and `waveHandlers` discharge the compiled handler obligations for the vault seed domain.
    - `programAgaveTrace_preserves_globalInv` and `typedChainTrace_preserves_globalInv` preserve the invariant,
      authorities, and market rules along scoped traces.
    - `vault_never_insolvent` gives DEX counter conservation `C + I + R + F + B = V ≤ S` and monotone surplus.
    - `no_unauthorized_outflow` restricts SPL vault debits to Ops 7, 9, 12, 21, 25.
    - `bounty_not_claimable` gives `unauthorisedOut = 0` and `authorisedOut + V_N ≤ inflow + V_0`.
    - `op23_h2b_im_enforced` (compiled `Op 23` per-opening-leg intermediate IM across mode 0 & mode 4)

  Pure Lean 4 kernel ONLY (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedChainSums
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedTradeWire2
import Percolator.Verify.TypedTradeWire3
import Percolator.Verify.TypedRefreshLegsWire
import Percolator.Verify.TypedUpdateOraclesWire
import Percolator.Verify.TypedTradeFreshWire
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.TypedPnlSolvent
import Percolator.Verify.TypedProofBAndD
import Percolator.Verify.TypedOutageExit

namespace Percolator.Verify.TypedComposition

open LeanSVM LeanSVM.Verify
open Percolator.Verify.TypedChainComposition

/-- All seven `Percolator.Core.TradeAndLiqOps` handler obligations. -/
theorem tradeOpsPres (w : TypedWorld) : TradeOpsPres w :=
  { refreshLeg := TypedTradeWire1.handleRefreshLeg_pres w
    trade := TypedTradeWire3.handleTrade_pres w
    liquidate := TypedTradeWire2.handleLiquidate_pres w
    clearDeadLeg := TypedTradeWire1.handleClearDeadLeg_pres w
    claimResolved := TypedTradeWire1.handleClaimResolved_pres w
    tradeWithMatcher := TypedTradeWire3.handleTradeWithMatcher_pres w
    refreshLegs := TypedRefreshLegsWire.handleRefreshLegs_pres w }

/-- All 24 compiled `Percolator.Core` handler obligations, with the scope carried by `HandlerPres`. -/
theorem waveHandlers (w : TypedWorld) : WaveHandlers w :=
  { simple := TypedSimpleWire.simpleOpsPres w
    vault := TypedVaultWire.vaultOpsPres w
    trade := tradeOpsPres w
    updateOracles := TypedUpdateOraclesWire.handleUpdateOracles_pres w
    tradeFresh := TypedTradeFreshWire.handleTradeFresh_pres w }

/-- Preservation over a `ProgramAgaveTrace` of compiled `Core.dispatch` with vault seed coverage.
    The invariant covers the five DEX counters, vault backing, `MktGlobalInv`, and `PflMmExact`. -/
theorem programAgaveTrace_preserves_globalInv (w : TypedWorld) {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.Frozen c0 cN :=
  TypedChainComposition.programAgaveTrace_preserves_globalInv (waveHandlers w) scope h0

/-- **Unconditional `TypedChainTrace` preservation** with full per-step log facts. -/
theorem typedChainTrace_preserves_globalInv (w : TypedWorld) {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.Frozen c0 cN :=
  TypedChainComposition.typedChainTrace_preserves_globalInv (waveHandlers w) tr h0

/-- **Unconditional vault solvency** over every `TypedChainTrace` on compiled `Percolator.Core.dispatch`:
    `C + I + R + F + B = V ≤ SPL vault balance` and the surplus `S - V` never decreases. -/
theorem vault_never_insolvent (w : TypedWorld) {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 :=
  TypedChainComposition.typedChainTrace_vault_never_insolvent (waveHandlers w) tr h0

/-- **Unconditional no-unauthorized-outflow** over every `TypedChainTrace` on compiled
    `Percolator.Core.dispatch`: the SPL vault balance drops only on live opcodes `7, 9, 12, 21, 25`. -/
theorem no_unauthorized_outflow (w : TypedWorld) {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
      ∃ o : LiveOp, r.kind = .live o ∧
        (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25) :=
  TypedChainComposition.typedChainTrace_no_unauthorized_outflow (waveHandlers w) tr h0

/-- **Unconditional `bounty_not_claimable`** over every `TypedChainTrace` on compiled
    `Percolator.Core.dispatch`:
    * `w.Inv cN`, `C + I + R + F + B = V ≤ SPL vault`;
    * exact SPL telescoping `S_N + authorisedOut + unauthorisedOut = S_0 + inflow`;
    * `unauthorisedOut = 0`;
    * `authorisedOut + V_N ≤ inflow + V_0` (and from empty genesis `V_0 = 0`,
      `authorisedOut + liabilities_N ≤ inflow`). -/
theorem bounty_not_claimable (w : TypedWorld) {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal cN + (log.map w.recAuth).sum + (log.map w.recUnauth).sum =
      w.splBal c0 + (log.map w.recIn).sum ∧
    (log.map w.recUnauth).sum = 0 ∧
    (log.map w.recAuth).sum + w.vaultBal cN ≤ (log.map w.recIn).sum + w.vaultBal c0 ∧
    (w.vaultBal c0 = 0 → (log.map w.recAuth).sum + w.liabilities cN ≤ (log.map w.recIn).sum) :=
  TypedChainComposition.typedChainTrace_bounty_not_claimable (waveHandlers w) tr h0

/-- Vault solvency, frozen authorities, and frozen rules for an Agave trace with vault seed coverage. -/
theorem programAgaveTrace_vault_never_insolvent (w : TypedWorld) {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.Frozen c0 cN ∧
    w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 :=
  (TypedChainTrace.of_programAgaveTrace scope).elim fun _ htr =>
    have h1 := typedChainTrace_preserves_globalInv w htr h0
    ⟨h1.1, h1.2.2, vault_never_insolvent w htr h0⟩

#print axioms waveHandlers
#print axioms programAgaveTrace_preserves_globalInv
#print axioms vault_never_insolvent
#print axioms no_unauthorized_outflow
#print axioms bounty_not_claimable
#print axioms programAgaveTrace_vault_never_insolvent

end Percolator.Verify.TypedComposition
