import Percolator.Core.Audit.TradeAndLiq
import Percolator.Core.Dispatch
import Percolator.Verify.InsPoolRuns
import Percolator.Verify.InsPoolNav
import Percolator.Core.Impl.SimpleOpsDsl
import Percolator.Core.Impl.AdminOpsDsl
import Percolator.RewardModule
import Percolator.Vault.Audit.Vault
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.WitnessAuto

/-!
Four docstrings of generated promises say more than the program does.
1. `InsPoolRuns.protected_payout_never_shrinks`: "Whatever other users do". A permissionless Core Op 10
   by another trader fronts a winner's profit out of the pool's insurance, and the waiting payout halves.
2. `ResolveWinnerHaircut.resolve_winner_haircut_bound`: "winners together lose at most `U`". Op 17
   rounds each claim down, so two winners can lose more than `U`.
3. `RewardResolvedDrain.reward_resolved_submin_zero_virt_clears`: "A resolved market's final reward drain runs
   without virtual bids". `startEpochTail` does that only for a pot below `minBatchQuote` (or of 1).
4. `VaultAmmExitTrigger.vault_amm_exit_trigger_iff`: "exactly when". Op 7 also needs a pending withdrawal.
-/
namespace Percolator.Witness.InsQueueFronting
open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.InsuranceModule Percolator.Verify

abbrev pid : Pubkey := ⟨1, 0, 0, 0⟩
abbrev dexKey : Pubkey := ⟨10, 0, 0, 0⟩
abbrev mktKey : Pubkey := ⟨11, 0, 0, 0⟩
abbrev bobPfl : Pubkey := ⟨12, 0, 0, 0⟩

/-- `V = 1000 = I`. -/
def dexAcct : ChainAcct := ⟨dexKey, pid, 1, patchFieldList Dex.size.toNat
  [(0, [0x50, 0x44, 0x45, 0x58]), (88, u64ToLeBytes 1000), (104, u64ToLeBytes 1000)], false⟩

/-- Active market, `maxFrontBps = 5000`, insurance 1000, one winner with 500 of profit that no loser has paid yet. -/
def mktAcct : ChainAcct := ⟨mktKey, pid, 1, patchFieldList Market.size.toNat
  [(0, [0x4D, 0x4B, 0x54, 0x50, STATUS_ACTIVE]), (6, [0x88, 0x13]), (8, u64ToLeBytes 7), (16, pubkeyToBytes dexKey),
   (80, u64ToLeBytes 100), (184, u64ToLeBytes 1000), (192, u64ToLeBytes 500), (224, u64ToLeBytes 1),
   (272, u64ToLeBytes 1), (280, u64ToLeBytes 1), (288, u64ToLeBytes 1)], false⟩

/-- Bob's portfolio: a long leg with 500 of unrealized profit. -/
def bobAcct : ChainAcct := ⟨bobPfl, pid, 1, patchFieldList PflOff.size.toNat
  [(0, [0x50, 0x46, 0x4C, 0x4F]), (24, pubkeyToBytes dexKey), (144, [1, 1]), (152, u64ToLeBytes 7),
   (160, pubkeyToBytes mktKey), (192, u64ToLeBytes 1), (208, u64ToLeBytes 500)], false⟩

def before : Chain := WitnessAuto.mkChain 5 [dexAcct, mktAcct, bobAcct]
/-- Op 10 `RefreshLeg` on Bob's leg, with no signer. -/
def after : Chain := runCore before pid (refreshLegMetas dexKey mktKey bobPfl) [] refreshLegIx

def mkt (c : Chain) : Market := Market.readBytes (c.acctOrEmpty mktKey).data

/-- The real dispatcher accepts, insurance falls from 1000 to 500, and 500 is now fronted. -/
theorem refresh_fronts :
    coreOk before pid (refreshLegMetas dexKey mktKey bobPfl) [] refreshLegIx = true ∧
    ((mkt before).insurance, (mkt before).insFronted, (mkt before).maxFrontBps) = (1000, 0, 5000) ∧
    ((mkt after).insurance, (mkt after).insFronted, (mkt after).status) = (500, 500, STATUS_ACTIVE) := by
  decide +kernel

/-- Alice waits with 100 of 1000 shares and a cap of 100: she would get 100 before Bob's refresh, and 50 after it. -/
theorem waiting_payout_halves :
    min (insWithdrawPayoutNat 100 (mkt before).insurance.toNat 1000) 100 = 100 ∧
    min (insWithdrawPayoutNat 100 (mkt after).insurance.toNat 1000) 100 = 50 := by
  have h := refresh_fronts.2
  have h1 : (mkt before).insurance = 1000 := (Prod.mk.inj h.1).1
  have h2 : (mkt after).insurance = 500 := (Prod.mk.inj h.2).1
  rw [h1, h2]
  decide

/-- Bob's step is a `front` step of the sibling model `InsPoolNav`. -/
theorem is_front_step : InsPoolNav.Step ⟨1000, 0, 1000, false⟩ ⟨500, 500, 1000, false⟩ :=
  .front ⟨1000, 0, 1000, false⟩ 500 (by decide) rfl

/-- `InsPoolRuns.OtherStep` cannot make that move, in any number of steps. -/
theorem not_an_otherStep_run :
    ¬ Ripsolve.Flat.Runs (InsPoolRuns.OtherStep 100 100) ⟨1000, 1000, 100⟩ ⟨500, 1000, 100⟩ := fun run =>
  absurd (InsPoolRuns.protected_payout_never_shrinks (cap := 100) (by decide) run (by decide) (by decide) (by decide))
    (by decide)

/-! ### 2. Rounding of resolved claims -/

/-- Op 16 with a pool of 1 and two winners of 1 each sets the rate `1 / 2`, so the uncovered loss is `U = 1`. -/
theorem resolve_rate : ((resolveMarketHandler.compute (0, 1, 2, (1, 0, 0, 0), (1, 0, 0, 0), true, false, false) 0).eval.toOption.map
    fun r => (r.2.1, r.2.2.1.1)) = some (1, 1) := by decide +kernel

/-- Each of the two Op 17 claims then succeeds and pays 0: capital stays 0 and the pool keeps its 1. The winners
together lose 2, more than `U = 1`. -/
theorem both_claims_pay_zero :
    (claimCompute ((0, 1, 1, 2), (1, 2, 1, 0, 0)) 0).eval.toOption = some (1, 1, 0, 0, 1) ∧
    (claimCompute ((0, 1, 1, 2), (1, 1, 1, 0, 0)) 0).eval.toOption = some (1, 1, 0, 0, 0) := by decide +kernel

/-! ### 3. Virtual bids on a resolved market's normal-size pot -/

/-- The expression at `RewardModule.lean` `startEpochTail`: virtual bids of a terminal market. -/
def terminalVirt (pot minBatch rate : Nat) : Nat :=
  if pot < minBatch ∨ pot = 1 then 0 else RewardModule.virtBidsCappedNat pot rate

/-- Resolved market, pot 1000, `minBatchQuote` 100, rate 1: 1000 virtual bids, so a real bid of 1000 clears only half
of the pot and 500 roll over. -/
theorem terminal_pot_not_cleared :
    terminalVirt 1000 100 1_000_000 = 1000 ∧
    RewardModule.epochQuotePaidNat 1000 1000 (terminalVirt 1000 100 1_000_000) = 500 ∧
    RewardModule.epochRolloverNat 1000 1000 (terminalVirt 1000 100 1_000_000) = 500 := by decide +kernel

/-! ### 4. The AMM exit trigger without a pending withdrawal -/

/-- With no pending withdrawal the stated trigger can hold (margin 21, equity 100), but Op 7's condition never does. -/
theorem trigger_without_pending :
    ((0 : UInt64) > 100 ∨ ((21 : UInt64) > 0 ∧ (21 : UInt64) > 100 / 5)) ∧
    ∀ v p, v.totalPendingShares = 0 → ¬ Percolator.Vault.Audit.AmmExitLiquidityShortfall v p := by
  refine ⟨by decide, fun v p h0 h => ?_⟩
  have pos := h.2.1
  rw [h0] at pos
  exact absurd pos (by decide)

end Percolator.Witness.InsQueueFronting

#print axioms Percolator.Witness.InsQueueFronting.refresh_fronts
#print axioms Percolator.Witness.InsQueueFronting.waiting_payout_halves
#print axioms Percolator.Witness.InsQueueFronting.not_an_otherStep_run
#print axioms Percolator.Witness.InsQueueFronting.both_claims_pay_zero
#print axioms Percolator.Witness.InsQueueFronting.terminal_pot_not_cleared
#print axioms Percolator.Witness.InsQueueFronting.trigger_without_pending
