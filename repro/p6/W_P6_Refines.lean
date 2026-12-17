/-
  toly-newproofs6 witnesses, percolator-lean 77c3989 (lean-svm 7dc0f93). Repo definitions only, no new axioms.

  K1 `refines_false_of_unchanged`: `percolator6_compiled_safety` (PromiseCrossProgram6.lean:226) needs
     `RefinesStep R (Cs i) (percolator6 .. i).step`: ONE abstract step per compiled transaction, with no stutter.
     Every abstract step changes the world (`percolator6_no_identity_step`, :237). So for any functional `R`, a
     compiled transaction that leaves the abstraction unchanged cannot be simulated.
  K2 `p6_vQueued_drop_needs_burn` / `p6_iQueued_drop_needs_burn`: in all six step relations, the vault (resp.
     insurance) queued-share count can only fall together with a share burn. There is no cancel step.
  K3 `compiled_vault_cancel_not_simulated`: Toly's own compiled forward theorem `vault_cancel_withdraw_exists`
     (PromiseVaultDelayedExitFwd.lean:43) gives a real `CancelWithdrawVault` that lowers `totalPendingShares`
     (vault +296) and keeps `totalShares` (+152). Any `R` that reads `vQueued` / `vShares` from those two fields
     refutes `RefinesStep` for the combined six-program step, from any state satisfying the vault invariant.
  K4 `coreworld_owner_refresh_takes_insurance`: in `CoreWorld`, an owner-signed `refreshLeg` on a market where the
     user has no leg moves the whole (global) insurance pool into the user's cash; no insurance authority signs.
     `MktInsStepLaw` (AbstractInsuranceSpecs.lean:68) forbids exactly that per market, so a refinement into
     `CoreStep` (#206 row A) cannot yield G5 (#206 row E).
-/
import Percolator.Verify.PromiseCrossProgram6
import Percolator.Verify.PromiseVaultDelayedExitFwd
import Percolator.Verify.PromiseCoreWorld

set_option autoImplicit false

namespace TolyNewproofs6

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractRelyGuarantee
open Percolator.Verify.PromiseCrossProgram6

/-! ## K1: no stutter -/

theorem refines_false_of_unchanged {α : Type} {R : α → W → Prop} {C : α → α → Prop} {r a cap : Nat} {i : Fin 6}
    (hFun : ∀ c s s', R c s → R c s' → s = s')
    {c c' : α} {s : W} (hR : R c s) (hR' : R c' s) (hC : C c c') :
    ¬ RefinesStep R C (percolator6 r a cap i).step := by
  intro h
  obtain ⟨s', hs', hst⟩ := h c c' s hR hC
  exact percolator6_no_identity_step hst (hFun _ _ _ hs' hR')

/-- The same for the interleaved six-program step. -/
theorem refines_multi_false_of_unchanged {α : Type} {R : α → W → Prop} {C : α → α → Prop} {r a cap : Nat}
    (hFun : ∀ c s s', R c s → R c s' → s = s')
    {c c' : α} {s : W} (hR : R c s) (hR' : R c' s) (hC : C c c') :
    ¬ RefinesStep R C (MultiModuleStep (percolator6 r a cap)) := by
  intro h
  obtain ⟨s', hs', hst⟩ := h c c' s hR hC
  cases hst with
  | step i hi => exact percolator6_no_identity_step hi (hFun _ _ _ hs' hR')

/-! ## K2: no cancel step in any of the six programs -/

theorem p6_vQueued_drop_needs_burn {cap : Nat} {i : Fin 6} {s s' : W}
    (hInv : s.vQueued ≤ s.vShares) (hStep : stepOf cap i s s') (hSh : s'.vShares = s.vShares) :
    s.vQueued ≤ s'.vQueued := by
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases hStep
  all_goals dsimp only at hSh ⊢
  all_goals omega

theorem p6_iQueued_drop_needs_burn {cap : Nat} {i : Fin 6} {s s' : W}
    (hInv : s.iQueued ≤ s.iShares) (hStep : stepOf cap i s s') (hSh : s'.iShares = s.iShares) :
    s.iQueued ≤ s'.iQueued := by
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases hStep
  all_goals dsimp only at hSh ⊢
  all_goals omega

/-! ## K3: a real compiled `CancelWithdrawVault` has no six-program counterpart -/

section K3
open Percolator.Verify.PromiseVaultDelayedExitFwd

theorem compiled_vault_cancel_not_simulated {P : AgavePolicy} {pid vault receipt owner : Pubkey} {ow : Bool}
    {tail : List TxAccMeta} {c : Chain} {ix : ByteArray}
    (S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid) (signed : P.Signed [owner])
    (Rc : Receipt pid vault receipt owner c) (tag : byteArrayRead ix 0 = 6) (packet : 0 < ix.size)
    (pend : u64 (c.acctOrEmpty receipt) 88 ≤ u64 (c.acctOrEmpty vault) 296)
    (pos : 0 < (u64 (c.acctOrEmpty receipt) 88).toNat)
    {R : Chain → W → Prop} {C : Chain → Chain → Prop}
    (hC : ∀ t, ExitStep P pid Percolator.PercolatorVault.dispatch S exitD t →
      C c (commitTx c (exitMetas vault receipt owner ow tail) [owner] t))
    (honest : ∀ c s, R c s → s.vQueued = (u64 (c.acctOrEmpty vault) 296).toNat ∧
      s.vShares = (u64 (c.acctOrEmpty vault) 152).toNat)
    {s : W} (hR : R c s) (hInv : s.vQueued ≤ s.vShares) {r a cap : Nat} :
    ¬ RefinesStep R C (MultiModuleStep (percolator6 r a cap)) := by
  obtain ⟨t, hX, hK, -, h296⟩ := vault_cancel_withdraw_exists S signed Rc tag packet pend
  intro hRef
  obtain ⟨s', hR', hStep⟩ := hRef _ _ s hR (hC t hX)
  cases hStep with
  | step i hi =>
    obtain ⟨q, sh⟩ := honest _ _ hR
    obtain ⟨q', sh'⟩ := honest _ _ hR'
    have hSh : s'.vShares = s.vShares := by rw [sh', sh, hK.totalShares]
    have hle := p6_vQueued_drop_needs_burn hInv hi hSh
    rw [q', q, h296, UInt64.toNat_sub_of_le _ _ pend] at hle
    have hp := UInt64.le_iff_toNat_le.mp pend
    omega

end K3

section K3b

/-! ## K5: only the vault program itself moves `vNav` -/

/-- Every step of a program other than PercolatorVault (index 1) keeps `vNav`. A Core trade the vault LP loses
    (its portfolio equity falls, the taker's rises) is a Core transaction, so with `vNav` read from the vault
    portfolio's equity it has no Core-step counterpart. -/
theorem p6_vNav_only_vault_moves {cap : Nat} {i : Fin 6} {s s' : W} (hi : i ≠ ⟨1, by decide⟩)
    (hStep : stepOf cap i s s') : s'.vNav = s.vNav := by
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl hi | (cases hStep <;> rfl)

end K3b

/-! ## K4: `CoreWorld` pools are global and free to re-split -/

section K4
open Percolator.Verify.PromiseCoreWorld

private def alice : Pubkey := ⟨1, 0, 0, 0⟩
private def mkt : Pubkey := ⟨3, 0, 0, 0⟩
private def mk0 : CoreMarket :=
  ⟨⟨0, 0, 0, 0, 0, 100⟩, ⟨alice, ⟨9, 0, 0, 0⟩, ⟨9, 0, 0, 0⟩, ⟨9, 0, 0, 0⟩⟩, .active, 1000, 0, 0⟩
private def w0 : CoreWorld :=
  { slot := 0, dexInit := true, markets := fun k => if k = mkt then some mk0 else none, users := [alice],
    pfl := fun _ => ⟨0, [], none⟩, vaultBalance := 100, insurancePool := 100, bankruptcyBuffer := 0,
    payoutPot := 0, feePool := 0, paidOut := fun _ => 0 }
private def o0 : Outcome := ⟨⟨100, [], none⟩, .active, 0, 0, 0, 0⟩

/-- Alice (flat, no leg on `mkt`, not the insurance authority `⟨9,0,0,0⟩`) signs one `refreshLeg` and the whole
    insurance pool becomes her cash; both states satisfy `CoreInv`. -/
theorem coreworld_owner_refresh_takes_insurance :
    ∃ w', CoreStep (.refreshLeg alice alice mkt) w0 w' ∧ w0.insurancePool = 100 ∧ w'.insurancePool = 0 ∧
      (w'.pfl alice).cash = (w0.pfl alice).cash + 100 ∧ ¬ (w0.pfl alice).HasLeg mkt ∧
      mk0.auth.insuranceAuth ∉ (CoreAction.refreshLeg alice alice mkt).signers ∧
      CoreInv w0 ∧ CoreInv w' := by
  have hOk : SettleOk w0 alice mkt mk0 o0 0 :=
    { registered := by simp [w0]
      market := by simp [w0]
      statusForward := by decide
      matcherKept := rfl
      otherLegsKept := fun _ _ => rfl
      valueConserved := by decide
      funded := by decide }
  refine ⟨_, .refreshLeg alice alice mkt mk0 o0 (.inr rfl) hOk, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CoreWorld.settle, CoreWorld.pay, put, o0, w0]
  · rintro ⟨l, hl, -⟩
    simp [w0] at hl
  · simp [CoreAction.signers, mk0, alice]
  · exact ⟨by simp [w0], by simp [FiveBucketConserved, CoreWorld.totalUserCash, w0]⟩
  · refine ⟨by simp [CoreWorld.settle, CoreWorld.pay, w0], ?_⟩
    simp [FiveBucketConserved, CoreWorld.totalUserCash, CoreWorld.settle, CoreWorld.pay, put, o0, w0]

end K4

end TolyNewproofs6

#print axioms TolyNewproofs6.refines_false_of_unchanged
#print axioms TolyNewproofs6.refines_multi_false_of_unchanged
#print axioms TolyNewproofs6.p6_vQueued_drop_needs_burn
#print axioms TolyNewproofs6.p6_iQueued_drop_needs_burn
#print axioms TolyNewproofs6.compiled_vault_cancel_not_simulated
#print axioms TolyNewproofs6.coreworld_owner_refresh_takes_insurance
#print axioms TolyNewproofs6.p6_vNav_only_vault_moves
