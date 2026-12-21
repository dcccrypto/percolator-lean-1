import Percolator.LimitMatcher.Proofs.Crank
import Percolator.LimitMatcher.Proofs.Caller
import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.PromiseCompanionFootprints

/-!
# Percolator.LimitMatcher.Proofs.Ops

Promises 3–6 (Op 0 `InitBook`, Op 2 `FillOrders`), 9 (no foreign account changes, from the
compiled-dispatch write footprint `limitMatcher_exec_foreign_kept`) and 10 (unknown opcodes).
-/
namespace Percolator.LimitMatcher.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.HandlerContract LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.LimitMatcher Percolator.LimitMatcher.Audit

theorem split3 {ms : List TxAccMeta} (h : 3 ≤ ms.length) :
    ∃ (h0 : 0 < ms.length) (h1 : 1 < ms.length) (h2 : 2 < ms.length),
      ms = ms[0] :: ms[1] :: ms[2] :: ms.drop 3 := by
  match ms, h with
  | _ :: _ :: _ :: _, _ => exact ⟨by simp, by simp, by simp, rfl⟩

theorem split4 {ms : List TxAccMeta} (h : 4 ≤ ms.length) :
    ∃ (h0 : 0 < ms.length) (h1 : 1 < ms.length) (h2 : 2 < ms.length) (h3 : 3 < ms.length),
      ms = ms[0] :: ms[1] :: ms[2] :: ms[3] :: ms.drop 4 := by
  match ms, h with
  | _ :: _ :: _ :: _ :: _, _ => exact ⟨by simp, by simp, by simp, by simp, rfl⟩

/-! ### Op 0 `InitBook` -/

theorem initBookFreshAndSigned_proved : InitBookFreshAndSigned := by
  intro c pid ms sg ix S hIx hTag hOk
  obtain ⟨post, hRun⟩ := step_ok_of_succeeded hOk
  rw [run_eq S, dispatch_handler S hTag hIx, sel0] at hRun
  unfold handleInitBook at hRun
  svm_symexec hRun
  obtain ⟨h4, rfl, rfl, rfl, rfl, -, rfl⟩ := strict4 S hparse
  obtain ⟨h0, h1, h2, h3, hms⟩ := split4 h4
  simp only [sP, TxSlotBundle.sPreCpi_readU8, TxSlotBundle.sPreCpi_readU32, TxSlotBundle.sPreCpi_readU64,
    TxSlotBundle.sPreCpi_readPubkey] at hreq hreq_1 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8
  have sz0 := size_of_len S h0 hreq_4
  have sz3 := size_of_len S h3 hreq_7
  refine ⟨ms[0], ms[1], ms[2], ms[3], ms.drop 4, hms, signer_of_read S h0 hreq, signer_of_read S h1 hreq_1,
    owner_of_read S h0 hreq_3, sz0, ?_, ?_, sz3, ?_⟩
  · exact (rd32 S h0 sz0 BookOff.magic (by decide)).symm.trans hreq_5
  · exact (S.facts 3 h3).owner.symm.trans (hreq_6.trans (key_of_read S h2))
  · exact (rd32 S h3 sz3 DexOff.magic (by decide)).symm.trans hreq_8

theorem initBookRejectsHijack_proved : InitBookRejectsHijack := by
  intro c pid ctx owner rest sg ix
  dsimp only
  intro S hIx hTag hBad
  have hNo : lmOk c pid (ctx :: owner :: rest) sg ix = false := by
    cases hOk : lmOk c pid (ctx :: owner :: rest) sg ix with
    | false => rfl
    | true =>
      obtain ⟨m0, m1, _, _, rest', hms, hS0, hS1, _, _, hMag, _⟩ :=
        initBookFreshAndSigned_proved c pid _ sg ix S hIx hTag hOk
      simp only [List.cons.injEq] at hms
      obtain ⟨rfl, rfl, _⟩ := hms
      rcases hBad with h | h | h
      · exact absurd hS0 h
      · exact absurd hS1 h
      · exact absurd hMag h
  exact ⟨hNo, accts_of_fail hNo⟩

/-! ### Op 2 `FillOrders` -/

theorem fillOrdersOwnPortfolioOnly_proved : FillOrdersOwnPortfolioOnly := by
  intro c pid ms sg ix S hIx hTag hOk
  obtain ⟨post, hRun⟩ := step_ok_of_succeeded hOk
  rw [run_eq S, dispatch_handler S hTag hIx, sel2] at hRun
  have hRun2 := hRun
  unfold handleFillOrders at hRun2
  svm_symexec hRun2
  obtain ⟨_, _, hCaller, -⟩ := (bind_ok_iff ..).mp hRun2
  obtain ⟨-, rfl, rfl, rfl, -, rfl⟩ := strict3 S hparse
  obtain ⟨ctx, sysv, lp, ixs, prog, hP, hOwn, hLen, hMag, hPau, hLpOwn, hLpLen, hLpMag, hLpDex, hLpOwner,
    hLpCtx, hSysKey, -⟩ := Percolator.Verify.AbstractCompanionSuite.limitMatcher_match_checks_lpPfl_and_caller hRun
  obtain ⟨h3, rfl, rfl, rfl, rfl, rfl⟩ := strict3 S hP
  obtain ⟨h0, h1, h2, hms⟩ := split3 h3
  simp only [sP, TxSlotBundle.sPreCpi_readU8, TxSlotBundle.sPreCpi_readU32, TxSlotBundle.sPreCpi_readU64,
    TxSlotBundle.sPreCpi_readPubkey] at hOwn hLen hMag hPau hLpOwn hLpLen hLpMag hLpDex hLpOwner hLpCtx hSysKey
  have sz0 := size_of_len S h0 hLen
  have sz2 := size_of_len S h2 hLpLen
  obtain ⟨t0, t3, t5, tP, tOp⟩ := topIx_lift S h1 hCaller
  simp only [sP, TxSlotBundle.sPreCpi_readPubkey] at t0 t3 t5 tP
  refine ⟨ms[0], ms[1], ms[2], ms.drop 3, hms, ⟨(S.facts 0 h0).owner.symm.trans (hOwn.trans S.progIdRead), sz0, ?_⟩,
    ?_, ?_, ?_, sz2, ?_, ?_, ?_, ?_, ?_, tOp, ?_, ?_, ?_⟩
  · exact (rd32 S h0 sz0 BookOff.magic (by decide)).symm.trans hMag
  · exact (rd8 S h0 sz0 BookOff.paused (by decide)).symm.trans hPau
  · exact (S.facts 1 h1).key.symm.trans hSysKey
  · exact (S.facts 2 h2).owner.symm.trans (hLpOwn.trans (rdKey S h0 sz0 BookOff.percolatorProg (by decide)))
  · exact (rd32 S h2 sz2 PflOff.magic (by decide)).symm.trans hLpMag
  · exact (rdKey S h2 sz2 PflOff.dex (by decide)).symm.trans (hLpDex.trans (rdKey S h0 sz0 BookOff.dex (by decide)))
  · exact (rdKey S h2 sz2 PflOff.owner (by decide)).symm.trans
      (hLpOwner.trans (rdKey S h0 sz0 BookOff.owner (by decide)))
  · exact (rdKey S h2 sz2 PflOff.matcherCtx (by decide)).symm.trans (hLpCtx.trans (S.facts 0 h0).key)
  · exact tP.symm.trans (rdKey S h0 sz0 BookOff.percolatorProg (by decide))
  · exact t0.symm.trans (rdKey S h0 sz0 BookOff.dex (by decide))
  · exact t3.symm.trans (key_of_read S h2)
  · exact t5.symm.trans (key_of_read S h0)

theorem fillOrdersRejectsForeign_proved : FillOrdersRejectsForeign := by
  intro c pid ctx sysv lp rest sg ix
  dsimp only
  intro S hIx hTag hBad
  have hNo : lmOk c pid (ctx :: sysv :: lp :: rest) sg ix = false := by
    cases hOk : lmOk c pid (ctx :: sysv :: lp :: rest) sg ix with
    | false => rfl
    | true =>
      obtain ⟨m0, m1, m2, rest', hms, _, hPau, hSys, _, _, _, _, hOwner, hCtx, _⟩ :=
        fillOrdersOwnPortfolioOnly_proved c pid _ sg ix S hIx hTag hOk
      simp only [List.cons.injEq] at hms
      obtain ⟨rfl, rfl, rfl, _⟩ := hms
      rcases hBad with h | h | h | h
      · exact absurd hOwner h
      · exact absurd hCtx h
      · exact absurd hPau h
      · exact absurd hSys h
  exact ⟨hNo, accts_of_fail hNo⟩

/-! ### Zero custody and unknown opcodes -/

theorem neverTouchesForeignAccounts_proved : NeverTouchesForeignAccounts := by
  intro c pid ms sg ix S k a hk hOwn hLam
  have h := Percolator.Verify.PromiseCompanionFootprints.limitMatcher_exec_foreign_kept (hCpi := defaultCpiHandler)
    S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
  rw [executeChainTxnWithCpi_default] at h
  exact h k a hk hOwn hLam

theorem rejectsUnknownOpcode_proved : RejectsUnknownOpcode := by
  intro c pid ms sg ix S hBad
  have hNo : lmOk c pid ms sg ix = false := by
    cases hOk : lmOk c pid ms sg ix with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨post, hRun⟩ := step_ok_of_succeeded hOk
      rw [run_eq S] at hRun
      rcases hBad with h0 | h6
      · unfold LimitMatcher.dispatch at hRun
        svm_symexec hRun
        have hInj := SvmStep.ok.inj ((valid S).parseIxOnly_valid.symm.trans hparse)
        have hl := hInj.1
        simp only [Prod.mk.injEq] at hl
        obtain ⟨-, -, rfl, -⟩ := hl
        have := UInt64.le_iff_toNat_le.mp hreq
        simp [h0] at this
      · have hIx : 0 < ix.size := by
          rcases Nat.eq_zero_or_pos ix.size with hz | hp
          · exfalso
            have : byteArrayRead ix 0 = 0 := by
              unfold byteArrayRead; simp [hz]
            rw [this] at h6; simp at h6
          · exact hp
        rw [dispatch_handler S rfl hIx, selectOp_past (n := 6) h6 (by decide)] at hRun
        cases hRun
  exact ⟨hNo, accts_of_fail hNo⟩

end Percolator.LimitMatcher.Proofs
