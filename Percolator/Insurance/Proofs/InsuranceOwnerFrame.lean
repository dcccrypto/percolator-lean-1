/-
  Percolator.Insurance.Proofs.InsuranceOwnerFrame — Cross-op owner-only receipt frame across
  all `InsuranceModule` ops (`0..6` and unknown `≥ 7`): `owner_only_receipt_frame`.
-/
import Percolator.Insurance.Proofs.ExitFrames
import Percolator.Insurance.Proofs.InsuranceLedgerKit

namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

theorem owner_only_receipt_frame : OwnerOnlyReceiptFrame := by
  intro c pid rKey rec ms sg ix cpi S hLive hPidNz hCoreDist hOp0Cpi hRLk hROwn hRSz hRMag hRLam hNoSig
  by_cases hOk : insCpiOk c pid ms sg ix cpi = true
  · have hIxPos : 0 < ix.size := Classical.byContradiction fun h0 => by
      have hRej := dispatch_rejects_unknown_opcode c pid ms sg ix cpi S
        (Or.inl (Nat.eq_zero_of_not_pos h0))
      rw [hRej] at hOk
      cases hOk
    have hOpCases := RecordRun.opcode_of_ok (pid := pid) (cpi := cpi) (linked := []) S.bounds hIxPos hOk
    rcases hOpCases with hOp0 | hOp1 | hOp2 | hOp3 | hExit
    · -- Op 0 (`InitPool`)
      have hCpiDef := hOp0Cpi hIxPos hOp0
      subst hCpiDef
      have hOk0 : insOk c pid ms sg ix = true := hOk
      obtain ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, rest, p', hMsEq,
        _, _, _, _, _, _, _, _, hPoolPreOwn, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, hFrame⟩ :=
        initPoolCreatesBoundPool_proved c pid ms sg ix S hLive hIxPos hOp0 hOk0
      obtain ⟨pool2, payer2, rest2, hMs2, hPayerLive, _, _⟩ :=
        op0_payer_frame S hLive hPidNz hIxPos hOp0 hOk0
      rw [hMsEq] at hMs2
      obtain ⟨rfl, hRest2⟩ := List.cons.inj hMs2
      obtain ⟨rfl, _⟩ := List.cons.inj hRest2
      have hNe0 : rKey ≠ pool.key := by
        intro hEq
        subst hEq
        unfold Chain.acctOrEmpty at hPoolPreOwn
        rw [hRLk, hROwn] at hPoolPreOwn
        exact hPidNz hPoolPreOwn
      by_cases hk1 : rKey = payer.key
      · subst hk1
        exact hPayerLive rec hRLk hROwn hRLam (by
          rw [hRSz]
          decide)
      · exact ⟨rec, (hFrame rKey hNe0 hk1).trans hRLk, hROwn, rfl⟩
    · -- Op 1 (`Deposit`)
      obtain ⟨pool, receipt, owner, dex, mkt, srcTok, mint, vault, tok, core, rest, _, _,
        hMsEq, _, hOwnSg, ⟨hPoolOwn, hPoolSz, hPoolMag, hPoolCore, _⟩, _, _, _, _, _, _, hRecIf, _⟩ :=
        deposited_unlinked S.bounds hIxPos hOp1 hOk
      obtain ⟨pool2, receipt2, owner2, dex2, mkt2, srcTok2, mint2, vault2, tok2, core2, rest2,
        _, _, hMs2, _, _, _, _, _, _, _, _, _, _, _, hOtherFr⟩ :=
        op1_slot_frame S hPidNz hIxPos hOp1 hOk
      have hMsEq2 := hMsEq.symm.trans hMs2
      simp only [List.cons.injEq] at hMsEq2
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMsEq2
      have hNe0 : rKey ≠ pool.key := by
        intro hEq
        subst hEq
        unfold Chain.acctOrEmpty at hPoolMag
        rw [hRLk] at hPoolMag
        exact magic_pool_ne_recpt (hPoolMag.symm.trans hRMag)
      have hNe1 : rKey ≠ receipt.key := by
        intro hEq
        subst hEq
        have hMagNz : (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic ≠ 0 := by
          unfold Chain.acctOrEmpty
          rw [hRLk, hRMag]
          decide
        rw [ite_eq_right hMagNz] at hRecIf
        obtain ⟨_, _, _, _, hROwnEq⟩ := hRecIf
        unfold Chain.acctOrEmpty at hROwnEq
        rw [hRLk] at hROwnEq
        exact hNoSig (hROwnEq ▸ hOwnSg)
      have hPidNeCore : pid ≠ core.key := by
        obtain ⟨p0a, hP0Lk, hP0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hPoolOwn
        rw [hP0Eq] at hPoolSz hPoolMag hPoolCore
        have hNe := hCoreDist pool.key p0a hP0Lk (hP0Eq ▸ hPoolOwn) hPoolSz hPoolMag
        rw [hPoolCore] at hNe
        exact hNe.symm
      exact (hOtherFr hPidNeCore rKey hNe0 hNe1).1 rec hRLk hROwn hRLam
    · -- Op 2 (`Withdraw`)
      obtain ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rest, _, _,
        hMsEq, _, hOwnSg, hPoolB, hRecB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        withdraw_cash_only_and_bounds c pid ms sg ix cpi S hLive hIxPos hOp2 hOk
      obtain ⟨pool2, receipt2, owner2, dex2, mkt2, dest2, mint2, vault2, tok2, core2, rest2,
        _, _, hMs2, _, _, hFrame2⟩ :=
        op2_slot_frame S hLive hPidNz hIxPos hOp2 hOk
      have hMsEq2 := hMsEq.symm.trans hMs2
      simp only [List.cons.injEq] at hMsEq2
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMsEq2
      have hNe0 : rKey ≠ pool.key := by
        intro hEq
        subst hEq
        have hM := hPoolB.2.2.1
        unfold Chain.acctOrEmpty at hM
        rw [hRLk] at hM
        exact magic_pool_ne_recpt (hM.symm.trans hRMag)
      have hNe1 : rKey ≠ receipt.key := by
        intro hEq
        subst hEq
        have hO := hRecB.2.2.2.2
        unfold Chain.acctOrEmpty at hO
        rw [hRLk] at hO
        exact hNoSig (hO ▸ hOwnSg)
      have hPidNeCore : pid ≠ core.key := by
        obtain ⟨p0a, hP0Lk, hP0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hPoolB.1
        have hNe := hCoreDist pool.key p0a hP0Lk (hP0Eq ▸ hPoolB.1) (hP0Eq ▸ hPoolB.2.1)
          (hP0Eq ▸ hPoolB.2.2.1)
        rw [← hP0Eq, hPoolB.2.2.2.1] at hNe
        exact hNe.symm
      exact ((hFrame2 hPidNeCore).2.2.2.2 rKey hNe0 hNe1).1 rec hRLk hROwn hRLam
    · -- Op 3 (`CloseReceipt`)
      obtain ⟨hOkEq, hAcctsEq⟩ := op3_cpi_agnostic S hIxPos hOp3
      rw [hOkEq] at hOk
      obtain ⟨receipt, owner, rest, hMsEq, _, hOwnSg, _, _, _, hRecOwner, _, _, hCredit, hOther⟩ :=
        closeReceiptReapsEmptyAndRefundsRent_proved.2 c pid ms sg ix S hLive hIxPos hOp3 hOk
      have hNe0 : rKey ≠ receipt.key := by
        intro hEq
        subst hEq
        unfold Chain.acctOrEmpty at hRecOwner
        rw [hRLk] at hRecOwner
        exact hNoSig (hRecOwner ▸ hOwnSg)
      by_cases hk1 : rKey = owner.key
      · subst hk1
        obtain ⟨hNoWrap, _⟩ := op3_lamports_no_wrap S hIxPos hOp3 hOk hMsEq
        have hSumNz : (c.acctOrEmpty owner.key).lamports + (c.acctOrEmpty receipt.key).lamports ≠ 0 := by
          intro hZ
          have hN := u64_add_toNat_noWrap hNoWrap
          have hOEq : (c.acctOrEmpty owner.key).lamports = rec.lamports := by
            unfold Chain.acctOrEmpty
            rw [hRLk]
          rw [hZ, UInt64.toNat_zero, hOEq] at hN
          have : rec.lamports.toNat = 0 := by omega
          exact hRLam (UInt64.toNat_inj.mp this)
        have hPost := hCredit hSumNz
        rw [hAcctsEq, hPost]
        refine ⟨{ c.acctOrEmpty owner.key with
            lamports := (c.acctOrEmpty owner.key).lamports + (c.acctOrEmpty receipt.key).lamports },
          rfl, ?_, ?_⟩
        · unfold Chain.acctOrEmpty
          rw [hRLk]
          exact hROwn
        · unfold Chain.acctOrEmpty
          rw [hRLk]
      · exact ⟨rec, by rw [hAcctsEq, hOther rKey hNe0 hk1, hRLk], hROwn, rfl⟩
    · -- Ops 4 (`RequestWithdraw`), 5 (`CancelWithdraw`), 6 (`Forfeit`)
      have kept := ExitFrames.exit_of_ok (pid := pid) (cpi := cpi) (linked := []) hLive S.bounds hIxPos hExit hOk
      exact ⟨rec, kept.kept hRLk hRMag hNoSig, hROwn, rfl⟩
  · -- Failed tx (`insCpiOk = false`): `runInsCpi = c`
    have hEq : runInsCpi c pid ms sg ix cpi = c := by
      unfold runInsCpi executeChainTxnWithCpi
      unfold insCpiOk Contract.succeeded at hOk
      dsimp only
      cases hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
      | err _ _ => rfl
      | ok _ _ =>
        rw [hD] at hOk
        exact absurd rfl hOk
    rw [hEq]
    exact ⟨rec, hRLk, hROwn, rfl⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Insurance.Proofs."
