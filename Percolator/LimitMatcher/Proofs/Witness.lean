import Percolator.LimitMatcher.Abi.Fixtures
import Percolator.LimitMatcher.Proofs.Ops

/-!
# Percolator.LimitMatcher.Proofs.Witness

One concrete transaction per promise, run on the deployed dispatch and decided by the kernel
(`decide +kernel`): owner edits, a signed and an unsigned `InitBook`, a real `FillOrders` called
from a Percolator `TradeWithMatcher` (and the same fill with someone else's portfolio), a
`CrankTrailing` inside and one slot past the staleness window, and opcode 6.
-/
namespace Percolator.LimitMatcher.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.LimitMatcher Percolator.LimitMatcher.Audit Percolator.LimitMatcher.Abi

private theorem editSetup (sg : List Pubkey) (ix : ByteArray) (hp : ix.size ≤ PACKET_DATA_SIZE) :
    LocalTxSetup editChain editMetas sg ix lmPid :=
  ⟨by decide +kernel, by decide, hp, by decide +kernel⟩

private theorem initSetup (sg : List Pubkey) : LocalTxSetup initChain initMetas sg initIx lmPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem fillSetupOwn : LocalTxSetup (fillChain ownerKey) fillMetas [] fillIx lmPid :=
  ⟨by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem fillSetupOther : LocalTxSetup (fillChain otherKey) fillMetas [] fillIx lmPid :=
  ⟨by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem crankSetup110 : LocalTxSetup (crankChain 110) crankMetas [] crankIx lmPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem crankSetup111 : LocalTxSetup (crankChain 111) crankMetas [] crankIx lmPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem crankSetup110' : LocalTxSetup { crankChain 111 with slot := (crankChain 111).slot - 1 }
    crankMetas [] crankIx lmPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem place_ok : lmOk editChain lmPid editMetas [ownerKey] placeIx = true := by decide +kernel

theorem bookEditsOwnerOnlyNV_proved : BookEditsOwnerOnlyNV :=
  ⟨editChain, lmPid, editMetas, [ownerKey], placeIx, cancelIx, cancelAllIx,
    editSetup _ _ (by decide +kernel), editSetup _ _ (by decide), editSetup _ _ (by decide),
    by decide +kernel, by decide, by decide, place_ok, by decide +kernel, by decide +kernel⟩

theorem bookEditsRejectNonOwnerNV_proved : BookEditsRejectNonOwnerNV :=
  ⟨editChain, lmPid, ⟨ctxKey, true⟩, ⟨ownerKey, false⟩, [], placeIx,
    editSetup _ _ (by decide +kernel), editSetup _ _ (by decide +kernel), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, place_ok⟩

theorem initBookFreshAndSignedNV_proved : InitBookFreshAndSignedNV :=
  ⟨initChain, lmPid, initMetas, [ctxKey, ownerKey], initIx, initSetup _, by decide, by decide, by decide +kernel⟩

theorem initBookRejectsHijackNV_proved : InitBookRejectsHijackNV :=
  ⟨initChain, lmPid, ⟨ctxKey, true⟩, ⟨ownerKey, false⟩, initMetas.drop 2, initIx, initSetup _, initSetup _,
    by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem fillOrdersOwnPortfolioOnlyNV_proved : FillOrdersOwnPortfolioOnlyNV :=
  ⟨fillChain ownerKey, lmPid, fillMetas, [], fillIx, fillSetupOwn, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem fillOrdersRejectsForeignNV_proved : FillOrdersRejectsForeignNV :=
  ⟨fillChain otherKey, fillChain ownerKey, lmPid, ⟨ctxKey, true⟩, ⟨sysvarInstructionsId, false⟩, ⟨lpKey, false⟩,
    [], [], fillIx, fillSetupOther, fillSetupOwn, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem crankTrailingFreshActiveOnlyNV_proved : CrankTrailingFreshActiveOnlyNV :=
  ⟨crankChain 110, lmPid, crankMetas, [], crankIx, crankSetup110, by decide, by decide, by decide +kernel⟩

theorem crankTrailingRejectsStaleNV_proved : CrankTrailingRejectsStaleNV :=
  ⟨crankChain 111, lmPid, ⟨ctxKey, true⟩, ⟨mktKey, false⟩, [], [], crankIx, crankSetup111, crankSetup110',
    by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem neverTouchesForeignAccountsNV_proved : NeverTouchesForeignAccountsNV :=
  ⟨editChain, lmPid, editMetas, [ownerKey], placeIx, ownerKey, mkWallet ownerKey,
    editSetup _ _ (by decide +kernel), rfl, by decide, by decide, by decide, place_ok,
    neverTouchesForeignAccounts_proved _ _ _ _ _ (editSetup _ _ (by decide +kernel)) _ _ rfl
      (by decide) (by decide)⟩

theorem rejectsUnknownOpcodeNV_proved : RejectsUnknownOpcodeNV :=
  ⟨editChain, lmPid, editMetas, [ownerKey], editSetup _ _ (by decide), editSetup _ _ (by decide),
    by decide +kernel, by decide +kernel⟩

end Percolator.LimitMatcher.Proofs
