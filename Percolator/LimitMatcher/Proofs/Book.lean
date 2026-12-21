import Percolator.LimitMatcher.Proofs.Common

/-!
# Percolator.LimitMatcher.Proofs.Book

Promises 1 and 2 (Ops 1 `PlaceOrder`, 3 `CancelOrder`, 4 `CancelAll`). Each handler, before it
writes anything, checks that the second account signed and is the owner recorded in a live book of
this program (`edit_checks`); the lift turns these into facts about the chain's accounts.
-/
namespace Percolator.LimitMatcher.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.HandlerContract LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.LimitMatcher Percolator.LimitMatcher.Audit

/-- The owner checks of a book edit, read off the serialized state. -/
structure OwnerGuard (s : SvmState) (ctx owner prog : Ptr) : Prop where
  sig : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0
  own : readPubkey s (ownerPtr ctx) = readPubkey s prog
  len : s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size
  mag : s.readU32 (dataPtr ctx + BookOff.magic) = MAGIC_MRET
  key : readPubkey s (keyPtr owner) = readPubkey s (dataPtr ctx + BookOff.owner)

theorem place_checks {input : Ptr} {s post : SvmState} (h : handlePlaceOrder input s = .ok () post) :
    ∃ ctx owner ixs prog, parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ixs, prog) s ∧
      OwnerGuard s ctx owner prog := by
  unfold handlePlaceOrder at h
  svm_symexec h
  exact ⟨ctx, owner, ix, progId, hparse, ⟨hreq_1, hreq_3, hreq_4, hreq_5, hreq_6⟩⟩

theorem cancel_checks {input : Ptr} {s post : SvmState} (h : handleCancelOrder input s = .ok () post) :
    ∃ ctx owner ixs prog, parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ixs, prog) s ∧
      OwnerGuard s ctx owner prog := by
  unfold handleCancelOrder at h
  svm_symexec h
  exact ⟨ctx, owner, ix, progId, hparse, ⟨hreq_1, hreq_3, hreq_4, hreq_5, hreq_6⟩⟩

theorem cancelAll_checks {input : Ptr} {s post : SvmState} (h : handleCancelAll input s = .ok () post) :
    ∃ ctx owner ixs prog, parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ixs, prog) s ∧
      OwnerGuard s ctx owner prog := by
  unfold handleCancelAll at h
  svm_symexec h
  exact ⟨ctx, owner, _, progId, hparse, ⟨hreq, hreq_2, hreq_3, hreq_4, hreq_5⟩⟩

variable {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

theorem split2 {ms : List TxAccMeta} (h : 2 ≤ ms.length) :
    ∃ (h0 : 0 < ms.length) (h1 : 1 < ms.length), ms = ms[0] :: ms[1] :: ms.drop 2 := by
  match ms, h with
  | _ :: _ :: _, _ => exact ⟨by simp, by simp, rfl⟩

/-- The owner checks on the serialized pre-state, as facts about the chain's accounts. -/
theorem guard_lift (S : LocalTxSetup c ms sg ix pid) {ctx owner : AccountView} {ixs : LeanSVM.ByteSlice}
    {prog : Ptr} (hP : parseStrict2 ACC_MEM_LO PErr.aliasedAccounts (sP S) = .ok (ctx, owner, ixs, prog) (sP S))
    (hG : OwnerGuard (sP S) ctx owner prog) :
    ∃ m0 m1 rest, ms = m0 :: m1 :: rest ∧ m1.key ∈ sg ∧ LiveBook c pid m0.key ∧
      (readBook (c.acctOrEmpty m0.key).data).owner = m1.key := by
  obtain ⟨h2, rfl, rfl, -, rfl⟩ := strict2 S hP
  obtain ⟨h0, h1, hms⟩ := split2 h2
  obtain ⟨sig, own, len, mag, key⟩ := hG
  simp only [sP, TxSlotBundle.sPreCpi_readU8, TxSlotBundle.sPreCpi_readU32, TxSlotBundle.sPreCpi_readU64,
    TxSlotBundle.sPreCpi_readPubkey] at sig own len mag key
  have sz0 := size_of_len S h0 len
  refine ⟨ms[0], ms[1], ms.drop 2, hms, signer_of_read S h1 sig, ⟨owner_of_read S h0 own, sz0, ?_⟩, ?_⟩
  · exact (rd32 S h0 sz0 BookOff.magic (by decide)).symm.trans mag
  · exact ((rdKey S h0 sz0 BookOff.owner (by decide)).symm.trans key.symm).trans (key_of_read S h1)

theorem bookEditsOwnerOnly_proved : BookEditsOwnerOnly := by
  intro c pid ms sg ix S hIx hTag hOk
  obtain ⟨post, hRun⟩ := step_ok_of_succeeded hOk
  rw [run_eq S] at hRun
  rcases hTag with hT | hT | hT
  · rw [dispatch_handler S hT hIx, sel1] at hRun
    obtain ⟨_, _, _, _, hP, hG⟩ := place_checks hRun
    exact guard_lift S hP hG
  · rw [dispatch_handler S hT hIx, sel3] at hRun
    obtain ⟨_, _, _, _, hP, hG⟩ := cancel_checks hRun
    exact guard_lift S hP hG
  · rw [dispatch_handler S hT hIx, sel4] at hRun
    obtain ⟨_, _, _, _, hP, hG⟩ := cancelAll_checks hRun
    exact guard_lift S hP hG

theorem bookEditsRejectNonOwner_proved : BookEditsRejectNonOwner := by
  intro c pid ctx owner rest sg ix
  dsimp only
  intro S hIx hTag hBad
  have hNo : lmOk c pid (ctx :: owner :: rest) sg ix = false := by
    cases hOk : lmOk c pid (ctx :: owner :: rest) sg ix with
    | false => rfl
    | true =>
      obtain ⟨m0, m1, rest', hms, hSg, _, hOwn⟩ := bookEditsOwnerOnly_proved c pid _ sg ix S hIx hTag hOk
      simp only [List.cons.injEq] at hms
      obtain ⟨rfl, rfl, _⟩ := hms
      rcases hBad with h | h
      · exact absurd hSg h
      · exact absurd hOwn h
  exact ⟨hNo, accts_of_fail hNo⟩

end Percolator.LimitMatcher.Proofs
