import Percolator.BufferPoolsModule
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.HandlerCloses
import Percolator.BufferPools.Impl.Close
import Percolator.BufferPools.Proofs.Records

/-!
# Percolator.BufferPools.Proofs.CloseRun

Op 3 `CloseReceipt`: what the declared handler reads.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.CloseRun

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem closeReceiptEntry_eq : closeReceiptEntry = CheckedDispatch.exactly 2
    (Handler.entry closeReceipt LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument := rfl

theorem close_safe (now : UInt64) : (emptyReceipt now).toUpdateN.Safe := by
  refine (emptyReceipt now).toVerifiedHandlerN.safe (tSpecs := fun _ => Receipt.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  cases hf

theorem close_bounded (now : UInt64) : (emptyReceipt now).toUpdateN.Bounded := by
  refine (emptyReceipt now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [emptyReceipt, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 128 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct CloseReceipt.receipt).data.size = 128 :=
      (sat _ (List.Mem.head _)).exactSize 128 rfl
    simp only [emptyReceipt]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct CloseReceipt.receipt).data.size).toNat
      rw [held]
      decide

/-- The owner of the receipt and its shares, as the handler reads them. -/
theorem read_iff {x : Query.Inputs (Fin 2)} : (emptyReceipt 0).read.eval x = .ok () ↔
    byteArrayReadPubkey (x.acct 0).data Rec.Receipt.ownerOff.toNat = x.key 1 ∧
      byteArrayReadU64 (x.acct 0).data Rec.Receipt.sharesOff.toNat = 0 := by
  svm_query_ok [emptyReceipt, Receipt.q.shares]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨of_decide_eq_true h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨decide_eq_true h1, h2⟩

end Percolator.BufferPools.Proofs.CloseRun
