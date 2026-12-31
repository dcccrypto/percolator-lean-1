import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.ExactAccounts
import Percolator.BufferPools.Impl.Cancel
import Percolator.BufferPools.Proofs.Records
import Percolator.BufferPools.Audit.BufferPoolsRequest

/-!
# Percolator.BufferPools.Proofs.CancelRun

Op 5 `CancelWithdraw`: what the declared handler reads.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.CancelRun

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify.Query
open Percolator Percolator.BufferPoolsModule Percolator.BufferPools.Audit

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem cancelEntry_eq : cancelEntry = CheckedDispatch.exactly 2
    (Handler.entry cancel LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 2 e Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem cancel_bounded (now : UInt64) : (cancel now).toUpdateN.Bounded := by
  refine (cancel now).toVerifiedHandlerN.bounded
    (show ∀ p ∈ (cancel 0).specs, p.2.WellFormed by decide) fun x _ sat _ => ?_
  have size := UInt64.le_iff_toNat_le.mp ((sat _ (.head _)).minSize (by decide))
  change (cancel now).read.bounded x
  svm_query_bounds [cancel]
  all_goals
    refine Nat.le_trans ?_ size
    decide

theorem cancel_safe (now : UInt64) : (cancel now).toUpdateN.Safe :=
  Rec.Receipt.one_safe _ rfl (.head _) fun _ _ _ _ => Rec.Receipt.set_fits _ _ (by decide)

theorem read_iff {x : Query.Inputs (Fin 2)} : (cancel 0).read.eval x = .ok () ↔
    byteArrayReadPubkey (x.acct 0).data Rec.Receipt.ownerOff.toNat = x.key 1 ∧
      byteArrayReadU64 (x.acct 0).data Rec.Receipt.pendingWithdrawSharesOff.toNat ≠ 0 := by
  svm_query_ok [cancel, Rec.Receipt.q.pendingWithdrawShares]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨of_decide_eq_true h1, bne_iff_ne.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨decide_eq_true h1, bne_iff_ne.mpr h2⟩

end Percolator.BufferPools.Proofs.CancelRun
