import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.ExactAccounts
import Percolator.BufferPools.Audit.BufferPoolsRequest
import Percolator.BufferPools.Proofs.Records

/-!
# Percolator.BufferPools.Proofs.RequestRun

Op 4 `RequestWithdraw`: what the declared handler reads and calculates.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.RequestRun

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify.Query
open Percolator Percolator.BufferPoolsModule Percolator.BufferPools.Audit

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {x : Query.Inputs (Fin 4)} {a : RequestRead} {b : RequestPlan} {slot : UInt64}

theorem requestEntry_eq : requestEntry = CheckedDispatch.exactly 4
    (Handler.entry request LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 4 e Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem request_bounded (now : UInt64) : (request now).toUpdateN.Bounded := by
  refine (request now).toVerifiedHandlerN.bounded
    (show ∀ p ∈ (request 0).specs, p.2.WellFormed by decide) ?_
  intro x long sat _
  simp only [request, List.forall_mem_cons] at sat
  have hP := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have hR := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  have hM := UInt64.le_iff_toNat_le.mp (sat.2.2.2.1.minSize (by decide))
  change requestRead.bounded x
  svm_query_bounds [requestRead]
  all_goals first
    | refine Nat.le_trans ?_ hP
      decide
    | refine Nat.le_trans ?_ hM
      decide
    | refine Nat.le_trans ?_ hR
      decide
    | refine Nat.le_trans ?_ long
      decide

theorem request_safe (now : UInt64) : (request now).toUpdateN.Safe :=
  Rec.Receipt.one_safe _ rfl (.tail _ (.head _)) fun _ _ _ _ => Rec.Receipt.set_fits _ _ (by decide)

abbrev poolOf (x : Query.Inputs (Fin 4)) : Rec.Pool := Rec.Pool.readBytes (x.acct 0).data
abbrev receiptOf (x : Query.Inputs (Fin 4)) : Rec.Receipt := Rec.Receipt.readBytes (x.acct 1).data
abbrev marketOf (x : Query.Inputs (Fin 4)) : Percolator.Rec.Market := Percolator.Rec.Market.readBytes (x.acct 3).data

/-- Everything that `requestRead` checks, and what it returns. -/
structure ReadOk (x : Query.Inputs (Fin 4)) (a : RequestRead) : Prop where
  pool : (receiptOf x).pool = x.key 0
  owner : (receiptOf x).owner = x.key 2
  market : (poolOf x).market = x.key 3
  core : (x.acct 3).owner = (poolOf x).percolatorProg
  id : (marketOf x).marketId = (poolOf x).marketId
  dex : (marketOf x).dex = (poolOf x).dex
  delay : 0 < (poolOf x).withdrawDelaySlots
  pending : (receiptOf x).pendingWithdrawShares = 0
  positive : 0 < byteArrayReadU64 x.ix 1
  held : byteArrayReadU64 x.ix 1 ≤ (receiptOf x).shares
  value : a = { amount := byteArrayReadU64 x.ix 1, delay := (poolOf x).withdrawDelaySlots, kind := (poolOf x).poolKind
                total := (poolOf x).totalShares, crossMarginBuffer := (marketOf x).crossMarginBuffer
                lent := (marketOf x).crossMarginLent, bankruptcyBuffer := (marketOf x).bankruptcyBuffer }

theorem read_iff : requestRead.eval x = .ok a ↔ ReadOk x a := by
  svm_query_ok [requestRead, Rec.Pool.q.withdrawDelaySlots, Rec.Pool.q.marketId, Rec.Pool.q.poolKind,
    Rec.Pool.q.totalShares, Rec.Receipt.q.pendingWithdrawShares, Rec.Receipt.q.shares, Percolator.Rec.Market.q.marketId,
    Percolator.Rec.Market.q.crossMarginBuffer, Percolator.Rec.Market.q.crossMarginLent,
        Percolator.Rec.Market.q.bankruptcyBuffer,
    Rec.Pool.q.dex, Percolator.Rec.Market.q.dex]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, hd, h6, h7, h8, h9, rfl⟩
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, (of_decide_eq_true h3).symm, of_decide_eq_true h4, h5,
      of_decide_eq_true hd, h6, h7, h8, h9, rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5, hd, h6, h7, h8, h9, rfl⟩
    exact ⟨decide_eq_true h1, decide_eq_true h2, decide_eq_true h3.symm, decide_eq_true h4, h5, decide_eq_true hd,
      h6, h7, h8, h9, rfl⟩

/-- The pool's money as `requestPlan` adds it up. -/
def moneyOf (a : RequestRead) : Nat := if a.kind = 0 then
  min (a.crossMarginBuffer.toNat + a.lent.toNat) (2 ^ 64 - 1) else a.bankruptcyBuffer.toNat

theorem add_iff {u v r : UInt64} : (Query.Scalar.add u v).eval = .ok r ↔ r.toNat = u.toNat + v.toNat := by
  unfold Query.Scalar.add
  refine Query.succeeds_test.trans ⟨fun ⟨fit, eq⟩ => ?_, fun eq => ⟨?_, ?_⟩⟩
  · rw [← eq, UInt64.toNat_add, Nat.mod_eq_of_lt fit]
  · exact eq ▸ r.toNat_lt
  · refine UInt64.toNat_inj.mp ?_
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (eq ▸ r.toNat_lt), eq]

theorem sat_iff {u v r : UInt64} : (Query.Scalar.satAdd u v).eval = .ok r ↔
    r.toNat = min (u.toNat + v.toNat) (2 ^ 64 - 1) := by
  have value : (if u.toNat + v.toNat < 2 ^ 64 then u + v else 0xFFFFFFFFFFFFFFFF).toNat =
      min (u.toNat + v.toNat) (2 ^ 64 - 1) := by
    split
    · next fit =>
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fit]
      omega
    · next big =>
      change 2 ^ 64 - 1 = _
      omega
  change Except.ok _ = Except.ok r ↔ _
  rw [Except.ok.injEq, ← UInt64.toNat_inj, value]
  exact eq_comm

theorem money_iff {m : UInt64} : (if a.kind = 0 then (Query.Scalar.satAdd a.crossMarginBuffer a.lent).eval else
    (Pure.pure a.bankruptcyBuffer : Query.Scalar UInt64).eval) = .ok m ↔ m.toNat = moneyOf a := by
  unfold moneyOf
  split
  · exact sat_iff
  · change Except.ok a.bankruptcyBuffer = Except.ok m ↔ _
    rw [Except.ok.injEq, ← UInt64.toNat_inj]
    exact eq_comm

theorem money_small (a : RequestRead) : moneyOf a < 2 ^ 64 := by
  unfold moneyOf
  have := a.bankruptcyBuffer.toNat_lt
  split
  all_goals omega

theorem plan_iff : (requestPlan a slot).eval = .ok b ↔ a.total ≠ 0 ∧
    b.limit.toNat = a.amount.toNat * moneyOf a / a.total.toNat ∧ 0 < b.limit ∧
    b.unlock.toNat = slot.toNat + a.delay.toNat := by
  have mul {m l : UInt64} (money : m.toNat = moneyOf a) : (Query.Scalar.mulDiv a.amount m a.total).eval = .ok l ↔
      a.total ≠ 0 ∧ l.toNat = a.amount.toNat * moneyOf a / a.total.toNat := by
    rw [← money]
    unfold Query.Scalar.mulDiv
    refine Query.succeeds_test.trans ⟨fun ⟨⟨some_, fit⟩, eq⟩ => ⟨some_, ?_⟩, fun ⟨some_, eq⟩ => ⟨⟨some_, ?_⟩, ?_⟩⟩
    · rw [← eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit]
    · exact eq ▸ l.toNat_lt
    · rw [← eq, UInt64.ofNat_toNat]
  svm_query_ok [requestPlan]
  constructor
  · rintro ⟨m, money, l, limit, positive, u, unlock, rfl⟩
    have money := money_iff.mp money
    obtain ⟨some_, limit⟩ := (mul money).mp limit
    exact ⟨some_, limit, positive, add_iff.mp unlock⟩
  · rintro ⟨some_, limit, positive, unlock⟩
    have money : (UInt64.ofNat (moneyOf a)).toNat = moneyOf a := UInt64.toNat_ofNat_of_lt' (money_small a)
    exact ⟨_, money_iff.mpr money, b.limit, (mul money).mpr ⟨some_, limit⟩, positive, b.unlock, add_iff.mpr unlock, rfl⟩

end Percolator.BufferPools.Proofs.RequestRun
