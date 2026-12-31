import Percolator.BufferPools.Proofs.CancelPromises
import Percolator.BufferPools.Proofs.ClosePromises
import Percolator.BufferPools.Proofs.ExitExamples
import Percolator.BufferPools.Proofs.WithdrawAfterRequest
import Percolator.BufferPools.Proofs.WithdrawPremises

/-!
An example of a whole row for the pages of `Cancel`, `Request`, `Withdraw` and `CloseReceipt`: cancel, request again for
all shares, wait, withdraw all, close. Core is a stand-in that accepts.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ExitRow
open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CallRecordTest
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec Percolator.BufferPools.Audit
open Percolator.BufferPools.Abi Percolator.Core.Abi
open Percolator.Core.Audit.PotPayout (exampleDex)
open Percolator.BufferPools.Proofs

def pool : Pubkey := (WithdrawExamples.address .crossMarginBuffer true).1

/-- A receipt of 1,000 shares with this request, earning since `start`. -/
def receipt (pending unlock cap start : UInt64) : ChainAcct :=
  ⟨poolsReceiptKey, poolsPid, 1_500_000, patchFieldList Receipt.size.toNat
    [(0, u32ToLeBytes Receipt.marker), (Receipt.sharesOff.toNat, u64ToLeBytes 1_000),
     (Receipt.poolOff.toNat, pubkeyToBytes pool), (Receipt.ownerOff.toNat, pubkeyToBytes poolsOwnerKey),
     (Receipt.lastDepositSlotOff.toNat, u64ToLeBytes 20),
     (Receipt.pendingWithdrawSharesOff.toNat, u64ToLeBytes pending),
     (Receipt.withdrawUnlockSlotOff.toNat, u64ToLeBytes unlock),
     (Receipt.exitCapPayoutOff.toNat, u64ToLeBytes cap), (Receipt.startSlotOff.toNat, u64ToLeBytes start)], false⟩

def accounts (r : ChainAcct) : List ChainAcct :=
  [WithdrawExamples.poolAccount .crossMarginBuffer true 2_000, r, mkSysAcct poolsOwnerKey 500_000, exampleDex,
   WithdrawExamples.marketAccount pool 0, openDestAcct, abiMintAcct, openVaultAcct]

def atStart : Chain := mkPoolsChain 80 (accounts (receipt 400 150 2_400 0))
def atRequest : Chain := mkPoolsChain 80 (accounts (receipt 0 0 0 80))
def atWithdraw : Chain := mkPoolsChain 200 (accounts (receipt 1_000 180 5_000 80))

def cancel : Audit.Cancel where
  c := atStart
  pid := poolsPid
  sg := [poolsOwnerKey]
  ix := ⟨#[5]⟩
  metas := [⟨poolsReceiptKey, true⟩, ⟨poolsOwnerKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 2 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (by
      revert m
      decide +kernel : (atStart.acctOrEmpty m.key).data.size ≤ 10_000) (by decide)
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested poolsPid
  unlinked := unlinked_nil

def request : Audit.Request where
  c := atRequest
  pid := poolsPid
  sg := [poolsOwnerKey]
  ix := ⟨(4 :: u64ToLeBytes 1_000).toArray⟩
  metas := [⟨pool, true⟩, ⟨poolsReceiptKey, true⟩, ⟨poolsOwnerKey, false⟩, ⟨abiWMktKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 4 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (by
      revert m
      decide +kernel : (atRequest.acctOrEmpty m.key).data.size ≤ 10_000) (by decide)
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested poolsPid
  unlinked := unlinked_nil

def metas : List TxAccMeta := WithdrawExamples.metas .crossMarginBuffer true

theorem small : ∀ m ∈ metas, (atWithdraw.acctOrEmpty m.key).data.size ≤ 10_000 := by decide +kernel

def withdraw : Audit.Withdraw .crossMarginBuffer where
  c := atWithdraw
  pid := poolsPid
  sg := [poolsOwnerKey]
  ix := ⟨(PoolKind.crossMarginBuffer.withdrawOp :: (u64ToLeBytes 1_000 ++ u64ToLeBytes 1)).toArray⟩
  metas := metas
  cpi := othersAccept
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 10
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (small m member) (by decide)
  opcode := by decide +kernel
  policy := othersAccept_allowed poolsPid
  unlinked := unlinked_nil

theorem formed : withdraw.WellFormed := by
  have gate : withdraw.PoolCanSign := by
    unfold Audit.Withdraw.PoolCanSign DslPdaExt.IsProgramAddress
    decide +kernel
  revert gate
  unfold Audit.Withdraw.WellFormed Attempt.Distinct IsRecord
  intro gate
  exact ⟨rfl, by decide +kernel, by decide +kernel, .head _, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, gate, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem accepts : withdraw.CoreAccepts := by
  refine ⟨by decide +kernel, fun c₁ ⟨_, _, same⟩ =>
    DepositExamples.takes (show abiVaultPid ≠ _ by decide) (show abiVaultPid ≠ _ by decide) fun a listed => ?_⟩
  rw [(same a.1).2]
  have passed : a.1 ∈ metas.map TxAccMeta.key := by
    change a ∈ [(abiDexKey, false, false), (abiWMktKey, true, false), (pool, false, true),
      (abiWDestKey, true, false), (abiWMintKey, false, false), (abiVaultKey, true, false),
      (splTokenProgId, false, false)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    unfold metas WithdrawExamples.metas
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
    all_goals simp [pool]
  obtain ⟨m, member, is⟩ := List.mem_map.mp passed
  rw [← is]
  exact small m member

theorem due : withdraw.Due := by
  unfold Audit.Withdraw.Due Audit.Withdraw.waits
  decide +kernel

/-- The other way out, on the same accounts. -/
def forfeit : Audit.Forfeit where
  c := atWithdraw
  pid := poolsPid
  sg := [poolsOwnerKey]
  ix := ⟨#[6]⟩
  metas := [⟨pool, true⟩, ⟨poolsReceiptKey, true⟩, ⟨poolsOwnerKey, false⟩, ⟨abiWMktKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 4 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (by
      revert m
      decide +kernel : (atWithdraw.acctOrEmpty m.key).data.size ≤ 10_000) (by decide)
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested poolsPid
  unlinked := unlinked_nil

/-- Two attempts that meet every condition of `NobodyIsStuck`, in a pool with a waiting time. -/
theorem leaves : ∃ (w : Audit.Withdraw .crossMarginBuffer) (f : Forfeit), w.Leaves f ∧ w.waits ∧ 0 < w.payout := by
  have forfeit_formed : forfeit.WellFormed := by
    unfold Forfeit.WellFormed Attempt.Distinct IsRecord
    exact ⟨rfl, by decide +kernel, .head _, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  have live : LiveChain atWithdraw := fun k a get => by
    have all : ∀ a ∈ accounts (receipt 1_000 180 5_000 80), a.lamports ≠ 0 := by decide +kernel
    exact all a (WithdrawPremises.found get)
  refine ⟨withdraw, forfeit, ⟨rfl, formed, forfeit_formed, due, by decide +kernel, by decide +kernel, fun _ => ?_,
    fun _ => accepts, live⟩, ?_, by decide +kernel⟩
  · decide +kernel
  · unfold Audit.Withdraw.waits
    decide +kernel

/-- The four calls succeed, and the receipt of each is the one that the call before left. Only the closing runs on the
chain that the call before it left. The other three each run on a chain built with that receipt (`atStart`,
`atRequest`, `atWithdraw`). -/
theorem concrete_row : ∃ (a : Cancel) (r : Request) (w : Withdraw .crossMarginBuffer) (e : CloseReceipt),
    a.ok ∧ r.ok ∧ w.ok ∧ e.ok ∧ a.receipt.before.pendingWithdrawShares ≠ 0 ∧
    r.receipt.before = a.receipt.after ∧ WithdrawAfterRequest.Follows w r ∧ e.c = w.after ∧
    e.receipt.old = w.receipt.new ∧ r.amount = a.receipt.before.shares ∧ w.shares = r.amount.toNat ∧
    e.receipt.Closed := by
  have cancels := CancelPromises.cancel_promises
  have requests := ExitExamples.request_promises
  have closes := ClosePromises.close_promises
  have first : cancel.ok := (cancels.1.2 cancel).mpr (by
    unfold Cancel.Allowed Attempt.Distinct IsRecord
    exact ⟨rfl, by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl,
      by decide +kernel, .head _, by decide +kernel⟩)
  have second : request.ok := (requests.1.2 request).mpr (by
    unfold Request.Allowed Request.WellFormed Attempt.Distinct IsRecord IsMarketOf
    exact ⟨⟨rfl, by decide +kernel, by decide +kernel, .head _, rfl, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)
  have left : request.receipt.before = cancel.receipt.after := by
    rw [cancels.2.1 cancel first]
    decide +kernel
  have queued : withdraw.receipt.before = request.receipt.after := by
    obtain ⟨now, unlock, limit⟩ := requests.2.1 request second
    have u : request.receipt.after.withdrawUnlockSlot = 180 :=
      UInt64.toNat_inj.mp (unlock.trans (by decide +kernel))
    have l : request.receipt.after.exitCapPayout = 5_000 :=
      UInt64.toNat_inj.mp (limit.trans (by decide +kernel))
    rw [now, u, l]
    decide +kernel
  have follows : WithdrawAfterRequest.Follows withdraw request :=
    ⟨by decide +kernel, queued, by decide +kernel, by decide +kernel⟩
  have may : withdraw.Allowed := by
    refine ⟨formed, ?_, due, by decide +kernel, by decide +kernel⟩
    unfold Audit.Withdraw.MarketLives IsMarketOf
    decide +kernel
  have third : withdraw.ok := (WithdrawPromises.onlyAndAlways.2 withdraw).2 may accepts
  obtain ⟨sum, only, record, _, waited⟩ := WithdrawPromises.receiptHasFewer withdraw third
  have empty : withdraw.receipt.after.shares = 0 := by
    have : withdraw.receipt.before.shares.toNat = 1_000 := by decide +kernel
    have : withdraw.shares = 1_000 := by decide +kernel
    exact UInt64.toNat_inj.mp (show withdraw.receipt.after.shares.toNat = 0 by omega)
  have waits : withdraw.waits := by
    unfold Audit.Withdraw.waits
    decide +kernel
  have owns : withdraw.receipt.after.owner = poolsOwnerKey := by
    have same : withdraw.receipt.after.owner = withdraw.receipt.before.owner :=
      congrArg (fun x => x.owner) (waited waits).2.1
    exact same.trans (by decide +kernel)
  have payer : withdraw.after.acctOrEmpty poolsOwnerKey = atWithdraw.acctOrEmpty poolsOwnerKey := by
    have kept : withdraw.committed.acctOrEmpty poolsOwnerKey = atWithdraw.acctOrEmpty poolsOwnerKey :=
      (WithdrawPromises.nothingElse withdraw third).1 poolsOwnerKey (by decide +kernel)
    exact (withdraw.after_acct third (Or.inr kept)).trans kept
  have left_ : withdraw.after.acctOrEmpty poolsReceiptKey = withdraw.receipt.new := rfl
  have shape : withdraw.receipt.new = { withdraw.receipt.old with data := withdraw.receipt.new.data } := only.2.1
  have lamports : withdraw.receipt.new.lamports = 1_500_000 :=
    (congrArg ChainAcct.lamports shape).trans (by decide +kernel)
  have length : withdraw.receipt.new.data.size ≤ 10_000 :=
    Nat.le_trans (Nat.le_of_eq only.2.2) (by decide +kernel)
  let shut : Audit.CloseReceipt :=
    { c := withdraw.after
      pid := poolsPid
      sg := [poolsOwnerKey]
      ix := closeReceiptIx
      metas := closeReceiptMetas poolsReceiptKey poolsOwnerKey
      cpi := defaultCpiHandler
      linked := []
      returns := fun _ _ => none
      enough := Nat.le_refl 2
      fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 2 ≤ _ by decide) (by decide) fun m member => by
        refine Nat.le_trans (m := 10_000) ?_ (by decide)
        simp only [closeReceiptMetas, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact length
        · rw [payer]
          decide +kernel
      opcode := by decide +kernel
      policy := defaultCpiHandler_satisfies_cpiPolicyNested poolsPid
      unlinked := unlinked_nil }
  have fourth : shut.ok := (closes.1.2 shut).mpr (by
    unfold Audit.CloseReceipt.Allowed Attempt.Distinct IsRecord
    have data : shut.receipt.old = withdraw.receipt.new := left_
    have read : shut.receipt.before = withdraw.receipt.after :=
      congrArg Rec.Receipt.readBytes (congrArg ChainAcct.data data)
    have pays : shut.owner.old = atWithdraw.acctOrEmpty poolsOwnerKey := payer
    refine ⟨rfl, ?_, rfl, rfl, ?_, ?_, .head _, ?_, ?_⟩
    · change List.Nodup [poolsReceiptKey, poolsOwnerKey]
      decide +kernel
    · rw [data]
      exact record
    · rw [read]
      exact owns
    · rw [read]
      exact empty
    · rw [pays, data, lamports]
      decide +kernel)
  exact ⟨cancel, request, withdraw, shut, first, second, third, fourth, by decide +kernel, left, follows, rfl, left_,
    by decide +kernel, by decide +kernel, (closes.2.1 shut fourth).1⟩

end Percolator.BufferPools.Proofs.ExitRow

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.ExitRow."
