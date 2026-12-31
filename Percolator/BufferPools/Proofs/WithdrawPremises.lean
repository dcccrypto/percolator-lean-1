import Percolator.Core.Proofs.SaneStep
import Percolator.BufferPools.Proofs.WithdrawExamples

/-!
# Percolator.BufferPools.Proofs.WithdrawPremises

Op 2 and Op 8 `Withdraw`: the conditions of sentence 6 can all be true at once, and the vault of the example covers all
that Core records, as sentence 7 asks.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.WithdrawPremises

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec Percolator.BufferPools.Audit
open Percolator.BufferPools.Abi Percolator.Core.Abi
open Percolator.Core.Audit (VaultCovers owedBy MarketOf PortfolioOf tokens)
open WithdrawExamples

/-! ### 6: all shares, for at least 1 -/

/-- The owner gives up all 1,000 shares for at least 1. -/
def allShares (kind : PoolKind) : ByteArray :=
  ⟨(kind.withdrawOp :: (u64ToLeBytes 1_000 ++ u64ToLeBytes 1)).toArray⟩

def leaveAll (kind : PoolKind) : Audit.Withdraw kind :=
  { attempt kind false false with
    ix := allShares kind
    fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by
        cases kind
        all_goals decide) fun m member =>
      Nat.le_trans (small kind false false m member) (by decide)
    opcode := by
      cases kind
      all_goals decide +kernel }

/-- The other way out, on the same accounts. -/
def forfeit (kind : PoolKind) : Audit.Forfeit where
  c := (leaveAll kind).c
  pid := poolsPid
  sg := [poolsOwnerKey]
  ix := ⟨#[6]⟩
  metas := [⟨(address kind false).1, true⟩, ⟨poolsReceiptKey, true⟩, ⟨poolsOwnerKey, false⟩, ⟨abiWMktKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := by
    cases kind
    all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested poolsPid
  unlinked := unlinked_nil

theorem forfeit_formed (kind : PoolKind) : (forfeit kind).WellFormed := by
  unfold Forfeit.WellFormed Attempt.Distinct IsRecord
  cases kind
  all_goals exact ⟨rfl, by decide +kernel, .head _, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem leave_formed (kind : PoolKind) : (leaveAll kind).WellFormed := by
  have gate : (leaveAll kind).PoolCanSign := by
    unfold Audit.Withdraw.PoolCanSign DslPdaExt.IsProgramAddress
    cases kind
    all_goals decide +kernel
  revert gate
  unfold Audit.Withdraw.WellFormed Attempt.Distinct IsRecord
  cases kind
  all_goals
    intro gate
    exact ⟨rfl, by decide +kernel, by decide +kernel, .head _, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, gate, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem leave_due (kind : PoolKind) : (leaveAll kind).Due ∧ (leaveAll kind).least = 1 ∧
    (leaveAll kind).shares = (leaveAll kind).receipt.before.shares.toNat ∧ ¬ (leaveAll kind).waits := by
  unfold Audit.Withdraw.Due Audit.Withdraw.waits
  cases kind
  all_goals decide +kernel

theorem leave_accepts (kind : PoolKind) : (leaveAll kind).CoreAccepts := by
  obtain ⟨plain, _⟩ := accepts kind false false
  refine ⟨plain, fun c₁ ⟨_, _, same⟩ =>
    DepositExamples.takes (show abiVaultPid ≠ _ by decide) (show abiVaultPid ≠ _ by decide) fun a listed => ?_⟩
  rw [(same a.1).2]
  have passed : a.1 ∈ (metas kind false).map TxAccMeta.key := by
    change a ∈ [(abiDexKey, false, false), (abiWMktKey, true, false), ((address kind false).1, false, true),
      (abiWDestKey, true, false), (abiWMintKey, false, false), (abiVaultKey, true, false),
      (splTokenProgId, false, false)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    unfold metas
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
    all_goals simp
  obtain ⟨m, member, is⟩ := List.mem_map.mp passed
  rw [← is]
  exact small kind false false m member

/-- An account of an example chain is one of its list. -/
theorem found {accounts : List ChainAcct} {k : Pubkey} {a : ChainAcct}
    (get : (mkPoolsChain 200 accounts).accts k = some a) : a ∈ accounts := by
  simp only [mkPoolsChain, mkChain] at get
  obtain ⟨e, seen, rfl⟩ := Option.map_eq_some_iff.mp get
  obtain ⟨b, listed, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some seen)
  exact listed

theorem live (kind : PoolKind) : LiveChain (leaveAll kind).c := fun k a get => by
  have all : ∀ a ∈ accounts kind false 0, a.lamports ≠ 0 := by
    cases kind
    all_goals decide +kernel
  exact all a (found get)

/-! ### 7: the vault covers all that Core records -/

/-- The sum over different keys, if only one key counts. -/
theorem only_one (f : Pubkey → Nat) (a : Pubkey) (ks : List Pubkey) (once : ks.Nodup)
    (zero : ∀ k ∈ ks, k ≠ a → f k = 0) : (ks.map f).sum ≤ f a := by
  have split_ := Percolator.Core.Proofs.SaneStep.sum_erase f a ks
  have rest : ((ks.erase a).map f).sum = 0 := List.sum_eq_zero_iff_forall_eq_nat.mpr fun n member => by
    obtain ⟨k, inside, rfl⟩ := List.mem_map.mp member
    exact zero k (List.mem_of_mem_erase inside) fun is => once.not_mem_erase (is ▸ inside)
  omega

theorem covered (kind : PoolKind) : VaultCovers (mkPoolsChain 200 (accounts kind false 0)) abiVaultPid abiDexKey
    abiVaultKey := by
  intro ks once
  refine Nat.le_trans (only_one _ abiWMktKey ks once fun k _ no => ?_) (by
    cases kind
    all_goals decide +kernel)
  have foreign (owned : ((mkPoolsChain 200 (accounts kind false 0)).acctOrEmpty k).owner = abiVaultPid) :
      ((mkPoolsChain 200 (accounts kind false 0)).acctOrEmpty k).data.size ≠ Percolator.Rec.Market.size.toNat ∧
      ((mkPoolsChain 200 (accounts kind false 0)).acctOrEmpty k).data.size ≠
        Percolator.Rec.Portfolio.accountSize.toNat := by
    have all : ∀ a ∈ accounts kind false 0, a.key ≠ abiWMktKey → a.owner = abiVaultPid →
        a.data.size ≠ Percolator.Rec.Market.size.toNat ∧ a.data.size ≠ Percolator.Rec.Portfolio.accountSize.toNat := by
      cases kind
      all_goals decide +kernel
    cases get : (mkPoolsChain 200 (accounts kind false 0)).accts k with
    | none =>
      simp only [Chain.acctOrEmpty, get] at owned
      exact absurd owned (by decide)
    | some a =>
      simp only [Chain.acctOrEmpty, get] at owned ⊢
      have key : a.key = k := (mkPoolsChain 200 (accounts kind false 0)).keysConsistent k a get
      exact all a (found get) (fun is => no (key.symm.trans is)) owned
  unfold owedBy
  dsimp only
  rw [ite_eq_right fun is => (foreign is.1).1 is.2.1, ite_eq_right fun is => (foreign is.1).2 is.2.1]

/-- Two attempts that meet every condition of `NobodyIsStuck`, in a pool without a waiting time. -/
theorem leaves (kind : PoolKind) : ∃ (w : Audit.Withdraw kind) (f : Forfeit), w.Leaves f ∧ ¬ w.waits ∧
    0 < w.payout :=
  ⟨leaveAll kind, forfeit kind, ⟨by
    cases kind
    all_goals rfl, leave_formed kind, forfeit_formed kind, (leave_due kind).1, (leave_due kind).2.2.1,
    (leave_due kind).2.1, fun waits => absurd waits (leave_due kind).2.2.2, fun _ => leave_accepts kind, live kind⟩,
    (leave_due kind).2.2.2, by
    cases kind
    all_goals decide +kernel⟩

end Percolator.BufferPools.Proofs.WithdrawPremises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.WithdrawPremises."
