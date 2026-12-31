import Percolator.BufferPools.Proofs.DepositExamples
import Percolator.BufferPools.Proofs.ForfeitPromises

/-!
# A bankruptcy buffer pool that losses have closed opens again

A bankruptcy buffer of 1 unit for 1,000,000 shares. The pool takes no deposit. The holder of all shares but the locked
1,000 forfeits them, which costs nothing, and the pool that this leaves takes a deposit (`Deposit.OpensAgain`).
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ReopenExample

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.CallRecordTest
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec
open Percolator.BufferPools.Abi Percolator.BufferPools.Audit
open DepositExamples

/-- A bankruptcy buffer pool with `total` shares. -/
def poolWith (total : UInt64) : ChainAcct :=
  ⟨poolKey, poolsPid, poolsPoolRent, patchFieldList Pool.size.toNat
    [(0, u32ToLeBytes Pool.marker), (Pool.poolKindOff.toNat, [1]), (Pool.totalSharesOff.toNat, u64ToLeBytes total),
     (Pool.percolatorProgOff.toNat, pubkeyToBytes poolsCoreProgKey), (Pool.dexOff.toNat, pubkeyToBytes poolsDexKey),
     (Pool.marketOff.toNat, pubkeyToBytes poolsMktKey), (Pool.quoteMintOff.toNat, pubkeyToBytes poolsMintKey),
     (Pool.marketIdOff.toNat, u64ToLeBytes poolsMktId)], false⟩

/-- The owner's receipt, with `shares` shares. -/
def receiptWith (shares : UInt64) : ChainAcct :=
  ⟨poolsReceiptKey, poolsPid, 1_500_000, patchFieldList Receipt.size.toNat
    [(0, u32ToLeBytes Receipt.marker), (Receipt.sharesOff.toNat, u64ToLeBytes shares),
     (Receipt.poolOff.toNat, pubkeyToBytes poolKey), (Receipt.ownerOff.toNat, pubkeyToBytes poolsOwnerKey)], false⟩

/-- An active market whose bankruptcy buffer has 1 unit left. -/
def lostMarket : ChainAcct :=
  ⟨poolsMktKey, poolsCoreProgKey, 1_000_000, patchFieldList Percolator.Rec.Market.size.toNat
    [(0, u32ToLeBytes Percolator.Rec.Market.marker), (Percolator.Rec.Market.statusOff.toNat, [STATUS_ACTIVE]),
     (Percolator.Rec.Market.dexOff.toNat, pubkeyToBytes poolsDexKey),
     (Percolator.Rec.Market.marketIdOff.toNat, u64ToLeBytes poolsMktId),
     (Percolator.Rec.Market.bankruptcyBufferOff.toNat, u64ToLeBytes 1)], false⟩

def world (total shares : UInt64) : Chain :=
  mkPoolsChain 200 [poolWith total, receiptWith shares, mkSysAcct poolsOwnerKey 500_000, mkPoolsDexAcct, lostMarket,
    mkSysAcct source 1, mkMintAcct, mkSysAcct vault 1, mkCoreProgAcct]

/-- Before the forfeit, and after it: only the locked shares are left. -/
def shutWorld : Chain := world 1_000_000 999_000
def openWorld : Chain := world 1_000 0

theorem smallShut : ∀ m ∈ DepositExamples.metas, (shutWorld.acctOrEmpty m.key).data.size ≤ 10_000 := by decide +kernel
theorem smallOpen : ∀ m ∈ DepositExamples.metas, (openWorld.acctOrEmpty m.key).data.size ≤ 10_000 := by decide +kernel

def forfeitMetas : List TxAccMeta := [⟨poolKey, true⟩, ⟨poolsReceiptKey, true⟩, ⟨poolsOwnerKey, false⟩, ⟨poolsMktKey,
    false⟩]

def forfeit : Audit.Forfeit where
  c := shutWorld
  pid := poolsPid
  sg := [poolsOwnerKey]
  ix := ⟨#[6]⟩
  metas := forfeitMetas
  cpi := othersAccept
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 4 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans ((show ∀ m ∈ forfeitMetas, (shutWorld.acctOrEmpty m.key).data.size ≤ 10_000 by decide +kernel)
      m member) (by decide)
  opcode := by decide +kernel
  policy := othersAccept_allowed poolsPid
  unlinked := unlinked_nil

/-- The deposit of `DepositExamples` (5,000 units, at least 1,000 shares) on one of the two chains. -/
def pay (c : Chain) (small : ∀ m ∈ DepositExamples.metas, (c.acctOrEmpty m.key).data.size ≤ 10_000) :
    Audit.Deposit where
  c := c
  pid := poolsPid
  sg := [poolsOwnerKey, poolsReceiptKey]
  ix := packet
  metas := DepositExamples.metas
  cpi := othersAccept
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 10
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (small m member) (by decide)
  opcode := by decide +kernel
  policy := othersAccept_allowed poolsPid
  unlinked := unlinked_nil

theorem forfeit_ok : forfeit.ok := by
  refine (ForfeitPromises.only_and_always.2 forfeit).mpr ?_
  have there : IsMarketOf forfeit.pool.before forfeit.mkt := by
    unfold IsMarketOf
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold Forfeit.Allowed Forfeit.WellFormed Forfeit.worth Attempt.Distinct IsRecord
  rw [ite_eq_left there]
  exact ⟨⟨rfl, by decide +kernel, .head _, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem shut : (pay shutWorld smallShut).WellFormed ∧ (pay shutWorld smallShut).MarketTakesMoney ∧
    0 < (pay shutWorld smallShut).minted ∧ ¬ (pay shutWorld smallShut).ok := by
  have used : (pay shutWorld smallShut).InUse := by
    unfold Deposit.InUse
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine ⟨?_, ?_, by decide +kernel, fun ok => ?_⟩
  · unfold Deposit.WellFormed Attempt.Distinct IsRecord
    exact ⟨rfl, by decide +kernel, by decide +kernel, .head _, by decide +kernel, .inr used, by decide +kernel,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · unfold Deposit.MarketTakesMoney IsMarketOf
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · have low := ((DepositPromises.only_and_always.2 _).1 ok).2.2.2.2.2.2
    revert low
    decide +kernel

theorem again_allowed : (pay openWorld smallOpen).Allowed := by
  have used : (pay openWorld smallOpen).InUse := by
    unfold Deposit.InUse
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold Deposit.Allowed Deposit.WellFormed Deposit.MarketTakesMoney IsMarketOf Attempt.Distinct IsRecord
  exact ⟨⟨rfl, by decide +kernel, by decide +kernel, .head _, by decide +kernel, .inr used, by decide +kernel,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem again_accepts : (pay openWorld smallOpen).CoreAccepts := by
  refine ⟨by decide +kernel, fun c₁ ⟨_, _, same⟩ =>
    takes (show poolsCoreProgKey ≠ _ by decide) (show poolsCoreProgKey ≠ _ by decide) fun a listed => ?_⟩
  rw [(same a.1).2]
  have passed : a.1 ∈ DepositExamples.metas.map TxAccMeta.key := by
    change a ∈ [(poolsDexKey, true, false), (poolsMktKey, true, false), (poolsOwnerKey, false, true),
      (source, true, false), (poolsMintKey, false, false), (vault, true, false),
      (splTokenProgId, false, false)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    unfold DepositExamples.metas
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
    all_goals simp
  obtain ⟨m, member, is⟩ := List.mem_map.mp passed
  rw [← is]
  exact smallOpen m member

theorem left_by_forfeit : (pay openWorld smallOpen).pool.before = forfeit.pool.after := by
  have fewer := ForfeitPromises.pool_has_fewer forfeit forfeit_ok
  have total : forfeit.pool.after.totalShares = 1000 := by
    refine UInt64.toNat_inj.mp ?_
    have sum := fewer.2
    have held : forfeit.receipt.before.shares.toNat = 999_000 := by decide +kernel
    have all : forfeit.pool.before.totalShares.toNat = 1_000_000 := by decide +kernel
    change _ = 1000
    omega
  rw [fewer.1, total]
  decide +kernel

theorem opensAgain : Deposit.OpensAgain :=
  ⟨forfeit, pay shutWorld smallShut, pay openWorld smallOpen, forfeit_ok, rfl, rfl, shut.1, shut.2.1, shut.2.2.1,
    shut.2.2.2, left_by_forfeit, rfl, DepositPromises.works_if _ again_allowed again_accepts⟩

end Percolator.BufferPools.Proofs.ReopenExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.ReopenExample."
