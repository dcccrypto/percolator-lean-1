import LeanSVM.Verify.CallRecordTest
import LeanSVM.Verify.MintToAccepted
import Percolator.BufferPools.Abi.BufferPools
import Percolator.BufferPools.Proofs.DepositPromises

/-!
# Percolator.BufferPools.Proofs.DepositExamples

Op 1 `Deposit`: a deposit into a cross-margin buffer pool and a first one into a bankruptcy buffer pool, with a stand-in
for Core.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.DepositExamples

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.CallRecordTest
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec
open Percolator.BufferPools.Abi Percolator.BufferPools.Audit

def poolKey : Pubkey := ⟨51, 52, 53, 54⟩
def source : Pubkey := ⟨41, 42, 43, 44⟩
def vault : Pubkey := ⟨45, 46, 47, 48⟩

/-- A cross-margin buffer pool with 2,000 shares, or a new bankruptcy buffer pool without shares. -/
def poolAccount (first : Bool) : ChainAcct :=
  ⟨poolKey, poolsPid, poolsPoolRent, patchFieldList Pool.size.toNat
    [(0, u32ToLeBytes Pool.marker), (Pool.poolKindOff.toNat, [if first then 1 else 0]),
     (Pool.totalSharesOff.toNat, u64ToLeBytes (if first then 0 else 2_000)),
     (Pool.percolatorProgOff.toNat, pubkeyToBytes poolsCoreProgKey), (Pool.dexOff.toNat, pubkeyToBytes poolsDexKey),
     (Pool.marketOff.toNat, pubkeyToBytes poolsMktKey), (Pool.quoteMintOff.toNat, pubkeyToBytes poolsMintKey),
     (Pool.marketIdOff.toNat, u64ToLeBytes poolsMktId)], false⟩

/-- A receipt with 1,000 shares, or one that is not in use yet. -/
def receiptAccount (first : Bool) : ChainAcct :=
  ⟨poolsReceiptKey, poolsPid, 1_500_000, patchFieldList Receipt.size.toNat (if first then [] else
    [(0, u32ToLeBytes Receipt.marker), (Receipt.sharesOff.toNat, u64ToLeBytes 1_000),
     (Receipt.poolOff.toNat, pubkeyToBytes poolKey), (Receipt.ownerOff.toNat, pubkeyToBytes poolsOwnerKey)]), false⟩

/-- An active market with 10,000 of each kind of money. -/
def marketAccount : ChainAcct :=
  ⟨poolsMktKey, poolsCoreProgKey, 1_000_000, patchFieldList Percolator.Rec.Market.size.toNat
    [(0, u32ToLeBytes Percolator.Rec.Market.marker), (Percolator.Rec.Market.statusOff.toNat, [STATUS_ACTIVE]),
     (Percolator.Rec.Market.dexOff.toNat, pubkeyToBytes poolsDexKey), (Percolator.Rec.Market.marketIdOff.toNat,
         u64ToLeBytes poolsMktId),
     (Percolator.Rec.Market.crossMarginBufferOff.toNat, u64ToLeBytes 10_000),
         (Percolator.Rec.Market.bankruptcyBufferOff.toNat,
         u64ToLeBytes 10_000)], false⟩

def accounts (first : Bool) : List ChainAcct :=
  [poolAccount first, receiptAccount first, mkSysAcct poolsOwnerKey 500_000, mkPoolsDexAcct, marketAccount,
   mkSysAcct source 1, mkMintAcct, mkSysAcct vault 1, mkCoreProgAcct]

def metas : List TxAccMeta :=
  [⟨poolKey, true⟩, ⟨poolsReceiptKey, true⟩, ⟨poolsOwnerKey, false⟩, ⟨poolsDexKey, true⟩, ⟨poolsMktKey, true⟩, ⟨source,
      true⟩,
   ⟨poolsMintKey, false⟩, ⟨vault, true⟩, ⟨splTokenProgId, false⟩, ⟨poolsCoreProgKey, false⟩]

/-- The owner pays 5,000 and accepts nothing less than 1,000 shares. -/
def packet : ByteArray := ⟨(1 :: (u64ToLeBytes 5_000 ++ u64ToLeBytes 1_000)).toArray⟩

theorem small (first : Bool) : ∀ m ∈ metas,
    ((mkPoolsChain 200 (accounts first)).acctOrEmpty m.key).data.size ≤ 10_000 := by
  cases first
  all_goals decide +kernel

/-- An example of `Deposit`. Core stands for any program that accepts the call. It moves no money. -/
def attempt (first : Bool) : Audit.Deposit where
  c := mkPoolsChain 200 (accounts first)
  pid := poolsPid
  sg := [poolsOwnerKey, poolsReceiptKey]
  ix := packet
  metas := metas
  cpi := othersAccept
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 10
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (small first m member) (by decide)
  opcode := by decide +kernel
  policy := othersAccept_allowed poolsPid
  unlinked := unlinked_nil

theorem use : (attempt false).InUse ∧ (attempt true).FirstUse := by
  unfold Deposit.InUse Deposit.FirstUse
  exact ⟨by decide +kernel, by decide +kernel, .tail _ (.head _), by decide +kernel⟩

theorem allowed (first : Bool) : (attempt first).Allowed := by
  have used : (attempt first).FirstUse ∨ (attempt first).InUse := by
    cases first
    · exact .inr use.1
    · exact .inl use.2
  unfold Deposit.Allowed Deposit.WellFormed Deposit.MarketTakesMoney IsMarketOf Attempt.Distinct IsRecord
  revert used
  cases first
  all_goals
    intro used
    exact ⟨⟨rfl, by decide +kernel, by decide +kernel, .head _, by decide +kernel, used, by decide +kernel,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A program that takes every call and changes nothing accepts, whatever accounts it gets. -/
theorem takes {program : Pubkey} (notToken : program ≠ splTokenProgId) (notSystem : program ≠ systemProgId)
    {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)} {c : Chain}
    (small : ∀ a ∈ accounts, (c.acctOrEmpty a.1).data.size ≤ 10_000) :
    Accepts othersAccept program data accounts c := by
  intro mem inv shown
  have key : memReadPubkey mem inv.progKeyPtr = program := by
    refine pubkeyToBytes_injective ?_
    rw [← memReadBytes_32_eq_pubkeyToBytes_mem]
    exact shown.program
  have unknown : ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := by
    rintro (⟨w0, w1, w2, w3⟩ | zero)
    · refine notToken (key.symm.trans ?_)
      unfold memReadPubkey
      rw [w0, w1, w2, w3]
      rfl
    · refine notSystem (key.symm.trans ?_)
      exact (memIsZero32_iff_readPubkey { mem := mem } inv.progKeyPtr).mp zero
  refine ⟨mem, ite_eq_right unknown, shown.within_limits (fun info listed _ => ?_) fun _ _ => rfl⟩
  have there : cpiSnapshot mem info ∈ accounts.map fun a => CpiAccountSnapshot.of (c.acctOrEmpty a.1) :=
    shown.infos ▸ List.mem_map_of_mem listed
  obtain ⟨a, member, same⟩ := List.mem_map.mp there
  have size : (c.acctOrEmpty a.1).data.size = info.dataLen.toNat := by
    have lens := congrArg (fun s => s.data.length) same
    unfold cpiSnapshot CpiAccountSnapshot.of at lens
    exact lens.trans (SplMintTo.bytes_length mem _ _)
  have := small a member
  refine UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq size.symm) (Nat.le_trans this (by decide)))

theorem accepts (first : Bool) : (attempt first).CoreAccepts := by
  refine ⟨?_, fun c₁ ⟨_, _, same⟩ =>
    takes (show poolsCoreProgKey ≠ _ by decide) (show poolsCoreProgKey ≠ _ by decide) fun a listed => ?_⟩
  · cases first
    all_goals decide +kernel
  · rw [(same a.1).2]
    have passed : a.1 ∈ metas.map TxAccMeta.key := by
      change a ∈ [(poolsDexKey, true, false), (poolsMktKey, true, false), (poolsOwnerKey, false, true),
        (source, true, false), (poolsMintKey, false, false), (vault, true, false),
        (splTokenProgId, false, false)] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      unfold metas
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
      all_goals simp
    obtain ⟨m, member, is⟩ := List.mem_map.mp passed
    rw [← is]
    exact small first m member

theorem stand_in : (∃ d : Audit.Deposit, d.ok ∧ d.pool.before.poolKind = 0 ∧ d.total ≠ 0 ∧ d.InUse) ∧
    ∃ d : Audit.Deposit, d.ok ∧ d.pool.before.poolKind = 1 ∧ d.total = 0 ∧ d.FirstUse :=
  ⟨⟨attempt false, DepositPromises.works_if _ (allowed _) (accepts _), by decide +kernel, by decide +kernel, use.1⟩,
   ⟨attempt true, DepositPromises.works_if _ (allowed _) (accepts _), by decide +kernel, by decide +kernel, use.2⟩⟩

end Percolator.BufferPools.Proofs.DepositExamples

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.DepositExamples."
