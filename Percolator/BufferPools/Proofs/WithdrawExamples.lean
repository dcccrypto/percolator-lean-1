import Percolator.Core.Proofs.PotPayoutExample
import Percolator.BufferPools.Proofs.DepositExamples
import Percolator.BufferPools.Proofs.WithdrawPromises

/-!
# Percolator.BufferPools.Proofs.WithdrawExamples

Op 2 and Op 8 `Withdraw`: withdrawals that work, for both kinds of pool. Core is a stand-in that accepts every call.
The dex, its vault, the mint and the receiving account are those of Core's own examples.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.WithdrawExamples

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.CallRecordTest
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec Percolator.BufferPools.Audit
open Percolator.BufferPools.Abi Percolator.Core.Abi
open Percolator.Core.Audit.PotPayout (exampleDex)

/-- The two waiting times of the examples. -/
def cooldown : UInt64 := 10
def delay (waits : Bool) : UInt64 := if waits then 100 else 0

/-- The address of each example pool, and its bump. -/
def address : PoolKind → Bool → Pubkey × UInt8
  | .crossMarginBuffer, false =>
    (⟨6609837764921907361, 823174401425045154, 8416949057547999802, 10867304857663444881⟩, 255)
  | .crossMarginBuffer, true =>
    (⟨3702700204078218362, 6957180918215752452, 5305988891110933069, 13287313313396704693⟩, 255)
  | .bankruptcyBuffer, false =>
    (⟨11395613901324534504, 2208469084412339038, 14223664414320146292, 15804201770562233705⟩, 251)
  | .bankruptcyBuffer, true =>
    (⟨1362485630088123178, 3225072247079974941, 9027595566334733860, 2385878649622430701⟩, 253)

/-- A pool with this many shares. -/
def poolAccount (kind : PoolKind) (waits : Bool) (shares : UInt64) : ChainAcct :=
  ⟨(address kind waits).1, poolsPid, poolsPoolRent, patchFieldList Pool.size.toNat
    [(0, u32ToLeBytes Pool.marker), (Pool.bumpOff.toNat, [(address kind waits).2]),
     (Pool.poolKindOff.toNat, [kind.byte]), (Pool.cooldownSlotsOff.toNat, u64ToLeBytes cooldown),
     (Pool.totalSharesOff.toNat, u64ToLeBytes shares), (Pool.percolatorProgOff.toNat, pubkeyToBytes abiVaultPid),
     (Pool.dexOff.toNat, pubkeyToBytes abiDexKey), (Pool.marketOff.toNat, pubkeyToBytes abiWMktKey),
     (Pool.quoteMintOff.toNat, pubkeyToBytes abiWMintKey),
     (Pool.withdrawDelaySlotsOff.toNat, u64ToLeBytes (delay waits)),
     (Pool.marketIdOff.toNat, u64ToLeBytes poolsMktId)], false⟩

/-- A receipt with 1,000 of them. 400 are requested, for at most 2,400. -/
def receiptAccount (kind : PoolKind) (waits : Bool) : ChainAcct :=
  ⟨poolsReceiptKey, poolsPid, 1_500_000, patchFieldList Receipt.size.toNat
    [(0, u32ToLeBytes Receipt.marker), (Receipt.sharesOff.toNat, u64ToLeBytes 1_000),
     (Receipt.poolOff.toNat, pubkeyToBytes (address kind waits).1),
     (Receipt.ownerOff.toNat, pubkeyToBytes poolsOwnerKey),
     (Receipt.lastDepositSlotOff.toNat, u64ToLeBytes 20), (Receipt.pendingWithdrawSharesOff.toNat, u64ToLeBytes 400),
     (Receipt.withdrawUnlockSlotOff.toNat, u64ToLeBytes 150),
     (Receipt.exitCapPayoutOff.toNat, u64ToLeBytes 2_400)], false⟩

/-- The market has 10,000 of each kind of money. It has also lent `lent` to winners. -/
def marketAccount (authority : Pubkey) (lent : UInt64) : ChainAcct :=
  let put (field : UInt64) (bytes : List UInt8) := (field.toNat, bytes)
  ⟨abiWMktKey, abiVaultPid, 1_000_000, patchFieldList Percolator.Rec.Market.size.toNat
    [(0, u32ToLeBytes Percolator.Rec.Market.marker), put Percolator.Rec.Market.dexOff (pubkeyToBytes abiDexKey),
     put Percolator.Rec.Market.marketIdOff (u64ToLeBytes poolsMktId),
     put Percolator.Rec.Market.crossMarginBufferOff (u64ToLeBytes 10_000),
     put Percolator.Rec.Market.bankruptcyBufferOff (u64ToLeBytes 10_000),
     put Percolator.Rec.Market.crossMarginLentOff (u64ToLeBytes lent),
     put Percolator.Rec.Market.crossMarginBufferAuthOff (pubkeyToBytes authority),
     put Percolator.Rec.Market.bankruptcyBufferAuthOff (pubkeyToBytes authority)], false⟩

def accounts (kind : PoolKind) (waits : Bool) (lent : UInt64) : List ChainAcct :=
  [poolAccount kind waits 2_000, receiptAccount kind waits, mkSysAcct poolsOwnerKey 500_000, exampleDex,
   marketAccount (address kind waits).1 lent, openDestAcct, abiMintAcct, openVaultAcct]

def metas (kind : PoolKind) (waits : Bool) : List TxAccMeta :=
  [⟨(address kind waits).1, true⟩, ⟨poolsReceiptKey, true⟩, ⟨poolsOwnerKey, false⟩, ⟨abiDexKey, false⟩, ⟨abiWMktKey,
      true⟩,
   ⟨abiWDestKey, true⟩, ⟨abiWMintKey, false⟩, ⟨abiVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨abiVaultPid, false⟩]

/-- The owner gives up 400 shares and accepts nothing less than all that they are worth. -/
def packet (kind : PoolKind) : ByteArray := ⟨(kind.withdrawOp :: (u64ToLeBytes 400 ++ u64ToLeBytes 2_000)).toArray⟩

theorem small (kind : PoolKind) (waits lends : Bool) : ∀ m ∈ metas kind waits,
    ((mkPoolsChain 200 (accounts kind waits (if lends then 500 else 0))).acctOrEmpty m.key).data.size ≤ 10_000 := by
  cases kind
  all_goals
    cases waits
    all_goals
      cases lends
      all_goals decide +kernel

/-- An example of `Withdraw`. Core stands for any program that accepts the call. -/
def attempt (kind : PoolKind) (waits lends : Bool) : Audit.Withdraw kind where
  c := mkPoolsChain 200 (accounts kind waits (if lends then 500 else 0))
  pid := poolsPid
  sg := [poolsOwnerKey]
  ix := packet kind
  metas := metas kind waits
  cpi := othersAccept
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 10
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by
      cases kind
      all_goals decide) fun m member =>
    Nat.le_trans (small kind waits lends m member) (by decide)
  opcode := by
    cases kind
    all_goals decide +kernel
  policy := othersAccept_allowed poolsPid
  unlinked := unlinked_nil

theorem signs (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).PoolCanSign := by
  unfold Audit.Withdraw.PoolCanSign DslPdaExt.IsProgramAddress
  cases kind
  all_goals
    cases waits
    all_goals
      cases lends
      all_goals decide +kernel

theorem formed (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).WellFormed := by
  have gate := signs kind waits lends
  revert gate
  unfold Audit.Withdraw.WellFormed Attempt.Distinct IsRecord
  cases kind
  all_goals
    cases waits
    all_goals
      cases lends
      all_goals
        intro gate
        exact ⟨rfl, by decide +kernel, by decide +kernel, .head _, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, gate, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem lives (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).MarketLives := by
  unfold Audit.Withdraw.MarketLives IsMarketOf
  cases kind
  all_goals
    cases waits
    all_goals
      cases lends
      all_goals decide +kernel

theorem due (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).Due ∧
    0 < (attempt kind waits lends).least ∧ (attempt kind waits lends).least ≤ (attempt kind waits lends).payout := by
  refine (WithdrawPromises.fine_iff _).mp ?_
  unfold WithdrawAllowed.Fine
  cases kind
  all_goals
    cases waits
    all_goals
      cases lends
      all_goals decide +kernel

theorem accepts (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).CoreAccepts := by
  refine ⟨?_, fun c₁ ⟨_, _, same⟩ =>
    DepositExamples.takes (show abiVaultPid ≠ _ by decide) (show abiVaultPid ≠ _ by decide) fun a listed => ?_⟩
  · cases kind
    all_goals
      cases waits
      all_goals
        cases lends
        all_goals decide +kernel
  · rw [(same a.1).2]
    have passed : a.1 ∈ (metas kind waits).map TxAccMeta.key := by
      change a ∈ [(abiDexKey, false, false), (abiWMktKey, true, false), ((address kind waits).1, false, true),
        (abiWDestKey, true, false), (abiWMintKey, false, false), (abiVaultKey, true, false),
        (splTokenProgId, false, false)]
        at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      unfold metas
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
      all_goals simp
    obtain ⟨m, member, is⟩ := List.mem_map.mp passed
    rw [← is]
    exact small kind waits lends m member

theorem works (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).ok :=
  WithdrawPromises.works_if _ ⟨formed .., lives .., (due ..).1, (due ..).2⟩ (accepts ..)

/-- For both kinds, with a waiting time and without, and while money is lent out. -/
theorem stand_in : (∀ kind, (∃ d : Audit.Withdraw kind, d.ok ∧ d.waits) ∧ ∃ d : Audit.Withdraw kind, d.ok ∧ ¬ d.waits) ∧
    ∃ d : Audit.Withdraw .crossMarginBuffer, d.ok ∧ d.mkt.before.crossMarginLent ≠ 0 := by
  refine ⟨fun kind => ⟨⟨_, works kind true false, ?_⟩, _, works kind false false, ?_⟩,
    _, works .crossMarginBuffer true true, ?_⟩
  · cases kind
    all_goals
      unfold Audit.Withdraw.waits
      decide +kernel
  · cases kind
    all_goals
      unfold Audit.Withdraw.waits
      decide +kernel
  · decide +kernel

end Percolator.BufferPools.Proofs.WithdrawExamples

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.WithdrawExamples."
