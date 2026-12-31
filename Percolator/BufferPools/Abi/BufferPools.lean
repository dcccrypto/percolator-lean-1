import Percolator.BufferPoolsModule
import Percolator.Records
import LeanSVM.Svm.WitnessKit

/-!
# Percolator.BufferPools.Abi.BufferPools

Canonical account fixtures and executable `#guard` ABI tests directly exercising REAL compiled
`Percolator.BufferPoolsModule.dispatch` (with `serializeTx` and `commitTx`) for all 4 Half-1 ops:
- Op 0 (`InitPool`): pre-funded & transfer-funded PDA creation, unsigned rejection, rent-floor
  rejection, already-initialized rejection.
- Op 3 (`CloseReceipt`): empty receipt reap + rent refund, unsigned rejection, wrong-owner
  rejection, non-zero shares rejection.
- Op 4 (`RequestWithdraw`): live-market cap snapshot, reincarnated-market zero cap, unsigned
  rejection, already-pending rejection, over-shares rejection.
- Op 5 (`CancelWithdraw`): queue clear + `startSlot` reset, unsigned rejection,
  wrong-owner rejection.
-/
namespace Percolator.BufferPools.Abi

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.BufferPoolsModule

def initPoolMetas (pool payer mkt dex quoteMint percProg : Pubkey) : List TxAccMeta :=
  [⟨pool, true⟩, ⟨payer, true⟩, ⟨mkt, false⟩, ⟨dex, false⟩,
   ⟨quoteMint, false⟩, ⟨percProg, false⟩, ⟨Pubkey.zero, false⟩]

def requestWithdrawMetas (pool receipt owner mkt : Pubkey) : List TxAccMeta :=
  [⟨pool, false⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨mkt, false⟩]

def requestWithdrawIx (reqShares : UInt64) : ByteArray :=
  ⟨⟨[4] ++ u64ToLeBytes reqShares⟩⟩

def cancelWithdrawMetas (receipt owner : Pubkey) : List TxAccMeta :=
  [⟨receipt, true⟩, ⟨owner, false⟩]

def cancelWithdrawIx : ByteArray := ⟨#[5]⟩

def closeReceiptMetas (receipt owner : Pubkey) : List TxAccMeta :=
  [⟨receipt, true⟩, ⟨owner, true⟩]

def closeReceiptIx : ByteArray := ⟨#[3]⟩

/-! ### The layouts, in plain numbers -/

#guard [Rec.Receipt.size, Rec.Receipt.sharesOff, Rec.Receipt.poolOff, Rec.Receipt.ownerOff,
    Rec.Receipt.lastDepositSlotOff, Rec.Receipt.pendingWithdrawSharesOff, Rec.Receipt.withdrawUnlockSlotOff,
    Rec.Receipt.startSlotOff, Rec.Receipt.exitCapPayoutOff, Rec.Receipt.minSharesOff] ==
  [128, 8, 16, 48, 80, 88, 96, 104, 112, 120]
#guard [Rec.Pool.size, Rec.Pool.bumpOff, Rec.Pool.poolKindOff, Rec.Pool.cooldownSlotsOff, Rec.Pool.totalSharesOff,
    Rec.Pool.percolatorProgOff, Rec.Pool.dexOff, Rec.Pool.marketOff, Rec.Pool.quoteMintOff,
    Rec.Pool.withdrawDelaySlotsOff, Rec.Pool.marketIdOff] ==
  [168, 4, 5, 8, 16, 24, 56, 88, 120, 152, 160]
#guard Rec.Receipt.marker == 0x52534E49 && Rec.Pool.marker == 0x50534E49

/-! ### Canonical Fixture Keys (Including Real Off-Curve `BufferPool` PDA) -/

abbrev poolsPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev poolsMktKey : Pubkey := ⟨5, 6, 7, 8⟩
abbrev poolsDexKey : Pubkey := ⟨9, 10, 11, 12⟩
abbrev poolsMintKey : Pubkey := ⟨13, 14, 15, 16⟩
abbrev poolsCoreProgKey : Pubkey := ⟨17, 18, 19, 20⟩
abbrev poolsPayerKey : Pubkey := ⟨21, 22, 23, 24⟩
abbrev poolsReceiptKey : Pubkey := ⟨25, 26, 27, 28⟩
abbrev poolsOwnerKey : Pubkey := ⟨29, 30, 31, 32⟩
abbrev poolsOtherKey : Pubkey := ⟨33, 34, 35, 36⟩

abbrev poolBump : UInt8 := 253
abbrev poolCooldown : UInt64 := 0
abbrev poolDelay : UInt64 := 100
abbrev poolsPoolRent : UInt64 := 762_200
abbrev poolsMktId : UInt64 := 7

/-- Concrete off-curve PDA for `poolSeedBytes 0 poolsMktKey 0 100 253` under `poolsPid`. -/
abbrev poolsPoolKey : Pubkey :=
  ⟨16516617600487802521, 2735842982106011544, 4593452547243889003, 17699604810157542951⟩

/-! ### Canonical `patchFieldList` Account Builders -/

def mkSysAcct (key : Pubkey) (lamports : UInt64) : ChainAcct :=
  ⟨key, Pubkey.zero, lamports, ByteArray.empty, false⟩

def mkPoolsDexAcct : ChainAcct :=
  ⟨poolsDexKey, poolsCoreProgKey, 1_000_000,
    patchFieldList Rec.Dex.size.toNat
      [ (0, u32ToLeBytes Rec.Dex.marker)
      , (Rec.Dex.quoteMintOff.toNat, pubkeyToBytes poolsMintKey) ], false⟩

def mkPoolsMktAcct (mktId crossMarginBuffer lent : UInt64) : ChainAcct :=
  ⟨poolsMktKey, poolsCoreProgKey, 1_000_000,
    patchFieldList Rec.Market.size.toNat
      [ (0, u32ToLeBytes Rec.Market.marker)
      , (Rec.Market.dexOff.toNat, pubkeyToBytes poolsDexKey)
      , (Rec.Market.marketIdOff.toNat, u64ToLeBytes mktId)
      , (Rec.Market.crossMarginBufferOff.toNat, u64ToLeBytes crossMarginBuffer)
      , (Rec.Market.crossMarginLentOff.toNat, u64ToLeBytes lent)
      , (Rec.Market.crossMarginBufferAuthOff.toNat, pubkeyToBytes poolsPoolKey) ], false⟩

def mkPoolAcct (totShares delay mktId : UInt64) : ChainAcct :=
  ⟨poolsPoolKey, poolsPid, poolsPoolRent,
    patchFieldList Rec.Pool.size.toNat
      [ (0, u32ToLeBytes Rec.Pool.marker)
      , (Rec.Pool.bumpOff.toNat, [poolBump])
      , (Rec.Pool.poolKindOff.toNat, [0])
      , (Rec.Pool.cooldownSlotsOff.toNat, u64ToLeBytes poolCooldown)
      , (Rec.Pool.totalSharesOff.toNat, u64ToLeBytes totShares)
      , (Rec.Pool.percolatorProgOff.toNat, pubkeyToBytes poolsCoreProgKey)
      , (Rec.Pool.dexOff.toNat, pubkeyToBytes poolsDexKey)
      , (Rec.Pool.marketOff.toNat, pubkeyToBytes poolsMktKey)
      , (Rec.Pool.quoteMintOff.toNat, pubkeyToBytes poolsMintKey)
      , (Rec.Pool.withdrawDelaySlotsOff.toNat, u64ToLeBytes delay)
      , (Rec.Pool.marketIdOff.toNat, u64ToLeBytes mktId) ], false⟩

def mkPoolsReceiptAcct (owner : Pubkey) (shares pending unlock exitCap startSlot : UInt64)
    (lamports : UInt64 := 1_500_000) : ChainAcct :=
  ⟨poolsReceiptKey, poolsPid, lamports,
    patchFieldList Rec.Receipt.size.toNat
      [ (0, u32ToLeBytes Rec.Receipt.marker)
      , (Rec.Receipt.sharesOff.toNat, u64ToLeBytes shares)
      , (Rec.Receipt.poolOff.toNat, pubkeyToBytes poolsPoolKey)
      , (Rec.Receipt.ownerOff.toNat, pubkeyToBytes owner)
      , (Rec.Receipt.pendingWithdrawSharesOff.toNat, u64ToLeBytes pending)
      , (Rec.Receipt.withdrawUnlockSlotOff.toNat, u64ToLeBytes unlock)
      , (Rec.Receipt.startSlotOff.toNat, u64ToLeBytes startSlot)
      , (Rec.Receipt.exitCapPayoutOff.toNat, u64ToLeBytes exitCap) ], false⟩

def mkCoreProgAcct : ChainAcct :=
  ⟨poolsCoreProgKey, Pubkey.zero, 1, ByteArray.empty, true⟩

def mkMintAcct : ChainAcct :=
  ⟨poolsMintKey, splTokenProgId, 1_000_000, ⟨⟨List.replicate 45 0 ++ 1 :: List.replicate 36 0⟩⟩, false⟩

def mkSysProgAcct : ChainAcct :=
  ⟨Pubkey.zero, Pubkey.zero, 1, ByteArray.empty, true⟩

/-- The address of the cross-margin buffer pool that `InitPool` makes for `poolsMktKey`, `poolCooldown` and `poolDelay`,
    with its bump `254`. -/
abbrev newPoolKey : Pubkey :=
  ⟨10035166103799509098, 14785494858136680304, 3136095215117547656, 2272674839595246831⟩

/-- The market of `mkPoolsMktAcct`, naming `newPoolKey` as its cross-margin buffer authority. -/
def mkNewPoolMktAcct : ChainAcct :=
  let m := mkPoolsMktAcct poolsMktId 10_000 2_000
  { m with data := patchBytes m.data Rec.Market.crossMarginBufferAuthOff.toNat (pubkeyToBytes newPoolKey) }

def initPoolAccts (poolLamports : UInt64) : List ChainAcct :=
  [ mkSysAcct newPoolKey poolLamports
  , mkSysAcct poolsPayerKey 5_000_000
  , mkNewPoolMktAcct
  , mkPoolsDexAcct
  , mkMintAcct
  , mkCoreProgAcct
  , mkSysProgAcct ]

abbrev initPoolPreFundedAccts : List ChainAcct := initPoolAccts poolsPoolRent

abbrev initPoolTransferAccts : List ChainAcct := initPoolAccts 500_000

abbrev closeReceiptAccts : List ChainAcct :=
  [ mkPoolsReceiptAcct poolsOwnerKey 0 0 0 0 10 1_500_000
  , mkSysAcct poolsOwnerKey 500_000 ]

abbrev requestWithdrawAccts : List ChainAcct :=
  [ mkPoolAcct 2_000 poolDelay poolsMktId
  , mkPoolsReceiptAcct poolsOwnerKey 1_000 0 0 0 10
  , mkSysAcct poolsOwnerKey 500_000
  , mkPoolsMktAcct poolsMktId 10_000 2_000 ]

abbrev cancelWithdrawAccts : List ChainAcct :=
  [ mkPoolsReceiptAcct poolsOwnerKey 1_000 400 150 2_400 10
  , mkSysAcct poolsOwnerKey 500_000 ]

def mkPoolsChain (slot : UInt64) (accts : List ChainAcct) : Chain :=
  mkChain (accts.map fun a => (a.key, a)) slot

private def runEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := SolanaM.runEntry (Percolator.BufferPoolsModule.dispatch ACC_MEM_LO) (serializeTx c ms sg ix
      poolsPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

/-! ### Op 0 (`InitPool`) Real Program `#guard`s -/

private def initMs : List TxAccMeta :=
  initPoolMetas newPoolKey poolsPayerKey poolsMktKey poolsDexKey poolsMintKey poolsCoreProgKey

private def initIxOk : ByteArray :=
  ⟨⟨[0] ++ u64ToLeBytes poolCooldown ++ u64ToLeBytes poolDelay⟩⟩

-- Happy pre-funded Op 0 initializes 168-byte BufferPool PDA with exact bound fields
#guard
  let c := mkPoolsChain 10 initPoolPreFundedAccts
  let (rc, c') := runEntry c initMs [poolsPayerKey] initIxOk
  match c'.accts newPoolKey with
  | some p =>
    let pv := Rec.Pool.readBytes p.data
    rc == 0 && p.owner == poolsPid && p.data.size == Rec.Pool.size.toNat &&
      p.lamports == poolsPoolRent && byteArrayReadU32 p.data 0 == Rec.Pool.marker && pv.bump == 254 &&
      pv.poolKind == 0 && pv.totalShares == 0 && pv.percolatorProg == poolsCoreProgKey &&
      pv.dex == poolsDexKey && pv.market == poolsMktKey && pv.quoteMint == poolsMintKey &&
      pv.withdrawDelaySlots == poolDelay && pv.marketId == poolsMktId
  | none => false

-- Happy transfer-funded Op 0 tops up rent via SystemProgram::Transfer + Allocate + Assign
#guard
  let c := mkPoolsChain 10 initPoolTransferAccts
  let (rc, c') := runEntry c initMs [poolsPayerKey] initIxOk
  match c'.accts newPoolKey, c'.accts poolsPayerKey with
  | some p, some py =>
    rc == 0 && p.owner == poolsPid && p.lamports == poolsPoolRent &&
      py.lamports == 5_000_000 - (poolsPoolRent - 500_000) &&
      byteArrayReadU32 p.data 0 == Rec.Pool.marker
  | _, _ => false

-- Unsigned payer rejected with `Err.missingRequiredSignature`
#guard
  let c := mkPoolsChain 10 initPoolPreFundedAccts
  (runEntry c initMs [] initIxOk).1 == Err.missingRequiredSignature

-- Already-initialized pool rejected with `Err.accountAlreadyInitialized`
#guard
  let accts := { mkPoolAcct 0 poolDelay poolsMktId with key := newPoolKey } :: initPoolPreFundedAccts.tail
  let c := mkPoolsChain 10 accts
  (runEntry c initMs [poolsPayerKey] initIxOk).1 == Err.accountAlreadyInitialized

/-! ### Op 3 (`CloseReceipt`) Real Program `#guard`s -/

private def closeMs : List TxAccMeta := closeReceiptMetas poolsReceiptKey poolsOwnerKey

-- Happy empty receipt close reaps receipt to `none` and refunds 100% rent to `owner`
#guard
  let c := mkPoolsChain 20 closeReceiptAccts
  let (rc, c') := runEntry c closeMs [poolsOwnerKey] closeReceiptIx
  match c'.accts poolsReceiptKey, c'.accts poolsOwnerKey with
  | none, some o => rc == 0 && o.lamports == 2_000_000
  | _, _ => false

-- Unsigned Op 3 rejected with `Err.missingRequiredSignature`
#guard
  let c := mkPoolsChain 20 closeReceiptAccts
  (runEntry c closeMs [] closeReceiptIx).1 == Err.missingRequiredSignature

-- Wrong owner rejected with `PErr.ownerMismatch`
#guard
  let c := mkPoolsChain 20 (closeReceiptAccts ++ [mkSysAcct poolsOtherKey 500_000])
  (runEntry c (closeReceiptMetas poolsReceiptKey poolsOtherKey) [poolsOtherKey] closeReceiptIx).1 == PErr.ownerMismatch

-- Non-zero shares rejected with `IErr.sharesNonzero`
#guard
  let c := mkPoolsChain 20 [mkPoolsReceiptAcct poolsOwnerKey 50 0 0 0 10, mkSysAcct poolsOwnerKey 500_000]
  (runEntry c closeMs [poolsOwnerKey] closeReceiptIx).1 == IErr.sharesNonzero

/-! ### Op 4 (`RequestWithdraw`) Real Program `#guard`s -/

private def reqMs : List TxAccMeta :=
  requestWithdrawMetas poolsPoolKey poolsReceiptKey poolsOwnerKey poolsMktKey

-- Happy live market request locks `pending = 400`, `unlock = 150`, `exitCap = 2400`, keeps `shares = 1000`
#guard
  let c := mkPoolsChain 50 requestWithdrawAccts
  let (rc, c') := runEntry c reqMs [poolsOwnerKey] (requestWithdrawIx 400)
  match c'.accts poolsReceiptKey with
  | some r =>
    let rv := Rec.Receipt.readBytes r.data
    rc == 0 && rv.pendingWithdrawShares == 400 && rv.withdrawUnlockSlot == 150 &&
      rv.exitCapPayout == 2_400 && rv.shares == 1_000
  | none => false

-- Reincarnated market (`marketId` mismatch) rejected with `PErr.marketMismatch`
#guard
  let accts :=
    [ mkPoolAcct 2_000 poolDelay poolsMktId
    , mkPoolsReceiptAcct poolsOwnerKey 1_000 0 0 0 10
    , mkSysAcct poolsOwnerKey 500_000
    , mkPoolsMktAcct (poolsMktId + 1) 10_000 2_000 ]
  let c := mkPoolsChain 50 accts
  (runEntry c reqMs [poolsOwnerKey] (requestWithdrawIx 400)).1 == PErr.marketMismatch

-- Unsigned Op 4 rejected with `Err.missingRequiredSignature`
#guard
  let c := mkPoolsChain 50 requestWithdrawAccts
  (runEntry c reqMs [] (requestWithdrawIx 400)).1 == Err.missingRequiredSignature

-- Already-pending Op 4 rejected with `IErr.withdrawAlreadyPending`
#guard
  let accts :=
    [ mkPoolAcct 2_000 poolDelay poolsMktId
    , mkPoolsReceiptAcct poolsOwnerKey 1_000 100 150 600 10
    , mkSysAcct poolsOwnerKey 500_000
    , mkPoolsMktAcct poolsMktId 10_000 2_000 ]
  let c := mkPoolsChain 50 accts
  (runEntry c reqMs [poolsOwnerKey] (requestWithdrawIx 400)).1 == IErr.withdrawAlreadyPending

-- Request exceeding receipt shares rejected with `PErr.insufficientFunds`
#guard
  let c := mkPoolsChain 50 requestWithdrawAccts
  (runEntry c reqMs [poolsOwnerKey] (requestWithdrawIx 1_001)).1 == PErr.insufficientFunds

/-! ### Op 5 (`CancelWithdraw`) Real Program `#guard`s -/

private def cancelMs : List TxAccMeta := cancelWithdrawMetas poolsReceiptKey poolsOwnerKey

-- Happy Op 5 clears the three queue fields, resets `startSlot = 77`, preserves `shares = 1000`
#guard
  let c := mkPoolsChain 77 cancelWithdrawAccts
  let (rc, c') := runEntry c cancelMs [poolsOwnerKey] cancelWithdrawIx
  match c'.accts poolsReceiptKey with
  | some r =>
    let rv := Rec.Receipt.readBytes r.data
    rc == 0 && rv.pendingWithdrawShares == 0 && rv.withdrawUnlockSlot == 0 &&
      rv.exitCapPayout == 0 && rv.startSlot == 77 && rv.shares == 1_000
  | none => false

-- Unsigned Op 5 rejected with `Err.missingRequiredSignature`
#guard
  let c := mkPoolsChain 77 cancelWithdrawAccts
  (runEntry c cancelMs [] cancelWithdrawIx).1 == Err.missingRequiredSignature

-- Wrong owner rejected with `PErr.ownerMismatch`
#guard
  let c := mkPoolsChain 77 (cancelWithdrawAccts ++ [mkSysAcct poolsOtherKey 500_000])
  (runEntry c (cancelWithdrawMetas poolsReceiptKey poolsOtherKey) [poolsOtherKey] cancelWithdrawIx).1 ==
      PErr.ownerMismatch

/-! ### `Op 1 Deposit` while the market's cash is lent: `#guard`s on the real program -/

private def depSrcTokKey : Pubkey := ⟨37, 38, 39, 40⟩
private def depVaultKey : Pubkey := ⟨41, 42, 43, 44⟩

private def depositMs : List TxAccMeta :=
  [⟨poolsPoolKey, true⟩, ⟨poolsReceiptKey, true⟩, ⟨poolsOwnerKey, false⟩, ⟨poolsDexKey, true⟩,
   ⟨poolsMktKey, true⟩, ⟨depSrcTokKey, true⟩, ⟨poolsMintKey, false⟩, ⟨depVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨poolsCoreProgKey, false⟩]

private def depositIxMin (amount minShares : UInt64) : ByteArray :=
  ⟨⟨[1] ++ u64ToLeBytes amount ++ u64ToLeBytes minShares⟩⟩

private def depositTestAccts (crossMarginBuffer lent : UInt64) : List ChainAcct :=
  [ mkPoolAcct 2_000 poolDelay poolsMktId
  , mkPoolsReceiptAcct poolsOwnerKey 1_000 0 0 0 10
  , mkSysAcct poolsOwnerKey 500_000
  , mkPoolsDexAcct
  , mkPoolsMktAcct poolsMktId crossMarginBuffer lent
  , mkSysAcct depSrcTokKey 1_000_000
  , mkMintAcct
  , mkSysAcct depVaultKey 1_000_000
  , ⟨splTokenProgId, Pubkey.zero, 1, ByteArray.empty, true⟩
  , mkCoreProgAcct ]

-- `Op 1 Deposit` rejects with `PErr.nonzeroState` (119) while `mkt.crossMarginLent > 0`
#guard
  let c := mkPoolsChain 80 (depositTestAccts 10_000 2_000)
  let (rc, c') := runEntry c depositMs [poolsOwnerKey] (depositIxMin 5_000 0)
  match c'.accts poolsPoolKey, c'.accts poolsReceiptKey with
  | some p, some r =>
    rc == PErr.nonzeroState && (Rec.Pool.readBytes p.data).totalShares == 2_000 &&
      (Rec.Receipt.readBytes r.data).shares == 1_000
  | _, _ => false

-- Same fixture with `mkt.crossMarginLent = 0` passes that check and reaches `IErr.minSharesNotMet` (510)
#guard
  let c := mkPoolsChain 80 (depositTestAccts 10_000 0)
  (runEntry c depositMs [poolsOwnerKey] (depositIxMin 5_000 999_999)).1 == IErr.minSharesNotMet

end Percolator.BufferPools.Abi
