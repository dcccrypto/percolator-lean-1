import Percolator.OracleAdapter
import Percolator.OracleAmmMatcher
import Percolator.PercolatorVault
import Percolator.Core.Dispatch
import LeanSVM.Verify.WitnessAuto

/-!
# Repro.VaultEwmaAdapterWithdrawFreeze

Executable witness across REAL compiled `OracleAmmMatcher.dispatch`, `PercolatorVault.dispatch`,
`OracleAdapter.dispatch`, and `Core.dispatch` proving a cross-program liveness freeze:

1. `OracleAmmMatcher.verifyOracleAdapterPda` (`OracleAmmMatcher.lean:586-615`) rejects 2-leg ratio
   adapters (`FLAG_HAS_QUOTE`), because `markPrice != rawFeedP`, **but fails to reject** EWMA
   (`ewmaAlphaBps > 0`) or Hybrid After-Hours (`FLAG_HYBRID_AH`) adapters.
   `PercolatorVault.handleSetVaultMatcher` (`PercolatorVault.lean:1195-1240`) accepts the resulting
   `OracleAmmCtx`.
2. When `OracleAdapter` has `ewmaAlphaBps = 2_000` (20% smoothing) and the live Pyth/Switchboard/
   Chainlink feed moves by +1% (`100_000_000 -> 101_000_000`), `OracleAdapter::Crank` sets
   `mkt.markPrice := 100_200_000 != feedP (101_000_000)`.
3. Whenever `vaultPfl.totalIm != 0` (even a 1-atom open position!), `PercolatorVault.pvDepositPairAligned`
   (`PercolatorVault.lean:831`) requires exact raw equality `mkt.markPrice == feedP` on:
   - Op 2 (`DepositVault`),
   - Op 3 (`WithdrawVault`), and
   - Op 9 (`SettleMaturedWithdrawVault`).
   All three REVERT with `VErr.spotDiverged (509)`!
4. **Control**: With `ewmaAlphaBps = 0` (pass-through), `OracleAdapter::Crank` sets
   `mkt.markPrice := 101_000_000 == feedP`, and `WithdrawVault` succeeds (`rc = 0`).
-/
namespace Repro.VaultEwmaAdapterWithdrawFreeze

open LeanSVM LeanSVM.Verify Percolator
open Percolator.OracleAdapter Percolator.OracleAmmMatcher Percolator.PercolatorVault

abbrev oaPid       : Pubkey := ⟨200, 0, 0, 0⟩
abbrev adpKey      : Pubkey := ⟨201, 0, 0, 0⟩
abbrev percKey     : Pubkey :=
  ⟨0xb55f5e3b772a42c8, 0x5d82d5f182e146ac, 0x25340da87efba508, 0x8841710d49c28c81⟩
abbrev mktKey      : Pubkey := ⟨204, 0, 0, 0⟩
abbrev feedKey     : Pubkey := ⟨205, 0, 0, 0⟩
abbrev feedOwn     : Pubkey := ⟨206, 0, 0, 0⟩
/-- Canonical PDA `["orac", adpKey, 252]` under `oaPid`. -/
abbrev oracPda     : Pubkey :=
  ⟨13027919552151334828, 11101195726660324521, 17934828405678959154, 16513472732663258586⟩
abbrev oracBump    : UInt8 := 252

abbrev ammPid      : Pubkey := ⟨250, 0, 0, 0⟩
abbrev ammCtxKey   : Pubkey := ⟨251, 0, 0, 0⟩

abbrev pvPid       : Pubkey := ⟨300, 0, 0, 0⟩
abbrev pvVaultKey  : Pubkey := ⟨301, 0, 0, 0⟩
/-- Canonical PDA `["pvlt", pvVaultKey, 253]` under `pvPid`. -/
abbrev pvAuthKey   : Pubkey :=
  ⟨0x22189b65da6f7a4b, 0x1a13e4b0d7205545, 0x289925ce2624eba5, 0x516e8aa16323406⟩
abbrev pvAuthBump  : UInt8 := 253

abbrev dexKey      : Pubkey := ⟨0x0823a4f28e304056, 0x1bf61654845aaecf, 0x429f5d344de7e108, 0xc1cccc89e4875975⟩
abbrev dexVaultKey : Pubkey := ⟨0x183fed3ae2bf6450, 0x641fb5f7dbfe1023, 0x09593df0d4f04807, 0x5b4ab1d17608477e⟩
abbrev dexVaultBump : UInt8 := 255
abbrev mintKey     : Pubkey := ⟨305, 0, 0, 0⟩
abbrev pvPflKey    : Pubkey := ⟨306, 0, 0, 0⟩
abbrev pvRecKey    : Pubkey := ⟨307, 0, 0, 0⟩
abbrev lpOwnerKey  : Pubkey := ⟨308, 0, 0, 0⟩
abbrev lpDestTok   : Pubkey := ⟨309, 0, 0, 0⟩
abbrev feeTokKey   : Pubkey := ⟨310, 0, 0, 0⟩
abbrev payerKey    : Pubkey := ⟨311, 0, 0, 0⟩
abbrev rewRecKey   : Pubkey := ⟨312, 0, 0, 0⟩

private def writeSlice (arr : Array UInt8) (off : Nat) (bs : List UInt8) : Array UInt8 :=
  match bs with
  | [] => arr
  | b :: rest => writeSlice (if off < arr.size then arr.set! off b else arr) (off + 1) rest

private def mkBytes (sz : Nat) (fs : List (Nat × List UInt8)) : ByteArray :=
  ⟨fs.foldl (fun acc (off, bs) => writeSlice acc off bs) (Array.replicate sz 0)⟩

private def readMemBytes (mem : UInt64 → UInt8) (ptr : UInt64) (len : Nat) : ByteArray :=
  ⟨Array.ofFn (n := len) fun i => mem (ptr + UInt64.ofNat i.val)⟩

private def readU64Le (ba : ByteArray) (off : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc i => acc ||| ((ba.get! (off + i)).toUInt64 <<< UInt64.ofNat (i * 8))) 0

private def u16Le (v : UInt16) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8]

def allKeys : List Pubkey :=
  [adpKey, percKey, mktKey, feedKey, oracPda, ammPid, ammCtxKey, pvVaultKey, pvAuthKey,
   dexKey, dexVaultKey, mintKey, pvPflKey, pvRecKey, lpOwnerKey, lpDestTok, feeTokKey,
   payerKey, splTokenProgId]

def forceChain (c : Chain) : Chain :=
  { WitnessAuto.mkChain c.slot (allKeys.filterMap fun k => c.accts k) with
    unixTimestamp := c.unixTimestamp }

/-- Real linked CPI handler forwarding `percKey` to REAL `Core.dispatch` and SPL Token to `defaultCpiHandler`. -/
def realCoreSplCpi (slot ts : UInt64) : VerifyCpiHandler := fun mem inv =>
  let calleeId := memReadPubkey mem inv.progKeyPtr
  if calleeId == percKey then
    let metas := List.range inv.metasLen.toNat |>.map fun i =>
      let mp := inv.metasPtr + UInt64.ofNat (i * 16)
      let kp := memReadU64 mem mp
      let w  := mem (mp + 8) != 0
      let sg := mem (mp + 9) != 0
      (memReadPubkey mem kp, w, sg)
    let txMetas : List TxAccMeta := metas.map fun (k, w, _) => ⟨k, w⟩
    let signers : List Pubkey := metas.filterMap fun (k, _, sg) => if sg then some k else none
    let accts : List ChainAcct := inv.infos.map fun info =>
      ⟨memReadPubkey mem info.keyPtr, memReadPubkey mem info.ownerPtr,
       memReadU64 mem info.lamportsPtr, readMemBytes mem info.dataPtr info.dataLen.toNat, false⟩
    let ixData := readMemBytes mem inv.dataPtr inv.dataLen.toNat
    let c0 : Chain := { WitnessAuto.mkChain slot accts with unixTimestamp := ts }
    let sCore := serializeTxWithCpi c0 txMetas signers ixData percKey defaultCpiHandler
    match Percolator.Core.dispatch ACC_MEM_LO sCore with
    | .err e _ => (e, mem)
    | .ok () sPost =>
      let cPost := commitTx c0 txMetas signers sPost
      let diffs := inv.infos.filterMap fun info =>
        let k := memReadPubkey mem info.keyPtr
        match cPost.accts k with
        | some a => some (info, a.lamports, a.data)
        | none => none
      let mem' : UInt64 → UInt8 := fun addr =>
        match diffs.find? fun (info, _, data) =>
          (addr >= info.lamportsPtr && addr < info.lamportsPtr + 8) ||
          (addr >= info.dataPtr && addr < info.dataPtr + UInt64.ofNat data.size) with
        | some (info, lam, data) =>
          if addr >= info.lamportsPtr && addr < info.lamportsPtr + 8 then
            ((lam >>> UInt64.ofNat ((addr - info.lamportsPtr).toNat * 8)) &&& 0xFF).toUInt8
          else data.get! (addr - info.dataPtr).toNat
        | none => mem addr
      (0, mem')
  else defaultCpiHandler mem inv

def runOa (c : Chain) (ms : List TxAccMeta) (ix : ByteArray) : UInt64 × Chain :=
  let s0 := { serializeTxWithCpi c ms [] ix oaPid (realCoreSplCpi c.slot c.unixTimestamp) with
              linkedCalleeProgs := [pubkeyToBytes percKey] }
  match Percolator.OracleAdapter.dispatch ACC_MEM_LO s0 with
  | .ok () sPost => (0, forceChain (commitTx c ms [] sPost))
  | .err e _ => (e, c)

def runAmm (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : UInt64 × Chain :=
  match Percolator.OracleAmmMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ix ammPid) with
  | .ok () sPost => (0, forceChain (commitTx c ms sg sPost))
  | .err e _ => (e, c)

def runVault (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : UInt64 × Chain :=
  let s0 := { serializeTxWithCpi c ms sg ix pvPid (realCoreSplCpi c.slot c.unixTimestamp) with
              linkedCalleeProgs := [pubkeyToBytes percKey] }
  match Percolator.PercolatorVault.dispatch ACC_MEM_LO s0 with
  | .ok () sPost => (0, forceChain (commitTx c ms sg sPost))
  | .err e _ => (e, c)

def runCore (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : UInt64 × Chain :=
  match Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix percKey defaultCpiHandler) with
  | .ok () sPost => (0, forceChain (commitTx c ms sg sPost))
  | .err e _ => (e, c)

/-- Pyth V2 feed account (`VerificationLevel::Full = 1`, `expo = -6`, `price = feedP`, `conf = 0`,
    `publishTime = ts`, `postedSlot = slot`). Non-custom so `SetVaultMatcher` accepts it! -/
def mkPythV2Feed (feedP ts slot : UInt64) : ChainAcct :=
  let neg6 : UInt32 := (0 : UInt32) - 6
  ⟨feedKey, feedOwn, 1, mkBytes PythOff.minSize.toNat
    [ (0, u64ToLeBytes DISC_PYTH_V2)
    , (PythOff.verLevel.toNat, [1])
    , (PythOff.price.toNat, u64ToLeBytes feedP)
    , (PythOff.conf.toNat, u64ToLeBytes 0)
    , (PythOff.expo.toNat, u32ToLeBytes neg6)
    , (PythOff.publishTime.toNat, u64ToLeBytes ts)
    , (PythOff.postedSlot.toNat, u64ToLeBytes slot) ], false⟩

def mkAdapterAcct (alphaBps ewmaP : UInt64) : ChainAcct :=
  ⟨adpKey, oaPid, 1, mkBytes AdpOff.size.toNat
    [ (AdpOff.magic.toNat, u32ToLeBytes MAGIC_ADAPTER)
    , (AdpOff.pdaBump.toNat, [oracBump])
    , (AdpOff.feedType.toNat, [FEED_PYTH_V2])
    , (AdpOff.flags.toNat, [0]) -- single-leg, NOT FLAG_HAS_QUOTE
    , (AdpOff.percProg.toNat, pubkeyToBytes percKey)
    , (AdpOff.market.toNat, pubkeyToBytes mktKey)
    , (AdpOff.feedAccount.toNat, pubkeyToBytes feedKey)
    , (AdpOff.maxFeedAge.toNat, u64ToLeBytes 100)
    , (AdpOff.maxConfBps.toNat, u64ToLeBytes 500)
    , (AdpOff.feedOwner.toNat, pubkeyToBytes feedOwn)
    , (AdpOff.ewmaAlphaBps.toNat, u64ToLeBytes alphaBps)
    , (AdpOff.ewmaPrice.toNat, u64ToLeBytes ewmaP) ], false⟩

def mkDexAcct : ChainAcct :=
  ⟨dexKey, percKey, 1, mkBytes DexOff.size.toNat
    [ (DexOff.magic.toNat, u32ToLeBytes MAGIC_DEX)
    , (DexOff.vaultBump.toNat, [dexVaultBump, 6, 0])
    , (DexOff.quoteMint.toNat, pubkeyToBytes mintKey)
    , (DexOff.vaultPda.toNat, pubkeyToBytes dexVaultKey)
    , (DexOff.nextMarketId.toNat, u64ToLeBytes 2)
    , (DexOff.vaultBalance.toNat, u64ToLeBytes 10_000_000)
    , (DexOff.totalCapital.toNat, u64ToLeBytes 10_000_000) ], false⟩

def mkMktAcct (markP lastSlot : UInt64) : ChainAcct :=
  ⟨mktKey, percKey, 1, mkBytes MktOff.size.toNat
    [ (MktOff.magic.toNat, u32ToLeBytes MAGIC_MARKET)
    , (MktOff.status.toNat, [STATUS_ACTIVE])
    , (MktOff.marketId.toNat, u64ToLeBytes 1)
    , (MktOff.dex.toNat, pubkeyToBytes dexKey)
    , (MktOff.oracleAuth.toNat, pubkeyToBytes oracPda)
    , (MktOff.markPrice.toNat, u64ToLeBytes markP)
    , (MktOff.lastOracleSlot.toNat, u64ToLeBytes lastSlot)
    , (MktOff.maxStaleness.toNat, u64ToLeBytes 100)
    , (MktOff.imBps.toNat, u64ToLeBytes 1000)
    , (MktOff.mmBps.toNat, u64ToLeBytes 500)
    , (MktOff.liqFeeBps.toNat, u64ToLeBytes 100)
    , (MktOff.tradeFeeBps.toNat, u64ToLeBytes 10)
    , (MktOff.maxMoveBps.toNat, u64ToLeBytes 200)
    , (MktOff.maxOi.toNat, u64ToLeBytes 1_000_000_000_000)
    , (MktOff.oiLong.toNat, u64ToLeBytes 1_000)
    , (MktOff.oiShort.toNat, u64ToLeBytes 1_000)
    , (MktOff.rawBasisLong.toNat, u64ToLeBytes 1_000)
    , (MktOff.rawBasisShort.toNat, u64ToLeBytes 1_000)
    , (MktOff.adlLong.toNat, u64ToLeBytes ADL_ONE)
    , (MktOff.adlShort.toNat, u64ToLeBytes ADL_ONE)
    , (MktOff.kLong.toNat, u64ToLeBytes Percolator.K_ZERO)
    , (MktOff.kShort.toNat, u64ToLeBytes Percolator.K_ZERO)
    , (MktOff.activeLegs.toNat, u64ToLeBytes 2)
    , (MktOff.minMm.toNat, u64ToLeBytes 1_000)
    , (MktOff.rewardRecipient.toNat, pubkeyToBytes rewRecKey) ], false⟩

/-- Open vault portfolio with a tiny 1_000-unit Short leg (`totalIm = 1_000 << equity/10 = 1_000_000`),
    initially unbound (`matcherCtx = 0`) so we prove `InitOracleAmm` + `SetVaultMatcher` both succeed! -/
def mkVaultPflAcct : ChainAcct :=
  let leg0 := PflOff.headerSize.toNat
  ⟨pvPflKey, percKey, 1, mkBytes PflOff.size.toNat
    [ (PflOff.magic.toNat, u32ToLeBytes MAGIC_PORTFOLIO)
    , (PflOff.totalLockedMm.toNat, u64ToLeBytes 1_000)
    , (PflOff.dex.toNat, pubkeyToBytes dexKey)
    , (PflOff.owner.toNat, pubkeyToBytes pvAuthKey)
    , (PflOff.capital.toNat, u64ToLeBytes 9_999_000)
    , (PflOff.totalMm.toNat, u64ToLeBytes 1_000)
    , (PflOff.totalIm.toNat, u64ToLeBytes 1_000)
    , (leg0 + LegOff.active.toNat, [1, SIDE_SHORT, 0, 1])
    , (leg0 + LegOff.marketId.toNat, u64ToLeBytes 1)
    , (leg0 + LegOff.market.toNat, pubkeyToBytes mktKey)
    , (leg0 + LegOff.rawBasis.toNat, u64ToLeBytes 1_000)
    , (leg0 + LegOff.entryK.toNat, u64ToLeBytes Percolator.K_ZERO)
    , (leg0 + LegOff.cachedMm.toNat, u64ToLeBytes 1_000)
    , (leg0 + LegOff.cachedIm.toNat, u64ToLeBytes 1_000)
    , (leg0 + LegOff.lastRefreshSlot.toNat, u64ToLeBytes 10)
    , (leg0 + LegOff.lockedMm.toNat, u64ToLeBytes 1_000) ], false⟩

def mkVaultAcct : ChainAcct :=
  ⟨pvVaultKey, pvPid, 1, mkBytes PvOff.size.toNat
    [ (PvOff.magic.toNat, u32ToLeBytes MAGIC_PVAULT)
    , (PvOff.pdaBump.toNat, [pvAuthBump, 1])
    , (PvOff.percProg.toNat, pubkeyToBytes percKey)
    , (PvOff.dex.toNat, pubkeyToBytes dexKey)
    , (PvOff.vaultPortfolio.toNat, pubkeyToBytes pvPflKey)
    , (PvOff.vaultFeeTok.toNat, pubkeyToBytes feeTokKey)
    , (PvOff.totalShares.toNat, u64ToLeBytes 10_000_000)
    , (PvOff.minDeposit.toNat, u64ToLeBytes MIN_FIRST_PV_DEPOSIT)
    , (PvOff.allowedMatcherProg.toNat, pubkeyToBytes ammPid)
    , (PvOff.allowedMarkets.toNat, u64ToLeBytes 1) ], false⟩

def mkRecAcct : ChainAcct :=
  ⟨pvRecKey, pvPid, 1_500_000, mkBytes PvRecOff.size.toNat
    [ (PvRecOff.magic.toNat, u32ToLeBytes MAGIC_PVREC)
    , (PvRecOff.vault.toNat, pubkeyToBytes pvVaultKey)
    , (PvRecOff.owner.toNat, pubkeyToBytes lpOwnerKey)
    , (PvRecOff.shares.toNat, u64ToLeBytes 5_000_000)
    , (PvRecOff.lastDepositSlot.toNat, u64ToLeBytes 1)
    , (PvRecOff.startSlot.toNat, u64ToLeBytes 1)
    , (PvRecOff.minShares.toNat, u64ToLeBytes 5_000_000) ], false⟩

def mkTok (k own : Pubkey) (amt : UInt64) : ChainAcct :=
  ⟨k, splTokenProgId, 1, mkBytes 165
    [ (0, pubkeyToBytes mintKey), (32, pubkeyToBytes own), (64, u64ToLeBytes amt), (108, [1]) ], false⟩

def mkMint : ChainAcct :=
  ⟨mintKey, splTokenProgId, 1, mkBytes 82 [(44, [6, 1])], false⟩

def initAmmIx : ByteArray :=
  mkBytes (64 + 80)
    [ (0, [0, 0, 1])                       -- op=0, paused=0, nMkts=1
    , (4, u64ToLeBytes 20)                 -- baseSpreadBps
    , (12, u64ToLeBytes 10)                -- reduceSpreadBps
    , (20, u64ToLeBytes 20)                -- maxSkewBps
    , (28, u64ToLeBytes 10)                -- impactBps
    , (36, u64ToLeBytes 10_000)            -- confMultBps
    , (44, u64ToLeBytes 10_000)            -- maxUtilBps
    , (64, [FEED_PYTH_V2, 0, 0])           -- slot 0: PythV2, flags=0, corrGroup=0
    , (64 + 8, u64ToLeBytes 1)             -- marketId = 1
    , (64 + 16, u64ToLeBytes 1_000_000)    -- maxInvQty
    , (64 + 24, u64ToLeBytes 1_000_000)    -- maxFillQty
    , (64 + 32, u64ToLeBytes 100)          -- maxFeedAge
    , (64 + 40, u64ToLeBytes 500) ]        -- maxConfBps

def initAmmMetas : List TxAccMeta :=
  [⟨ammCtxKey, true⟩, ⟨pvPflKey, false⟩, ⟨percKey, false⟩,
   ⟨feedKey, false⟩, ⟨mktKey, false⟩, ⟨adpKey, false⟩]

def setMatcherMetas : List TxAccMeta :=
  [⟨pvVaultKey, true⟩, ⟨payerKey, false⟩, ⟨pvPflKey, true⟩,
   ⟨pvAuthKey, false⟩, ⟨percKey, false⟩, ⟨ammCtxKey, false⟩]

def oaCrankMetas : List TxAccMeta :=
  [⟨adpKey, true⟩, ⟨mktKey, true⟩, ⟨feedKey, false⟩, ⟨oracPda, false⟩, ⟨percKey, false⟩]

def refreshMetas : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pvPflKey, true⟩]

def withdrawMetas : List TxAccMeta :=
  [⟨pvVaultKey, true⟩, ⟨pvRecKey, true⟩, ⟨lpOwnerKey, true⟩, ⟨lpDestTok, true⟩,
   ⟨dexKey, true⟩, ⟨pvPflKey, true⟩, ⟨pvAuthKey, false⟩, ⟨mintKey, false⟩,
   ⟨dexVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨percKey, false⟩,
   ⟨mktKey, false⟩, ⟨ammCtxKey, false⟩, ⟨feedKey, false⟩]

def mkScenarioChain (alphaBps : UInt64) : Chain :=
  { WitnessAuto.mkChain 10
      [ mkAdapterAcct alphaBps 100_000_000
      , mkDexAcct
      , mkMktAcct 100_000_000 5
      , mkPythV2Feed 101_000_000 1_000 10  -- live Pyth moved +1%: 100 -> 101
      , mkVaultPflAcct
      , mkVaultAcct
      , mkRecAcct
      , ⟨ammCtxKey, ammPid, 1, ByteArray.mk (Array.replicate AmmOff.size.toNat 0), false⟩
      , mkTok dexVaultKey dexVaultKey 10_000_000
      , mkTok lpDestTok lpOwnerKey 0
      , mkMint
      , ⟨oracPda, Pubkey.zero, 0, ByteArray.empty, false⟩
      , ⟨pvAuthKey, Pubkey.zero, 0, ByteArray.empty, false⟩
      , ⟨percKey, Pubkey.zero, 1, ByteArray.empty, true⟩
      , ⟨ammPid, Pubkey.zero, 1, ByteArray.empty, true⟩
      , ⟨lpOwnerKey, Pubkey.zero, 1_000_000, ByteArray.empty, false⟩
      , ⟨payerKey, Pubkey.zero, 1_000_000, ByteArray.empty, false⟩
      , ⟨splTokenProgId, Pubkey.zero, 1, ByteArray.empty, true⟩ ]
    with unixTimestamp := 1_000 }

/-- Execute full 4-step lifecycle:
    1. `OracleAmmMatcher::InitOracleAmm` (Op 0)
    2. `PercolatorVault::SetVaultMatcher` (Op 1)
    3. `OracleAdapter::Crank` (Op 1, real CPI into `Core::UpdateOracle`)
    4. `Core::RefreshLeg` (Op 10)
    5. `PercolatorVault::WithdrawVault` (Op 3, burn `1_000_000` shares). -/
def runLifecycle (alphaBps : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Option UInt64 :=
  let c0 := mkScenarioChain alphaBps
  let (rInit, c1) := runAmm c0 initAmmMetas [ammCtxKey] initAmmIx
  let (rBind, c2) := runVault c1 setMatcherMetas [pvVaultKey] ⟨#[1]⟩
  let (rCrank, c3) := runOa c2 oaCrankMetas ⟨#[1]⟩
  let (rRef, c4) := runCore c3 refreshMetas [] ⟨#[IxOp.refreshLeg]⟩
  let wIx : ByteArray := ⟨#[3] ++ (u64ToLeBytes 1_000_000).toArray⟩
  let (rWdr, _) := runVault c4 withdrawMetas [lpOwnerKey] wIx
  let markAfter := (c3.accts mktKey).map fun a => readU64Le a.data MktOff.markPrice.toNat
  (rInit, rBind, rCrank, rRef, rWdr, markAfter)

#eval s!"Control(alpha=0): {runLifecycle 0}"
#eval s!"Bug(alpha=2000):  {runLifecycle 2_000}"

#guard runLifecycle 0 == (0, 0, 0, 0, 0, some 101_000_000)
#guard runLifecycle 2_000 == (0, 0, 0, 0, VErr.spotDiverged, some 100_200_000)

/-! ### Does the integer EWMA ever reach `markPrice == feedP`? (static feed: yes, after many cranks; moving feed: no) -/

/-- Replace the Pyth feed account and advance the clock to `(slot, ts)`. -/
def setFeed (c : Chain) (feedP ts slot : UInt64) : Chain :=
  let accts := (allKeys.filterMap fun k => if k == feedKey then none else c.accts k) ++ [mkPythV2Feed feedP ts slot]
  { WitnessAuto.mkChain slot accts with unixTimestamp := ts }

def markOf (c : Chain) : UInt64 :=
  match c.accts mktKey with
  | some a => readU64Le a.data MktOff.markPrice.toNat
  | none => 0

/-- One slot: the feed publishes `feedP`, anyone cranks the adapter. Returns the chain. -/
def crankAt (c : Chain) (feedP slot : UInt64) : Chain :=
  let (_, c') := runOa (setFeed c feedP 1_000 slot) oaCrankMetas ⟨#[1]⟩
  c'

/-- Crank once per slot from slot 11 with the feed held at `feedFn slot`; stop when `mark == feed`
    (or after `fuel` slots). Returns `(slotsCranked, chain, feedAtStop)`. -/
def crankUntilEq (feedFn : UInt64 → UInt64) (alpha : UInt64) : Nat → UInt64 → Chain → (Nat × UInt64 × Chain)
  | 0, slot, c => (0, slot, c)
  | fuel + 1, slot, c =>
    let c' := crankAt c (feedFn slot) slot
    if markOf c' == feedFn slot then (1, slot, c')
    else
      let (n, sl, c'') := crankUntilEq feedFn alpha fuel (slot + 1) c'
      (n + 1, sl, c'')

/-- After the cranks, bundle RefreshLeg + WithdrawVault in the SAME slot as the last crank. -/
def withdrawAt (c : Chain) : UInt64 :=
  let (_, c4) := runCore c refreshMetas [] ⟨#[IxOp.refreshLeg]⟩
  let wIx : ByteArray := ⟨#[3] ++ (u64ToLeBytes 1_000_000).toArray⟩
  (runVault c4 withdrawMetas [lpOwnerKey] wIx).1

/-- Start from the same fixture as `runLifecycle` (steps 1-2 already done in the scenario state). -/
def startChain (alphaBps : UInt64) : Chain :=
  let c0 := mkScenarioChain alphaBps
  let (_, c1) := runAmm c0 initAmmMetas [ammCtxKey] initAmmIx
  let (_, c2) := runVault c1 setMatcherMetas [pvVaultKey] ⟨#[1]⟩
  c2

/-- Feed frozen at 101_000_000 (slot 11..): cranks until equal, then the withdraw. -/
def staticFeedRun (alpha : UInt64) : Nat × UInt64 × Chain := crankUntilEq (fun _ => 101_000_000) alpha 400 11 (startChain alpha)
/-- Feed moves +1 atom per slot (101_000_000 + slot): equality never reached within `fuel`. -/
def movingFeedRun (alpha : UInt64) (fuel : Nat) : Nat × UInt64 × Chain :=
  crankUntilEq (fun s => 101_000_000 + s) alpha fuel 11 (startChain alpha)

#eval s!"static feed, alpha=2000: cranks until mark==feed = {(staticFeedRun 2_000).1}"
#eval s!"static feed, alpha=2000: withdraw rc at that slot = {withdrawAt (staticFeedRun 2_000).2.2}"
#eval s!"moving feed (+1 atom/slot), alpha=2000, 80 cranks: mark==feed reached after {(movingFeedRun 2_000 80).1} cranks (80 = never)"
#eval s!"moving feed, alpha=2000: withdraw rc after 80 cranks = {withdrawAt (movingFeedRun 2_000 80).2.2}"

end Repro.VaultEwmaAdapterWithdrawFreeze
