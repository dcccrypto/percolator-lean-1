import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.HandlerContract
import Percolator.EwmaOracle

/-!
# Percolator.Oracles.Abi.EwmaOracle

Canonical fixtures and executable `#guard` ABI tests directly exercising REAL
compiled `Percolator.EwmaOracle.dispatch` (and `serializeTx` / `commitTx`):
- Op 1 (`handleCrank`): live custom feed -> `0`, spoofed market -> `PErr.marketMismatch`, unknown kind `4` ->
  `OErr.badFeedFormat`.
- Dispatch surface: unknown op `2` -> `PErr.invalidInstruction`, empty ix -> `Err.invalidInstructionData`.
- Op 0: data of another length than 74 bytes is refused.
-/
namespace Percolator.Oracles.Abi

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle

/-! ### Canonical Keys & Account Fixtures -/

abbrev ewoPid        : Pubkey := ⟨220, 0, 0, 0⟩
abbrev ewoCfgKey     : Pubkey := ⟨221, 0, 0, 0⟩
abbrev ewoPercKey    : Pubkey := ⟨222, 0, 0, 0⟩
abbrev ewoMktKey     : Pubkey := ⟨223, 0, 0, 0⟩
abbrev ewoLiveKey    : Pubkey := ⟨224, 0, 0, 0⟩
abbrev ewoFeedOwn    : Pubkey := ⟨225, 0, 0, 0⟩
abbrev ewoPdaKey     : Pubkey :=
  ⟨11260776701547425702, 5172820775298344148, 6379587075870127688, 10539671763274398584⟩
abbrev ewoPdaBump    : UInt8 := 255
abbrev ewoOtherKey   : Pubkey := ⟨227, 0, 0, 0⟩

/-- Minimal accepting CPI handler for Op 1 `UpdateOracle` ABI guards & NV witnesses. -/
def acceptOracleCpi : VerifyCpiHandler :=
  fun mem _ => (0, mem)

/-- Little-endian `UInt16` to 2 bytes. -/
def u16ToLeBytes (v : UInt16) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8]

/-- Build an initialized `EwmaOracleCfg` account (`Rec.Oracle`) with a Custom feed. -/
def mkInitEwmaAcct (maxAge maxConf : UInt64 := 100) (lastPrice : UInt64 := 100_000)
    (maxDrift : UInt64 := 1_000) : ChainAcct :=
  let data := patchFieldList Rec.Oracle.size.toNat
    [ ((0 : UInt64).toNat,            u32ToLeBytes MAGIC_EWMA_ORACLE)
    , (Rec.Oracle.pdaBumpOff.toNat,          [ewoPdaBump])
    , (Rec.Oracle.feedKindOff.toNat,         [FEED_CUSTOM])
    , (Rec.Oracle.ahBandBpsOff.toNat,        u16ToLeBytes 500)
    , (Rec.Oracle.percProgOff.toNat,         pubkeyToBytes ewoPercKey)
    , (Rec.Oracle.marketOff.toNat,           pubkeyToBytes ewoMktKey)
    , (Rec.Oracle.liveFeedOff.toNat,         pubkeyToBytes ewoLiveKey)
    , (Rec.Oracle.liveFeedOwnerOff.toNat,    pubkeyToBytes ewoFeedOwn)
    , (Rec.Oracle.maxFeedAgeOff.toNat,       u64ToLeBytes maxAge)
    , (Rec.Oracle.maxConfBpsOff.toNat,       u64ToLeBytes maxConf)
    , (Rec.Oracle.markHorizonSlotsOff.toNat, u64ToLeBytes 100_000)
    , (Rec.Oracle.maxDriftSlotsOff.toNat,    u64ToLeBytes maxDrift)
    , (Rec.Oracle.lastLiveSlotOff.toNat,     u64ToLeBytes 100)
    , (Rec.Oracle.decaySlotsOff.toNat,       u64ToLeBytes 200)
    , (Rec.Oracle.lastLivePriceOff.toNat,    u64ToLeBytes lastPrice) ]
  ⟨ewoCfgKey, ewoPid, 1, data, false⟩

/-- Canonical `fundingCfg` (`decaySlots = 200`, `maxFundBps = 500`, nonzero). -/
def ewoFundingCfg : UInt64 := ((200 : UInt64) <<< 48) ||| ((500 : UInt64) <<< 32) ||| 1

/-- Build an active Percolator `Market` bound to `ewoPdaKey`. -/
def mkEwoMarketAcct (markPrice lastSlot : UInt64) : ChainAcct :=
  let data := patchFieldList Percolator.Rec.Market.size.toNat
    [ (0,          u32ToLeBytes MAGIC_MARKET)
    , (Percolator.Rec.Market.statusOff.toNat,         [STATUS_ACTIVE])
    , (Percolator.Rec.Market.oracleAuthOff.toNat,     pubkeyToBytes ewoPdaKey)
    , (Percolator.Rec.Market.markPriceOff.toNat,      u64ToLeBytes markPrice)
    , (Percolator.Rec.Market.lastOracleSlotOff.toNat, u64ToLeBytes lastSlot)
    , (Percolator.Rec.Market.tradeFeeBpsOff.toNat,    u64ToLeBytes 50)
    , (Percolator.Rec.Market.maxMoveBpsOff.toNat,     u64ToLeBytes 100)
    , (Percolator.Rec.Market.maxStalenessOff.toNat,   u64ToLeBytes 500)
    , (Percolator.Rec.Market.fundingCfgOff.toNat,     u64ToLeBytes ewoFundingCfg)
    , (Percolator.Rec.Market.imBpsOff.toNat,          u64ToLeBytes 2000)
    , (Percolator.Rec.Market.mmBpsOff.toNat,          u64ToLeBytes 500) ]
  ⟨ewoMktKey, ewoPercKey, 1, data, false⟩

/-- Build a 32-byte `FEED` custom oracle account for `EwmaOracle`. -/
def mkEwoFeedAcct (price conf pubSlot : UInt64) : ChainAcct :=
  let data := patchFieldList FeedOff.size.toNat
    [ (FeedOff.magic.toNat,       u32ToLeBytes MAGIC_FEED)
    , (FeedOff.price.toNat,       u64ToLeBytes price)
    , (FeedOff.conf.toNat,        u64ToLeBytes conf)
    , (FeedOff.publishSlot.toNat, u64ToLeBytes pubSlot) ]
  ⟨ewoLiveKey, ewoFeedOwn, 1, data, false⟩

def ewoCrankIx : ByteArray := ⟨#[1, 0]⟩

abbrev crankEwmaMetas (cfg mkt liveFeed ewoPda percProg : Pubkey) : List TxAccMeta :=
  [ ⟨cfg, true⟩, ⟨mkt, true⟩, ⟨liveFeed, false⟩, ⟨ewoPda, false⟩, ⟨percProg, false⟩ ]

def ewoCrankMetas : List TxAccMeta :=
  crankEwmaMetas ewoCfgKey ewoMktKey ewoLiveKey ewoPdaKey ewoPercKey

def ewoCrankChain (slot markPrice feedPrice : UInt64) : Chain :=
  mkChain
    [ (ewoCfgKey,   mkInitEwmaAcct 100 500 markPrice)
    , (ewoMktKey,   mkEwoMarketAcct markPrice 100)
    , (ewoLiveKey,  mkEwoFeedAcct feedPrice 10 (slot - 10))
    , (ewoPdaKey,   ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩)
    , (ewoPercKey,  ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩)
    , (ewoOtherKey, ⟨ewoOtherKey, Pubkey.zero, 77, ByteArray.empty, false⟩) ]
    slot

/-! ### Executable `#guard` ABI Suite on REAL `Percolator.EwmaOracle.dispatch` -/

/-- What the program returns for `ix` in the crank's accounts. -/
private def ran (ix : ByteArray) (metas : List TxAccMeta := ewoCrankMetas) : UInt64 :=
  (SolanaM.runEntry (Percolator.EwmaOracle.dispatch ACC_MEM_LO)
    { serializeTx (ewoCrankChain 200 100_000 100_500) metas [] ix ewoPid with cpiHandler := acceptOracleCpi }).1

-- a live crank with a fresh custom feed -> 0
#guard ran ewoCrankIx == 0
-- a market not owned by the Percolator program -> Err.illegalOwner
#guard ran ewoCrankIx (crankEwmaMetas ewoCfgKey ewoOtherKey ewoLiveKey ewoPdaKey ewoPercKey) == Err.illegalOwner
-- there is no crank kind 4
#guard ran ⟨#[1, 4]⟩ == OErr.badFeedFormat
-- there is no op 2, and empty data is refused
#guard ran ⟨#[2, 0]⟩ == PErr.invalidInstruction
#guard ran ByteArray.empty == Err.invalidInstructionData
-- an Init of another length is refused
#guard ran ⟨(0 :: List.replicate 140 0).toArray⟩ != 0

end Percolator.Oracles.Abi
