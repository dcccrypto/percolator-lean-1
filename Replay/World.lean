import Replay.Base

namespace Replay

open LeanSVM LeanSVM.Verify Percolator Replay.Base

/-! ### Attack & Fuzz World: 12 Attacker Portfolios + 2 Own-Oracle Markets + 2 Honest Markets + 2 Vaults on 1 Dex -/

def numAtkPfls    : Nat := 12  -- actor indices 0..11 (all owned by atkOwner, single wallet atkTok)
def numHonest     : Nat := 3   -- actor indices 12..14 (H0, H1, H2)
def liqActorIdx   : Nat := 15  -- actor index 15 (Honest Liquidator)
def vault0ActIdx  : Nat := 16  -- actor index 16 (Vault 0 portfolio)
def vault1ActIdx  : Nat := 17  -- actor index 17 (Vault 1 portfolio)
def numActors     : Nat := 18
def numMarkets    : Nat := 4   -- 0=Y0 (honest), 1=Y1 (honest), 2=X0 (atk oracle), 3=X1 (atk oracle)
def numVaultRecs  : Nat := 6   -- per vault: 0=H0, 1=H1, 2=H2, 3=AtkR0, 4=AtkR1, 5=AtkR2

def kDex       : Pubkey := ⟨0x51B00001, 1, 0, 0⟩
def kAdmin     : Pubkey := ⟨0x51B00002, 1, 0, 0⟩
def kQuoteMint : Pubkey := ⟨0x51B00003, 1, 0, 0⟩
def kRewRecip  : Pubkey := ⟨0x51B00004, 1, 0, 0⟩
def kAtkOwner  : Pubkey := ⟨0x51B00005, 1, 0, 0⟩
def kAtkTok    : Pubkey := ⟨0x51B00006, 1, 0, 0⟩
def kLiqOwner  : Pubkey := ⟨0x51B00007, 1, 0, 0⟩
def kLiqTok    : Pubkey := ⟨0x51B00008, 1, 0, 0⟩
def kRewTok    : Pubkey := ⟨0x51B00009, 1, 0, 0⟩

def kHonOwner (h : Nat) : Pubkey := ⟨0x51B10000 + UInt64.ofNat h, 1, 0, 0⟩
def kHonTok   (h : Nat) : Pubkey := ⟨0x51B10100 + UInt64.ofNat h, 1, 0, 0⟩
def kMkt      (m : Nat) : Pubkey := ⟨0x51B20000 + UInt64.ofNat m, 1, 0, 0⟩
def kAdp      (m : Nat) : Pubkey := ⟨0x51B20100 + UInt64.ofNat m, 1, 0, 0⟩
def kFeed     (m : Nat) : Pubkey := ⟨0x51B20200 + UInt64.ofNat m, 1, 0, 0⟩
def kFeedId   (m : Nat) : Pubkey := ⟨0x51B20300 + UInt64.ofNat m, 2, 3, 4⟩

def kPfl (a : Nat) : Pubkey := ⟨0x51B30000 + UInt64.ofNat a, 1, 0, 0⟩
def kVault (v : Nat) : Pubkey := ⟨0x51B40000 + UInt64.ofNat v, 1, 0, 0⟩
def kVaultFeeTok (v : Nat) : Pubkey := ⟨0x51B40100 + UInt64.ofNat v, 1, 0, 0⟩
def kAmmCtx (v : Nat) : Pubkey := ⟨0x51B40200 + UInt64.ofNat v, 1, 0, 0⟩
def kVaultRec (v r : Nat) : Pubkey := ⟨0x51B41000 + UInt64.ofNat (v * 16 + r), 1, 0, 0⟩

def actorOwner (a : Nat) : Pubkey :=
  if a < numAtkPfls then kAtkOwner
  else if a < numAtkPfls + numHonest then kHonOwner (a - numAtkPfls)
  else kLiqOwner

def actorTok (a : Nat) : Pubkey :=
  if a < numAtkPfls then kAtkTok
  else if a < numAtkPfls + numHonest then kHonTok (a - numAtkPfls)
  else kLiqTok

/-- Vault receipt slot `r ∈ 0..5`: `0..2` owned by H0..H2, `3..5` owned by Attacker. -/
def recOwner (r : Nat) : Pubkey :=
  if r < 3 then kHonOwner r else kAtkOwner

def recTok (r : Nat) : Pubkey :=
  if r < 3 then kHonTok r else kAtkTok

structure MktCfg where
  initPrice    : UInt64 := 100_000_000 -- $100.00 (1e6)
  imBps        : UInt64 := 500
  mmBps        : UInt64 := 250
  liqFeeBps    : UInt64 := 50
  tradeFeeBps  : UInt64 := 2
  maxMoveBps   : UInt64 := 5
  maxOi        : UInt64 := 100_000_000_000
  maxStaleness : UInt64 := 300
  minMm        : UInt64 := 10_000
  maxFrontBps  : UInt16 := 5000
  initBuffer   : UInt64 := 637_780_000 -- $637.78
  initIns      : UInt64 := 637_780_000 -- $637.78

structure WorldCfg where
  mkt0          : MktCfg := {} -- Honest Y0
  mkt1          : MktCfg := {} -- Honest Y1
  mkt2          : MktCfg := {  -- Attacker X0 (own oracle, 0 fees, fast clamp!)
    initPrice := 100_000_000, imBps := 2000, mmBps := 1500, liqFeeBps := 0, tradeFeeBps := 0,
    maxMoveBps := 270, maxOi := 100_000_000_000, maxStaleness := 300, minMm := 1,
    maxFrontBps := 0, initBuffer := 0, initIns := 0 }
  mkt3          : MktCfg := {  -- Attacker X1 (own oracle, fronting ON)
    initPrice := 100_000_000, imBps := 2000, mmBps := 1500, liqFeeBps := 0, tradeFeeBps := 0,
    maxMoveBps := 270, maxOi := 100_000_000_000, maxStaleness := 300, minMm := 1,
    maxFrontBps := 5000, initBuffer := 0, initIns := 0 }
  v0Lockup      : UInt64 := 0
  v0Delay       : UInt64 := 40
  v0Cooldown    : UInt64 := 10
  v1Lockup      : UInt64 := 0
  v1Delay       : UInt64 := 40
  v1Cooldown    : UInt64 := 10
  v1Paused      : UInt8  := 1 -- 1 = LiqVault, 0 = second AMM Vault
  atkInitQuote  : UInt64 := 500_000_000_000 -- $500,000
  honInitQuote  : UInt64 := 500_000_000_000 -- $500,000 each
  liqInitQuote  : UInt64 := 500_000_000_000 -- $500,000
  adminInitQuote : UInt64 := 50_000_000_000 -- $50,000 for buffers/ins

structure WorldKeys where
  dexVaultPda  : Pubkey
  dexVaultBump : UInt8
  oracPdas     : Array (Pubkey × UInt8) -- for honest markets 0, 1
  vaultPdas    : Array (Pubkey × UInt8) -- for vaults 0, 1

def deriveWorldKeys : WorldKeys :=
  let (dv, dvb) := findPda (u32ToLeBytes TAG_DEX_VAULT ++ pubkeyToBytes kDex) corePid
  let o0 := findPda (u32ToLeBytes Percolator.OracleAdapter.TAG_ORAC_AUTH ++ pubkeyToBytes (kAdp 0)) oraclePid
  let o1 := findPda (u32ToLeBytes Percolator.OracleAdapter.TAG_ORAC_AUTH ++ pubkeyToBytes (kAdp 1)) oraclePid
  let v0 := findPda (u32ToLeBytes Percolator.PercolatorVault.TAG_PV_AUTH ++ pubkeyToBytes (kVault 0)) vaultPid
  let v1 := findPda (u32ToLeBytes Percolator.PercolatorVault.TAG_PV_AUTH ++ pubkeyToBytes (kVault 1)) vaultPid
  { dexVaultPda := dv, dexVaultBump := dvb, oracPdas := #[o0, o1], vaultPdas := #[v0, v1] }

def cachedWorldKeys : WorldKeys := deriveWorldKeys

structure World where
  cfg          : WorldCfg
  keys         : WorldKeys
  acctMap      : Std.HashMap Pubkey ChainAcct
  chain        : Chain
  totalSupply  : UInt64
  feedPrices   : Array UInt64
  feedConfs    : Array UInt64
  vaultDeadSh  : Array UInt64 := #[0, 0]
  steps        : Nat := 0

def mkFeedAcct (m : Nat) (priceE6 confE6 pubTs postSlot : UInt64) : ChainAcct :=
  let neg6 : UInt32 := (0 : UInt32) - 6
  ⟨kFeed m, feedProg, 1_000_000,
    mkBytesAt Percolator.OracleAdapter.PythOff.minSize.toNat
      [(0, u64ToLeBytes Percolator.OracleAdapter.DISC_PYTH_V2),
       (Percolator.OracleAdapter.PythOff.verLevel.toNat, [1]),
       (Percolator.OracleAdapter.PythOff.feedId.toNat, pubkeyToBytes (kFeedId m)),
       (Percolator.OracleAdapter.PythOff.price.toNat, u64ToLeBytes priceE6),
       (Percolator.OracleAdapter.PythOff.conf.toNat, u64ToLeBytes confE6),
       (Percolator.OracleAdapter.PythOff.expo.toNat, u32ToLeBytes neg6),
       (Percolator.OracleAdapter.PythOff.publishTime.toNat, u64ToLeBytes pubTs),
       (Percolator.OracleAdapter.PythOff.postedSlot.toNat, u64ToLeBytes postSlot)],
    false⟩

def setAcct (w : World) (a : ChainAcct) : World :=
  let m' := w.acctMap.insert a.key a
  { w with acctMap := m', chain := chainOfMap w.chain.slot w.chain.unixTimestamp m' }

def runTx (w : World) (progId : Pubkey) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) : UInt64 × World :=
  let (rc, m', ch') := execTxMap w.acctMap w.chain progId metas signers ix
  (rc, { w with acctMap := m', chain := ch', steps := w.steps + 1 })

def advanceClock (w : World) (dSlots : UInt64) (dTs : UInt64 := 0) : World :=
  let dt := if dTs == 0 then dSlots else dTs
  let s' := w.chain.slot + dSlots
  let t' := w.chain.unixTimestamp + dt
  { w with chain := chainOfMap s' t' w.acctMap }

def setFeed (w : World) (m : Nat) (priceE6 confE6 : UInt64) (stale : Bool := false) : World :=
  let slot := if stale then (if w.chain.slot > 400 then w.chain.slot - 400 else 0) else w.chain.slot
  let ts   := if stale then (if w.chain.unixTimestamp > 500 then w.chain.unixTimestamp - 500 else 0) else w.chain.unixTimestamp
  let w1 := setAcct w (mkFeedAcct m priceE6 confE6 ts slot)
  { w1 with feedPrices := w1.feedPrices.set! m priceE6, feedConfs := w1.feedConfs.set! m confE6 }

def getDex (w : World) : Dex :=
  match w.chain.accts kDex with
  | some a => Dex.readBytes a.data
  | none => Dex.readBytes ByteArray.empty

def getMkt (w : World) (m : Nat) : Market :=
  match w.chain.accts (kMkt m) with
  | some a => Market.readBytes a.data
  | none => Market.readBytes ByteArray.empty

def getPflHdr (w : World) (a : Nat) : PortfolioHeader :=
  match w.chain.accts (kPfl a) with
  | some ac => PortfolioHeader.readBytes ac.data
  | none => PortfolioHeader.readBytes ByteArray.empty

def getPflLegs (w : World) (a : Nat) : List Leg :=
  readPflLegs w.chain (kPfl a)

def getTokBal (w : World) (k : Pubkey) : UInt64 :=
  readSplAmt w.chain k

def getVaultU64 (w : World) (v : Nat) (off : UInt64) : UInt64 :=
  match w.chain.accts (kVault v) with
  | some a => byteArrayReadU64 a.data off.toNat
  | none => 0

def getVaultRec? (w : World) (v r : Nat) : Option ByteArray :=
  match w.chain.accts (kVaultRec v r) with
  | some a =>
    if a.data.size == Percolator.PercolatorVault.PvRecOff.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.PercolatorVault.MAGIC_PVREC then some a.data
    else none
  | none => none

def getAmmU64 (w : World) (v : Nat) (off : UInt64) : UInt64 :=
  match w.chain.accts (kAmmCtx v) with
  | some a => byteArrayReadU64 a.data off.toNat
  | none => 0

/-- Trailing market accounts needed for all active legs of a portfolio (excluding `exclMkt?`). -/
def trailingMktsFor (w : World) (actors : List Nat) (exclMkts : List Pubkey := []) : List TxAccMeta := Id.run do
  let mut seen : List Pubkey := exclMkts
  let mut out  : List TxAccMeta := []
  for a in actors do
    for lg in getPflLegs w a do
      if lg.active != 0 && !seen.contains lg.market then
        seen := seen ++ [lg.market]
        out := out ++ [⟨lg.market, false⟩]
  return out

def mktCfgAt (cfg : WorldCfg) : Nat → MktCfg
  | 0 => cfg.mkt0
  | 1 => cfg.mkt1
  | 2 => cfg.mkt2
  | _ => cfg.mkt3

/-! ### Pure-Genesis World Initialization -/

def initWorld (cfg : WorldCfg := {}) : Except String World := do
  let keys := cachedWorldKeys
  let initSlot : UInt64 := 100
  let initTs   : UInt64 := 1_700_000_000
  let totSup := cfg.atkInitQuote + cfg.honInitQuote * UInt64.ofNat numHonest + cfg.liqInitQuote + cfg.adminInitQuote
  let (va0, vb0) := keys.vaultPdas.getD 0 (Pubkey.zero, 255)
  let (va1, vb1) := keys.vaultPdas.getD 1 (Pubkey.zero, 255)
  let (o0, ob0) := keys.oracPdas.getD 0 (Pubkey.zero, 255)
  let (o1, ob1) := keys.oracPdas.getD 1 (Pubkey.zero, 255)

  let execAccts : List ChainAcct :=
    [corePid, oraclePid, vaultPid, ammPid, splTokenProgId, splToken2022ProgId, Pubkey.zero].map fun k =>
      ⟨k, Pubkey.zero, 1, ByteArray.empty, true⟩

  let baseAccts : List ChainAcct := [
    ⟨kAdmin, Pubkey.zero, 500_000_000_000, ByteArray.empty, false⟩,
    mkSplMintAcct kQuoteMint totSup none,
    ⟨kDex, corePid, 2_000_000, ⟨Array.replicate Dex.size.toNat 0⟩, false⟩,
    ⟨keys.dexVaultPda, Pubkey.zero, 0, ByteArray.empty, false⟩,
    ⟨kAtkOwner, Pubkey.zero, 50_000_000_000, ByteArray.empty, false⟩,
    mkTokAcct kAtkTok splTokenProgId kQuoteMint kAtkOwner cfg.atkInitQuote,
    ⟨kLiqOwner, Pubkey.zero, 50_000_000_000, ByteArray.empty, false⟩,
    mkTokAcct kLiqTok splTokenProgId kQuoteMint kLiqOwner cfg.liqInitQuote,
    ⟨kRewRecip, Pubkey.zero, 10_000_000, ByteArray.empty, false⟩,
    mkTokAcct kRewTok splTokenProgId kQuoteMint kRewRecip cfg.adminInitQuote,
    -- Vaults 0 and 1
    ⟨va0, Pubkey.zero, 1, ByteArray.empty, false⟩,
    ⟨va1, Pubkey.zero, 1, ByteArray.empty, false⟩,
    ⟨kVault 0, vaultPid, 2_000_000, ⟨Array.replicate Percolator.PercolatorVault.PvOff.size.toNat 0⟩, false⟩,
    ⟨kVault 1, vaultPid, 2_000_000, ⟨Array.replicate Percolator.PercolatorVault.PvOff.size.toNat 0⟩, false⟩,
    ⟨kPfl vault0ActIdx, corePid, 2_000_000, ⟨Array.replicate PflOff.size.toNat 0⟩, false⟩,
    ⟨kPfl vault1ActIdx, corePid, 2_000_000, ⟨Array.replicate PflOff.size.toNat 0⟩, false⟩,
    mkTokAcct (kVaultFeeTok 0) splTokenProgId kQuoteMint va0 0,
    mkTokAcct (kVaultFeeTok 1) splTokenProgId kQuoteMint va1 0,
    ⟨kAmmCtx 0, ammPid, 2_000_000, ⟨Array.replicate Percolator.OracleAmmMatcher.AmmOff.size.toNat 0⟩, false⟩,
    ⟨kAmmCtx 1, ammPid, 2_000_000, ⟨Array.replicate Percolator.OracleAmmMatcher.AmmOff.size.toNat 0⟩, false⟩,
    ⟨o0, Pubkey.zero, 1, ByteArray.empty, false⟩,
    ⟨o1, Pubkey.zero, 1, ByteArray.empty, false⟩
  ]
  -- Fix kAdmin (overwritten by mkTokAcct above, keep kAdmin as wallet EOA and kRewTok owned by kRewRecip)
  let baseAccts := baseAccts.filter fun a => !(a.key == kAdmin && a.owner == splTokenProgId)

  let mktAccts : List ChainAcct := (List.range numMarkets).flatMap fun m =>
    let mc := mktCfgAt cfg m
    let base := [⟨kMkt m, corePid, 2_000_000, ⟨Array.replicate Market.size.toNat 0⟩, false⟩]
    if m < 2 then
      base ++ [
        ⟨kAdp m, oraclePid, 2_000_000, ⟨Array.replicate Percolator.OracleAdapter.AdpOff.size.toNat 0⟩, false⟩,
        mkFeedAcct m mc.initPrice 0 initTs initSlot
      ]
    else base

  let honAccts : List ChainAcct := (List.range numHonest).flatMap fun h =>
    [ ⟨kHonOwner h, Pubkey.zero, 50_000_000_000, ByteArray.empty, false⟩,
      mkTokAcct (kHonTok h) splTokenProgId kQuoteMint (kHonOwner h) cfg.honInitQuote ]

  let pflAccts : List ChainAcct := (List.range (numAtkPfls + numHonest + 1)).map fun a =>
    ⟨kPfl a, corePid, 2_000_000, ⟨Array.replicate PflOff.size.toNat 0⟩, false⟩

  let vRecAccts : List ChainAcct := ([0, 1]).flatMap fun v =>
    (List.range numVaultRecs).map fun r =>
      ⟨kVaultRec v r, vaultPid, 2_000_000, ⟨Array.replicate Percolator.PercolatorVault.PvRecOff.size.toNat 0⟩, false⟩

  let allAccts := execAccts ++ baseAccts ++ mktAccts ++ honAccts ++ pflAccts ++ vRecAccts
  let mut acctMap : Std.HashMap Pubkey ChainAcct :=
    allAccts.foldl (fun acc a => acc.insert a.key a) {}
  let mut ch := chainOfMap initSlot initTs acctMap

  -- 1. Core::InitDex
  let initDexIx : ByteArray :=
    ⟨#[IxOp.initDex, keys.dexVaultBump, 6, 0] ++ (u64ToLeBytes 2_039_280).toArray⟩
  let (rc, m1, ch1) := execTxMap acctMap ch corePid
    [⟨kDex, true⟩, ⟨kAdmin, true⟩, ⟨kQuoteMint, false⟩, ⟨keys.dexVaultPda, true⟩,
     ⟨splTokenProgId, false⟩, ⟨Pubkey.zero, false⟩]
    [kAdmin] initDexIx
  if rc != 0 then throw s!"InitDex failed rc={rc}"
  acctMap := m1; ch := ch1

  -- 2. Core::CreateMarket x 4 (0,1 honest Pyth adapters; 2,3 attacker own-oracle markets!)
  for m in List.range numMarkets do
    let mc := mktCfgAt cfg m
    let oracAuth := if m == 0 then o0 else if m == 1 then o1 else kAtkOwner
    let rewKey := if mc.tradeFeeBps > 0 then kRewRecip else Pubkey.zero
    let cmIx : ByteArray := mkBytesAt 187
      [(0, [IxOp.createMarket]),
       (1, u64ToLeBytes mc.initPrice),
       (9, u64ToLeBytes mc.imBps),
       (17, u64ToLeBytes mc.mmBps),
       (25, u64ToLeBytes mc.liqFeeBps),
       (33, u64ToLeBytes mc.tradeFeeBps),
       (41, u64ToLeBytes mc.maxMoveBps),
       (49, u64ToLeBytes mc.maxOi),
       (57, u64ToLeBytes 10),
       (65, u64ToLeBytes mc.maxStaleness),
       (73, u64ToLeBytes mc.minMm),
       (81, pubkeyToBytes rewKey),
       (113, u64ToLeBytes 0),
       (121, [mc.maxFrontBps.toUInt8, (mc.maxFrontBps >>> 8).toUInt8]),
       (123, pubkeyToBytes kRewRecip),
       (155, pubkeyToBytes kRewRecip)]
    let (rc, m', ch') := execTxMap acctMap ch corePid
      [⟨kDex, true⟩, ⟨kMkt m, true⟩, ⟨kQuoteMint, false⟩, ⟨oracAuth, false⟩]
      [] cmIx
    if rc != 0 then throw s!"CreateMarket[{m}] failed rc={rc}"
    acctMap := m'; ch := ch'

    -- Seed initial buffer and insurance if requested
    if mc.initBuffer > 0 then
      let ix : ByteArray := ⟨#[IxOp.depositBuffer] ++ (u64ToLeBytes mc.initBuffer).toArray⟩
      let (rc, m', ch') := execTxMap acctMap ch corePid
        [⟨kDex, true⟩, ⟨kMkt m, true⟩, ⟨kRewRecip, false⟩, ⟨kRewTok, true⟩,
         ⟨kQuoteMint, false⟩, ⟨keys.dexVaultPda, true⟩, ⟨splTokenProgId, false⟩]
        [kRewRecip] ix
      if rc != 0 then throw s!"DepositBuffer[{m}] failed rc={rc}"
      acctMap := m'; ch := ch'
    if mc.initIns > 0 then
      let ix : ByteArray := ⟨#[IxOp.depositInsurance] ++ (u64ToLeBytes mc.initIns).toArray⟩
      let (rc, m', ch') := execTxMap acctMap ch corePid
        [⟨kDex, true⟩, ⟨kMkt m, true⟩, ⟨kRewRecip, false⟩, ⟨kRewTok, true⟩,
         ⟨kQuoteMint, false⟩, ⟨keys.dexVaultPda, true⟩, ⟨splTokenProgId, false⟩]
        [kRewRecip] ix
      if rc != 0 then throw s!"DepositInsurance[{m}] failed rc={rc}"
      acctMap := m'; ch := ch'

  -- 3. OracleAdapter::InitAdapter for honest markets 0, 1
  for m in [0, 1] do
    let ob := if m == 0 then ob0 else ob1
    let adpIx : ByteArray := mkBytesAt 60
      [(0, [0, ob, Percolator.OracleAdapter.FEED_PYTH_V2, 0]),
       (4, u64ToLeBytes 300),
       (12, u64ToLeBytes 500),
       (20, u64ToLeBytes 25),
       (28, pubkeyToBytes (kFeedId m))]
    let (rc, m', ch') := execTxMap acctMap ch oraclePid
      [⟨kAdp m, true⟩, ⟨kAdmin, false⟩, ⟨corePid, false⟩, ⟨kMkt m, false⟩, ⟨kFeed m, false⟩]
      [kAdp m] adpIx
    if rc != 0 then throw s!"InitAdapter[{m}] failed rc={rc}"
    acctMap := m'; ch := ch'

  -- 4. PercolatorVault::InitVault + InitOracleAmm + SetVaultMatcher for Vault 0 & Vault 1 (markets [1, 2])
  for v in [0, 1] do
    let (vAuth, vBump) := if v == 0 then (va0, vb0) else (va1, vb1)
    let vPfl := kPfl (if v == 0 then vault0ActIdx else vault1ActIdx)
    let lockup := if v == 0 then cfg.v0Lockup else cfg.v1Lockup
    let delay  := if v == 0 then cfg.v0Delay else cfg.v1Delay
    let cd     := if v == 0 then cfg.v0Cooldown else cfg.v1Cooldown
    let paused : UInt8 := if v == 0 then 0 else cfg.v1Paused
    let initVaultIx : ByteArray := mkBytesAt 52
      [(0, [0, vBump, 2, 0]), (4, u64ToLeBytes lockup), (12, u64ToLeBytes 0),
       (20, u64ToLeBytes 1_000_000), (28, u64ToLeBytes 1), (36, u64ToLeBytes 2),
       (44, u64ToLeBytes delay)]
    let (rc, mv, chv) := execTxMap acctMap ch vaultPid
      [⟨kVault v, true⟩, ⟨kAdmin, true⟩, ⟨kDex, true⟩, ⟨vPfl, true⟩,
       ⟨vAuth, false⟩, ⟨kVaultFeeTok v, false⟩, ⟨corePid, false⟩, ⟨ammPid, false⟩]
      [kVault v, kAdmin] initVaultIx
    if rc != 0 then throw s!"InitVault[{v}] failed rc={rc}"
    acctMap := mv; ch := chv

    let ammIxLen := 64 + 2 * 80 + 8
    let baseFields : List (Nat × List UInt8) :=
      [(0, [0, paused, 2, 0]),
       (4, u64ToLeBytes 20), (12, u64ToLeBytes 10), (20, u64ToLeBytes 20),
       (28, u64ToLeBytes 10), (36, u64ToLeBytes 10_000), (44, u64ToLeBytes 20_000),
       (52, [0, 0]), (54, [0, 0]), (56, [0, 0]), (58, [0, 0]), (60, [0, 0]), (62, [0, 0])]
    let descFields : List (Nat × List UInt8) := [0, 1].flatMap fun j =>
      let off := 64 + j * 80
      [(off, [Percolator.OracleAdapter.FEED_PYTH_V2, 1, 0, 0]),
       (off + 8, u64ToLeBytes (UInt64.ofNat (j + 1))),
       (off + 16, u64ToLeBytes 50_000_000_000),
       (off + 24, u64ToLeBytes 10_000_000_000),
       (off + 32, u64ToLeBytes 300),
       (off + 40, u64ToLeBytes 500),
       (off + 48, pubkeyToBytes (kFeedId j))]
    let initAmmIx := mkBytesAt ammIxLen (baseFields ++ descFields ++ [(64 + 2 * 80, u64ToLeBytes cd)])
    let mktTriples : List TxAccMeta := [0, 1].flatMap fun j =>
      [⟨kFeed j, false⟩, ⟨kMkt j, false⟩, ⟨kAdp j, false⟩]
    let (rc, ma, cha) := execTxMap acctMap ch ammPid
      ([⟨kAmmCtx v, true⟩, ⟨vPfl, false⟩, ⟨corePid, false⟩] ++ mktTriples)
      [kAmmCtx v] initAmmIx
    if rc != 0 then throw s!"InitOracleAmm[{v}] failed rc={rc}"
    acctMap := ma; ch := cha

    let (rc, ms, chs) := execTxMap acctMap ch vaultPid
      [⟨kVault v, true⟩, ⟨kAdmin, false⟩, ⟨vPfl, true⟩,
       ⟨vAuth, false⟩, ⟨corePid, false⟩, ⟨kAmmCtx v, false⟩]
      [kVault v] ⟨#[1]⟩
    if rc != 0 then throw s!"SetVaultMatcher[{v}] failed rc={rc}"
    acctMap := ms; ch := chs

  -- 5. Core::InitPortfolio for all 16 trader portfolios (12 attacker + 3 honest + 1 liq)
  for a in List.range (numAtkPfls + numHonest + 1) do
    let ow := actorOwner a
    let (rc, m', ch') := execTxMap acctMap ch corePid
      [⟨kDex, false⟩, ⟨kPfl a, true⟩, ⟨ow, false⟩]
      [ow] ⟨#[IxOp.initPortfolio]⟩
    if rc != 0 then throw s!"InitPortfolio[{a}] failed rc={rc}"
    acctMap := m'; ch := ch'

  let fPrices := #[cfg.mkt0.initPrice, cfg.mkt1.initPrice, cfg.mkt2.initPrice, cfg.mkt3.initPrice]
  return {
    cfg := cfg, keys := keys, acctMap := acctMap, chain := ch,
    totalSupply := totSup, feedPrices := fPrices, feedConfs := #[0, 0, 0, 0]
  }

/-! ### High-Level Real-Instruction Primitives -/

def txDeposit (w : World) (a : Nat) (amt : UInt64) : UInt64 × World :=
  let ow := actorOwner a
  let ix : ByteArray := ⟨#[IxOp.depositCollateral] ++ (u64ToLeBytes amt).toArray⟩
  runTx w corePid
    [⟨kDex, true⟩, ⟨kPfl a, true⟩, ⟨ow, false⟩, ⟨actorTok a, true⟩,
     ⟨kQuoteMint, false⟩, ⟨w.keys.dexVaultPda, true⟩, ⟨splTokenProgId, false⟩]
    [ow] ix

def txWithdraw (w : World) (a : Nat) (amt : UInt64) : UInt64 × World :=
  let ow := actorOwner a
  let trail := trailingMktsFor w [a]
  let ix : ByteArray := ⟨#[IxOp.withdrawCollateral] ++ (u64ToLeBytes amt).toArray⟩
  runTx w corePid
    ([⟨kDex, true⟩, ⟨kPfl a, true⟩, ⟨ow, false⟩, ⟨actorTok a, true⟩,
      ⟨kQuoteMint, false⟩, ⟨w.keys.dexVaultPda, true⟩, ⟨splTokenProgId, false⟩] ++ trail)
    [ow] ix

def txUpdateAtkOracle (w : World) (m : Nat) (newPrice : UInt64) (fSign : UInt8 := 0) (fE6 : UInt64 := 0) : UInt64 × World :=
  let ix : ByteArray := mkBytesAt 18
    [(0, [IxOp.updateOracle]), (1, u64ToLeBytes newPrice), (9, [fSign]), (10, u64ToLeBytes fE6)]
  runTx w corePid [⟨kMkt m, true⟩, ⟨kAtkOwner, false⟩] [kAtkOwner] ix

def txCrankHonestOracle (w : World) (m : Nat) : UInt64 × World :=
  let (oPda, _) := w.keys.oracPdas.getD m (Pubkey.zero, 255)
  runTx w oraclePid
    [⟨kAdp m, true⟩, ⟨kMkt m, true⟩, ⟨kFeed m, false⟩, ⟨oPda, false⟩, ⟨corePid, false⟩]
    [] ⟨#[1]⟩

def txRefresh (w : World) (m a : Nat) (optFlag : UInt8 := 0) : UInt64 × World :=
  let ix : ByteArray := if optFlag == 0 then ⟨#[IxOp.refreshLeg]⟩ else ⟨#[IxOp.refreshLeg, optFlag]⟩
  runTx w corePid [⟨kDex, true⟩, ⟨kMkt m, true⟩, ⟨kPfl a, true⟩] [] ix

def txTrade (w : World) (m aL aS : Nat) (mode : UInt8) (qty : UInt64) (execPrice : UInt64 := 0) : UInt64 × World :=
  let owL := actorOwner aL
  let owS := actorOwner aS
  let trail := trailingMktsFor w [aL, aS] [kMkt m]
  let ix : ByteArray := mkBytesAt 18
    [(0, [IxOp.trade, mode]), (2, u64ToLeBytes qty), (10, u64ToLeBytes execPrice)]
  let signers := if owL == owS then [owL] else [owL, owS]
  runTx w corePid
    ([⟨kDex, true⟩, ⟨kMkt m, true⟩, ⟨kPfl aL, true⟩, ⟨owL, false⟩, ⟨kPfl aS, true⟩, ⟨owS, false⟩] ++ trail)
    signers ix

def txTradeWithVault (w : World) (v m taker : Nat) (mode takerIsLong : UInt8)
    (maxQty limitPrice : UInt64) : UInt64 × World :=
  let ow := actorOwner taker
  let lpAct := if v == 0 then vault0ActIdx else vault1ActIdx
  let trail := trailingMktsFor w [taker, lpAct] [kMkt m]
  let ix : ByteArray := mkBytesAt 20
    [(0, [IxOp.tradeWithMatcher, 1, mode, takerIsLong]),
     (4, u64ToLeBytes maxQty), (12, u64ToLeBytes limitPrice)]
  runTx w corePid
    ([⟨kDex, true⟩, ⟨kPfl taker, true⟩, ⟨ow, false⟩, ⟨kPfl lpAct, true⟩,
      ⟨ammPid, false⟩, ⟨kAmmCtx v, true⟩, ⟨kMkt m, true⟩, ⟨kFeed m, false⟩] ++ trail)
    [ow] ix

def txLiquidate (w : World) (m victim liq : Nat) (mode : UInt8) (reqQty : UInt64 := 0) : UInt64 × World :=
  let base : List TxAccMeta :=
    [⟨kDex, true⟩, ⟨kMkt m, true⟩, ⟨kPfl victim, true⟩, ⟨actorTok liq, true⟩,
     ⟨kQuoteMint, false⟩, ⟨w.keys.dexVaultPda, true⟩, ⟨splTokenProgId, false⟩]
  let ix : ByteArray := mkBytesAt 10 [(0, [IxOp.liquidate, mode]), (2, u64ToLeBytes reqQty)]
  if mode == 1 then
    let trail := trailingMktsFor w [victim, liq] [kMkt m]
    runTx w corePid (base ++ [⟨kPfl liq, true⟩, ⟨actorOwner liq, false⟩] ++ trail) [actorOwner liq] ix
  else
    let trail := trailingMktsFor w [victim] [kMkt m]
    runTx w corePid (base ++ trail) [] ix

def txStartWindDown (w : World) (m : Nat) : UInt64 × World :=
  runTx w corePid [⟨kMkt m, true⟩] [] ⟨#[IxOp.startWindDown]⟩

def txClearDeadLeg (w : World) (m a : Nat) : UInt64 × World :=
  let trail := trailingMktsFor w [a] [kMkt m]
  runTx w corePid ([⟨kDex, true⟩, ⟨kMkt m, true⟩, ⟨kPfl a, true⟩] ++ trail) [] ⟨#[IxOp.clearDeadLeg]⟩

def txResolveMarket (w : World) (m : Nat) : UInt64 × World :=
  runTx w corePid [⟨kDex, true⟩, ⟨kMkt m, true⟩] [] ⟨#[IxOp.resolveMarket]⟩

def txClaimResolved (w : World) (m a : Nat) : UInt64 × World :=
  runTx w corePid [⟨kDex, true⟩, ⟨kMkt m, true⟩, ⟨kPfl a, true⟩] [] ⟨#[IxOp.claimResolved]⟩

/-! ### Vault Real-Instruction Primitives -/

/-- Trailing markets (+ ammCtx + feeds when open) for Vault Ops 2/3/9. -/
def vaultTrailFor (w : World) (v : Nat) (isOpen : Bool) : List TxAccMeta := Id.run do
  let lpAct := if v == 0 then vault0ActIdx else vault1ActIdx
  let mut mkts : List Nat := []
  for lg in getPflLegs w lpAct do
    if lg.active != 0 && lg.side != SIDE_FLAT then
      let mIdx := lg.marketId.toNat - 1
      if !mkts.contains mIdx then mkts := mkts ++ [mIdx]
  if !isOpen then
    mkts.map fun m => ⟨kMkt m, false⟩
  else
    let mMetas := mkts.map fun m => ⟨kMkt m, false⟩
    let fMetas := mkts.map fun m => ⟨kFeed m, false⟩
    mMetas ++ [⟨kAmmCtx v, false⟩] ++ fMetas

def txVaultDeposit (w : World) (v r : Nat) (amt : UInt64) : UInt64 × World :=
  let ow := recOwner r
  let lpAct := if v == 0 then vault0ActIdx else vault1ActIdx
  let preTotSh := getVaultU64 w v Percolator.PercolatorVault.PvOff.totalShares
  let preIm := (getPflHdr w lpAct).totalIm
  let isFresh := (getVaultRec? w v r).isNone
  let trail := vaultTrailFor w v (preIm > 0)
  let ix : ByteArray := mkBytesAt 9 [(0, [2]), (1, u64ToLeBytes amt)]
  let signers := if isFresh then [ow, kVaultRec v r] else [ow]
  let (rc, w') := runTx w vaultPid
    ([⟨kVault v, true⟩, ⟨kVaultRec v r, true⟩, ⟨ow, false⟩, ⟨recTok r, true⟩,
      ⟨kDex, true⟩, ⟨kPfl lpAct, true⟩, ⟨kQuoteMint, false⟩, ⟨w.keys.dexVaultPda, true⟩,
      ⟨splTokenProgId, false⟩, ⟨corePid, false⟩] ++ trail)
    signers ix
  if rc == 0 && preTotSh == 0 then
    (rc, { w' with vaultDeadSh := w'.vaultDeadSh.set! v Percolator.PercolatorVault.DEAD_PV_SHARES })
  else (rc, w')

def txVaultRequestWithdraw (w : World) (v r : Nat) (reqSh : UInt64) : UInt64 × World :=
  let ow := recOwner r
  let lpAct := if v == 0 then vault0ActIdx else vault1ActIdx
  let trail := vaultTrailFor w v false
  let ix : ByteArray := mkBytesAt 9 [(0, [5]), (1, u64ToLeBytes reqSh)]
  runTx w vaultPid
    ([⟨kVault v, true⟩, ⟨kVaultRec v r, true⟩, ⟨ow, false⟩, ⟨kPfl lpAct, false⟩, ⟨corePid, false⟩] ++ trail)
    [ow] ix

def txVaultCancelWithdraw (w : World) (v r : Nat) : UInt64 × World :=
  let ow := recOwner r
  runTx w vaultPid [⟨kVault v, true⟩, ⟨kVaultRec v r, true⟩, ⟨ow, false⟩] [ow] ⟨#[6]⟩

def txVaultWithdraw (w : World) (v r : Nat) (burnSh : UInt64) : UInt64 × World :=
  let ow := recOwner r
  let lpAct := if v == 0 then vault0ActIdx else vault1ActIdx
  let (vAuth, _) := w.keys.vaultPdas.getD v (Pubkey.zero, 255)
  let preIm := (getPflHdr w lpAct).totalIm
  let trail := vaultTrailFor w v (preIm > 0)
  let ix : ByteArray := mkBytesAt 9 [(0, [3]), (1, u64ToLeBytes burnSh)]
  runTx w vaultPid
    ([⟨kVault v, true⟩, ⟨kVaultRec v r, true⟩, ⟨ow, true⟩, ⟨recTok r, true⟩,
      ⟨kDex, true⟩, ⟨kPfl lpAct, true⟩, ⟨vAuth, false⟩, ⟨kQuoteMint, false⟩,
      ⟨w.keys.dexVaultPda, true⟩, ⟨splTokenProgId, false⟩, ⟨corePid, false⟩] ++ trail)
    [ow] ix

def txVaultSettleMatured (w : World) (v r : Nat) : UInt64 × World :=
  let ow := recOwner r
  let lpAct := if v == 0 then vault0ActIdx else vault1ActIdx
  let (vAuth, _) := w.keys.vaultPdas.getD v (Pubkey.zero, 255)
  let preIm := (getPflHdr w lpAct).totalIm
  let trail := vaultTrailFor w v (preIm > 0)
  runTx w vaultPid
    ([⟨kVault v, true⟩, ⟨kVaultRec v r, true⟩, ⟨ow, true⟩, ⟨recTok r, true⟩,
      ⟨kDex, true⟩, ⟨kPfl lpAct, true⟩, ⟨vAuth, false⟩, ⟨kQuoteMint, false⟩,
      ⟨w.keys.dexVaultPda, true⟩, ⟨splTokenProgId, false⟩, ⟨corePid, false⟩] ++ trail)
    [] ⟨#[9]⟩

def txVaultRequestAmmExit (w : World) (v : Nat) : UInt64 × World :=
  let lpAct := if v == 0 then vault0ActIdx else vault1ActIdx
  let (vAuth, _) := w.keys.vaultPdas.getD v (Pubkey.zero, 255)
  runTx w vaultPid
    [⟨kVault v, true⟩, ⟨kPfl lpAct, false⟩, ⟨vAuth, false⟩, ⟨ammPid, false⟩, ⟨kAmmCtx v, true⟩]
    [] ⟨#[7]⟩

def txVaultCancelAmmExit (w : World) (v : Nat) : UInt64 × World :=
  let lpAct := if v == 0 then vault0ActIdx else vault1ActIdx
  let (vAuth, _) := w.keys.vaultPdas.getD v (Pubkey.zero, 255)
  runTx w vaultPid
    [⟨kVault v, false⟩, ⟨kPfl lpAct, false⟩, ⟨vAuth, false⟩, ⟨ammPid, false⟩, ⟨kAmmCtx v, true⟩]
    [] ⟨#[8]⟩

def txVaultTakeoverLiquidate (w : World) (v m victim : Nat) (reqQty : UInt64 := 0) : UInt64 × World :=
  let lpAct := if v == 0 then vault0ActIdx else vault1ActIdx
  let (vAuth, _) := w.keys.vaultPdas.getD v (Pubkey.zero, 255)
  let trail := trailingMktsFor w [victim, lpAct] [kMkt m]
  let ix : ByteArray := mkBytesAt 9 [(0, [4]), (1, u64ToLeBytes reqQty)]
  runTx w vaultPid
    ([⟨kVault v, true⟩, ⟨kAmmCtx v, false⟩, ⟨kDex, true⟩, ⟨kMkt m, true⟩,
      ⟨kPfl victim, true⟩, ⟨kVaultFeeTok v, true⟩, ⟨kQuoteMint, false⟩,
      ⟨w.keys.dexVaultPda, true⟩, ⟨splTokenProgId, false⟩, ⟨kPfl lpAct, true⟩,
      ⟨vAuth, false⟩, ⟨corePid, false⟩, ⟨kFeed m, false⟩] ++ trail)
    [] ix

/-! ### Strict Global + `#342` + `#366` + `#379` Invariant Checker -/

def checkInvariants (w : World) : Option String := Id.run do
  let dex := getDex w
  let splVault := getTokBal w w.keys.dexVaultPda
  let buckets := dex.totalCapital.toNat + dex.totalInsurance.toNat +
    dex.totalResidual.toNat + dex.totalRewards.toNat + dex.totalBuffer.toNat
  if buckets != dex.vaultBalance.toNat then
    return some s!"[INV-BUCKET] sum={buckets} != dex.vaultBalance={dex.vaultBalance}"
  if dex.vaultBalance != splVault then
    return some s!"[INV-SPL] dex.vaultBalance={dex.vaultBalance} != splVault={splVault}"

  let walletSum :=
    (getTokBal w kAtkTok).toNat +
    (getTokBal w kLiqTok).toNat +
    (getTokBal w kRewTok).toNat +
    (getTokBal w (kVaultFeeTok 0)).toNat +
    (getTokBal w (kVaultFeeTok 1)).toNat +
    ((List.range numHonest).map fun h => (getTokBal w (kHonTok h)).toNat).sum
  if walletSum + splVault.toNat != w.totalSupply.toNat then
    return some s!"[INV-SUPPLY] wallets({walletSum})+vault({splVault}) != supply({w.totalSupply})"

  -- Portfolio header totals & capital sum
  let mut sumCap : Nat := 0
  for a in List.range numActors do
    let hdr := getPflHdr w a
    let legs := getPflLegs w a
    let mut sLock := 0; let mut sMm := 0; let mut sIm := 0
    for lg in legs do
      if lg.active != 0 then
        sLock := sLock + lg.lockedMm.toNat
        sMm   := sMm + lg.cachedMm.toNat
        sIm   := sIm + lg.cachedIm.toNat
    if hdr.totalLockedMm.toNat != sLock then
      return some s!"[INV-PFL] actor {a} totalLockedMm={hdr.totalLockedMm} != sum={sLock}"
    if hdr.totalMm.toNat != sMm then
      return some s!"[INV-PFL] actor {a} totalMm={hdr.totalMm} != sum={sMm}"
    if hdr.totalIm.toNat != sIm then
      return some s!"[INV-PFL] actor {a} totalIm={hdr.totalIm} != sum={sIm}"
    sumCap := sumCap + hdr.capital.toNat + hdr.totalLockedMm.toNat
  if sumCap != dex.totalCapital.toNat then
    return some s!"[INV-CAP] sum(pfl cap+lock)={sumCap} != dex.totalCapital={dex.totalCapital}"

  -- Market accounting
  let mut sIns := 0; let mut sRes := 0; let mut sRew := 0; let mut sBuf := 0
  for m in List.range numMarkets do
    let mk := getMkt w m
    sIns := sIns + mk.insurance.toNat
    sRes := sRes + mk.realizedPool.toNat
    sRew := sRew + mk.rewardAccrued.toNat
    sBuf := sBuf + mk.buffer.toNat
    let mut legRawL := 0; let mut legRawS := 0; let mut legPnl := 0; let mut legCnt := 0
    for a in List.range numActors do
      for lg in getPflLegs w a do
        if lg.active != 0 && lg.marketId == mk.marketId then
          legPnl := legPnl + lg.posPnl.toNat
          if lg.side == SIDE_LONG then legRawL := legRawL + lg.rawBasis.toNat; legCnt := legCnt + 1
          else if lg.side == SIDE_SHORT then legRawS := legRawS + lg.rawBasis.toNat; legCnt := legCnt + 1
    if mk.rawBasisLong.toNat != legRawL then
      return some s!"[INV-MKT] m={m} rawL={mk.rawBasisLong} != {legRawL}"
    if mk.rawBasisShort.toNat != legRawS then
      return some s!"[INV-MKT] m={m} rawS={mk.rawBasisShort} != {legRawS}"
    if mk.totalPosPnl.toNat != legPnl then
      return some s!"[INV-MKT] m={m} totalPosPnl={mk.totalPosPnl} != {legPnl}"
    if mk.activeLegs.toNat != legCnt then
      return some s!"[INV-MKT] m={m} activeLegs={mk.activeLegs} != {legCnt}"
    if mk.status == STATUS_ACTIVE && mk.oiLong != mk.oiShort then
      return some s!"[INV-MKT] Active m={m} oiL={mk.oiLong} != oiS={mk.oiShort}"
  if sIns != dex.totalInsurance.toNat || sRes != dex.totalResidual.toNat ||
     sRew != dex.totalRewards.toNat || sBuf != dex.totalBuffer.toNat then
    return some s!"[INV-MKT-SUM] ins/res/rew/buf mismatch"

  -- #379 Exact Vault Share, TotalPending, and ArmedPendingShares invariant on BOTH Vaults!
  for v in [0, 1] do
    let vTotSh   := (getVaultU64 w v Percolator.PercolatorVault.PvOff.totalShares).toNat
    let vTotPend := (getVaultU64 w v Percolator.PercolatorVault.PvOff.totalPendingShares).toNat
    let vEpoch   := getVaultU64 w v Percolator.PercolatorVault.PvOff.ammExitEpoch
    let vArmed   := (getVaultU64 w v Percolator.PercolatorVault.PvOff.armedPendingShares).toNat
    let mut sumSh := 0
    let mut sumPend := 0
    let mut sumPreArm := 0
    for r in List.range numVaultRecs do
      match getVaultRec? w v r with
      | none => pure ()
      | some bs =>
        let sh := (byteArrayReadU64 bs Percolator.PercolatorVault.PvRecOff.shares.toNat).toNat
        let pd := (byteArrayReadU64 bs Percolator.PercolatorVault.PvRecOff.pendingWithdrawShares.toNat).toNat
        let w0 := byteArrayReadU64 bs Percolator.PercolatorVault.PvRecOff.magic.toNat
        let stamp := Percolator.PercolatorVault.pvStampOf w0
        if pd > sh then
          return some s!"[INV-VAULT] v={v} r={r} pend={pd} > sh={sh}"
        sumSh := sumSh + sh
        sumPend := sumPend + pd
        if stamp < vEpoch then
          sumPreArm := sumPreArm + pd
    if vTotPend != sumPend then
      return some s!"[INV-VAULT-379] v={v} totalPendingShares={vTotPend} != sum(rec.pend)={sumPend}"
    if vArmed != sumPreArm then
      return some s!"[INV-VAULT-379] v={v} armedPendingShares={vArmed} != sum(preArm rec.pend)={sumPreArm} (epoch={vEpoch})"
    let dead := (w.vaultDeadSh.getD v 0).toNat
    if vTotSh > 0 && sumSh + dead != vTotSh then
      return some s!"[INV-VAULT] v={v} totalShares={vTotSh} != sum={sumSh}+dead={dead}"
  return none

end Replay
