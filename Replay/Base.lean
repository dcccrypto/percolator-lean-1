import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.CalleeLinkDepth
import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.Token2022Cpi
import Percolator.Core.Dispatch
import Percolator.OracleAdapter
import Percolator.PercolatorVault
import Percolator.InsuranceModule
import Percolator.OracleAmmMatcher
import Percolator.Matcher
import Percolator.LimitMatcher
import Percolator.RewardModule
import Percolator.IncentivesModule
import Percolator.GovernanceModule
import Std.Data.HashMap

namespace Replay.Base

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CalleeLinkDepth
open Percolator

/-! ### PRNG & Byte Helpers -/

def nextRand (s : UInt64) : UInt64 :=
  let s := if s == 0 then 0x9E3779B97F4A7C15 else s
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  s

def randNat (s : UInt64) (bound : Nat) : Nat × UInt64 :=
  let s' := nextRand s
  if bound == 0 then (0, s') else ((s'.toNat % bound), s')

def randRange (s : UInt64) (lo hi : Nat) : Nat × UInt64 :=
  if hi <= lo then (lo, nextRand s)
  else
    let (r, s') := randNat s (hi - lo + 1)
    (lo + r, s')

def patchByte (ba : ByteArray) (off : Nat) (v : UInt8) : ByteArray :=
  if off < ba.size then ba.set! off v else ba

def patchBytes (ba : ByteArray) (off : Nat) (bs : List UInt8) : ByteArray :=
  (bs.zipIdx).foldl (fun acc (b, i) => patchByte acc (off + i) b) ba

def mkBytesAt (sz : Nat) (fs : List (Nat × List UInt8)) : ByteArray :=
  fs.foldl (fun ba (off, bs) => patchBytes ba off bs) ⟨Array.replicate sz 0⟩

def u16ToLeBytes (v : UInt16) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8]

/-! ### Dynamic Off-Curve PDA Derivation (Real SHA-256 + Ed25519) -/

def findPda (seeds : List UInt8) (progId : Pubkey) : Pubkey × UInt8 :=
  let rec go (fuel : Nat) (bump : UInt8) : Pubkey × UInt8 :=
    let bs := createProgramAddressBytes (seeds ++ [bump]) progId
    if LeanSVM.Ed25519.isOffCurveBytes bs then
      (bytesToPubkey bs, bump)
    else match fuel with
      | 0 => (bytesToPubkey bs, bump)
      | n + 1 => go n (bump - 1)
  go 255 255

/-! ### All 10 Program IDs & Linked CPI Registry -/

def corePid   : Pubkey := ⟨0xC0DE0001, 0x1111, 0x2222, 0x3333⟩
def oraclePid : Pubkey := ⟨0xC0DE0002, 0x1111, 0x2222, 0x3333⟩
def vaultPid  : Pubkey := ⟨0xC0DE0003, 0x1111, 0x2222, 0x3333⟩
def insPid    : Pubkey := ⟨0xC0DE0004, 0x1111, 0x2222, 0x3333⟩
def ammPid    : Pubkey := ⟨0xC0DE0005, 0x1111, 0x2222, 0x3333⟩
def propPid   : Pubkey := ⟨0xC0DE0006, 0x1111, 0x2222, 0x3333⟩
def limitPid  : Pubkey := ⟨0xC0DE0007, 0x1111, 0x2222, 0x3333⟩
def rewPid    : Pubkey := ⟨0xC0DE0008, 0x1111, 0x2222, 0x3333⟩
def incPid    : Pubkey := ⟨0xC0DE0009, 0x1111, 0x2222, 0x3333⟩
def govPid    : Pubkey := ⟨0xC0DE000A, 0x1111, 0x2222, 0x3333⟩
def feedProg  : Pubkey := ⟨0xFEED0001, 0x1111, 0x2222, 0x3333⟩

def sysvarIxKey : Pubkey :=
  ⟨Percolator.LimitMatcher.SYSVAR_IX_W0, Percolator.LimitMatcher.SYSVAR_IX_W1,
   Percolator.LimitMatcher.SYSVAR_IX_W2, Percolator.LimitMatcher.SYSVAR_IX_W3⟩

def allLinkedProgs : List Pubkey :=
  [corePid, oraclePid, vaultPid, insPid, ammPid, propPid, limitPid, rewPid, incPid, govPid]

def progRegistry : ProgramRegistry := fun k =>
  if k == corePid then some Percolator.Core.dispatch
  else if k == oraclePid then some Percolator.OracleAdapter.dispatch
  else if k == vaultPid then some Percolator.PercolatorVault.dispatch
  else if k == insPid then some Percolator.InsuranceModule.dispatch
  else if k == ammPid then some Percolator.OracleAmmMatcher.dispatch
  else if k == propPid then some Percolator.Matcher.dispatch
  else if k == limitPid then some Percolator.LimitMatcher.dispatch
  else if k == rewPid then some Percolator.RewardModule.dispatch
  else if k == incPid then some Percolator.IncentivesModule.dispatch
  else if k == govPid then some Percolator.GovernanceModule.dispatch
  else none

/-! ### Token-2022 Burn Extension + Combined SPL/Token-2022/System CPI Handler -/

/-- Token-2022 `Burn` (op = 8, accounts `[src(W), mint(W), auth(S)]`) matching Agave `spl-token-2022`:
    supports base 82B/165B and extended TLV mints/token accounts, rejects `is_native != 0`,
    enforces owner/delegate/permanentDelegate authority, and decrements `src.amount` and `mint.supply`. -/
def execToken2022Burn (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  if inv.dataLen < 9 || inv.metasLen < 3 then (1, mem)
  else match inv.infos with
    | src :: mint :: auth :: _ =>
      let amt := memReadU64 mem (inv.dataPtr + 1)
      let ok :=
        Token2022Cpi.layout mem inv &&
        cpiCalleeIsWritable mem inv 0 src &&
        cpiCalleeIsWritable mem inv 1 mint &&
        cpiCalleeIsSigner mem inv 2 auth &&
        memEq32 mem src.ownerPtr inv.progKeyPtr &&
        memEq32 mem mint.ownerPtr inv.progKeyPtr &&
        Token2022Cpi.accountTlvValid mem src &&
        Token2022Cpi.mintOK mem inv mint (mem (mint.dataPtr + 44)) &&
        mem (src.dataPtr + 108) == 1 &&
        memReadU32 mem (src.dataPtr + 109) == 0 &&
        memEq32 mem src.dataPtr mint.keyPtr
      if !ok then (1, mem)
      else
        let isOwner := memEq32 mem (src.dataPtr + 32) auth.keyPtr
        let isPerm := Token2022Cpi.permanentDelegate mem mint auth
        let isDel := Token2022Cpi.delegated mem src mint auth
        let authOk :=
          if isPerm then true
          else if isDel then memReadU64 mem (src.dataPtr + 121) ≥ amt
          else isOwner
        let srcAmt := memReadU64 mem (src.dataPtr + 64)
        let sup := memReadU64 mem (mint.dataPtr + 36)
        if !authOk || srcAmt < amt || sup < amt then (1, mem)
        else
          let ps : List Token2022Cpi.Patch :=
            [Token2022Cpi.wordPatch mem (src.dataPtr + 64) (srcAmt - amt),
             Token2022Cpi.wordPatch mem (mint.dataPtr + 36) (sup - amt)] ++
            (if isDel then
              let rem := memReadU64 mem (src.dataPtr + 121) - amt
              [Token2022Cpi.wordPatch mem (src.dataPtr + 121) rem] ++
              (if rem == 0 then [⟨src.dataPtr + 72, 36, fun _ => 0⟩] else [])
             else [])
          Token2022Cpi.finish mem inv ps
    | _ => (1, mem)

def seq2FallbackCpiHandler : VerifyCpiHandler := fun mem inv =>
  if isToken2022InvB mem inv then
    if inv.dataLen >= 1 && mem inv.dataPtr == 8 then
      execToken2022Burn mem inv
    else
      Token2022Cpi.execToken2022 mem inv
  else
    defaultCpiHandler mem inv

/-! ### Strict HashMap-Backed Chain Materialization + Sysvar1nstructions -/

def chainOfMap (slot ts : UInt64) (m : Std.HashMap Pubkey ChainAcct) : Chain :=
  { accts := fun k =>
      match m[k]? with
      | some a => if a.key == k then some a else none
      | none => none
    slot := slot
    unixTimestamp := ts
    keysConsistent := by
      intro k a h
      cases hm : m[k]? with
      | none => simp [hm] at h
      | some b =>
        simp [hm] at h
        obtain ⟨hk, rfl⟩ := h
        exact hk }

/-- Build a faithful Agave `Sysvar1nstructions` account containing the single top-level
    instruction `(progId, metas, signers, ix)` at index `0` (`current_index = 0`). -/
def mkSysvarIxAcct (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) : ChainAcct :=
  let numAccs : UInt16 := UInt16.ofNat metas.length
  let accBytes : List UInt8 := metas.flatMap fun m =>
    let isS : UInt8 := if signers.contains m.key then 1 else 0
    let isW : UInt8 := if m.isWritable then 2 else 0
    (isS ||| isW) :: pubkeyToBytes m.key
  let ixBytes : List UInt8 :=
    u16ToLeBytes numAccs ++ accBytes ++ pubkeyToBytes progId ++
    u16ToLeBytes (UInt16.ofNat ix.size) ++ ix.data.toList
  -- Header: [numIxs=1 : u16, offset[0]=4 : u16] ++ ixBytes ++ [curIdx=0 : u16]
  let full : List UInt8 :=
    u16ToLeBytes 1 ++ u16ToLeBytes 4 ++ ixBytes ++ u16ToLeBytes 0
  ⟨sysvarIxKey, ⟨0x06, 0, 0, 0⟩, 1_000_000, ByteArray.mk full.toArray, false⟩

def materializeCommitted (baseMap : Std.HashMap Pubkey ChainAcct) (chPost : Chain)
    (metas : List TxAccMeta) : Std.HashMap Pubkey ChainAcct × Chain :=
  let m' := metas.foldl (fun acc m =>
    if m.isWritable then
      match chPost.accts m.key with
      | some a =>
        let strictA : ChainAcct := { a with data := ByteArray.mk a.data.data }
        acc.insert m.key strictA
      | none => acc.erase m.key
    else acc) baseMap
  (m', chainOfMap chPost.slot chPost.unixTimestamp m')

def fastReadByteArray (mem : UInt64 → UInt8) (ptr : UInt64) (len : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := len) fun i => mem (ptr + UInt64.ofNat i.val))

def overlaySpans (spans : Array (UInt64 × ByteArray)) (origMem : UInt64 → UInt8) : UInt64 → UInt8 :=
  fun addr =>
    let rec go (i : Nat) : UInt8 :=
      if h : i < spans.size then
        let (base, ba) := spans[i]
        if addr >= base then
          let off := (addr - base).toNat
          if off < ba.size then ba.get! off else go (i + 1)
        else go (i + 1)
      else origMem addr
    go 0

def fastDepthCpiFullHandler :
    Nat → List Pubkey → VerifyCpiFullHandler
  | 0, _ => fun mem _ => ((1, mem), none)
  | d + 1, stack => fun mem inv =>
    let calleeId := memReadPubkey mem inv.progKeyPtr
    if isIndirectReentrancy inv stack calleeId then
      ((1, mem), none)
    else
      match progRegistry calleeId with
      | none => (seq2FallbackCpiHandler mem inv, none)
      | some callee =>
        if !cpiMetasResolveOk mem inv then ((1, mem), none)
        else
          match resolveCpiInfos mem inv with
          | none => ((1, mem), none)
          | some resolved => Id.run do
            let effStack := if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack
            let mut cMap : Std.HashMap Pubkey ChainAcct := {}
            let mut cMetas : List TxAccMeta := []
            let mut cSigners : List Pubkey := []
            for (info, idx) in resolved.zipIdx do
              let k := memReadPubkey mem info.keyPtr
              let isW := cpiCalleeIsWritable mem inv idx info
              let isS := cpiCalleeIsSigner mem inv idx info
              cMetas := cMetas ++ [⟨k, isW⟩]
              if isS && !cSigners.contains k then
                cSigners := cSigners ++ [k]
              if !cMap.contains k then
                let own := memReadPubkey mem info.ownerPtr
                let lam := memReadU64 mem info.lamportsPtr
                let dat := fastReadByteArray mem info.dataPtr info.dataLen.toNat
                let exe := info.keyPtr >= ACC_MEM_LO + 5 && mem (info.keyPtr - 5) != 0
                cMap := cMap.insert k ⟨k, own, lam, dat, exe⟩
            let cChain : Chain :=
              { chainOfMap inv.slot inv.unixTimestamp cMap with rent := inv.rent }
            let cIx := fastReadByteArray mem inv.dataPtr inv.dataLen.toNat
            let s0 := serializeTx cChain cMetas cSigners cIx calleeId
            let innerFull := fastDepthCpiFullHandler d (calleeId :: effStack)
            let linkedBytes := allLinkedProgs.map pubkeyToBytes
            let s1 : SvmState :=
              { s0 with
                cpiHandler := fun m i => (innerFull m i).1
                cpiReturnDataHandler := fun m i => (innerFull m i).2
                linkedCalleeProgs := linkedBytes }
            match callee ACC_MEM_LO s1 with
            | .err _ _ => return ((1, mem), none)
            | .ok () cs' =>
              let chPost := commitTx cChain cMetas cSigners cs'
              let mut spans : Array (UInt64 × ByteArray) := #[]
              for info in resolved do
                if cpiMetaAllowsWrite mem inv info then
                  let k := memReadPubkey mem info.keyPtr
                  let aPost := chPost.acctOrEmpty k
                  let lamBa : ByteArray := ⟨(u64ToLeBytes aPost.lamports).toArray⟩
                  let ownBa : ByteArray := ⟨(pubkeyToBytes aPost.owner).toArray⟩
                  let lenBa : ByteArray := ⟨(u64ToLeBytes (UInt64.ofNat aPost.data.size)).toArray⟩
                  spans := spans.push (info.lamportsPtr, lamBa)
                  spans := spans.push (info.ownerPtr, ownBa)
                  spans := spans.push (info.lamportsPtr + 8, lenBa)
                  spans := spans.push (info.infoPtr + 16, lenBa)
                  spans := spans.push (info.dataPtr, aPost.data)
              let ret := if cs'.returnData.isEmpty then none
                else some (cs'.returnDataProgramId, cs'.returnData)
              return ((0, overlaySpans spans mem), ret)

def execTxMap (acctMap : Std.HashMap Pubkey ChainAcct) (ch : Chain) (progId : Pubkey)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) :
    UInt64 × Std.HashMap Pubkey ChainAcct × Chain :=
  match progRegistry progId with
  | none => (Err.incorrectProgramId, acctMap, ch)
  | some disp =>
    -- Populate canonical Sysvar1nstructions whenever referenced by top-level metas
    let hasSysIx := metas.any (fun m => m.key == sysvarIxKey)
    let chExec :=
      if hasSysIx then
        let sysA := mkSysvarIxAcct progId metas signers ix
        chainOfMap ch.slot ch.unixTimestamp (acctMap.insert sysvarIxKey sysA)
      else ch
    let s0 := serializeTx chExec metas signers ix progId
    let fullH := fastDepthCpiFullHandler 4 [progId]
    let s1 : SvmState :=
      { s0 with
        cpiHandler := fun m i => (fullH m i).1
        cpiReturnDataHandler := fun m i => (fullH m i).2
        linkedCalleeProgs := allLinkedProgs.map pubkeyToBytes }
    match disp ACC_MEM_LO s1 with
    | .ok () sPost =>
      let chRaw := commitTx chExec metas signers sPost
      let (m', ch') := materializeCommitted acctMap chRaw metas
      (0, m', ch')
    | .err rc _ =>
      (rc, acctMap, ch)

/-! ### Scenario Keys & Multi-Program Entities -/

def numMarkets : Nat := 3
def numUsers   : Nat := 5
def numVaults  : Nat := 2
def numRewards : Nat := 2 -- mkt 0 (burnMode=0, Token-2022 w/ TransferFee) & mkt 1 (burnMode=1, SPL sink)

def adminKey       : Pubkey := ⟨0xA000, 1, 1, 1⟩
def dexKey         : Pubkey := ⟨0xD000, 1, 1, 1⟩
def quoteMintKey   : Pubkey := ⟨0xB000, 1, 1, 1⟩
def govMintKey     : Pubkey := ⟨0xB001, 1, 1, 1⟩
def rewTargetMintKey (r : Nat) : Pubkey := ⟨0xB100 + UInt64.ofNat r, 1, 1, 1⟩

-- Multi-Vault keys (`v ∈ {0, 1}` sharing ONE `Dex`)
def vaultKey (v : Nat)       : Pubkey := ⟨0xF000 + UInt64.ofNat v * 16, 1, 1, 1⟩
def vaultPflKey (v : Nat)    : Pubkey := ⟨0xF001 + UInt64.ofNat v * 16, 1, 1, 1⟩
def vaultFeeTokKey (v : Nat) : Pubkey := ⟨0xF002 + UInt64.ofNat v * 16, 1, 1, 1⟩
def ammCtxKey (v : Nat)      : Pubkey := ⟨0xF003 + UInt64.ofNat v * 16, 1, 1, 1⟩

-- PropAmm (bound to User 0) & LimitMatcher (bound to User 1)
def propCtxKey  : Pubkey := ⟨0xF200, 1, 1, 1⟩
def limitCtxKey : Pubkey := ⟨0xF201, 1, 1, 1⟩

-- RewardModule keys (`r ∈ {0, 1}`)
def rewCfgKey (r : Nat)        : Pubkey := ⟨0xE100 + UInt64.ofNat r * 16, 1, 1, 1⟩
def rewQuoteVaultKey (r : Nat) : Pubkey := ⟨0xE101 + UInt64.ofNat r * 16, 1, 1, 1⟩
def rewTargetEscKey (r : Nat)  : Pubkey := ⟨0xE102 + UInt64.ofNat r * 16, 1, 1, 1⟩
def rewBurnSinkKey (r : Nat)   : Pubkey := ⟨0xE103 + UInt64.ofNat r * 16, 1, 1, 1⟩
def rewEpochKey (r epId : Nat) : Pubkey := ⟨0xE200 + UInt64.ofNat epId, 0xE200 + UInt64.ofNat r, 1, 1⟩
def rewBidRecKey (r epId u : Nat) : Pubkey :=
  ⟨0xE300 + UInt64.ofNat epId * 16 + UInt64.ofNat u, 0xE300 + UInt64.ofNat r, 1, 1⟩

-- Governance & Incentives keys
def govRealmKey       : Pubkey := ⟨0x9000, 1, 1, 1⟩
def govEscrowVaultKey : Pubkey := ⟨0x9001, 1, 1, 1⟩
def govEscrowKey (u : Nat) : Pubkey := ⟨0x9100 + UInt64.ofNat u, 1, 1, 1⟩
def govPropKey (pid : Nat) : Pubkey := ⟨0x9200 + UInt64.ofNat pid, 1, 1, 1⟩
def incCfgKey         : Pubkey := ⟨0x9800, 1, 1, 1⟩

-- Markets, OracleAdapters, Feeds
def mktKey (i : Nat)    : Pubkey := ⟨0x1000 + UInt64.ofNat i, 1, 1, 1⟩
def adpKey (i : Nat)    : Pubkey := ⟨0x2000 + UInt64.ofNat i, 1, 1, 1⟩
def feedKey (i : Nat)   : Pubkey := ⟨0x3000 + UInt64.ofNat i, 1, 1, 1⟩
def feedIdKey (i : Nat) : Pubkey := ⟨0x3100 + UInt64.ofNat i, 2, 2, 2⟩

-- Users & Receipts
def userKey (u : Nat)          : Pubkey := ⟨0x4000 + UInt64.ofNat u, 1, 1, 1⟩
def userQuoteTokKey (u : Nat)  : Pubkey := ⟨0x4100 + UInt64.ofNat u, 1, 1, 1⟩
def userPflKey (u : Nat)       : Pubkey := ⟨0x4200 + UInt64.ofNat u, 1, 1, 1⟩
def vaultRecKey (v u : Nat)    : Pubkey := ⟨0x4300 + UInt64.ofNat v * 32 + UInt64.ofNat u, 1, 1, 1⟩
def insRecKey (u : Nat)        : Pubkey := ⟨0x4400 + UInt64.ofNat u, 1, 1, 1⟩
def bufRecKey (u : Nat)        : Pubkey := ⟨0x4500 + UInt64.ofNat u, 1, 1, 1⟩
def userRewTokKey (r u : Nat)  : Pubkey := ⟨0x4600 + UInt64.ofNat r * 32 + UInt64.ofNat u, 1, 1, 1⟩
def userGovTokKey (u : Nat)    : Pubkey := ⟨0x4700 + UInt64.ofNat u, 1, 1, 1⟩

/-- Actor index: `0..4` = Users 0..4, `5` = Vault 0, `6` = Vault 1. -/
def numActors : Nat := numUsers + numVaults

def actorPflKey (a : Nat) : Pubkey :=
  if a < numUsers then userPflKey a
  else vaultPflKey (a - numUsers)

/-! ### Configuration Across Varied Regimes -/

structure SimConfig2 where
  useToken2022Quote   : Bool   := false -- true => Token-2022 quoteMint (extended w/ MetadataPointer)
  rew0TransferFeeBps  : UInt16 := 250   -- 2.5% Token-2022 TransferFee on RewardModule 0 targetMint!
  rew0MaxFee          : UInt64 := 500_000
  initPrices          : Array UInt64 := #[100_000_000, 50_000_000, 20_000_000]
  imBps               : UInt64 := 1_000
  mmBps               : UInt64 := 500
  liqFeeBps           : UInt64 := 50
  tradeFeeBps         : UInt64 := 20    -- real fees feeding RewardModule!
  maxMoveBps          : UInt64 := 80
  maxOi               : UInt64 := 50_000_000
  exitWindow          : UInt64 := 10
  maxStaleness        : UInt64 := 120
  minMm               : UInt64 := 1_000
  maxFrontBps         : UInt16 := 5_000
  fundingOn           : Bool   := true
  -- Vault 0 & Vault 1 params
  v0Lockup            : UInt64 := 0
  v0WithdrawDelay     : UInt64 := 12
  v1Lockup            : UInt64 := 0
  v1WithdrawDelay     : UInt64 := 8
  v1LiqVaultMode      : Bool   := false -- true => Vault 1 is Liquidation Vault (ammPaused=1)
  vaultMinDep         : UInt64 := 1_000_000
  ammCooldown         : UInt64 := 8
  -- Insurance & Buffer pool params
  insCooldown         : UInt64 := 0
  insWithdrawDelay    : UInt64 := 10
  bufCooldown         : UInt64 := 0
  bufWithdrawDelay    : UInt64 := 10
  -- RewardModule params
  rewEpochSlots       : UInt64 := 32    -- MIN_EPOCH_SLOTS
  rewMinBatchQuote    : UInt64 := 100
  rewInitRateE6       : UInt64 := 1_000_000 -- 1:1 initial target/quote rate
  -- Governance & Incentives params
  govVotingPeriod     : UInt64 := 20
  incEpochLenSlots    : UInt64 := 20    -- grace = 10 slots
  incActDelayEpochs   : UInt64 := 1
  incInitMint         : UInt64 := 100_000
  incRampStep         : UInt64 := 10_000
  incTerminalMint     : UInt64 := 200_000
  -- Initial balances
  userInitQuote       : UInt64 := 60_000_000
  userInitRewTarget   : UInt64 := 50_000_000
  userInitGov         : UInt64 := 2_000_000 -- 10M total initial gov supply
  deriving Repr

def cfgForSeed2 (seed : UInt64) : SimConfig2 :=
  let v := seed.toNat % 8
  match v with
  | 0 => {} -- classic SPL quote, 2.5% Token-2022 transferFee on Rew0, 2 active AMM vaults
  | 1 => { useToken2022Quote := true, rew0TransferFeeBps := 500, v1LiqVaultMode := true,
           v0WithdrawDelay := 0, v1WithdrawDelay := 10, insWithdrawDelay := 0, maxFrontBps := 10_000 }
  | 2 => { useToken2022Quote := false, rew0TransferFeeBps := 100, tradeFeeBps := 25,
           imBps := 800, mmBps := 400, maxMoveBps := 60, v0Lockup := 5, v1Lockup := 5,
           govVotingPeriod := 16, incEpochLenSlots := 16, incActDelayEpochs := 2 }
  | 3 => { useToken2022Quote := true, rew0TransferFeeBps := 1000, rew0MaxFee := 10_000,
           fundingOn := false, imBps := 1_500, mmBps := 800, maxMoveBps := 120,
           v1LiqVaultMode := true, maxFrontBps := 0, rewMinBatchQuote := 10 }
  | 4 => { useToken2022Quote := false, rew0TransferFeeBps := 0, minMm := 1, tradeFeeBps := 30,
           imBps := 600, mmBps := 300, liqFeeBps := 25, maxMoveBps := 45, v0WithdrawDelay := 6, v1WithdrawDelay := 0,
           rewInitRateE6 := 5_000_000, incEpochLenSlots := 12, govVotingPeriod := 12 }
  | 5 => { useToken2022Quote := true, rew0TransferFeeBps := 250, tradeFeeBps := 15,
           initPrices := #[5_000_000, 100_000_000, 300_000_000],
           imBps := 1_000, mmBps := 500, maxMoveBps := 80, v0WithdrawDelay := 10, v1WithdrawDelay := 10 }
  | 6 => { useToken2022Quote := false, rew0TransferFeeBps := 500, tradeFeeBps := 20,
           v1LiqVaultMode := true, imBps := 1_200, mmBps := 600, liqFeeBps := 100,
           maxMoveBps := 80, maxFrontBps := 2_500, rewEpochSlots := 32, rewMinBatchQuote := 1 }
  | _ => { useToken2022Quote := true, rew0TransferFeeBps := 300, tradeFeeBps := 25,
           imBps := 1_200, mmBps := 600, maxMoveBps := 100, v0WithdrawDelay := 15, v1WithdrawDelay := 15,
           incEpochLenSlots := 10, govVotingPeriod := 10, incActDelayEpochs := 1 }

/-! ### All Derived Off-Curve PDAs -/

structure DerivedKeys2 where
  dexVaultPda    : Pubkey
  dexVaultBump   : UInt8
  oracPdas       : Array (Pubkey × UInt8) -- len 3
  vaultAuthPdas  : Array (Pubkey × UInt8) -- len 2
  insPoolPda     : Pubkey
  insPoolBump    : UInt8
  bufPoolPda     : Pubkey
  bufPoolBump    : UInt8
  rewAuthPdas    : Array (Pubkey × UInt8) -- len 2
  govEscAuthPda  : Pubkey
  govEscAuthBump : UInt8
  incMintAuthPda : Pubkey
  incMintAuthBump: UInt8
  -- Canonical Incentives target PDAs: 0=Vault0, 1=InsPool, 2=BufPool, 3=Vault1 (added via Gov!)
  incTargetPdas  : Array (Pubkey × UInt8)

def deriveAllKeys2 (cfg : SimConfig2) : DerivedKeys2 :=
  let (dvPda, dvBump) := findPda (u32ToLeBytes TAG_DEX_VAULT ++ pubkeyToBytes dexKey) corePid
  let oPdas := (List.range numMarkets).toArray.map fun i =>
    findPda (u32ToLeBytes Percolator.OracleAdapter.TAG_ORAC_AUTH ++ pubkeyToBytes (adpKey i)) oraclePid
  let vaPdas := (List.range numVaults).toArray.map fun v =>
    findPda (u32ToLeBytes Percolator.PercolatorVault.TAG_PV_AUTH ++ pubkeyToBytes (vaultKey v)) vaultPid
  let insSeeds :=
    u64ToLeBytes Percolator.InsuranceModule.TAG_INS_POOL ++ pubkeyToBytes (mktKey 0) ++
    u64ToLeBytes cfg.insCooldown ++
    (if cfg.insWithdrawDelay > 0 then u64ToLeBytes cfg.insWithdrawDelay else [])
  let (ipPda, ipBump) := findPda insSeeds insPid
  let bufSeeds :=
    u64ToLeBytes Percolator.InsuranceModule.TAG_BUF_POOL ++ pubkeyToBytes (mktKey 1) ++
    u64ToLeBytes cfg.bufCooldown ++
    (if cfg.bufWithdrawDelay > 0 then u64ToLeBytes cfg.bufWithdrawDelay else [])
  let (bpPda, bpBump) := findPda bufSeeds insPid
  let rewPdas := (List.range numRewards).toArray.map fun r =>
    findPda (u32ToLeBytes Percolator.RewardModule.TAG_REW_AUTH ++ pubkeyToBytes (rewCfgKey r)) rewPid
  let (gePda, geBump) :=
    findPda (u32ToLeBytes Percolator.GovernanceModule.TAG_GOV_ESCROW ++ pubkeyToBytes govRealmKey) govPid
  let (imPda, imBump) :=
    findPda (u32ToLeBytes Percolator.IncentivesModule.TAG_INC_MINT ++ pubkeyToBytes incCfgKey) incPid
  let tgtKeys : List Pubkey := [vaultKey 0, ipPda, bpPda, vaultKey 1]
  let incTPdas := tgtKeys.toArray.map fun tk =>
    findPda (u32ToLeBytes Percolator.IncentivesModule.TAG_INC_TARGET ++ pubkeyToBytes incCfgKey ++ pubkeyToBytes tk) incPid
  { dexVaultPda := dvPda, dexVaultBump := dvBump, oracPdas := oPdas,
    vaultAuthPdas := vaPdas, insPoolPda := ipPda, insPoolBump := ipBump,
    bufPoolPda := bpPda, bufPoolBump := bpBump, rewAuthPdas := rewPdas,
    govEscAuthPda := gePda, govEscAuthBump := geBump,
    incMintAuthPda := imPda, incMintAuthBump := imBump,
    incTargetPdas := incTPdas }

def incPoolPda (targetPda : Pubkey) (epoch : UInt64) : Pubkey × UInt8 :=
  findPda (u32ToLeBytes Percolator.IncentivesModule.TAG_INC_POOL ++ pubkeyToBytes targetPda ++ u64ToLeBytes epoch) incPid

def incChkPda (receiptKey : Pubkey) : Pubkey × UInt8 :=
  findPda (u32ToLeBytes Percolator.IncentivesModule.TAG_INC_CHK ++ pubkeyToBytes incCfgKey ++ pubkeyToBytes receiptKey) incPid

def incReceiptKeyFor (tIdx u : Nat) : Pubkey :=
  match tIdx with
  | 0 => vaultRecKey 0 u
  | 1 => insRecKey u
  | 2 => bufRecKey u
  | _ => vaultRecKey 1 u

/-- Precomputed 20 canonical `ReceiptCheckpoint` PDA keys (`4 targets x 5 users`),
    computed ONCE at startup instead of per-step SHA-256/Ed25519! -/
def incChkPdaTable : Array Pubkey := Id.run do
  let mut arr : Array Pubkey := #[]
  for ti in List.range 4 do
    for u in List.range numUsers do
      arr := arr.push (incChkPda (incReceiptKeyFor ti u)).1
  return arr

def fastIncChkKey (tIdx u : Nat) : Pubkey :=
  incChkPdaTable.getD (tIdx * numUsers + u) Pubkey.zero

def incAppliedPda (propKey : Pubkey) : Pubkey × UInt8 :=
  findPda (u32ToLeBytes Percolator.IncentivesModule.TAG_INC_APPLIED ++ pubkeyToBytes incCfgKey ++ pubkeyToBytes propKey) incPid

def govVoteRecPda (propKey voterKey : Pubkey) : Pubkey × UInt8 :=
  findPda (u32ToLeBytes Percolator.GovernanceModule.TAG_GOV_VOTE ++ pubkeyToBytes propKey ++ pubkeyToBytes voterKey) govPid

/-! ### SPL & Token-2022 Account Builders -/

def quoteTokProg (cfg : SimConfig2) : Pubkey :=
  if cfg.useToken2022Quote then splToken2022ProgId else splTokenProgId

/-- Classic 82B SPL Mint (or 234B Token-2022 Mint with MetadataPointer extension when `is2022 = true`). -/
def mkQuoteMintAcct (cfg : SimConfig2) (supply : UInt64) : ChainAcct :=
  if cfg.useToken2022Quote then
    -- 234B Token-2022 Mint: 82B base + pad to 165 + ACCT_TYPE_MINT(1) + TLV(ty=18 MetadataPointer, len=64)
    ⟨quoteMintKey, splToken2022ProgId, 1_000_000,
      mkBytesAt 234
        [(36, u64ToLeBytes supply), (44, [6, 1]),
         (165, [1]), (166, u16ToLeBytes 18), (168, u16ToLeBytes 64)],
      false⟩
  else
    ⟨quoteMintKey, splTokenProgId, 1_000_000,
      mkBytesAt 82 [(36, u64ToLeBytes supply), (44, [6, 1])], false⟩

/-- Classic 82B SPL Mint with optional mint authority (`mintAuth?`), zero freeze authority. -/
def mkSplMintAcct (key : Pubkey) (supply : UInt64) (mintAuth? : Option Pubkey := none) : ChainAcct :=
  let authFields : List (Nat × List UInt8) := match mintAuth? with
    | none => []
    | some a => [(0, u32ToLeBytes 1), (4, pubkeyToBytes a)]
  ⟨key, splTokenProgId, 1_000_000,
    mkBytesAt 82 (authFields ++ [(36, u64ToLeBytes supply), (44, [6, 1])]), false⟩

/-- 278B Token-2022 Mint WITH `TransferFeeConfig` (`ty = 1`, len `108`) for RewardModule 0 (`burnMode = 0`)! -/
def mkToken2022TransferFeeMint (key : Pubkey) (supply maxFee : UInt64) (bps : UInt16) : ChainAcct :=
  -- Base 82B, byte 165 = ACCT_TYPE_MINT (1), 166..168 = ty 1, 168..170 = len 108, payload at 170:
  -- older_transfer_fee at 170+72=242: [epoch=0:u64, maxFee:u64, bps:u16]
  -- newer_transfer_fee at 170+90=260: [epoch=0:u64, maxFee:u64, bps:u16]
  ⟨key, splToken2022ProgId, 1_000_000,
    mkBytesAt 278
      [(36, u64ToLeBytes supply), (44, [6, 1]),
       (165, [1]),
       (166, u16ToLeBytes LeanSVM.Token2022.ExtensionType.TransferFeeConfig),
       (168, u16ToLeBytes 108),
       (242, u64ToLeBytes 0), (250, u64ToLeBytes maxFee), (258, u16ToLeBytes bps),
       (260, u64ToLeBytes 0), (268, u64ToLeBytes maxFee), (276, u16ToLeBytes bps)],
    false⟩

/-- 165B SPL or Token-2022 base token account. -/
def mkTokAcct (key prog mint owner : Pubkey) (amt : UInt64) : ChainAcct :=
  ⟨key, prog, 1_000_000,
    mkBytesAt 165
      [(0, pubkeyToBytes mint), (32, pubkeyToBytes owner),
       (64, u64ToLeBytes amt), (108, [1])],
    false⟩

/-- 170B Token-2022 extended account with `ImmutableOwner` (`ty = 7`, len 0) for user quote accounts when `useToken2022Quote`. -/
def mkTok2022ImmAcct (key mint owner : Pubkey) (amt : UInt64) : ChainAcct :=
  ⟨key, splToken2022ProgId, 1_000_000,
    mkBytesAt 170
      [(0, pubkeyToBytes mint), (32, pubkeyToBytes owner),
       (64, u64ToLeBytes amt), (108, [1]),
       (165, [2]),
       (166, u16ToLeBytes LeanSVM.Token2022.ExtensionType.ImmutableOwner),
       (168, u16ToLeBytes 0)],
    false⟩

/-- 178B Token-2022 extended account with `TransferFeeAmount` (`ty = 2`, len 8, withheld=0) for `TransferFeeConfig` mints! -/
def mkTok2022FeeAcct (key mint owner : Pubkey) (amt : UInt64) : ChainAcct :=
  ⟨key, splToken2022ProgId, 1_000_000,
    mkBytesAt 178
      [(0, pubkeyToBytes mint), (32, pubkeyToBytes owner),
       (64, u64ToLeBytes amt), (108, [1]),
       (165, [2]),
       (166, u16ToLeBytes LeanSVM.Token2022.ExtensionType.TransferFeeAmount),
       (168, u16ToLeBytes 8),
       (170, u64ToLeBytes 0)],
    false⟩

/-- Build a genuine Pyth V2 `PriceUpdateV2` account (`expo = -6` so `rawPrice == priceE6` exact). -/
def mkPythV2Feed (idx : Nat) (priceE6 confE6 pubTs postSlot : UInt64) : ChainAcct :=
  let neg6 : UInt32 := (0 : UInt32) - 6
  ⟨feedKey idx, feedProg, 1_000_000,
    mkBytesAt Percolator.OracleAdapter.PythOff.minSize.toNat
      [(0, u64ToLeBytes Percolator.OracleAdapter.DISC_PYTH_V2),
       (Percolator.OracleAdapter.PythOff.verLevel.toNat, [1]),
       (Percolator.OracleAdapter.PythOff.feedId.toNat, pubkeyToBytes (feedIdKey idx)),
       (Percolator.OracleAdapter.PythOff.price.toNat, u64ToLeBytes priceE6),
       (Percolator.OracleAdapter.PythOff.conf.toNat, u64ToLeBytes confE6),
       (Percolator.OracleAdapter.PythOff.expo.toNat, u32ToLeBytes neg6),
       (Percolator.OracleAdapter.PythOff.publishTime.toNat, u64ToLeBytes pubTs),
       (Percolator.OracleAdapter.PythOff.postedSlot.toNat, u64ToLeBytes postSlot)],
    false⟩

/-! ### Simulation State & Dynamic Registry Tracking -/

structure SimState2 where
  cfg               : SimConfig2
  keys              : DerivedKeys2
  acctMap           : Std.HashMap Pubkey ChainAcct
  chain             : Chain
  totalQuoteSupply  : UInt64
  initRewTargetSup  : Array UInt64 -- len 2
  initGovSupply     : UInt64
  feedPrices        : Array UInt64
  feedConfs         : Array UInt64
  vaultDeadSh       : Array UInt64 := #[0, 0]
  insDeadSh         : UInt64 := 0
  bufDeadSh         : UInt64 := 0
  -- Dynamic tracking of created accounts (strictly via real instructions) for invariant checks & drain
  rewNextEpochId    : Array Nat := #[1, 1] -- next fresh epoch account id to allocate
  rewEpochs         : Array (List Nat) := #[ [], [] ] -- all epoch IDs created for r=0,1
  rewOpenBidders    : Array (List (Nat × Nat)) := #[ [], [] ] -- (epId, userIdx) pairs with active BidReceipts
  govNextPropId     : Nat := 0
  govProps          : List Nat := [] -- all created proposal indices
  govVotePairs      : List (Nat × Nat × Pubkey) := [] -- (propIdx, userIdx, voteRecPda)
  incOpenPools      : List (Nat × UInt64 × Pubkey) := [] -- (targetIdx 0..3, epoch, poolPda)
  incCheckpoints    : List (Nat × Nat) := [] -- (targetIdx 0..3, userIdx)
  incAppliedProps   : List (Nat × Pubkey) := [] -- (propIdx, appliedPda)
  stepCount         : Nat := 0

def setSimAcct2 (st : SimState2) (a : ChainAcct) : SimState2 :=
  let m' := st.acctMap.insert a.key a
  { st with acctMap := m', chain := chainOfMap st.chain.slot st.chain.unixTimestamp m' }

def runSimTx2 (st : SimState2) (progId : Pubkey) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) : UInt64 × SimState2 :=
  let (rc, m', ch') := execTxMap st.acctMap st.chain progId metas signers ix
  (rc, { st with acctMap := m', chain := ch', stepCount := st.stepCount + 1 })

/-! ### Account State Readers (All 10 Programs) -/

def readDex? (ch : Chain) : Option Dex :=
  match ch.accts dexKey with
  | some a => if a.data.size == Dex.size.toNat then some (Dex.readBytes a.data) else none
  | none => none

def readMkt? (ch : Chain) (i : Nat) : Option Market :=
  match ch.accts (mktKey i) with
  | some a =>
    if a.data.size == Market.size.toNat && byteArrayReadU32 a.data 0 == MAGIC_MARKET then
      some (Market.readBytes a.data)
    else none
  | none => none

def readPflHdr? (ch : Chain) (k : Pubkey) : Option PortfolioHeader :=
  match ch.accts k with
  | some a =>
    if a.data.size == PflOff.size.toNat && byteArrayReadU32 a.data 0 == MAGIC_PORTFOLIO then
      some (PortfolioHeader.readBytes a.data)
    else none
  | none => none

def readPflLegs (ch : Chain) (k : Pubkey) : List Leg :=
  match ch.accts k with
  | some a =>
    if a.data.size == PflOff.size.toNat && byteArrayReadU32 a.data 0 == MAGIC_PORTFOLIO then
      (List.range MAX_LEGS.toNat).map fun j =>
        let off := PflOff.headerSize.toNat + j * Leg.size.toNat
        Leg.readBytes (a.data.extract off (off + Leg.size.toNat))
    else []
  | none => []

def readSplAmt (ch : Chain) (k : Pubkey) : UInt64 :=
  match ch.accts k with
  | some a => if a.data.size >= 165 then a.splAmount else 0
  | none => 0

def readMintSupply (ch : Chain) (k : Pubkey) : UInt64 :=
  match ch.accts k with
  | some a => if a.data.size >= 82 then byteArrayReadU64 a.data 36 else 0
  | none => 0

def readWithheldFee (ch : Chain) (k : Pubkey) : UInt64 :=
  match ch.accts k with
  | some a => if a.data.size >= 178 && byteArrayRead a.data 165 == 2 then byteArrayReadU64 a.data 170 else 0
  | none => 0

def readVaultU64 (ch : Chain) (v : Nat) (off : UInt64) : UInt64 :=
  match ch.accts (vaultKey v) with
  | some a => byteArrayReadU64 a.data off.toNat
  | none => 0

def readVaultRec? (ch : Chain) (v u : Nat) : Option ByteArray :=
  match ch.accts (vaultRecKey v u) with
  | some a =>
    if a.data.size == Percolator.PercolatorVault.PvRecOff.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.PercolatorVault.MAGIC_PVREC then
      some a.data
    else none
  | none => none

def readInsPoolU64 (ch : Chain) (k : Pubkey) (off : UInt64) : UInt64 :=
  match ch.accts k with
  | some a => byteArrayReadU64 a.data off.toNat
  | none => 0

def readInsRec? (ch : Chain) (k : Pubkey) : Option ByteArray :=
  match ch.accts k with
  | some a =>
    if a.data.size == Percolator.InsuranceModule.InsRecOff.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.InsuranceModule.MAGIC_INS_RECPT then
      some a.data
    else none
  | none => none

def readRewCfgU64 (ch : Chain) (r : Nat) (off : UInt64) : UInt64 :=
  match ch.accts (rewCfgKey r) with
  | some a => byteArrayReadU64 a.data off.toNat
  | none => 0

def readRewEpoch? (ch : Chain) (r epId : Nat) : Option ByteArray :=
  match ch.accts (rewEpochKey r epId) with
  | some a =>
    if a.data.size == Percolator.RewardModule.EpochOff.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.RewardModule.MAGIC_EPOCH then
      some a.data
    else none
  | none => none

def readRewBid? (ch : Chain) (r epId u : Nat) : Option ByteArray :=
  match ch.accts (rewBidRecKey r epId u) with
  | some a =>
    if a.data.size == Percolator.RewardModule.BidOff.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.RewardModule.MAGIC_BID then
      some a.data
    else none
  | none => none

def readGovRealm? (ch : Chain) : Option Percolator.GovernanceModule.GovRealm :=
  match ch.accts govRealmKey with
  | some a =>
    if a.data.size == Percolator.GovernanceModule.GovRealm.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.GovernanceModule.GOV_REALM_MAGIC then
      some (Percolator.GovernanceModule.GovRealm.readBytes a.data)
    else none
  | none => none

def readGovEscrow? (ch : Chain) (u : Nat) : Option Percolator.GovernanceModule.VoteEscrow :=
  match ch.accts (govEscrowKey u) with
  | some a =>
    if a.data.size == Percolator.GovernanceModule.VoteEscrow.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.GovernanceModule.GOV_ESCROW_MAGIC then
      some (Percolator.GovernanceModule.VoteEscrow.readBytes a.data)
    else none
  | none => none

def readGovProp? (ch : Chain) (pid : Nat) : Option Percolator.GovernanceModule.GovProposal :=
  match ch.accts (govPropKey pid) with
  | some a =>
    if a.data.size == Percolator.GovernanceModule.GovProposal.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.GovernanceModule.GOV_PROP_MAGIC then
      some (Percolator.GovernanceModule.GovProposal.readBytes a.data)
    else none
  | none => none

def readGovVoteRec? (ch : Chain) (pid u : Nat) : Option Percolator.GovernanceModule.VoteRecord :=
  let (vk, _) := govVoteRecPda (govPropKey pid) (userKey u)
  match ch.accts vk with
  | some a =>
    if a.data.size == Percolator.GovernanceModule.VoteRecord.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.GovernanceModule.GOV_VOTE_MAGIC then
      some (Percolator.GovernanceModule.VoteRecord.readBytes a.data)
    else none
  | none => none

def readIncCfg? (ch : Chain) : Option Percolator.IncentivesModule.IncentiveConfig :=
  match ch.accts incCfgKey with
  | some a =>
    if a.data.size == Percolator.IncentivesModule.IncentiveConfig.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.IncentivesModule.INC_CFG_MAGIC then
      some (Percolator.IncentivesModule.IncentiveConfig.readBytes a.data)
    else none
  | none => none

def readIncTarget? (ch : Chain) (keys : DerivedKeys2) (tIdx : Nat) :
    Option Percolator.IncentivesModule.IncentiveTarget :=
  let (tk, _) := keys.incTargetPdas.getD tIdx (Pubkey.zero, 255)
  match ch.accts tk with
  | some a =>
    if a.data.size == Percolator.IncentivesModule.IncentiveTarget.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.IncentivesModule.INC_TARGET_MAGIC then
      some (Percolator.IncentivesModule.IncentiveTarget.readBytes a.data)
    else none
  | none => none

def readIncPoolByKey? (ch : Chain) (pk : Pubkey) :
    Option Percolator.IncentivesModule.EpochPool :=
  match ch.accts pk with
  | some a =>
    if a.data.size == Percolator.IncentivesModule.EpochPool.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.IncentivesModule.INC_POOL_MAGIC then
      some (Percolator.IncentivesModule.EpochPool.readBytes a.data)
    else none
  | none => none

def readIncChk? (ch : Chain) (tIdx u : Nat) : Option Percolator.IncentivesModule.ReceiptCheckpoint :=
  let ck := fastIncChkKey tIdx u
  match ch.accts ck with
  | some a =>
    if a.data.size == Percolator.IncentivesModule.ReceiptCheckpoint.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.IncentivesModule.INC_CHK_MAGIC then
      some (Percolator.IncentivesModule.ReceiptCheckpoint.readBytes a.data)
    else none
  | none => none

def readIncAppliedByKey? (ch : Chain) (ak : Pubkey) : Option Percolator.IncentivesModule.AppliedProposal :=
  match ch.accts ak with
  | some a =>
    if a.data.size == Percolator.IncentivesModule.AppliedProposal.size.toNat &&
       byteArrayReadU32 a.data 0 == Percolator.IncentivesModule.INC_APPLIED_MAGIC then
      some (Percolator.IncentivesModule.AppliedProposal.readBytes a.data)
    else none
  | none => none

def readIncApplied? (ch : Chain) (pid : Nat) : Option Percolator.IncentivesModule.AppliedProposal :=
  let (ak, _) := incAppliedPda (govPropKey pid)
  readIncAppliedByKey? ch ak

/-! ### Pure-Genesis Initialization (100% Real Instructions Across All 10 Programs) -/

def initGenesis2 (cfg : SimConfig2) : Except String SimState2 := do
  let keys := deriveAllKeys2 cfg
  let initSlot : UInt64 := 100
  let initTs   : UInt64 := 1_700_000_000
  let qProg := quoteTokProg cfg
  let totQuoteSup := cfg.userInitQuote * UInt64.ofNat numUsers
  let totRewSup := cfg.userInitRewTarget * UInt64.ofNat numUsers
  let totGovSup := cfg.userInitGov * UInt64.ofNat numUsers

  -- 1. Pre-genesis accounts (only blank program-owned buffers, wallets, mints/toks, feeds, executables)
  let execAccts : List ChainAcct :=
    (allLinkedProgs ++ [splTokenProgId, splToken2022ProgId, Pubkey.zero]).map fun k =>
      ⟨k, Pubkey.zero, 1, ByteArray.empty, true⟩

  let (va0, _) := keys.vaultAuthPdas.getD 0 (Pubkey.zero, 255)
  let (va1, _) := keys.vaultAuthPdas.getD 1 (Pubkey.zero, 255)
  let (ra0, _) := keys.rewAuthPdas.getD 0 (Pubkey.zero, 255)
  let (ra1, _) := keys.rewAuthPdas.getD 1 (Pubkey.zero, 255)
  let (it0, _) := keys.incTargetPdas.getD 0 (Pubkey.zero, 255)
  let (it1, _) := keys.incTargetPdas.getD 1 (Pubkey.zero, 255)
  let (it2, _) := keys.incTargetPdas.getD 2 (Pubkey.zero, 255)

  let blankProtoAccts : List ChainAcct := [
    ⟨adminKey, Pubkey.zero, 500_000_000_000, ByteArray.empty, false⟩,
    mkQuoteMintAcct cfg totQuoteSup,
    mkSplMintAcct govMintKey totGovSup (some keys.incMintAuthPda),
    mkToken2022TransferFeeMint (rewTargetMintKey 0) totRewSup cfg.rew0MaxFee cfg.rew0TransferFeeBps,
    mkSplMintAcct (rewTargetMintKey 1) totRewSup none,
    ⟨dexKey, corePid, 2_000_000, ⟨Array.replicate Dex.size.toNat 0⟩, false⟩,
    -- PDAs created via SystemProgram CPIs start as 0-byte System-owned accounts
    ⟨keys.dexVaultPda, Pubkey.zero, 0, ByteArray.empty, false⟩,
    ⟨keys.insPoolPda, Pubkey.zero, 0, ByteArray.empty, false⟩,
    ⟨keys.bufPoolPda, Pubkey.zero, 0, ByteArray.empty, false⟩,
    -- Vault 0 & Vault 1 (sharing ONE Dex!)
    ⟨va0, Pubkey.zero, 1, ByteArray.empty, false⟩,
    ⟨va1, Pubkey.zero, 1, ByteArray.empty, false⟩,
    ⟨vaultKey 0, vaultPid, 2_000_000, ⟨Array.replicate Percolator.PercolatorVault.PvOff.size.toNat 0⟩, false⟩,
    ⟨vaultKey 1, vaultPid, 2_000_000, ⟨Array.replicate Percolator.PercolatorVault.PvOff.size.toNat 0⟩, false⟩,
    ⟨vaultPflKey 0, corePid, 2_000_000, ⟨Array.replicate PflOff.size.toNat 0⟩, false⟩,
    ⟨vaultPflKey 1, corePid, 2_000_000, ⟨Array.replicate PflOff.size.toNat 0⟩, false⟩,
    mkTokAcct (vaultFeeTokKey 0) qProg quoteMintKey va0 0,
    mkTokAcct (vaultFeeTokKey 1) qProg quoteMintKey va1 0,
    ⟨ammCtxKey 0, ammPid, 2_000_000, ⟨Array.replicate Percolator.OracleAmmMatcher.AmmOff.size.toNat 0⟩, false⟩,
    ⟨ammCtxKey 1, ammPid, 2_000_000, ⟨Array.replicate Percolator.OracleAmmMatcher.AmmOff.size.toNat 0⟩, false⟩,
    -- PropAmm & LimitMatcher contexts
    ⟨propCtxKey, propPid, 2_000_000, ⟨Array.replicate Percolator.Matcher.PropOff.size.toNat 0⟩, false⟩,
    ⟨limitCtxKey, limitPid, 2_000_000, ⟨Array.replicate Percolator.LimitMatcher.BookOff.size.toNat 0⟩, false⟩,
    -- RewardModule 0 (Token-2022 w/ TransferFeeConfig, burnMode=0) & RewardModule 1 (SPL, burnMode=1)
    ⟨ra0, Pubkey.zero, 1, ByteArray.empty, false⟩,
    ⟨ra1, Pubkey.zero, 1, ByteArray.empty, false⟩,
    ⟨rewCfgKey 0, rewPid, 2_000_000, ⟨Array.replicate Percolator.RewardModule.RewOff.size.toNat 0⟩, false⟩,
    ⟨rewCfgKey 1, rewPid, 2_000_000, ⟨Array.replicate Percolator.RewardModule.RewOff.size.toNat 0⟩, false⟩,
    mkTokAcct (rewQuoteVaultKey 0) qProg quoteMintKey ra0 0,
    mkTokAcct (rewQuoteVaultKey 1) qProg quoteMintKey ra1 0,
    mkTok2022FeeAcct (rewTargetEscKey 0) (rewTargetMintKey 0) ra0 0,
    mkTokAcct (rewTargetEscKey 1) splTokenProgId (rewTargetMintKey 1) ra1 0,
    mkTokAcct (rewBurnSinkKey 1) splTokenProgId (rewTargetMintKey 1) ra1 0,
    -- GovernanceModule
    ⟨keys.govEscAuthPda, Pubkey.zero, 1, ByteArray.empty, false⟩,
    ⟨govRealmKey, govPid, 2_000_000, ⟨Array.replicate Percolator.GovernanceModule.GovRealm.size.toNat 0⟩, false⟩,
    mkTokAcct govEscrowVaultKey splTokenProgId govMintKey keys.govEscAuthPda 0,
    -- IncentivesModule + 3 genesis target PDAs (allocated via AllocRecord or blank owned? Wait: Op 5 AllocRecord!)
    ⟨keys.incMintAuthPda, Pubkey.zero, 1, ByteArray.empty, false⟩,
    ⟨incCfgKey, incPid, 2_000_000, ⟨Array.replicate Percolator.IncentivesModule.IncentiveConfig.size.toNat 0⟩, false⟩,
    ⟨it0, Pubkey.zero, 0, ByteArray.empty, false⟩,
    ⟨it1, Pubkey.zero, 0, ByteArray.empty, false⟩,
    ⟨it2, Pubkey.zero, 0, ByteArray.empty, false⟩
  ]

  let mktAccts : List ChainAcct := (List.range numMarkets).flatMap fun i =>
    let p0 := cfg.initPrices.getD i 100_000_000
    let conf0 := p0 / 1_000
    let (oPda, _) := keys.oracPdas.getD i (Pubkey.zero, 255)
    [ ⟨mktKey i, corePid, 2_000_000, ⟨Array.replicate Market.size.toNat 0⟩, false⟩,
      ⟨adpKey i, oraclePid, 2_000_000, ⟨Array.replicate Percolator.OracleAdapter.AdpOff.size.toNat 0⟩, false⟩,
      ⟨oPda, Pubkey.zero, 1, ByteArray.empty, false⟩,
      mkPythV2Feed i p0 conf0 initTs initSlot ]

  let userAccts : List ChainAcct := (List.range numUsers).flatMap fun u =>
    let qTok :=
      if cfg.useToken2022Quote then mkTok2022ImmAcct (userQuoteTokKey u) quoteMintKey (userKey u) cfg.userInitQuote
      else mkTokAcct (userQuoteTokKey u) splTokenProgId quoteMintKey (userKey u) cfg.userInitQuote
    [ ⟨userKey u, Pubkey.zero, 50_000_000_000, ByteArray.empty, false⟩,
      qTok,
      ⟨userPflKey u, corePid, 2_000_000, ⟨Array.replicate PflOff.size.toNat 0⟩, false⟩,
      ⟨vaultRecKey 0 u, vaultPid, 2_000_000, ⟨Array.replicate Percolator.PercolatorVault.PvRecOff.size.toNat 0⟩, false⟩,
      ⟨vaultRecKey 1 u, vaultPid, 2_000_000, ⟨Array.replicate Percolator.PercolatorVault.PvRecOff.size.toNat 0⟩, false⟩,
      ⟨insRecKey u, insPid, 2_000_000, ⟨Array.replicate Percolator.InsuranceModule.InsRecOff.size.toNat 0⟩, false⟩,
      ⟨bufRecKey u, insPid, 2_000_000, ⟨Array.replicate Percolator.InsuranceModule.InsRecOff.size.toNat 0⟩, false⟩,
      mkTok2022FeeAcct (userRewTokKey 0 u) (rewTargetMintKey 0) (userKey u) cfg.userInitRewTarget,
      mkTokAcct (userRewTokKey 1 u) splTokenProgId (rewTargetMintKey 1) (userKey u) cfg.userInitRewTarget,
      mkTokAcct (userGovTokKey u) splTokenProgId govMintKey (userKey u) cfg.userInitGov,
      ⟨govEscrowKey u, govPid, 2_000_000, ⟨Array.replicate Percolator.GovernanceModule.VoteEscrow.size.toNat 0⟩, false⟩ ]

  let allInitAccts := execAccts ++ blankProtoAccts ++ mktAccts ++ userAccts
  let mut acctMap : Std.HashMap Pubkey ChainAcct :=
    allInitAccts.foldl (fun acc a => acc.insert a.key a) {}
  let mut ch := chainOfMap initSlot initTs acctMap

  -- 2. Core::InitDex (classic SPL OR Token-2022 collateral mint!)
  let initDexIx : ByteArray :=
    ⟨#[IxOp.initDex, keys.dexVaultBump, 6, 0] ++ (u64ToLeBytes 2_039_280).toArray⟩
  let (rc, m1, ch1) := execTxMap acctMap ch corePid
    [⟨dexKey, true⟩, ⟨adminKey, true⟩, ⟨quoteMintKey, false⟩, ⟨keys.dexVaultPda, true⟩,
     ⟨qProg, false⟩, ⟨Pubkey.zero, false⟩]
    [adminKey] initDexIx
  if rc != 0 then throw s!"genesis InitDex failed rc={rc}"
  acctMap := m1; ch := ch1

  -- 3. Core::CreateMarket x 3 (mkt 0 -> insPool + rewAuth0; mkt 1 -> bufPool + rewAuth1; mkt 2 -> clean)
  let fundCfg : UInt64 :=
    if cfg.fundingOn then ((200 : UInt64) <<< 48) ||| ((50 : UInt64) <<< 32) ||| ((100 : UInt64) <<< 16) ||| 10
    else 0
  for i in List.range numMarkets do
    let p0 := cfg.initPrices.getD i 100_000_000
    let (oPda, _) := keys.oracPdas.getD i (Pubkey.zero, 255)
    let insAuth := if i == 0 then keys.insPoolPda else Pubkey.zero
    let bufAuth := if i == 1 then keys.bufPoolPda else Pubkey.zero
    let rewAuth := if i == 0 then ra0 else if i == 1 then ra1 else Pubkey.zero
    let mktFeeBps := if i < 2 then cfg.tradeFeeBps else 0
    let cmIx : ByteArray := mkBytesAt 187
      [(0, [IxOp.createMarket]),
       (1, u64ToLeBytes p0),
       (9, u64ToLeBytes cfg.imBps),
       (17, u64ToLeBytes cfg.mmBps),
       (25, u64ToLeBytes cfg.liqFeeBps),
       (33, u64ToLeBytes mktFeeBps),
       (41, u64ToLeBytes cfg.maxMoveBps),
       (49, u64ToLeBytes cfg.maxOi),
       (57, u64ToLeBytes cfg.exitWindow),
       (65, u64ToLeBytes cfg.maxStaleness),
       (73, u64ToLeBytes cfg.minMm),
       (81, pubkeyToBytes rewAuth),
       (113, u64ToLeBytes fundCfg),
       (121, [cfg.maxFrontBps.toUInt8, (cfg.maxFrontBps >>> 8).toUInt8]),
       (123, pubkeyToBytes insAuth),
       (155, pubkeyToBytes bufAuth)]
    let (rc, m', ch') := execTxMap acctMap ch corePid
      [⟨dexKey, true⟩, ⟨mktKey i, true⟩, ⟨quoteMintKey, false⟩, ⟨oPda, false⟩]
      [] cmIx
    if rc != 0 then throw s!"genesis CreateMarket[{i}] failed rc={rc}"
    acctMap := m'; ch := ch'

  -- 4. OracleAdapter::InitAdapter x 3
  for i in List.range numMarkets do
    let (_, oBump) := keys.oracPdas.getD i (Pubkey.zero, 255)
    let adpIx : ByteArray := mkBytesAt 60
      [(0, [0, oBump, Percolator.OracleAdapter.FEED_PYTH_V2, 0]),
       (4, u64ToLeBytes 120),
       (12, u64ToLeBytes 500),
       (20, u64ToLeBytes 25),
       (28, pubkeyToBytes (feedIdKey i))]
    let (rc, m', ch') := execTxMap acctMap ch oraclePid
      [⟨adpKey i, true⟩, ⟨adminKey, false⟩, ⟨corePid, false⟩, ⟨mktKey i, false⟩, ⟨feedKey i, false⟩]
      [adpKey i] adpIx
    if rc != 0 then throw s!"genesis InitAdapter[{i}] failed rc={rc}"
    acctMap := m'; ch := ch'

  -- 5. InsuranceModule::InitPool x 2 (ins on mkt 0, buf on mkt 1)
  let mkInitPoolIx (bump kind : UInt8) (cd delay : UInt64) : ByteArray :=
    mkBytesAt 27
      [(0, [0, bump]), (2, u64ToLeBytes cd), (10, u64ToLeBytes 2_100_000),
       (18, u64ToLeBytes delay), (26, [kind])]
  let (rc, m2, ch2) := execTxMap acctMap ch insPid
    [⟨keys.insPoolPda, true⟩, ⟨adminKey, true⟩, ⟨mktKey 0, false⟩, ⟨dexKey, false⟩,
     ⟨quoteMintKey, false⟩, ⟨corePid, false⟩, ⟨Pubkey.zero, false⟩]
    [adminKey] (mkInitPoolIx keys.insPoolBump 0 cfg.insCooldown cfg.insWithdrawDelay)
  if rc != 0 then throw s!"genesis InitPool(ins) failed rc={rc}"
  acctMap := m2; ch := ch2

  let (rc, m3, ch3) := execTxMap acctMap ch insPid
    [⟨keys.bufPoolPda, true⟩, ⟨adminKey, true⟩, ⟨mktKey 1, false⟩, ⟨dexKey, false⟩,
     ⟨quoteMintKey, false⟩, ⟨corePid, false⟩, ⟨Pubkey.zero, false⟩]
    [adminKey] (mkInitPoolIx keys.bufPoolBump 1 cfg.bufCooldown cfg.bufWithdrawDelay)
  if rc != 0 then throw s!"genesis InitPool(buf) failed rc={rc}"
  acctMap := m3; ch := ch3

  -- 6. PercolatorVault::InitVault x 2 + OracleAmmMatcher::InitOracleAmm x 2 + SetVaultMatcher x 2
  -- Vault 0: markets [1, 2]; Vault 1: markets [1, 2, 3] (sharing ONE Dex!)
  for v in List.range numVaults do
    let (vAuth, vBump) := keys.vaultAuthPdas.getD v (Pubkey.zero, 255)
    let lockup := if v == 0 then cfg.v0Lockup else cfg.v1Lockup
    let delay  := if v == 0 then cfg.v0WithdrawDelay else cfg.v1WithdrawDelay
    let nMkts : UInt8 := if v == 0 then 2 else 3
    let initVaultIx : ByteArray :=
      if v == 0 then
        mkBytesAt 52
          [(0, [0, vBump, 2, 0]), (4, u64ToLeBytes lockup), (12, u64ToLeBytes 0),
           (20, u64ToLeBytes cfg.vaultMinDep), (28, u64ToLeBytes 1), (36, u64ToLeBytes 2),
           (44, u64ToLeBytes delay)]
      else
        mkBytesAt 60
          [(0, [0, vBump, 3, 0]), (4, u64ToLeBytes lockup), (12, u64ToLeBytes 0),
           (20, u64ToLeBytes cfg.vaultMinDep), (28, u64ToLeBytes 1), (36, u64ToLeBytes 2),
           (44, u64ToLeBytes 3), (52, u64ToLeBytes delay)]
    let (rc, mv, chv) := execTxMap acctMap ch vaultPid
      [⟨vaultKey v, true⟩, ⟨adminKey, true⟩, ⟨dexKey, true⟩, ⟨vaultPflKey v, true⟩,
       ⟨vAuth, false⟩, ⟨vaultFeeTokKey v, false⟩, ⟨corePid, false⟩, ⟨ammPid, false⟩]
      [vaultKey v, adminKey] initVaultIx
    if rc != 0 then throw s!"genesis InitVault[{v}] failed rc={rc}"
    acctMap := mv; ch := chv

    let ammPaused : UInt8 := if v == 1 && cfg.v1LiqVaultMode then 1 else 0
    let descCount := nMkts.toNat
    let ammIxLen := 64 + descCount * 80 + 8
    let baseFields : List (Nat × List UInt8) :=
      [(0, [0, ammPaused, nMkts, 0]),
       (4, u64ToLeBytes (if v == 0 then 50 else 35)),
       (12, u64ToLeBytes 20), (20, u64ToLeBytes 30), (28, u64ToLeBytes 30),
       (36, u64ToLeBytes 10_000), (44, u64ToLeBytes 10_000),
       (52, [20, 0]), (54, [30, 0]), (56, [50, 0]), (58, [25, 0]), (60, [50, 0]), (62, [100, 0])]
    let descFields : List (Nat × List UInt8) := (List.range descCount).flatMap fun j =>
      let off := 64 + j * 80
      [(off, [Percolator.OracleAdapter.FEED_PYTH_V2, 1, 1, 0]),
       (off + 8, u64ToLeBytes (UInt64.ofNat (j + 1))),
       (off + 16, u64ToLeBytes 5_000_000),
       (off + 24, u64ToLeBytes 1_000_000),
       (off + 32, u64ToLeBytes 120),
       (off + 40, u64ToLeBytes 500),
       (off + 48, pubkeyToBytes (feedIdKey j))]
    let initAmmIx := mkBytesAt ammIxLen (baseFields ++ descFields ++ [(64 + descCount * 80, u64ToLeBytes cfg.ammCooldown)])
    let mktTriples : List TxAccMeta := (List.range descCount).flatMap fun j =>
      [⟨feedKey j, false⟩, ⟨mktKey j, false⟩, ⟨adpKey j, false⟩]
    let (rc, ma, cha) := execTxMap acctMap ch ammPid
      ([⟨ammCtxKey v, true⟩, ⟨vaultPflKey v, false⟩, ⟨corePid, false⟩] ++ mktTriples)
      [ammCtxKey v] initAmmIx
    if rc != 0 then throw s!"genesis InitOracleAmm[{v}] failed rc={rc}"
    acctMap := ma; ch := cha

    let (rc, ms, chs) := execTxMap acctMap ch vaultPid
      [⟨vaultKey v, true⟩, ⟨adminKey, false⟩, ⟨vaultPflKey v, true⟩,
       ⟨vAuth, false⟩, ⟨corePid, false⟩, ⟨ammCtxKey v, false⟩]
      [vaultKey v] ⟨#[1]⟩
    if rc != 0 then throw s!"genesis SetVaultMatcher[{v}] failed rc={rc}"
    acctMap := ms; ch := chs

  -- 7. Core::InitPortfolio x 5 users
  for u in List.range numUsers do
    let (rc, m', ch') := execTxMap acctMap ch corePid
      [⟨dexKey, false⟩, ⟨userPflKey u, true⟩, ⟨userKey u, false⟩]
      [userKey u] ⟨#[IxOp.initPortfolio]⟩
    if rc != 0 then throw s!"genesis InitPortfolio[{u}] failed rc={rc}"
    acctMap := m'; ch := ch'

  -- 8. PropAmm::InitPropAmm (User 0, markets [1, 2, 3]) + Core::SetPortfolioMatcher(User 0)
  let initPropIx : ByteArray := mkBytesAt (28 + 3 * 8)
    [(0, [0, 0, 3, 0]), -- op=0, paused=0, nAllowed=3
     (4, u64ToLeBytes 30), (12, u64ToLeBytes 20), (20, u64ToLeBytes 1_000_000),
     (28, u64ToLeBytes 1), (36, u64ToLeBytes 2), (44, u64ToLeBytes 3)]
  let (rc, mp, chp) := execTxMap acctMap ch propPid
    [⟨propCtxKey, true⟩, ⟨userKey 0, false⟩] [propCtxKey, userKey 0] initPropIx
  if rc != 0 then throw s!"genesis InitPropAmm failed rc={rc}"
  acctMap := mp; ch := chp

  let (rc, mp2, chp2) := execTxMap acctMap ch corePid
    [⟨userPflKey 0, true⟩, ⟨userKey 0, false⟩, ⟨propCtxKey, false⟩]
    [userKey 0] ⟨#[IxOp.setPortfolioMatcher]⟩
  if rc != 0 then throw s!"genesis SetPortfolioMatcher(PropAmm) failed rc={rc}"
  acctMap := mp2; ch := chp2

  -- 9. LimitMatcher::InitBook (User 1) + Core::SetPortfolioMatcher(User 1)
  let (rc, ml, chl) := execTxMap acctMap ch limitPid
    [⟨limitCtxKey, true⟩, ⟨userKey 1, false⟩, ⟨corePid, false⟩, ⟨dexKey, false⟩]
    [limitCtxKey, userKey 1] ⟨#[0]⟩
  if rc != 0 then throw s!"genesis InitBook(LimitMatcher) failed rc={rc}"
  acctMap := ml; ch := chl

  let (rc, ml2, chl2) := execTxMap acctMap ch corePid
    [⟨userPflKey 1, true⟩, ⟨userKey 1, false⟩, ⟨limitCtxKey, false⟩]
    [userKey 1] ⟨#[IxOp.setPortfolioMatcher]⟩
  if rc != 0 then throw s!"genesis SetPortfolioMatcher(LimitMatcher) failed rc={rc}"
  acctMap := ml2; ch := chl2

  -- 10. RewardModule::InitReward x 2 (r=0: burnMode=0 Token-2022 TransferFee; r=1: burnMode=1 SPL dead-sink)
  for r in List.range numRewards do
    let (rAuth, rBump) := keys.rewAuthPdas.getD r (Pubkey.zero, 255)
    let burnMode : UInt8 := if r == 0 then 0 else 1
    let tProg := if r == 0 then splToken2022ProgId else splTokenProgId
    let initRewIx : ByteArray := mkBytesAt 28
      [(0, [0, rBump, burnMode, 0]),
       (4, u64ToLeBytes cfg.rewEpochSlots),
       (12, u64ToLeBytes cfg.rewMinBatchQuote),
       (20, u64ToLeBytes cfg.rewInitRateE6)]
    let baseMetas : List TxAccMeta :=
      [⟨rewCfgKey r, true⟩, ⟨adminKey, false⟩, ⟨corePid, false⟩, ⟨dexKey, false⟩,
       ⟨mktKey r, false⟩, ⟨rAuth, false⟩, ⟨quoteMintKey, false⟩, ⟨rewQuoteVaultKey r, false⟩,
       ⟨qProg, false⟩, ⟨rewTargetMintKey r, false⟩, ⟨rewTargetEscKey r, false⟩, ⟨tProg, false⟩]
    let metas := if burnMode == 1 then baseMetas ++ [⟨rewBurnSinkKey r, false⟩] else baseMetas
    let (rc, mr, chr) := execTxMap acctMap ch rewPid metas [rewCfgKey r] initRewIx
    if rc != 0 then throw s!"genesis InitReward[{r}] failed rc={rc}"
    acctMap := mr; ch := chr

  -- 11. GovernanceModule::InitGovRealm
  let initGovIx : ByteArray := mkBytesAt 9 [(0, [0]), (1, u64ToLeBytes cfg.govVotingPeriod)]
  let (rc, mg, chg) := execTxMap acctMap ch govPid
    [⟨govRealmKey, true⟩, ⟨govMintKey, false⟩, ⟨govEscrowVaultKey, false⟩, ⟨splTokenProgId, false⟩]
    [govRealmKey] initGovIx
  if rc != 0 then throw s!"genesis InitGovRealm failed rc={rc}"
  acctMap := mg; ch := chg

  -- 12. IncentivesModule::AllocRecord (kind=3) x 3 genesis targets + InitWithGenesisTargets
  let genTargets : List (Nat × UInt8 × Pubkey × Pubkey × UInt64) := [
    (0, 0, vaultKey 0, vaultPid, 4_000),
    (1, 1, keys.insPoolPda, insPid, 3_000),
    (2, 2, keys.bufPoolPda, insPid, 2_000)
  ]
  for (ti, _, tKey, _, _) in genTargets do
    let (tPda, _) := keys.incTargetPdas.getD ti (Pubkey.zero, 255)
    let allocIx : ByteArray := mkBytesAt 74
      [(0, [5, 3]), (2, u64ToLeBytes 2_000_000),
       (10, pubkeyToBytes incCfgKey), (42, pubkeyToBytes tKey)]
    let (rc, ma, cha) := execTxMap acctMap ch incPid
      [⟨adminKey, true⟩, ⟨tPda, true⟩, ⟨Pubkey.zero, false⟩] [adminKey] allocIx
    if rc != 0 then throw s!"genesis AllocRecord(incTarget[{ti}]) failed rc={rc}"
    acctMap := ma; ch := cha

  let initIncEntries : List (Nat × List UInt8) := genTargets.flatMap fun (ti, kind, tKey, rProg, w) =>
    let off := 114 + ti * 73
    [(off, [kind]), (off + 1, pubkeyToBytes tKey), (off + 33, pubkeyToBytes rProg), (off + 65, u64ToLeBytes w)]
  let initIncIx : ByteArray := mkBytesAt (114 + 3 * 73)
    ([(0, [0]),
      (1, u64ToLeBytes cfg.incInitMint),
      (9, u64ToLeBytes cfg.incRampStep),
      (17, u64ToLeBytes cfg.incTerminalMint),
      (25, u64ToLeBytes cfg.incEpochLenSlots),
      (33, u64ToLeBytes cfg.incActDelayEpochs),
      (41, u64ToLeBytes 8), -- maxTargets = 8
      (49, pubkeyToBytes govPid),
      (81, pubkeyToBytes govRealmKey),
      (113, [3])] ++ initIncEntries)
  let (rc, mi, chi) := execTxMap acctMap ch incPid
    [⟨incCfgKey, true⟩, ⟨govMintKey, false⟩, ⟨splTokenProgId, false⟩,
     ⟨it0, true⟩, ⟨it1, true⟩, ⟨it2, true⟩]
    [incCfgKey] initIncIx
  if rc != 0 then throw s!"genesis InitIncentives failed rc={rc}"
  acctMap := mi; ch := chi

  let initConfs := cfg.initPrices.map (· / 1_000)
  return {
    cfg := cfg
    keys := keys
    acctMap := acctMap
    chain := ch
    totalQuoteSupply := totQuoteSup
    initRewTargetSup := #[totRewSup, totRewSup]
    initGovSupply := totGovSup
    feedPrices := cfg.initPrices
    feedConfs := initConfs
  }

end Replay.Base
