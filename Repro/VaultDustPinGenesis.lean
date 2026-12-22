/-
  Repro.VaultDustPinGenesis: Variant A of VaultDustPinOp9 from genesis through the real
  Core / Vault / OracleAmm / OracleAdapter dispatch (InitDex ... RequestVaultAmmExit, no hand-written
  account bytes). Vault lockupSlots = 50, withdrawDelaySlots = 0. Fixture and helpers are the #194 repro's.
  Run: lake env lean Repro/VaultDustPinGenesis.lean
-/
import Percolator.Core.Dispatch
import Percolator.PercolatorVault
import Percolator.OracleAmmMatcher
import Percolator.OracleAdapter
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.CalleeLink

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
  Percolator.OracleAmmMatcher Percolator.OracleAdapter

namespace Repro.VaultDustPinGenesis

/-! ## Byte helpers (little-endian) -/
def setU8 (ba : ByteArray) (off : Nat) (v : UInt8) : ByteArray :=
  if off < ba.size then ba.set! off v else ba
def setU16 (ba : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  setU8 (setU8 ba off v.toUInt8) (off + 1) (v >>> 8).toUInt8
def setU32 (ba : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  (List.range 4).foldl (fun b i => setU8 b (off + i) (v >>> (8 * i).toUInt32).toUInt8) ba
def setU64 (ba : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  (List.range 8).foldl (fun b i => setU8 b (off + i) (v >>> (8 * i).toUInt64).toUInt8) ba
def setPubkey (ba : ByteArray) (off : Nat) (pk : Pubkey) : ByteArray :=
  setU64 (setU64 (setU64 (setU64 ba off pk.w0) (off + 8) pk.w1) (off + 16) pk.w2) (off + 24) pk.w3
def zeroBytes (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-! ## Keys & Program IDs -/
def mkPubkey (tag : UInt64) : Pubkey := ⟨tag, 0xA1A1, 0xB2B2, 0xC3C3⟩
def coreProgId   := mkPubkey 1
def vaultProgId  := mkPubkey 2
def ammProgId    := mkPubkey 3
def adpProgId    := mkPubkey 4
def pythProgId   := mkPubkey 5
def sysProgKey : Pubkey := Pubkey.zero

def dexKey       := mkPubkey 10
def mktKey       := mkPubkey 11
def mintKey      := mkPubkey 12
def adpKey       := mkPubkey 13
def pythFeedKey  := mkPubkey 14
def pythFeedId   := mkPubkey 15
def rewardRecKey := mkPubkey 16

def vaultKey       := mkPubkey 20
def vaultPflKey    := mkPubkey 21
def vaultFeeTokKey := mkPubkey 22
def ammCtxKey      := mkPubkey 23

def adminKey     := mkPubkey 30
def alice        := mkPubkey 40
def aliceTok     := mkPubkey 41
def aliceRec     := mkPubkey 42
def bob          := mkPubkey 50
def bobTok       := mkPubkey 51
def bobRec       := mkPubkey 52
def bobPfl       := mkPubkey 53

/-! ## Exact PDA Derivation -/
def bytesToPubkey (bs : List UInt8) : Pubkey := byteArrayReadPubkey (ByteArray.mk bs.toArray) 0
def u32ToLeBytes (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]
def findPda3 (pid : Pubkey) (tag : UInt32) (key : Pubkey) : Pubkey × UInt8 :=
  let rec go : Nat → Pubkey × UInt8
    | 0 => (Pubkey.zero, 0)
    | n + 1 =>
      let b : UInt8 := UInt8.ofNat n
      let seeds := u32ToLeBytes tag ++ LeanSVM.Verify.pubkeyToBytes key ++ [b]
      let digest := LeanSVM.Sha256.hash (seeds ++ LeanSVM.Verify.pubkeyToBytes pid ++ pdaMarkerBytes)
      if LeanSVM.Ed25519.isOffCurveBytes digest then (bytesToPubkey digest, b) else go n
  go 256

def dexVaultInfo  := findPda3 coreProgId  TAG_DEX_VAULT dexKey
def dexVaultPda   := dexVaultInfo.1
def dexVaultBump  := dexVaultInfo.2

def oracAuthInfo  := findPda3 adpProgId   TAG_ORAC_AUTH adpKey
def oracAuthPda   := oracAuthInfo.1
def oracAuthBump  := oracAuthInfo.2

def vaultAuthInfo := findPda3 vaultProgId TAG_PV_AUTH   vaultKey
def vaultAuthPda  := vaultAuthInfo.1
def vaultAuthBump := vaultAuthInfo.2

/-! ## Account builders -/
def USDC : UInt64 := 1_000_000
def SOL  : UInt64 := 1_000_000_000

def mkSplMint (decimals : UInt8) : ByteArray :=
  setU8 (setU8 (zeroBytes 82) 44 decimals) 45 1
def mkSplTokenAccount (mint owner : Pubkey) (amount : UInt64) : ByteArray :=
  setU8 (setU64 (setPubkey (setPubkey (zeroBytes 165) 0 mint) 32 owner) 64 amount) 108 1
def mkPythFeed (price conf : UInt64) (pubTime postedSlot : UInt64) : ByteArray :=
  let b := zeroBytes 133
  let b := setU64 b 0 DISC_PYTH_V2
  let b := setU8  b PythOff.verLevel.toNat 1
  let b := setPubkey b PythOff.feedId.toNat pythFeedId
  let b := setU64 b PythOff.price.toNat price
  let b := setU64 b PythOff.conf.toNat conf
  let b := setU32 b PythOff.expo.toNat 0xFFFFFFFA -- -6i32
  let b := setU64 b PythOff.publishTime.toNat pubTime
  setU64 b PythOff.postedSlot.toNat postedSlot

def slotToTs (slot : UInt64) : UInt64 := 1_700_000_000 + slot / 2

def mkChain (slot : UInt64) (accts : List ChainAcct) : Chain :=
  { accts := fun k => accts.find? (fun a => a.key == k)
    slot := slot
    keysConsistent := by
      intro k a h
      have hbeq := List.find?_some h
      exact beq_iff_eq.mp (by simpa using hbeq) }

def progAcct (k : Pubkey) : ChainAcct :=
  { key := k, owner := Pubkey.zero, lamports := 1, data := ByteArray.empty, executable := true }
def wallet (k : Pubkey) : ChainAcct :=
  { key := k, owner := Pubkey.zero, lamports := 10 * SOL, data := ByteArray.empty }
def tokAcct (k owner : Pubkey) (amt : UInt64) : ChainAcct :=
  { key := k, owner := splTokenProgId, lamports := 2_039_280, data := mkSplTokenAccount mintKey owner amt }
def freshAcct (k owner : Pubkey) (size : UInt64) : ChainAcct :=
  { key := k, owner := owner, lamports := 10_000_000, data := zeroBytes size.toNat }

def genesisAccts : List ChainAcct :=
  [ progAcct sysProgKey, progAcct splTokenProgId, progAcct coreProgId,
    progAcct vaultProgId, progAcct ammProgId, progAcct adpProgId, progAcct pythProgId,
    { key := mintKey, owner := splTokenProgId, lamports := 1_461_600, data := mkSplMint 6 },
    { key := pythFeedKey, owner := pythProgId, lamports := 2_000_000,
      data := mkPythFeed (100 * USDC) 0 (slotToTs 10) 10 },
    wallet adminKey, wallet alice, wallet bob,
    tokAcct aliceTok alice (100_000 * USDC),
    tokAcct bobTok   bob   (200_000 * USDC),
    tokAcct vaultFeeTokKey vaultAuthPda 0,
    { key := dexVaultPda, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty },
    { key := oracAuthPda, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty },
    { key := vaultAuthPda, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty },
    freshAcct dexKey coreProgId DexOff.size,
    freshAcct mktKey coreProgId MktOff.size,
    freshAcct adpKey adpProgId AdpOff.size,
    freshAcct vaultKey vaultProgId PvOff.size,
    freshAcct vaultPflKey coreProgId PflOff.size,
    freshAcct ammCtxKey ammProgId AmmOff.size,
    freshAcct aliceRec vaultProgId PvRecOff.size,
    freshAcct bobRec   vaultProgId PvRecOff.size,
    freshAcct bobPfl   coreProgId  PflOff.size ]

def allKeys : List Pubkey := genesisAccts.map (·.key)

def materialize (c : Chain) : Chain :=
  mkChain c.slot (allKeys.filterMap fun k => c.accts k)

def setSlotAndFeed (c : Chain) (newSlot price conf : UInt64) : Chain :=
  let ts := slotToTs newSlot
  let feedData := mkPythFeed price conf ts newSlot
  mkChain newSlot (allKeys.filterMap fun k =>
    if k == pythFeedKey then
      some { key := pythFeedKey, owner := pythProgId, lamports := 2_000_000, data := feedData }
    else c.accts k)

def genesis : Chain := mkChain 10 genesisAccts

/-! ## Multi-Program CPI Dispatcher (exact `CalleeLink` semantics with O(1) `ByteArray` callee buffer) -/
def fastCalleeCpiHandler (calleeProgId : Pubkey) (slot ts : UInt64)
    (innerCpi : VerifyCpiHandler) (calleeProg : Ptr → SolanaM Unit)
    (fallback : VerifyCpiHandler) : VerifyCpiHandler :=
  fun mem inv =>
    if !isProgInvBool calleeProgId mem inv then fallback mem inv
    else if !cpiMetasResolveOk mem inv then (1, mem)
    else
      match resolveCpiInfos mem inv with
      | none => (1, mem)
      | some resolved =>
        let specs := cpiCalleeAccSpecsOf mem inv resolved
        let pairs := resolved.zip specs
        let totalAccs := totalAccsBytes specs
        let ixLen := inv.dataLen.toNat
        let totalBytes := 8 + totalAccs + 8 + ixLen + 32
        -- Materialize exact `marshalCpiCalleeMem` ONCE into a flat `ByteArray` (O(1) reads!).
        let buf : ByteArray := Id.run do
          let mut ba := ByteArray.mk (Array.replicate totalBytes 0)
          for j in [:8] do
            ba := ba.set! j (u64Byte (UInt64.ofNat specs.length) j)
          let mut off := 8
          for (info, spec) in pairs do
            let st := spec.stride.toNat
            if spec.isDup then
              ba := ba.set! off spec.dupIdx
            else
              ba := ba.set! off ABI.nonDupMarker
              ba := ba.set! (off + 1) spec.isSigner
              ba := ba.set! (off + 2) spec.isWritable
              ba := ba.set! (off + 3) spec.isExecutable
              for j in [:32] do ba := ba.set! (off + 8 + j) (pubkeyByte spec.key j)
              for j in [:32] do ba := ba.set! (off + 40 + j) (pubkeyByte spec.owner j)
              for j in [:8]  do ba := ba.set! (off + 72 + j) (u64Byte spec.lamports j)
              for j in [:8]  do ba := ba.set! (off + 80 + j) (u64Byte spec.dataLen j)
              for j in [:info.dataLen.toNat] do
                ba := ba.set! (off + 88 + j) (mem (info.dataPtr + UInt64.ofNat j))
            off := off + st
          for j in [:8] do ba := ba.set! (off + j) (u64Byte inv.dataLen j)
          off := off + 8
          for j in [:ixLen] do ba := ba.set! (off + j) (mem (inv.dataPtr + UInt64.ofNat j))
          off := off + ixLen
          for j in [:32] do ba := ba.set! (off + j) (pubkeyByte calleeProgId j)
          return ba
        let calMem : UInt64 → UInt8 := fun addr =>
          if addr.toNat < ACC_MEM_LO.toNat then 0
          else
            let r := addr.toNat - ACC_MEM_LO.toNat
            if r < buf.size then buf.get! r else 0
        let cs0 : SvmState := {
          mem := calMem
          stackSp := STACK_MEM_HI
          slot := slot
          unixTimestamp := ts
          callerProgramId := pubkeyToBytes calleeProgId
          txDataAllocated := inv.txDataAllocated
          cpiHandler := innerCpi
          linkedCalleeProgs := [pubkeyToBytes coreProgId, pubkeyToBytes ammProgId]
          cpiBaselineMem := some calMem
          cpiBaselineSlots := cpiBaselineSlotsOf specs
          callerSlotPrivileges := pinCpiCallerSlots fun p =>
            let idxs := List.range specs.length
            (idxs.find? fun i => p == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind fun i =>
              match specs[i]? with
              | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
              | none => none
        }
        match calleeProg ACC_MEM_LO cs0 with
        | .ok () cs' =>
          if !cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs0.mem) cs'.mem (pubkeyToBytes calleeProgId) cs0.cpiBaselineSlots then (1, mem)
          else
          -- Snapshot callee post-state writable regions into flat `ByteArray`s before committing!
          let flatPost : UInt64 → UInt8 := Id.run do
            let mut m := mem
            let mut idx := 0
            for (info, spec) in pairs do
              if !spec.isDup && cpiMetaAllowsWrite mem inv info then
                let slotPtr := accPtr ACC_MEM_LO specs idx
                let newLam := cs'.readU64 (slotPtr + ABI.accLamportsOffset)
                let newLen := cs'.readU64 (slotPtr + ABI.accDataLenOffset)
                let mut ownBa := ByteArray.mk (Array.replicate 32 0)
                for j in [:32] do ownBa := ownBa.set! j (cs'.mem (slotPtr + ABI.accOwnerOffset + UInt64.ofNat j))
                let dlen := info.dataLen.toNat
                let mut datBa := ByteArray.mk (Array.replicate dlen 0)
                for j in [:dlen] do datBa := datBa.set! j (cs'.mem (AccountView.dataPtr slotPtr + UInt64.ofNat j))
                let ownR : UInt64 → UInt8 := fun a =>
                  let r := a.toNat - info.ownerPtr.toNat
                  if r < ownBa.size then ownBa.get! r else 0
                let datR : UInt64 → UInt8 := fun a =>
                  let r := a.toNat - info.dataPtr.toNat
                  if r < datBa.size then datBa.get! r else 0
                let m0 := m
                let m1 := fun a =>
                  if info.ownerPtr.toNat ≤ a.toNat ∧ a.toNat < info.ownerPtr.toNat + 32 then ownR a
                  else if info.dataPtr.toNat ≤ a.toNat ∧ a.toNat < info.dataPtr.toNat + dlen then datR a
                  else m0 a
                let m2 := memWriteU64 (memWriteU64 (memWriteU64 m1 info.lamportsPtr newLam) (info.infoPtr + 16) newLen) (info.lamportsPtr + 8) newLen
                m := m2
              idx := idx + 1
            return m
          (0, flatPost)
        | .err rc _ => (rc, mem)

def cpiForCore (slot ts : UInt64) : VerifyCpiHandler :=
  fastCalleeCpiHandler ammProgId slot ts defaultCpiHandler Percolator.OracleAmmMatcher.dispatch defaultCpiHandler

def cpiFull (slot ts : UInt64) : VerifyCpiHandler :=
  fastCalleeCpiHandler coreProgId slot ts (cpiForCore slot ts) Percolator.Core.dispatch
    (fastCalleeCpiHandler ammProgId slot ts defaultCpiHandler Percolator.OracleAmmMatcher.dispatch defaultCpiHandler)

def runProg (progId : Pubkey) (prog : Ptr → SolanaM Unit)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) :
    Except UInt64 Chain :=
  let slot := c.slot
  let ts := slotToTs slot
  let h := cpiFull slot ts
  let s0 := { serializeTxWithCpi c metas signers ix progId h with
    unixTimestamp := ts
    linkedCalleeProgs := [pubkeyToBytes coreProgId, pubkeyToBytes ammProgId] }
  match prog ACC_MEM_LO s0 with
  | .ok () sPost => .ok (materialize (commitTx c metas signers sPost))
  | .err code _ => .error code

def W (k : Pubkey) : TxAccMeta := ⟨k, true⟩
def R (k : Pubkey) : TxAccMeta := ⟨k, false⟩

/-! ## Instruction builders -/
def ixInitDex : ByteArray :=
  setU64 (setU8 (setU8 (setU8 (setU8 (zeroBytes 12) 0 IxOp.initDex) 1 dexVaultBump) 2 6) 3 0) 4 2_039_280

def ixCreateMarket : ByteArray :=
  let b := setU8 (zeroBytes 113) 0 IxOp.createMarket
  let b := setU64 b 1  (100 * USDC)       -- initPrice = $100
  let b := setU64 b 9  1_000              -- imBps = 10%
  let b := setU64 b 17 500                -- mmBps = 5%
  let b := setU64 b 25 100                -- liqFeeBps = 1%
  let b := setU64 b 33 10                 -- tradeFeeBps = 0.1%
  let b := setU64 b 41 50                 -- maxMoveBps = 0.5%
  let b := setU64 b 49 (10_000 * USDC)    -- maxOi = 10,000 units
  let b := setU64 b 65 100                -- maxStaleness = 100 slots
  let b := setU64 b 73 (1 * USDC)         -- minMm = $1
  setPubkey b 81 rewardRecKey

def ixInitAdapter : ByteArray :=
  let b := setU8 (zeroBytes 60) 0 0
  let b := setU8 b 1 oracAuthBump
  let b := setU8 b 2 FEED_PYTH_V2
  let b := setU8 b 3 0
  let b := setU64 b 4  300                -- maxFeedAge = 300s
  let b := setU64 b 12 500                -- maxConfBps = 5%
  let b := setU64 b 20 0                  -- fundBpsStep = 0
  setPubkey b 28 pythFeedId

def ixInitVault (lockupSlots depositCap minDeposit withdrawDelaySlots : UInt64) : ByteArray :=
  let b := setU8 (zeroBytes 44) 0 0
  let b := setU8  b 1 vaultAuthBump
  let b := setU8  b 2 1                   -- nAllowed = 1
  let b := setU64 b 4  lockupSlots
  let b := setU64 b 12 depositCap
  let b := setU64 b 20 minDeposit
  let b := setU64 b 28 1                  -- allowedMarkets[0] = 1
  setU64 b 36 withdrawDelaySlots

def ixInitOracleAmm (cooldownSlots : UInt64) : ByteArray :=
  let b := setU8 (zeroBytes (64 + 80 + 8)) 0 0
  let b := setU8  b 1 0                   -- paused = 0
  let b := setU8  b 2 1                   -- nMkts = 1
  let b := setU64 b 4  10                 -- baseSpreadBps = 10 bps
  let b := setU64 b 12 5                  -- reduceSpreadBps = 5 bps
  let b := setU64 b 20 10                 -- maxSkewBps = 10 bps
  let b := setU64 b 28 0                  -- impactBps = 0
  let b := setU64 b 36 10_000             -- confMultBps = 1.0x
  let b := setU64 b 44 20_000             -- maxUtilBps = 2.0x
  -- market 0 descriptor at offset 64 (80 bytes)
  let b := setU8  b (64 + 0) FEED_PYTH_V2
  let b := setU8  b (64 + 1) 1            -- pinFeedId
  let b := setU8  b (64 + 2) 0            -- corrGroup
  let b := setU64 b (64 + 8)  1           -- marketId = 1
  let b := setU64 b (64 + 16) (1_000 * USDC) -- maxInvQty = 1,000 units
  let b := setU64 b (64 + 24) (1_000 * USDC) -- maxFillQty = 1,000 units
  let b := setU64 b (64 + 32) 300         -- maxFeedAge
  let b := setU64 b (64 + 40) 500         -- maxConfBps
  let b := setPubkey b (64 + 48) pythFeedId
  setU64 b (64 + 80) cooldownSlots

def ixU64 (op : UInt8) (v : UInt64) : ByteArray := setU64 (setU8 (zeroBytes 9) 0 op) 1 v
def ixOp (op : UInt8) : ByteArray := setU8 (zeroBytes 1) 0 op

def ixTradeWithMatcher (mode takerIsLong : UInt8) (maxQty limitPrice : UInt64) : ByteArray :=
  let b := setU8 (zeroBytes 20) 0 IxOp.tradeWithMatcher
  let b := setU8 b 1 1                    -- k = 1
  let b := setU8 b 2 mode
  let b := setU8 b 3 takerIsLong
  let b := setU64 b 4  maxQty
  setU64 b 12 limitPrice

/-! ## Transaction wrappers -/
def txInitDex (c : Chain) :=
  runProg coreProgId Percolator.Core.dispatch c
    [W dexKey, W adminKey, R mintKey, W dexVaultPda, R splTokenProgId, R sysProgKey] [adminKey] ixInitDex

def txCreateMarket (c : Chain) :=
  runProg coreProgId Percolator.Core.dispatch c
    [W dexKey, W mktKey, R mintKey, R oracAuthPda] [] ixCreateMarket

def txInitAdapter (c : Chain) :=
  runProg adpProgId Percolator.OracleAdapter.dispatch c
    [W adpKey, R adminKey, R coreProgId, R mktKey, R pythFeedKey] [adpKey] ixInitAdapter

def txCrankOracle (c : Chain) :=
  runProg adpProgId Percolator.OracleAdapter.dispatch c
    [R adpKey, W mktKey, R pythFeedKey, R oracAuthPda, R coreProgId] [] (ixOp 1)

def txInitVault (c : Chain) (lockup delay : UInt64) :=
  runProg vaultProgId Percolator.PercolatorVault.dispatch c
    [W vaultKey, R adminKey, W dexKey, W vaultPflKey, R vaultAuthPda, R vaultFeeTokKey, R coreProgId, R ammProgId]
    [vaultKey] (ixInitVault lockup 0 (1 * USDC) delay)

def txInitAmm (c : Chain) (cooldown : UInt64) :=
  runProg ammProgId Percolator.OracleAmmMatcher.dispatch c
    [W ammCtxKey, R vaultPflKey, R coreProgId, R pythFeedKey, R mktKey, R adpKey]
    [ammCtxKey] (ixInitOracleAmm cooldown)

def txSetVaultMatcher (c : Chain) :=
  runProg vaultProgId Percolator.PercolatorVault.dispatch c
    [W vaultKey, R adminKey, W vaultPflKey, R vaultAuthPda, R coreProgId, R ammCtxKey]
    [vaultKey] (ixOp 1)

def txInitPfl (c : Chain) (owner pfl : Pubkey) :=
  runProg coreProgId Percolator.Core.dispatch c [R dexKey, W pfl, R owner] [owner] (ixOp IxOp.initPortfolio)

def txDepositCore (c : Chain) (owner tok pfl : Pubkey) (amt : UInt64) :=
  runProg coreProgId Percolator.Core.dispatch c
    [W dexKey, W pfl, R owner, W tok, R mintKey, W dexVaultPda, R splTokenProgId]
    [owner] (ixU64 IxOp.depositCollateral amt)

def txRefresh (c : Chain) (pfl : Pubkey) :=
  runProg coreProgId Percolator.Core.dispatch c
    [W dexKey, W mktKey, W pfl] [] (setU8 (setU8 (zeroBytes 2) 0 IxOp.refreshLeg) 1 0)

def txDepositVaultFlat (c : Chain) (dep tok rec : Pubkey) (amt : UInt64) (first : Bool) :=
  let signers := if first then [dep, rec] else [dep]
  runProg vaultProgId Percolator.PercolatorVault.dispatch c
    [W vaultKey, W rec, R dep, W tok, W dexKey, W vaultPflKey, R mintKey, W dexVaultPda, R splTokenProgId, R coreProgId]
    signers (ixU64 2 amt)

def txDepositVaultOpen (c : Chain) (dep tok rec : Pubkey) (amt : UInt64) (first : Bool) :=
  let signers := if first then [dep, rec] else [dep]
  runProg vaultProgId Percolator.PercolatorVault.dispatch c
    [W vaultKey, W rec, R dep, W tok, W dexKey, W vaultPflKey, R mintKey, W dexVaultPda, R splTokenProgId, R coreProgId,
     R mktKey, R ammCtxKey, R pythFeedKey]
    signers (ixU64 2 amt)

def txWithdrawVaultOpen (c : Chain) (owner tok rec : Pubkey) (burnSh : UInt64) :=
  runProg vaultProgId Percolator.PercolatorVault.dispatch c
    [W vaultKey, W rec, W owner, W tok, W dexKey, W vaultPflKey, R vaultAuthPda, R mintKey, W dexVaultPda, R splTokenProgId, R coreProgId,
     R mktKey, R ammCtxKey, R pythFeedKey]
    [owner] (ixU64 3 burnSh)

def txRequestWithdrawVault (c : Chain) (owner rec : Pubkey) (reqSh : UInt64) :=
  runProg vaultProgId Percolator.PercolatorVault.dispatch c
    [W vaultKey, W rec, R owner, R vaultPflKey, R coreProgId, R mktKey]
    [owner] (ixU64 5 reqSh)

def txRequestVaultAmmExit (c : Chain) :=
  runProg vaultProgId Percolator.PercolatorVault.dispatch c
    [R vaultKey, R vaultPflKey, R vaultAuthPda, R ammProgId, W ammCtxKey] [] (ixOp 7)

def txCancelVaultAmmExit (c : Chain) :=
  runProg vaultProgId Percolator.PercolatorVault.dispatch c
    [R vaultKey, R vaultPflKey, R vaultAuthPda, R ammProgId, W ammCtxKey] [] (ixOp 8)

def txTradeMatcher (c : Chain) (taker takerPfl : Pubkey) (mode takerIsLong : UInt8) (maxQty : UInt64) :=
  runProg coreProgId Percolator.Core.dispatch c
    [W dexKey, W takerPfl, R taker, W vaultPflKey, R ammProgId, W ammCtxKey, W mktKey, R pythFeedKey]
    [taker] (ixTradeWithMatcher mode takerIsLong maxQty 0)

/-! ## Readers -/
def rd (c : Chain) (k : Pubkey) (off : UInt64) : UInt64 := byteArrayReadU64 (c.acctOrEmpty k).data off.toNat
def vaultTotSh   (c : Chain) := rd c vaultKey PvOff.totalShares
def vaultPendSh  (c : Chain) := rd c vaultKey PvOff.totalPendingShares
def recShares    (c : Chain) (r : Pubkey) := rd c r PvRecOff.shares
def pflCap       (c : Chain) (p : Pubkey) := rd c p PflOff.capital
def pflLock      (c : Chain) (p : Pubkey) := rd c p PflOff.totalLockedMm
def pflIm        (c : Chain) (p : Pubkey) := rd c p PflOff.totalIm
def pflEq        (c : Chain) (p : Pubkey) := pflCap c p + pflLock c p
def tokBal       (c : Chain) (t : Pubkey) := rd c t 64
def ammExitReq   (c : Chain) := rd c ammCtxKey AmmOff.exitRequestSlot
def ammExitUnl   (c : Chain) := rd c ammCtxKey AmmOff.exitUnlockSlot
def ammStartSlot (c : Chain) := rd c ammCtxKey AmmOff.startSlot

def expectOk (label : String) (r : Except UInt64 Chain) : IO Chain :=
  match r with
  | .ok c => do IO.println s!"  OK   {label}"; pure c
  | .error e => throw <| IO.userError s!"FAIL {label}: unexpected error {e}"

def expectErr (label : String) (want : UInt64) (r : Except UInt64 Chain) : IO Unit :=
  match r with
  | .error e =>
    if e == want then IO.println s!"  ERR  {label} -> {e} (expected)"
    else throw <| IO.userError s!"FAIL {label}: expected err {want}, got {e}"
  | .ok _ => throw <| IO.userError s!"FAIL {label}: expected err {want}, got OK"

def need (label : String) (b : Bool) : IO Unit :=
  if b then IO.println s!"  CHECK {label}" else throw <| IO.userError s!"FAIL check: {label}"

/-- pending value and remaining equity exactly as Op 7/Op 8 compute them -/
def gateNums (c : Chain) : Nat × Nat × Nat × Nat :=
  let totCap := (pflCap c vaultPflKey).toNat + (pflLock c vaultPflKey).toNat
  let pendVal := (vaultPendSh c).toNat * totCap / (vaultTotSh c).toNat
  let remEq := totCap - pendVal
  (pendVal, (pflCap c vaultPflKey).toNat, (pflIm c vaultPflKey).toNat, remEq)

/-- Common setup: vault with Alice ($10,000) and, if `dust`, Bob as a second LP with $1. AMM 100u long
    to Bob. At slot 12 Bob (if `dust`) queues 1 share; Alice queues 60% and arms the AMM exit (12 -> 112). -/
def setup (dust : Bool) (delay : UInt64 := 0) (lockup : UInt64 := 0) : IO Chain := do
  let c ← expectOk "InitDex" (txInitDex genesis)
  let c ← expectOk "CreateMarket" (txCreateMarket c)
  let c ← expectOk "InitAdapter" (txInitAdapter c)
  let c ← expectOk s!"InitVault({lockup},{delay})" (txInitVault c lockup delay)
  let c ← expectOk "InitOracleAmm(cooldown 100)" (txInitAmm c 100)
  let c ← expectOk "SetVaultMatcher" (txSetVaultMatcher c)
  let c ← expectOk "InitPortfolio(Bob)" (txInitPfl c bob bobPfl)
  let c ← expectOk "DepositCore(Bob, $50,000)" (txDepositCore c bob bobTok bobPfl (50_000 * USDC))
  let c ← expectOk "DepositVault(Alice, $10,000)" (txDepositVaultFlat c alice aliceTok aliceRec (10_000 * USDC) true)
  let c ← if dust then expectOk "DepositVault(Bob, $1)" (txDepositVaultFlat c bob bobTok bobRec (1 * USDC) true)
          else pure c
  let c := setSlotAndFeed c 11 (100 * USDC) 0
  let c ← expectOk "Crank(11)" (txCrankOracle c)
  let c ← expectOk "Bob TradeWithMatcher(100u long)" (txTradeMatcher c bob bobPfl 0 1 (100 * USDC))
  let c := setSlotAndFeed c 12 (100 * USDC) 0
  let c ← expectOk "Crank(12)" (txCrankOracle c)
  let c ← expectOk "Refresh(12)" (txRefresh c vaultPflKey)
  let c ← if dust then expectOk "Bob RequestWithdrawVault(1 share)" (txRequestWithdrawVault c bob bobRec 1)
          else pure c
  let alice60 := (recShares c aliceRec * 60) / 100
  if delay == 0 && lockup == 0 then
    expectErr "Alice WithdrawVault(60%) gated @12" VErr.imCapExceeded (txWithdrawVaultOpen c alice aliceTok aliceRec alice60)
  let c ← expectOk "Alice RequestWithdrawVault(60%)" (txRequestWithdrawVault c alice aliceRec alice60)
  let c ← expectOk "Alice RequestVaultAmmExit (12 -> 112)" (txRequestVaultAmmExit c)
  need "exit armed 12 -> 112" (ammExitReq c == 12 && ammExitUnl c == 112)
  pure c

def goSlot (c : Chain) (slot : UInt64) : IO Chain := do
  let c := setSlotAndFeed c slot (100 * USDC) 0
  let c ← expectOk s!"Crank({slot})" (txCrankOracle c)
  expectOk s!"Refresh({slot})" (txRefresh c vaultPflKey)

def txSettleMatured (c : Chain) (owner tok rec : Pubkey) :=
  runProg vaultProgId Percolator.PercolatorVault.dispatch c
    [W vaultKey, W rec, W owner, W tok, W dexKey, W vaultPflKey, R vaultAuthPda, R mintKey, W dexVaultPda, R splTokenProgId, R coreProgId]
    [] (ixOp 9)

/-- Alice (60%) exits through a real armed AMM exit; Bob holds a 1-share queued request.
    `topUp`: Bob adds a dust deposit to his own receipt while the AMM still holds the position (slot 100,
    live-mark deposit) and again at slot 149 (once per lockup window). -/
def lockupScenario (topUp : Bool) : IO Unit := do
  let c ← setup true 0 50
  let alice60 := (recShares c aliceRec * 60) / 100
  let c ← goSlot c 100
  let c ← if topUp then expectOk "Bob DepositVault(10 raw units) onto his receipt WITH a queued request" (txDepositVaultOpen c bob bobTok bobRec 10 false) else pure c
  let c ← goSlot c 112
  let c ← expectOk "reducing fill (Bob sells 100u) admitted while unlocked" (txTradeMatcher c bob bobPfl 1 1 (100 * USDC))
  let c ← expectOk "Alice WithdrawVault(60%) after unwind" (txWithdrawVaultOpen c alice aliceTok aliceRec alice60)
  need "only Bob's request is pending" (vaultPendSh c == 1)
  if !topUp then
    let c ← expectOk "CONTROL: keeper Op 9 settles Bob's matured dust request" (txSettleMatured c bob bobTok bobRec)
    let c ← expectOk "CONTROL: Op 8 CancelVaultAmmExit reopens the AMM" (txCancelVaultAmmExit c)
    let _ ← expectOk "CONTROL: new risk admitted" (txTradeMatcher c bob bobPfl 0 1 (10 * USDC))
    IO.println "  CONTROL PASSED"
  else
    expectErr "Op 9 @112 (Bob topped up at 100, lockup 50)" VErr.lockupActive (txSettleMatured c bob bobTok bobRec)
    expectErr "Op 8 @112" VErr.withdrawAlreadyPending (txCancelVaultAmmExit c)
    -- Bob repeats once per lockup window (flat vault: plain deposit)
    let c := setSlotAndFeed c 149 (100 * USDC) 0
    let c ← expectOk "Crank(149)" (txCrankOracle c)
    let c ← expectOk "Bob DepositVault(10) @149" (txDepositVaultFlat c bob bobTok bobRec 10 false)
    let c := setSlotAndFeed c 150 (100 * USDC) 0
    let c ← expectOk "Crank(150)" (txCrankOracle c)
    expectErr "Op 9 @150 (lastDepositSlot 149)" VErr.lockupActive (txSettleMatured c bob bobTok bobRec)
    expectErr "Op 8 @150" VErr.withdrawAlreadyPending (txCancelVaultAmmExit c)
    expectErr "new risk @150" AErr.paused (txTradeMatcher c bob bobPfl 0 1 (10 * USDC))
    need "exit still armed, pending still 1" (ammExitReq c == 12 && vaultPendSh c == 1)
    IO.println "  ATTACK PASSED"

#eval do
  IO.println "=== CONTROL (no top-up) ==="
  lockupScenario false
  IO.println "=== ATTACK (dust top-up per lockup window) ==="
  lockupScenario true

def txCancelWithdrawVault (c : Chain) (owner rec : Pubkey) :=
  runProg vaultProgId Percolator.PercolatorVault.dispatch c
    [W vaultKey, W rec, R owner] [owner] (ixOp 6)

/-- Variant C from genesis: `withdrawDelaySlots = 5`, `lockupSlots = 0`. Bob's request (slot 12) matures at 17.
    Control: Op 9 settles it at 112. Attack: at slot 110 Bob sends Op 6 + Op 5 (his unlock slot becomes 115). -/
def delayScenario (requeue : Bool) : IO Unit := do
  let c ← setup true 5 0
  let alice60 := (recShares c aliceRec * 60) / 100
  let c ← goSlot c 110
  let c ← if requeue then do
      let c ← expectOk "Bob CancelWithdrawVault (Op 6)" (txCancelWithdrawVault c bob bobRec)
      expectOk "Bob RequestWithdrawVault(1 share) again (Op 5), same slot" (txRequestWithdrawVault c bob bobRec 1)
    else pure c
  let c ← goSlot c 112
  let c ← expectOk "reducing fill (Bob sells 100u) admitted while unlocked" (txTradeMatcher c bob bobPfl 1 1 (100 * USDC))
  let c ← expectOk "Alice WithdrawVault(60%) after unwind" (txWithdrawVaultOpen c alice aliceTok aliceRec alice60)
  need "only Bob's request is pending" (vaultPendSh c == 1)
  if !requeue then
    let c ← expectOk "CONTROL: keeper Op 9 settles Bob's matured dust request" (txSettleMatured c bob bobTok bobRec)
    let c ← expectOk "CONTROL: Op 8 reopens the AMM" (txCancelVaultAmmExit c)
    let _ ← expectOk "CONTROL: new risk admitted" (txTradeMatcher c bob bobPfl 0 1 (10 * USDC))
    IO.println "  CONTROL PASSED"
  else
    expectErr "Op 9 @112 (request re-made at 110, unlock 115)" VErr.withdrawTimerActive (txSettleMatured c bob bobTok bobRec)
    expectErr "Op 8 @112" VErr.withdrawAlreadyPending (txCancelVaultAmmExit c)
    let c := setSlotAndFeed c 114 (100 * USDC) 0
    let c ← expectOk "Crank(114)" (txCrankOracle c)
    let c ← expectOk "Bob Op 6 + Op 5 again @114" (txCancelWithdrawVault c bob bobRec)
    let c ← expectOk "Bob Op 5 @114" (txRequestWithdrawVault c bob bobRec 1)
    let c := setSlotAndFeed c 115 (100 * USDC) 0
    let c ← expectOk "Crank(115)" (txCrankOracle c)
    expectErr "Op 9 @115" VErr.withdrawTimerActive (txSettleMatured c bob bobTok bobRec)
    expectErr "Op 8 @115" VErr.withdrawAlreadyPending (txCancelVaultAmmExit c)
    expectErr "new risk @115" AErr.paused (txTradeMatcher c bob bobPfl 0 1 (10 * USDC))
    IO.println "  ATTACK C PASSED"

#eval do
  IO.println "=== C CONTROL (delay 5, no re-queue) ==="
  delayScenario false
  IO.println "=== C ATTACK (delay 5, Op 6 + Op 5 before maturity) ==="
  delayScenario true

end Repro.VaultDustPinGenesis
