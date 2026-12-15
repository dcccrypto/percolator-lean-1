/-
  toly-newproofs2 F1 (residual of #181) at percolator-lean 2608670; fixture/helpers copied unchanged from ~/gaudit-1213/repro/leancore-C-1/C1_review.lean (the #181 repro).
  Only the scenario `reviewPre` below is new: Bob runs the #181 sequence one slot BEFORE unlock.

  Demonstrates two interlocking implementation bugs in PercolatorVault + OracleAmmMatcher:
    - Variant A (2-slot #59 hysteresis bypass):
        Despite the 10% entry cap (`OracleAmmMatcher.requireAmmImEntryCap`) vs 20% exit gate
        (`PercolatorVault.pvRequireExitGate`) introduced for #59, an attacker deposits capital
        into a permissionless vault in slot T, opens AMM risk up to 10% of the inflated equity
        (20% of the victim LP's equity), and withdraws 100% of their deposit in slot T+1.
        The victim LP is left pinned at ~20% IM with ~0% withdrawal headroom (WithdrawVault fails
        with VErr.imCapExceeded = 510 even for a 0.2% withdrawal).
    - Variant B (permissionless CancelVaultAmmExit bypass of an ALREADY-UNLOCKED AMM exit):
        When the victim LP queues RequestWithdrawVault + RequestVaultAmmExit and waits the full
        cooldown until the AMM exit unlocks (new risk fails AErr.paused = 600), an attacker in
        slot T calls DepositVault -> CancelVaultAmmExit -> TradeWithMatcher(mode=0), cancelling
        the unlocked reduce-only exit, resetting cooldown/startSlot, and pushing totalIm above
        remEq/5 atomically in the same slot (so the victim LP never even gets a 1-slot window
        to withdraw!). In slot T+1, the attacker withdraws 100% of their temporary deposit via
        WithdrawVault (which ignores vault.totalPendingShares), leaving the victim LP stuck with
        an unpaused AMM, higher IM, and zeroed cooldown.

  Every program state byte is created strictly from genesis through the real public dispatchers:
    Percolator.Core.dispatch, Percolator.PercolatorVault.dispatch,
    Percolator.OracleAmmMatcher.dispatch, Percolator.OracleAdapter.dispatch,
    with real multi-program CPI dispatch (`calleeLinkedProgramCpiHandler` + `defaultCpiHandler`).

  Run from wt-tip/:  lake env lean ../repro/C1_VaultHysteresisAndExitCancel.lean
-/
import Percolator.Core.Dispatch
import Percolator.PercolatorVault
import Percolator.OracleAmmMatcher
import Percolator.OracleAdapter
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.CalleeLink

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
  Percolator.OracleAmmMatcher Percolator.OracleAdapter

namespace LeancoreC1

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

def runAll : IO Unit := do
  IO.println "=== Setup from genesis (slot 10) ==="
  let c ← expectOk "InitDex" (txInitDex genesis)
  let c ← expectOk "CreateMarket ($100, IM=10%, MM=5%, fee=10bps)" (txCreateMarket c)
  let c ← expectOk "InitAdapter (PythV2)" (txInitAdapter c)
  let c ← expectOk "InitVault (lockup=0, delay=0)" (txInitVault c 0 0)
  let c ← expectOk "InitOracleAmm (cooldown=100, maxUtil=20000)" (txInitAmm c 100)
  let c ← expectOk "SetVaultMatcher" (txSetVaultMatcher c)
  let c ← expectOk "InitPortfolio(Bob)" (txInitPfl c bob bobPfl)
  let c ← expectOk "DepositCore(Bob, $50,000)" (txDepositCore c bob bobTok bobPfl (50_000 * USDC))
  let c ← expectOk "DepositVault(Alice, $10,000)" (txDepositVaultFlat c alice aliceTok aliceRec (10_000 * USDC) true)
  IO.println s!"  State: vaultEq={pflEq c vaultPflKey} totalIm={pflIm c vaultPflKey} totalShares={vaultTotSh c} aliceShares={recShares c aliceRec}"

  -- Advance to slot 11 and crank oracle ($100)
  let c11 := setSlotAndFeed c 11 (100 * USDC) 0
  let c11 ← expectOk "CrankOracle(slot 11, $100)" (txCrankOracle c11)

  IO.println "\n=== CONTROL: Without Bob's temporary deposit, #59 10% entry cap blocks 200-unit fill ==="
  expectErr "Bob TradeWithMatcher(200 units = $2,000 IM > 10% of $10,000)" AErr.imCapExceeded
    (txTradeMatcher c11 bob bobPfl 0 1 (200 * USDC))
  let cHonest ← expectOk "Bob honest TradeWithMatcher(100 units = $1,000 IM <= 10% of $10,000)"
    (txTradeMatcher c11 bob bobPfl 0 1 (100 * USDC))
  let cHonest12 := setSlotAndFeed cHonest 12 (100 * USDC) 0
  let cHonest12 ← expectOk "CrankOracle(slot 12)" (txCrankOracle cHonest12)
  let cHonest12 ← expectOk "RefreshLeg(vaultPfl)" (txRefresh cHonest12 vaultPflKey)
  let aliceHalf := recShares cHonest12 aliceRec / 2
  let _ ← expectOk "CONTROL: Alice withdraws 50% ($5,000) cleanly under #59"
    (txWithdrawVaultOpen cHonest12 alice aliceTok aliceRec aliceHalf)

  IO.println "\n=== VARIANT A: 2-slot #59 hysteresis bypass (Deposit -> Fill -> Withdraw) ==="
  let bobTokBefore := tokBal c11 bobTok
  let cA ← expectOk "Slot 11: Bob DepositVault($10,000)"
    (txDepositVaultFlat c11 bob bobTok bobRec (10_000 * USDC) true)
  let cA ← expectOk "Slot 11: Bob TradeWithMatcher(200 units = $2,000 IM <= 10% of $20,000)"
    (txTradeMatcher cA bob bobPfl 0 1 (200 * USDC))
  IO.println s!"  After fill: vaultEq={pflEq cA vaultPflKey} totalIm={pflIm cA vaultPflKey} (10% of $20k)"
  let cA12 := setSlotAndFeed cA 12 (100 * USDC) 0
  let cA12 ← expectOk "Slot 12: CrankOracle($100)" (txCrankOracle cA12)
  let cA12 ← expectOk "Slot 12: RefreshLeg(vaultPfl)" (txRefresh cA12 vaultPflKey)
  let bobShA := recShares cA12 bobRec
  let cA12 ← expectOk "Slot 12: Bob WithdrawVault(100% of Bob's shares)"
    (txWithdrawVaultOpen cA12 bob bobTok bobRec bobShA)
  let bobTokAfter := tokBal cA12 bobTok
  IO.println s!"  After Bob exits (slot 12): vaultEq={pflEq cA12 vaultPflKey} totalIm={pflIm cA12 vaultPflKey} bobTokDelta={(bobTokAfter.toNat : Int) - (bobTokBefore.toNat : Int)}"
  expectErr "Slot 12: Alice WithdrawVault(1% = $100) BLOCKED by 20% exit gate!" VErr.imCapExceeded
    (txWithdrawVaultOpen cA12 alice aliceTok aliceRec (100 * USDC))
  expectErr "Slot 12: Alice WithdrawVault(0.11% = $11) STILL BLOCKED by 20% exit gate!" VErr.imCapExceeded
    (txWithdrawVaultOpen cA12 alice aliceTok aliceRec (11 * USDC))

  IO.println "\n=== VARIANT B: Cancelling an ALREADY-UNLOCKED AMM exit & locking Alice out ==="
  -- Start from cHonest12 (normal 10% IM state: vaultEq ~= $10,010, totalIm = $1,000)
  let cB := cHonest12
  let alice60 := (recShares cB aliceRec * 60) / 100
  expectErr "Slot 12: Alice WithdrawVault(60%) blocked (remEq/5 = $800 < $1,000)" VErr.imCapExceeded
    (txWithdrawVaultOpen cB alice aliceTok aliceRec alice60)
  let cB ← expectOk "Slot 12: Alice RequestWithdrawVault(60%)"
    (txRequestWithdrawVault cB alice aliceRec alice60)
  let cB ← expectOk "Slot 12: Alice RequestVaultAmmExit (cooldown=100 -> unlock slot 112)"
    (txRequestVaultAmmExit cB)
  IO.println s!"  Exit armed: exitRequestSlot={ammExitReq cB} exitUnlockSlot={ammExitUnl cB} totalPendingShares={vaultPendSh cB}"

  -- Advance to slot 112: automated AMM exit IS NOW UNLOCKED!
  let cB112 := setSlotAndFeed cB 112 (100 * USDC) 0
  let cB112 ← expectOk "Slot 112: CrankOracle($100)" (txCrankOracle cB112)
  let cB112 ← expectOk "Slot 112: RefreshLeg(vaultPfl)" (txRefresh cB112 vaultPflKey)
  expectErr "Slot 112 CONTROL: Unlocked AMM rejects new risk (AErr.paused=600)" AErr.paused
    (txTradeMatcher cB112 bob bobPfl 0 1 (10 * USDC))

  -- Attacker Bob in slot 112: DepositVault($1,005) -> CancelVaultAmmExit -> TradeWithMatcher(10 units)
  let bobTokB0 := tokBal cB112 bobTok
  let cB112 ← expectOk "Slot 112 ATTACK 1: Bob DepositVault($1,005)"
    (txDepositVaultOpen cB112 bob bobTok bobRec (1_005 * USDC) true)
  let cB112 ← expectOk "Slot 112 ATTACK 2: Bob CancelVaultAmmExit (CANCELS UNLOCKED EXIT!)"
    (txCancelVaultAmmExit cB112)
  IO.println s!"  After CancelVaultAmmExit: exitRequestSlot={ammExitReq cB112} exitUnlockSlot={ammExitUnl cB112} ammStartSlot={ammStartSlot cB112}"
  let cB112 ← expectOk "Slot 112 ATTACK 3: Bob TradeWithMatcher(10 units = +$100 IM -> totalIm=$1,100)"
    (txTradeMatcher cB112 bob bobPfl 0 1 (10 * USDC))
  expectErr "Slot 112 END: Alice STILL cannot withdraw 60% (zero 1-slot window!)" VErr.imCapExceeded
    (txWithdrawVaultOpen cB112 alice aliceTok aliceRec alice60)

  -- Slot 113 (400ms later): Bob withdraws 100% of his temporary deposit!
  let cB113 := setSlotAndFeed cB112 113 (100 * USDC) 0
  let cB113 ← expectOk "Slot 113: CrankOracle($100)" (txCrankOracle cB113)
  let cB113 ← expectOk "Slot 113: RefreshLeg(vaultPfl)" (txRefresh cB113 vaultPflKey)
  let bobShB := recShares cB113 bobRec
  let cB113 ← expectOk "Slot 113 ATTACK 4: Bob WithdrawVault(100% of Bob's shares)"
    (txWithdrawVaultOpen cB113 bob bobTok bobRec bobShB)
  let bobTokB1 := tokBal cB113 bobTok
  IO.println s!"  After Bob exits (slot 113): vaultEq={pflEq cB113 vaultPflKey} totalIm={pflIm cB113 vaultPflKey} exitRequestSlot={ammExitReq cB113} pendingShares={vaultPendSh cB113} bobTokDelta={(bobTokB1.toNat : Int) - (bobTokB0.toNat : Int)}"
  expectErr "Slot 113: Alice STILL blocked from withdrawing 60%, AMM is UNPAUSED, and IM is HIGHER ($1,100)!"
    VErr.imCapExceeded (txWithdrawVaultOpen cB113 alice aliceTok aliceRec alice60)
  if ammExitReq cB113 != 0 || ammExitUnl cB113 != 0 then
    throw <| IO.userError "FAIL: expected exitRequestSlot == 0 && exitUnlockSlot == 0"
  if pflIm cB113 vaultPflKey <= 1_000 * USDC then
    throw <| IO.userError "FAIL: expected totalIm > $1,000"
  IO.println "\nALL ASSERTIONS PASSED (C-1 Variant A + Variant B demonstrated from genesis)!"



/-! ## Independent reviewer additions (gaudit-repro leancore-C-1): Variant B controls + repeat cycle -/
def need (label : String) (b : Bool) : IO Unit :=
  if b then IO.println s!"  CHECK {label}" else throw <| IO.userError s!"FAIL check: {label}"

/-- pending value and remaining equity exactly as Op 7/Op 8 compute them -/
def gateNums (c : Chain) : Nat × Nat × Nat × Nat :=
  let totCap := (pflCap c vaultPflKey).toNat + (pflLock c vaultPflKey).toNat
  let pendVal := (vaultPendSh c).toNat * totCap / (vaultTotSh c).toNat
  let remEq := totCap - pendVal
  (pendVal, (pflCap c vaultPflKey).toNat, (pflIm c vaultPflKey).toNat, remEq)

def reviewPre : IO Unit := do
  IO.println "\n=== F1: rebuild #181 state from genesis (HEAD 2608670) ==="
  let c ← expectOk "InitDex" (txInitDex genesis)
  let c ← expectOk "CreateMarket" (txCreateMarket c)
  let c ← expectOk "InitAdapter" (txInitAdapter c)
  let c ← expectOk "InitVault(0,0)" (txInitVault c 0 0)
  let c ← expectOk "InitOracleAmm(cooldown 100)" (txInitAmm c 100)
  let c ← expectOk "SetVaultMatcher" (txSetVaultMatcher c)
  let c ← expectOk "InitPortfolio(Bob)" (txInitPfl c bob bobPfl)
  let c ← expectOk "DepositCore(Bob, $50,000)" (txDepositCore c bob bobTok bobPfl (50_000 * USDC))
  let c ← expectOk "DepositVault(Alice, $10,000)" (txDepositVaultFlat c alice aliceTok aliceRec (10_000 * USDC) true)
  let c := setSlotAndFeed c 11 (100 * USDC) 0
  let c ← expectOk "Crank(11)" (txCrankOracle c)
  let c ← expectOk "Bob TradeWithMatcher(100u long)" (txTradeMatcher c bob bobPfl 0 1 (100 * USDC))
  let c := setSlotAndFeed c 12 (100 * USDC) 0
  let c ← expectOk "Crank(12)" (txCrankOracle c)
  let c ← expectOk "Refresh(12)" (txRefresh c vaultPflKey)
  let alice60 := (recShares c aliceRec * 60) / 100
  expectErr "Alice WithdrawVault(60%) gated @12" VErr.imCapExceeded (txWithdrawVaultOpen c alice aliceTok aliceRec alice60)
  let c ← expectOk "Alice RequestWithdrawVault(60%)" (txRequestWithdrawVault c alice aliceRec alice60)
  let c ← expectOk "Alice RequestVaultAmmExit (12 -> 112)" (txRequestVaultAmmExit c)
  need "exit armed 12 -> 112" (ammExitReq c == 12 && ammExitUnl c == 112)
  let aliceTok0 := tokBal c aliceTok
  let bobTok0 := tokBal c bobTok

  -- control G: the 12262dc guard. At 112 (unlocked) the #181 sequence now fails at Op 8.
  let c112 := setSlotAndFeed c 112 (100 * USDC) 0
  let c112 ← expectOk "G Crank(112)" (txCrankOracle c112)
  let c112 ← expectOk "G Refresh(112)" (txRefresh c112 vaultPflKey)
  let (_, _, imG, reG) := gateNums c112
  let depG : UInt64 := (UInt64.ofNat (5 * imG - reG)) + 1 * USDC
  let g ← expectOk "G Bob DepositVault(D) @112" (txDepositVaultOpen c112 bob bobTok bobRec depG true)
  expectErr "G CancelVaultAmmExit @112 rejected by the #181 fix" VErr.withdrawAlreadyPending (txCancelVaultAmmExit g)
  -- control B0 (no Bob): unlocked reduce-only exit pays Alice
  let cR ← expectOk "B0 reducing fill (Bob sells 60u) admitted while unlocked" (txTradeMatcher c112 bob bobPfl 1 1 (60 * USDC))
  let cR ← expectOk "B0 Alice WithdrawVault(60%) after unwind" (txWithdrawVaultOpen cR alice aliceTok aliceRec alice60)
  IO.println s!"  B0 Alice paid {(tokBal cR aliceTok).toNat - aliceTok0.toNat} atoms"

  -- residual: the same sequence ONE SLOT EARLIER (111 < exitUnlockSlot 112)
  IO.println "\n--- F1 cycle 1 @111 (exitUnlockSlot - 1): Deposit(D) -> Cancel -> Trade(1u) ---"
  let t := setSlotAndFeed c 111 (100 * USDC) 0
  let t ← expectOk "Crank(111)" (txCrankOracle t)
  let t ← expectOk "Refresh(111)" (txRefresh t vaultPflKey)
  expectErr "control: CancelVaultAmmExit @111 without deposit" VErr.withdrawAlreadyPending (txCancelVaultAmmExit t)
  let (_, _, im1, re1) := gateNums t
  let dep : UInt64 := (UInt64.ofNat (5 * im1 - re1)) + 1 * USDC
  IO.println s!"  D = 5*IM - remEq + $1 = {dep}"
  let t ← expectOk "F1 Bob DepositVault(D) @111" (txDepositVaultOpen t bob bobTok bobRec dep true)
  let t ← expectOk "F1 CancelVaultAmmExit @111 (pending 60% still queued)" (txCancelVaultAmmExit t)
  need "F1 exit cleared before it unlocked" (ammExitReq t == 0 && ammExitUnl t == 0)
  let t ← expectOk "F1 Bob TradeWithMatcher(1u long) @111" (txTradeMatcher t bob bobPfl 0 1 (1 * USDC))
  expectErr "F1 Alice 60% blocked @111" VErr.imCapExceeded (txWithdrawVaultOpen t alice aliceTok aliceRec alice60)
  let t := setSlotAndFeed t 112 (100 * USDC) 0
  let t ← expectOk "Crank(112)" (txCrankOracle t)
  let t ← expectOk "Refresh(112)" (txRefresh t vaultPflKey)
  let t ← expectOk "F1 Bob WithdrawVault(all) @112" (txWithdrawVaultOpen t bob bobTok bobRec (recShares t bobRec))
  expectErr "F1 Alice 60% blocked @112 (exit never unlocked)" VErr.imCapExceeded (txWithdrawVaultOpen t alice aliceTok aliceRec alice60)
  let t ← expectOk "F1 Alice re-arms RequestVaultAmmExit @112 (unlock 212)" (txRequestVaultAmmExit t)
  need "re-armed 112 -> 212" (ammExitReq t == 112 && ammExitUnl t == 212)

  IO.println "\n--- F1 cycle 2 @211 (repeatability) ---"
  let t := setSlotAndFeed t 211 (100 * USDC) 0
  let t ← expectOk "Crank(211)" (txCrankOracle t)
  let t ← expectOk "Refresh(211)" (txRefresh t vaultPflKey)
  let (_, _, im2, re2) := gateNums t
  let dep2 : UInt64 := (UInt64.ofNat (5 * im2 - re2)) + 1 * USDC
  let t := mkChain t.slot (allKeys.filterMap fun k =>
    if k == bobRec then some (freshAcct bobRec vaultProgId PvRecOff.size) else t.accts k)
  let t ← expectOk "C2 Bob DepositVault(D2) @211" (txDepositVaultOpen t bob bobTok bobRec dep2 true)
  let t ← expectOk "C2 CancelVaultAmmExit @211" (txCancelVaultAmmExit t)
  let t ← expectOk "C2 Bob TradeWithMatcher(1u long) @211" (txTradeMatcher t bob bobPfl 0 1 (1 * USDC))
  let t := setSlotAndFeed t 212 (100 * USDC) 0
  let t ← expectOk "Crank(212)" (txCrankOracle t)
  let t ← expectOk "Refresh(212)" (txRefresh t vaultPflKey)
  let t ← expectOk "C2 Bob WithdrawVault(all) @212" (txWithdrawVaultOpen t bob bobTok bobRec (recShares t bobRec))
  expectErr "C2 Alice 60% still blocked @212" VErr.imCapExceeded (txWithdrawVaultOpen t alice aliceTok aliceRec alice60)
  need "Alice received nothing across both cycles" (tokBal t aliceTok == aliceTok0)
  IO.println s!"  after 2 cycles: totalIm={pflIm t vaultPflKey} exitReq={ammExitReq t} exitUnl={ammExitUnl t} bobTokDelta={((tokBal t bobTok).toNat : Int) - bobTok0.toNat}"
  IO.println "\nF1: ALL CHECKS PASSED"

#eval reviewPre

end LeancoreC1
