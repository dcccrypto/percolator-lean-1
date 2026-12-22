import Percolator.Core.Dispatch
import LeanSVM.Verify.WitnessAuto

/-!
Op 13 `ClearDeadLeg` on a WINDDOWN market, reached from genesis through real instructions on the real
`Percolator.Core.entrypoint` (serializeTx / commitTx, default SPL and System CPI handler).

Genesis -> InitDex (0) -> CreateMarket W, E (2) -> InitPortfolio (5) -> Deposit (6) -> Trade (11)
-> UpdateOracle (4) until W's feed stops -> StartWindDown (14) -> RefreshLeg (10) on E -> ClearDeadLeg (13) on W.
-/
namespace Percolator.Hunt.Flow
open LeanSVM LeanSVM.Verify Percolator

/-! ## byte helpers -/
def setU8 (ba : ByteArray) (off : Nat) (v : UInt8) : ByteArray := if off < ba.size then ba.set! off v else ba
def setU64 (ba : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  (List.range 8).foldl (fun b i => setU8 b (off + i) (v >>> (8 * i).toUInt64).toUInt8) ba
def setPubkey (ba : ByteArray) (off : Nat) (pk : Pubkey) : ByteArray :=
  setU64 (setU64 (setU64 (setU64 ba off pk.w0) (off + 8) pk.w1) (off + 16) pk.w2) (off + 24) pk.w3
def zeroBytes (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-! ## keys -/
def mk (t : UInt64) : Pubkey := ⟨t, 0xA1A1, 0xB2B2, 0xC3C3⟩
def corePid := mk 1
def sysKey : Pubkey := Pubkey.zero
def dexK := mk 10
def wK := mk 11
def eK := mk 12
def mintK := mk 13
def oracK := mk 14        -- oracle authority (a plain signer key; Core only compares the key)
def adminK := mk 15
def alice := mk 40
def aliceTok := mk 41
def alicePfl := mk 42
def bob := mk 50
def bobTok := mk 51
def bobPfl := mk 52
def carol := mk 60       -- buffer sponsor
def carolTok := mk 61

def bytesToPubkey (bs : List UInt8) : Pubkey := byteArrayReadPubkey (ByteArray.mk bs.toArray) 0
def u32ToLeBytes (v : UInt32) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]
def findPda3 (pid : Pubkey) (tag : UInt32) (key : Pubkey) : Pubkey × UInt8 :=
  let rec go : Nat → Pubkey × UInt8
    | 0 => (Pubkey.zero, 0)
    | n + 1 =>
      let b : UInt8 := UInt8.ofNat n
      let seeds := u32ToLeBytes tag ++ LeanSVM.Verify.pubkeyToBytes key ++ [b]
      let digest := LeanSVM.Sha256.hash (seeds ++ LeanSVM.Verify.pubkeyToBytes pid ++ pdaMarkerBytes)
      if LeanSVM.Ed25519.isOffCurveBytes digest then (bytesToPubkey digest, b) else go n
  go 256
def vaultInfo := findPda3 corePid TAG_DEX_VAULT dexK
def vaultPda := vaultInfo.1
def vaultBump := vaultInfo.2

/-! ## genesis -/
def USDC : UInt64 := 1_000_000
def mkSplMint (decimals : UInt8) : ByteArray := setU8 (setU8 (zeroBytes 82) 44 decimals) 45 1
def mkTok (mint owner : Pubkey) (amount : UInt64) : ByteArray :=
  setU8 (setU64 (setPubkey (setPubkey (zeroBytes 165) 0 mint) 32 owner) 64 amount) 108 1
def progAcct (k : Pubkey) : ChainAcct := { key := k, owner := Pubkey.zero, lamports := 1, data := ByteArray.empty, executable := true }
def wallet (k : Pubkey) : ChainAcct := { key := k, owner := Pubkey.zero, lamports := 10_000_000_000, data := ByteArray.empty }
def tokAcct (k owner : Pubkey) (amt : UInt64) : ChainAcct :=
  { key := k, owner := splTokenProgId, lamports := 2_039_280, data := mkTok mintK owner amt }
def freshAcct (k owner : Pubkey) (size : Nat) : ChainAcct :=
  { key := k, owner := owner, lamports := 10_000_000, data := zeroBytes size }

def genesisAccts : List ChainAcct :=
  [ progAcct sysKey, progAcct splTokenProgId, progAcct corePid,
    { key := mintK, owner := splTokenProgId, lamports := 1_461_600, data := mkSplMint 6 },
    wallet adminK, wallet oracK, wallet alice, wallet bob, wallet carol,
    tokAcct aliceTok alice (1_000 * USDC), tokAcct bobTok bob (1_000 * USDC), tokAcct carolTok carol (100 * USDC),
    { key := vaultPda, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty },
    freshAcct dexK corePid Dex.size.toNat, freshAcct wK corePid Market.size.toNat, freshAcct eK corePid Market.size.toNat,
    freshAcct alicePfl corePid PflOff.size.toNat, freshAcct bobPfl corePid PflOff.size.toNat ]

def allKeys : List Pubkey := genesisAccts.map (·.key)

/-- Rebuild the account map so repeated `commitTx` layers do not stack. -/
def materialize (c : Chain) : Chain :=
  { WitnessAuto.mkChain c.slot (allKeys.filterMap fun k => c.accts k) with
    epochStartTimestamp := c.epochStartTimestamp, epoch := c.epoch, leaderScheduleEpoch := c.leaderScheduleEpoch,
    unixTimestamp := c.unixTimestamp, rent := c.rent }

def genesis : Chain := WitnessAuto.mkChain 10 genesisAccts
def atSlot (c : Chain) (s : UInt64) : Chain := { c with slot := s }

/-- One real Core transaction. Returns the Core return code and the committed chain (unchanged on failure). -/
def tx (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg ix corePid)
  (rc, if rc == 0 then materialize (commitTx c ms sg post) else c)

def Wr (k : Pubkey) : TxAccMeta := ⟨k, true⟩
def Rd (k : Pubkey) : TxAccMeta := ⟨k, false⟩

/-! ## instructions -/
def ixInitDex : ByteArray :=
  setU64 (setU8 (setU8 (setU8 (setU8 (zeroBytes 12) 0 IxOp.initDex) 1 vaultBump) 2 6) 3 0) 4 2_039_280

/-- imBps 10%, mmBps 5%, liqFee 1%, no trade fee, maxMove `mv` bps, maxOi 10,000 units, maxStaleness `stale`, minMm $1, maxFront 50%. -/
def ixCreateMarket (mv stale : UInt64) : ByteArray :=
  let b := setU8 (zeroBytes 131) 0 IxOp.createMarket
  let b := setU64 b 1 (100 * USDC)
  let b := setU64 b 9 1_000
  let b := setU64 b 17 500
  let b := setU64 b 25 100
  let b := setU64 b 33 0
  let b := setU64 b 41 mv
  let b := setU64 b 49 (10_000 * USDC)
  let b := setU64 b 65 stale
  let b := setU64 b 73 (1 * USDC)
  b

def ixOp (op : UInt8) : ByteArray := setU8 (zeroBytes 1) 0 op
def ixU64 (op : UInt8) (v : UInt64) : ByteArray := setU64 (setU8 (zeroBytes 9) 0 op) 1 v
def ixOracle (p : UInt64) : ByteArray := setU64 (setU8 (zeroBytes 18) 0 IxOp.updateOracle) 1 p
def ixTrade (mode : UInt8) (qty px : UInt64) : ByteArray :=
  setU64 (setU64 (setU8 (setU8 (zeroBytes 18) 0 IxOp.trade) 1 mode) 2 qty) 10 px

def txInitDex (c : Chain) := tx c [Wr dexK, Wr adminK, Rd mintK, Wr vaultPda, Rd splTokenProgId, Rd sysKey] [adminK] ixInitDex
def txCreateMarket (c : Chain) (m : Pubkey) (mv stale : UInt64) := tx c [Wr dexK, Wr m, Rd mintK, Rd oracK] [] (ixCreateMarket mv stale)
def txInitPfl (c : Chain) (owner pfl : Pubkey) := tx c [Rd dexK, Wr pfl, Rd owner] [owner] (ixOp IxOp.initPortfolio)
def txDeposit (c : Chain) (owner tok pfl : Pubkey) (amt : UInt64) :=
  tx c [Wr dexK, Wr pfl, Rd owner, Wr tok, Rd mintK, Wr vaultPda, Rd splTokenProgId] [owner] (ixU64 IxOp.depositCollateral amt)
def txDepBuf (c : Chain) (m : Pubkey) (amt : UInt64) :=
  tx c [Wr dexK, Wr m, Rd carol, Wr carolTok, Rd mintK, Wr vaultPda, Rd splTokenProgId] [carol] (ixU64 IxOp.depositBuffer amt)
def txOracle (c : Chain) (m : Pubkey) (p : UInt64) := tx c [Wr m, Rd oracK] [oracK] (ixOracle p)
/-- `longer` is long, `shorter` is short on market `m`; `trail` are the other markets the longer / shorter hold legs in. -/
def txTrade (c : Chain) (m : Pubkey) (pl ol ps os : Pubkey) (qty px : UInt64) (trail : List Pubkey) :=
  tx c ([Wr dexK, Wr m, Wr pl, Rd ol, Wr ps, Rd os] ++ trail.map Rd) [ol, os] (ixTrade 0 qty px)

def mktOf (c : Chain) (k : Pubkey) : Market := Market.readBytes (c.acctOrEmpty k).data
def dexOf (c : Chain) (k : Pubkey) : Dex := Dex.readBytes (c.acctOrEmpty k).data
def hdrOf (c : Chain) (k : Pubkey) : PortfolioHeader := PortfolioHeader.readBytes (c.acctOrEmpty k).data
def legOf (c : Chain) (k : Pubkey) (j : Nat) : Leg := portfolioLayout.readSlotBytes (c.acctOrEmpty k).data j


def txRefresh (c : Chain) (m pfl : Pubkey) := tx c [Wr dexK, Wr m, Wr pfl] [] (setU8 (setU8 (zeroBytes 2) 0 IxOp.refreshLeg) 1 0)
def txWindDown (c : Chain) (m : Pubkey) := tx c [Wr m] [] (ixOp IxOp.startWindDown)
/-- ClearDeadLeg: dex, market, portfolio, then the portfolio's other markets (read-only) for the freshness walk. -/
def txClear (c : Chain) (m pfl : Pubkey) (trail : List Pubkey) := tx c ([Wr dexK, Wr m, Wr pfl] ++ trail.map Rd) [] (ixOp IxOp.clearDeadLeg)

structure Run where
  c : Chain
  slot : UInt64
  pW : UInt64
  pE : UInt64
  bad : Nat   -- transactions that failed

/-- The maximum one-update move: the program accepts `diff <= oldP * maxMoveBps / 10000` (floor). -/
def nextPx (p target : UInt64) : UInt64 := let n := p - p * 50 / 10000; if n < target then target else n

def step (r : Run) (tW tE : UInt64) : Run :=
  let slot := r.slot + 2
  let c := atSlot r.c slot
  let (a, c) := if r.pW > tW then txOracle c wK (nextPx r.pW tW) else (0, c)
  let (b, c) := if r.pE > tE then txOracle c eK (nextPx r.pE tE) else (0, c)
  { c := c, slot := slot, pW := if r.pW > tW then nextPx r.pW tW else r.pW,
    pE := if r.pE > tE then nextPx r.pE tE else r.pE,
    bad := r.bad + (if a == 0 then 0 else 1) + (if b == 0 then 0 else 1) }

def drive (r : Run) (tW tE : UInt64) : Nat → Run
  | 0 => r
  | n + 1 => drive (step r tW tE) tW tE n

def line (c : Chain) : String :=
  let a := hdrOf c alicePfl
  let b := hdrOf c bobPfl
  s!"alice cap={a.capital} lockMm={a.totalLockedMm} totMm={a.totalMm} | bob cap={b.capital}"

def legLine (c : Chain) (p : Pubkey) (j : Nat) : String :=
  let l := legOf c p j
  s!"leg{j}: side={l.side} lockedMm={l.lockedMm} posPnl={l.posPnl} lastRefresh={l.lastRefreshSlot}"

def mktLine (c : Chain) (m : Pubkey) : String :=
  let x := mktOf c m
  s!"status={x.status} mark={x.markPrice} buffer={x.buffer} cumBadDebtPaid={x.cumBadDebtPaid} rPool={x.realizedPool} insurance={x.insurance} totPosPnl={x.totalPosPnl} oiL={x.oiLong} oiS={x.oiShort}"

/-- Genesis, markets, funding, buffer, and the hedged trades. `withE`: Alice also shorts E (the hedge). -/
def setup (withE : Bool) (dep buf : UInt64) : UInt64 × Chain :=
  let (r1, c) := txInitDex genesis
  let (r2, c) := txCreateMarket c wK 50 100
  let (r3, c) := txCreateMarket c eK 50 100
  let (r4, c) := txInitPfl c alice alicePfl
  let (r5, c) := txInitPfl c bob bobPfl
  let (r6, c) := txDeposit c alice aliceTok alicePfl dep
  let (r7, c) := txDeposit c bob bobTok bobPfl (500 * USDC)
  let (r8, c) := if buf == 0 then (0, c) else txDepBuf c wK buf
  let c := atSlot c 12
  let (r9, c) := txTrade c wK alicePfl alice bobPfl bob (2 * USDC) (100 * USDC) []
  let (r10, c) := if withE then txTrade c eK bobPfl bob alicePfl alice (2 * USDC) (100 * USDC) [wK] else (0, c)
  (r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 + r10, c)



/-- Both feeds fall 17.5% (100 -> 82.5), one move per two slots, then W's feed stops. -/
def moved (withE : Bool) (dep buf : UInt64) : Run :=
  drive ⟨(setup withE dep buf).2, 12, 100 * USDC, 100 * USDC, 0⟩ (82_500_000) (82_500_000) 60


def ixLiq (mode : UInt8) : ByteArray := setU8 (setU8 (zeroBytes 10) 0 IxOp.liquidate) 1 mode
def txLiq (c : Chain) (mode : UInt8) (m pfl : Pubkey) (trail : List Pubkey) (sg : List Pubkey) :=
  tx c ([Wr dexK, Wr m, Wr pfl, Wr carolTok, Rd mintK, Wr vaultPda, Rd splTokenProgId] ++ trail.map Rd) sg (ixLiq mode)

/-- Everything that happens from the stalled feed to the write-off, as numbers. -/
def story (name : String) (withE : Bool) (dep buf : UInt64) (bobFirst : Bool := false) : List String × List UInt64 :=
  let r := moved withE dep buf
  let c := r.c
  let trail := if withE then [eK] else []
  -- slot 132: W's feed has been silent since slot 90 but is still fresh. Baseline (#336): refresh the E leg, then Mode 0.
  let (rcRefW, _) := txRefresh c wK alicePfl
  let (rcLiq0, _) := txLiq c 0 wK alicePfl trail []
  let (rcRE, cE) := if withE then txRefresh c eK alicePfl else (0, c)
  let (rcLiq0b, aLiq) := txLiq cE 0 wK alicePfl trail []
  -- keep E alive, let W go stale, anyone starts the wind-down
  let c := atSlot c 150
  let (rcE, c) := if withE then txOracle c eK (82_500_000) else (0, c)
  let c := atSlot c 191
  let (rcWd, c) := txWindDown c wK
  let pre := c
  let (rcRefW2, _) := txRefresh pre wK alicePfl
  let (rcLiqWd, _) := txLiq pre 0 wK alicePfl trail []
  -- `bobFirst`: somebody refreshes Bob's E leg first, so his E loss is paid into E's pool
  let (_, pre) := if bobFirst then txRefresh pre eK bobPfl else (0, pre)
  let (rcRefE, c) := if withE then txRefresh pre eK alicePfl else (0, pre)
  let before := c
  let (rcClr, after) := txClear c wK alicePfl trail
  -- Bob (the W winner) refreshes his W leg afterwards
  let (rcBob, bobC) := txRefresh after wK bobPfl
  ([ s!"=== {name}: withE={withE} aliceDeposit={dep} buffer={buf}",
    s!"setup+moves: bad txs {r.bad}, slot={r.slot}, pW={r.pW}, pE={r.pE}",
    s!"slot 132 (W fresh, bankrupt on its own): RefreshLeg W rc={rcRefW}; Liquidate mode0 rc={rcLiq0}; after Alice's E refresh rc={rcRE}: Liquidate mode0 rc={rcLiq0b}",
    s!"   ACTIVE-path (#336) result: W {mktLine aLiq wK}",
    s!"slot 150 E oracle rc={rcE}; slot 191 StartWindDown W rc={rcWd}; RefreshLeg W rc={rcRefW2}; Liquidate mode0 on the WINDDOWN market rc={rcLiqWd}; Alice RefreshLeg E rc={rcRefE}",
    s!"BEFORE Op 13: W {mktLine before wK}",
    s!"BEFORE Op 13: {line before}; {legLine before alicePfl 0}; {legLine before alicePfl 1}",
    s!"Op 13 rc={rcClr}",
    s!"AFTER  Op 13: W {mktLine after wK}",
    s!"AFTER  Op 13: {line after}; {legLine after alicePfl 0}; {legLine after alicePfl 1}",
    s!"Bob refreshes W rc={rcBob}: {line bobC}; {legLine bobC bobPfl 0}; W {mktLine bobC wK}" ],
  -- (Op 13 rc, W buffer after, cumBadDebtPaid after, W realizedPool after, Alice capital after, Alice E posPnl after)
  [rcClr, (mktOf after wK).buffer, (mktOf after wK).cumBadDebtPaid, (mktOf after wK).realizedPool, (hdrOf after alicePfl).capital,
   if withE then (legOf after alicePfl 1).posPnl else 0])


/-- Run a world, fail the file if the numbers differ from `want`, print the transcript. -/
def check (name : String) (withE : Bool) (dep buf : UInt64) (want : List UInt64) (bobFirst : Bool := false) : IO Unit := do
  let (lines, nums) := story name withE dep buf bobFirst
  for l in lines do IO.println l
  if nums != want then throw (IO.userError s!"{name}: got {nums}, expected {want}")

-- hedged world: the Op 13 write-off charges W's buffer 3.25 although Alice's E leg holds lock 8.25 and gain 35
#eval check "A hedged, buffer 10" true (40 * USDC) (10 * USDC) [0, 6_750_000, 3_250_000, 35_000_000, 0, 35_000_000]
-- isolated W-only portfolio with the same W resources: the same 3.25
#eval check "B isolated W-only, same W resources (21.75 free + 10 lock)" false (31_750_000) (10 * USDC) [0, 6_750_000, 3_250_000, 35_000_000, 0, 0]
-- hedged world with an empty buffer: realizedPool is 3.25 short of the winners' 35
#eval check "C hedged, empty buffer" true (40 * USDC) 0 [0, 0, 0, 31_750_000, 0, 35_000_000]

-- order matters (#125): if Bob's E loss is paid before Alice's E leg is refreshed, her gain is cash and covers W: nothing is written off
#eval check "D hedged, Bob's E leg refreshed first" true (40 * USDC) (10 * USDC) [0, 10_000_000, 0, 35_000_000, 31_750_000, 0] true

end Percolator.Hunt.Flow
