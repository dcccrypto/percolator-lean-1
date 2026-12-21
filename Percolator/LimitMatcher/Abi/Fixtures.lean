import Percolator.LimitMatcher.Audit.LimitMatcher
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.LimitMatcher.Abi.Fixtures

Concrete accounts and transactions for the limit matcher, run against the deployed
`Percolator.LimitMatcher.dispatch` by the `#guard` cases in `Percolator.LimitMatcher.Abi.Cases`
and by the witnesses in `Percolator.LimitMatcher.Proofs.Witness`.

Alice (`ownerKey`) owns book `ctxKey` with a resting limit buy (slot 0: 10 @ 100.0, market 1)
and a resting trailing-stop sell (slot 1: 5, watermark 100.0, trail 1%, market 1).
-/
namespace Percolator.LimitMatcher.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.LimitMatcher Percolator.LimitMatcher.Audit

abbrev lmPid       : Pubkey := ⟨300, 0, 0, 0⟩
abbrev percProgKey : Pubkey := ⟨301, 0, 0, 0⟩
abbrev ctxKey      : Pubkey := ⟨61, 0, 0, 0⟩
abbrev ownerKey    : Pubkey := ⟨62, 0, 0, 0⟩
abbrev dexKey      : Pubkey := ⟨63, 0, 0, 0⟩
abbrev mktKey      : Pubkey := ⟨64, 0, 0, 0⟩
abbrev lpKey       : Pubkey := ⟨65, 0, 0, 0⟩
abbrev otherKey    : Pubkey := ⟨66, 0, 0, 0⟩
abbrev sysOwnerKey : Pubkey := ⟨67, 0, 0, 0⟩

/-- `n` zero bytes with each `(off, bytes)` written in order. -/
def mkData (n : Nat) (fs : List (Nat × List UInt8)) : ByteArray :=
  ⟨(fs.foldl (fun (acc : List UInt8) (f : Nat × List UInt8) =>
      (List.range acc.length).map fun i =>
        if f.1 ≤ i ∧ i < f.1 + f.2.length then f.2.getD (i - f.1) 0 else acc.getD i 0)
    (List.replicate n 0)).toArray⟩

def u16le (v : Nat) : List UInt8 := [UInt8.ofNat (v % 256), UInt8.ofNat (v / 256)]

/-- Order slot `i` fields: `(type, makerIsBuy, limitPrice, triggerPrice, remainingQty, paramA)`, market 1. -/
def orderBytes (i : Nat) (ty buy : UInt8) (limitP trig rem paramA : UInt64) : List (Nat × List UInt8) :=
  let o := 256 + i * 80
  [ (o, [1, ty, buy, 0, 0xFF]), (o + 8, u64ToLeBytes 1), (o + 16, u64ToLeBytes limitP)
  , (o + 24, u64ToLeBytes trig), (o + 32, u64ToLeBytes rem), (o + 48, u64ToLeBytes paramA) ]

/-- Alice's book (owner recorded as `owner`), paused flag `paused`. -/
def mkBook (owner : Pubkey) (paused : UInt8 := 0) : ChainAcct :=
  ⟨ctxKey, lmPid, 7_000_000,
    mkData 896
      ([ (0, u32ToLeBytes MAGIC_MRET), (144, pubkeyToBytes owner), (176, pubkeyToBytes percProgKey)
       , (208, pubkeyToBytes dexKey), (240, [paused]) ] ++
       orderBytes 0 0 1 100_000_000 0 10 0 ++ orderBytes 1 3 0 0 100_000_000 5 100),
    false⟩

/-- A fresh, program-owned, zeroed 896-byte account (before `InitBook`). -/
def freshBook : ChainAcct := ⟨ctxKey, lmPid, 7_000_000, mkData 896 [], false⟩

/-- A Percolator `Dex` header owned by the Percolator program. -/
def mkDex : ChainAcct :=
  ⟨dexKey, percProgKey, 1_000_000, mkData DexOff.size.toNat [(DexOff.magic.toNat, u32ToLeBytes MAGIC_DEX)], false⟩

/-- A Percolator market 1 of `dexKey`: `ACTIVE`, last oracle at slot 100, max staleness 10, mark 99.0. -/
def mkMkt : ChainAcct :=
  ⟨mktKey, percProgKey, 1_000_000,
    mkData MktOff.size.toNat
      [ (MktOff.magic.toNat, u32ToLeBytes MAGIC_MARKET), (MktOff.dex.toNat, pubkeyToBytes dexKey)
      , (MktOff.marketId.toNat, u64ToLeBytes 1), (MktOff.markPrice.toNat, u64ToLeBytes 99_000_000)
      , (MktOff.lastOracleSlot.toNat, u64ToLeBytes 100), (MktOff.maxStaleness.toNat, u64ToLeBytes 10) ],
    false⟩

/-- A Percolator portfolio of `owner` on `dexKey`, bound to `ctxKey` as its matcher. -/
def mkPfl (owner : Pubkey) : ChainAcct :=
  ⟨lpKey, percProgKey, 1_000_000,
    mkData PflOff.size.toNat
      [ (PflOff.magic.toNat, u32ToLeBytes MAGIC_PORTFOLIO), (PflOff.dex.toNat, pubkeyToBytes dexKey)
      , (PflOff.owner.toNat, pubkeyToBytes owner), (PflOff.matcherCtx.toNat, pubkeyToBytes ctxKey) ],
    false⟩

/-- The `FillOrders` instruction: one offer, taker sells up to 4 of market 1, mark 100.0, max move 5%. -/
def fillIx : ByteArray :=
  ⟨(mkData 80
      [ (0, [2, 1]), (16, u64ToLeBytes 105), (24, u64ToLeBytes 7)
      , (32, [0, 0, 0]), (40, u64ToLeBytes 1), (48, u64ToLeBytes 4), (56, u64ToLeBytes 0)
      , (64, u64ToLeBytes 100_000_000), (72, u64ToLeBytes 500) ]).data⟩

/-- Instructions sysvar with one top-level instruction: Percolator `TradeWithMatcher` (op 23) whose
    accounts 0 / 3 / 5 are `dexKey` / `lpKey` / `ctxKey`, current index 0. -/
def sysvarData : ByteArray :=
  let acc (j : Nat) (k : Pubkey) : Nat × List UInt8 := (6 + 33 * j, 0 :: pubkeyToBytes k)
  mkData 386
    [ (0, u16le 1), (2, u16le 4), (4, u16le 8)
    , acc 0 dexKey, acc 3 lpKey, acc 5 ctxKey
    , (270, pubkeyToBytes percProgKey), (302, u16le 80), (304, [IxOp.tradeWithMatcher]) ]

def sysvarAcct : ChainAcct := ⟨sysvarInstructionsId, sysOwnerKey, 1_000_000, sysvarData, false⟩

/-- A plain wallet. -/
def mkWallet (k : Pubkey) : ChainAcct := ⟨k, ⟨0, 0, 0, 0⟩, 1_000_000_000, ByteArray.empty, false⟩

/-- The Percolator program account. -/
def percProgAcct : ChainAcct := ⟨percProgKey, ⟨0, 0, 0, 0⟩, 1, ByteArray.empty, true⟩

/-! ### Owner edits (Ops 1 / 3 / 4) -/

def editMetas : List TxAccMeta := [⟨ctxKey, true⟩, ⟨ownerKey, false⟩]

/-- Place a limit buy: slot 2, 3 @ 100.0 on market 1, GTC, no OCO. -/
def placeIx : ByteArray :=
  ⟨(mkData 54 [ (0, [1, 2, 0, 1, 0, 0xFF]), (6, u64ToLeBytes 1), (14, u64ToLeBytes 100_000_000)
              , (30, u64ToLeBytes 3) ]).data⟩

def cancelIx : ByteArray := ⟨#[3, 0]⟩
def cancelAllIx : ByteArray := ⟨#[4]⟩

def editChain : Chain := WitnessAuto.mkChain 105 [mkBook ownerKey, mkWallet ownerKey]

/-! ### InitBook (Op 0) -/

def initMetas : List TxAccMeta :=
  [⟨ctxKey, true⟩, ⟨ownerKey, false⟩, ⟨percProgKey, false⟩, ⟨dexKey, false⟩]

def initIx : ByteArray := ⟨#[0]⟩

def initChain : Chain := WitnessAuto.mkChain 105 [freshBook, mkWallet ownerKey, percProgAcct, mkDex]

/-! ### FillOrders (Op 2) -/

def fillMetas : List TxAccMeta := [⟨ctxKey, true⟩, ⟨sysvarInstructionsId, false⟩, ⟨lpKey, false⟩]

def fillChain (pflOwner : Pubkey) : Chain :=
  WitnessAuto.mkChain 105 [mkBook ownerKey, sysvarAcct, mkPfl pflOwner]

/-! ### CrankTrailing (Op 5) -/

def crankMetas : List TxAccMeta := [⟨ctxKey, true⟩, ⟨mktKey, false⟩]

/-- Ratchet slot 1 (the trailing stop). -/
def crankIx : ByteArray := ⟨#[5, 1]⟩

def crankChain (slot : UInt64) : Chain := WitnessAuto.mkChain slot [mkBook ownerKey, mkMkt]

end Percolator.LimitMatcher.Abi
