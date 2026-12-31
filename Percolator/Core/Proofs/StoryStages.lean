import Percolator.Core.Proofs.StoryWorld

/-!
# One history of Core: its stages

What the accounts hold after each operation. Dollars and coins have six decimals.

Ann, Bob and Cleo pay money in. Ann buys 1000 coins from Bob at 1.00, both with a margin of 60%. The price
rises to 1.04 and then to 1.08. There Ann has won 80
and Bob has lost them. Ann is refreshed first, so the cross-margin buffer lends 80 until Bob is refreshed too. Bob's
lock is then smaller than his maintenance margin, and Cleo takes over a part of his position. Ann takes out 100.

Then there is a second market, and Ann buys 10 coins there from Cleo. Both now hold two markets with one margin. The
first market goes to 1.10, so Ann has won 20 more. In the end its price is old, and the second market has a young one.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit

/-! ### The accounts -/

/-- The words of a vault's address, at their places in a DEX. -/
def vaultWords : List (Nat × Nat) := [(0, 7693767361616), (40, 3853522465869253987), (48, 1531741390227436817),
  (56, 1637157852193473385), (64, 15752741216795655482)]
def otherVaultWords : List (Nat × Nat) := [(0, 7685177427024), (40, 13930739570492358708), (48, 14295764848865634767),
  (56, 11692332643263243353), (64, 15841092175849057490)]

/-- A DEX of the mint. The first word is the marker, the bump of the vault and the decimals. -/
def dexOf (vaultIs : List (Nat × Nat)) (nextId : Nat) : Body :=
  ⟨program, 10000000, words 80 ([(8, 12), (72, nextId)] ++ vaultIs)⟩

/-- The market's keys for the cross-margin buffer and the bankruptcy buffer, at their places in a market. -/
def poolWords : List (Nat × Nat) := [(112, 2519544817045158905), (120, 7500280602427027394),
  (128, 15521518179844873505), (136, 15478295245594853938), (144, 5261427106627307706), (152, 15852235105872580425),
  (160, 16721775761512611923), (168, 5205490661961606840)]

/-- A market, with its terms: the same for both. Initial margin 60%, maintenance margin 50%, at most 6% in one step,
fee 0.1%. -/
def marketWith (number status : Nat) (more : List (Nat × Nat)) : Body :=
    ⟨program, 10000000, words Rec.Market.size.toNat ([
  (0, 1407374884900981581 + status * 2 ^ 32), (8, number), (16, 10), (48, 24), (80, 27), (176, 28), (208, 6000),
  (216, 5000), (224, 50), (232, 10), (240, 600), (248, 1000000000000), (256, 1), (264, 100),
    (448, 2 ^ 62)] ++ poolWords ++ more)⟩
/-- An active one. -/
def marketOf (number : Nat) : List (Nat × Nat) → Body := marketWith number 0

/-- A portfolio of this owner. Its first position is at 136. -/
def portfolioOf (owner : Nat) (more : List (Nat × Nat)) : Body :=
  ⟨program, 10000000, words 904 ([(0, 1330398800), (8, 10), (40, owner)] ++ more)⟩

/-! ### The stages -/

/-- Nothing of Core is there: accounts with some SOL that belong to the System program, and the empty account of a
matcher. -/
def nothingYet : World where
  slot := 1000
  dex := ⟨systemProgId, 10000000, ByteArray.empty⟩
  otherDex := ⟨systemProgId, 10000000, ByteArray.empty⟩
  market := ⟨systemProgId, 10000000, ByteArray.empty⟩
  second := ⟨systemProgId, 10000000, ByteArray.empty⟩
  ann := ⟨systemProgId, 10000000, ByteArray.empty⟩
  bob := ⟨systemProgId, 10000000, ByteArray.empty⟩
  cleo := ⟨systemProgId, 10000000, ByteArray.empty⟩
  -- somebody has sent a lamport there
  vault := ⟨systemProgId, 1, ByteArray.empty⟩
  otherVault := ⟨systemProgId, 1, ByteArray.empty⟩
  payer := wallet
  crossMarginBufferPool := ⟨systemProgId, 1, ByteArray.empty⟩
  bankruptcyBufferPool := ⟨systemProgId, 1, ByteArray.empty⟩
  crossMarginBufferReceipt := ⟨systemProgId, 10000000, ByteArray.empty⟩
  bankruptcyBufferReceipt := ⟨systemProgId, 10000000, ByteArray.empty⟩
  quotes := ⟨matcher, 10000000, words 144 []⟩
  annHas := 5000000000
  bobHas := 5000000000
  cleoHas := 5000000000
  poolHas := 5000000000

/-- The System program has given seven accounts to Core. All their bytes are 0. -/
def blank : World := { nothingYet with
    dex := ⟨program, 10000000, words 80 []⟩
    otherDex := ⟨program, 10000000, words 80 []⟩
    market := ⟨program, 10000000, words Rec.Market.size.toNat []⟩
    second := ⟨program, 10000000, words Rec.Market.size.toNat []⟩
    ann := ⟨program, 10000000, words 904 []⟩
    bob := ⟨program, 10000000, words 904 []⟩
    cleo := ⟨program, 10000000, words 904 []⟩ }

/-- Op 0: a DEX for the token. -/
def withDex : World := { blank with
    dex := dexOf vaultWords 1
    vault := tokensOf vault 0
    payer := ⟨systemProgId, 1000000001 - tokenRent, ByteArray.empty⟩ }

/-- Op 0: another DEX for the same token. -/
def withBoth : World := { withDex with
    otherDex := dexOf otherVaultWords 1
    otherVault := tokensOf otherVault 0
    payer := ⟨systemProgId, 1000000002 - 2 * tokenRent, ByteArray.empty⟩ }

/-- Op 2: a market. It has no price yet. -/
def withMarket : World := { withBoth with
    dex := dexOf vaultWords 2
    market := marketOf 1 [
      (288, 1000), (296, 4611686018427387904), (304, 4611686018427387904), (312, 4611686018427387904)] }

/-- Op 5: Ann makes a portfolio. -/
def withAnn : World := { withMarket with ann := portfolioOf 21 [] }

/-- Op 5: Bob. -/
def withBob : World := { withAnn with bob := portfolioOf 29 [] }

/-- Op 5: Cleo. -/
def withCleo : World := { withBob with cleo := portfolioOf 23 [] }

/-- Op 6: Ann pays 1000 dollars in. -/
def annPaid : World := { withCleo with
    ann := portfolioOf 21 [(104, 1000000000)]
    vault := tokensOf vault 1000000000
    annHas := 4000000000 }

/-- Op 6: Bob pays 610 in. -/
def bobPaid : World := { annPaid with
    bob := portfolioOf 29 [(104, 610000000)]
    vault := tokensOf vault 1610000000
    bobHas := 4390000000 }

/-- Op 6: Cleo pays 2000 in. -/
def cleoPaid : World := { bobPaid with
    cleo := portfolioOf 23 [(104, 2000000000)]
    vault := tokensOf vault 3610000000
    cleoHas := 3000000000 }

/-- The System program has given the BufferPools program two accounts, for two receipts. All their bytes are 0. -/
def receiptsBlank : World := { cleoPaid with
    crossMarginBufferReceipt := ⟨crossMarginFunder, 10000000, words 128 []⟩
    bankruptcyBufferReceipt := ⟨crossMarginFunder, 10000000, words 128 []⟩ }

/-- What the account of a pool needs to stay. -/
def poolRent : UInt64 := UInt64.ofNat (rentExemptMinBalance ({} : RentSysvar) 168)

/-- A pool of this market for a DEX of this mint, with no waiting times. The first word is the marker, the bump of its
address and its kind. -/
def poolOf (first shares : Nat) : Body := ⟨crossMarginFunder, poolRent, words 168 ([
  (0, first), (16, shares), (24, 1), (56, 10), (88, 18), (120, 12), (160, 1)])⟩
def crossMarginBufferPoolOf : Nat → Body := poolOf (1347636809 + 254 * 2 ^ 32)
def bankruptcyBufferPoolOf : Nat → Body := poolOf (1347636809 + 253 * 2 ^ 32 + 2 ^ 40)

/-- A receipt of this pool for `saver`. Its shares were paid for in slot 1000. -/
def receiptOf (pool : List (Nat × Nat)) (shares : Nat) : Body := ⟨crossMarginFunder, 10000000, words 128 ([
  (0, 1381191241), (8, shares), (48, 39), (80, 1000), (104, 1000), (120, shares)] ++ pool)⟩

/-- `InitPool` for the cross-margin buffer, its part in the System program: the account of the pool, with rent, all 0.
    -/
def crossMarginBufferMarked : World := { receiptsBlank with
    crossMarginBufferPool := ⟨crossMarginFunder, poolRent, words 168 []⟩
    payer := ⟨systemProgId, 1000000003 - 2 * tokenRent - poolRent, ByteArray.empty⟩ }
/-- Then the pool is written. -/
def crossMarginBufferMade : World := { crossMarginBufferMarked with crossMarginBufferPool := crossMarginBufferPoolOf 0 }

/-- `InitPool` for the bankruptcy buffer. -/
def bankruptcyBufferMarked : World := { crossMarginBufferMade with
    bankruptcyBufferPool := ⟨crossMarginFunder, poolRent, words 168 []⟩
    payer := ⟨systemProgId, 1000000004 - 2 * tokenRent - 2 * poolRent, ByteArray.empty⟩ }
def bankruptcyBufferMade : World := { bankruptcyBufferMarked with bankruptcyBufferPool := bankruptcyBufferPoolOf 0 }

/-- `Deposit` of 1600 into the cross-margin buffer pool: the shares are written, and Core is not called yet. The first
    1000 shares
belong to nobody. -/
def crossMarginBufferShared : World := { bankruptcyBufferMade with
    crossMarginBufferPool := crossMarginBufferPoolOf 1600000000
    crossMarginBufferReceipt := receiptOf [(16, 2519544817045158905), (24, 7500280602427027394), (32,
        15521518179844873505),
      (40, 15478295245594853938)] 1599999000 }

/-- Op 8, called by the BufferPools program: 1600 into the cross-margin buffer. -/
def crossMarginBacked : World := { crossMarginBufferShared with
    market := marketOf 1 [
      (288, 1000), (296, 4611686018427387904), (304, 4611686018427387904), (312, 4611686018427387904),
      (368, 1600000000)]
    vault := tokensOf vault 5210000000
    poolHas := 3400000000 }

/-- `Deposit` of 100 into the bankruptcy buffer pool, before Core is called. -/
def bankruptcyBufferShared : World := { crossMarginBacked with
    bankruptcyBufferPool := bankruptcyBufferPoolOf 100000000
    bankruptcyBufferReceipt := receiptOf [(16, 5261427106627307706), (24, 15852235105872580425), (32,
        16721775761512611923),
      (40, 5205490661961606840)] 99999000 }

/-- Op 24, called by the BufferPools program: 100 into the bankruptcy buffer. -/
def bankruptcyBacked : World := { bankruptcyBufferShared with
    market := marketOf 1 [
      (288, 1000), (296, 4611686018427387904), (304, 4611686018427387904), (312, 4611686018427387904),
      (368, 1600000000), (392, 100000000)]
    vault := tokensOf vault 5310000000
    poolHas := 3300000000 }

/-- Time passes. -/
def nextSlot : World := { bankruptcyBacked with slot := 1001 }

/-- Op 4: the first price, 1.00. -/
def priced : World := { nextSlot with
    market := marketOf 1 [(280, 1000000), (288, 1001), (296, 4611686018427387904), (304, 4611686028427387904),
      (312, 4611686008427387904), (368, 1600000000), (392, 100000000)] }

/-- Op 11: Ann buys 1000 coins from Bob, both with a margin of 600. -/
def traded : World := { priced with
    market := marketOf 1 [(280, 1000000), (288, 1001), (296, 4611686018427387904), (304, 4611686028427387904),
      (312, 4611686008427387904), (320, 1000000000), (328, 1000000000), (336, 1000000000), (344, 1000000000),
      (352, 2), (368, 1600000000), (392, 100000000), (400, 2000000), (440, 1001)]
    ann := portfolioOf 21 [
      (104, 499000000), (112, 500000000), (120, 500000000), (128, 600000000), (136, 257), (144, 1), (152, 18),
      (184, 1000000000), (192, 4611686028427387904), (208, 500000000), (216, 600000000), (224, 500000000)]
    bob := portfolioOf 29 [
      (104, 109000000), (112, 500000000), (120, 500000000), (128, 600000000), (136, 513), (144, 1), (152, 18),
      (184, 1000000000), (192, 4611686008427387904), (208, 500000000), (216, 600000000), (224, 500000000)] }

/-- Time passes. -/
def between : World := { traded with slot := 1005 }

/-- Op 4: the price is 1.04. -/
def nudged : World := { between with
    market := marketOf 1 [(280, 1040000), (288, 1005), (296, 4611686018427387904), (304, 4611686028827387904),
      (312, 4611686008027387904), (320, 1000000000), (328, 1000000000), (336, 1000000000), (344, 1000000000),
      (352, 2), (368, 1600000000), (392, 100000000), (400, 2000000), (440, 1001)] }

/-- Time passes. -/
def later : World := { nudged with slot := 1010 }

/-- Op 4: the price is 1.08 now. -/
def moved : World := { later with
    market := marketOf 1 [(280, 1080000), (288, 1010), (296, 4611686018427387904), (304, 4611686029227387904),
      (312, 4611686007627387904), (320, 1000000000), (328, 1000000000), (336, 1000000000), (344, 1000000000),
      (352, 2), (368, 1600000000), (392, 100000000), (400, 2000000), (440, 1001)] }

/-- Op 10: Ann has won 80. Bob has not paid yet, so the cross-margin buffer lends it. -/
def annFresh : World := { moved with
    market := marketOf 1 [(280, 1080000), (288, 1010), (296, 4611686018427387904), (304, 4611686029227387904),
      (312, 4611686007627387904), (320, 1000000000), (328, 1000000000), (336, 1000000000), (344, 1000000000),
      (352, 2), (368, 1520000000), (384, 80000000), (392, 100000000), (400, 2000000), (440, 1001)]
    ann := portfolioOf 21 [
      (104, 539000000), (112, 540000000), (120, 540000000), (128, 648000000), (136, 257), (144, 1), (152, 18),
      (184, 1000000000), (192, 4611686029227387904), (208, 540000000), (216, 648000000), (224, 540000000)] }

/-- Op 10: Bob pays the 80, and the cross-margin buffer has its money back. His lock is not full. -/
def bobFresh : World := { annFresh with
    market := marketOf 1 [(280, 1080000), (288, 1010), (296, 4611686018427387904), (304, 4611686029227387904),
      (312, 4611686007627387904), (320, 1000000000), (328, 1000000000), (336, 1000000000), (344, 1000000000),
      (352, 2), (368, 1600000000), (392, 100000000), (400, 2000000), (440, 1001)]
    bob := portfolioOf 29 [
      (112, 529000000), (120, 540000000), (128, 648000000), (136, 513), (144, 1), (152, 18), (184, 1000000000),
      (192, 4611686007627387904), (208, 540000000), (216, 648000000), (224, 529000000)] }

/-- Op 15: Cleo takes over the part of his position that is needed for a full lock. -/
def taken : World := { bobFresh with
    market := marketOf 1 [(280, 1080000), (288, 1010), (296, 4611686018427387904), (304, 4611686029227387904),
      (312, 4611686007627387904), (320, 1000000000), (328, 1000000000), (336, 1000000000), (344, 1000000000),
      (352, 3), (368, 1600000000), (392, 100000000), (400, 2000000), (440, 1001)]
    bob := portfolioOf 29 [
      (104, 6), (112, 528888883), (120, 528888883), (128, 634666659), (136, 513), (144, 1), (152, 18),
      (184, 979423856), (192, 4611686007627387904), (208, 528888883), (216, 634666659), (224, 528888883)]
    cleo := portfolioOf 23 [
      (104, 1988999993), (112, 11111118), (120, 11111118), (128, 13333342), (136, 513), (144, 1), (152, 18),
      (184, 20576144), (192, 4611686007627387904), (208, 11111118), (216, 13333342), (224, 11111118)] }

/-- Op 6: Cleo pays 5 into the portfolio of Ann. -/
def helped : World := { taken with
    ann := portfolioOf 21 [
      (104, 544000000), (112, 540000000), (120, 540000000), (128, 648000000), (136, 257), (144, 1), (152, 18),
      (184, 1000000000), (192, 4611686029227387904), (208, 540000000), (216, 648000000), (224, 540000000)]
    vault := tokensOf vault 5315000000
    cleoHas := 2995000000 }

/-- Op 7: Ann takes out 100, with her position open. -/
def annOut : World := { helped with
    ann := portfolioOf 21 [
      (104, 444000000), (112, 540000000), (120, 540000000), (128, 648000000), (136, 257), (144, 1), (152, 18),
      (184, 1000000000), (192, 4611686029227387904), (208, 540000000), (216, 648000000), (224, 540000000)]
    vault := tokensOf vault 5215000000
    annHas := 4100000000 }

/-- Op 2: a second market, with the same terms. -/
def withSecond : World := { annOut with
    dex := dexOf vaultWords 3
    second := marketOf 2 [
      (288, 1010), (296, 4611686018427387904), (304, 4611686018427387904), (312, 4611686018427387904)] }

/-- Time passes. -/
def soon : World := { withSecond with slot := 1011 }

/-- Op 4: its first price, 1.00. -/
def bothPriced : World := { soon with
    second := marketOf 2 [(280, 1000000), (288, 1011), (296, 4611686018427387904), (304, 4611686028427387904),
      (312, 4611686008427387904)] }

/-- Op 11: Ann buys 10 coins from Cleo in the second market. The first is passed too, as both hold a position there. -/
def crossed : World := { bothPriced with
    second := marketOf 2 [(280, 1000000), (288, 1011), (296, 4611686018427387904), (304, 4611686028427387904),
      (312, 4611686008427387904), (320, 10000000), (328, 10000000), (336, 10000000), (344, 10000000), (352, 2),
      (400, 20000), (440, 1011)]
    ann := portfolioOf 21 [
      (104, 438990000), (112, 545000000), (120, 545000000), (128, 654000000), (136, 257), (144, 1), (152, 18),
      (184, 1000000000), (192, 4611686029227387904), (208, 540000000), (216, 648000000), (224, 540000000),
      (232, 257), (240, 2), (248, 19), (280, 10000000), (288, 4611686028427387904), (304, 5000000), (312, 6000000),
      (320, 5000000)]
    cleo := portfolioOf 23 [
      (104, 1983989993), (112, 16111118), (120, 16111118), (128, 19333342), (136, 513), (144, 1), (152, 18),
      (184, 20576144), (192, 4611686007627387904), (208, 11111118), (216, 13333342), (224, 11111118),
      (232, 513), (240, 2), (248, 19), (280, 10000000), (288, 4611686008427387904), (304, 5000000), (312, 6000000),
      (320, 5000000)] }

/-- Time passes. -/
def idle : World := { crossed with slot := 1020 }

/-- Op 4: the price of the first market is 1.10. Nobody is refreshed any more. -/
def risen : World := { idle with
    market := marketOf 1 [(280, 1100000), (288, 1020), (296, 4611686018427387904), (304, 4611686029427387904),
      (312, 4611686007427387904), (320, 1000000000), (328, 1000000000), (336, 1000000000), (344, 1000000000),
      (352, 3), (368, 1600000000), (392, 100000000), (400, 2000000), (440, 1001)] }

/-- Time passes, and nobody gives a price: both prices are older than the markets allow. -/
def silent : World := { risen with slot := 1200 }

/-- Op 4: the second market has a price again, still 1.00. The first has none. -/
def old : World := { silent with
    second := marketOf 2 [(280, 1000000), (288, 1200), (296, 4611686018427387904), (304, 4611686028427387904),
      (312, 4611686008427387904), (320, 10000000), (328, 10000000), (336, 10000000), (344, 10000000), (352, 2),
      (400, 20000), (440, 1011)] }

/-! ### Reading a stage -/

section Read

def short (r : Nat → UInt8) (o : Nat) : UInt16 := (r o).toUInt16 ||| ((r (o + 1)).toUInt16 <<< 8)
def keyBy (w : Nat → UInt64) (o : Nat) : Pubkey := ⟨w o, w (o + 8), w (o + 16), w (o + 24)⟩

/-- The market with these bytes `r` and these words `w`. -/
def marketBy (r : Nat → UInt8) (w : Nat → UInt64) : Rec.Market :=
  { status := r 4, reserved := r 5, maxFrontBps := short r 6, marketId := w 8, dex := keyBy w 16,
    oracleAuth := keyBy w 48, rewardRecipient := keyBy w 80, crossMarginBufferAuth := keyBy w 112,
    bankruptcyBufferAuth := keyBy w 144, rentTo := keyBy w 176, imBps := w 208, mmBps := w 216,
    liqFeeBps := w 224, tradeFeeBps := w 232, maxMoveBps := w 240, maxOi := w 248,
    minMm := w 256, maxStaleness := w 264, fundingCfg := w 272, markPrice := w 280,
    lastOracleSlot := w 288, premiumEwma := w 296, kLong := w 304, kShort := w 312,
    oiLong := w 320, oiShort := w 328, rawBasisLong := w 336, rawBasisShort := w 344,
    activeLegs := w 352, realizedPool := w 360, crossMarginBuffer := w 368, totalPosPnl := w 376,
    crossMarginLent := w 384, bankruptcyBuffer := w 392, rewardAccrued := w 400, resolvedNum := w 408,
    resolvedDen := w 416, remLong := w 424, remShort := w 432,
    premiumSlot := w 440, fundingOwed := w 448, windDownSlot := w 456, minBankruptcyBufferBps := w 464 }

theorem market_read (l : List (Nat × Nat)) :
    Rec.Market.readBytes (words Rec.Market.size.toNat l) = marketBy (readOf Rec.Market.size.toNat l)
        (wordOf Rec.Market.size.toNat l) := by
  simp only [Rec.Market.readBytes, byteArrayReadPubkey, byteArrayReadU16, read_word, read_byte]
  rfl

def ofKey (k : Pubkey) : List Nat := [k.w0.toNat, k.w1.toNat, k.w2.toNat, k.w3.toNat]

theorem of_key {a b : Pubkey} : a = b ↔ a.w0 = b.w0 ∧ a.w1 = b.w1 ∧ a.w2 = b.w2 ∧ a.w3 = b.w3 := by
  cases a
  cases b
  exact Pubkey.mk.injEq .. ▸ Iff.rfl

/-- The fields of a market as numbers. The kernel compares these; `DecidableEq` of the record takes it a minute. -/
def numbers (m : Rec.Market) : List Nat :=
  [m.status.toNat, m.reserved.toNat, m.maxFrontBps.toNat, m.marketId.toNat] ++ ofKey m.dex ++ ofKey m.oracleAuth ++
  ofKey m.rewardRecipient ++ ofKey m.crossMarginBufferAuth ++ ofKey m.bankruptcyBufferAuth ++ ofKey m.rentTo ++
  [m.imBps.toNat, m.mmBps.toNat, m.liqFeeBps.toNat, m.tradeFeeBps.toNat, m.maxMoveBps.toNat, m.maxOi.toNat,
    m.minMm.toNat, m.maxStaleness.toNat, m.fundingCfg.toNat, m.markPrice.toNat, m.lastOracleSlot.toNat,
    m.premiumEwma.toNat, m.kLong.toNat, m.kShort.toNat, m.oiLong.toNat, m.oiShort.toNat, m.rawBasisLong.toNat,
    m.rawBasisShort.toNat, m.activeLegs.toNat, m.realizedPool.toNat, m.crossMarginBuffer.toNat, m.totalPosPnl.toNat,
    m.crossMarginLent.toNat, m.bankruptcyBuffer.toNat, m.rewardAccrued.toNat, m.resolvedNum.toNat, m.resolvedDen.toNat,
    m.remLong.toNat, m.remShort.toNat, m.premiumSlot.toNat, m.fundingOwed.toNat, m.windDownSlot.toNat,
    m.minBankruptcyBufferBps.toNat]

theorem of_numbers {a b : Rec.Market} (h : numbers a = numbers b) : a = b := by
  cases a
  cases b
  simp only [numbers, ofKey, List.cons_append, List.nil_append, List.cons.injEq, UInt8.toNat_inj, UInt16.toNat_inj,
    UInt64.toNat_inj] at h
  simp only [Rec.Market.mk.injEq, of_key, h, and_self]
def ofLeg (l : Rec.Leg) : List Nat :=
  [l.active.toNat, l.side.toNat, l.reserved.toNat, l.reserved2.toNat, l.marketId.toNat] ++ ofKey l.market ++
  [l.rawBasis.toNat, l.entryK.toNat, l.posPnl.toNat, l.cachedMm.toNat, l.cachedIm.toNat, l.lockedMm.toNat]

theorem of_leg {a b : Rec.Leg} (h : ofLeg a = ofLeg b) : a = b := by
  cases a
  cases b
  simp only [ofLeg, ofKey, List.cons_append, List.nil_append, List.cons.injEq, UInt8.toNat_inj, UInt16.toNat_inj,
    UInt32.toNat_inj, UInt64.toNat_inj] at h
  simp only [Rec.Leg.mk.injEq, of_key, h, and_self]

/-- Two lists of positions are the same if their numbers are. -/
theorem of_legs : ∀ {l m : List Rec.Leg}, l.map ofLeg = m.map ofLeg → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [of_leg h.1, of_legs h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The eight places are the same if their numbers are. -/
theorem of_places {f g : Nat → Rec.Leg} (h : ((List.range 8).map f).map ofLeg = ((List.range 8).map g).map ofLeg) :
    ∀ j < 8, f j = g j := fun _ low =>
  List.map_inj_left.mp (of_legs h) _ (List.mem_range.mpr low)

def ofPortfolio (p : Rec.Portfolio) : List Nat :=
  [p.bankrupt.toNat] ++ ofKey p.dex ++ ofKey p.owner ++ ofKey p.matcherCtx ++
  [p.capital.toNat, p.totalLockedMm.toNat, p.totalMm.toNat, p.totalIm.toNat]

theorem of_portfolio {a b : Rec.Portfolio} (h : ofPortfolio a = ofPortfolio b) : a = b := by
  cases a
  cases b
  simp only [ofPortfolio, ofKey, List.cons_append, List.nil_append, List.cons.injEq, UInt32.toNat_inj,
    UInt64.toNat_inj] at h
  simp only [Rec.Portfolio.mk.injEq, of_key, h, and_self]
end Read

/-- The bytes of a market as a record: each word is looked up in the list of its account. -/
macro "market_record" : tactic => `(tactic| (
  simp only [withMarket, withAnn, withBob, withCleo, annPaid, bobPaid, cleoPaid, receiptsBlank,
    crossMarginBufferMarked, crossMarginBufferMade, bankruptcyBufferMarked, bankruptcyBufferMade,
        crossMarginBufferShared, crossMarginBacked, bankruptcyBufferShared, bankruptcyBacked,
    nextSlot, priced,
    traded, between, nudged, later, moved, taken, helped, annOut, withSecond, soon, bothPriced, crossed, idle, risen, silent, old,
    marketOf, marketWith, poolWords]
  rw [market_read, market_read]
  exact of_numbers (by decide +kernel)))

/-- Facts about the bytes of a stage: each word is looked up in the list of its account. -/
macro "looked_up" : tactic => `(tactic| (
  simp only [blank, withDex, withBoth, withMarket, withAnn, withBob, withCleo, annPaid, bobPaid, cleoPaid,
    receiptsBlank, crossMarginBufferMarked, crossMarginBufferMade, bankruptcyBufferMarked, bankruptcyBufferMade,
        crossMarginBufferShared, crossMarginBacked, bankruptcyBufferShared,
    bankruptcyBacked, nextSlot, priced, traded, between, nudged, later, moved, annFresh, bobFresh, taken, helped, annOut,
    withSecond, soon, bothPriced, crossed, idle, risen, silent, old,
    dexOf, marketOf, marketWith, poolWords, portfolioOf, Rec.Dex.readBytes, Rec.Market.readBytes,
    Rec.Portfolio.readBytes,
    byteArrayReadPubkey, byteArrayReadU16, read_place, read_half, read_word, read_byte]
  first
    | exact of_legs (by decide +kernel)
    | exact of_places (by decide +kernel)
    | exact of_portfolio (by decide +kernel)
    | decide +kernel))

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
