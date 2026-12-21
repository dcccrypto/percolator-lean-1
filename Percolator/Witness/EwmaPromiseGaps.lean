import Percolator.Oracles.Audit.EwmaOracle

/-!
# Witness: the EWMA Audit promises do not carry the feed-id pins or the settle latch across ops

`Percolator/Oracles/Audit/EwmaOracle.lean`:
* Op 1 `EwmaCrankGuardAndBounds` states the post-state of `cfg` only through `readEwma a'.data`,
  and `EwmaView` / `EwmaImmutableEq` have no `liveFeedId` (bytes 144..175) or `settleFeedId`
  (bytes 240..271). `crank_blind_feedIds`: a crank that also rewrites both pinned ids satisfies the
  promise. (`EwoOff.liveFeedId` / `settleFeedId` are commented `immutable`; Op 1 / Op 2 compare
  the Pyth `feed_id` against these raw bytes.)
* Op 2 `EwmaTriggerSettleMonotonicAndFrame` states the post-state of `cfg` only through
  `e1.state` and `e1.settledPrice`. `op2_blind_except_state_price`: a settle that also zeroes
  `magic` (or rewrites `market`, `percProg`, `expirySlot`, the settle bounds, the feeds) satisfies the
  promise. With `magic = 0` the account meets `EwmaInitAuthAndBudget`'s only cfg-content
  precondition, whose conclusion is `e'.state = STATE_LIVE`, so "`STATE_SETTLING` can NEVER revert
  to `STATE_LIVE`" (AUDIT.md row 8) does not follow from the promises.

`*_iff` are `Iff.rfl`: the restated `*At` predicates are the promises themselves.
-/
namespace Percolator.Witness.Ewma

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

/-! ### 1. `readEwma` never reads the two pinned feed ids -/

/-- Byte offsets of `liveFeedId` (144..175) and `settleFeedId` (240..271). -/
def inFeedIds (j : Nat) : Bool := (144 ≤ j && j < 176) || (240 ≤ j && j < 272)

theorem readEwma_eq_of_agree (d1 d2 : ByteArray)
    (h : ∀ j, inFeedIds j = false → byteArrayRead d1 j = byteArrayRead d2 j) :
    readEwma d1 = readEwma d2 := by
  simp only [readEwma, Oracles.Audit.byteArrayReadU16, byteArrayReadU32, byteArrayReadU64, byteArrayReadPubkey]
  simp (disch := decide) only [h]

/-! ### 2. Op 1 Crank: blind to the feed-id bytes -/

/-- `EwmaCrankGuardAndBounds` conclusion, verbatim, with `(commitTx c ms sg post).accts` abstracted to `A`. -/
def CrankAt (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (_sg : List Pubkey) (post : SvmState)
    (A : Pubkey → Option ChainAcct) : Prop :=
    ∃ cfg mkt liveFeed ewoPda percProg rest inv,
      ms = cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest ∧
      metaIsWritable ms cfg.key = true ∧ (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      let e0 := readEwma (c.acctOrEmpty cfg.key).data
      let mData := (c.acctOrEmpty mkt.key).data
      let curMark := byteArrayReadU64 mData MktOff.markPrice.toNat
      let lastSlot := byteArrayReadU64 mData MktOff.lastOracleSlot.toNat
      let rawMaxMove := byteArrayReadU64 mData MktOff.maxMoveBps.toNat
      let isEmpty :=
        byteArrayReadU64 mData MktOff.oiLong.toNat == 0 &&
        byteArrayReadU64 mData MktOff.oiShort.toNat == 0 &&
        byteArrayReadU64 mData MktOff.rawBasisLong.toNat == 0 &&
        byteArrayReadU64 mData MktOff.rawBasisShort.toNat == 0
      let effMaxMove :=
        if c.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
      let maxAllowedNat := curMark.toNat * effMaxMove.toNat / BPS_DEN.toNat
      e0.magic = MAGIC_EWMA_ORACLE ∧
      (e0.state = STATE_LIVE ∨ e0.state = STATE_SETTLING) ∧
      percProg.key = e0.percProg ∧
      mkt.key = e0.market ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      mData.size = MktOff.size.toNat ∧
      byteArrayReadU32 mData MktOff.magic.toNat = MAGIC_MARKET ∧
      UpdateOracleCpiBound post inv percProg.key mkt.key ewoPda.key cfg.key
        [0x65, 0x77, 0x6F] e0.pdaBump ∧
      post.readU8 (inv.dataPtr + 9) = 0 ∧
      post.readU64 (inv.dataPtr + 10) = 0 ∧
      let cpiNewP := post.readU64 (inv.dataPtr + 1)
      let lData := (c.acctOrEmpty liveFeed.key).data
      (e0.state = STATE_SETTLING →
        (isEmpty = true → cpiNewP = e0.settledPrice) ∧
        (isEmpty = false →
          min curMark.toNat e0.settledPrice.toNat ≤ cpiNewP.toNat ∧
          cpiNewP.toNat ≤ max curMark.toNat e0.settledPrice.toNat ∧
          (if curMark ≤ e0.settledPrice then cpiNewP.toNat - curMark.toNat ≤ maxAllowedNat
           else curMark.toNat - cpiNewP.toNat ≤ maxAllowedNat))) ∧
      (e0.state = STATE_LIVE →
        liveFeed.key = e0.liveFeed ∧
        (c.acctOrEmpty liveFeed.key).owner = e0.liveFeedOwner ∧
        (e0.feedKind = FEED_PYTH_V2 → (e0.flags &&& FLAG_PIN_LIVE_FID) ≠ 0 →
          (readPythV2 lData).feedId =
            byteArrayReadPubkey (c.acctOrEmpty cfg.key).data EwoOff.liveFeedId.toNat) ∧
        ((e0.feedKind ≤ FEED_SWITCHBOARD ∧
          (isEmpty = true → BPS_DEN ≤ cpiNewP ∧ cpiNewP ≤ MAX_PRICE) ∧
          (isEmpty = false →
            (if curMark ≤ cpiNewP then cpiNewP.toNat - curMark.toNat ≤ maxAllowedNat
             else curMark.toNat - cpiNewP.toNat ≤ maxAllowedNat)) ∧
          (e0.feedKind = FEED_CUSTOM →
            ∃ feedP feedC,
              customValidQuote lData c.slot e0.maxFeedAge e0.maxConfBps feedP feedC ∧
              ewmaLiveStepBound curMark.toNat maxAllowedNat feedP cpiNewP isEmpty) ∧
          (e0.feedKind = FEED_PYTH_V2 →
            ∃ feedP feedC,
              pythValidQuote lData c.slot c.unixTimestamp e0.maxFeedAge e0.maxConfBps feedP feedC ∧
              ewmaLiveStepBound curMark.toNat maxAllowedNat feedP cpiNewP isEmpty)) ∨
         ((e0.feedKind = FEED_CUSTOM →
            ¬ ∃ feedP feedC, customValidQuote lData c.slot e0.maxFeedAge e0.maxConfBps feedP feedC) ∧
          (e0.feedKind = FEED_PYTH_V2 →
            ¬ ∃ feedP feedC,
              pythValidQuote lData c.slot c.unixTimestamp e0.maxFeedAge e0.maxConfBps feedP feedC) ∧
          isEmpty = false ∧ cpiNewP ≠ curMark ∧
          let premBiased := byteArrayReadU64 mData MktOff.premiumEwma.toNat
          premBiased ≠ 0 ∧ premBiased ≠ PREM_ZERO ∧
          (BPS_DEN ≤ curMark → curMark ≤ MAX_PRICE → rawMaxMove ≤ BPS_DEN →
            (if curMark ≤ cpiNewP then cpiNewP.toNat - curMark.toNat ≤ maxAllowedNat
             else curMark.toNat - cpiNewP.toNat ≤ maxAllowedNat)) ∧
          (e0.ahBandBps ≠ 0 → e0.lastLivePrice ≠ 0 →
            let bandDelta :=
              UInt64.ofNat (e0.lastLivePrice.toNat * e0.ahBandBps.toNat / BPS_DEN.toNat)
            let bandLo := if e0.lastLivePrice > bandDelta + BPS_DEN
                          then e0.lastLivePrice - bandDelta else BPS_DEN
            let bandHi := if e0.lastLivePrice ≤ MAX_PRICE - bandDelta
                          then e0.lastLivePrice + bandDelta else MAX_PRICE
            (PREM_ZERO < premBiased → curMark < bandHi ∧ cpiNewP ≤ bandHi) ∧
            (premBiased < PREM_ZERO → bandLo < curMark ∧ bandLo ≤ cpiNewP))))) ∧
      (EwmaLive c ms →
        ∃ a', A cfg.key = some a' ∧
          let e1 := readEwma a'.data
          EwmaImmutableEq e1 e0 ∧
          e1.ewmaPrice = cpiNewP ∧ e1.lastCrankSlot = c.slot ∧
          (e0.state = STATE_SETTLING →
            e1.settledPrice = e0.settledPrice ∧ e1.lastLivePrice = e0.lastLivePrice ∧
            e1.state = (if cpiNewP == e0.settledPrice then STATE_TERMINATED else STATE_SETTLING)) ∧
          (e0.state = STATE_LIVE → e1.state = STATE_LIVE ∧ e1.settledPrice = e0.settledPrice) ∧
          (∀ k, k ≠ cfg.key → k ≠ mkt.key → A k = c.accts k))

theorem crank_iff : EwmaCrankGuardAndBounds ↔
    ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
      (ix : ByteArray) (cpiH : VerifyCpiHandler) (post : SvmState),
      AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 1 →
      ewmaDispatchWith c pid ms sg ix cpiH = .ok () post →
      CrankAt c pid ms sg post (commitTx c ms sg post).accts := Iff.rfl

/-- Any post-state `B` whose new `cfg` has the same `readEwma` view as `A`'s satisfies the Op 1
    promise whenever `A` does. By `readEwma_eq_of_agree` this covers every rewrite of the two feed ids. -/
theorem crank_blind_feedIds (c : Chain) (pid : Pubkey) (sg : List Pubkey) (post : SvmState)
    (cfg mkt liveFeed ewoPda percProg : TxAccMeta) (rest : List TxAccMeta)
    (A B : Pubkey → Option ChainAcct)
    (h : CrankAt c pid (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg post A)
    (hB : ∀ a', A cfg.key = some a' → ∃ a'', B cfg.key = some a'' ∧
      readEwma a''.data = readEwma a'.data)
    (hFrame : ∀ k, k ≠ cfg.key → B k = A k) :
    CrankAt c pid (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg post B := by
  obtain ⟨cfg', mkt', liveFeed', ewoPda', percProg', rest', inv, hms,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hPost⟩ := h
  simp only [List.cons.injEq] at hms
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hms
  refine ⟨cfg, mkt, liveFeed, ewoPda, percProg, rest, inv, rfl,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_⟩
  intro hl
  obtain ⟨a', hA, i1, i2, i3, i4, i5, hfr⟩ := hPost hl
  obtain ⟨a'', hB', heq⟩ := hB a' hA
  refine ⟨a'', hB', ?_⟩
  simp only [heq]
  exact ⟨i1, i2, i3, i4, i5, fun k k1 k2 => (hFrame k k1).trans (hfr k k1 k2)⟩

/-! ### 3. Op 2 TriggerSettle: only `state` and `settledPrice` of the new cfg are stated -/

/-- `EwmaTriggerSettleMonotonicAndFrame` conclusion, verbatim, with `(runEwma ..).accts` abstracted to `A`. -/
def Op2At (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (A : Pubkey → Option ChainAcct) : Prop :=
    ∃ cfg mkt settleFeed percProg rest a',
      ms = cfg :: mkt :: settleFeed :: percProg :: rest ∧
      metaIsWritable ms cfg.key = true ∧ (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      let e0 := readEwma (c.acctOrEmpty cfg.key).data
      let sData := (c.acctOrEmpty settleFeed.key).data
      let effMaxAge :=
        if e0.settleFeedKind != e0.feedKind || e0.settleMaxAge < e0.maxFeedAge
        then e0.settleMaxAge else e0.maxFeedAge
      e0.magic = MAGIC_EWMA_ORACLE ∧
      e0.mode = MODE_TERMINAL ∧
      e0.state = STATE_LIVE ∧
      percProg.key = e0.percProg ∧
      mkt.key = e0.market ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat = STATUS_ACTIVE ∧
      e0.expirySlot ≤ c.slot ∧
      settleFeed.key = e0.settleFeed ∧
      (c.acctOrEmpty settleFeed.key).owner = e0.settleFeedOwner ∧
      A cfg.key = some a' ∧
      let e1 := readEwma a'.data
      (e1.state = STATE_SETTLING ∨ e1.state = STATE_TERMINATED) ∧
      e0.minSettlePrice ≤ e1.settledPrice ∧
      e1.settledPrice ≤ e0.maxSettlePrice ∧
      (e0.settleFeedKind = FEED_CUSTOM →
        let f0 := readCustomFeed sData
        e0.expirySlot ≤ f0.publishSlot ∧
        customValidQuote sData c.slot effMaxAge e0.settleMaxConfBps f0.price f0.conf ∧
        e1.settledPrice = f0.price ∧
        e1.state = (if byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat == f0.price
                    then STATE_TERMINATED else STATE_SETTLING)) ∧
      (e0.settleFeedKind = FEED_PYTH_V2 →
        let p0 := readPythV2 sData
        ((e0.flags &&& FLAG_PIN_SETTLE_FID) ≠ 0 →
          p0.feedId = byteArrayReadPubkey (c.acctOrEmpty cfg.key).data EwoOff.settleFeedId.toNat) ∧
        e0.expirySlot ≤ p0.postedSlot ∧
        (c.unixTimestamp < p0.publishTime ∨
          c.unixTimestamp - p0.publishTime ≤ (c.slot - e0.expirySlot) / 3) ∧
        ∃ feedP feedC,
          pythValidQuote sData c.slot c.unixTimestamp effMaxAge e0.settleMaxConfBps feedP feedC ∧
          e1.settledPrice = feedP ∧
          e1.state = (if byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat == feedP
                      then STATE_TERMINATED else STATE_SETTLING)) ∧
      (∀ k, k ≠ cfg.key → A k = c.accts k)

theorem op2_iff : EwmaTriggerSettleMonotonicAndFrame ↔
    ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
      AgaveTxBounds c ms sg ix → EwmaLive c ms →
      0 < ix.size → byteArrayRead ix 0 = 2 → ewmaOk c pid ms sg ix = true →
      Op2At c pid ms (runEwma c pid ms sg ix).accts := Iff.rfl

/-- Any post-state `B` whose new `cfg` agrees with `A`'s on `state` and `settledPrice` alone (every
    other byte free: `magic`, `market`, `percProg`, feeds, bounds, expiry) satisfies the Op 2 promise. -/
theorem op2_blind_except_state_price (c : Chain) (pid : Pubkey)
    (cfg mkt settleFeed percProg : TxAccMeta) (rest : List TxAccMeta)
    (A B : Pubkey → Option ChainAcct)
    (h : Op2At c pid (cfg :: mkt :: settleFeed :: percProg :: rest) A)
    (hB : ∀ a', A cfg.key = some a' → ∃ a'', B cfg.key = some a'' ∧
      (readEwma a''.data).state = (readEwma a'.data).state ∧
      (readEwma a''.data).settledPrice = (readEwma a'.data).settledPrice)
    (hFrame : ∀ k, k ≠ cfg.key → B k = A k) :
    Op2At c pid (cfg :: mkt :: settleFeed :: percProg :: rest) B := by
  obtain ⟨cfg', mkt', settleFeed', percProg', rest', a', hms,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hA, s1, s2, s3, s4, s5, hfr⟩ := h
  simp only [List.cons.injEq] at hms
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hms
  obtain ⟨a'', hB', hs, hp⟩ := hB a' hA
  refine ⟨cfg, mkt, settleFeed, percProg, rest, a'', rfl,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hB', ?_⟩
  simp only [hs, hp]
  exact ⟨s1, s2, s3, s4, s5, fun k k1 => (hFrame k k1).trans (hfr k k1)⟩

/-! ### 4. Concrete cfg images (the shape of the promises' own Pyth NV fixtures) -/

def fidA : Pubkey := ⟨0xB1C2D3E4F5061728, 0x8877665544332211, 3, 4⟩
def fidB : Pubkey := ⟨0xDEADBEEFDEADBEEF, 0x0102030405060708, 9, 9⟩
def kPerc : Pubkey := ⟨21, 0, 0, 0⟩
def kMkt  : Pubkey := ⟨22, 0, 0, 0⟩
def kFeed : Pubkey := ⟨23, 0, 0, 0⟩
def kOwn  : Pubkey := ⟨24, 0, 0, 0⟩

/-- A 376-byte `EwmaOracleCfg`: `MODE_TERMINAL`, Pyth V2 live + settle feeds, both pins set to
    `liveId` / `settleId`, `state`, `settledPrice`; `withMagic = false` leaves bytes 0..3 zero. -/
def cfgImage (withMagic : Bool) (state : UInt8) (settledPrice : UInt64) (liveId settleId : Pubkey) :
    ByteArray :=
  LeanSVM.Svm.WitnessKit.patchFieldList EwoOff.size.toNat
    ((if withMagic then [(EwoOff.magic.toNat, u32ToLeBytes MAGIC_EWMA_ORACLE)] else []) ++
    [ (EwoOff.state.toNat,            [state])
    , (EwoOff.pdaBump.toNat,          [254])
    , (EwoOff.feedKind.toNat,         [FEED_PYTH_V2])
    , (EwoOff.settleFeedKind.toNat,   [FEED_PYTH_V2])
    , (EwoOff.flags.toNat,            [FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID])
    , (EwoOff.mode.toNat,             [MODE_TERMINAL])
    , (EwoOff.percProg.toNat,         pubkeyToBytes kPerc)
    , (EwoOff.market.toNat,           pubkeyToBytes kMkt)
    , (EwoOff.liveFeed.toNat,         pubkeyToBytes kFeed)
    , (EwoOff.liveFeedOwner.toNat,    pubkeyToBytes kOwn)
    , (EwoOff.liveFeedId.toNat,       pubkeyToBytes liveId)
    , (EwoOff.settleFeed.toNat,       pubkeyToBytes kFeed)
    , (EwoOff.settleFeedOwner.toNat,  pubkeyToBytes kOwn)
    , (EwoOff.settleFeedId.toNat,     pubkeyToBytes settleId)
    , (EwoOff.maxFeedAge.toNat,       u64ToLeBytes 100)
    , (EwoOff.maxConfBps.toNat,       u64ToLeBytes 500)
    , (EwoOff.markHorizonSlots.toNat, u64ToLeBytes 1000)
    , (EwoOff.expirySlot.toNat,       u64ToLeBytes 500)
    , (EwoOff.minSettlePrice.toNat,   u64ToLeBytes 50_000_000)
    , (EwoOff.maxSettlePrice.toNat,   u64ToLeBytes 200_000_000)
    , (EwoOff.settleMaxAge.toNat,     u64ToLeBytes 100)
    , (EwoOff.settleMaxConfBps.toNat, u64ToLeBytes 500)
    , (EwoOff.ewmaPrice.toNat,        u64ToLeBytes 100_000_000)
    , (EwoOff.settledPrice.toNat,     u64ToLeBytes settledPrice)
    , (EwoOff.lastCrankSlot.toNat,    u64ToLeBytes 100)
    , (EwoOff.decaySlots.toNat,       u64ToLeBytes 200)
    , (EwoOff.lastLivePrice.toNat,    u64ToLeBytes 100_000_000) ])

set_option maxHeartbeats 4000000 in
/-- A crank may swap BOTH pinned feed ids (`fidA` → `fidB`): the view is identical, so
    `crank_blind_feedIds` applies, while the bytes Op 1 / Op 2 compare the Pyth `feed_id` against change. -/
theorem crank_may_swap_pins :
    let pre  := cfgImage true STATE_LIVE 0 fidA fidA
    let post := cfgImage true STATE_LIVE 0 fidB fidB
    pre.size = post.size ∧
    readEwma post = readEwma pre ∧
    byteArrayReadPubkey pre EwoOff.settleFeedId.toNat = fidA ∧
    byteArrayReadPubkey post EwoOff.settleFeedId.toNat = fidB ∧
    byteArrayReadPubkey pre EwoOff.liveFeedId.toNat = fidA ∧
    byteArrayReadPubkey post EwoOff.liveFeedId.toNat = fidB ∧ fidA ≠ fidB := by
  intro pre post
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- After a settle latch (`STATE_SETTLING`, `settledPrice = 110e6`), a post-image with `magic = 0`
    has the same `state` and `settledPrice`, so `op2_blind_except_state_price` admits it; its
    `magic = 0` and size 376 are the cfg-content preconditions of `EwmaInitAuthAndBudget`,
    whose conclusion is `e'.state = STATE_LIVE`. -/
theorem settle_may_clear_magic :
    let latched := cfgImage true  STATE_SETTLING 110_000_000 fidA fidA
    let cleared := cfgImage false STATE_SETTLING 110_000_000 fidA fidA
    (readEwma latched).magic = MAGIC_EWMA_ORACLE ∧
    (readEwma cleared).state = (readEwma latched).state ∧
    (readEwma cleared).settledPrice = (readEwma latched).settledPrice ∧
    (readEwma cleared).state = STATE_SETTLING ∧
    (readEwma cleared).magic = 0 ∧
    cleared.size = EwoOff.size.toNat := by
  decide +kernel

#print axioms readEwma_eq_of_agree
#print axioms crank_iff
#print axioms crank_blind_feedIds
#print axioms op2_iff
#print axioms op2_blind_except_state_price
#print axioms crank_may_swap_pins
#print axioms settle_may_clear_magic

end Percolator.Witness.Ewma
