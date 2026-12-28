import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseWords
import Percolator.Records
import Percolator.EwmaOracle

/-!
# EWMA oracle Op 0 `Init`

Sets up one oracle for one market and its live feed. The market must already name the oracle's `authority` as its
oracle authority: whoever creates a market picks the oracle's key first.

The market is that one and no later one: the record keeps its address, its DEX and its number, and a crank refuses a
market that differs in any of them, such as a new one made at the same address after this one is closed.

Init reads nothing of a feed account but its lamports. A feed account in another format than the named kind is accepted,
and every crank of it refuses.

WARNING: no instruction of this program checks who owns a feed. A crank takes the owner that the feed account had at
Init, so a "Pyth" feed may be any program's account in Pyth's format. Whoever uses a market has to look at `liveFeed`,
`liveFeedOwner` and `liveFeedId` in the oracle's record.
WARNING: Switchboard and Custom feeds count `maxAge` in slots, not seconds. After a halt of the chain, a pre-halt
price from one of those feeds is one slot old at restart. Pyth and Chainlink count `maxAge` in Unix seconds.

`authority` does not sign Init, and nobody can sign for it outside this program: it is a program address. Anybody can
name a program of their own as `core`: an oracle says nothing about a market of another Core, and a Core listens only
to the authority that its market names.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaInit
open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle Percolator.OracleAdapter

accounts InitAcc := oracle, authority, core, market, feed

svm_call Init accounts InitAcc entry Percolator.EwmaOracle.dispatch opcode 0
  records oracle : Percolator.EwmaOracle.Rec.Oracle, market : Percolator.Rec.Market

/-! ### Which choices are accepted -/

/-- The fade of the market's premium, in slots, and its funding cap, in basis points per 8 hours. -/
def decayOf (m : InitMkt) : UInt64 := m.funding >>> 48 &&& 0xFFFF
def maxFundOf (m : InitMkt) : UInt64 := m.funding >>> 32 &&& 0xFFFF

/-- The choices `a` of the creator that are accepted for the market `m`. So every market that is accepted can be
    cranked. -/
structure Accepted (a : InitArgs) (m : InitMkt) : Prop where
  /-- The market has a price that a crank can move, or none yet. Then it gets its first one from the feed. -/
  market   : (m.mark = 0 ∨ BPS_DEN ≤ m.mark) ∧ m.mark ≤ MAX_PRICE ∧ 2 ≤ m.maxMove ∧ m.maxMove ≤ BPS_DEN
  feed     : a.feedKind ≤ FEED_SWITCHBOARD
  /-- In seconds for a Pyth or Chainlink feed, in slots for Custom and Switchboard. Within the limit the creator
      chooses, and bears the risk of a wide one: whoever cranks may pick among all publications that it admits. -/
  ages     : 1 ≤ a.maxAge ∧ a.maxAge ≤ 9000
  conf     : a.maxConf ≤ BPS_DEN
  horizon  : 1 ≤ a.horizon ∧ a.horizon ≤ MAX_MARK_HORIZON_SLOTS
  /-- For how many slots after the last good crank, or after Init, the mark may drift. With 0 it drifts at most once,
      in the slot of Init. -/
  drifting : a.maxDrift ≤ MAX_STALENESS
  margins  : m.mmBps ≤ m.imBps ∧ m.imBps ≤ BPS_DEN
  /-- While the feed is down the mark leaves the last good price by no more than the band. That alone does not
      liquidate a position that was opened with full initial margin at that price. A feed that says the same price
      between two outages does not move the band (`EwmaCrank`). Not covered: positions opened at another mark, such as
      while the mark is still on its way back to the feed, positions under the market's smallest margin, margin from
      unpaid gains, and rounding. -/
  band     : a.band ≠ 0 ∧ a.band.toNat * (10000 + m.mmBps.toNat) ≤ (m.imBps.toNat - m.mmBps.toNat) * 10000
  /-- The funding cap is at least `maxMove`: so the market's premium reaches as far as the mark moves
      (`Core/Audit/Funding.lean`). Its holders pay it as funding, and the mark drifts with it. -/
  reach    : m.maxMove ≤ maxFundOf m
  funding  : m.funding ≠ 0 ∧ 1 ≤ decayOf m ∧ maxFundOf m ≤ MAX_FUND_8H_BPS
  /-- Moving the price while the feed is down must not pay. The trading fee covers what the funding cap, which is at
      least `maxMove`, can move while a premium lasts. (72,000 slots are 8 hours.) -/
  fee      : 0 < m.tradeFee ∧ m.tradeFee ≤ BPS_DEN ∧
    2 * (maxFundOf m).toNat * (decayOf m).toNat * (a.horizon.toNat + 72000) ≤
      m.tradeFee.toNat * 72000 * a.horizon.toNat

/-! ### The instruction -/

/-- The creator's choices, in 74 bytes. -/
def argsOf (ix : ByteArray) : InitArgs :=
  { feedKind := byteArrayRead ix 1, band := (byteArrayReadU64 ix 2).toUInt16, maxAge := byteArrayReadU64 ix 10,
    maxConf := byteArrayReadU64 ix 18, horizon := byteArrayReadU64 ix 26, maxDrift := byteArrayReadU64 ix 34 }

/-- `["ewma", oracle]`: the seeds of the address that signs for a market. -/
def seeds (oracle : Pubkey) : List UInt8 := u32ToLeBytes TAG_EWMA_AUTH ++ pubkeyToBytes oracle

namespace Init
variable (d : Init)

def args : InitArgs := argsOf d.ix

/-- The feed id. Only a Pyth feed uses it. -/
def feedId : Pubkey := byteArrayReadPubkey d.ix 42

/-- What the checks of the choices read in the market. -/
def mkt : InitMkt :=
  let m := d.market.before
  { mark := m.markPrice, maxMove := m.maxMoveBps, imBps := m.imBps, mmBps := m.mmBps, tradeFee := m.tradeFeeBps
    funding := m.fundingCfg }

/-- What an Init asks. -/
structure Allowed : Prop where
  /-- Five accounts, all different. -/
  accounts  : d.metas.length = 5 ∧ d.Distinct
  length    : d.ix.size = 74
  /-- The band is at most 100%. -/
  band      : byteArrayReadU64 d.ix 2 ≤ BPS_DEN
  choices   : Accepted d.args d.mkt
  /-- The oracle signs, and is an account of this program of the record's size that was never written: its marker is 0.
      So an oracle is set up once. -/
  signed    : d.oracle.signed ∧ d.oracle.writable
  fresh     : IsRecord d.oracle.old d.pid Percolator.EwmaOracle.Rec.Oracle.size 0
  /-- `authority` is the canonical program address of `["ewma", oracle]`. -/
  authority : AtCanonical (seeds d.oracle.key) d.pid d.authority.key
  /-- A Pyth feed is pinned by its id, not only by its account: the account can be rewritten to hold another feed. -/
  pinned    : d.args.feedKind = FEED_PYTH_V2 → d.feedId ≠ default
  /-- `core` is another program than this one, and `market` an active market of it that takes its prices from
      `authority`. It is not asked to be executable: an account that `core` owns and that carries the market marker was
      written by a program at that address. -/
  core      : d.core.key ≠ d.pid
  market    : IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.MAGIC_MARKET
  active    : d.market.before.status = STATUS_ACTIVE
  named     : d.market.before.oracleAuth = d.authority.key
  feeds     : d.feed.old.lamports ≠ 0

/-- The oracle's record after a successful Init: its last good price the market's mark (0 for a market without a price
    yet), its last good crank now. -/
def record (bump : UInt8) : Percolator.EwmaOracle.Rec.Oracle :=
  let a := d.args
  let m := d.market.before
  { pdaBump := bump, feedKind := a.feedKind, ahBandBps := a.band, percProg := d.core.key, market := d.market.key
    liveFeed := d.feed.key, liveFeedOwner := d.feed.old.owner, liveFeedId := d.feedId, maxFeedAge := a.maxAge
    maxConfBps := a.maxConf, markHorizonSlots := a.horizon, maxDriftSlots := a.maxDrift
    lastLiveSlot := d.c.slot, decaySlots := decayOf d.mkt, lastLivePrice := m.markPrice, dex := m.dex
    marketId := m.marketId }
end Init

/-! ### The sentences -/

/-- 1. An Init succeeds exactly when it is allowed. -/
def WhoCan : Prop := ∀ d : Init, d.ok ↔ d.Allowed

/-- 2. It writes the whole record, with the canonical bump of the authority. The account keeps its owner, lamports and
    length, no other account changes and nothing is called. -/
def Effect : Prop := ∀ d : Init, d.ok →
  (∃ bump, CanonicalBump (seeds d.oracle.key) d.pid d.authority.key bump ∧ d.oracle.after = d.record bump) ∧
  byteArrayReadU32 d.oracle.new.data 0 = Percolator.EwmaOracle.Rec.Oracle.marker ∧
  d.oracle.OnlyDataChanges ∧ d.OnlyChanges [d.oracle.key] ∧ d.calls = []

def Promises : Prop := WhoCan ∧ Effect
end Percolator.Oracles.Audit.EwmaInit
