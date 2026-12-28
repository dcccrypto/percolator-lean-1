import LeanSVM.Verify.CalleeDeployed
import LeanSVM.Verify.DslPdaGate
import Percolator.Core.Audit.PriceAnswers
import Percolator.Oracles.Audit.AdapterInit
import Percolator.Oracles.Audit.AdapterRead
import Percolator.Oracles.Audit.AdapterRecord

/-!
# Oracle adapter Op 1 `Crank`

Takes the price that was recorded (`AdapterRecord`) and gives it to the market, with a call of Percolator Core. Anybody
can do it. The feeds must have been recorded in the same slot, so put the records and the crank into one transaction.
In a ratio market the price is the base price over the quote price. The two may be from different moments, each within
the age limit.

All prices are in millionths of a dollar. So `BPS_DEN ≤ p` (10,000) says that the price `p` is at least $0.01.
Core knows no dollars: it counts in the DEX's token. A market on a USDC DEX with one USD feed counts 1 USDC as
1 dollar, also when USDC trades below that. A market that wants the price in USDC uses a ratio: base BTC/USD, quote
USDC/USD.

Accounts: adapter, market (writable), the adapter's signing address, Percolator Core. Data: `[1]`.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterCrank
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.AdapterRecord Percolator.Core.Audit.PriceAnswers
open Percolator.Oracles.Audit.AdapterRead (Young)

accounts CrankAccounts := adapter, market, authority, core

svm_call Crank accounts CrankAccounts entry Percolator.Oracle.Adapter.dispatch opcode 1
  records adapter : Rec.Adapter, market : Percolator.Rec.Market

/-! ### The price -/

/-- All that decides the price. For the sides `false` is the base and `true` the quote. -/
structure Facts where
  side       : Bool → Side
  /-- The feed is a Pyth feed. -/
  pyth       : Bool → Bool
  hasQuote   : Bool
  average    : Average
  limits     : CrankLimits
  market     : CrankMarket
  now        : Now

namespace Facts
variable (x : Facts)

/-- What the program decides: the new mark for the market, or an error. -/
def decides : Except UInt64 UInt64 :=
  (adapterCrank (x.side false) (x.pyth false) x.hasQuote (x.side true) (x.pyth true) x.average x.limits x.market
    x.now).eval

/-- The recorded price of this side can be used now. It is live, so it is the newest one that was ever seen
    (`liveIsNewest` in `Proofs/AdapterCrank.lean`). -/
def Good (quote : Bool) : Prop :=
  let s := x.side quote
  s.lookedAt = x.now.slot ∧ s.live = true ∧ Young (x.pyth quote) x.now x.limits.maxAge s.time ∧
  (0 < s.price.toNat ∧ s.price ≤ MAX_PRICE) ∧
  s.conf.toNat ≤ s.price.toNat * x.limits.maxConf.toNat / 10000

/-- `b` is the base price: the recorded one, or its average if the adapter smooths. After hours (`hybrid`) it is the
    average, also when the feed has stopped, but not longer than the market's own limit for old prices. -/
def Base (b : UInt64) : Prop :=
  let a := x.average
  if x.limits.hybrid then
    (x.side false).lookedAt = x.now.slot ∧ b = a.value ∧ a.value ≠ 0 ∧ a.movedAt ≤ x.now.slot ∧
      x.now.slot - a.movedAt ≤ x.limits.horizon
  else x.Good false ∧ b = if x.limits.smoothed then a.value else (x.side false).price

/-- `p` is the price now: the base price, in a ratio market over the quote price. -/
def Price (p : UInt64) : Prop := ∃ b, x.Base b ∧ (0 < b.toNat ∧ b ≤ MAX_PRICE) ∧ (0 < p.toNat ∧ p ≤ MAX_PRICE) ∧
  if x.hasQuote then x.Good true ∧ p.toNat = b.toNat * 1000000 / (x.side true).price.toNat else p = b

/-- The most that the mark moves in one crank. In the very next slot it is half. -/
def allowed : Nat :=
  let m := x.market
  m.mark.toNat *
    (if x.now.slot = m.lastSlot + 1 ∧ 1 < m.maxMove then m.maxMove.toNat / 2 else m.maxMove.toNat) / 10000

/-- The market can take the price. Its first price is at least $0.01, and comes before the first position. With open
    positions a price away from the mark is refused if `allowed` rounds to 0: a crank that cannot move does not keep the
    old price looking new. For the same reason the price that the mark already has is taken only while the base price is
    `Good`: after hours a feed that has stopped gives no crank once the mark has reached the price. -/
def Takes (p : UInt64) : Prop :=
  (x.market.mark = 0 → x.market.empty = true ∧ BPS_DEN ≤ p) ∧
  (x.market.empty = true ∨ p = x.market.mark ∨ 0 < x.allowed) ∧
  (x.limits.hybrid = true → p = x.market.mark → x.Good false)

/-- How far the mark moves: to the price, but no more than `allowed`. -/
def moved (p : UInt64) : Nat :=
  let mark := x.market.mark.toNat
  min (p.toNat - mark + (mark - p.toNat)) x.allowed

/-- What the market gets for the price `p`. An empty market takes it at once. Otherwise the mark goes `moved` towards
    it. The funding is Core's own (`Core/Audit/Funding.lean`): the crank sends none. -/
def Gets (p u : UInt64) : Prop :=
  let mark := x.market.mark
  if x.market.empty then u = p
  else u.toNat = if mark ≤ p then mark.toNat + x.moved p else mark.toNat - x.moved p

/-- The settings are in the range that Init and Core's CreateMarket ask for, and the mark is one that Core sets. -/
def InRange : Prop := x.limits.maxConf ≤ BPS_DEN ∧ x.market.mark ≤ MAX_PRICE ∧ x.market.maxMove.toNat ≤ 10000
end Facts

/-- 1. The market gets nothing but the price now, moved as above. So a market's first mark is exactly
    the price of the feed (or its average), and before the feed's first publication there is no price (`firstPrice` and
    `notBeforeFirstPublication` in `Proofs/AdapterCrank.lean`). -/
def ThePrice : Prop := ∀ (x : Facts) (u : UInt64), x.decides = .ok u → ∃ p, x.Price p ∧ x.Takes p ∧ x.Gets p u

/-- 2. And whenever there is a price and the market can take it, it gets it. -/
def AlwaysWhenThereIsOne : Prop := ∀ (x : Facts) (p : UInt64),
  x.InRange → x.Price p → x.Takes p → ∃ u, x.decides = .ok u

/-- 3. With the base stopped, the same mark again does not keep a price looking new: while the base price cannot be
    used, every crank that succeeds moves the mark. So once the mark has the price, no crank succeeds until the price
    itself changes, and it changes only while the average lasts, at most the market's limit on age after it last moved.
    Until then a mark on its way moves on, and in a ratio market each new price of the quote can move it. From the last
    such crank the market's limit on age counts once more (`Core/Audit/Portfolio.lean`, `Young`), so after the base has
    stopped a price can stay young for up to twice that limit. (With `hybrid` off every crank needs a `Good` base
    anyway.) -/
def StoppedFeedMoves : Prop := ∀ (x : Facts) (u : UInt64), x.decides = .ok u → ¬ x.Good false → u ≠ x.market.mark

/-! ### The program -/

/-- The data of Core's Op 4. -/
def request (u : UInt64) : List UInt8 := IxOp.updateOracle :: u64ToLeBytes u

namespace Crank
variable (d : Crank)

/-- What it reads in its two accounts. -/
def facts : Facts :=
  let a := d.adapter.before
  let m := d.market.before
  let afterHours := a.flags &&& FLAG_HYBRID_AH != 0
  { side := side a, pyth := fun quote => (feedOf a quote).1 == FEED_PYTH_V2, hasQuote := a.flags &&& FLAG_HAS_QUOTE != 0
    average := ⟨a.average, a.movedAt⟩, now := ⟨d.c.slot, d.c.unixTimestamp⟩
    limits := {
      maxAge := a.maxFeedAge, maxConf := a.maxConfBps, smoothed := a.ewmaAlphaBps != 0 || afterHours
      hybrid := afterHours, horizon := m.maxStaleness }
    market := {
      mark := m.markPrice, maxMove := m.maxMoveBps, lastSlot := m.lastOracleSlot
      empty := m.oiLong == 0 && m.oiShort == 0 && m.rawBasisLong == 0 && m.rawBasisShort == 0 } }

/-- Four different accounts: an adapter, and the market that it was set up for, not only by its address but also by its
    DEX and its number. The market belongs to the Core that the adapter names. And there is a price for it. -/
def Allowed : Prop :=
  let a := d.adapter.before
  let m := d.market.before
  [d.adapter.key, d.market.key, d.authority.key, d.core.key].Nodup ∧
  IsRecord d.adapter.old d.pid Rec.Adapter.size Rec.Adapter.marker ∧
  IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧ d.market.writable ∧
  (a.percProg, a.market, a.dex, a.marketId) = (d.core.key, d.market.key, m.dex, m.marketId) ∧
  ∃ u, d.facts.decides = .ok u

/-- The third account is the adapter's own address, made with the bump that Init stored. -/
def SignsAsItself : Prop :=
  IsProgramAddress (AdapterInit.seeds d.adapter.key) d.adapter.before.pdaBump d.pid d.authority.key

/-- What Core is asked: its Op 4, with the market (writable) and the signer. -/
def asked : List (Pubkey × Bool × Bool) := [(d.market.key, true, false), (d.authority.key, false, true)]

/-- Core accepts the call, whatever program it is. The market's account is not a program. -/
def CoreAccepts : Prop := d.market.old.executable = false ∧
  ∀ u, d.facts.decides = .ok u → Accepts d.cpi d.core.key (request u) d.asked d.c

/-- The real Core would take the price (`CoreWouldTake`: its own `Allowed` of Op 4). ASSUMED about Solana: a call of the
    real Core that would succeed does succeed (`CoreAnswers`). -/
def TheRealCoreTakesIt : Prop := d.market.old.executable = false ∧ ∀ u, d.facts.decides = .ok u →
  CoreWouldTake d.c d.pid d.core.key d.market.key d.authority.key (request u) ∧
  CoreAnswers d.cpi d.c d.pid d.core.key d.market.key d.authority.key [] (request u)
end Crank

/-- 4. Anybody can crank, and only when it is allowed. The signer for Core is the adapter itself, or somebody who has
    signed this transaction, so nobody else can be made to sign. When it is allowed and Core accepts, it succeeds. That
    is promised only for the adapter's own address as the signer: with somebody else's signature it may work, and
    nothing is said about it. -/
def WhoCan : Prop := Crank.AtLeastThisManyAccounts ∧ ∀ d : Crank,
  (d.ok → d.Allowed ∧ (d.SignsAsItself ∨ d.authority.signed)) ∧
  (d.Allowed → d.SignsAsItself → d.CoreAccepts → d.ok)

/-- 5. If Core is the real one, it is enough that Core's own conditions hold. -/
def SucceedsWithTheRealCore : Prop := ∀ d : Crank, d.Allowed → d.SignsAsItself → d.TheRealCoreTakesIt → d.ok

/-- 6. Core is asked once, for exactly the update that was decided. Right after a record that is what the record stored
    (`crankUsesRecord` in `Proofs/AdapterHistory.lean`). -/
def AsksCoreForThePrice : Prop := ∀ d : Crank, d.ok → ∃ u made, d.facts.decides = .ok u ∧ d.calls = [made] ∧
  made.Is d.core.key d.asked (request u)

/-- 7. Only the market changes, by Core's hand. The adapter does not. -/
def NothingElse : Prop := ∀ d : Crank, d.ok → d.OnlyChanges [d.market.key]

/-- 8. There are examples that work: with a custom feed, with a Pyth feed, and after hours with a price that is too old
    otherwise. And one with the real Core that meets all that 5 asks. In all of them the adapter's address is the one
    that Init asks for (`CanonicalBump`). It meets `SignsAsItself` (`of_canonical` in
    `Proofs/AdapterCrankPromises.lean`). -/
def SomeCallSucceeds : Prop :=
  let ownAddress (d : Crank) :=
    CanonicalBump (AdapterInit.seeds d.adapter.key) d.pid d.authority.key d.adapter.before.pdaBump
  (∀ k ∈ [(FEED_CUSTOM, false), (FEED_PYTH_V2, false), (FEED_CUSTOM, true)], ∃ d : Crank, d.ok ∧ ownAddress d ∧
    d.adapter.before.feedType = k.1 ∧ d.facts.limits.hybrid = k.2 ∧
    (Young (d.facts.pyth false) d.facts.now d.facts.limits.maxAge (d.facts.side false).time ↔ k.2 = false)) ∧
  ∃ d : Crank, d.Allowed ∧ ownAddress d ∧ d.TheRealCoreTakesIt ∧
    Deployed d.core.key Percolator.Core.program d.cpi d.linked

def Promises : Prop :=
  ThePrice ∧ AlwaysWhenThereIsOne ∧ StoppedFeedMoves ∧ WhoCan ∧ SucceedsWithTheRealCore ∧ AsksCoreForThePrice ∧ NothingElse ∧
  SomeCallSucceeds
end Percolator.Oracles.Audit.AdapterCrank
