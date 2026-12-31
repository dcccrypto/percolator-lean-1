import Percolator.Core.Audit.Accounts
import Percolator.Core.Audit.Funding

/-! # Words for the promises about positions

What a position holds, when a portfolio is up to date, and what is always true in a DEX. -/
namespace Percolator.Core.Audit
open Percolator Percolator.Core

/-- A margin covers five price moves in a row, each by the largest step, and then the fee of a takeover (all in parts of
    10,000, rounded up). Five moves change the value of a position by at most `swing`. Funding is part of a step. -/
def CoversFiveMoves (step fee margin : Nat) : Prop :=
  let swing := 5 * step + divUp (12 * step ^ 2) 10000
  swing + fee + divUp (fee * swing) 10000 ≤ margin
instance (step fee margin : Nat) : Decidable (CoversFiveMoves step fee margin) := by
  unfold CoversFiveMoves; infer_instance

end Percolator.Core.Audit

namespace Percolator.Core.Audit.Positions
open LeanSVM LeanSVM.Verify Percolator Percolator.Core

/-! ### Words -/

/-- The positions of a portfolio. One without units (flat) can still hold an unpaid gain. -/
def positions (c : Chain) (p : Pubkey) : List Rec.Leg :=
  ((List.range 8).map (positionIn (c.acctOrEmpty p).data)).filter (·.active ≠ 0)
/-- The market's value index for one side: it moves with the price and with funding. -/
def index (m : Rec.Market) (side : UInt8) : UInt64 := if side = SIDE_LONG then m.kLong else m.kShort
/-- Contracts that the units of a position stand for, rounded down. Fewer than the units on a side that was cut. -/
def contracts (l : Rec.Leg) (m : Rec.Market) : Nat :=
  if sideUnits l m ≤ sideContracts l m then l.rawBasis.toNat
  else l.rawBasis.toNat * (sideContracts l m).toNat / (sideUnits l m).toNat
def mm (l : Rec.Leg) (m : Rec.Market) : Nat := marginNeeded l m m.mmBps
def im (l : Rec.Leg) (m : Rec.Market) : Nat := marginNeeded l m m.imBps

/-- **Settled**: the market has not moved since the position was last settled. The value index and both margins
    stored in the position are what the market gives now; a cut of the side changes the margins too. Nothing is
    stamped. -/
def Settled (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, l.side ≠ SIDE_FLAT →
  let m := marketAt c l.market
  l.entryK = index m l.side ∧ l.cachedMm.toNat = mm l m ∧ l.cachedIm.toNat = im l m
/-- The largest amount that a field holds: 18 trillion dollars. -/
def most : Nat := 2 ^ 64 - 1
/-- What the market can pay winners: the money that losers paid, and cross-margin buffer that it may still lend. -/
def funds (m : Rec.Market) : Nat := m.realizedPool.toNat + min m.crossMarginBuffer.toNat
  (min (m.crossMarginBuffer.toNat + m.crossMarginLent.toNat) most * m.maxFrontBps.toNat / BPS_DEN.toNat -
      m.crossMarginLent.toNat)
/-- What the open positions of the larger side are worth at the market's last price, rounded up. -/
def openWorth (m : Rec.Market) : Nat := divUp (max m.oiLong.toNat m.oiShort.toNat * m.markPrice.toNat) POS_SCALE.toNat
/-- A side has units but no contract: a closing left nobody there with a contract, and not all of these positions are
    cleared yet (`ClearPosition`). -/
@[reducible] def Uncleared (m : Rec.Market) : Prop :=
  (m.oiLong = 0 ∧ m.rawBasisLong ≠ 0) ∨ (m.oiShort = 0 ∧ m.rawBasisShort ≠ 0)
/-- What the positions ask of the bankruptcy buffer: the market's share of their worth, rounded up; 0 once no position
    is open. While positions are `Uncleared` they ask all of it: their losses may not be booked yet. -/
def bankruptcyBufferAsks (m : Rec.Market) : Nat :=
  if Uncleared m then m.bankruptcyBuffer.toNat else divUp (openWorth m * m.minBankruptcyBufferBps.toNat) BPS_DEN.toNat
/-- The market can pay all gains that it owes now. -/
def CanPay (m : Rec.Market) : Prop := m.status = STATUS_ACTIVE ∧ m.totalPosPnl.toNat ≤ funds m
/-- What a refresh pays of a booked `gain`, when the market owes `owed` in all (`owed` includes this gain). All of
    it, if the market can pay everything it owes. Otherwise what its pool holds beyond what it owes everybody else; no
    cross-margin buffer is lent for a part. A market that is not active pays nothing. -/
def payable (m : Rec.Market) (owed gain : Nat) : Nat :=
  if m.status ≠ STATUS_ACTIVE then 0
  else if owed ≤ funds m then gain
  else m.realizedPool.toNat - (owed - gain)

/-- **Up to date: a refresh now would change nothing** (sentence 1a). As a comparison: every position is settled; a gain
    is still unpaid only if its market can pay nothing of it now (`payable`); every lock is full, or no free money
    is left. This is the only definition, for every handler that needs it.
    So a deposit makes a portfolio with a short lock not up to date, until the next refresh fills the lock.
    And so does somebody else's loss, if it lets the market pay my gain.
    WARNING: it says nothing about the AGE of the price. Each handler that needs a young price asks for it itself. -/
def UpToDate (c : Chain) (p : Pubkey) : Prop := Settled c p ∧
  (∀ l ∈ positions c p, payable (marketAt c l.market) (marketAt c l.market).totalPosPnl.toNat l.posPnl.toNat = 0 ∧
    l.lockedMm ≤ l.cachedMm) ∧
  ((portfolioAt c p).capital = 0 ∨ ∀ l ∈ positions c p, l.lockedMm = l.cachedMm)
/-- `m'` is `m`, except for the money that settling moves. -/
def OnlyMoneyMoved (m m' : Rec.Market) : Prop :=
  m' = { m with realizedPool := m'.realizedPool, totalPosPnl := m'.totalPosPnl,
                crossMarginBuffer := m'.crossMarginBuffer,
                crossMarginLent := m'.crossMarginLent }
/-- `m'` is `m`, except for that money, the bankruptcy buffer, both sides, the status and the slot of the wind-down. -/
def OnlyMoneyAndSides (m m' : Rec.Market) : Prop :=
  m' = { m with realizedPool := m'.realizedPool, totalPosPnl := m'.totalPosPnl,
                crossMarginBuffer := m'.crossMarginBuffer,
                crossMarginLent := m'.crossMarginLent, bankruptcyBuffer := m'.bankruptcyBuffer, status := m'.status,
                oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                rawBasisShort := m'.rawBasisShort, activeLegs := m'.activeLegs,
                windDownSlot := m'.windDownSlot }
/-- `h'` is `h`, except for the sums. -/
def OnlySums (h h' : Rec.Portfolio) : Prop :=
  h' = { h with capital := h'.capital, totalLockedMm := h'.totalLockedMm, totalMm := h'.totalMm,
                totalIm := h'.totalIm }
/-- How many units one contract of a side may at most be split into. -/
def UNITS_PER_CONTRACT : Nat := 1000
/-- A side has at most `UNITS_PER_CONTRACT` units for a contract, unless it has no contract left at all. -/
@[reducible] def ShareKept (contracts units : Nat) : Prop := contracts = 0 ∨ units ≤ UNITS_PER_CONTRACT * contracts
/-- The market has a price, and it is young enough. A new market has none yet: its `markPrice` is 0. -/
def Young (c : Chain) (m : Rec.Market) : Prop :=
  m.markPrice ≠ 0 ∧ c.slot.toNat ≤ m.lastOracleSlot.toNat + m.maxStaleness.toNat
/-- **Priced**: every active market where the portfolio has a position has a young price. A market that winds down needs
    none: its last price stays. -/
def Priced (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, l.side ≠ SIDE_FLAT →
  let m := marketAt c l.market
  m.status = STATUS_ACTIVE → Young c m

/-! ### What is always true in a DEX -/

def units (side : UInt8) (l : Rec.Leg) : Nat := if l.side = side then l.rawBasis.toNat else 0
/-- Sum over the positions that these portfolios hold in one market. -/
def heldIn (c : Chain) (ps : List Pubkey) (mkt : Pubkey) (f : Rec.Leg → Nat) : Nat :=
  (ps.map fun p => (((positions c p).filter (·.market = mkt)).map f).sum).sum

/-- What holds of lent cross-margin buffer and of the payout ratio. The cross-margin buffer is lent only while the pool
    is empty, a market with limit 0 has lent nothing, and a resolved market pays at most 100%. -/
def Lending (m : Rec.Market) : Prop :=
  (m.realizedPool = 0 ∨ m.crossMarginLent = 0) ∧ (m.maxFrontBps = 0 →
      m.crossMarginLent = 0) ∧ m.resolvedNum ≤ m.resolvedDen
instance (m : Rec.Market) : Decidable (Lending m) := by unfold Lending; infer_instance

/-- The limits of the program for one market: its two sides, its rules, its price, its premium, which is at most the
    market's largest, and the funding owed (`Funding.lean`). The least margin is not 0, and the maintenance margin
    covers five moves and a takeover (`CoversFiveMoves`): two rules of `CreateMarket`, which never change. -/
def Limits (m : Rec.Market) : Prop :=
  (m.status = STATUS_ACTIVE → m.oiLong = m.oiShort) ∧ m.oiLong ≤ MAX_OI ∧ m.oiShort ≤ MAX_OI ∧
  m.oiLong ≤ m.rawBasisLong ∧ m.oiShort ≤ m.rawBasisShort ∧ m.rawBasisLong ≤ MAX_RAW ∧ m.rawBasisShort ≤ MAX_RAW ∧
  max m.oiLong.toNat m.oiShort.toNat * m.markPrice.toNat ≤ MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat ∧
  (m.liqFeeBps ≤ m.mmBps ∧ m.mmBps ≤ m.imBps ∧ 0 < m.minMm ∧
    CoversFiveMoves m.maxMoveBps.toNat m.liqFeeBps.toNat m.mmBps.toNat) ∧ m.imBps ≤ BPS_DEN ∧ m.tradeFeeBps ≤ 1000 ∧
  m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
  m.minMm ≤ MAX_MKT_NOTIONAL ∧ m.maxMoveBps ≤ 1500 ∧ m.markPrice ≤ MAX_PRICE ∧
  (Funding.premium m).natAbs ≤ Funding.top m ∧
  -- owed: at most what the last price update left (80 hours), and the time from it to the last trade
  (Funding.owed m).natAbs ≤ Funding.top m * (SLOTS_PER_8H.toNat * 10 +
    min (SLOTS_PER_8H.toNat * 10) (m.premiumSlot.toNat - m.lastOracleSlot.toNat)) ∧
  -- while a market has no price, nobody has a position there, and it owes no gains
  (m.markPrice = 0 → m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0 ∧ m.activeLegs = 0 ∧
    m.totalPosPnl = 0) ∧
  -- a resolved market has lent nothing: resolving writes it off
  (m.status = STATUS_RESOLVED → m.crossMarginLent = 0) ∧
  -- in an active market a thousand units are always worth at least one contract, unless their whole side has no
  -- contract left
  (m.status = STATUS_ACTIVE →
    ShareKept m.oiLong.toNat m.rawBasisLong.toNat ∧ ShareKept m.oiShort.toNat m.rawBasisShort.toNat) ∧
  -- the money of a market has somewhere to go when it resolves
  (m.crossMarginBufferAuth ≠ Pubkey.zero ∨ m.rewardRecipient ≠ Pubkey.zero) ∧
  -- no market has the number 0: the DEX counts its markets from 1
  m.marketId ≠ 0 ∧ Lending m

/-- **Sane**: true of everything the program made. Every sentence about a call assumes it, and every call keeps it
    (`Headline` 0 and 0b). The sums are about ALL portfolios and markets of the DEX together: if it were said only for
    mine, a call for somebody else could break it for me. -/
def Sane (c : Chain) (pid dex : Pubkey) : Prop :=
  -- a sum in a market is at least the sum of its parts
  (∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf c pid dex p) →
    ∀ k, MarketOf c pid dex k → let m := marketAt c k
      heldIn c ps k (units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
      heldIn c ps k (units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
      heldIn c ps k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
      heldIn c ps k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat) ∧
  -- a free place is all zeros; each market is held at most once
  -- no position is empty, and it names its real market (so that market is not closed)
  (∀ p, PortfolioOf c pid dex p → SumsExact (c.acctOrEmpty p).data ∧
    (∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active = 0 → positionIn (c.acctOrEmpty p).data j = noPosition) ∧
    ((positions c p).map (·.marketId)).Nodup ∧ ∀ l ∈ positions c p,
      MarketOf c pid dex l.market ∧ l.marketId = (marketAt c l.market).marketId ∧
      (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧
      (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧ (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.side ≠ SIDE_FLAT → (marketAt c l.market).status ≠ STATUS_RESOLVED) ∧
      -- recorded margins are those of a value within the limits, so their sums cannot overflow
      l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57) ∧
  -- markets are within the program's limits, and no premium was set in the future
  (∀ k, MarketOf c pid dex k → Limits (marketAt c k) ∧ (marketAt c k).premiumSlot.toNat ≤ c.slot.toNat) ∧
  -- the DEX (if `dex` is one: `Sane` is also asked of other keys), each market and each portfolio holds SOL:
  -- Solana removes an account without any
  ∀ k, k = dex ∧ DexOf c pid k ∨ MarketOf c pid dex k ∨ PortfolioOf c pid dex k → (c.acctOrEmpty k).lamports ≠ 0

end Percolator.Core.Audit.Positions
