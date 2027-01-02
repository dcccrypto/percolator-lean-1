import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Accounts
import Percolator.Core.Audit.ExactCounts

/-! # What never happens

Over the same histories as the headline page: whatever anybody does, other programs included. ASSUMED in 1, 4 and 5:
a vault is an address that only the program signs for (`OnlyItSigns`). Core creates each vault as such an address,
but which addresses are such is part of `dep`, which the reader chooses, so this is a condition on `dep`. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions

def vaultOf (c : Chain) (dex : Pubkey) : Pubkey := (dexAt c dex).vaultPda
/-- Core is in `c` with a DEX at `dex`, and takes the step `e` to `c'`. -/
def Next (dep : Deployment) (dex : Pubkey) (c : Chain) (e : TxEntry) (c' : Chain) : Prop :=
  Reached Percolator.Core.program dep c ∧ DexOf c dep.progId dex ∧ EntryStep dep c e c'

/-- What the signers may take out, from the accounts of the call: an owner what their portfolio gives up; the
    cross-margin buffer, bankruptcy buffer and reward key what their own pot of a market gives up. -/
def signedAway (c c' : Chain) (pid dex : Pubkey) (sg : List Pubkey) (k : Pubkey) : Nat :=
  if PortfolioOf c pid dex k then
    if (portfolioAt c k).owner ∈ sg then owedBy c pid dex k - owedBy c' pid dex k else 0
  else if MarketOf c pid dex k then
    let m := marketAt c k
    let m' := marketAt c' k
    (if m.crossMarginBufferAuth ∈ sg then m.crossMarginBuffer.toNat - m'.crossMarginBuffer.toNat else 0) +
    (if m.bankruptcyBufferAuth ∈ sg then m.bankruptcyBuffer.toNat - m'.bankruptcyBuffer.toNat else 0) +
    (if m.rewardRecipient ∈ sg then m.rewardAccrued.toNat - m'.rewardAccrued.toNat else 0)
  else 0

/-- **1. Tokens leave the vault only to those who sign for them**, and no more than their records give up. No other
    way out: a claim after a wind-down and a takeover's fee move money between records, not tokens. -/
def VaultFallsOnlyForSigners : Prop := ∀ (dep : Deployment) (dex : Pubkey) (c c' : Chain) (e : TxEntry),
  Next dep dex c e c' → OnlyItSigns dep (vaultOf c dex) → tokens c' (vaultOf c dex) < tokens c (vaultOf c dex) →
  ∃ metas sg data calls, e = .ours metas sg data calls ∧
    tokens c (vaultOf c dex) - tokens c' (vaultOf c dex) ≤
      ((metas.map (·.key)).eraseDups.map (signedAway c c' dep.progId dex sg)).sum

/-- `b` is `a`, except for what a market counts. So everything that its creator chose, and its number, is the same.
    `reserved` is bytes without meaning. -/
def OnlyMarketCounters (a b : Rec.Market) : Prop := b = { a with
  status := b.status, markPrice := b.markPrice, lastOracleSlot := b.lastOracleSlot, realizedPool := b.realizedPool,
  crossMarginBuffer := b.crossMarginBuffer, totalPosPnl := b.totalPosPnl, oiLong := b.oiLong, oiShort := b.oiShort,
  rawBasisLong := b.rawBasisLong, rawBasisShort := b.rawBasisShort,
  kLong := b.kLong, kShort := b.kShort, resolvedNum := b.resolvedNum, resolvedDen := b.resolvedDen,
  activeLegs := b.activeLegs, rewardAccrued := b.rewardAccrued, premiumEwma := b.premiumEwma,
  crossMarginLent := b.crossMarginLent, bankruptcyBuffer := b.bankruptcyBuffer, reserved := b.reserved,
  premiumSlot := b.premiumSlot, fundingOwed := b.fundingOwed,
  remLong := b.remLong, remShort := b.remShort, windDownSlot := b.windDownSlot }

/-- **2a. A market's rules never change**, from its creation until it is closed. -/
def RulesNeverChange : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k →
  (∃ between, HistoryPath (EntryStep dep) c between c') → MarketOf c' dep.progId dex k →
  (marketAt c' k).marketId = (marketAt c k).marketId → OnlyMarketCounters (marketAt c k) (marketAt c' k)

/-- **2b. A DEX stays what it is.** Its vault and its mint never change. Only the number for the next market does, and
    it never goes down. The account keeps its SOL, so it stays alive. -/
def ADexStays : Prop := ∀ (dep : Deployment) (dex : Pubkey) (c c' : Chain) (e : TxEntry), Next dep dex c e c' →
  DexOf c' dep.progId dex ∧ (c'.acctOrEmpty dex).lamports ≠ 0 ∧
  dexAt c' dex = { dexAt c dex with nextMarketId := (dexAt c' dex).nextMarketId } ∧
  (dexAt c dex).nextMarketId ≤ (dexAt c' dex).nextMarketId

/-- **2c. A new market has a new number.** So a later market at the same address is not the earlier one. -/
def NumbersAreNew : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (e : TxEntry),
  Next dep dex c e c' → ¬ MarketOf c dep.progId dex k → MarketOf c' dep.progId dex k →
  (dexAt c dex).nextMarketId ≤ (marketAt c' k).marketId ∧
  (marketAt c' k).marketId < (dexAt c' dex).nextMarketId

/-- Resolved, with no open position and nothing left in any pot. -/
def Ended (m : Rec.Market) : Prop :=
  m.status = STATUS_RESOLVED ∧ m.activeLegs = 0 ∧ m.totalPosPnl = 0 ∧ m.realizedPool = 0 ∧ m.crossMarginBuffer = 0 ∧
  m.bankruptcyBuffer = 0 ∧ m.rewardAccrued = 0

/-- **2d. A market stays, with its rules and keys, until it has ended.** Its status only moves forward: active,
    winding down, resolved, and never further. So no operation changes a key or a rule, and a market goes only when
    nothing is left. -/
def AMarketStaysUntilItHasEnded : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (e : TxEntry),
  Next dep dex c e c' → MarketOf c dep.progId dex k →
  (MarketOf c' dep.progId dex k ∧ OnlyMarketCounters (marketAt c k) (marketAt c' k) ∧
    (marketAt c k).status ≤ (marketAt c' k).status ∧ (marketAt c' k).status ≤ STATUS_RESOLVED) ∨
  (Ended (marketAt c k) ∧ (c'.acctOrEmpty k).data.size = 0)

/-- **2e. A market does not end in a moment.** From a chain where it is active to one where it is resolved, at least one
    slot passes: the wind-down and the resolving are never in the same slot. -/
def AMarketDoesNotEndInAMoment : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_ACTIVE →
  HistoryPath (EntryStep dep) c es c' → MarketOf c' dep.progId dex k →
  (marketAt c' k).marketId = (marketAt c k).marketId → (marketAt c' k).status = STATUS_RESOLVED → c.slot < c'.slot

/-- A bankruptcy marked the portfolio, and nothing is in it: no money and no place taken. -/
def Emptied (c : Chain) (p : Pubkey) : Prop :=
  let h := portfolioAt c p
  h.bankrupt = 1 ∧ h.capital = 0 ∧ h.totalLockedMm = 0 ∧ h.totalMm = 0 ∧ h.totalIm = 0 ∧ positions c p = []

/-- **3. Only I take my money out, and only I name who may trade for me.** Without my signature my portfolio stays,
    with its owner and its matcher, and no token leaves the vault for what it records. The one exception: a portfolio
    that a bankruptcy emptied may be closed by anybody, who keeps its rent (`CloseEmptied`). A matcher that I
    named trades for me without my signature. That is no withdrawal.
    So over every history that I sign nothing in, my portfolio stays mine, unless a bankruptcy empties it on the
    way and somebody closes it: `Proofs.Never.portfolioStays_ever`.
    Not said here: money can move from my record to another's without a token. See `Headline.Untouched` and
    `Headline.NobodyTakesWhatIsCovered`. -/
def OnlyMeTakesOutAndNamesAMatcher : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) (e : TxEntry),
  Next dep dex c e c' → PortfolioOf c dep.progId dex p →
  (∀ metas sg data calls, e = .ours metas sg data calls → (portfolioAt c p).owner ∉ sg) →
  (Emptied c p ∧ (c'.acctOrEmpty p).data.size = 0) ∨
  PortfolioOf c' dep.progId dex p ∧
  OnlySums (portfolioAt c p) { portfolioAt c' p with bankrupt := (portfolioAt c p).bankrupt } ∧
  (tokens c' (vaultOf c dex) < tokens c (vaultOf c dex) → owedBy c dep.progId dex p ≤ owedBy c' dep.progId dex p)

/-- A record of this DEX: the DEX account, a market or a portfolio. -/
def OfDex (c : Chain) (pid dex k : Pubkey) : Prop := (k = dex ∧ DexOf c pid dex) ∨ MarketOf c pid dex k ∨
  PortfolioOf c pid dex k

/-- **4. One DEX cannot touch another.** A step that changes a record of one changes no record of the other, and takes
    nothing from the other's vault. (SOL can still arrive: rent may be sent anywhere, and so may tokens.) -/
def DexesAreApart : Prop := ∀ (dep : Deployment) (a b k j : Pubkey) (c c' : Chain) (e : TxEntry),
  Next dep a c e c' → DexOf c dep.progId b → a ≠ b → OnlyItSigns dep (vaultOf c b) →
  (OfDex c dep.progId a k ∨ OfDex c' dep.progId a k) → (c'.acctOrEmpty k).data ≠ (c.acctOrEmpty k).data →
  OfDex c dep.progId b j →
  (c'.acctOrEmpty j).data = (c.acctOrEmpty j).data ∧ tokens c (vaultOf c b) ≤ tokens c' (vaultOf c b)

/-- **5. What the program records follows the vault to the unit.** The records that a step is about (`mine`) rise by
    exactly the tokens that arrived, or fall by exactly the tokens that left, and no other record changes. Or no record
    changes at all, and the vault has at least what it had. So rounding moves no unit in or out of the records. That a
    deposit is recorded is on the page `PayIn`; tokens that somebody sends straight to the vault are not. This is about
    the total: that each owner keeps their own capital is sentence 3 and `Headline.Untouched`. -/
def RecordsFollowTheVault : Prop := ∀ (dep : Deployment) (dex : Pubkey) (c c' : Chain) (e : TxEntry),
  Next dep dex c e c' → OnlyItSigns dep (vaultOf c dex) →
  (∃ mine : List Pubkey, mine.Nodup ∧
    owedByAll c' dep.progId dex mine + tokens c (vaultOf c dex) =
      owedByAll c dep.progId dex mine + tokens c' (vaultOf c dex) ∧
    ∀ k, k ∉ mine → owedBy c' dep.progId dex k = owedBy c dep.progId dex k) ∨
  (∀ k, owedBy c' dep.progId dex k = owedBy c dep.progId dex k) ∧
    tokens c (vaultOf c dex) ≤ tokens c' (vaultOf c dex)

/-- **5b. A new DEX starts with nothing**: no token in its vault and nothing recorded. So with 5, and
    assuming what it assumes, the vault always holds at least what the records say. -/
def ANewDexStartsWithNothing : Prop := ∀ (dep : Deployment) (dex : Pubkey) (c c' : Chain) (e : TxEntry),
  Reached Percolator.Core.program dep c → EntryStep dep c e c' → ¬ DexOf c dep.progId dex →
  DexOf c' dep.progId dex → tokens c' (vaultOf c' dex) = 0 ∧ ∀ k, owedBy c' dep.progId dex k = 0

/-- A position of `p` after the step is new, has turned its side, or has more units than before. -/
def Grew (c c' : Chain) (p : Pubkey) : Prop := ∃ l' ∈ positions c' p, l'.side ≠ SIDE_FLAT ∧
  ¬ ∃ l ∈ positions c p, l.market = l'.market ∧ l.marketId = l'.marketId ∧ l.side = l'.side ∧
    l'.rawBasis.toNat ≤ l.rawBasis.toNat

/-- The owner of `p` signed the step, or the matcher that `p` names was called in it (both as recorded before). -/
def Consented (c : Chain) (p : Pubkey) (e : TxEntry) : Prop := ∃ metas sg data calls, e = .ours metas sg data calls ∧
  ((portfolioAt c p).owner ∈ sg ∨
   let ctx := (portfolioAt c p).matcherCtx
   ctx ≠ Pubkey.zero ∧ ∃ call ∈ calls, (∃ writable signer, call.hasAccount ctx writable signer) ∧
     call.programIs (c.acctOrEmpty ctx).owner)

/-- **6. Your positions grow only with your consent.** If after a step a portfolio has a position that is new, has
    turned its side, or has more units than before (a flat one that only holds an unpaid gain is not counted), then
    the owner recorded before the step signed, or the matcher recorded before the step was called and Core accepted
    its answer (the step succeeded). In a takeover it is the taker who signs; whoever is taken over can only lose
    units, never get new ones or a turned side. -/
def PositionsGrowOnlyWithConsent : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) (e : TxEntry),
  Next dep dex c e c' → PortfolioOf c' dep.progId dex p → Grew c c' p →
  PortfolioOf c dep.progId dex p ∧ Consented c p e

/-- **7. A market lends no more of its cross-margin buffer than its limit.** Whenever what it has lent grows, it is
    afterwards at most `maxFrontBps` of what lies there and what is lent. Also in a market without a cross-margin buffer
    key. -/
def LendsOnlyUpToTheLimit : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (e : TxEntry),
  Next dep dex c e c' → MarketOf c dep.progId dex k → MarketOf c' dep.progId dex k →
  (marketAt c k).crossMarginLent.toNat < (marketAt c' k).crossMarginLent.toNat →
  let m := marketAt c' k
  m.crossMarginLent.toNat ≤
    min (m.crossMarginBuffer.toNat + m.crossMarginLent.toNat) Positions.most * m.maxFrontBps.toNat / BPS_DEN.toNat

/-- **8. Prices move only in a price update.** A market's price, the slot of that price, and the two indices that count
    the gains, losses and funding of its sides change only in Op 4, while the market is active, and only if its price
    key signs. No trade, takeover, refresh or closing moves them. (The premium and what is owed
    in funding can move in a trade: `Trade` sentence 8.) -/
def PricesMoveOnlyInAPriceUpdate : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (e : TxEntry),
  Next dep dex c e c' → MarketOf c dep.progId dex k → MarketOf c' dep.progId dex k →
  let m := marketAt c k; let m' := marketAt c' k
  (m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.kLong = m.kLong ∧ m'.kShort = m.kShort) ∨
  ∃ metas sg data calls, e = .ours metas sg data calls ∧ byteArrayRead data 0 = IxOp.updateOracle ∧
    m.oracleAuth ∈ sg ∧ m.status = STATUS_ACTIVE

/-- **9. The markets count exactly what the portfolios hold.** In every history, whatever anybody does: the units on
    each side of a market, its number of open positions and the gains that it owes, booked and not paid yet, are the
    sums over the portfolios, neither more nor less. So a market that no portfolio holds a position in counts none, and
    no booked gain is forgotten or counted twice. And a resolved market can pay every gain at its ratio. -/
def CountsAreExact : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey), Reached Percolator.Core.program dep c →
  Exact.ExactCounts c dep.progId dex

/-- **10. Every market belongs to a real DEX of this program.** The same holds for every portfolio. -/
def EveryRecordNamesARealDex : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k ∨ PortfolioOf c dep.progId dex k →
  DexOf c dep.progId dex

end Percolator.Core.Audit.Never
