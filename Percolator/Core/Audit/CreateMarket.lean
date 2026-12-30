import LeanSVM.Verify.PromiseSyntax
import Percolator.Core.Audit.Positions
import Percolator.Core.Program

/-!
# Core Op 2 `CreateMarket`

Anybody can create a market in a dex, with rules that then never change. Nobody has to agree.
Accounts: dex (writable), market (writable, signs), mint, price key. Data: `Terms`, 209 bytes.
The market account exists already: it belongs to this program, has the size of a market, and its first four bytes are
0, which no record of this program has. Whatever stood in the rest before, sentence 2 says every byte after the call. It
signs, so nobody else can use the account that you prepared.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit

/-- A margin covers five price moves in a row, each by the largest step, and then the fee of a takeover (all in parts of
    10,000, rounded up). Five moves change the value of a position by at most `swing`. Funding is part of a step. -/
def CoversFiveMoves (step fee margin : Nat) : Prop :=
  let swing := 5 * step + divUp (12 * step ^ 2) 10000
  swing + fee + divUp (fee * swing) 10000 ≤ margin
/-- What a position outlasts because of this: sentence 4d in `Audit/Headline.lean`. -/
def MarginRule (m : Rec.Market) : Prop :=
  m.maxMoveBps.toNat ≤ 1500 ∧ CoversFiveMoves m.maxMoveBps.toNat m.liqFeeBps.toNat m.mmBps.toNat

end Percolator.Core.Audit

namespace Percolator.Core.Audit.CreateMarket
open LeanSVM LeanSVM.Verify Percolator Percolator.Core

open Percolator.Core.Impl.CreateMarket

svm_call Call accounts Create entry Core.program opcode IxOp.createMarket
  records dex : Rec.Dex, market : Rec.Market
/-- What the creator asks for, one field after the other. A key of 32 zero bytes means "nobody". -/
def Call.terms (d : Call) : Terms where
  imBps := byteArrayReadU64 d.ix 1
  mmBps := byteArrayReadU64 d.ix 9
  liqFeeBps := byteArrayReadU64 d.ix 17
  tradeFeeBps := byteArrayReadU64 d.ix 25
  maxMoveBps := byteArrayReadU64 d.ix 33
  maxOi := byteArrayReadU64 d.ix 41
  maxStaleness := byteArrayReadU64 d.ix 49
  minMm := byteArrayReadU64 d.ix 57
  fundingCfg := byteArrayReadU64 d.ix 65
  maxFrontBps := byteArrayReadU64 d.ix 73
  rewardRecipient := byteArrayReadPubkey d.ix 81
  insuranceAuth := byteArrayReadPubkey d.ix 113
  bufferAuth := byteArrayReadPubkey d.ix 145
  rentTo := byteArrayReadPubkey d.ix 177

/-! ### When it works -/

/-- The rules of the market are sound. Every limit is here, none is somewhere else. -/
def Sound (t : Terms) : Prop :=
  -- the maintenance margin covers five moves and then the fee of a takeover, see sentence 3
  CoversFiveMoves t.maxMoveBps.toNat t.liqFeeBps.toNat t.mmBps.toNat ∧
  -- a new position is not taken over after one move
  t.mmBps.toNat + t.maxMoveBps.toNat ≤ t.imBps.toNat ∧ t.imBps ≤ 10000 ∧
  -- the price can move, at most by 15% in one update
  1 ≤ t.maxMoveBps ∧ t.maxMoveBps ≤ 1500 ∧
  1 ≤ t.maxStaleness ∧ t.maxStaleness ≤ MAX_STALENESS ∧
  0 < t.minMm ∧ t.minMm ≤ MAX_MKT_NOTIONAL ∧
  0 < t.maxOi ∧ t.maxOi ≤ MAX_OI ∧
  t.tradeFeeBps ≤ 1000 ∧ t.maxFrontBps ≤ 10000 ∧
  -- no funding, or a cap between 0.01% and 10% in eight hours, and a fade in slots (`Audit/Funding.lean`)
  (t.fundingCfg = 0 ∨ (let most := (t.fundingCfg >>> 32) &&& 0xFFFF; 1 ≤ most ∧ most ≤ MAX_FUND_8H_BPS)) ∧
  -- somebody receives the trading fees, and somebody receives what is left when the market ends
  (t.tradeFeeBps = 0 ∨ t.rewardRecipient ≠ Pubkey.zero) ∧
  (t.insuranceAuth ≠ Pubkey.zero ∨ t.rewardRecipient ≠ Pubkey.zero) ∧
  -- somebody gets the SOL of the market account back
  t.rentTo ≠ Pubkey.zero

def Call.Allowed (d : Call) : Prop :=
  d.metas.length = Create.count ∧ d.Distinct ∧ d.ix.size = 209 ∧
  d.dex.writable ∧ d.market.writable ∧ d.market.signed ∧
  IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ d.mint.key = d.dex.before.quoteMint ∧
  -- the market account is this program's and was never used: every record starts with four bytes that are not 0
  IsRecord d.market.old d.pid Rec.Market.size 0 ∧
  -- the dex still has a number to give, and it is not 0
  0 < d.dex.before.nextMarketId ∧ d.dex.before.nextMarketId.toNat + 1 < 2 ^ 64 ∧
  Sound d.terms

/-- 1. Exactly these calls succeed. No other program is called, so nothing else can stop it. -/
def Works : Prop := (∀ d : Call, d.ok ↔ d.Allowed) ∧ Call.ExactlyThisManyAccounts

/-! ### What it does -/

/-- 2. The new market is exactly what you asked for, with the next number of the dex. Every field is listed here; the
    others are 0: it has no price, and nobody has a position in it. The oracle can give the first price from the next
    slot on (Op 4), and no step limits it. If no price comes for `maxStaleness` slots, anybody can wind the market
    down. -/
def ExactlyAsAsked : Prop := ∀ d : Call, d.ok → d.market.OnlyDataChanges ∧
  IsRecord d.market.new d.pid Rec.Market.size Rec.Market.marker ∧
  d.market.after = { Rec.Market.readBytes ByteArray.empty with
    status := STATUS_ACTIVE, marketId := d.dex.before.nextMarketId, dex := d.dex.key, oracleAuth := d.oracle.key
    lastOracleSlot := d.c.slot, maxStaleness := d.terms.maxStaleness, rentTo := d.terms.rentTo
    imBps := d.terms.imBps, mmBps := d.terms.mmBps, liqFeeBps := d.terms.liqFeeBps
    tradeFeeBps := d.terms.tradeFeeBps, maxMoveBps := d.terms.maxMoveBps, maxOi := d.terms.maxOi
    minMm := d.terms.minMm, fundingCfg := d.terms.fundingCfg, maxFrontBps := d.terms.maxFrontBps.toUInt16
    rewardRecipient := d.terms.rewardRecipient, insuranceAuth := d.terms.insuranceAuth
    bufferAuth := d.terms.bufferAuth
    -- nothing has moved yet
    kLong := K_ZERO, kShort := K_ZERO, premiumEwma := PREM_ZERO, premiumSlot := 0, fundingOwed := PREM_ZERO }

/-- 3. **The maintenance margin covers five price moves in a row, each by the largest step, and then the fee of a
    takeover.** This counts one full margin. It does not say how many updates a keeper has: a lock can be short of the
    margin already (Headline 4d, 4h). -/
def MarginCoversFiveMoves : Prop := ∀ d : Call, d.ok → MarginRule d.market.after

/-- 4. The dex counts on by one. Nothing else in the dex changes, and no other account does. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok → d.OnlyChanges [d.dex.key, d.market.key] ∧ d.calls = [] ∧
  d.dex.OnlyDataChanges ∧ d.dex.after = { d.dex.before with nextMarketId := d.dex.before.nextMarketId + 1 }

/-- 5. An example that must exist. -/
def Example : Prop := ∃ d : Call, d.ok

/-!
### Before you use somebody's market

These are choices of the creator, and the program does not judge them:
- The price key decides the price. Nobody checks that it can work, and nothing limits its
  first price. `EwmaOracle` serves only a market with `maxMoveBps` of at least 2, funding, and a trading fee that is
  high enough for it.
- The insurance key and the buffer key can take that money out completely at any time, also while positions are open. A
  pool with a waiting time does not protect against a run: who asked early can leave just before a loss.
  Without a buffer, the next bankrupt position that is closed puts the market into wind-down.
- `maxStaleness`: for this long the last price counts, for trades, takeovers and withdrawals, and nobody can wind the
  market down. A long one also lets somebody who holds both sides keep a gain at the buffer's expense.
  After a long silence the price returns in steps of at most `maxMoveBps`. Until it has caught up, trades and takeovers
  happen at a price that is behind the real one. Funding is charged for at most 80 hours of a silence.
- `maxMoveBps` against `mmBps`: the faster the price may move compared with the margin, the less time there is to take
  a position over before it is broke.
- `fundingCfg`, the funding cap and the fade (`Audit/Funding.lean`): the trading fee is all that deters moving the
  premium by trading with oneself. As a rule of thumb it pays only if `min(cap, maxMoveBps) × fade` is above `144,000 ×
  tradeFeeBps` (basis points and slots); a fade of 0 never ends, so there it always pays for somebody patient enough.
  The rule counts what was open when the premium was moved. Contracts that open later thin the premium (`Trade` 8b)
  unless they open at its price, but they also pay what is owed and not charged yet: what came since the last update,
  and up to 80 hours of the largest premium that updates left over because the price moved too fast (`Funding`, first
  warning; `Cranks`).
  Example: $100,000 open on each side, a fee of 0.1%. Moving the premium to nine tenths of a cap of 5 bps costs about
  $500 in fees and then earns at most $45 per eight hours, less as it fades. With a cap and a `maxMoveBps` of 10% it
  earns $9,000 per eight hours. Nothing in the program checks this rule. Whoever receives the fees pays nothing.
- `minMm` is the smallest margin of a position. A large one keeps small traders and small liquidators out.
-/
def Promises : Prop := Works ∧ ExactlyAsAsked ∧ MarginCoversFiveMoves ∧ NothingElseChanges ∧
  Example

end Percolator.Core.Audit.CreateMarket
