import Percolator.Core.Audit.Never
import Percolator.Core.Audit.Resolve

/-! # The books close: why a winner can get less when a market ends

Alice is long, Bob is short. His loss is $70 more than his position's own money, his free money and the market's
bankruptcy buffer. Nobody else leaves a debt in this market, before or after, and no side of it was ever cut before.
When the market is resolved (Op 16), a gain of $500 is booked for Alice. Her claim pays at least $430: what she misses
is Bob's unpaid debt, and nothing else.

In general two numbers of a market's history say how much can be missing:
* `X`, the debts that stayed unpaid in it, of all losers together (`Unpaid`);
* `w`, the ROUNDING WON of the page `Headline` (4b): what its holders together won at the price updates because a side
  had been cut. A cut leaves contracts without a holder, and the price index of a cut side is rounded. Op 12 cuts the
  other side when it closes a position in an active market, a broke one or a thin one (`CloseThin`). `w` can be below 0.
  It is 0 where no side was ever cut (`NothingWonWithoutABankruptcy`), and only an active market gets a price update. So
  it is 0 in the story: Bob's debt starts the wind-down.
What the booked gains of a market miss when it is resolved, and the lent cross-margin buffer that is written off then,
are together at most `X + w`, or nothing if that is below 0 (sentences 2 and 3), whoever called what, in whatever order.
Only the rounding of each payout comes on top: at most one millionth of a dollar for each gain, and nothing if `X + w`
is not above 0.

ASSUMED: no position in this market loses more than 18 trillion dollars between two settlings. What is above is dropped
(`LossesFit`, as in `Headline` 4b).
NOT SAID:
* How large `X` and `w` get. The later the keeper, the larger the debts can be (`Headline` 4a, 4h). On a cut side
  anybody can add a little to the contracts without a holder by trading (`Headline`, WHAT IS LEFT).
* That a broke position is closed in time. Until Op 12 closes it, its loss is in no `X`.
* That other markets do not matter. A loser's free money pays older markets first, so losses there can make a debt here
  larger. Of another market only what a lock holds above its maintenance margin and a gain that can be paid now help.
* That the winners miss all of `X + w`. It is a bound: a loss is rounded up and a gain down, and the market keeps the
  difference.
* Who misses it. What was paid before stays paid. The gains that are still booked at Op 16 bear it first, all at one
  ratio, and that can be a single one. Lent buffer is lost only when they get nothing. Cross-margin buffer that is not
  lent does not help them.
* Anything about a gain that is not booked. Each booking rounds a gain down. It drops what would lift the gain, or all
  that the market owes, above 18 trillion dollars. And a close of somebody else can take a part of my position, or all
  of it, and with it what that part could still win (`PortfolioText.OthersInTheMarket`).
* When a gain is paid. What the market cannot pay now waits for a later refresh, or for a claim once it is resolved.
* That I can withdraw what a claim pays. It becomes free money, and my losses in other markets can need it.

An example where the premises of sentence 2 hold is `Proofs.Story.shownBooks`: $11 of lent buffer is lost there. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Books

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline Percolator.Core.Audit.Resolve

/-! ### What a debt is

A loss is paid from the position's unpaid gain and lock, then from the free money of the whole portfolio, then from the
market's bankruptcy buffer. What none of them pays is the debt. The call itself computes it the same way
(`PortfolioText.Call`); here it is written for a chain. -/

/-- What a position adds to its owner's free money when the portfolio is settled: what its lock holds above its
    maintenance margin once it has paid its own loss, and what its market can pay of its gain now. -/
def freed (c : Chain) (l : Rec.Leg) : Nat :=
  let m := marketAt c l.market
  let left := l.lockedMm.toNat - (-(booked c l)).toNat
  left - min left (mm l m) + payable m (m.totalPosPnl.toNat - l.posPnl.toNat + (booked c l).toNat) (booked c l).toNat
/-- The part of a loss that neither the position (`shortBy`) nor the free money of its portfolio pays. Older markets are
    paid first. -/
def missing (c : Chain) (p : Pubkey) (l : Rec.Leg) : Nat :=
  let free := (portfolioAt c p).capital.toNat + ((positions c p).map (freed c)).sum
  shortBy c l - (free - (((positions c p).filter (·.marketId < l.marketId)).map (shortBy c)).sum)
/-- **The unpaid debt**, if `p` is closed now: what is missing in market `k` after its bankruptcy buffer is empty. -/
def debt (c : Chain) (p k : Pubkey) : Nat :=
  (((positions c p).filter (·.market = k)).map fun l => missing c p l - (marketAt c k).bankruptcyBuffer.toNat).sum

/-- What one step leaves unpaid in market `k`: only Op 12 (close a broke portfolio, its second account) can. -/
def newDebt (k : Pubkey) (c : Chain) : TxEntry → Nat
  | .ours metas _ data _ =>
    if byteArrayRead data 0 = IxOp.liquidate then (metas[1]?.elim 0 fun p => debt c p.key k) else 0
  | .other _ => 0

/-- **The debts that stay unpaid along a history** of the market at `k` (`CountedHistory`), in millionths of a dollar:
    `X` of them before it, `X'` after it. Like `w` they are back at 0 while there is no market at `k`. -/
inductive Debts (dep : Deployment) (dex k : Pubkey) (ps : List Pubkey) :
    ∀ {c : Chain} {w : Rat} {cut : Bool} {es : List TxEntry} {c' : Chain} {w' : Rat} {cut' : Bool},
    CountedHistory dep dex k ps c w cut es c' w' cut' → Nat → Nat → Prop where
  | nil {c : Chain} {w : Rat} {cut : Bool} (X : Nat) : Debts dep dex k ps (.nil c w cut) X X
  | entry {c c' c'' : Chain} {e es w w'' cut cut''} {X X' : Nat} (fits : LossesFit c dep.progId dex k)
      (step : EntryStep dep c e c')
      (all : ∀ p, PortfolioOf c dep.progId dex p → (∃ l ∈ positions c p, l.market = k) → p ∈ ps)
      {way : CountedHistory dep dex k ps c' _ _ es c'' w'' cut''}
      (rest : Debts dep dex k ps way (if MarketOf c' dep.progId dex k then X + newDebt k c e else 0) X') :
      Debts dep dex k ps (.entry (w := w) (cut := cut) fits step all way) X X'
  | reap {c c'' : Chain} {es w w'' cut cut''} {X X' : Nat}
      {way : CountedHistory dep dex k ps (reapZeroLamportAccounts c) w cut es c'' w'' cut''}
      (rest : Debts dep dex k ps way X X') : Debts dep dex k ps (.reap way) X X'
  | time {c c' c'' : Chain} {es w w'' cut cut''} {X X' : Nat} (slot : c.slot.toNat ≤ c'.slot.toNat)
      (accts : c'.accts = c.accts)
      {way : CountedHistory dep dex k ps c' w cut es c'' w'' cut''}
      (rest : Debts dep dex k ps way X X') : Debts dep dex k ps (.time slot accts way) X X'

/-- **The market at `k` came to `c` with `X` of unpaid debts and `w` of ROUNDING WON**, and with a side that was cut
    (`cut`) or without one: a `History` in which the debts are counted too, from 0. -/
def Unpaid (dep : Deployment) (dex k : Pubkey) (c : Chain) (w : Rat) (cut : Bool) (X : Nat) : Prop :=
  dep.entrypoint = Percolator.Core.program ∧ dep.progId ≠ systemProgId ∧
  ∃ ps c₀ es, ∃ way : CountedHistory dep dex k ps c₀ 0 false es c w cut,
    ps.Nodup ∧ StartsNew dep.progId c₀ ∧ Debts dep dex k ps way 0 X

/-- **Every history has its debts.** Where several histories lead to the same chain, each has its own `X` and `w`, and
    the sentences hold for each, so also for the smallest `X + w`. -/
def EveryHistoryHasItsDebts : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain) (w : Rat) (cut : Bool),
  History dep dex k c w cut ↔ ∃ X, Unpaid dep dex k c w cut X

/-! ### The sentences -/

/-- **1. While a market is active, nobody has left an unpaid debt in it.** A debt that stays unpaid starts the
    wind-down. A broke position that nobody has closed yet is not counted. -/
def NoDebtWhileActive : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain) (w : Rat) (cut : Bool) (X : Nat),
  Unpaid dep dex k c w cut X → MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_ACTIVE → X = 0

/-- What a gain misses at the ratio of a resolved market. Each gain is rounded down by itself (`ClaimCall.pay`). -/
def missed (m : Rec.Market) (gain : Nat) : Nat := gain - gain * m.resolvedNum.toNat / m.resolvedDen.toNat

/-- **2. All winners together.** When a market is resolved (Op 16), take what all its booked gains together miss, and
    the cross-margin buffer that is still lent, which is written off. That is at most `X + w`, or 0 if that is below 0,
    and for rounding at most one millionth of a dollar more for each gain. `ps` names every portfolio with a
    position. -/
def WhatAllWinnersMiss : Prop := ∀ (dep : Deployment) (d : ResolveCall) (w : Rat) (cut : Bool) (X : Nat),
  d.pid = dep.progId → d.ok → Unpaid dep d.mkt.before.dex d.mkt.key d.c w cut X →
  let m := d.mkt.before
  ∃ ps : List Pubkey, ps.Nodup ∧ (∀ p ∈ ps, PortfolioOf d.c d.pid m.dex p) ∧
    (∀ p, PortfolioOf d.c d.pid m.dex p → positions d.c p ≠ [] → p ∈ ps) ∧
    let all := heldIn d.c ps d.mkt.key
    ((all (fun l => missed d.mkt.after l.posPnl.toNat) + m.crossMarginLent.toNat : Nat) : Rat) ≤
      max (X + w) 0 + (all (fun l => if l.posPnl = 0 then 0 else 1) : Nat)

/-- **3. Each winner.** A claim (Op 17) pays no more than the gain, and misses at most `X + w` of it, rounding included.
    So if nobody left a debt and `w` is not above 0, every gain is paid in full, to the unit. -/
def WhatEachWinnerMisses : Prop := ∀ (dep : Deployment) (d : ClaimCall) (w : Rat) (cut : Bool) (X : Nat),
  d.pid = dep.progId → d.ok → Unpaid dep d.mkt.before.dex d.mkt.key d.c w cut X →
  d.pay ≤ d.leg.posPnl.toNat ∧ (d.leg.posPnl.toNat : Rat) ≤ d.pay + max (X + w) 0

/-- **4. The ratio stays.** From Op 16 until the market is closed nothing changes it. So the ratio of sentence 2 is the
    one that every claim pays, whoever claims first. -/
def TheRatioStays : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_RESOLVED →
  (∃ between, HistoryPath (EntryStep dep) c between c') → MarketOf c' dep.progId dex k →
  (marketAt c' k).marketId = (marketAt c k).marketId →
  (marketAt c' k).status = STATUS_RESOLVED ∧ (marketAt c' k).resolvedNum = (marketAt c k).resolvedNum ∧
  (marketAt c' k).resolvedDen = (marketAt c k).resolvedDen

end Percolator.Core.Audit.Books
