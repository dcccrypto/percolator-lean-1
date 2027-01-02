import Percolator.Core.Audit.Never
import Percolator.Core.Audit.Resolve

/-! # The books close: where the money is that a winner does not get

Alice is long, and a gain of $500 is booked for her and not paid yet. Bob was short, and his loss is $70 more than his
position's own money, his free money and the market's bankruptcy buffer. The market ends. Alice gets at least $430: what
she misses is Bob's unpaid debt, and nothing else.

In general: whatever the winners of a market miss of their booked gains when it ends, and whatever lent cross-margin
buffer is lost then, debts of at least that size stayed unpaid in this market (sentences 2 and 3). Nothing else makes
them miss more, whoever calls what, in whatever order. Only rounding comes on top: at most one millionth of a dollar for
each gain, and nothing if no debt stayed unpaid.

The page `Never` has the other half: when records change, the vault's tokens change by the same amount (5), and a market
owes exactly the sum of its booked and unpaid gains (9).

ASSUMED: no position in this market loses more than 18 trillion dollars between two settlings. What is above is dropped
(`LossesFit`, as in `Headline` 4b).
NOT SAID:
* How large `X` gets. The later the keeper, the larger the debts can be (`Headline` 4a, 4h). A loser's free money pays
  older markets first, and no lock or unpaid gain in another market pays. So other markets can make a debt here larger.
* That the winners miss all of `X`. It is a bound: a loss is rounded up and a gain down, and the market keeps that.
* Who misses it. What was paid before the end stays paid; the gains that still wait at the end share the rest. That can
  be a single one.
* Anything about a gain that is not booked. Each booking rounds a gain down by less than one millionth of a dollar. It
  drops what would lift the gain, or all that the market owes, above 18 trillion dollars. And a close of somebody else
  can end my position, and with it what it could still win (`PortfolioText.OthersInTheMarket`).
* When a gain is paid. What an active market does not pay waits until the market is resolved and somebody claims it.

An example where all premises hold is `Proofs.Story.shownBooks`: Ann is owed 713.822, Bob leaves 4.822 unpaid, and she
is paid 709. -/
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

/-- **A history, and the sum `X` of the debts that stayed unpaid in market `k` on the way**, in millionths of a dollar.
    It starts at 0 with each market. -/
inductive Unpaid (dep : Deployment) (dex k : Pubkey) : Chain → Nat → Prop where
  | start {c : Chain} (entry : dep.entrypoint = Percolator.Core.program) (ne : dep.progId ≠ systemProgId)
      (new : StartsNew dep.progId c) : Unpaid dep dex k c 0
  | step {a b : Chain} {e : TxEntry} {X : Nat} (before : Unpaid dep dex k a X) (fits : LossesFit a dep.progId dex k)
      (one : EntryStep dep a e b) :
      Unpaid dep dex k b (if MarketOf b dep.progId dex k then X + newDebt k a e else 0)
  | reap {c : Chain} {X : Nat} (before : Unpaid dep dex k c X) : Unpaid dep dex k (reapZeroLamportAccounts c) X
  | time {c c' : Chain} {X : Nat} (before : Unpaid dep dex k c X) (slot : c.slot.toNat ≤ c'.slot.toNat)
      (accts : c'.accts = c.accts) : Unpaid dep dex k c' X

/-- **Every state that the histories of `Headline` 4b reach has an `X`**, and no other state has one. Where several fit,
    the sentences hold for each, so also for the smallest. -/
def EveryHistoryHasItsDebts : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain),
  ReachedWithLossesInFull dep dex k c ↔ ∃ X, Unpaid dep dex k c X

/-! ### The sentences -/

/-- **1. While a market is active, nobody has left an unpaid debt in it.** A debt that stays unpaid starts the
    wind-down. -/
def NoDebtWhileActive : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain) (X : Nat),
  Unpaid dep dex k c X → MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_ACTIVE → X = 0

/-- What a gain misses at the ratio of a resolved market. Each gain is rounded down by itself (`ClaimCall.pay`). -/
def missed (m : Rec.Market) (gain : Nat) : Nat := gain - gain * m.resolvedNum.toNat / m.resolvedDen.toNat

/-- **2. All winners together.** When a market is resolved (Op 16), take what all its booked gains together miss, and
    the cross-margin buffer that is still lent, which is written off. That is at most `X`, and for rounding at most one
    millionth of a dollar more for each gain. `ps` names every portfolio with a position. -/
def TheWinnersMissOnlyDebts : Prop := ∀ (dep : Deployment) (d : ResolveCall) (X : Nat), d.pid = dep.progId → d.ok →
  Unpaid dep d.mkt.before.dex d.mkt.key d.c X →
  let m := d.mkt.before
  ∃ ps : List Pubkey, ps.Nodup ∧ (∀ p ∈ ps, PortfolioOf d.c d.pid m.dex p) ∧
    (∀ p, PortfolioOf d.c d.pid m.dex p → positions d.c p ≠ [] → p ∈ ps) ∧
    let all := heldIn d.c ps d.mkt.key
    all (fun l => missed d.mkt.after l.posPnl.toNat) + m.crossMarginLent.toNat ≤
      X + all (fun l => if l.posPnl = 0 then 0 else 1)

/-- **3. Each winner.** A claim (Op 17) pays no more than the gain, and misses at most `X` of it, rounding included. So
    if nobody left a debt, every gain is paid in full, to the unit. -/
def EachWinnerMissesOnlyDebts : Prop := ∀ (dep : Deployment) (d : ClaimCall) (X : Nat), d.pid = dep.progId → d.ok →
  Unpaid dep d.mkt.before.dex d.mkt.key d.c X →
  d.pay ≤ d.leg.posPnl.toNat ∧ d.leg.posPnl.toNat ≤ d.pay + X

/-- **4. The ratio stays.** From Op 16 until the market is closed nothing changes it. So the ratio of sentence 2 is the
    one that every claim pays, whoever claims first. -/
def TheRatioStays : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_RESOLVED →
  (∃ between, HistoryPath (EntryStep dep) c between c') → MarketOf c' dep.progId dex k →
  (marketAt c' k).marketId = (marketAt c k).marketId →
  (marketAt c' k).status = STATUS_RESOLVED ∧ (marketAt c' k).resolvedNum = (marketAt c k).resolvedNum ∧
  (marketAt c' k).resolvedDen = (marketAt c k).resolvedDen

end Percolator.Core.Audit.Books
