import Percolator.Core.Audit.Exit
import Percolator.Core.Audit.Never

/-!
# What strangers can cost me between two prices

`Takeover` says that two pieces cost no more fee than one, and `Portfolio` that a refresh books only what the price did.
This page is about all of it together: any number of calls, by anybody, in any order. Refreshes of me and of others,
takeovers of me piece by piece, closings, clearings, a wind-down, and whatever else strangers do among themselves.

I sign nothing, and my matcher is not called. The prices of my markets stand still: what a price update does is for
`Cranks` and `Funding`. Then all of it together costs me at most ONE liquidation fee on the units that I no longer
have. Who comes how often, and in how many pieces, does not matter. No rounding is on top.

Example: I am long $10,000 in a market with a liquidation fee of 0.5%, and somebody takes over a quarter of it, in ten
pieces, with a refresh before each. My worth falls by at most $12.50.

WARNING: this is about my money. It does not say that I keep my position (`Headline` 1a and 1b do), and on a side that
gets cut my units stand for fewer contracts.
WARNING: funding that is owed but not charged yet is not in my worth. When a market winds down it is dropped, for me
and against me.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Strangers
open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- What `p` is worth: paid money, unpaid gains, and what the price did to each position since it was last settled,
before anything is cut to 64 bits (`Exit.rawResult`). -/
def worth (c : Chain) (p : Pubkey) : Int :=
  money c p + ((positions c p).map fun l => (l.posPnl.toNat : Int) + Exit.rawResult (marketAt c l.market) l).sum

/-- The liquidation fee on all units of `p` at the mark, in parts of 10^10 of the smallest unit, so that nothing is
rounded: a million units are a coin, and the fee is in basis points. -/
def feeOnAll (c : Chain) (p : Pubkey) : Nat := ((positions c p).map fun l =>
  l.rawBasis.toNat * (marketAt c l.market).markPrice.toNat * (marketAt c l.market).liqFeeBps.toNat).sum

/-- One step without me, while the prices of my markets stand still. No market of mine is resolved: there an unpaid gain
is paid at the market's ratio. And none is so large that a gain of mine is cut (`Exit.NoGainCut`, 18 trillion dollars).
A loss that is cut is my luck, so nothing is asked of it. -/
def StepWithout (dep : Deployment) (p : Pubkey) (a : Chain) (e : TxEntry) (b : Chain) : Prop :=
  EntryStep dep a e b ∧ ¬ Never.Consented a p e ∧ ∀ l ∈ positions a p,
    ¬ UpdatesPrice l.market e ∧ (marketAt a l.market).status ≠ STATUS_RESOLVED ∧ Exit.NoGainCut a l.market [p]

/-- **1. All strangers together cost me at most one liquidation fee**, on the units that I no longer have at the end. -/
def AtMostOneFee : Prop :=
  ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) (es : List TxEntry),
  Reached Percolator.Core.program dep c → PortfolioOf c dep.progId dex p →
  HistoryPath (StepWithout dep p) c es c' →
  (worth c p - worth c' p) * 10 ^ 10 ≤ (feeOnAll c p : Int) - feeOnAll c' p

/-- **2. While I have all my units, strangers cost me nothing**, not one smallest unit, however often
they refresh me. -/
def AllUnitsNoCost : Prop :=
  ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) (es : List TxEntry),
  Reached Percolator.Core.program dep c → PortfolioOf c dep.progId dex p →
  HistoryPath (StepWithout dep p) c es c' →
  (∀ l ∈ positions c p, l.side ≠ SIDE_FLAT →
    ∃ l' ∈ positions c' p, l'.marketId = l.marketId ∧ l'.rawBasis = l.rawBasis) →
  worth c p ≤ worth c' p

end Percolator.Core.Audit.Strangers
