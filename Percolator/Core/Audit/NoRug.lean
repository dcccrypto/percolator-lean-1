import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.TradeWords
import Percolator.Core.Audit.WithdrawCollateral

/-! # No rug

While a position is open, nobody can withdraw the money it needs. What that does not cover is at the top of `Headline`.
A position whose lock has become thin can be closed by anybody, and what is left of the lock goes to the buffer
(`CloseThin`): after such a loss this is not a withdrawal of money the position needs, but it takes it from the
owner.

When you open a position, you have the full initial margin for it, in paid money plus gains that your market can pay now
(`MoreNeedsAll`, `Audit/Trade.lean`; `Headline` 1c). Afterwards four things hold, over any number of calls.

**1. Your lock.** While your position keeps its side and is never made smaller, its lock stays, less the losses booked
on it. It also goes down to what the margin of the position needs, if that falls: then the rest is your free money, not
gone. (`LockStays`. A position that is made smaller: sentence 4c, for each call.)

**2. Your initial margin.** After a withdrawal your paid money covers the initial margins of your positions
(`Withdraw.LeavesTheInitialMargin`).

**3. The money behind your gain.** What the market has for your gain, it still has later, or it has paid it to you, or
your own loss has taken the gain. The same for several traders together: one amount of money never stands behind two
gains. (`GainsStayBacked`, until the market is resolved.) What "paid" and "lost" count is read from the positions; that
a gain goes nowhere else says each operation's page: `PortfolioText.GainsPaidOrKept` and
`ClosesExactlyWhatGoes` (Ops 10, 12), `BothGainsOrNone` (trades), a takeover and a clearing leave every
unpaid gain (Ops 15, 13).

**4. The buffer.** What your market's buffer holds, up to what the open positions ask of it (`bufferAsks`, on the page
`Audit/Positions.lean`), falls only when a broke position is closed (by how much: `Headline` 4a), or as the positions
become smaller or cheaper. (`BufferStays`, until the market is resolved.) NOT PROMISED: that the buffer is large
enough, or that it keeps up when positions open or the price rises. A market with the share 0 asks nothing.

**4. The buffer.** What your market's buffer holds, up to what the open positions ask of it (`bufferAsks`, on the page
`Audit/Positions.lean`), falls only when a broke position is closed (by how much: `Headline` 4a), or as the positions
become smaller or cheaper. (`BufferStays`, until the market is resolved.) NOT PROMISED: that the buffer is large
enough, or that it keeps up when positions open or the price rises. A market with the share 0 asks nothing.

NOT PROMISED: that you never fall below the initial margin later, by a price move or by your own losses. NOT PROMISED:
that the share of your gain that counts as margin stays. When the market comes to owe others more, your share of the
same money is smaller. A market that is resolved pays no insurance to winners.
At the largest number (18 trillion dollars) a gain that no longer fits is dropped; `paid` can then count it. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.NoRugText
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A history, one instruction or one passage of time at a time. Every instruction `keep`s what is asked, and `f` is
added up over them. -/
inductive Tallied (dep : Deployment) (keep : Chain → Chain → Prop) (f : Chain → Chain → Nat) :
    Chain → Nat → Chain → Prop where
  | done (c : Chain) : Tallied dep keep f c 0 c
  | entry {a b c : Chain} {e : TxEntry} {n : Nat} (step : EntryStep dep a e b) (kept : keep a b)
      (rest : Tallied dep keep f b n c) : Tallied dep keep f a (f a b + n) c
  | between {a b c : Chain} {n : Nat} (time : HistoryPath (EntryStep dep) a [] b)
      (rest : Tallied dep keep f b n c) : Tallied dep keep f a n c

/-- What the position `l` of `p` holds in the instruction from `a` to `b` before anything is paid: its unpaid gain, with
the price booked if the instruction settled it (its settled index is then another one, or it is gone). Negative: a loss
that the unpaid gain does not cover. -/
def bookedBy (a b : Chain) (p : Pubkey) (l : Rec.Leg) : Int :=
  if ∃ l' ∈ positions b p, l'.market = l.market ∧ l'.entryK = l.entryK then l.posPnl.toNat else booked a l

/-- The unpaid gain of `p` in the market `k`. -/
def unpaidIn (c : Chain) (k p : Pubkey) : Nat := ((TradeText.legsIn c p k).map (·.posPnl.toNat)).sum
def bookedIn (a b : Chain) (k p : Pubkey) : Nat := ((TradeText.legsIn a p k).map fun l => (bookedBy a b p l).toNat).sum
/-- What the instruction paid `p` of the gain in the market `k`. -/
def paid (a b : Chain) (k p : Pubkey) : Nat := bookedIn a b k p - unpaidIn b k p
/-- What a loss took from the unpaid gain of `p` in the market `k`. -/
def lost (a b : Chain) (k p : Pubkey) : Nat := unpaidIn a k p - bookedIn a b k p
/-- The money that the market `k` has for the gains of these traders. -/
def backed (c : Chain) (k : Pubkey) (ps : List Pubkey) : Nat :=
  min (funds (marketAt c k)) (ps.map (unpaidIn c k)).sum

/-- The same market is still there and not resolved, and the portfolios are still open. -/
def StillLive (pid dex k : Pubkey) (ps : List Pubkey) (a b : Chain) : Prop :=
  MarketOf b pid dex k ∧ (marketAt b k).marketId = (marketAt a k).marketId ∧
  (marketAt b k).status ≠ STATUS_RESOLVED ∧ ∀ p ∈ ps, PortfolioOf b pid dex p

/-- **No rug, 3.** Over any history in which the market is not resolved: the money behind the gains of these traders
falls by no more than what they were paid and what their losses took from those gains. -/
def GainsStayBacked : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (ps : List Pubkey) (c c' : Chain) (gone : Nat),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k → (marketAt c k).status ≠ STATUS_RESOLVED →
  ps.Nodup → (∀ p ∈ ps, PortfolioOf c dep.progId dex p) →
  Tallied dep (StillLive dep.progId dex k ps) (fun a b => (ps.map fun p => paid a b k p + lost a b k p).sum)
    c gone c' →
  backed c k ps ≤ backed c' k ps + gone

/-- The lock of `p` in the market `k`, and the loss that an instruction booked against it. -/
def lockIn (c : Chain) (k p : Pubkey) : Nat := ((TradeText.legsIn c p k).map (·.lockedMm.toNat)).sum
def lockLoss (a b : Chain) (k p : Pubkey) : Nat :=
  ((TradeText.legsIn a p k).map fun l => (-(bookedBy a b p l)).toNat).sum

/-- The position of `p` in the market `k` keeps its side and does not get smaller, and its margin is at least
`floor`. -/
def NotSmaller (pid dex k p : Pubkey) (floor : Nat) (a b : Chain) : Prop :=
  MarketOf b pid dex k ∧ (marketAt b k).marketId = (marketAt a k).marketId ∧ PortfolioOf b pid dex p ∧
  ∀ l ∈ sided a p, l.market = k →
    ∃ l' ∈ sided b p, l'.market = k ∧ l'.side = l.side ∧ l.rawBasis ≤ l'.rawBasis ∧ floor ≤ l'.cachedMm.toNat

/-- **No rug, 1.** `floor`: the lowest margin that the position has on the way. -/
def LockStays : Prop := ∀ (dep : Deployment) (dex k p : Pubkey) (floor : Nat) (c c' : Chain) (gone : Nat),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k → PortfolioOf c dep.progId dex p →
  (∃ l ∈ sided c p, l.market = k ∧ floor ≤ l.cachedMm.toNat) →
  Tallied dep (NotSmaller dep.progId dex k p floor) (fun a b => lockLoss a b k p) c gone c' →
  min (lockIn c k p) floor ≤ lockIn c' k p + gone

/-- The same market is still there and not resolved, and its positions ask at least `floor` of the buffer. -/
def AsksAtLeast (pid dex k : Pubkey) (floor : Nat) (a b : Chain) : Prop :=
  MarketOf b pid dex k ∧ (marketAt b k).marketId = (marketAt a k).marketId ∧
  (marketAt b k).status ≠ STATUS_RESOLVED ∧ floor ≤ bufferAsks (marketAt b k)

/-- What left the buffer in an instruction that closed positions. -/
def paidForBroke (k : Pubkey) (a b : Chain) : Nat :=
  let (before, after) := (marketAt a k, marketAt b k)
  if after.activeLegs < before.activeLegs then before.buffer.toNat - after.buffer.toNat else 0

/-- **No rug, 4.** `floor`: the least that the positions ask on the way. -/
def BufferStays : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (floor : Nat) (c c' : Chain) (gone : Nat),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k → (marketAt c k).status ≠ STATUS_RESOLVED →
  floor ≤ bufferAsks (marketAt c k) →
  Tallied dep (AsksAtLeast dep.progId dex k floor) (paidForBroke k) c gone c' →
  min (marketAt c k).buffer.toNat floor ≤ (marketAt c' k).buffer.toNat + gone

/-- **NO RUG.** -/
def NoRug : Prop :=
  LockStays ∧ Percolator.Core.Audit.Withdraw.LeavesTheInitialMargin ∧ GainsStayBacked ∧ BufferStays

end Percolator.Core.Audit.NoRugText
