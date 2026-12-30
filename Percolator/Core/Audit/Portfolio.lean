import Percolator.Core.Program
import Percolator.Core.Audit.Positions
import LeanSVM.Verify.PromiseSyntax
/-! Refresh (Op 10) and closing broke positions (Op 12): what they promise.

**A position is broke if its unpaid gain, its own locked money and my free money cannot pay its loss, after my free
money has paid what my positions in older markets still owed.** Everything below hangs on this.

Both calls settle a WHOLE portfolio. Only a trade settles too, and only the markets that it trades.
Anybody may call them for anybody, nobody signs.
If nothing is broke, only the refresh works. If something is broke, only Op 12 works, and it closes exactly that.
Accounts: dex, portfolio, then all markets of the portfolio in ascending market number, all but the dex writable.
Data: `[10]` or `[12]`.
Every sentence assumes a sane DEX (`Sane`). It stays sane, and its vault holds what it owes: `Headline` 0 and 0b. -/
namespace Percolator.Core.Audit.PortfolioText
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit.Positions
open Percolator.Core.Impl.PortfolioProgram

/-- What the price did since the position was last settled: a gain, or a loss (negative). Rounded down.
    A result that does not fit is cut: a loss to 18 trillion dollars, a gain so that neither the unpaid gain nor `owed`,
    all that the market owes, gets larger than that. What is above is dropped. So however large the numbers of one
    market are, they never keep a broke position in another market from being closed (15). -/
def resultOf (m : Rec.Market) (owed : Nat) (l : Rec.Leg) : Int := if l.side = SIDE_FLAT then 0 else
  let x := (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)
  max (-(most : Int)) (min x (most - max owed l.posPnl.toNat : Nat))

accounts Accounts := dex, portfolio
-- One attempted call: any chain, program id, signers and data. After the dex and the portfolio come the markets.
svm_call Call (op : UInt8) accounts Accounts entry Core.program opcode op
  records dex : Rec.Dex, portfolio : Rec.Portfolio passed markets : Rec.Market

namespace Call
variable {op : UInt8} (r : Call op)
def isRefresh (_ : Call op) : Prop := op = IxOp.refreshLeg
def isClose (_ : Call op) : Prop := op = IxOp.liquidate
def h : Rec.Portfolio := r.portfolio.before
def h' : Rec.Portfolio := r.portfolio.after
def mine : List Rec.Leg := positions r.c r.portfolio.key
def mine' : List Rec.Leg := positions r.after r.portfolio.key
/-- The market of a position, before the call. -/
def m (l : Rec.Leg) : Rec.Market := marketAt r.c l.market

/-! What my positions owe and are owed, from the state before the call. -/

def result (l : Rec.Leg) : Int := resultOf (r.m l) (r.m l).totalPosPnl.toNat l
/-- My unpaid gain with the result booked. -/
def gain (l : Rec.Leg) : Nat := (l.posPnl.toNat + r.result l).toNat
/-- The loss that the unpaid gain does not cover. -/
def loss (l : Rec.Leg) : Nat := (-(l.posPnl.toNat + r.result l)).toNat
/-- Of the position's own locked money: what the loss leaves, and what stays locked for the new margin. -/
def left (l : Rec.Leg) : Nat := l.lockedMm.toNat - r.loss l
def kept (l : Rec.Leg) : Nat := min (r.left l) (mm l (r.m l))
/-- What the position needs from my free money. -/
def debt (l : Rec.Leg) : Nat := r.loss l - l.lockedMm.toNat
/-- The gain that is paid now (`Positions.payable`), with my result booked in what the market owes. -/
def paid (l : Rec.Leg) : Nat := let m := r.m l
  payable m (m.totalPosPnl.toNat - l.posPnl.toNat + r.gain l) (r.gain l)
def sum (f : Rec.Leg → Nat) (ls : List Rec.Leg) : Nat := (ls.map f).sum
/-- All my free money: what was free, what no position needs any more, and the gains paid now. -/
def free : Nat := r.h.capital.toNat + sum (fun l => r.left l - r.kept l + r.paid l) r.mine
/-- My positions in older markets: those with a smaller number. -/
def older (l : Rec.Leg) : List Rec.Leg := r.mine.filter (·.marketId < l.marketId)
/-- The part of a loss that cannot be paid. Free money goes to the debts in ascending market number. -/
def missing (l : Rec.Leg) : Nat := r.debt l - (r.free - sum r.debt (r.older l))
/-- **Broke**: see the top of this file. -/
def Broke (l : Rec.Leg) : Prop := 0 < r.missing l
/-- Free money that is left when all debts are paid, and what the locks lack then. -/
def spare : Nat := r.free - sum r.debt r.mine
def lacks (l : Rec.Leg) : Nat := mm l (r.m l) - r.kept l

/-- A flat position whose gain is paid now. Nothing is left of it. -/
def Done (l : Rec.Leg) : Prop := l.side = SIDE_FLAT ∧ r.gain l = r.paid l

/-- A call that succeeded, in a sane DEX. -/
def Happened : Prop := r.ok ∧ Sane r.c r.pid r.dex.key
end Call
open Call (sum)

/-- Every address holds the same in both chains. No account is the same as an empty one. -/
def SameAccounts (c c' : Chain) : Prop := ∀ k, c.acctOrEmpty k = c'.acctOrEmpty k

/-! ### Both calls: what may a stranger do to me? -/

/-- 0. Which calls there are. The refresh is the single byte 10, closing broke positions the single byte 12. -/
def OnlyTheseCalls : Prop := ∀ {op : UInt8} (r : Call op), r.ok →
  (r.isRefresh → r.ix = ⟨#[IxOp.refreshLeg]⟩) ∧
  (r.isClose → r.ix = ⟨#[IxOp.liquidate]⟩)

/-- 1. Only the state decides, not who calls or how. Two successful calls of the same kind on the same portfolio in the
    same state have the same result.
    WARNING: a stranger can still choose the MOMENT. If you are already short, an extra refresh between two price moves
    can decide whether you are liquidated, either way. A loss paid during a dip comes back after the recovery only as an
    unpaid gain. And what others do first counts: a gain is paid only as far as losers have paid in, no longer once the
    market winds down, and a payout from a resolved market may save another position. -/
def OnlyTheStateDecides : Prop := ∀ {op : UInt8} (r s : Call op), r.isRefresh ∨ r.isClose → r.Happened → s.Happened →
  s.pid = r.pid → s.portfolio.key = r.portfolio.key → s.ix = r.ix → s.c = r.c → SameAccounts s.after r.after

/-- 1a. What **up to date** means: the refresh would change nothing. So one refresh is enough, and a second one right
    after it does nothing.
    WARNING: a refresh of somebody ELSE can end it, because a loser who pays may let a market pay my gain. Within one
    transaction only that transaction's own calls count, no stranger can come between them. To have two portfolios up to
    date at once, refresh A, B, and A again. If the first one is refused, start with B. -/
def UpToDateMeansNothingToDo : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh → r.Happened →
  (UpToDate r.c r.portfolio.key ↔ SameAccounts r.after r.c)

/-- 2. It is about the whole portfolio: exactly the markets of my positions, each once, in ascending number, all of
    this dex. An old price or a market that winds down does not stop the
    refresh: it settles at the last value that the market has. In a resolved market I can only hold a claim, never a
    loss; the claim stays as it is until I collect it. -/
def WholePortfolio : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  DexOf r.c r.pid r.dex.key ∧ PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
  (r.markets.map (·.key)).Perm (r.mine.map (·.market)) ∧
  (r.markets.map fun k => (marketAt r.c k.key).marketId.toNat).Pairwise (· < ·) ∧
  (∀ k ∈ r.markets, (r.c.acctOrEmpty k.key).owner = r.pid ∧ (marketAt r.c k.key).dex = r.dex.key)

/-- 2a. Afterwards everything is up to date. -/
def UpToDateAfterwards : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  UpToDate r.after r.portfolio.key

/-- 3. My money changes by exactly what the prices did already, plus the losses that I could not pay. Rounding is
    against me, by less than 0.000001 for each position. -/
def BooksOnlyTheResults : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  let worth (h : Rec.Portfolio) (ls : List Rec.Leg) : Int :=
    h.capital.toNat + h.totalLockedMm.toNat + sum (·.posPnl.toNat) ls
  worth r.h' r.mine' = worth r.h r.mine + (r.mine.map r.result).sum + sum r.missing r.mine

/-- 4. Money locked for one position never pays for another. After its own loss each position keeps its lock, except
    what its margin no longer needs. If free money is left when all debts are paid, it fills the locks up to the
    maintenance margin, older markets first. The rest is free. -/
def LocksAreSeparate : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  (∀ l' ∈ r.mine', ∃ l ∈ r.mine, l.marketId = l'.marketId ∧
    l'.lockedMm.toNat = r.kept l + min (r.lacks l) (r.spare - sum r.lacks (r.older l))) ∧
  r.h'.capital.toNat = r.spare - sum r.lacks r.mine

/-- 5. A gain is paid at once and in full if the market is active and can pay everything that it owes. If it is active
    and cannot, I am paid what its pool holds beyond what it owes everybody else, and the rest stays booked for me
    (`paid`). Insurance is lent only to pay in full.
    WARNING: so who is refreshed first can be paid where a later winner is not. Anybody may refresh any winner.
    `Headline`, "WHAT IS LEFT", says who can get less. -/
def GainsPaidOrKept : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  ∀ l' ∈ r.mine', ∃ l ∈ r.mine, l.marketId = l'.marketId ∧ l'.posPnl.toNat = r.gain l - r.paid l

/-- 6. The rest of my portfolio stays: owner, dex and matcher. It is still a portfolio of this DEX, and the markets are
    still its markets. -/
def HeaderStays : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  OnlySums r.h r.h' ∧ PortfolioOf r.after r.pid r.dex.key r.portfolio.key ∧
  ∀ m ∈ r.markets, MarketOf r.after r.pid r.dex.key m.key

/-- 7. No other account changes, not even the dex: no tokens move, and nobody is paid for the call. The accounts
    of the call keep their owner, size and SOL. A refused call changes nothing. -/
def OnlyTheseAccounts : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.ok →
  r.OnlyChanges (r.portfolio.key :: r.markets.map (·.key)) ∧ r.portfolio.OnlyDataChanges ∧
  ∀ m ∈ r.markets, m.OnlyDataChanges

/-- 8. In each market, exactly this happens, in this order. (a) What I pay for my loss, and what the buffer pays for the
    part that I could not pay, first gives back lent insurance. The rest goes to the pool. (b) If my gain is paid, the
    pool pays it. Insurance is lent only for what the pool lacks. Nothing else moves. -/
def MarketMoney : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened → ∀ l ∈ r.mine,
  let m := r.m l; let m' := marketAt r.after l.market; let fromBuffer := min (r.missing l) m.buffer.toNat
  let paidIn := r.loss l - r.missing l + fromBuffer
  let givenBack := min paidIn m.insFronted.toNat
  let pool := m.realizedPool.toNat + (paidIn - givenBack)
  let lent := r.paid l - pool
  m'.realizedPool.toNat = pool - r.paid l ∧
  m'.insurance.toNat + lent = m.insurance.toNat + givenBack ∧
  m'.insFronted.toNat + givenBack = m.insFronted.toNat + lent ∧
  m'.buffer.toNat + fromBuffer = m.buffer.toNat ∧
  m'.totalPosPnl.toNat + l.posPnl.toNat = m.totalPosPnl.toNat + (r.gain l - r.paid l)

/-- 9. A position that is not broke stays, in both calls: its market, its side and its units. Only its money, its
    margins and its settled index change. In its market only money moves, so prices, rules, contracts and status stay.
    Only a flat position whose gain is paid now disappears. No position is new. -/
def PositionsStay : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  (∀ l ∈ r.mine, ¬ r.Broke l → OnlyMoneyMoved (r.m l) (marketAt r.after l.market) ∧
    (¬ r.Done l → ∃ l' ∈ r.mine', l' = { l with entryK := l'.entryK, posPnl := l'.posPnl, lockedMm := l'.lockedMm,
                                                cachedMm := l'.cachedMm, cachedIm := l'.cachedIm })) ∧
  ∀ l' ∈ r.mine', ∃ l ∈ r.mine, l.marketId = l'.marketId ∧ ¬ r.Broke l ∧ ¬ r.Done l

/-! ### Refresh -/

/-- 10. If one position is broke, the refresh is refused. Nothing changes then, for the other positions too. -/
def BrokeIsRefused : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh → r.Happened → ∀ l ∈ r.mine, ¬ r.Broke l

/-! ### Closing broke positions (Op 12) -/

/-- 11. Op 12 closes exactly the broke positions, all of them in one call. It is refused if none is broke. Of a closed
    position nothing is left, and I have no free money left either.
    So a position becomes bad debt only if its unpaid gain, its own locked money and my free money cannot pay its loss,
    after my free money has paid what my positions in older markets still owed.
    WARNING: because older markets come first, whoever holds positions in an old and a new market can leave
    the bad debt in the new one.
    WARNING: a hedge can lose one side while my worth is positive, if the gain is not paid yet. Anybody may refresh the
    losers of the winning market first, or I keep free money for the loss. A takeover can take the losing side even
    earlier: a position below three fifths of its margin does not count gains elsewhere. -/
def ClosesExactlyTheBroke : Prop := ∀ {op : UInt8} (r : Call op), r.isClose → r.Happened →
  (∃ l ∈ r.mine, r.Broke l) ∧ r.h'.capital.toNat = 0 ∧
  ∀ l ∈ r.mine, r.Broke l → (∀ l' ∈ r.mine', l'.marketId ≠ l.marketId) ∧ r.gain l = 0 ∧ r.left l = 0

/-- 12. However large the losses of closed positions are, a healthy position keeps its lock, less its own loss and what
    its margin no longer needs. (Sentence 9: its units and its market stay too.) -/
def HealthyKeepsItsLock : Prop := ∀ {op : UInt8} (r : Call op), r.isClose → r.Happened →
  ∀ l ∈ r.mine, ¬ r.Broke l → ¬ r.Done l →
  ∃ l' ∈ r.mine', l'.marketId = l.marketId ∧
    l'.lockedMm.toNat = min (l.lockedMm.toNat - r.loss l) (mm l (r.m l))

/-- 13. What the others in the market of a closed position notice. The buffer pays first (sentence 8). The rest is
    missing when the market pays its winners. **The market winds down only if the buffer is empty afterwards.** Then
    only my side's contracts fall. Otherwise an active market stays active: the other side keeps its units, and the
    contracts of both sides fall by as many as were closed. If a side is cut too far, to less than a contract for a
    thousand units, both sides have no contract afterwards. A side that had no contract before cannot be cut further.
    Prices and the market's rules stay.
    WARNING: if a side is cut too far and the market stays active, the others in the market are out too, on both sides,
    at the last price and without a fee. It is so whenever the closed position held every contract, and sooner on a
    side that was cut before, because it has more units for a contract. Their units are worth nothing, and the market
    takes no new position until every one of them is cleared (`ClearPosition`, anybody may; `Exit.MarketOpensAgain`). -/
def OthersInTheMarket : Prop := ∀ {op : UInt8} (r : Call op), r.isClose → r.Happened → ∀ l ∈ r.mine, r.Broke l →
  let m := r.m l; let m' := marketAt r.after l.market; let long := l.side = SIDE_LONG
  let own := if long then m'.rawBasisLong else m'.rawBasisShort
  let other := if long then m'.rawBasisShort else m'.rawBasisLong
  let left := m.oiLong.toNat - contracts l m
  OnlyMoneyAndSides m m' ∧ m'.activeLegs.toNat + 1 = m.activeLegs.toNat ∧
  (m'.status = m.status ∨ m'.status = STATUS_WINDDOWN) ∧
  (m'.status = STATUS_WINDDOWN ↔ m.status = STATUS_WINDDOWN ∨ m'.buffer = 0) ∧
  m'.rawBasisLong.toNat = m.rawBasisLong.toNat - (if long then l.rawBasis.toNat else 0) ∧
  m'.rawBasisShort.toNat = m.rawBasisShort.toNat - (if long then 0 else l.rawBasis.toNat) ∧
  (m'.status = STATUS_ACTIVE → m'.oiShort = m'.oiLong ∧
    m'.oiLong.toNat = if m.oiLong ≠ 0 ∧ CutTooFar left own.toNat other.toNat then 0 else left) ∧
  (m'.status = STATUS_WINDDOWN →
    m'.oiLong.toNat = m.oiLong.toNat - (if long then contracts l m else 0) ∧
    m'.oiShort.toNat = m.oiShort.toNat - (if long then 0 else contracts l m))

/-- 14. A position is closed only at a young price, or in a market that winds down. This never blocks: the market's own
    `maxStaleness` decides both, so a price is either young, or old enough that anybody may start the wind-down at once
    and then call Op 12. The prices of my other markets may be old.
    A market that never had a price has no young one. Nobody can have opened a position there.
    WARNING: young means what the market's creator chose: at most `MAX_STALENESS`, about a week. A position can be
    closed at a last price of that age, even if the real price has recovered. In a market that already winds down, the
    last price has no age limit at all. -/
def ClosedAtAYoungPrice : Prop := ∀ {op : UInt8} (r : Call op), r.isClose → r.Happened → ∀ l ∈ r.mine, r.Broke l →
  (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l))

/-! ### Both calls work -/

/-- 15. For every portfolio one of the two calls works, for anybody and without a signature: the refresh if nothing is
    broke, Op 12 if something is and every broke position meets sentence 14. Old prices, markets that wind down, claims
    in resolved markets and several broke positions do not block. Both calls need all my markets writable in one
    transaction.
    What it needs from the accounts is all listed here. `Sane` and `VaultCovers` are meant to be true of everything the
    program made. The vault may hold any number of tokens but the very largest, 2^64 - 1. -/
def OneOfThemWorks : Prop := ∀ {op : UInt8} (r : Call op) (vault : Pubkey), Sane r.c r.pid r.dex.key →
  VaultCovers r.c r.pid r.dex.key vault → tokens r.c vault < most →
  DexOf r.c r.pid r.dex.key →
  PortfolioOf r.c r.pid r.dex.key r.portfolio.key → (r.markets.map (·.key)).Perm (r.mine.map (·.market)) →
  (r.markets.map fun k => (marketAt r.c k.key).marketId.toNat).Pairwise (· < ·) →
  r.portfolio.writable → (∀ m ∈ r.markets, m.writable) →
  (r.ix = ⟨#[IxOp.refreshLeg]⟩ → (∀ l ∈ r.mine, ¬ r.Broke l) → r.ok) ∧
  (r.ix = ⟨#[IxOp.liquidate]⟩ → (∃ l ∈ r.mine, r.Broke l) → (∀ l ∈ r.mine, r.Broke l →
    (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l))) → r.ok)

/-- 16. Examples that must exist, so that no sentence above is empty. -/
def Examples : Prop :=
  let refresh (what : Call IxOp.refreshLeg → Prop) := ∃ r : Call IxOp.refreshLeg, r.Happened ∧ r.sg = [] ∧ what r
  let close (what : Call IxOp.liquidate → Prop) := ∃ r : Call IxOp.liquidate,
    r.isClose ∧ r.Happened ∧ r.sg = [] ∧ what r
  -- eight positions; a gain that is paid; a gain that must wait
  refresh (fun r => r.mine.length = 8) ∧ refresh (fun r => ∃ l ∈ r.mine, 0 < r.paid l) ∧
  refresh (fun r => ∃ l ∈ r.mine, r.paid l < r.gain l) ∧
  -- a gain paid in part, by a market that cannot pay all it owes: the money does not cover the margins that the
  -- locks lack, with the unpaid rest of the gain it does
  refresh (fun r => ∃ l ∈ r.mine, 0 < r.paid l ∧ r.paid l < r.gain l ∧
    r.spare < sum r.lacks r.mine ∧ sum r.lacks r.mine ≤ r.spare + (r.gain l - r.paid l)) ∧
  -- a gain in a newer market pays the loss in an older one, which my free money alone could not
  refresh (fun r => ∃ a ∈ r.mine, ∃ b ∈ r.mine, a.marketId < b.marketId ∧ r.h.capital.toNat < r.debt a ∧
    0 < r.paid b) ∧
  -- a loss in one market while another one has an old price
  refresh (fun r => (∃ l ∈ r.mine, 0 < r.loss l) ∧ ∃ l ∈ r.mine, l.side ≠ SIDE_FLAT ∧ ¬ Young r.c (r.m l)) ∧
  -- a claim in a resolved market next to a loss in another one
  refresh (fun r => (∃ l ∈ r.mine, (r.m l).status = STATUS_RESOLVED ∧ 0 < l.posPnl) ∧ ∃ l ∈ r.mine, 0 < r.loss l) ∧
  -- one broke position next to a healthy one with a lock; two broke; one in a market that winds down
  close (fun r => (∃ l ∈ r.mine, r.Broke l) ∧ ∃ l ∈ r.mine, ¬ r.Broke l ∧ 0 < r.kept l) ∧
  close (fun r => ∃ a ∈ r.mine, ∃ b ∈ r.mine, a.marketId ≠ b.marketId ∧ r.Broke a ∧ r.Broke b) ∧
  close (fun r => ∃ l ∈ r.mine, r.Broke l ∧ (r.m l).status = STATUS_WINDDOWN) ∧
  -- the older market is paid, the newer one gets the bad debt
  close (fun r => ∃ a ∈ r.mine, ∃ b ∈ r.mine, a.marketId < b.marketId ∧ 0 < r.debt a ∧ ¬ r.Broke a ∧ r.Broke b)

end Percolator.Core.Audit.PortfolioText
