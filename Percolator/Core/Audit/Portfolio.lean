import Percolator.Core.Program
import Percolator.Core.Audit.Positions
import LeanSVM.Verify.PromiseSyntax
/-! Refresh (Op 10) and closing broke and spent positions (Op 12): what they promise.

**A position is broke if its unpaid gain, its own locked money and my free money cannot pay its loss, after my free
money has paid what my positions in older markets still owed.** Everything below hangs on this.

**A position is spent if my free money is used up, it has no unpaid gain, and its lock pays neither for the next price
step nor for a takeover (`leastOwn`).** The next update of the price could then cost others, and nobody is paid in full
to take it over.

Both calls settle a WHOLE portfolio. Only a trade settles too, and only the markets that it trades.
Anybody may call them for anybody, nobody signs.
If something is broke, only Op 12 works, and it closes that and everything spent. If nothing is broke, the refresh
works. Op 12 works too then if my free money is used up to the last unit, and closes what is spent, if anything is.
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

/-- With this lock a position stays after Op 12: what one update of the price can take from it at most, price move and
    funding together, or the whole fee of a takeover, if that is less. No more than three fifths of its margin
    (`Headline` 1b), and never nothing. (A new market asks for a margin of more than five steps, so there three fifths
    are always more than one step.) -/
def leastOwn (l : Rec.Leg) (m : Rec.Market) : Nat := let value := contracts l m * m.markPrice.toNat / 10 ^ 6
  max 1 (min (min (value * m.maxMoveBps.toNat / 10 ^ 4) (value * m.liqFeeBps.toNat / 10 ^ 4)) (mm l m * 3 / 5))
/-- Closing this position cuts a side of its market too far: hardly any contracts are left for its units. -/
def CutsTooFar (l : Rec.Leg) (m : Rec.Market) : Prop := sideContracts l m ≠ 0 ∧
  CutTooFar ((sideContracts l m).toNat - contracts l m) ((sideUnits l m).toNat - l.rawBasis.toNat)
    (if l.side = SIDE_LONG then m.rawBasisShort else m.rawBasisLong).toNat
instance (l : Rec.Leg) (m : Rec.Market) : Decidable (CutsTooFar l m) := by unfold CutsTooFar CutTooFar; infer_instance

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

/-- **Spent**: the lock pays neither for the next price step nor for a takeover. Op 12 is refused while I have free
    money (11). In a market that winds down no price moves any more, so nothing is spent there. A position is not spent
    while its price is old, while it has a gain that is not paid yet, or if closing it would end the market. -/
def Spent (l : Rec.Leg) : Prop := (r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l) ∧ 0 < mm l (r.m l) ∧
  r.kept l < leastOwn l (r.m l) ∧ r.gain l = r.paid l ∧ ¬ CutsTooFar l (r.m l)
instance (l : Rec.Leg) : Decidable (r.Spent l) := by unfold Spent Young; infer_instance
instance : Decidable r.isClose := by unfold isClose; infer_instance
/-- What the call closes. The refresh closes nothing: it is refused if something is broke (10). -/
def Closes (l : Rec.Leg) : Prop := r.Broke l ∨ (r.isClose ∧ r.Spent l)
/-- What is left in the lock of a spent position when Op 12 closes it. It goes into the buffer of its market, and is
    no more than a takeover would have cost. A broke position had nothing left (11). -/
def toBuffer (l : Rec.Leg) : Nat := if r.isClose ∧ r.Spent l then r.kept l else 0

/-- A flat position whose gain is paid now. Nothing is left of it. -/
def Done (l : Rec.Leg) : Prop := l.side = SIDE_FLAT ∧ r.gain l = r.paid l

/-- A call that succeeded, in a sane DEX. -/
def Happened : Prop := r.ok ∧ Sane r.c r.pid r.dex.key
end Call
open Call (sum)

/-- Every address holds the same in both chains. No account is the same as an empty one. -/
def SameAccounts (c c' : Chain) : Prop := ∀ k, c.acctOrEmpty k = c'.acctOrEmpty k

/-! ### Both calls: what may a stranger do to me? -/

/-- 0. Which calls there are. The refresh is the single byte 10, closing the single byte 12. -/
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

/-- 3. My money changes by exactly what the prices did already, plus the losses that I could not pay, less what was left
    in the locks of my spent positions. Rounding is against me, by less than 0.000001 for each position. -/
def BooksOnlyTheResults : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  let worth (h : Rec.Portfolio) (ls : List Rec.Leg) : Int :=
    h.capital.toNat + h.totalLockedMm.toNat + sum (·.posPnl.toNat) ls
  worth r.h' r.mine' = worth r.h r.mine + (r.mine.map r.result).sum + sum r.missing r.mine -
    sum r.toBuffer r.mine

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
    pool pays it. Insurance is lent only for what the pool lacks. (c) If I am spent, the buffer gets what is left in my
    lock. Nothing else moves. -/
def MarketMoney : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened → ∀ l ∈ r.mine,
  let m := r.m l; let m' := marketAt r.after l.market; let fromBuffer := min (r.missing l) m.buffer.toNat
  let paidIn := r.loss l - r.missing l + fromBuffer
  let givenBack := min paidIn m.insFronted.toNat
  let pool := m.realizedPool.toNat + (paidIn - givenBack)
  let lent := r.paid l - pool
  m'.realizedPool.toNat = pool - r.paid l ∧
  m'.insurance.toNat + lent = m.insurance.toNat + givenBack ∧
  m'.insFronted.toNat + givenBack = m.insFronted.toNat + lent ∧
  m'.buffer.toNat + fromBuffer = m.buffer.toNat + r.toBuffer l ∧
  m'.totalPosPnl.toNat + l.posPnl.toNat = m.totalPosPnl.toNat + (r.gain l - r.paid l)

/-- 9. A position that is not closed stays, in both calls: its market, its side and its units. Only its money, its
    margins and its settled index change. In its market only money moves, so prices, rules, contracts and status stay.
    Only a flat position whose gain is paid now disappears. No position is new. -/
def PositionsStay : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  (∀ l ∈ r.mine, ¬ r.Closes l → OnlyMoneyMoved (r.m l) (marketAt r.after l.market) ∧
    (¬ r.Done l → ∃ l' ∈ r.mine', l' = { l with entryK := l'.entryK, posPnl := l'.posPnl, lockedMm := l'.lockedMm,
                                                cachedMm := l'.cachedMm, cachedIm := l'.cachedIm })) ∧
  ∀ l' ∈ r.mine', ∃ l ∈ r.mine, l.marketId = l'.marketId ∧ ¬ r.Closes l ∧ ¬ r.Done l

/-! ### Refresh -/

/-- 10. If one position is broke, the refresh is refused. Nothing changes then, for the other positions too. -/
def BrokeIsRefused : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh → r.Happened → ∀ l ∈ r.mine, ¬ r.Broke l

/-! ### Closing broke and spent positions (Op 12) -/

/-- 11. Op 12 closes the broke positions and the spent ones, all of them in one call, and no other (9). It is refused
    while I have free money left after my debts. Of a closed position nothing is left, and a broke one had nothing.
    So a position becomes bad debt only if its unpaid gain, its own locked money and my free money cannot pay its loss,
    after my free money has paid what my positions in older markets still owed.
    WARNING: because older markets come first, whoever holds positions in an old and a new market can leave
    the bad debt in the new one.
    WARNING: a hedge can lose one side while my worth is positive, if the gain is not paid yet, also when that side is
    only spent. Anybody may refresh the losers of the winning market first, or I keep free money for the loss. A takeover can take the losing side even
    earlier: a position below three fifths of its margin does not count gains elsewhere. -/
def ClosesBrokeAndSpent : Prop := ∀ {op : UInt8} (r : Call op), r.isClose → r.Happened →
  r.spare = 0 ∧ r.h'.capital.toNat = 0 ∧
  (∀ l ∈ r.mine, r.Broke l ∨ r.Spent l → ∀ l' ∈ r.mine', l'.marketId ≠ l.marketId) ∧
  ∀ l ∈ r.mine, r.Broke l → r.gain l = 0 ∧ r.left l = 0

/-- 11a. **Who stays after Op 12**, in an active market with a young price: a position whose lock pays for the next
    price step or for the whole fee of a takeover, but for rounding. There are two exceptions. It has an unpaid gain:
    refresh the losers of its market, then the position, and call again. Or closing it would end the market:
    if the other side was cut before, that can be true for a small position too.
    WARNING: it holds after the call. Anybody may call, but nobody is paid for it. As long as nobody closes a spent
    position or takes it over, the next update of the price can cost the buffer, or the others in the market, up to one
    step. After that the position is broke. The same goes for the first new price after an old one, for both exceptions,
    and for the part of a step that a lock with only the fee does not cover. With a small fee that is nearly all of it,
    until somebody comes for the fee. -/
def WhoStays : Prop := ∀ {op : UInt8} (r : Call op), r.isClose → r.Happened →
  ∀ l' ∈ r.mine', let m' := marketAt r.after l'.market
    m'.status = STATUS_ACTIVE → Young r.after m' → 0 < mm l' m' →
    leastOwn l' m' ≤ l'.lockedMm.toNat ∨ l'.posPnl ≠ 0 ∨ CutsTooFar l' m'

/-- 12. However large the losses of closed positions are, a position that stays keeps its lock, less its own loss and
    what its margin no longer needs. (Sentence 9: its units and its market stay too.) -/
def HealthyKeepsItsLock : Prop := ∀ {op : UInt8} (r : Call op), r.isClose → r.Happened →
  ∀ l ∈ r.mine, ¬ r.Closes l → ¬ r.Done l →
  ∃ l' ∈ r.mine', l'.marketId = l.marketId ∧
    l'.lockedMm.toNat = min (l.lockedMm.toNat - r.loss l) (mm l (r.m l))

/-- 13. What the others in the market of a closed position notice. The buffer pays first (sentence 8). The rest is
    missing when the market pays its winners. The other side keeps its units, but in an active market its contracts
    fall by as many as were closed. The market winds down only if I could not pay my loss and then the buffer is
    empty or a side is cut too far, and then only my side falls. A side that had no contract before cannot be cut
    further. Closing one of its positions can still cost the buffer, and only an empty buffer ends the market then.
    Prices and the market's rules stay.
    WARNING: a spent position is not broke yet. Closing it cuts the winners on the other side all the same, and whoever
    would take it over for the part of the fee that is left in its lock comes too late.
    WARNING: if the closed position held every contract of its side, the holders of the other side are out too. Their
    units are worth nothing, and the market takes no new position until every one of them is cleared (`ClearPosition`,
    anybody may). -/
def OthersInTheMarket : Prop := ∀ {op : UInt8} (r : Call op), r.isClose → r.Happened → ∀ l ∈ r.mine, r.Closes l →
  let m := r.m l; let m' := marketAt r.after l.market; let long := l.side = SIDE_LONG
  OnlyMoneyAndSides m m' ∧ m'.activeLegs.toNat + 1 = m.activeLegs.toNat ∧
  (m'.status = m.status ∨ m'.status = STATUS_WINDDOWN) ∧
  (m'.status = STATUS_WINDDOWN ↔ m.status = STATUS_WINDDOWN ∨ r.Broke l ∧ (m'.buffer = 0 ∨ CutsTooFar l m)) ∧
  m'.rawBasisLong.toNat = m.rawBasisLong.toNat - (if long then l.rawBasis.toNat else 0) ∧
  m'.rawBasisShort.toNat = m.rawBasisShort.toNat - (if long then 0 else l.rawBasis.toNat) ∧
  (long ∨ m'.status = STATUS_ACTIVE → m'.oiLong.toNat = m.oiLong.toNat - contracts l m) ∧
  (¬ long ∨ m'.status = STATUS_ACTIVE → m'.oiShort.toNat = m.oiShort.toNat - contracts l m) ∧
  (long → m'.status = STATUS_WINDDOWN → m'.oiShort = m.oiShort) ∧
  (¬ long → m'.status = STATUS_WINDDOWN → m'.oiLong = m.oiLong)

/-- 14. A position is closed only at a young price, or in a market that winds down. This never blocks: the market's own
    `maxStaleness` decides both, so a price is either young, or old enough that anybody may start the wind-down at once
    and then call Op 12. The prices of my other markets may be old.
    A market that never had a price has no young one. Nobody can have opened a position there.
    WARNING: young means what the market's creator chose: at most `MAX_STALENESS`, about a week. A position can be
    closed at a last price of that age, even if the real price has recovered. In a market that already winds down, the
    last price has no age limit at all. -/
def ClosedAtAYoungPrice : Prop := ∀ {op : UInt8} (r : Call op), r.isClose → r.Happened → ∀ l ∈ r.mine, r.Closes l →
  (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l))

/-! ### Both calls work -/

/-- 15. For every portfolio one of the two calls works, for anybody and without a signature: the refresh if nothing is
    broke, Op 12 if something is and every broke position meets sentence 14. If nothing is broke, but my free money is
    used up, both work. Old prices, markets that wind down, claims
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
  (r.ix = ⟨#[IxOp.liquidate]⟩ → (∃ l ∈ r.mine, r.Broke l) ∨ r.spare = 0 → (∀ l ∈ r.mine, r.Broke l →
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
  -- nothing is broke, and a spent position goes, with what its lock still had
  close (fun r => (∀ l ∈ r.mine, ¬ r.Broke l) ∧ ∃ l ∈ r.mine, r.Spent l ∧ 0 < r.kept l) ∧
  -- the older market is paid, the newer one gets the bad debt
  close (fun r => ∃ a ∈ r.mine, ∃ b ∈ r.mine, a.marketId < b.marketId ∧ 0 < r.debt a ∧ ¬ r.Broke a ∧ r.Broke b)

end Percolator.Core.Audit.PortfolioText
