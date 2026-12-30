import Percolator.Core.Audit.Headline

/-! # A thin position is closed: nobody stays open for free

Op 12 closes the broke positions of a portfolio, and also every **spent** one: after settling, no money is free, the
position's loss is paid, it has no unpaid gain, and the lock is thin: empty, or less than both the fee of taking the
whole position over and one price step of it. A loss that the lock could not pay, but the free money did, leaves an
empty lock: such a position is spent too. Its market is active with a young price, and would not end with it.
What is left of the lock goes to the market's buffer. The other side keeps its units and gives up as many contracts, as
at a bankruptcy. Anybody may call, nobody signs. What the call promises is in `Portfolio` (sentences 8 to 13).

Paying in a little does not keep a thin position: a refresh moves the money into its lock, and the refresh and Op 12 go
in one transaction. Only paying in enough to make the lock not thin does.

**It takes nothing that `Headline` 1a or 1b protects.** After settling, each lock is at most its margin, and money is
free only if every lock is full. Op 12 works only when none is free, so my paid money is the sum of the locks.
- 1a: if that covers all my maintenance margins, every lock is at its margin, and none is thin (a thin lock is at most
  a fifth of its margin, `Proofs/ThinLock.lean`).
- 1b: a call may take my position if the position's own money is below three fifths of its margin. With nothing free,
  its own money is its lock. A gain that another market has not paid does not count below that line, as at a takeover.

WARNING: this can close a position that its owner could still have saved by paying in before the call. A takeover can
already do that, and takes the same lock. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.CloseThinText
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText Percolator.Core.Audit.Exit
open Percolator.Core.Audit.Headline

/-- **No free ride.** A position either has something at stake, or anybody can close it: after at most two calls that
    nobody signs, in the same slot, each position of mine in this market is gone, has an unpaid gain, has a lock that
    is not thin, or would end the market. The calls are a refresh or Op 12, then Op 12.
    ASSUMED, as for the way out of a dead market (`Exit`): nobody but the program can sign for the vault, it holds
    fewer than 2^64 - 1 tokens and no account is larger than Solana allows.
    NOT SAID: that anybody will call, as nobody is paid for it. Nothing about this market when its price is old, it
    winds down or it is resolved. My open positions in other markets must be in markets that wind down, or are active
    with a young price: otherwise a broke one blocks both calls. -/
def NoFreeRide : Prop := ∀ (dep : Deployment) (dex k p : Pubkey) (c : Chain),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex → OnlyItSigns dep (dexAt c dex).vaultPda →
  tokens c (dexAt c dex).vaultPda < most → (∀ x, (c.acctOrEmpty x).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c dep.progId dex k → PortfolioOf c dep.progId dex p →
  (marketAt c k).status = STATUS_ACTIVE → Young c (marketAt c k) →
  (∀ l ∈ positions c p, l.side ≠ SIDE_FLAT → (marketAt c l.market).status = STATUS_WINDDOWN ∨
    ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))) →
  ∃ calls c', calls ≤ 2 ∧ Unsigned dep.progId c calls c' ∧ ∀ l ∈ sided c' p, l.market = k →
    0 < l.posPnl ∨ (0 < l.lockedMm.toNat ∧ leastOf (marketAt c' k) l ≤ l.lockedMm.toNat) ∨
    ¬ StaysWithout (marketAt c' k) l l.lockedMm.toNat

end Percolator.Core.Audit.CloseThinText

set_option autoImplicit false

/-! # Close an emptied portfolio (Op 27)

A portfolio that a bankruptcy marked (Op 12) and that holds nothing may be closed by anybody, who keeps its
rent. Money that the owner pays in or takes out clears the mark, so nobody can close the empty portfolio of a trader
who has just paid in or just taken out. Accounts: portfolio, whoever gets the rent. Data: `[27]`. -/
namespace Percolator.Core.Audit.CloseEmptiedText
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClosePortfolio

svm_call Call accounts CloseEmptied entry Core.program opcode IxOp.closeEmptied records pfl : Rec.Portfolio

def Call.Allowed (d : Call) : Prop :=
  let p := d.pfl.before
  d.metas.length = 2 ∧ d.Distinct ∧ d.ix.size = 1 ∧ d.pfl.writable ∧ d.taker.writable ∧
  PortfolioAt d.pfl.old d.pid ∧ p.bankrupt = 1 ∧
  p.capital = 0 ∧ p.totalLockedMm = 0 ∧ p.totalMm = 0 ∧ p.totalIm = 0 ∧
  (∀ j < MAX_LEGS.toNat, (positionIn d.pfl.old.data j).active = 0) ∧
  Fits (d.taker.old.lamports.toNat + d.pfl.old.lamports.toNat)
def OnlyIf : Prop := ∀ d : Call, d.ok → d.Allowed
def Works : Prop := ∀ d : Call, d.Allowed → d.ok
def Effect : Prop := ∀ d : Call, d.ok →
  d.pfl.Closed ∧ d.taker.new.lamports.toNat = d.taker.old.lamports.toNat + d.pfl.old.lamports.toNat ∧
  d.taker.new = { d.taker.old with lamports := d.taker.new.lamports } ∧ d.OnlyChanges [d.pfl.key, d.taker.key]

end Percolator.Core.Audit.CloseEmptiedText
