import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TokenWords
import Percolator.Core.Audit.Payment
import Percolator.Core.Audit.Positions
import Percolator.Core.Audit.TradeWords
import Percolator.Core.Program

/-!
# Core Op 7 `WithdrawCollateral`

The owner takes free money out of a portfolio.
Accounts: dex, portfolio, owner (signs), receiving token account, mint, vault, token program, then the markets of the
open positions, in any order. Data: `[7, amount : u64]`, where 0 asks for all free money.
How to read `Allowed`: AUDIT.md, part 3.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions
open Percolator.Core.Impl Percolator.Core.Impl.Withdraw

svm_call Call accounts Withdraw entry Core.program opcode IxOp.withdrawCollateral
  records dex : Rec.Dex, pfl : Rec.Portfolio passed markets : Rec.Market

namespace Call
variable (d : Call)
/-- The number in the data. -/
def asked : UInt64 := byteArrayReadU64 d.ix 1
/-- What is taken out: the number asked for, and for 0 all free money, however much it is when the call runs. -/
def amount : UInt64 := if d.asked = 0 then d.pfl.before.capital else d.asked
/-- The open positions. -/
def positions : List Rec.Leg := (Positions.positions d.c d.pfl.key).filter (·.side ≠ SIDE_FLAT)
/-- What stays in the portfolio, free and locked. -/
def stays : Nat := d.pfl.before.capital.toNat - d.amount.toNat + d.pfl.before.totalLockedMm.toNat
end Call

/-! ### When it works -/

/-- The market of a position is passed after the seven accounts, and it is a market of this program. Up to there no
    account is passed twice. Accounts that nobody asks for are ignored, so pass them last. -/
def Call.Passes (d : Call) (market : Pubkey) : Prop :=
  IsRecord (d.c.acctOrEmpty market) d.pid Rec.Market.size Rec.Market.marker ∧
  ∃ front m rest, d.metas = front ++ m :: rest ∧ Withdraw.count ≤ front.length ∧ m.key = market ∧
    ((front ++ [m]).map (·.key)).Nodup

/-- The value of the position is a 64 bit number. A larger one cannot be checked, so the program refuses. -/
def ValueFits (l : Rec.Leg) (m : Rec.Market) : Prop :=
  divUp (contractsUp l m * m.markPrice.toNat) POS_SCALE.toNat < 2 ^ 64

/-- Your own accounts, and your own free money. -/
def Call.Basic (d : Call) : Prop :=
  let h := d.pfl.before
  ((d.metas.take Withdraw.count).map (·.key)).Nodup ∧ 9 ≤ d.ix.size ∧
  d.pfl.writable ∧ d.dest.writable ∧ d.vault.writable ∧
  IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
  IsRecord d.pfl.old d.pid Rec.Portfolio.accountSize Rec.Portfolio.marker ∧
  h.dex = d.dex.key ∧
  -- only the owner, who signs
  h.owner = d.owner.key ∧ d.owner.signed ∧
  -- the vault and the token of the dex. The receiving account need not be yours: check it before you sign.
  d.vault.key = d.dex.before.vaultPda ∧ d.mint.key = d.dex.before.quoteMint ∧
  Payment.TokenProgramAllowed d.token.key ∧ d.dest.old.lamports ≠ 0 ∧ d.vault.old.lamports ≠ 0 ∧
  -- your free money pays all of it
  0 < d.amount ∧ d.amount ≤ h.capital ∧ d.stays < 2 ^ 64

def Call.Allowed (d : Call) : Prop :=
  d.Basic ∧
  -- what stays covers the initial margin of the open positions
  d.pfl.before.totalIm.toNat ≤ d.stays ∧
  -- Every open position is settled, its lock is at least the maintenance margin, and its market has a young price.
  -- `Settled` says less than `UpToDate`. A gain may be unpaid: it only makes you richer than counted here. A lock may
  -- be too large: that money is not free anyway. A position that owes a loss is not settled, so it is refused.
  Settled d.c d.pfl.key ∧ Priced d.c d.pfl.key ∧
  ∀ l ∈ d.positions, d.Passes l.market ∧ l.cachedMm ≤ l.lockedMm ∧ ValueFits l (marketAt d.c l.market)

/-- The token program can make this payment. For a dex whose token is wrapped SOL, sentences 2 and 3 say nothing. -/
def Call.TokensReady (d : Call) : Prop :=
  Payment.VaultReady d.pid d.dex.key d.dex.before.vaultBump d.dex.before.decimals d.vault.old d.mint.old d.dest.old
    d.vault.key d.mint.key d.amount

/-- 1. Nothing else succeeds, also not with fewer than seven accounts. -/
def OnlyIf : Prop := (∀ d : Call, d.ok → d.Allowed) ∧ Call.AtLeastThisManyAccounts

/-- 2. With open positions you can take out what their initial margin does not need, once they are settled, the locks
    are full and the prices are young. Anybody can refresh a portfolio, so you can do it yourself in the same
    transaction. The price is the one thing that you cannot provide yourself: while it is older than the market allows,
    money stays in, until the price returns or the market is wound down. -/
def Works : Prop := ∀ d : Call, d.Allowed → d.TokensReady → d.ok

/-- 3. Without an open position you can take out all your free money at any time. Nobody else has to do anything: no
    price and no market occurs in the conditions. `totalIm` is then 0 in every portfolio that this program made
    (`Sane`). One exception, in `TokensReady`: if the dex was made with `allowFreeze`, the issuer of
    the token can freeze your token account or the vault. -/
def WorksWithoutPositions : Prop := ∀ d : Call, d.Basic → d.TokensReady → d.positions = [] →
  d.pfl.before.totalIm = 0 → d.ok

/-! ### What it does -/

/-- 4. Your free money goes down by exactly the amount. Nothing else in the portfolio changes, and no position does. It
    is still a portfolio of this program. -/
def YourFreeMoneyPays : Prop := ∀ d : Call, d.ok →
  d.pfl.after = { d.pfl.before with capital := d.pfl.before.capital - d.amount, bankrupt := 0 } ∧
  d.pfl.OnlyDataChanges ∧
  (∀ j < MAX_LEGS.toNat, positionIn d.pfl.new.data j = positionIn d.pfl.old.data j) ∧
  IsRecord d.pfl.new d.pid Rec.Portfolio.accountSize Rec.Portfolio.marker

/-- 5. Exactly the amount leaves the vault and arrives, in the token of the dex. `Transferred` also says what stays the
    same in both token accounts. `FundedTransfer` matters only for wrapped SOL: the vault has more lamports than the
    amount, and it goes only to wrapped SOL. -/
def TokensArrive : Prop := ∀ d : Call, d.ok → FundedTransfer d.vault.old d.dest.old d.amount →
  Transferred d.c d.after d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount

/-- 6. No other account changes, the dex included, and the program calls only the token program, once.
    So no loss was hidden: your positions and their markets are as settled as before. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  d.OnlyChanges [d.pfl.key, d.dest.key, d.vault.key] ∧
  Payment.PaysOut d.calls d.vault.key d.mint.key d.dest.key d.amount d.dex.before.decimals

/-- 7. After a withdrawal my free and locked money together still cover the initial margin of all my open positions, at
    the price that each market has now. Unpaid gains do not count here: they help to open, not to take money out.
    How old that price may be: in an active market it is young (`Priced`, part of sentence 1), no older than the
    market's `maxStaleness`. A market that winds down takes no new price, so there it is the last one, however old.
    This holds on every chain that Core has reached, whatever anybody did before. -/
def LeavesTheInitialMargin : Prop := ∀ (dep : Deployment) (d : Call),
  Reached Percolator.Core.program dep d.c → d.pid = dep.progId → d.ok →
  TradeText.initialMargins d.after d.pfl.key ≤ d.pfl.after.capital.toNat + d.pfl.after.totalLockedMm.toNat

/-- 8. Examples that must exist: a call without open positions that works, and one with an open position. -/
def Examples : Prop :=
  (∃ d : Call, d.Basic ∧ d.TokensReady ∧ FundedTransfer d.vault.old d.dest.old d.amount ∧
    d.positions = [] ∧ d.pfl.before.totalIm = 0 ∧ d.ok) ∧
  (∃ d : Call, d.Allowed ∧ d.TokensReady ∧ FundedTransfer d.vault.old d.dest.old d.amount ∧
    d.positions ≠ [] ∧ 0 < d.pfl.before.totalIm ∧ d.ok)

def Promises : Prop := OnlyIf ∧ Works ∧ WorksWithoutPositions ∧ YourFreeMoneyPays ∧ TokensArrive ∧
  NothingElseChanges ∧ LeavesTheInitialMargin ∧ Examples

end Percolator.Core.Audit.Withdraw
