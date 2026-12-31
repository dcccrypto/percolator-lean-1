import LeanSVM.Verify.PromiseSyntax
import Percolator.Records
import Percolator.Core.Audit.Accounts
import Percolator.Core.Program

/-!
# Who may trade for a portfolio, and closing what is empty (Core Ops 22, 19 and 26)

How to read `Allowed`: AUDIT.md, part 3.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.OwnerOps
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.SetMatcher
open Percolator.Core.Impl.ClosePortfolio
open Percolator.Core.Impl.CloseMarket

svm_call Matcher accounts SetMatcher entry Core.program opcode IxOp.setPortfolioMatcher records pfl : Rec.Portfolio
svm_call ClosePfl accounts ClosePortfolio entry Core.program opcode IxOp.closeAccount records pfl : Rec.Portfolio
svm_call CloseMkt accounts CloseMarket entry Core.program opcode IxOp.closeMarket records mkt : Rec.Market

/-! ### Op 22: the owner names the matcher that may trade for a portfolio, or nobody -/

def Matcher.Allowed (d : Matcher) : Prop :=
  d.metas.length = 3 ∧ d.Distinct ∧ d.ix.size = 1 ∧ d.pfl.writable ∧ d.owner.signed ∧
  PortfolioAt d.pfl.old d.pid ∧ d.pfl.before.owner = d.owner.key
def Matcher.OnlyIf : Prop := ∀ d : Matcher, d.ok → d.Allowed
def Matcher.Works : Prop := ∀ d : Matcher, d.Allowed → d.ok
/-- The portfolio names the third account. To name nobody, give the System program: its key is the zero key. -/
def Matcher.Effect : Prop := ∀ d : Matcher, d.ok →
  d.pfl.after = { d.pfl.before with matcherCtx := d.ctx.key } ∧
  (∀ j < MAX_LEGS.toNat, positionIn d.pfl.new.data j = positionIn d.pfl.old.data j) ∧
  d.pfl.OnlyDataChanges ∧ PortfolioAt d.pfl.new d.pid ∧ d.OnlyChanges [d.pfl.key]

/-! ### Op 19: the owner closes an empty portfolio and gets its rent -/

def ClosePfl.Allowed (d : ClosePfl) : Prop :=
  let p := d.pfl.before
  d.metas.length = 2 ∧ d.Distinct ∧ d.ix.size = 1 ∧ d.pfl.writable ∧ d.owner.writable ∧ d.owner.signed ∧
  PortfolioAt d.pfl.old d.pid ∧ p.owner = d.owner.key ∧
  p.capital = 0 ∧ p.totalLockedMm = 0 ∧ p.totalMm = 0 ∧ p.totalIm = 0 ∧
  (∀ j < MAX_LEGS.toNat, (positionIn d.pfl.old.data j).active = 0) ∧
  Fits (d.owner.old.lamports.toNat + d.pfl.old.lamports.toNat)
def ClosePfl.OnlyIf : Prop := ∀ d : ClosePfl, d.ok → d.Allowed
def ClosePfl.Works : Prop := ∀ d : ClosePfl, d.Allowed → d.ok
def ClosePfl.Effect : Prop := ∀ d : ClosePfl, d.ok →
  d.pfl.Closed ∧ d.owner.new.lamports.toNat = d.owner.old.lamports.toNat + d.pfl.old.lamports.toNat ∧
  d.owner.new = { d.owner.old with lamports := d.owner.new.lamports } ∧ d.OnlyChanges [d.pfl.key, d.owner.key]

/-! ### Op 26: anybody closes a resolved, empty market; its rent goes to the account the market names -/

def CloseMkt.Allowed (d : CloseMkt) : Prop :=
  let m := d.mkt.before
  d.metas.length = 2 ∧ d.Distinct ∧ d.ix.size = 1 ∧ d.mkt.writable ∧ d.dest.writable ∧ MarketAt d.mkt.old d.pid ∧
  m.status = STATUS_RESOLVED ∧ m.rentTo = d.dest.key ∧ m.activeLegs = 0 ∧ m.totalPosPnl = 0 ∧
  m.realizedPool = 0 ∧ m.crossMarginBuffer = 0 ∧ m.bankruptcyBuffer = 0 ∧ m.rewardAccrued = 0 ∧
  Fits (d.dest.old.lamports.toNat + d.mkt.old.lamports.toNat)
def CloseMkt.OnlyIf : Prop := ∀ d : CloseMkt, d.ok → d.Allowed
def CloseMkt.Works : Prop := ∀ d : CloseMkt, d.Allowed → d.ok
def CloseMkt.Effect : Prop := ∀ d : CloseMkt, d.ok →
  d.mkt.Closed ∧ d.dest.new.lamports.toNat = d.dest.old.lamports.toNat + d.mkt.old.lamports.toNat ∧
  d.dest.new = { d.dest.old with lamports := d.dest.new.lamports } ∧ d.OnlyChanges [d.mkt.key, d.dest.key]

/-- Each of the three really happens: the sentences above are about something. -/
def Examples : Prop := (∃ d : Matcher, d.ok) ∧ (∃ d : ClosePfl, d.ok) ∧ ∃ d : CloseMkt, d.ok

end Percolator.Core.Audit.OwnerOps
