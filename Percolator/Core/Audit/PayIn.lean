import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TokenWords
import Percolator.Core.Audit.Positions
import Percolator.Core.Audit.Payment
import Percolator.Core.Program

/-!
# Core Ops 6, 8 and 24: DepositCollateral, DepositCrossMarginBuffer, DepositBankruptcyBuffer

Somebody pays tokens into the dex: into a portfolio, or into the cross-margin buffer or the bankruptcy buffer of a
market. Accounts, exactly these: dex, portfolio or market, payer (signs), token account that pays, mint, vault, token
program. Data: `[op, amount : u64]`. The dex is only read, so it need not be writable.

Anybody may pay into any portfolio and any market. The program does not check that a portfolio is yours, so check it
before you sign: what you pay into a portfolio belongs to its owner, and only they can take it out. It cannot keep the
portfolio open (`Exit.OwnerCanAlwaysClose`). What you pay into the cross-margin buffer or the bankruptcy buffer is not
yours any more: the key that the market names can take it out, and if it names none, the money goes to another pot when
the market is resolved (Op 16).
How to read `Allowed`: AUDIT.md, part 3.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.PayIn
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Payment
open Percolator.Core.Impl.Deposit

/-- What is paid into. -/
inductive Goal where
  | portfolio | crossMarginBuffer | bankruptcyBuffer

def Goal.op : Goal → UInt8
  | .portfolio => IxOp.depositCollateral
  | .crossMarginBuffer => IxOp.depositCrossMarginBuffer
  | .bankruptcyBuffer => IxOp.depositBankruptcyBuffer

/-- The account `acct` is a portfolio of this dex, or a market of this dex that is not resolved. -/
def Goal.Takes (kind : Goal) (acct : ChainAcct) (pid dex : Pubkey) : Prop :=
  match kind with
  | .portfolio => IsRecord acct pid Rec.Portfolio.accountSize Rec.Portfolio.marker ∧ (Rec.Portfolio.readBytes acct.data).dex = dex
  | _ => IsRecord acct pid Rec.Market.size Rec.Market.marker ∧ (Rec.Market.readBytes acct.data).dex = dex ∧
      ((Rec.Market.readBytes acct.data).status = STATUS_ACTIVE ∨
        (Rec.Market.readBytes acct.data).status = STATUS_WINDDOWN)

/-- The sum that grows: the free money of a portfolio, the cross-margin buffer or the bankruptcy buffer of a market. -/
def Goal.holds (kind : Goal) (data : ByteArray) : UInt64 :=
  match kind with
  | .portfolio => (Rec.Portfolio.readBytes data).capital
  | .crossMarginBuffer => (Rec.Market.readBytes data).crossMarginBuffer
  | .bankruptcyBuffer => (Rec.Market.readBytes data).bankruptcyBuffer

/-- `new` is `old` with `amount` more in that sum, and every other field as before. -/
def Goal.Got (kind : Goal) (old new : ByteArray) (amount : UInt64) : Prop :=
  match kind with
  | .portfolio => Rec.Portfolio.readBytes new =
      { Rec.Portfolio.readBytes old with
        capital := (Rec.Portfolio.readBytes old).capital + amount, bankrupt := 0 }
  | .crossMarginBuffer => Rec.Market.readBytes new =
      { Rec.Market.readBytes old with crossMarginBuffer := (Rec.Market.readBytes old).crossMarginBuffer + amount }
  | .bankruptcyBuffer => Rec.Market.readBytes new =
      { Rec.Market.readBytes old with bankruptcyBuffer := (Rec.Market.readBytes old).bankruptcyBuffer + amount }

svm_call Call (kind : Goal) accounts Deposit entry Core.program opcode kind.op records dex : Rec.Dex

def Call.amount {kind : Goal} (d : Call kind) : UInt64 := byteArrayReadU64 d.ix 1

/-! ### When it works -/

def Call.Allowed {kind : Goal} (d : Call kind) : Prop :=
  d.metas.length = Deposit.count ∧ d.Distinct ∧ 9 ≤ d.ix.size ∧
  d.goal.writable ∧ d.source.writable ∧ d.vault.writable ∧
  IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ kind.Takes d.goal.old d.pid d.dex.key ∧
  d.payer.signed ∧
  -- the vault and the token of the dex
  d.vault.key = d.dex.before.vaultPda ∧ d.mint.key = d.dex.before.quoteMint ∧ TokenProgramAllowed d.token.key ∧
  d.source.old.lamports ≠ 0 ∧ d.vault.old.lamports ≠ 0 ∧
  0 < d.amount ∧ (kind.holds d.goal.old.data).toNat + d.amount.toNat < 2 ^ 64

/-- `TokensReady` of a payment in: two accounts of this mint, not frozen, enough tokens, and the payer may spend from
    the paying account. -/
def Call.TokensReady {kind : Goal} (d : Call kind) : Prop :=
  SplTransferFacts d.source.old d.mint.old d.vault.old d.mint.key d.payer.key d.amount d.dex.before.decimals

/-- 1. Nothing else succeeds, also not with fewer or more than seven accounts. -/
def OnlyIf : Prop := (∀ (kind : Goal) (d : Call kind), d.ok → d.Allowed) ∧ Call.ExactlyThisManyAccounts

/-- 2. You can always pay in: into a portfolio at any time, and into a market until it is resolved. So you can always
    add money to a position that is short. Nothing here speaks of a price or of open positions. -/
def Works : Prop := ∀ (kind : Goal) (d : Call kind), d.Allowed → d.TokensReady →
  LocalTxSetup d.c d.metas d.sg d.ix d.pid → d.ok

/-! ### What it does -/

/-- 3. All of it counts for the goal, and nothing else there changes. No position changes. -/
def GoalGetsIt : Prop := ∀ (kind : Goal) (d : Call kind), d.ok →
  kind.Got d.goal.old.data d.goal.new.data d.amount ∧ d.goal.OnlyDataChanges ∧
  kind.Takes d.goal.new d.pid d.dex.key ∧
  (kind = .portfolio → ∀ j < MAX_LEGS.toNat,
    Percolator.Core.Audit.positionIn d.goal.new.data j = Percolator.Core.Audit.positionIn d.goal.old.data j)

/-- 4. No other account changes, the dex included, and the program calls only the token program, once. -/
def NothingElseChanges : Prop := ∀ (kind : Goal) (d : Call kind), d.ok →
  d.OnlyChanges [d.goal.key, d.source.key, d.vault.key] ∧
  PaysIn d.calls d.source.key d.mint.key d.vault.key d.payer.key d.amount d.dex.before.decimals

/-- 5. Exactly the amount leaves the paying account and arrives in the vault, in the token of the dex. `Transferred` also
    says that the payer owns the paying account, or is its delegate with an allowance that covers the amount, and what
    stays the same in both accounts. It speaks of the chain right after the instruction (`committed`), before Solana
    removes accounts without lamports. -/
def TokensArrive : Prop := ∀ (kind : Goal) (d : Call kind), d.ok →
  Transferred d.c d.committed d.dex.before.quoteMint d.source.key d.vault.key d.payer.key d.amount

def Promises : Prop := OnlyIf ∧ Works ∧ GoalGetsIt ∧ NothingElseChanges ∧ TokensArrive

/-- `signed` succeeds and nothing stops the payment. `unsigned`, the same call without the signature, is refused. -/
def Shown {kind : Goal} (signed unsigned : Call kind) : Prop :=
  signed.Allowed ∧ signed.TokensReady ∧
  FundedTransfer signed.source.old signed.vault.old signed.amount ∧ signed.sg = [signed.payer.key] ∧ signed.ok ∧
  unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧ unsigned.ix = signed.ix ∧
  unsigned.sg = [] ∧ ¬ unsigned.ok

/-- For each goal one call that succeeds, and the same call without the signature, which is refused. -/
def PromisesNV : Prop := ∀ kind : Goal, ∃ signed unsigned : Call kind, Shown signed unsigned

end Percolator.Core.Audit.PayIn
