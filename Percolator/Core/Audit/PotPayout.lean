import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.TokenWords
import Percolator.Core.Audit.Payment
import Percolator.Core.Audit.Positions
import Percolator.Core.Program

/-!
# Core Op 9 `WithdrawInsurance`, Op 25 `WithdrawBuffer` and Op 21 `ClaimReward`

Each market has three pots: the insurance, the buffer, and the part of the trading fees that is kept for the reward
recipient. The key that was chosen for a pot when the market was created takes money out of it, alone. The reward
recipient is usually a program, which signs for itself (Reward `StartEpoch`).
Accounts, exactly these seven: dex, market, key holder (signs), receiving token account, mint, vault, token program.
Data: `[9, 25 or 21, amount : u64]`. ONLY FOR THE REWARD POT AMOUNT 0 TAKES EVERYTHING; for the other two it is refused.
The dex is only read, so it need not be writable.

THE BUFFER KEY AND THE REWARD RECIPIENT CAN TAKE THEIR WHOLE POT AT ANY TIME, also while positions are open and in
every state of the market. A trader must not count on a buffer that has a key.
INSURANCE LEAVES ONLY WHEN NO GAIN NEEDS IT. While the market is active, its key cannot lower what the market can
pay toward the gains it owes: with O all gains owed and F what it can pay now (`funds`), it can still pay at least
min(O, F) afterwards. All above that leaves at any time, so a smaller amount works where a large one is refused. Once
the slot is over in which the wind-down started, all of it can leave: a market that winds down pays no gain with it.
How to read `Allowed`: AUDIT.md, part 3.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.PotPayout
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Payment

inductive Pot where
  | insurance | buffer | reward

def Pot.op : Pot → UInt8
  | .insurance => IxOp.withdrawInsurance
  | .buffer => IxOp.withdrawBuffer
  | .reward => IxOp.claimReward
/-- The key that was chosen when the market was created. -/
def Pot.key : Pot → Rec.Market → Pubkey
  | .insurance, m => m.insuranceAuth
  | .buffer, m => m.bufferAuth
  | .reward, m => m.rewardRecipient
def Pot.held : Pot → Rec.Market → UInt64
  | .insurance, m => m.insurance
  | .buffer, m => m.buffer
  | .reward, m => m.rewardAccrued
def Pot.take : Pot → Rec.Market → UInt64 → Rec.Market
  | .insurance, m, a => { m with insurance := m.insurance - a }
  | .buffer, m, a => { m with buffer := m.buffer - a }
  | .reward, m, a => { m with rewardAccrued := m.rewardAccrued - a }

abbrev Call (pot : Pot) := Attempt Core.program pot.op 7

abbrev Call.dex {pot : Pot} (d : Call pot) := d.account 0 Rec.Dex.readBytes
abbrev Call.mkt {pot : Pot} (d : Call pot) := d.account 1 Rec.Market.readBytes
abbrev Call.auth {pot : Pot} (d : Call pot) := d.account 2 id
abbrev Call.dest {pot : Pot} (d : Call pot) := d.account 3 id
abbrev Call.mint {pot : Pot} (d : Call pot) := d.account 4 id
abbrev Call.vault {pot : Pot} (d : Call pot) := d.account 5 id
abbrev Call.token {pot : Pot} (d : Call pot) := d.account 6 id

/-- The amount in the data. -/
def Call.asked {pot : Pot} (d : Call pot) : UInt64 := byteArrayReadU64 d.ix 1
/-- What is taken: the amount in the data. Only for the reward pot 0 there means all that the pot holds. -/
def Call.amount : {pot : Pot} → Call pot → UInt64
  | .reward, d => if d.asked = 0 then d.mkt.before.rewardAccrued else d.asked
  | _, d => d.asked

/-! ### When it works -/

/-- The market's sums fit their fields, so that what it can pay can be counted. Every market of the program meets this.
    It is asked because the program's count of the funds is refused beyond that, on a market with impossible numbers. -/
def Countable (m : Rec.Market) : Prop := funds m ≤ most ∧
  min (m.insurance.toNat + m.insFronted.toNat) most * m.maxFrontBps.toNat / BPS_DEN.toNat ≤ most

def Call.Allowed {pot : Pot} (d : Call pot) : Prop :=
  let m := d.mkt.before
  d.metas.length = 7 ∧ d.Distinct ∧ 9 ≤ d.ix.size ∧
  d.mkt.writable ∧ d.dest.writable ∧ d.vault.writable ∧
  IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ IsRecord d.mkt.old d.pid Rec.Market.size Rec.Market.marker ∧
  m.dex = d.dex.key ∧
  -- only the key that the market names for this pot, and it signs; a market that names nobody has none
  pot.key m = d.auth.key ∧ d.auth.signed ∧ pot.key m ≠ Pubkey.zero ∧
  -- the vault and the token of the dex. The receiving account need not be yours: check it before you sign.
  d.vault.key = d.dex.before.vaultPda ∧ d.mint.key = d.dex.before.quoteMint ∧ TokenProgramAllowed d.token.key ∧
  d.dest.old.lamports ≠ 0 ∧ d.vault.old.lamports ≠ 0 ∧
  0 < d.amount ∧ d.amount ≤ pot.held m ∧
  -- while the market is active, and in the slot in which its wind-down started, what it can pay toward the gains it
  -- owes does not fall. A buffer or a reward that leaves changes nothing of that.
  (m.status ≠ STATUS_RESOLVED → (m.status = STATUS_WINDDOWN → m.windDownSlot = d.c.slot) →
    min m.totalPosPnl.toNat (funds m) ≤ funds (pot.take m d.amount)) ∧
  (pot = .insurance → Countable m)

/-- `Payment.VaultReady`. That the vault holds enough is sentence 0 of `Headline`. -/
def Call.TokensReady {pot : Pot} (d : Call pot) : Prop :=
  VaultReady d.pid d.dex.key d.dex.before.vaultBump d.dex.before.decimals d.vault.old d.mint.old d.dest.old
    d.vault.key d.mint.key d.amount

/-- 1. Nothing else succeeds, also not with fewer or more than seven accounts. -/
def OnlyIf : Prop := (∀ (pot : Pot) (d : Call pot), d.ok → d.Allowed) ∧
  ∀ pot : Pot, Attempt.Exactly Core.program pot.op 7

/-- 2. The key holder is paid whenever the amount is in the pot and, for insurance, no gain needs it. Nothing here
    speaks of open positions or of the price. `LocalTxSetup` adds to `Allowed` only Solana's limits on the
    size of the accounts and of the instruction data. -/
def Works : Prop := ∀ (pot : Pot) (d : Call pot), d.Allowed → d.TokensReady →
  LocalTxSetup d.c d.metas d.sg d.ix d.pid → d.ok

/-! ### What it does -/

/-- 3. This one pot of this one market pays all of it. Nothing else in the market changes: no other money, no price, no
    position count, not the status. -/
def OnlyThisPotPays : Prop := ∀ (pot : Pot) (d : Call pot), d.ok →
  d.mkt.after = pot.take d.mkt.before d.amount ∧ d.mkt.OnlyDataChanges ∧
  IsRecord d.mkt.new d.pid Rec.Market.size Rec.Market.marker

/-- 4. No other account changes, so no portfolio and not the dex, and the program calls only the token program, once. -/
def NothingElseChanges : Prop := ∀ (pot : Pot) (d : Call pot), d.ok →
  d.OnlyChanges [d.mkt.key, d.dest.key, d.vault.key] ∧
  PaysOut d.calls d.vault.key d.mint.key d.dest.key d.amount d.dex.before.decimals

/-- 5. Exactly the amount leaves the vault and arrives, in the token of the dex. `Transferred` also says what stays the
    same in both token accounts, of the chain right after the instruction (`committed`), before Solana removes accounts
    without lamports. -/
def TokensArrive : Prop := ∀ (pot : Pot) (d : Call pot), d.ok →
  Transferred d.c d.committed d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount

def Promises : Prop := OnlyIf ∧ Works ∧ OnlyThisPotPays ∧ NothingElseChanges ∧ TokensArrive

/-- `signed` succeeds and nothing stops the payment. `unsigned`, the same call without the signature, is refused. -/
def Shown {pot : Pot} (signed unsigned : Call pot) : Prop :=
  signed.Allowed ∧ signed.TokensReady ∧
  FundedTransfer signed.vault.old signed.dest.old signed.amount ∧ signed.sg = [signed.auth.key] ∧ signed.ok ∧
  unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧ unsigned.ix = signed.ix ∧
  unsigned.sg = [] ∧ ¬ unsigned.ok

/-- For each pot one call that names an amount and succeeds, and one that takes all of the reward with amount 0. Each is
    refused without the signature. -/
def PromisesNV : Prop :=
  (∀ pot : Pot, ∃ signed unsigned : Call pot, Shown signed unsigned ∧ signed.asked ≠ 0) ∧
  ∃ signed unsigned : Call .reward, Shown signed unsigned ∧ signed.asked = 0

end Percolator.Core.Audit.PotPayout
