import Percolator.RewardModule
import Percolator.Reward.Records
import Percolator.Records
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.DslPdaQueryCore

/-!
# Percolator.Reward.Audit.StartEpoch

Op 1 `StartEpoch`: open the next auction epoch. Anyone may call it with a blank record that signs, and whoever does
picks the moment and so the last slot. The pot is what was rolled over plus what the market has accrued for this reward,
which the instruction claims from Percolator with one call.
That number is booked from the call's own data, so these sentences rest on two things:
the quote token is SPL Token, and the config's core program is Percolator, whose `ClaimReward` moves exactly the amount.
The blank record of this program that the caller passes becomes the epoch.
Accounts, exactly these: config, blank epoch, dex, market, reward authority, quote mint, dex vault, quote vault, token
program, core program. Data: `[1]`.

A refused call changes nothing: the runtime ensures it.
-/
namespace Percolator.Reward.Audit.StartEpoch
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers

svm_call Call accounts Start entry dispatch opcode 1 records config : Rec.Reward, epoch : Rec.Epoch,
  market : Percolator.Rec.Market

/-- The market is still this reward's: the core program's, of this DEX and market id, paying this reward. -/
def Call.live (d : Call) : Prop :=
  let m := d.market.before
  d.market.old.owner = d.core.key ∧ d.market.old.data.size = Percolator.Rec.Market.size.toNat ∧
  byteArrayReadU32 d.market.old.data 0 = Percolator.Rec.Market.marker ∧ m.dex = d.dex.key ∧
  m.marketId = d.config.before.marketId ∧ m.rewardRecipient = d.authority.key
instance (d : Call) : Decidable d.live := by
  unfold Call.live
  infer_instance
/-- What is claimed now: all the market has accrued for this reward. -/
def Call.claim (d : Call) : UInt64 := if d.live then d.market.before.rewardAccrued else 0
/-- Nothing more will accrue: the market is resolved, or is no longer this reward's. -/
def Call.over (d : Call) : Prop := ¬ d.live ∨ d.market.before.status = STATUS_RESOLVED
instance (d : Call) : Decidable d.over := by
  unfold Call.over
  infer_instance
def Call.total (d : Call) : Nat := d.config.before.rollover.toNat + d.claim.toNat
/-- A small last pot, which the first bid takes whole. -/
def Call.dust (d : Call) : Prop := d.over ∧ (d.total < d.config.before.minBatch.toNat ∨ d.total = 1)
instance (d : Call) : Decidable d.dust := by
  unfold Call.dust
  infer_instance
/-- The largest pot whose reserve bid stays within `MAX_VIRT_BIDS`. Below a rate of 250000 every pot does. -/
def Call.pot (d : Call) : Nat :=
  let rate := d.config.before.rate.toNat
  if d.dust ∨ rate < 250000 then d.total else min d.total (MAX_VIRT_BIDS.toNat * 1000000 / rate)
/-- The reserve bid, which keeps the whole pot from going to a tiny bid. -/
def Call.virtBids (d : Call) : Nat :=
  if d.dust then 0 else (d.pot * d.config.before.rate.toNat + 999999) / 1000000

/-! ### When it works -/

/-- What the program asks of a `StartEpoch`: a reward with no epoch running, a blank record of this program, and only
    the reward's own accounts. -/
structure Call.Allowed (d : Call) : Prop where
  count : d.metas.length = Start.count
  distinct : d.Distinct
  writable : d.config.writable ∧ d.epoch.writable ∧ d.quoteVault.writable
  /-- The new record signs, so nobody else can take a record that was made for another reward. -/
  signed : d.epoch.signed
  config : IsRecord d.config.old d.pid Rec.Reward.size Rec.Reward.marker ∧ d.config.before.activeQuote = 0
  blank : IsRecord d.epoch.old d.pid Rec.Epoch.size 0
  accounts : d.core.key = d.config.before.percProg ∧ d.dex.key = d.config.before.dex ∧
    d.market.key = d.config.before.market ∧ d.quoteMint.key = d.config.before.quoteMint ∧
    d.quoteVault.key = d.config.before.quoteVault ∧ d.token.key = splTokenProgId
  vault : d.quoteVault.old.lamports ≠ 0 ∧ d.quoteVault.old.owner = splTokenProgId ∧
    165 ≤ d.quoteVault.old.data.size ∧ d.quoteVault.old.splOwner = d.authority.key
  /-- The account given as the DEX's vault is not the reward's escrow: the Core gets the authority's signature with
      these accounts, and the authority owns the escrow. -/
  notEscrow : d.dexVault.key ≠ d.config.before.targetEscrow
  /-- `["rewm", config]` at the bump the config stores. -/
  authority : LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩,
    ⟨⟨pubkeyToBytes d.config.key⟩⟩, ⟨⟨[d.config.before.pdaBump]⟩⟩] d.pid d.authority.key = true
  /-- The sum fits, is not empty and is a batch (or nothing more will come); the pot is not empty, and the quotient
      for its reserve bid fits in 64 bits. -/
  pot : d.total < 2 ^ 64 ∧ 0 < d.total ∧ (d.config.before.minBatch.toNat ≤ d.total ∨ d.over) ∧ 0 < d.pot ∧
    d.pot * d.config.before.rate.toNat / 1000000 < 2 ^ 64
  room : d.c.slot.toNat + d.config.before.epochSlots.toNat < 2 ^ 64 ∧
    d.config.before.activeEpochId.toNat + 1 < 2 ^ 64

/-- The instruction grants what the claim writes: the market and the two vaults, none of them a program. The DEX is only
    read, so a call locks no other market of it. -/
def Call.Grants (d : Call) : Prop := d.claim ≠ 0 →
  d.market.writable ∧ d.dexVault.writable ∧ d.quoteVault.writable ∧
  d.market.old.executable = false ∧ d.dexVault.old.executable = false ∧
  d.quoteVault.old.executable = false

/-- What Core is asked: the accounts (writable, signer) and the data. Only the reward authority signs. -/
def Call.coreAccounts (d : Call) : List (Pubkey × Bool × Bool) :=
  [(d.dex.key, false, false), (d.market.key, true, false), (d.authority.key, false, true),
    (d.quoteVault.key, true, false), (d.quoteMint.key, false, false), (d.dexVault.key, true, false),
    (d.token.key, false, false)]
def Call.coreData (d : Call) : List UInt8 := IxOp.claimReward :: u64ToLeBytes d.claim

/-- `c₁` is what the core program is shown: the config and the epoch hold anything, everything else is as it was, and
    the clock and the rent are the caller's. -/
def Call.Shown (d : Call) (c₁ : Chain) : Prop :=
  c₁.sysvars = d.c.sysvars ∧ ∀ k, k ≠ d.config.key → k ≠ d.epoch.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k

/-- The core program accepts the claim, whatever the config and the epoch hold by then. This is a sentence about Core,
    about its Op 21 `ClaimReward` with this reward's authority as receiver: it is assumed here, not proved. With the
    real Core it need not be (`ClaimArrives.lean`, sentence 8). -/
def Call.CoreAccepts (d : Call) : Prop := d.claim ≠ 0 → ∀ c₁, d.Shown c₁ →
  Accepts d.cpi d.core.key d.coreData d.coreAccounts c₁

/-- 1. Nothing else succeeds, also not with fewer or more than ten accounts. -/
def OnlyIf : Prop := (∀ d : Call, d.ok → d.Allowed) ∧ Call.ExactlyThisManyAccounts

/-- 2. An allowed `StartEpoch` succeeds, if the instruction grants what the claim writes and the core program accepts
    the claim. -/
def Works : Prop := ∀ d : Call, d.Allowed → d.Grants → d.CoreAccepts → d.ok

/-! ### What it does -/

/-- 3. If the market has accrued something for this reward, the instruction makes exactly one call: the core program's
    `ClaimReward` for all of it, from the DEX vault into the quote vault, signed by the reward authority. Otherwise it
    makes no call. So nothing is claimed from a market that was closed and created again at the same address: it has
    another number than the one recorded at setup. -/
def ClaimsWhatAccrued : Prop := ∀ d : Call, d.ok →
  if d.claim = 0 then d.calls = []
  else ∃ made, d.calls = [made] ∧ made.Is d.core.key d.coreAccounts d.coreData

/-- 4. All of what was rolled over and claimed is in the new epoch or rolls over again. -/
def PotIsConserved : Prop := ∀ d : Call, d.ok →
  d.config.after.activeQuote.toNat = d.pot ∧ d.config.after.rollover.toNat + d.pot = d.total

/-- 5. The blank record becomes the next epoch: of this reward, open from this slot for the reward's number of slots,
    with the pot, the reserve bid and no bids. -/
def OpensTheNextEpoch : Prop := ∀ d : Call, d.ok →
  d.epoch.after = {
    cfg := d.config.key, settled := 0, reserved := 0, reserved2 := 0,
    epochId := d.config.before.activeEpochId + 1, pot := UInt64.ofNat d.pot, virtBids := UInt64.ofNat d.virtBids,
    totalBids := 0, quotePaid := 0, startSlot := d.c.slot, endSlot := d.c.slot + d.config.before.epochSlots } ∧
  IsRecord d.epoch.new d.pid Rec.Epoch.size Rec.Epoch.marker

/-- 6. In the config only the current epoch, its number and pot and the rollover change. No account changes other than
    the config, the new epoch and, when something is claimed, the accounts that the call may write: what it does to
    them is Percolator's promise. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  d.config.after = {
    d.config.before with
    activeEpochAcc := d.epoch.key, activeEpochId := d.config.before.activeEpochId + 1,
    activeQuote := d.config.after.activeQuote, rollover := d.config.after.rollover } ∧
  d.config.OnlyDataChanges ∧ IsRecord d.config.new d.pid Rec.Reward.size Rec.Reward.marker ∧
  d.epoch.OnlyDataChanges ∧
  d.OnlyChanges ([d.config.key, d.epoch.key] ++
    if d.claim = 0 then [] else [d.market.key, d.dexVault.key, d.quoteVault.key])

def Promises : Prop :=
  OnlyIf ∧ Works ∧ ClaimsWhatAccrued ∧ PotIsConserved ∧ OpensTheNextEpoch ∧ NothingElseChanges

end Percolator.Reward.Audit.StartEpoch
