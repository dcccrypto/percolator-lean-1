import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry
import Percolator.Reward.Records
import Percolator.Records

/-!
# Percolator.Reward.Impl.StartEpoch

Op 1 `StartEpoch`, as one declared handler. The market's accrued rewards are booked from the number that the
`ClaimReward` call names, so nothing is measured after the call. The call is the last step.
-/

namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator Percolator.Reward
open LeanSVM.Verify (Query Pubkey splTokenProgId)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslMultiWrite

accounts Start := config, epoch, dex, market, authority, quoteMint, dexVault, quoteVault, token, core

structure StartRead where
  /-- What the market has accrued for this config: claimed now. Zero if the market is no longer this config's. -/
  claim : UInt64
  /-- The market is resolved, or no longer this config's: nothing more will accrue. -/
  over : Bool
  rollover : UInt64
  minBatch : UInt64
  rate : UInt64
  slots : UInt64
  previous : UInt64
  configKey : Pubkey
  epochKey : Pubkey

structure MarketRead where
  accrued : UInt64
  over : Bool

structure StartPlan where
  pot : UInt64
  rest : UInt64
  virtBids : UInt64
  epochId : UInt64
  endSlot : UInt64

open Start LeanSVM.Verify.Query in
/-- What the market owes this config, and whether it is over. A closed or re-created market is over and owes nothing. -/
@[inline] def marketRead : Query (Fin 10) 1 MarketRead := do
  let ours ← same (.owner market) (.account core)
  let full := (← size market) == Percolator.Rec.Market.size
  let live ← branch (ours && full)
    (do
      let magic ← tag market (0 : UInt64)
      let sameDex ← same (.field market Percolator.Rec.Market.dexOff) (.account dex)
      let id ← word market Percolator.Rec.Market.marketIdOff
      let mine ← word config Rec.Reward.marketIdOff
      let recipient ← same (.field market Percolator.Rec.Market.rewardRecipientOff) (.account authority)
      return magic == MAGIC_MARKET && sameDex && id == mine && recipient)
    (return false)
  let accrued ← branch live (word market Percolator.Rec.Market.rewardAccruedOff) (return 0)
  let over ← branch live (do return (← byte market Percolator.Rec.Market.statusOff) == STATUS_RESOLVED) (return true)
  return { accrued, over }

open Start LeanSVM.Verify.Query in
@[inline] def startRead : Query (Fin 10) 1 StartRead := do
  check ((← word config Rec.Reward.activeQuoteOff) == 0) RErr.epochActive
  check (← same (.account core) (.field config Rec.Reward.percProgOff)) RErr.progMismatch
  check (← same (.account dex) (.field config Rec.Reward.dexOff)) RErr.dexMismatch
  check (← same (.account market) (.field config Rec.Reward.marketOff)) RErr.mktMismatch
  check (← same (.account quoteMint) (.field config Rec.Reward.quoteMintOff)) RErr.mintMismatch
  check (← same (.account quoteVault) (.field config Rec.Reward.quoteVaultOff)) RErr.vaultMismatch
  check (LeanSVM.Verify.DslArith.pubkeyEq4 (← readKey token) splTokenProgId) PErr.invalidTokenProg
  check (← same (.field quoteVault 32) (.account authority)) RErr.recipientBad
  -- the Core gets the authority's signature, and the authority owns the escrow: the Core must not get the escrow
  check (!(← same (.account dexVault) (.field config Rec.Reward.targetEscrowOff))) RErr.vaultMismatch
  let m ← marketRead
  return { claim := m.accrued, over := m.over
           rollover := ← word config Rec.Reward.rolloverOff
           minBatch := ← word config Rec.Reward.minBatchOff
           rate := ← word config Rec.Reward.rateOff
           slots := ← word config Rec.Reward.epochSlotsOff
           previous := ← word config Rec.Reward.activeEpochIdOff
           configKey := ← readKey config
           epochKey := ← readKey epoch }

open LeanSVM.Verify.Query in
/-- The pot is all there is, unless the reserve bid for it would pass `MAX_VIRT_BIDS`: the excess waits for a later
    epoch. A market that is over gives its last small pot to the first bid. -/
@[inline] def startPlan (a : StartRead) (slot : UInt64) : Scalar StartPlan := do
  let total ← Scalar.add a.rollover a.claim
  Scalar.require (total > 0 && (total >= a.minBatch || a.over)) RErr.belowMinBatch
  let dust := a.over && (total < a.minBatch || total == 1)
  let cap ← Scalar.ite (dust || a.rate < 250000) (Scalar.pure total) (Scalar.mulDiv MAX_VIRT_BIDS 1000000 a.rate)
  let pot ← Scalar.min total cap
  Scalar.require (pot > 0) PErr.invalidParams
  let floor ← Scalar.mulDiv pot a.rate 1000000
  let virtBids := if dust then 0 else if floor * 1000000 == pot * a.rate then floor else floor + 1
  let endSlot ← Scalar.add slot a.slots
  let epochId ← Scalar.add a.previous 1
  return { pot, rest := total - pot, virtBids, epochId, endSlot }

@[inline] def startConfigWrites (a : StartRead) (b : StartPlan) : Writes :=
  .putPubkey Rec.Reward.activeEpochAccOff a.epochKey <| .put Rec.Reward.activeEpochIdOff b.epochId <|
  .put Rec.Reward.activeQuoteOff b.pot <| .put Rec.Reward.rolloverOff b.rest .nil

/-- The epoch record, written whole: every word of its 96 bytes. -/
@[inline] def startEpochWrites (a : StartRead) (slot : UInt64) (b : StartPlan) : Writes :=
  .put 0 MAGIC_EPOCH.toUInt64 <| .putPubkey Rec.Epoch.cfgOff a.configKey <|
  .put Rec.Epoch.epochIdOff b.epochId <| .put Rec.Epoch.potOff b.pot <| .put Rec.Epoch.virtBidsOff b.virtBids <|
  .put Rec.Epoch.totalBidsOff 0 <| .put Rec.Epoch.quotePaidOff 0 <| .put Rec.Epoch.startSlotOff slot <|
  .put Rec.Epoch.endSlotOff b.endSlot .nil

/-- The reward authority `["rewm", config]`, at the bump the config stores. It owns the quote vault. -/
def startAuthority : PdaCheck (Fin 10) :=
  { tag := TAG_REW_AUTH, seed1 := .account Start.config, account := Start.authority }

open Start in
/-- `ClaimReward(claim)` on the config's core program, signed by the reward authority. -/
@[inline] def claimCall : BoundCpiSpecExt (Fin 10) StartRead StartPlan :=
  .unsigned (.field config Rec.Reward.percProgOff) core 544 16
    (fun a _ _ => IxBytes.u8 IxOp.claimReward (IxBytes.u64 a.claim IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons dex false false <| BoundEntries.cons market true false <|
      -- read-only: Core must not be able to put anything, a multisig above all, at the authority address
      BoundEntries.cons authority false true <| BoundEntries.cons quoteVault true false <|
      BoundEntries.cons quoteMint false false <| BoundEntries.cons dexVault true false <|
      BoundEntries.cons token false false BoundEntries.nil)

open Start in
/-- Op 1 (`StartEpoch`), open to anyone. Ix data: `[1]`. After the writes it claims what the market owes, if
    anything. -/
@[inline] def startEpoch (signer : PdaSigner (Fin 10)) (_now : UInt64) :
    LeanSVM.Verify.Handler 2 (Fin 10) 1 StartRead StartPlan where
  targets := fun i => if i = 0 then config else epoch
  specs := [
    (config, { writable := true, owner := .program, minSize := Rec.Reward.size, exactSize := some Rec.Reward.size,
               tag := some (0, MAGIC_REWARD), errTag := PErr.invalidMagic }),
    (epoch, { signer := true, writable := true, owner := .program, minSize := Rec.Epoch.size,
              exactSize := some Rec.Epoch.size, tag := some (0, 0), errTag := Err.accountAlreadyInitialized }),
    (quoteVault, { writable := true, owner := .account token, minSize := 165 })]
  distinct := [(config, epoch)]
  errAlias := PErr.aliasedAccounts
  read := startRead
  compute := startPlan
  fields := fun i a slot b => if i = 0 then startConfigWrites a b else startEpochWrites a slot b
  after := fun a slot b p => do
    if a.claim != 0 then claimCall.toAfterSigned signer a slot b p
  event := fun _ _ b => ⟨EVT_EPOCH_START, b.epochId, b.pot, b.virtBids, b.endSlot⟩

end Percolator.Reward.Handlers
