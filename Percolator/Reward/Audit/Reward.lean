import Percolator.Reward.Impl.RewardModule
import Percolator.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Reward.Audit.Reward

What the reward module promises its users, stated over the deployed program
`Percolator.RewardModule.dispatch` run as one transaction (`executeChainTxn`), plus one
concrete witness per promise.

Every promise below holds for ANY behaviour of the programs the module calls (the SPL token
program, Token-2022, Percolator's `ClaimReward`): the statements only use checks the module makes
before it calls out, so `cpiH` is universally quantified.

## Named trust assumptions
- **Clock:** the runtime's Clock sysvar supplies the transaction slot `c.slot`.
- **Token program:** none of these promises rests on it (all are before or independent of the
  transfer / burn call).
-/
namespace Percolator.Reward.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule

/-! ### Running the deployed program -/

/-- The module's dispatch on transaction `(c, ms, sg, ix)` with CPI behaviour `cpiH`. -/
abbrev rewardRun (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpiH : VerifyCpiHandler) : SvmStep Unit :=
  Percolator.RewardModule.dispatch ACC_MEM_LO { serializeTx c ms sg ix pid with cpiHandler := cpiH }

/-- The transaction succeeds under CPI behaviour `cpiH`. -/
abbrev rewardOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpiH : VerifyCpiHandler) : Bool :=
  Contract.succeeded (rewardRun c pid ms sg ix cpiH)

/-- The chain after the transaction (default SPL token model). -/
abbrev runReward (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.RewardModule.dispatch ms sg ix

/-! ### The three account types, decoded -/

/-- `RewardCfg` (408 bytes), the per-market config. -/
structure CfgView where
  magic          : UInt32
  quoteMint      : Pubkey
  quoteVault     : Pubkey
  targetMint     : Pubkey
  targetEscrow   : Pubkey
  targetTokProg  : Pubkey
  activeEpochAcc : Pubkey
  activeQuote    : UInt64
  deriving DecidableEq, Repr

def readCfg (b : ByteArray) : CfgView where
  magic          := byteArrayReadU32 b RewOff.magic.toNat
  quoteMint      := byteArrayReadPubkey b RewOff.quoteMint.toNat
  quoteVault     := byteArrayReadPubkey b RewOff.quoteVault.toNat
  targetMint     := byteArrayReadPubkey b RewOff.targetMint.toNat
  targetEscrow   := byteArrayReadPubkey b RewOff.targetEscrow.toNat
  targetTokProg  := byteArrayReadPubkey b RewOff.targetTokProg.toNat
  activeEpochAcc := byteArrayReadPubkey b RewOff.activeEpochAcc.toNat
  activeQuote    := byteArrayReadU64 b RewOff.activeQuote.toNat

/-- `EpochState` (112 bytes), one batch auction. -/
structure EpochView where
  magic   : UInt32
  settled : UInt8
  cfg     : Pubkey
  epochId : UInt64
  endSlot : UInt64
  deriving DecidableEq, Repr

def readEpoch (b : ByteArray) : EpochView where
  magic   := byteArrayReadU32 b EpochOff.magic.toNat
  settled := byteArrayRead b EpochOff.settled.toNat
  cfg     := byteArrayReadPubkey b EpochOff.cfg.toNat
  epochId := byteArrayReadU64 b EpochOff.epochId.toNat
  endSlot := byteArrayReadU64 b EpochOff.endSlot.toNat

/-- `BidReceipt` (120 bytes), one bidder's committed amount in one epoch. -/
structure BidView where
  magic    : UInt32
  cfg      : Pubkey
  epochAcc : Pubkey
  bidder   : Pubkey
  epochId  : UInt64
  deriving DecidableEq, Repr

def readBid (b : ByteArray) : BidView where
  magic    := byteArrayReadU32 b BidOff.magic.toNat
  cfg      := byteArrayReadPubkey b BidOff.cfg.toNat
  epochAcc := byteArrayReadPubkey b BidOff.epochAcc.toNat
  bidder   := byteArrayReadPubkey b BidOff.bidder.toNat
  epochId  := byteArrayReadU64 b BidOff.epochId.toNat

/-- `cfg` is a live config of this program. -/
def LiveCfg (c : Chain) (pid : Pubkey) (cfg : Pubkey) : Prop :=
  (c.acctOrEmpty cfg).owner = pid ∧ (c.acctOrEmpty cfg).data.size = RewOff.size.toNat ∧
    (readCfg (c.acctOrEmpty cfg).data).magic = MAGIC_REWARD

/-- `ep` is a live epoch of this program belonging to config `cfg`. -/
def LiveEpoch (c : Chain) (pid : Pubkey) (cfg ep : Pubkey) : Prop :=
  (c.acctOrEmpty ep).owner = pid ∧ (c.acctOrEmpty ep).data.size = EpochOff.size.toNat ∧
    (readEpoch (c.acctOrEmpty ep).data).magic = MAGIC_EPOCH ∧ (readEpoch (c.acctOrEmpty ep).data).cfg = cfg

/-! ### Promise 1: a claim is paid only to the receipt's own bidder (Op 4 `ClaimQuote`) -/

/-- Any successful `ClaimQuote`, whatever the token program does, was signed by the bidder recorded in
    the receipt, for that receipt's own config and epoch, after the epoch settled, and pays from the
    config's own quote vault and mint. -/
def ClaimQuoteOwnerOnly : Prop :=
  ∀ c pid ms sg ix cpiH,
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 4 →
    rewardOk c pid ms sg ix cpiH = true →
    ∃ cfg ep rec bidder auth qVault bqTok qMint qTokProg rest,
      ms = cfg :: ep :: rec :: bidder :: auth :: qVault :: bqTok :: qMint :: qTokProg :: rest ∧
      let r := readBid (c.acctOrEmpty rec.key).data
      let cf := readCfg (c.acctOrEmpty cfg.key).data
      bidder.key ∈ sg ∧
      LiveCfg c pid cfg.key ∧ LiveEpoch c pid cfg.key ep.key ∧
      (readEpoch (c.acctOrEmpty ep.key).data).settled = 1 ∧
      (c.acctOrEmpty rec.key).owner = pid ∧ r.magic = MAGIC_BID ∧
      r.bidder = bidder.key ∧ r.cfg = cfg.key ∧ r.epochAcc = ep.key ∧
      r.epochId = (readEpoch (c.acctOrEmpty ep.key).data).epochId ∧
      qVault.key = cf.quoteVault ∧ qMint.key = cf.quoteMint

/-! ### Promise 2: nobody else can claim (Op 4) -/

/-- A `ClaimQuote` whose bidder did not sign, or that names a receipt recorded for another bidder,
    or a receipt that is not a live bid (already claimed / closed), fails and changes nothing. -/
def ClaimQuoteRejectsUnauthorized : Prop :=
  ∀ c pid cfg ep rec bidder rest sg ix,
    let ms := cfg :: ep :: rec :: bidder :: rest
    let r := readBid (c.acctOrEmpty rec.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 4 →
    (bidder.key ∉ sg ∨ r.bidder ≠ bidder.key ∨ r.magic ≠ MAGIC_BID) →
    (∀ cpiH, rewardOk c pid ms sg ix cpiH = false) ∧ (runReward c pid ms sg ix).accts = c.accts

/-! ### Promise 3: bids only go into the open epoch, before it ends (Op 2 `SubmitBid`) -/

/-- Any successful `SubmitBid` was signed by the bidder, targets the config's active, unsettled epoch
    strictly before its end slot, moves tokens only into the config's escrow with the config's mint
    and token program, and adds to an existing receipt only if that receipt is the same bidder's
    receipt for the same epoch (a fresh receipt must sign its own creation). -/
def SubmitBidOpenEpochOnly : Prop :=
  ∀ c pid ms sg ix cpiH,
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 2 →
    rewardOk c pid ms sg ix cpiH = true →
    ∃ cfg ep rec bidder bTok escrow mint tokProg rest,
      ms = cfg :: ep :: rec :: bidder :: bTok :: escrow :: mint :: tokProg :: rest ∧
      let cf := readCfg (c.acctOrEmpty cfg.key).data
      let e := readEpoch (c.acctOrEmpty ep.key).data
      let r := readBid (c.acctOrEmpty rec.key).data
      bidder.key ∈ sg ∧
      LiveCfg c pid cfg.key ∧ LiveEpoch c pid cfg.key ep.key ∧
      ep.key = cf.activeEpochAcc ∧ 0 < cf.activeQuote ∧ e.settled = 0 ∧ c.slot < e.endSlot ∧
      escrow.key = cf.targetEscrow ∧ mint.key = cf.targetMint ∧ tokProg.key = cf.targetTokProg ∧
      bTok.key ≠ escrow.key ∧
      (c.acctOrEmpty rec.key).owner = pid ∧
      (r.magic = 0 → rec.key ∈ sg) ∧
      (r.magic ≠ 0 → r.magic = MAGIC_BID ∧ r.bidder = bidder.key ∧ r.cfg = cfg.key ∧
        r.epochAcc = ep.key ∧ r.epochId = e.epochId)

/-! ### Promise 4: an epoch settles once, and only after it ends (Op 3 `SettleEpoch`) -/

/-- Any successful `SettleEpoch` acted on the config's active, unsettled epoch at or after its end
    slot, and burns from the config's own escrow, mint and token program. -/
def SettleEpochAfterEndOnly : Prop :=
  ∀ c pid ms sg ix cpiH,
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 3 →
    rewardOk c pid ms sg ix cpiH = true →
    ∃ cfg ep auth escrow mint tokProg rest,
      ms = cfg :: ep :: auth :: escrow :: mint :: tokProg :: rest ∧
      let cf := readCfg (c.acctOrEmpty cfg.key).data
      let e := readEpoch (c.acctOrEmpty ep.key).data
      LiveCfg c pid cfg.key ∧ LiveEpoch c pid cfg.key ep.key ∧
      ep.key = cf.activeEpochAcc ∧ 0 < cf.activeQuote ∧ e.settled = 0 ∧ e.endSlot ≤ c.slot ∧
      escrow.key = cf.targetEscrow ∧ mint.key = cf.targetMint ∧ tokProg.key = cf.targetTokProg

/-! ### Promise 5: an unsigned bid, or a bid into an ended or settled epoch, fails (Op 2) -/

/-- A `SubmitBid` the bidder did not sign, or sent at or after the epoch's end slot, or into a settled
    epoch, fails under every token program and changes nothing. -/
def SubmitBidRejectsUnsignedOrClosed : Prop :=
  ∀ c pid cfg ep rec bidder rest sg ix,
    let ms := cfg :: ep :: rec :: bidder :: rest
    let e := readEpoch (c.acctOrEmpty ep.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 2 →
    (bidder.key ∉ sg ∨ e.endSlot ≤ c.slot ∨ e.settled ≠ 0) →
    (∀ cpiH, rewardOk c pid ms sg ix cpiH = false) ∧ (runReward c pid ms sg ix).accts = c.accts

/-! ### Promise 6: settling before the end slot fails (Op 3) -/

/-- A `SettleEpoch` sent before the epoch's end slot fails under every token program and changes
    nothing. -/
def SettleEpochRejectsEarly : Prop :=
  ∀ c pid cfg ep rest sg ix,
    let ms := cfg :: ep :: rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 3 →
    c.slot < (readEpoch (c.acctOrEmpty ep.key).data).endSlot →
    (∀ cpiH, rewardOk c pid ms sg ix cpiH = false) ∧ (runReward c pid ms sg ix).accts = c.accts

/-! ### Non-vacuity: each promise's premise is met by a concrete transaction -/

/-- A real `ClaimQuote` succeeds (so Promise 1 is not vacuous). -/
def ClaimQuoteOwnerOnlyNV : Prop :=
  ∃ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 4 ∧
    rewardOk c pid ms sg ix defaultCpiHandler = true

/-- The same claim fails unsigned and succeeds signed (Promise 2 rejects a claim that would
    otherwise pass). -/
def ClaimQuoteRejectsUnauthorizedNV : Prop :=
  ∃ c pid cfg ep rec bidder rest ix,
    let ms := cfg :: ep :: rec :: bidder :: rest
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [bidder.key] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 4 ∧
    (readBid (c.acctOrEmpty rec.key).data).bidder = bidder.key ∧
    rewardOk c pid ms [] ix defaultCpiHandler = false ∧
    rewardOk c pid ms [bidder.key] ix defaultCpiHandler = true

/-- A real `SubmitBid` succeeds. -/
def SubmitBidOpenEpochOnlyNV : Prop :=
  ∃ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧
    rewardOk c pid ms sg ix defaultCpiHandler = true

/-- A real `SettleEpoch` succeeds. -/
def SettleEpochAfterEndOnlyNV : Prop :=
  ∃ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 3 ∧
    rewardOk c pid ms sg ix defaultCpiHandler = true

/-- The same bid fails without the bidder's signature and succeeds with it. -/
def SubmitBidRejectsUnsignedOrClosedNV : Prop :=
  ∃ c pid cfg ep rec bidder rest sg ix,
    let ms := cfg :: ep :: rec :: bidder :: rest
    LocalTxSetup c ms sg ix pid ∧ LocalTxSetup c ms (bidder.key :: sg) ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ bidder.key ∉ sg ∧
    rewardOk c pid ms sg ix defaultCpiHandler = false ∧
    rewardOk c pid ms (bidder.key :: sg) ix defaultCpiHandler = true

/-- The same settle fails one slot before the end slot and succeeds at it. -/
def SettleEpochRejectsEarlyNV : Prop :=
  ∃ c pid cfg ep rest sg ix,
    let ms := cfg :: ep :: rest
    let c' := { c with slot := (readEpoch (c.acctOrEmpty ep.key).data).endSlot }
    LocalTxSetup c ms sg ix pid ∧ LocalTxSetup c' ms sg ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 3 ∧ c.slot < (readEpoch (c.acctOrEmpty ep.key).data).endSlot ∧
    rewardOk c pid ms sg ix defaultCpiHandler = false ∧
    rewardOk c' pid ms sg ix defaultCpiHandler = true

/-! ### All promises -/

def AllPromises : Prop :=
  ClaimQuoteOwnerOnly ∧ ClaimQuoteOwnerOnlyNV ∧
  ClaimQuoteRejectsUnauthorized ∧ ClaimQuoteRejectsUnauthorizedNV ∧
  SubmitBidOpenEpochOnly ∧ SubmitBidOpenEpochOnlyNV ∧
  SettleEpochAfterEndOnly ∧ SettleEpochAfterEndOnlyNV ∧
  SubmitBidRejectsUnsignedOrClosed ∧ SubmitBidRejectsUnsignedOrClosedNV ∧
  SettleEpochRejectsEarly ∧ SettleEpochRejectsEarlyNV

end Percolator.Reward.Audit
