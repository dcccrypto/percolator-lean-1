import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.TokenWords
import Percolator.Incentives.Records
import Percolator.IncentivesModule

/-!
# Percolator.Incentives.Audit.Vocabulary

The words the Incentives promises are written in.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

def CONFIG : UInt32 := 0x47434E49      -- "INCG"
def POOL : UInt32 := 0x50434E49        -- "INCP"
def CHECKPOINT : UInt32 := 0x4B434E49  -- "INCK"

def TARGET : UInt32 := 0x54434E49     -- "INCT"
def MARKER : UInt32 := 0x41434E49     -- "INCA"

/-- The epoch running at `slot`. -/
def epochAt (c : IncentiveConfig) (slot : UInt64) : Nat :=
  (slot.toNat - c.genesisSlot.toNat) / c.epochLenSlots.toNat

/-- What a weight pair takes of the reserve: the larger of the two while one is pending. -/
def reserved (active pending activate : UInt64) : Nat :=
  if activate ≠ 0 ∧ active < pending then pending.toNat else active.toNat

/-- The seed of a pool, "incp". -/
def seedPool : UInt32 := 0x70636E69

def FULL : Nat := 10000

/-- The tag of a config that is still being built, "INCB". No other instruction accepts it. -/
def BUILDING : UInt32 := 0x42434E49
/-- The seed of a target, "inct". -/
def seedTarget : UInt32 := 0x74636E69
/-- The seed of a checkpoint, "incc". -/
def seedCheckpoint : UInt32 := 0x63636E69

/-! The receipt belongs to another program: a vault receipt (kind 0) or a cross-margin buffer or bankruptcy buffer
    receipt (1, 2). -/

structure Receipt where
  target : Pubkey
  owner : Pubkey
  shares : Nat
  queued : Nat
  start : Nat

def receiptOf (kind : UInt8) (data : ByteArray) : Receipt :=
  { target := byteArrayReadPubkey data (if kind = 0 then 8 else 16)
    owner := byteArrayReadPubkey data (if kind = 0 then 40 else 48)
    shares := (byteArrayReadU64 data (if kind = 0 then 72 else 8)).toNat
    queued := (byteArrayReadU64 data 88).toNat
    start := (byteArrayReadU64 data 104).toNat }

/-- The config, the target and the receipt belong together, and the signer is the receipt's owner. -/
def ReceiptFits (cfg : AttemptAccount IncentiveConfig) (target : AttemptAccount IncentiveTarget)
    (receiptOwner : Pubkey) (receiptLamports : UInt64) (receiptData : ByteArray) (signer pid : Pubkey) : Prop :=
  let t := target.before
  IsRecord cfg.old pid IncentiveConfig.size CONFIG ∧ IsRecord target.old pid IncentiveTarget.size TARGET ∧
  t.cfg = cfg.key ∧ t.targetKind.toNat ≤ 2 ∧ receiptOwner = t.receiptProgram ∧ receiptLamports ≠ 0 ∧
  receiptData.size = (if t.targetKind = 0 then 152 else 128) ∧
  byteArrayReadU32 receiptData 0 = (if t.targetKind = 0 then 0x524C5650 else 0x52534E49) ∧
  (receiptOf t.targetKind receiptData).target = t.targetKey ∧
  signer = (receiptOf t.targetKind receiptData).owner

/-- The mint the schedule gives `epoch`, before the rate and the target's weight. -/
def scheduled (c : IncentiveConfig) (epoch : Nat) : Nat :=
  min c.terminalEpochMint.toNat (c.initEpochMint.toNat + epoch * c.rampStep.toNat)

/-- The value in force at `epoch`: `pending` once its activation epoch is reached. -/
def inForce (active pending activate : UInt64) (epoch : Nat) : UInt64 :=
  if activate ≠ 0 ∧ activate.toNat ≤ epoch then pending else active

/-- The seed of the mark of an applied proposal, "inca". -/
def seedMarker : UInt32 := 0x61636E69

/-- The last slot at which a passed proposal can be applied is the one before this. -/
def applyDeadline (c : IncentiveConfig) (p : GovProposal) : Nat :=
  p.votingEndSlot.toNat + (c.activationDelayEpochs.toNat + 2) * c.epochLenSlots.toNat

/-- A passed proposal of this distributor's governance, not expired. -/
def Passed (cfg : AttemptAccount IncentiveConfig) (prop : AttemptAccount GovProposal) (slot : UInt64) : Prop :=
  let c := cfg.before
  let p := prop.before
  prop.old.owner = c.govProgram ∧ prop.old.data.size = GovProposal.size.toNat ∧ prop.old.lamports ≠ 0 ∧
  p.magic = PROPOSAL ∧ p.realm = c.govRealm ∧ p.passed = PASSED ∧ slot.toNat < applyDeadline c p

/-- The seed of the mint authority, "incm". -/
def seedMint : UInt32 := 0x6D636E69

def epochStart (c : IncentiveConfig) (epoch : Nat) : Nat := c.genesisSlot.toNat + epoch * c.epochLenSlots.toNat

/-- Submissions for `epoch` close and claims open half an epoch after its end. -/
def claimOpen (c : IncentiveConfig) (epoch : Nat) : Nat := epochStart c (epoch + 1) + c.epochLenSlots.toNat / 2

end Percolator.Incentives
