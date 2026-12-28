import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedRecordForm
import LeanSVM.Verify.TypedMath

/-!
# Percolator.Governance.Impl.Layout

Constants, error codes, typed `svm_struct` account layouts, and pure majority/window
arithmetic for `Percolator.GovernanceModule` (`governance_module.so`).
Zero transitive imports of `Percolator.Core`.
-/
namespace Percolator.GovernanceModule

open LeanSVM
open LeanSVM.Verify

abbrev GOV_REALM_MAGIC  : UInt32 := 0x4C525647 -- "GVRL"
abbrev GOV_ESCROW_MAGIC : UInt32 := 0x53455647 -- "GVES"
abbrev GOV_PROP_MAGIC   : UInt32 := 0x50525647 -- "GVRP"
abbrev TAG_GOV_ESCROW   : UInt32 := 0x76766F67 -- "govv" (escrow authority seed)
abbrev TAG_GOV_VOTE     : UInt32 := 0x72766F67 -- "govr" (vote record seed)

namespace GErr
  def aliased       : UInt64 := 700
  def badMagic      : UInt64 := 701
  def realmMismatch : UInt64 := 702
  def mintMismatch  : UInt64 := 703
  def votingClosed  : UInt64 := 704
  def alreadyPassed : UInt64 := 705
  def noMajority    : UInt64 := 706
  def badOp         : UInt64 := 707
  def pdaMismatch   : UInt64 := 708
  def badParams     : UInt64 := 709
  def vaultMismatch : UInt64 := 710
  def notOwner      : UInt64 := 711
  def stillLocked   : UInt64 := 712
  def insufficient  : UInt64 := 713
end GErr

/-- Realm root (`88` bytes). Every field except `nextProposalId` is frozen at `InitGovRealm`. -/
svm_struct GovRealm where
  magic             : u32    @ 0
  escAuthBump       : u8     @ 4
  mint              : pubkey @ 8
  votingPeriodSlots : u64    @ 40
  nextProposalId    : u64    @ 48
  escrowVault       : pubkey @ 56

/-- Owner-bound escrow ledger entry (`88` bytes). Only `owner` can withdraw, and only after `unlockSlot`. -/
svm_struct VoteEscrow where
  magic      : u32    @ 0
  realm      : pubkey @ 8
  owner      : pubkey @ 40
  amount     : u64    @ 72
  unlockSlot : u64    @ 80

/-- What a proposal does when it passes (`actionKind`). `IncentivesModule` applies the first three; a veto acts inside
Governance. There is no other kind, and this is the one list of them. -/
def ADD_TARGET : UInt8 := 0
def SET_WEIGHT : UInt8 := 1
def SET_RATE : UInt8 := 2
def VETO : UInt8 := 3

/-- Proposal (`144` bytes). This is the canonical layout that `IncentivesModule` reads directly.
    `actionKind`: one of the four above.
    `passed`: `0 = open`, `1 = passed`, `2 = vetoed`.
    `newValue`: in a veto, the `proposalId` of the proposal that it is against. -/
svm_struct GovProposal where
  magic          : u32    @ 0
  passed         : u8     @ 4
  actionKind     : u8     @ 5
  targetKind     : u8     @ 6
  realm          : pubkey @ 8
  proposalId     : u64    @ 40
  targetKey      : pubkey @ 48
  receiptProgram : pubkey @ 80
  newValue       : u64    @ 112
  votingEndSlot  : u64    @ 120
  snapshotSupply : u64    @ 128
  yesVotes       : u64    @ 136

/-- That it exists says that the vote was cast (`112` bytes), at the one address of proposal and voter. -/
svm_struct VoteRecord marker "GVVT" error GErr.badMagic where
  | proposalId : u64
  | proposal   : pubkey
  | voter      : pubkey
  | realm      : pubkey

/-- Strict coin-weighted majority `2 * yes > max(snapshot, live)`, evaluated as `yes > max / 2`
    so that no `u64` product can overflow. -/
@[inline] def strictMajority (yes snapshot live : UInt64) : Bool :=
  yes > maxU64 snapshot live / 2

/-- Strict coin-weighted veto majority: strictly `> 50%` of `max(snapshot, live)` AND strictly
    more votes than `origYes`, the original proposal's votes (scaled down by the caller after burns),
    capped at `sup - 1` so even a 100%
    unanimous proposal can still be vetoed by a 100% unanimous veto if a bug is discovered. -/
@[inline] def strictVetoMajority (vetoYes snapshot live origYes : UInt64) : Bool :=
  let sup := maxU64 snapshot live
  let cap := if sup > 0 then sup - 1 else 0
  let floor := maxU64 (sup / 2) (minU64 origYes cap)
  sup > 0 && vetoYes > floor

end Percolator.GovernanceModule
