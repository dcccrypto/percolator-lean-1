import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.ConstructiveChainAuto
import Percolator.GovernanceModule

/-!
# Example calls of the Governance program

Accounts, account lists and instruction data for every operation, with spot checks that run the compiled entry point.
What the program promises is in `Percolator/Governance/Audit`; the proofs use these accounts for their examples.
-/
namespace Percolator.Governance.Abi

open LeanSVM
open LeanSVM.Svm.WitnessKit
open LeanSVM.Verify (Pubkey Chain ChainAcct TxAccMeta ACC_MEM_LO serializeTx splTokenProgId systemProgId)
open Percolator.GovernanceModule

/-! ### Account lists and instruction data -/

def lockVoteMetas (realm escrow voter voterTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [⟨realm, false⟩, ⟨escrow, true⟩, ⟨voter, false⟩, ⟨voterTok, true⟩,
   ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩]

def lockVoteIx (amount : UInt64) : ByteArray :=
  ByteArray.mk (#[(1 : UInt8)] ++ u64ToLeBytes amount)

def unlockVoteMetas (realm escrow owner ownerTok mint vault escAuth : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [⟨realm, false⟩, ⟨escrow, true⟩, ⟨owner, false⟩, ⟨ownerTok, true⟩,
   ⟨mint, false⟩, ⟨vault, true⟩, ⟨escAuth, false⟩, ⟨tokProg, false⟩]

def unlockVoteIx (amount : UInt64) : ByteArray :=
  ByteArray.mk (#[(2 : UInt8)] ++ u64ToLeBytes amount)

def createProposalMetas (realm prop mint : Pubkey) : List TxAccMeta :=
  [⟨realm, true⟩, ⟨prop, true⟩, ⟨mint, false⟩]

def createProposalIx (actionKind targetKind : UInt8) (newValue : UInt64)
    (targetKey receiptProg : Pubkey) : ByteArray :=
  ByteArray.mk (#[(3 : UInt8), actionKind, targetKind] ++
    u64ToLeBytes newValue ++
    pubkeyToBytes targetKey ++
    pubkeyToBytes receiptProg)

def castVoteMetas (prop escrow voteRec voter : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨escrow, true⟩, ⟨voteRec, true⟩, ⟨voter, true⟩, ⟨systemProgId, false⟩]

def castVoteIx : ByteArray := ByteArray.mk #[4]

def closeVoteRecordMetas (voteRec prop voter : Pubkey) : List TxAccMeta :=
  [⟨voteRec, true⟩, ⟨prop, false⟩, ⟨voter, true⟩]

def closeVoteRecordIx : ByteArray := ByteArray.mk #[7]

def finalizeProposalMetas (prop realm mint : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨realm, false⟩, ⟨mint, false⟩]

def finalizeProposalIx : ByteArray := ByteArray.mk #[5]

def closeVoteEscrowMetas (escrow owner : Pubkey) : List TxAccMeta :=
  [⟨escrow, true⟩, ⟨owner, true⟩]

def closeVoteEscrowIx : ByteArray := ByteArray.mk #[6]

def closeProposalMetas (prop realm dest : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨realm, false⟩, ⟨dest, true⟩]

def closeProposalIx : ByteArray := ByteArray.mk #[8]

def vetoProposalMetas (vetoProp origProp realm mint : Pubkey) : List TxAccMeta :=
  [⟨vetoProp, true⟩, ⟨origProp, true⟩, ⟨realm, false⟩, ⟨mint, false⟩]

def vetoProposalIx : ByteArray := ByteArray.mk #[9]

/-! ### Canonical Fixture Keys (Including Real Off-Curve SHA-256/Ed25519 PDA `abiEscAuthKey`) -/

abbrev abiGovPid     : Pubkey :=
  ⟨0x474f5650524f4701, 0x0203040506070809, 0x1112131415161718, 0x2122232425262728⟩
abbrev abiRealmKey   : Pubkey := ⟨101, 102, 103, 104⟩
abbrev abiMintKey    : Pubkey := ⟨105, 106, 107, 108⟩
abbrev abiVaultKey   : Pubkey := ⟨109, 110, 111, 112⟩
abbrev abiPropKey    : Pubkey := ⟨113, 114, 115, 116⟩
abbrev abiVetoKey    : Pubkey := ⟨117, 118, 119, 120⟩
abbrev abiEscrowKey  : Pubkey := ⟨121, 122, 123, 124⟩
abbrev abiOwnerKey   : Pubkey := ⟨125, 126, 127, 128⟩
abbrev abiOwnTokKey  : Pubkey := ⟨129, 130, 131, 132⟩
abbrev abiOtherKey   : Pubkey := ⟨133, 134, 135, 136⟩
/-- Canonical off-curve PDA for `["govv", abiRealmKey, 255]` under `abiGovPid`. -/
abbrev abiEscAuthKey : Pubkey :=
  ⟨0x88e783d430a6142c, 0x596b24d38f6c43a7, 0xeb4e6fda783442f0, 0x1831fb834f77bd9e⟩
abbrev abiEscBump    : UInt8 := 255

/-! ### Fast `WitnessKit` Account Builders (`O(|fields|)`) -/

def mkFreshRealmAcct : ChainAcct :=
  ⟨abiRealmKey, abiGovPid, 1_000_000, mkZeroBytes GovRealm.size.toNat, false⟩

def mkRealmAcct (period : UInt64) (bump : UInt8 := abiEscBump) (nextId : UInt64 := 0) :
    ChainAcct :=
  let data := patchFieldList GovRealm.size.toNat
    [ (GovRealm.magicOff.toNat, u32ToLeBytes GOV_REALM_MAGIC)
    , (GovRealm.escAuthBumpOff.toNat, [bump])
    , (GovRealm.mintOff.toNat, pubkeyToBytes abiMintKey)
    , (GovRealm.votingPeriodSlotsOff.toNat, u64ToLeBytes period)
    , (GovRealm.nextProposalIdOff.toNat, u64ToLeBytes nextId)
    , (GovRealm.escrowVaultOff.toNat, pubkeyToBytes abiVaultKey) ]
  ⟨abiRealmKey, abiGovPid, 1_000_000, data, false⟩

def mkProposalAcct (key : Pubkey) (passed actionKind targetKind : UInt8)
    (propId : UInt64) (targetKey : Pubkey) (endSlot snapSupply yesVotes : UInt64) (newValue : UInt64 := 0) :
    ChainAcct :=
  let data := patchFieldList GovProposal.size.toNat
    [ (GovProposal.magicOff.toNat, u32ToLeBytes GOV_PROP_MAGIC)
    , (GovProposal.passedOff.toNat, [passed, actionKind, targetKind])
    , (GovProposal.realmOff.toNat, pubkeyToBytes abiRealmKey)
    , (GovProposal.proposalIdOff.toNat, u64ToLeBytes propId)
    , (GovProposal.targetKeyOff.toNat, pubkeyToBytes targetKey)
    , (GovProposal.newValueOff.toNat, u64ToLeBytes newValue)
    , (GovProposal.votingEndSlotOff.toNat, u64ToLeBytes endSlot)
    , (GovProposal.snapshotSupplyOff.toNat, u64ToLeBytes snapSupply)
    , (GovProposal.yesVotesOff.toNat, u64ToLeBytes yesVotes) ]
  ⟨key, abiGovPid, 1_000_000, data, false⟩

def mkEscrowAcct (owner : Pubkey) (amount unlockSlot : UInt64) : ChainAcct :=
  let data := patchFieldList VoteEscrow.size.toNat
    [ (VoteEscrow.magicOff.toNat, u32ToLeBytes GOV_ESCROW_MAGIC)
    , (VoteEscrow.realmOff.toNat, pubkeyToBytes abiRealmKey)
    , (VoteEscrow.ownerOff.toNat, pubkeyToBytes owner)
    , (VoteEscrow.amountOff.toNat, u64ToLeBytes amount)
    , (VoteEscrow.unlockSlotOff.toNat, u64ToLeBytes unlockSlot) ]
  ⟨abiEscrowKey, abiGovPid, 1_000_000, data, false⟩

def mkMintAcct (supply : UInt64) (decimals : UInt8 := 6) : ChainAcct :=
  let data := patchFieldList 82
    [ (36, u64ToLeBytes supply)
    , (44, [decimals, 1]) ]
  ⟨abiMintKey, splTokenProgId, 1_000_000, data, false⟩

def mkSplTokAcct (key owner : Pubkey) (amt : UInt64) : ChainAcct :=
  let data := patchFieldList 165
    [ (0, pubkeyToBytes abiMintKey)
    , (32, pubkeyToBytes owner)
    , (64, u64ToLeBytes amt)
    , (108, [1]) ]
  ⟨key, splTokenProgId, 1_000_000, data, false⟩

def abiOtherAcct : ChainAcct :=
  ⟨abiOtherKey, systemProgId, 500_000, mkZeroBytes 16, false⟩

def abiOwnerAcct : ChainAcct :=
  ⟨abiOwnerKey, systemProgId, 1_000_000, mkZeroBytes 0, false⟩

def abiEscAuthAcct : ChainAcct :=
  ⟨abiEscAuthKey, systemProgId, 0, mkZeroBytes 0, false⟩

def abiSplProgAcct : ChainAcct :=
  ⟨splTokenProgId, systemProgId, 1, mkZeroBytes 0, true⟩

/-! ### Running the entry point -/

def runGovEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : UInt64 :=
  (GovernanceModule.entrypoint ACC_MEM_LO (serializeTx c ms sg ix abiGovPid)).1

/-- The chain after a transaction with this one instruction. -/
def after (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Chain :=
  LeanSVM.Verify.executeChainTxn c abiGovPid GovernanceModule.dispatch ms sg ix

/-! ### Fixture Chains: Op 5, Op 9, and Op 2 (`UnlockVoteCoins`) -/

def finalizePassChain : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiMintKey, mkMintAcct 1000)
    , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 500)
    , (abiEscrowKey, mkEscrowAcct abiOwnerKey 500 100)
    , (abiOtherKey, abiOtherAcct) ]
    120

/-- An unused proposal account, a realm and its mint. -/
def proposeChain : Chain :=
  mkChain
    [ (abiPropKey, ⟨abiPropKey, abiGovPid, 1_000_000, mkZeroBytes GovProposal.size.toNat, false⟩)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiMintKey, mkMintAcct 1000) ]
    120

def proposeMs : List TxAccMeta := createProposalMetas abiRealmKey abiPropKey abiMintKey
def proposeIx : ByteArray := createProposalIx 1 2 77 abiOtherKey abiOwnerKey

#guard runGovEntry proposeChain proposeMs [abiPropKey] proposeIx == 0
#guard runGovEntry proposeChain proposeMs [] proposeIx == Err.missingRequiredSignature
#guard runGovEntry proposeChain proposeMs [abiPropKey] (createProposalIx VETO 2 77 abiOtherKey abiOwnerKey) == 0
#guard runGovEntry proposeChain proposeMs [abiPropKey] (createProposalIx 4 2 77 abiOtherKey abiOwnerKey) ==
  GErr.badParams

def finalizeNoMajChain : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 500)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiMintKey, mkMintAcct 1000) ]
    120

def finalizeLateChain : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiMintKey, mkMintAcct 1000) ]
    150

def finalizeVetoKindChain : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey 0 3 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiMintKey, mkMintAcct 1000) ]
    120

def vetoPassChain : Chain :=
  mkChain
    [ (abiVetoKey, mkProposalAcct abiVetoKey 0 3 0 2 abiPropKey 110 1000 700 1)
    , (abiPropKey, mkProposalAcct abiPropKey 1 0 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 2)
    , (abiMintKey, mkMintAcct 1000)
    , (abiOtherKey, abiOtherAcct) ]
    130

def vetoLowVotesChain : Chain :=
  mkChain
    [ (abiVetoKey, mkProposalAcct abiVetoKey 0 3 0 2 abiPropKey 110 1000 600 1)
    , (abiPropKey, mkProposalAcct abiPropKey 1 0 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 2)
    , (abiMintKey, mkMintAcct 1000) ]
    130

/-- A veto against proposal `number`, at an address that holds proposal 5 now. -/
def vetoNumberChain (number : UInt64) : Chain :=
  mkChain
    [ (abiVetoKey, mkProposalAcct abiVetoKey 0 3 0 2 abiPropKey 110 1000 700 number)
    , (abiPropKey, mkProposalAcct abiPropKey 1 0 0 5 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 6)
    , (abiMintKey, mkMintAcct 1000) ]
    130

def vetoUnpassedOrigChain : Chain :=
  mkChain
    [ (abiVetoKey, mkProposalAcct abiVetoKey 0 3 0 2 abiPropKey 110 1000 700 1)
    , (abiPropKey, mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 2)
    , (abiMintKey, mkMintAcct 1000) ]
    130

def unlockPassChain : Chain :=
  mkChain
    [ (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiEscrowKey, mkEscrowAcct abiOwnerKey 500 100)
    , (abiOwnerKey, abiOwnerAcct)
    , (abiOwnTokKey, mkSplTokAcct abiOwnTokKey abiOwnerKey 50)
    , (abiMintKey, mkMintAcct 1000)
    , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 500)
    , (abiEscAuthKey, abiEscAuthAcct)
    , (splTokenProgId, abiSplProgAcct) ]
    100

def unlockLockedChain : Chain := { unlockPassChain with slot := 99 }

def initRealmChain : Chain :=
  mkChain
    [ (abiRealmKey, mkFreshRealmAcct)
    , (abiMintKey, mkMintAcct 1000)
    , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 0)
    , (splTokenProgId, abiSplProgAcct) ]
    10

def lockPassChain : Chain :=
  mkChain
    [ (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiEscrowKey, mkEscrowAcct abiOwnerKey 500 100)
    , (abiOwnerKey, abiOwnerAcct)
    , (abiOwnTokKey, mkSplTokAcct abiOwnTokKey abiOwnerKey 250)
    , (abiMintKey, mkMintAcct 1000)
    , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 500)
    , (splTokenProgId, abiSplProgAcct) ]
    100

/-! ### Executable Real-Entrypoint `#guard` Suite -/

def initRealmMs : List TxAccMeta :=
  [⟨abiRealmKey, true⟩, ⟨abiMintKey, false⟩, ⟨abiVaultKey, false⟩, ⟨abiEscAuthKey, false⟩]
def initRealmIx50 : ByteArray :=
  ByteArray.mk ((0 : UInt8) :: u64ToLeBytes 50).toArray
def finMs : List TxAccMeta := finalizeProposalMetas abiPropKey abiRealmKey abiMintKey
def vetoMs : List TxAccMeta := vetoProposalMetas abiVetoKey abiPropKey abiRealmKey abiMintKey
def unlockMs : List TxAccMeta :=
  unlockVoteMetas abiRealmKey abiEscrowKey abiOwnerKey abiOwnTokKey abiMintKey
    abiVaultKey abiEscAuthKey
def unlockWrongOwnerMs : List TxAccMeta :=
  unlockVoteMetas abiRealmKey abiEscrowKey abiOtherKey abiOwnTokKey abiMintKey
    abiVaultKey abiEscAuthKey
def lockMs : List TxAccMeta :=
  lockVoteMetas abiRealmKey abiEscrowKey abiOwnerKey abiOwnTokKey abiMintKey abiVaultKey

-- Op 0 (`InitGovRealm`): Genesis happy path establishes live realm pinned to escrowVault
#guard runGovEntry initRealmChain initRealmMs [abiRealmKey] initRealmIx50 == 0
#guard (GovRealm.readBytes
  ((after initRealmChain initRealmMs [abiRealmKey]
    initRealmIx50).acctOrEmpty abiRealmKey).data).magic == GOV_REALM_MAGIC
#guard (GovRealm.readBytes
  ((after initRealmChain initRealmMs [abiRealmKey]
    initRealmIx50).acctOrEmpty abiRealmKey).data).escrowVault == abiVaultKey

-- Op 5 (`FinalizeProposal`): happy path + 3 distinct rejection paths
#guard runGovEntry finalizePassChain finMs [] finalizeProposalIx == 0
#guard runGovEntry finalizeNoMajChain finMs [] finalizeProposalIx == GErr.noMajority
#guard runGovEntry finalizeLateChain finMs [] finalizeProposalIx == GErr.votingClosed
#guard runGovEntry finalizeVetoKindChain finMs [] finalizeProposalIx == GErr.badParams

-- Op 9 (`VetoProposal`): happy path + 3 distinct rejection paths
#guard runGovEntry vetoPassChain vetoMs [] vetoProposalIx == 0
#guard runGovEntry vetoLowVotesChain vetoMs [] vetoProposalIx == GErr.noMajority
#guard runGovEntry vetoUnpassedOrigChain vetoMs [] vetoProposalIx == GErr.badParams
#guard runGovEntry (vetoNumberChain 1) vetoMs [] vetoProposalIx == GErr.badParams
#guard runGovEntry (vetoNumberChain 5) vetoMs [] vetoProposalIx == 0

-- Op 2 (`UnlockVoteCoins`): real off-curve PDA SPL TransferChecked happy path + 5 rejections
#guard runGovEntry unlockPassChain unlockMs [abiOwnerKey] (unlockVoteIx 200) == 0
#guard runGovEntry unlockPassChain unlockMs [] (unlockVoteIx 200) == Err.missingRequiredSignature
#guard runGovEntry unlockPassChain unlockWrongOwnerMs [abiOtherKey] (unlockVoteIx 200) == GErr.notOwner
#guard runGovEntry unlockLockedChain unlockMs [abiOwnerKey] (unlockVoteIx 200) == GErr.stillLocked
#guard runGovEntry unlockPassChain unlockMs [abiOwnerKey] (unlockVoteIx 0) == GErr.badParams
#guard runGovEntry unlockPassChain unlockMs [abiOwnerKey] (unlockVoteIx 501) == GErr.insufficient

-- Op 1 (`LockVoteCoins`): happy path + exact escrow credit & SPL vault transfer
#guard runGovEntry lockPassChain lockMs [abiOwnerKey] (lockVoteIx 100) == 0
#guard (VoteEscrow.readBytes
  ((after lockPassChain lockMs [abiOwnerKey]
    (lockVoteIx 100)).acctOrEmpty abiEscrowKey).data).amount == 600
#guard ((after lockPassChain lockMs [abiOwnerKey]
  (lockVoteIx 100)).acctOrEmpty abiOwnTokKey).splAmount == 150
#guard ((after lockPassChain lockMs [abiOwnerKey]
  (lockVoteIx 100)).acctOrEmpty abiVaultKey).splAmount == 600

-- Unknown opcode & empty instruction rejection
#guard runGovEntry finalizePassChain finMs [] (ByteArray.mk #[10]) == GErr.badOp
#guard runGovEntry finalizePassChain finMs [] (ByteArray.mk #[]) == Err.invalidInstructionData

-- Check real post-state SPL & Proposal mutations
#guard (GovProposal.readBytes
  ((after finalizePassChain finMs [] finalizeProposalIx).acctOrEmpty abiPropKey).data).passed == 1
#guard (GovProposal.readBytes
  ((after vetoPassChain vetoMs [] vetoProposalIx).acctOrEmpty abiPropKey).data).passed == 2
#guard ((after unlockPassChain unlockMs [abiOwnerKey]
  (unlockVoteIx 200)).acctOrEmpty abiOwnTokKey).splAmount == 250
#guard ((after unlockPassChain unlockMs [abiOwnerKey]
  (unlockVoteIx 200)).acctOrEmpty abiVaultKey).splAmount == 300

/-! ### Ops 4 and 8: vote, and close the record -/

/-- The one address of the record of this voter on this proposal: `["govr", abiPropKey, abiOwnerKey]`. -/
abbrev abiVoteRecKey : Pubkey :=
  ⟨0x21bf4f2661f319b8, 0x47c9bef03364146b, 0x7522df4f2e151703, 0x77465f563ba6de0a⟩

/-- 100 coins have voted on the proposal, voting ends at slot 100, and the voter has 500 coins in escrow. -/
def voteChain (escrowOwner : Pubkey) (slot : UInt64) : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 100)
    , (abiEscrowKey, mkEscrowAcct escrowOwner 500 50)
    , (abiOwnerKey, ⟨abiOwnerKey, systemProgId, 5_000_000, mkZeroBytes 0, false⟩)
    , (systemProgId, ⟨systemProgId, Pubkey.zero, 1, mkZeroBytes 0, true⟩) ]
    slot

def voteMs : List TxAccMeta := castVoteMetas abiPropKey abiEscrowKey abiVoteRecKey abiOwnerKey

/-- `c` with the accounts at `keys` read once and kept in a list. A chain that `after` returns answers a lookup by
    running the write-back of the transaction again: a second vote on it took 186 s, on this copy 0.1 s. -/
def frozen (c : Chain) (keys : List Pubkey) : Chain :=
  { mkChain (keys.map fun k => (k, c.acctOrEmpty k)) c.slot with
    epochStartTimestamp := c.epochStartTimestamp, epoch := c.epoch, leaderScheduleEpoch := c.leaderScheduleEpoch,
    unixTimestamp := c.unixTimestamp, rent := c.rent }

def voted : Chain :=
  frozen (after (voteChain abiOwnerKey 99) voteMs [abiOwnerKey] castVoteIx)
    [abiPropKey, abiEscrowKey, abiVoteRecKey, abiOwnerKey, systemProgId]

#guard runGovEntry (voteChain abiOwnerKey 99) voteMs [abiOwnerKey] castVoteIx == 0
#guard (GovProposal.readBytes (voted.acctOrEmpty abiPropKey).data).yesVotes == 600
#guard (VoteEscrow.readBytes (voted.acctOrEmpty abiEscrowKey).data).unlockSlot == 100
#guard (VoteEscrow.readBytes (voted.acctOrEmpty abiEscrowKey).data).amount == 500
#guard (VoteRecord.readBytes (voted.acctOrEmpty abiVoteRecKey).data).voter == abiOwnerKey
#guard runGovEntry (voteChain abiOwnerKey 100) voteMs [abiOwnerKey] castVoteIx == GErr.votingClosed
#guard runGovEntry (voteChain abiOtherKey 99) voteMs [abiOwnerKey] castVoteIx == GErr.notOwner
#guard runGovEntry (voteChain abiOwnerKey 99) voteMs [] castVoteIx == Err.missingRequiredSignature
-- A second vote, and a vote with another record
#guard runGovEntry voted voteMs [abiOwnerKey] castVoteIx == Err.accountAlreadyInitialized
#guard runGovEntry (voteChain abiOwnerKey 99) (castVoteMetas abiPropKey abiEscrowKey abiVetoKey abiOwnerKey)
  [abiOwnerKey] castVoteIx == Err.invalidSeeds

/-- The record of a vote on proposal 1, at a slot, with an account at the address of the proposal. -/
def recordChain (proposal : ChainAcct) (slot : UInt64) : Chain :=
  let data := patchFieldList VoteRecord.size.toNat
    [ (0, u32ToLeBytes VoteRecord.marker)
    , (VoteRecord.proposalIdOff.toNat, u64ToLeBytes 1)
    , (VoteRecord.proposalOff.toNat, pubkeyToBytes abiPropKey)
    , (VoteRecord.voterOff.toNat, pubkeyToBytes abiOwnerKey)
    , (VoteRecord.realmOff.toNat, pubkeyToBytes abiRealmKey) ]
  mkChain
    [ (abiVoteRecKey, ⟨abiVoteRecKey, abiGovPid, 1_447_680, data, false⟩)
    , (abiPropKey, proposal)
    , (abiOwnerKey, abiOwnerAcct) ]
    slot

/-- Proposal `number`, whose voting ends at slot 100. -/
def openProposal (number : UInt64) : ChainAcct := mkProposalAcct abiPropKey 0 0 0 number abiOtherKey 100 1000 100
def closeVoteMs : List TxAccMeta := closeVoteRecordMetas abiVoteRecKey abiPropKey abiOwnerKey
def recordClosed : Chain :=
  after (recordChain (openProposal 1) 100) closeVoteMs [abiOwnerKey] closeVoteRecordIx

#guard runGovEntry (recordChain (openProposal 1) 100) closeVoteMs [abiOwnerKey] closeVoteRecordIx == 0
#guard (recordClosed.accts abiVoteRecKey).isNone
#guard (recordClosed.acctOrEmpty abiOwnerKey).lamports == 1_000_000 + 1_447_680
#guard runGovEntry (recordChain (openProposal 1) 100) closeVoteMs [] closeVoteRecordIx == Err.missingRequiredSignature
-- While one can still vote, the record stays
#guard runGovEntry (recordChain (openProposal 1) 99) closeVoteMs [abiOwnerKey] closeVoteRecordIx == GErr.badParams
-- Another proposal is at the address now, or somebody sent lamports to it after the proposal was closed (#373)
#guard runGovEntry (recordChain (openProposal 2) 99) closeVoteMs [abiOwnerKey] closeVoteRecordIx == 0
#guard runGovEntry (recordChain ⟨abiPropKey, systemProgId, 890_880, mkZeroBytes 0, false⟩ 99) closeVoteMs [abiOwnerKey]
  closeVoteRecordIx == 0

/-! ### Ops 6 and 8: close an escrow and a proposal -/

/-- An escrow of `amount` coins whose lock ends at slot 100, at slot `slot`. -/
def emptyEscrowChain (amount slot : UInt64) : Chain :=
  mkChain [(abiEscrowKey, mkEscrowAcct abiOwnerKey amount 100), (abiOwnerKey, abiOwnerAcct)] slot

def closeEscrowMs : List TxAccMeta := closeVoteEscrowMetas abiEscrowKey abiOwnerKey
def escrowClosed : Chain := after (emptyEscrowChain 0 100) closeEscrowMs [abiOwnerKey] closeVoteEscrowIx

#guard runGovEntry (emptyEscrowChain 0 100) closeEscrowMs [abiOwnerKey] closeVoteEscrowIx == 0
#guard (escrowClosed.accts abiEscrowKey).isNone
#guard (escrowClosed.acctOrEmpty abiOwnerKey).lamports == 2_000_000
#guard runGovEntry (emptyEscrowChain 0 99) closeEscrowMs [abiOwnerKey] closeVoteEscrowIx == GErr.stillLocked
#guard runGovEntry (emptyEscrowChain 1 100) closeEscrowMs [abiOwnerKey] closeVoteEscrowIx == GErr.insufficient
#guard runGovEntry (emptyEscrowChain 0 100) closeEscrowMs [] closeVoteEscrowIx == Err.missingRequiredSignature

/-- A proposal whose voting ended at slot 100, in a realm with a voting period of 50 slots. -/
def endedProposalChain (passed kind : UInt8) (slot : UInt64) : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey passed kind 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiOwnerKey, abiOwnerAcct) ]
    slot

def closePropMs : List TxAccMeta := closeProposalMetas abiPropKey abiRealmKey abiOwnerKey

#guard runGovEntry (endedProposalChain 0 1 150) closePropMs [] closeProposalIx == 0
#guard runGovEntry (endedProposalChain 1 VETO 150) closePropMs [] closeProposalIx == 0
#guard runGovEntry (endedProposalChain 0 1 149) closePropMs [] closeProposalIx == GErr.badParams
#guard runGovEntry (endedProposalChain 1 1 150) closePropMs [] closeProposalIx == GErr.alreadyPassed
#guard runGovEntry (endedProposalChain 2 1 150) closePropMs [] closeProposalIx == GErr.alreadyPassed

end Percolator.Governance.Abi
