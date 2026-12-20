import Percolator.Reward.Audit.Reward
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Reward.Abi.Fixtures

Concrete accounts and transactions for the reward module, run against the deployed
`Percolator.RewardModule.dispatch` by the `#guard` cases in `Percolator.Reward.Abi.Cases` and by the
witnesses in `Percolator.Reward.Proofs`.
-/
namespace Percolator.Reward.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.RewardModule Percolator.Reward.Audit

abbrev rwPid       : Pubkey := ⟨200, 0, 0, 0⟩
abbrev cfgKey      : Pubkey := ⟨41, 0, 0, 0⟩
abbrev epochKey    : Pubkey := ⟨42, 0, 0, 0⟩
abbrev recKey      : Pubkey := ⟨43, 0, 0, 0⟩
abbrev bidderKey   : Pubkey := ⟨44, 0, 0, 0⟩
abbrev authKey     : Pubkey := ⟨45, 0, 0, 0⟩
abbrev qVaultKey   : Pubkey := ⟨46, 0, 0, 0⟩
abbrev bqTokKey    : Pubkey := ⟨47, 0, 0, 0⟩
abbrev qMintKey    : Pubkey := ⟨48, 0, 0, 0⟩
abbrev escrowKey   : Pubkey := ⟨49, 0, 0, 0⟩
abbrev tMintKey    : Pubkey := ⟨50, 0, 0, 0⟩
abbrev bTokKey     : Pubkey := ⟨51, 0, 0, 0⟩
abbrev otherKey    : Pubkey := ⟨52, 0, 0, 0⟩

/-- `n` zero bytes with each `(off, bytes)` written in order. -/
def mkData (n : Nat) (fs : List (Nat × List UInt8)) : ByteArray :=
  ⟨(fs.foldl (fun (acc : List UInt8) (f : Nat × List UInt8) =>
      (List.range acc.length).map fun i =>
        if f.1 ≤ i ∧ i < f.1 + f.2.length then f.2.getD (i - f.1) 0 else acc.getD i 0)
    (List.replicate n 0)).toArray⟩

/-- A `RewardCfg` with the given active epoch / active quote (target-side keys fixed). -/
def mkCfg (activeEpoch : Pubkey) (activeQuote : UInt64) (rate : UInt64 := 1_000_000) : ChainAcct :=
  ⟨cfgKey, rwPid, 1_000_000,
    mkData 408
      [ (0, u32ToLeBytes MAGIC_REWARD), (4, [255, 0, 6, 6])
      , (104, pubkeyToBytes qMintKey), (136, pubkeyToBytes qVaultKey)
      , (168, pubkeyToBytes tMintKey), (200, pubkeyToBytes escrowKey)
      , (232, pubkeyToBytes splTokenProgId), (296, pubkeyToBytes activeEpoch)
      , (336, u64ToLeBytes 1), (344, u64ToLeBytes rate), (352, u64ToLeBytes 1)
      , (360, u64ToLeBytes activeQuote) ],
    false⟩

/-- An `EpochState` of `cfgKey`, epoch id 1. -/
def mkEpoch (settled : UInt8) (pot virt total paid endSlot : UInt64) : ChainAcct :=
  ⟨epochKey, rwPid, 1_000_000,
    mkData 112
      [ (0, u32ToLeBytes MAGIC_EPOCH), (4, [settled]), (8, pubkeyToBytes cfgKey)
      , (40, u64ToLeBytes 1), (48, u64ToLeBytes pot), (56, u64ToLeBytes virt)
      , (64, u64ToLeBytes total), (72, u64ToLeBytes paid), (88, u64ToLeBytes endSlot) ],
    false⟩

/-- A `BidReceipt` of `bidder` for (`cfgKey`, `epochKey`, epoch 1). -/
def mkRec (bidder : Pubkey) (amount : UInt64) : ChainAcct :=
  ⟨recKey, rwPid, 1_000_000,
    mkData 120
      [ (0, u32ToLeBytes MAGIC_BID), (8, pubkeyToBytes cfgKey), (40, pubkeyToBytes epochKey)
      , (72, pubkeyToBytes bidder), (104, u64ToLeBytes 1), (112, u64ToLeBytes amount) ],
    false⟩

/-- A plain wallet. -/
def mkWallet (k : Pubkey) : ChainAcct := ⟨k, ⟨0, 0, 0, 0⟩, 1_000_000_000, ByteArray.empty, false⟩

/-- An account owned by the SPL token program with `n` zero bytes. -/
def mkTokOwned (k : Pubkey) (n : Nat) : ChainAcct := ⟨k, splTokenProgId, 1_000_000, mkData n [], false⟩

/-- The SPL token program account. -/
def tokProgAcct : ChainAcct := ⟨splTokenProgId, ⟨0, 0, 0, 0⟩, 1, ByteArray.empty, true⟩

/-! ### ClaimQuote (Op 4): settled epoch, bidder holds 10 of 10 bids, pot 0 (payout 0, no transfer) -/

def claimMetas : List TxAccMeta :=
  [ ⟨cfgKey, true⟩, ⟨epochKey, true⟩, ⟨recKey, true⟩, ⟨bidderKey, true⟩, ⟨authKey, false⟩
  , ⟨qVaultKey, true⟩, ⟨bqTokKey, true⟩, ⟨qMintKey, false⟩, ⟨splTokenProgId, false⟩ ]

def claimIx : ByteArray := ⟨#[4]⟩

def claimAccts (recBidder : Pubkey := bidderKey) : List ChainAcct :=
  [ mkCfg epochKey 0, mkEpoch 1 0 1 10 0 100, mkRec recBidder 10, mkWallet bidderKey
  , mkWallet authKey, mkTokOwned qVaultKey 165, mkTokOwned bqTokKey 165, mkTokOwned qMintKey 82
  , tokProgAcct ]

def claimChain (recBidder : Pubkey := bidderKey) : Chain := WitnessAuto.mkChain 200 (claimAccts recBidder)

/-! ### SettleEpoch (Op 3): active epoch ended at slot 100, no bids (no burn) -/

def settleMetas : List TxAccMeta :=
  [ ⟨cfgKey, true⟩, ⟨epochKey, true⟩, ⟨authKey, false⟩, ⟨escrowKey, true⟩, ⟨tMintKey, true⟩
  , ⟨splTokenProgId, false⟩ ]

def settleIx : ByteArray := ⟨#[3]⟩

def settleAccts : List ChainAcct :=
  [ mkCfg epochKey 500, mkEpoch 0 500 400 0 0 100, mkWallet authKey, mkTokOwned escrowKey 165
  , mkTokOwned tMintKey 82, tokProgAcct ]

def settleChain (slot : UInt64) : Chain := WitnessAuto.mkChain slot settleAccts

/-! ### SubmitBid (Op 2): open epoch (ends slot 300), fresh receipt, 100 target atoms from the bidder -/

/-- A classic 165-byte SPL token account (`mint`, `owner`, `amount`, initialized). -/
def mkTokAcct (k mint owner : Pubkey) (amount : UInt64) : ChainAcct :=
  ⟨k, splTokenProgId, 2_039_280,
    mkData 165 [(0, pubkeyToBytes mint), (32, pubkeyToBytes owner), (64, u64ToLeBytes amount), (108, [1])],
    false⟩

/-- A classic 82-byte SPL mint with 6 decimals, initialized, no freeze authority. -/
def mkMintAcct (k : Pubkey) (supply : UInt64) : ChainAcct :=
  ⟨k, splTokenProgId, 1_461_600, mkData 82 [(36, u64ToLeBytes supply), (44, [6, 1])], false⟩

/-- A program-owned, zeroed 120-byte account (a fresh receipt). -/
def mkFreshRec : ChainAcct := ⟨recKey, rwPid, 1_726_080, mkData 120 [], false⟩

def bidMetas : List TxAccMeta :=
  [ ⟨cfgKey, false⟩, ⟨epochKey, true⟩, ⟨recKey, true⟩, ⟨bidderKey, false⟩, ⟨bTokKey, true⟩
  , ⟨escrowKey, true⟩, ⟨tMintKey, false⟩, ⟨splTokenProgId, false⟩ ]

def bidIx (amount : UInt64) : ByteArray := ⟨(2 :: u64ToLeBytes amount).toArray⟩

def bidAccts : List ChainAcct :=
  [ mkCfg epochKey 500, mkEpoch 0 500 400 0 0 300, mkFreshRec, mkWallet bidderKey
  , mkTokAcct bTokKey tMintKey bidderKey 1_000, mkTokAcct escrowKey tMintKey authKey 0
  , mkMintAcct tMintKey 1_000, tokProgAcct ]

def bidChain (slot : UInt64) : Chain := WitnessAuto.mkChain slot bidAccts

end Percolator.Reward.Abi
