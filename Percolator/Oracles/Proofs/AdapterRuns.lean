import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.CallAccepted
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.HandlerContract
import LeanSVM.Verify.WitnessAuto
import Percolator.Oracles.Proofs.AdapterCrank
import Percolator.Oracles.Proofs.AdapterCrankPromises
import Percolator.Oracles.Proofs.AdapterInit
import Percolator.Oracles.Proofs.AdapterReadU128
import Percolator.Oracles.Proofs.AdapterRecordHandler

/-!
# An Init, a Record for every feed format and a Crank of the adapter succeed

One chain per feed format, at slot 100: an adapter for one market of a stand-in Core, and a feed. An Init succeeds on a
fresh adapter, a Record on a set up one, and a Crank calls Core on one that already holds a publication. The adapter's
bytes are written out here, not taken from the run before. The Core that the Crank calls is a stand-in that
accepts and checks no signature, so the examples say themselves that account 2 is the address the adapter signs with.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRuns

open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM LeanSVM.Svm.WitnessKit LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.WitnessAuto LeanSVM.Verify.DslPdaExt
open Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.AdapterRecord (Record)
open Percolator.Oracles.Audit.AdapterCrank (Crank)
open Percolator.Oracles.Audit.AdapterRead (Young)

abbrev pid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev adapter : Pubkey := ⟨10, 11, 12, 13⟩
abbrev core : Pubkey := ⟨20, 21, 22, 23⟩
abbrev market : Pubkey := ⟨30, 31, 32, 33⟩
abbrev feed : Pubkey := ⟨40, 41, 42, 43⟩
abbrev quoteFeed : Pubkey := ⟨44, 45, 46, 47⟩
abbrev source : Pubkey := ⟨50, 51, 52, 53⟩
abbrev dex : Pubkey := ⟨70, 71, 72, 73⟩
/-- `["orac", adapter]` of this program. -/
def authority : Pubkey := byteArrayReadPubkey ⟨⟨[6, 161, 79, 251, 31, 51, 39, 188, 220, 4, 227, 249, 153, 48, 173,
  54, 25, 16, 111, 42, 238, 195, 180, 57, 242, 120, 1, 93, 130, 244, 250, 203]⟩⟩ 0
def bump : UInt8 := 254

/-- `size` zero bytes with these fields written over them. -/
def bytes (size : Nat) (fields : List (Nat × List UInt8)) : ByteArray :=
  ⟨⟨(List.range size).map fun i =>
    (fields.findSome? fun f => if f.1 ≤ i then f.2[i - f.1]? else none).getD 0⟩⟩

def u64 (v : UInt64) : List UInt8 := u64ToLeBytes v
def key (k : Pubkey) : List UInt8 := pubkeyToBytes k

def marketAccount : ChainAcct :=
  ⟨market, core, 1_000_000, bytes 440 [(0, u32ToLeBytes MAGIC_MARKET), (8, u64 7), (16, key dex), (48, key authority),
    (Percolator.Rec.Market.maxStalenessOff.toNat, u64 1000), (Percolator.Rec.Market.maxMoveBpsOff.toNat, u64 100)],
    false⟩

def customData : ByteArray :=
  bytes 32 [(0, u32ToLeBytes MAGIC_FEED), (8, u64 100_000_000), (24, u64 100)]

def pythId : Pubkey := ⟨60, 61, 62, 63⟩

/-- 100 at the publish time `time`, fully verified, posted in slot 100. -/
def pythData : ByteArray :=
  bytes 133 [(0, u64 DISC_PYTH_V2), (40, [1]), (41, key pythId), (73, u64 100_000_000),
    (89, u32ToLeBytes 0xFFFFFFFA), (93, u64 1000), (125, u64 100)]

def chainlinkData : ByteArray :=
  bytes 248 [(0, u64 DISC_CHAINLINK), (8, [2]), (138, [6]), (143, u32ToLeBytes 1), (148, u32ToLeBytes 1),
    (152, u32ToLeBytes 1), (200, u64 100), (216, u64 100_000_000)]

def switchboardData : ByteArray :=
  bytes 2392 [(0, u64 DISC_SWITCHBOARD), (2264, u64 100), (2272, u64 0x56BC75E2D6310), (2360, [1]),
    (2368, u64 100)]

def feedAccount (k : Pubkey) (data : ByteArray) : ChainAcct := ⟨k, source, 1_000_000, data, false⟩

/-- The setup words of an adapter for `feed` in `format`, and no publication yet. -/
def setup (format flags : UInt8) (extra : List (Nat × List UInt8)) : ByteArray :=
  bytes 472 ([(432, key dex), (464, u64 7), (0, u32ToLeBytes Percolator.Oracle.Rec.Adapter.marker), (4, [bump]), (5,
    [format]), (7, [flags]),
    (8, key core), (40, key market), (72, key feed), (104, u64 50), (112, u64 100), (128, key source),
    (160, key pythId)] ++ extra)

def adapterAccount (data : ByteArray) : ChainAcct := ⟨adapter, pid, 1_000_000, data, false⟩

def chain (accounts : List ChainAcct) : Chain := WitnessAuto.mkChain 100 accounts (unixTimestamp := 1000)

private def fastRead (size : Nat) (fields : List (Nat × List UInt8)) (i : Nat) : UInt8 :=
  if i < size then (fields.findSome? fun f => if f.1 ≤ i then f.2[i - f.1]? else none).getD 0 else 0

private def fastReadU32 (size : Nat) (fields : List (Nat × List UInt8)) (off : Nat) : UInt32 :=
  (fastRead size fields off).toUInt32 |||
  ((fastRead size fields (off + 1)).toUInt32 <<< 8) |||
  ((fastRead size fields (off + 2)).toUInt32 <<< 16) |||
  ((fastRead size fields (off + 3)).toUInt32 <<< 24)

private def fastReadU64 (size : Nat) (fields : List (Nat × List UInt8)) (off : Nat) : UInt64 :=
  (fastReadU32 size fields off).toUInt64 ||| ((fastReadU32 size fields (off + 4)).toUInt64 <<< 32)

private def fastReadPubkey (size : Nat) (fields : List (Nat × List UInt8)) (off : Nat) : Pubkey :=
  ⟨fastReadU64 size fields off, fastReadU64 size fields (off + 8),
   fastReadU64 size fields (off + 16), fastReadU64 size fields (off + 24)⟩

private theorem bytes_size (size : Nat) (fields : List (Nat × List UInt8)) :
    (bytes size fields).size = size := by
  simp [bytes, ByteArray.size]

private theorem bytes_read (size : Nat) (fields : List (Nat × List UInt8)) (i : Nat) :
    byteArrayRead (bytes size fields) i = fastRead size fields i := by
  unfold byteArrayRead bytes fastRead
  have hsz : (ByteArray.mk ⟨(List.range size).map fun j =>
      (fields.findSome? fun f => if f.1 ≤ j then f.2[j - f.1]? else none).getD 0⟩).size = size := by
    simp [ByteArray.size]
  by_cases h : i < size
  · simp only [hsz, h, ↓reduceDIte, ↓reduceIte]
    change ((List.range size).map fun j =>
      (fields.findSome? fun f => if f.1 ≤ j then f.2[j - f.1]? else none).getD 0)[i]'(by simp [h]) = _
    rw [List.getElem_map, List.getElem_range]
  · simp only [hsz, h, ↓reduceDIte, ↓reduceIte]

private theorem bytes_readU32 (size : Nat) (fields : List (Nat × List UInt8)) (off : Nat) :
    byteArrayReadU32 (bytes size fields) off = fastReadU32 size fields off := by
  simp only [byteArrayReadU32, fastReadU32, bytes_read]

private theorem bytes_readU64 (size : Nat) (fields : List (Nat × List UInt8)) (off : Nat) :
    byteArrayReadU64 (bytes size fields) off = fastReadU64 size fields off := by
  simp only [byteArrayReadU64, fastReadU64, bytes_readU32]

private theorem bytes_readPubkey (size : Nat) (fields : List (Nat × List UInt8)) (off : Nat) :
    byteArrayReadPubkey (bytes size fields) off = fastReadPubkey size fields off := by
  simp only [byteArrayReadPubkey, fastReadPubkey, bytes_readU64]

private theorem txAccSpecs_dataLen_le {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {M : Nat}
    (h : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ M) :
    ∀ s ∈ txAccSpecs c metas sg, s.dataLen.toNat ≤ M := by
  have aux : ∀ (seenRev : List Pubkey) (ms : List TxAccMeta),
      (∀ m ∈ ms, (c.acctOrEmpty m.key).data.size ≤ M) →
      ∀ s ∈ txAccSpecsAux c metas sg seenRev ms, s.dataLen.toNat ≤ M := by
    intro seenRev ms
    induction ms generalizing seenRev with
    | nil => intro _ _ hs; cases hs
    | cons m rest ih =>
      intro hall s hs
      simp only [txAccSpecsAux, List.mem_cons] at hs
      rcases hs with rfl | hs
      · split
        · exact Nat.zero_le _
        · have := hall m List.mem_cons_self
          exact Nat.le_trans (Nat.mod_le _ _) this
      · exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx)) s hs
  exact aux [] metas h

private theorem agave_bounds_fast {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (M : Nat) (hM : M ≤ 4096) (hlen : metas.length ≤ 16) (hix : ix.size ≤ 256)
    (h : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ M) :
    AgaveTxBounds c metas sg ix := by
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  refine ⟨by omega, fun m hm => by have := h m hm; omega, ?_⟩
  have hspec := txAccSpecs_dataLen_le (sg := sg) h
  have htot : ∀ (accs : List SerializedAccSpec),
      (∀ s ∈ accs, s.dataLen.toNat ≤ M) →
      accOffsetNat accs accs.length ≤ accs.length * (M + 10343) := by
    intro accs
    induction accs with
    | nil => intro _; exact Nat.zero_le _
    | cons s rest ih =>
      intro hall
      simp only [List.length_cons, accOffsetNat]
      have hs := hall s List.mem_cons_self
      have hrest := ih fun t ht => hall t (List.mem_cons_of_mem _ ht)
      have hstr : s.stride.toNat ≤ M + 10343 := by
        unfold SerializedAccSpec.stride
        by_cases hd : s.isDup
        · simp only [hd, ↓reduceIte]
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          have hb := (accStride_bounds s.dataLen (by omega)).2
          omega
      rw [Nat.succ_mul]
      omega
  have hle := htot (txAccSpecs c metas sg) hspec
  unfold totalAccsBytes
  rw [txAccSpecs_length] at hle ⊢
  have hlo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hmul : metas.length * (M + 10343) ≤ 16 * (4096 + 10343) := Nat.mul_le_mul hlen (by omega)
  omega

/-! ### Init -/

/-- An example works if its run ends well. The run is computed. -/
theorem ok_of_run {op : UInt8} {n : Nat} (d : Attempt Adapter.dispatch op n)
    (good : Contract.succeeded (Adapter.dispatch ACC_MEM_LO d.start) = true) : d.ok := by
  cases run : Adapter.dispatch ACC_MEM_LO d.start with
  | ok _ post => exact ⟨post, run⟩
  | err _ _ =>
    rw [run] at good
    exact Bool.noConfusion good

def initData (hasQuote : UInt8) : ByteArray :=
  ⟨⟨[0, hasQuote, FEED_CUSTOM, if hasQuote = 1 then FEED_CUSTOM else 0] ++ u64 50 ++ u64 100 ++ u64 0 ++
    List.replicate 64 0 ++ [0] ++ u64 0 ++ u64 0⟩⟩

def fresh : ByteArray := bytes 472 []

def initChain : Chain :=
  chain [adapterAccount fresh, ⟨authority, systemProgId, 0, ⟨⟨[]⟩⟩, false⟩, ⟨core, systemProgId, 1, ⟨⟨[]⟩⟩, true⟩,
    marketAccount, feedAccount feed customData, feedAccount quoteFeed customData]

def initMetas (hasQuote : UInt8) : List TxAccMeta :=
  [⟨adapter, true⟩, ⟨authority, false⟩, ⟨core, false⟩, ⟨market, false⟩, ⟨feed, false⟩] ++
    if hasQuote = 1 then [⟨quoteFeed, false⟩] else []

def initCall (hasQuote : UInt8) (enough : 5 ≤ (initMetas hasQuote).length)
    (fits : AgaveTxBounds initChain (initMetas hasQuote) [adapter] (initData hasQuote))
    (opcode : 0 < (initData hasQuote).size ∧ byteArrayRead (initData hasQuote) 0 = 0) :
    Percolator.Oracles.Audit.AdapterInit.Init where
  c := initChain
  pid := pid
  sg := [adapter]
  ix := initData hasQuote
  metas := initMetas hasQuote
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := enough
  fits := fits
  opcode := opcode
  policy := defaultCpiHandler_satisfies_cpiPolicyNested pid
  unlinked := unlinked_nil

private theorem authority_canonical :
    CanonicalBump (Percolator.Oracles.Audit.AdapterInit.seeds adapter) pid authority bump := by
  unfold CanonicalBump
  decide +kernel

private theorem initArgs_allowed (hasQuote : UInt8) (h : hasQuote = 0 ∨ hasQuote = 1) :
    (Audit.AdapterInit.argsOf (initData hasQuote)).Allowed := by
  rcases h with rfl | rfl
  all_goals
    exact ⟨by decide, by decide, by decide, ⟨by decide, by decide⟩, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem acctOrEmpty_size_le {accts : List ChainAcct} {M : Nat} (k : Pubkey)
    (h : ∀ a ∈ accts, a.data.size ≤ M) :
    ((chain accts).acctOrEmpty k).data.size ≤ M := by
  unfold chain WitnessAuto.mkChain Chain.acctOrEmpty
  dsimp only
  cases hf : accts.find? (fun a => a.key == k) with
  | none => exact Nat.zero_le _
  | some a => exact h a (List.mem_of_find?_eq_some hf)

private theorem init_fits (hasQuote : UInt8) (h : hasQuote = 0 ∨ hasQuote = 1) :
    AgaveTxBounds initChain (initMetas hasQuote) [adapter] (initData hasQuote) := by
  rcases h with rfl | rfl
  all_goals
    refine agave_bounds_fast 472 (by decide) (by decide) (by decide) fun m _ => ?_
    refine acctOrEmpty_size_le m.key ?_
    simp only [List.forall_mem_cons, adapterAccount, marketAccount, feedAccount,
      fresh, customData, bytes_size]
    decide

private theorem initChain_acct_adp : initChain.acctOrEmpty adapter = adapterAccount fresh := by
  simp [initChain, chain, WitnessAuto.mkChain, Chain.acctOrEmpty, adapterAccount]

private theorem initChain_acct_mkt : initChain.acctOrEmpty market = marketAccount := by
  have h1 : (adapter == market) = false := by decide
  have h2 : (authority == market) = false := by decide
  have h3 : (core == market) = false := by decide
  simp [initChain, chain, WitnessAuto.mkChain, Chain.acctOrEmpty, adapterAccount, marketAccount, h1, h2, h3]

private theorem initChain_acct_feed : initChain.acctOrEmpty feed = feedAccount feed customData := by
  have h1 : (adapter == feed) = false := by decide
  have h2 : (authority == feed) = false := by decide
  have h3 : (core == feed) = false := by decide
  have h4 : (market == feed) = false := by decide
  simp [initChain, chain, WitnessAuto.mkChain, Chain.acctOrEmpty, adapterAccount, marketAccount, feedAccount,
    h1, h2, h3, h4]

private theorem initChain_acct_qfeed : initChain.acctOrEmpty quoteFeed = feedAccount quoteFeed customData := by
  have h1 : (adapter == quoteFeed) = false := by decide
  have h2 : (authority == quoteFeed) = false := by decide
  have h3 : (core == quoteFeed) = false := by decide
  have h4 : (market == quoteFeed) = false := by decide
  have h5 : (feed == quoteFeed) = false := by decide
  simp [initChain, chain, WitnessAuto.mkChain, Chain.acctOrEmpty, adapterAccount, marketAccount, feedAccount,
    h1, h2, h3, h4, h5]

private theorem fresh_record : IsRecord (adapterAccount fresh) pid Rec.Adapter.size 0 := by
  refine ⟨by decide, rfl, bytes_size _ _, ?_⟩
  unfold adapterAccount fresh
  rw [bytes_readU32]
  decide +kernel

private theorem market_record : IsRecord marketAccount core Percolator.Rec.Market.size Percolator.Rec.Market.marker := by
  refine ⟨by decide, rfl, bytes_size _ _, ?_⟩
  unfold marketAccount
  rw [bytes_readU32]
  decide +kernel

private theorem market_auth : (Percolator.Rec.Market.readBytes marketAccount.data).oracleAuth = authority := by
  unfold Percolator.Rec.Market.readBytes marketAccount
  rw [bytes_readPubkey]
  decide +kernel

private theorem init_ok (hasQuote : UInt8) (h : hasQuote = 0 ∨ hasQuote = 1)
    (enough : 5 ≤ (initMetas hasQuote).length)
    (fits : AgaveTxBounds initChain (initMetas hasQuote) [adapter] (initData hasQuote))
    (opcode : 0 < (initData hasQuote).size ∧ byteArrayRead (initData hasQuote) 0 = 0) :
    (initCall hasQuote enough fits opcode).ok := by
  refine AdapterInit.works (initCall hasQuote enough fits opcode) ?_
  rcases h with rfl | rfl
  · refine ⟨⟨by show (initMetas 0).length = 5 + (if (Audit.AdapterInit.argsOf (initData 0)).hasQuote = 1 then 1 else 0); decide,
      by show ((initMetas 0).map TxAccMeta.key).Nodup; decide⟩,
      by show (initData 0).size = 109; decide,
      initArgs_allowed 0 (Or.inl rfl),
      ⟨by show adapter ∈ [adapter]; decide, rfl⟩,
      by change IsRecord (initChain.acctOrEmpty adapter) pid Rec.Adapter.size 0
         rw [initChain_acct_adp]; exact fresh_record,
      ⟨bump, authority_canonical⟩,
      by change IsRecord (initChain.acctOrEmpty market) core Percolator.Rec.Market.size Percolator.Rec.Market.marker
         rw [initChain_acct_mkt]; exact market_record,
      by change (Percolator.Rec.Market.readBytes (initChain.acctOrEmpty market).data).oracleAuth = authority
         rw [initChain_acct_mkt]; exact market_auth,
      by change (initChain.acctOrEmpty feed).lamports ≠ 0
         rw [initChain_acct_feed]; decide,
      fun h0 => absurd h0 (by show (Audit.AdapterInit.argsOf (initData 0)).hasQuote ≠ 1; decide)⟩
  · refine ⟨⟨by show (initMetas 1).length = 5 + (if (Audit.AdapterInit.argsOf (initData 1)).hasQuote = 1 then 1 else 0); decide,
      by show ((initMetas 1).map TxAccMeta.key).Nodup; decide⟩,
      by show (initData 1).size = 109; decide,
      initArgs_allowed 1 (Or.inr rfl),
      ⟨by show adapter ∈ [adapter]; decide, rfl⟩,
      by change IsRecord (initChain.acctOrEmpty adapter) pid Rec.Adapter.size 0
         rw [initChain_acct_adp]; exact fresh_record,
      ⟨bump, authority_canonical⟩,
      by change IsRecord (initChain.acctOrEmpty market) core Percolator.Rec.Market.size Percolator.Rec.Market.marker
         rw [initChain_acct_mkt]; exact market_record,
      by change (Percolator.Rec.Market.readBytes (initChain.acctOrEmpty market).data).oracleAuth = authority
         rw [initChain_acct_mkt]; exact market_auth,
      by change (initChain.acctOrEmpty feed).lamports ≠ 0
         rw [initChain_acct_feed]; decide,
      fun _ => ⟨_, rfl, by change (initChain.acctOrEmpty quoteFeed).lamports ≠ 0; rw [initChain_acct_qfeed]; decide⟩⟩

theorem initExample : Percolator.Oracles.Audit.AdapterInit.Example := by
  intro hasQuote small
  have two : hasQuote = 0 ∨ hasQuote = 1 := by
    have le : hasQuote.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp small
    by_cases zero : hasQuote.toNat = 0
    · exact .inl (UInt8.toNat_inj.mp zero)
    · exact .inr (UInt8.toNat_inj.mp (show hasQuote.toNat = 1 by omega))
  rcases two with rfl | rfl
  · exact ⟨initCall 0 (by decide) (init_fits 0 (Or.inl rfl)) (by decide), rfl,
      init_ok 0 (Or.inl rfl) _ _ _⟩
  · exact ⟨initCall 1 (by decide) (init_fits 1 (Or.inr rfl)) (by decide), rfl,
      init_ok 1 (Or.inr rfl) _ _ _⟩

/-! ### Record -/

def sideKey (quote : Bool) : Pubkey := if quote then quoteFeed else feed

/-- An adapter that reads both its feeds in `format`. -/
def recordData (format : UInt8) : ByteArray :=
  setup format FLAG_HAS_QUOTE [(6, [format]), (192, key quoteFeed), (224, key source)]

/-- A feed account of each format. -/
def feedData (format : UInt8) : ByteArray :=
  if format = 0 then customData else if format = 1 then pythData else if format = 2 then chainlinkData
  else switchboardData

def recordCall (quote : Bool) (format : UInt8)
    (fits : AgaveTxBounds (chain [adapterAccount (recordData format), feedAccount (sideKey quote) (feedData format)])
      [⟨adapter, true⟩, ⟨sideKey quote, false⟩] [] ⟨⟨[2, format + (if quote then 4 else 0)]⟩⟩) : Record where
  c := chain [adapterAccount (recordData format), feedAccount (sideKey quote) (feedData format)]
  pid := pid
  sg := []
  ix := ⟨⟨[2, format + (if quote then 4 else 0)]⟩⟩
  metas := [⟨adapter, true⟩, ⟨sideKey quote, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := fits
  opcode := ⟨Nat.succ_pos _, rfl⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested pid
  unlinked := unlinked_nil

private theorem feedData_size_le (format : UInt8) : (feedData format).size ≤ 2392 := by
  unfold feedData
  split
  · rw [customData, bytes_size]; decide
  · split
    · rw [pythData, bytes_size]; decide
    · split
      · rw [chainlinkData, bytes_size]; decide
      · rw [switchboardData, bytes_size]; decide

private theorem record_fits (quote : Bool) (format : UInt8) :
    AgaveTxBounds (chain [adapterAccount (recordData format), feedAccount (sideKey quote) (feedData format)])
      [⟨adapter, true⟩, ⟨sideKey quote, false⟩] [] ⟨⟨[2, format + (if quote then 4 else 0)]⟩⟩ := by
  refine agave_bounds_fast 2392 (by decide) (by show 2 ≤ 16; decide) (by change 2 ≤ 256; decide) fun m _ => ?_
  refine acctOrEmpty_size_le m.key ?_
  simp only [List.forall_mem_cons, adapterAccount, feedAccount, recordData, setup, bytes_size]
  exact ⟨by decide, feedData_size_le format, fun _ h => nomatch h⟩

private theorem record_entry_ok {quote : Bool} {format : UInt8}
    {read : Limits → Query (Fin 2) 2 Reading}
    (bdd : ∀ time now, (recordHandler quote format read time now).toUpdateN.Bounded)
    {entry : Ptr → SolanaM Unit}
    (hEntry : ∀ input, entry input =
      Handler.entryTimed (fun now => recordHandler quote format read now.unixTime now.slot)
        Handler.getClockNow PErr.aliasedAccounts input)
    (d : Record)
    (hMem : (byteArrayRead d.ix 1, entry) ∈ AdapterRecordHandler.kinds)
    (hLong : 2 ≤ d.ix.size)
    (hUnique : ((d.metas.take 2).map TxAccMeta.key).Nodup)
    (hSat : AdapterRecordHandler.adapterSpec.Sat d.inputs 0)
    (v : RecordView)
    (hRead : (recordHandler quote format read d.c.unixTimestamp d.c.slot).read.eval d.inputs = .ok v) :
    d.ok := by
  have sat : ∀ p ∈ (recordHandler quote format read d.c.unixTimestamp d.c.slot).specs, p.2.Sat d.inputs p.1 := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact hSat
  obtain ⟨_, _, _, post, ran, _, _⟩ := Handler.works_no_call
    (recordHandler quote format read d.c.unixTimestamp) (AdapterRecordHandler.safe _ _)
    (bdd _ _)
    { progId := d.pid, isOffCurve := fun _ => False, isProgPda := fun _ => False, userSigns := fun _ => True,
      pdaSigns := fun _ => True, entrypoint := Handler.entry (recordHandler quote format read d.c.unixTimestamp)
        getClockSlot PErr.aliasedAccounts }
    (dupErr := PErr.aliasedAccounts) (ms := d.metas) (sg := d.sg) (ix := d.ix) (c := d.c) (cpi := d.cpi)
    (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
    (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough hUnique hLong sat (fun _ no => nomatch no) hRead rfl
    (fun _ => rfl)
  refine ⟨post, ?_⟩
  rw [d.at_start AdapterRecordHandler.routedRecord]
  rw [AdapterRecordHandler.record_run (pid := d.pid) (st := d.start) d.fits rfl, ite_eq_left hLong]
  refine (CheckedDispatch.selectOp_iff (by decide)).mpr ⟨entry, hMem, ?_⟩
  rw [show entry = _ from funext hEntry]
  exact (Handler.entryTimed_start (fun now => recordHandler quote format read now.unixTime now.slot)
    PErr.aliasedAccounts d.cpi d.linked d.returns d.fits d.enough hUnique).trans ran

private theorem recordChain_acct_adp (quote : Bool) (format : UInt8) :
    (chain [adapterAccount (recordData format), feedAccount (sideKey quote) (feedData format)]).acctOrEmpty adapter =
      adapterAccount (recordData format) := by
  simp [chain, WitnessAuto.mkChain, Chain.acctOrEmpty, adapterAccount]

private theorem recordChain_acct_feed (quote : Bool) (format : UInt8) :
    (chain [adapterAccount (recordData format), feedAccount (sideKey quote) (feedData format)]).acctOrEmpty
      (sideKey quote) = feedAccount (sideKey quote) (feedData format) := by
  have hNe : (adapter == sideKey quote) = false := by cases quote <;> decide
  simp [chain, WitnessAuto.mkChain, Chain.acctOrEmpty, adapterAccount, feedAccount, hNe]

private def recordInputs (quote : Bool) (format : UInt8) : Query.Inputs (Fin 2) where
  key := fun i => if i.val = 0 then adapter else sideKey quote
  acct := fun i => if i.val = 0 then adapterAccount (recordData format)
                   else feedAccount (sideKey quote) (feedData format)
  writable := fun i => i.val == 0
  signer := fun _ => false
  ix := ⟨⟨[2, format + (if quote then 4 else 0)]⟩⟩
  pid := pid

private theorem recordCall_inputs_eq (quote : Bool) (format : UInt8)
    (fits : AgaveTxBounds (chain [adapterAccount (recordData format), feedAccount (sideKey quote) (feedData format)])
      [⟨adapter, true⟩, ⟨sideKey quote, false⟩] [] ⟨⟨[2, format + (if quote then 4 else 0)]⟩⟩) :
    (recordCall quote format fits).inputs = recordInputs quote format := by
  unfold Attempt.inputs trailingInputs recordInputs
  dsimp only [recordCall, VerifiedHandler.prefixIndex]
  congr 1
  · funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact recordChain_acct_adp quote format
    | 1, _ => exact recordChain_acct_feed quote format
  · funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ =>
      cases quote
      · change metaIsWritable [⟨adapter, true⟩, ⟨feed, false⟩] feed = false; decide
      · change metaIsWritable [⟨adapter, true⟩, ⟨quoteFeed, false⟩] quoteFeed = false; decide

private theorem query_bind_ok {α β : Type} {q : Query (Fin 2) 2 α} {f : α → Query (Fin 2) 2 β}
    {x : Query.Inputs (Fin 2)} {a : α} (hq : q.eval x = .ok a)
    (hf : ∃ b, (f a).eval x = .ok b) :
    ∃ b, (q >>= f).eval x = .ok b := by
  obtain ⟨b, hb⟩ := hf
  refine ⟨b, ?_⟩
  change (q.eval x >>= fun a => (f a).eval x) = .ok b
  rw [hq]
  exact hb

private theorem check_eval_ok {b : Bool} {err : UInt64} {x : Query.Inputs (Fin 2)} (h : b = true) :
    (Query.check (ι := Fin 2) (l := 2) b err).eval x = .ok () := by
  change (if b then Except.ok () else .error err) = .ok ()
  rw [h]; rfl

private theorem judged_ok {pyth : Bool} {see : Now → Query (Fin 2) 2 Seen} {lim : Limits}
    {x : Query.Inputs (Fin 2)} (h : ∃ s, (see lim.now).eval x = .ok s) :
    ∃ r, (judged pyth see lim).eval x = .ok r := by
  obtain ⟨s, hs⟩ := h
  exact query_bind_ok hs ⟨_, rfl⟩

private theorem pythReading_ok {lim : Limits} {quote : Bool} {x : Query.Inputs (Fin 2)}
    (hsz : PythOff.minSize ≤ UInt64.ofNat (x.acct 1).data.size) :
    ∃ r, (pythReading (l := 2) lim quote).eval x = .ok r := by
  unfold pythReading
  exact query_bind_ok rfl (judged_ok (pyth := true) (lim := lim) (x := x)
    ((AdapterRead.pyth 2 2 1 lim.now _ _ x hsz).imp fun _ h => h.1))

private theorem recordRead_ok (quote : Bool) (format : UInt8) (read : Limits → Query (Fin 2) 2 Reading)
    (h1 : (!quote || byteArrayRead (recordData format) Rec.Adapter.flagsOff.toNat &&& FLAG_HAS_QUOTE != 0) = true)
    (h2 : (byteArrayRead (recordData format)
            (if quote then Rec.Adapter.quoteFeedTypeOff else Rec.Adapter.feedTypeOff).toNat == format) = true)
    (h3 : (sideKey quote == byteArrayReadPubkey (recordData format)
            (if quote then Rec.Adapter.quoteFeedOff else Rec.Adapter.feedAccountOff).toNat) = true)
    (h4 : (source == byteArrayReadPubkey (recordData format)
            (if quote then Rec.Adapter.quoteFeedOwnerOff else Rec.Adapter.feedOwnerOff).toNat) = true)
    (h5 : ∀ lim : Limits, ∃ r, (read lim).eval (recordInputs quote format) = .ok r) :
    ∃ v, (recordRead quote format 1000 100 read).eval (recordInputs quote format) = .ok v := by
  unfold recordRead
  refine query_bind_ok (a := byteArrayRead (recordData format) Rec.Adapter.flagsOff.toNat) rfl ?_
  refine query_bind_ok (check_eval_ok h1) ?_
  refine query_bind_ok (a := byteArrayRead (recordData format)
    (if quote then Rec.Adapter.quoteFeedTypeOff else Rec.Adapter.feedTypeOff).toNat) rfl ?_
  refine query_bind_ok (check_eval_ok h2) ?_
  have hs1 : (Query.same (l := 2) (.account 1)
      (.field 0 (if quote then Rec.Adapter.quoteFeedOff else Rec.Adapter.feedAccountOff))).eval
      (recordInputs quote format) = .ok true := by
    change Except.ok (decide (sideKey quote = byteArrayReadPubkey (recordData format) _)) = .ok true
    rw [decide_eq_true (beq_iff_eq.mp h3)]
  have hs2 : (Query.same (l := 2) (.owner 1)
      (.field 0 (if quote then Rec.Adapter.quoteFeedOwnerOff else Rec.Adapter.feedOwnerOff))).eval
      (recordInputs quote format) = .ok true := by
    change Except.ok (decide (source = byteArrayReadPubkey (recordData format) _)) = .ok true
    rw [decide_eq_true (beq_iff_eq.mp h4)]
  refine query_bind_ok hs1 (query_bind_ok (check_eval_ok rfl) ?_)
  refine query_bind_ok hs2 (query_bind_ok (check_eval_ok rfl) ?_)
  refine query_bind_ok (AdapterRecordHandler.side_run quote (recordInputs quote format)) ?_
  refine query_bind_ok rfl (query_bind_ok rfl (query_bind_ok rfl (query_bind_ok rfl
    (query_bind_ok rfl (query_bind_ok rfl ?_)))))
  obtain ⟨r, hr⟩ := h5 _
  exact query_bind_ok hr ⟨_, rfl⟩

private theorem record_example_case (quote : Bool) (format : UInt8)
    (read : Limits → Query (Fin 2) 2 Reading)
    (bdd : ∀ time now, (recordHandler quote format read time now).toUpdateN.Bounded)
    (entry : Ptr → SolanaM Unit)
    (hEntry : ∀ input, entry input =
      Handler.entryTimed (fun now => recordHandler quote format read now.unixTime now.slot)
        Handler.getClockNow PErr.aliasedAccounts input)
    (hMem : (format + (if quote then 4 else 0), entry) ∈ AdapterRecordHandler.kinds)
    (hMarker : byteArrayReadU32 (recordData format) 0 = Rec.Adapter.marker)
    (hRead : ∃ v, (recordRead quote format 1000 100 read).eval (recordInputs quote format) = .ok v) :
    ∃ d : Record, d.kind = format + (if quote then 4 else 0) ∧ d.ok := by
  let fits := record_fits quote format
  have hUnique : (((recordCall quote format fits).metas.take 2).map TxAccMeta.key).Nodup := by
    cases quote
    · show [adapter, feed].Nodup; decide
    · show [adapter, quoteFeed].Nodup; decide
  have hLong : 2 ≤ (recordCall quote format fits).ix.size := by
    show 2 ≤ 2; decide
  have hRec : IsRecord
      ((chain [adapterAccount (recordData format), feedAccount (sideKey quote) (feedData format)]).acctOrEmpty adapter)
      pid Rec.Adapter.size Rec.Adapter.marker := by
    rw [recordChain_acct_adp]
    exact ⟨by show (1_000_000 : UInt64) ≠ 0; decide, rfl, by unfold recordData setup; exact bytes_size _ _, hMarker⟩
  have hSat : AdapterRecordHandler.adapterSpec.Sat (recordCall quote format fits).inputs 0 := by
    refine ((recordCall quote format fits).sat_record 0 AdapterRecordHandler.adapterSpec
      (size := Rec.Adapter.size) (marker := MAGIC_ADAPTER) rfl rfl rfl rfl (UInt64.le_refl _)).mpr ?_
    exact ⟨fun _ => rfl, nofun, hRec⟩
  obtain ⟨v, hv⟩ := hRead
  have hR : (recordHandler quote format read 1000 100).read.eval (recordCall quote format fits).inputs = .ok v := by
    rw [recordCall_inputs_eq]
    exact hv
  exact ⟨recordCall quote format fits, rfl,
    record_entry_ok bdd hEntry (recordCall quote format fits) hMem hLong hUnique hSat v hR⟩

local macro "eval_rec_field" : tactic => `(tactic| (
  unfold recordData setup
  try unfold sideKey
  simp only [bytes_read, bytes_readU32, bytes_readU64, bytes_readPubkey]
  decide +kernel))

private theorem recordData_marker (format : UInt8) (h : format = 0 ∨ format = 1 ∨ format = 2 ∨ format = 3) :
    byteArrayReadU32 (recordData format) 0 = Rec.Adapter.marker := by
  rcases h with rfl | rfl | rfl | rfl
  all_goals eval_rec_field

theorem recordExample : Audit.AdapterRecord.SomeCallSucceeds := by
  intro kind less
  have eight : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7 := by
    have := UInt8.lt_iff_toNat_lt.mp less
    simp only [← UInt8.toNat_inj, UInt8.reduceToNat] at this ⊢
    omega
  have hCL_len : byteArrayReadU32 chainlinkData 148 = 1 := by
    unfold chainlinkData; rw [bytes_readU32]; decide +kernel
  have hCL_cur : byteArrayReadU32 chainlinkData 152 = 1 := by
    unfold chainlinkData; rw [bytes_readU32]; decide +kernel
  have hCL_sz : chainlinkData.size = 248 := by unfold chainlinkData; exact bytes_size _ _
  have hCust_sz : FeedOff.size ≤ UInt64.ofNat customData.size := by
    rw [customData, bytes_size]; decide
  have hPyth_sz : PythOff.minSize ≤ UInt64.ofNat pythData.size := by
    rw [pythData, bytes_size]; decide
  have hSw_sz : SwitchboardOff.minSize ≤ UInt64.ofNat (feedData 3).size := by
    have hf : feedData 3 = switchboardData := by unfold feedData; simp
    rw [hf, switchboardData, bytes_size]; decide
  rcases eight with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact record_example_case false FEED_CUSTOM (judged false (seeCustom 1)) AdapterRecordHandler.customBase_bounded
      recordCustomBase (fun _ => DslEvent.verifiedBody_eq _ _) (by simp [AdapterRecordHandler.kinds, FEED_CUSTOM])
      (recordData_marker 0 (by simp))
      (recordRead_ok false 0 _ (by eval_rec_field) (by eval_rec_field) (by eval_rec_field) (by eval_rec_field)
        fun lim => judged_ok ((AdapterRead.custom 2 2 1 lim.now _ hCust_sz).imp fun _ h => h.1))
  · exact record_example_case false FEED_PYTH_V2 (fun lim => pythReading lim false) AdapterRecordHandler.pythBase_bounded
      recordPythBase (fun _ => DslEvent.verifiedBody_eq _ _) (by simp [AdapterRecordHandler.kinds, FEED_PYTH_V2])
      (recordData_marker 1 (by simp))
      (recordRead_ok false 1 _ (by eval_rec_field) (by eval_rec_field) (by eval_rec_field) (by eval_rec_field)
        fun _ => pythReading_ok hPyth_sz)
  · exact record_example_case false FEED_CHAINLINK (judged false (seeChainlink 1)) AdapterRecordHandler.chainlinkBase_bounded
      recordChainlinkBase (fun _ => DslEvent.verifiedBody_eq _ _) (by simp [AdapterRecordHandler.kinds, FEED_CHAINLINK])
      (recordData_marker 2 (by simp))
      (recordRead_ok false 2 _ (by eval_rec_field) (by eval_rec_field) (by eval_rec_field) (by eval_rec_field)
        fun lim => judged_ok ((AdapterRead.chainlink 2 2 1 lim.now _
          (by change 248 ≤ UInt64.ofNat chainlinkData.size; rw [hCL_sz]; decide)
          (by change 200 + (if (byteArrayReadU32 chainlinkData 148).toUInt64 = 0 then 0 else
                ((byteArrayReadU32 chainlinkData 152).toUInt64 + (byteArrayReadU32 chainlinkData 148).toUInt64 - 1) %
                  (byteArrayReadU32 chainlinkData 148).toUInt64) * 48 + 48 ≤ UInt64.ofNat chainlinkData.size
              rw [hCL_len, hCL_cur, hCL_sz]; decide)).imp fun _ h => h.1))
  · exact record_example_case false FEED_SWITCHBOARD (judged false (seeSwitchboard 1)) AdapterRecordHandler.switchboardBase_bounded
      recordSwitchboardBase (fun _ => DslEvent.verifiedBody_eq _ _) (by simp [AdapterRecordHandler.kinds, FEED_SWITCHBOARD])
      (recordData_marker 3 (by simp))
      (recordRead_ok false 3 _ (by eval_rec_field) (by eval_rec_field) (by eval_rec_field) (by eval_rec_field)
        fun lim => judged_ok ((AdapterRead.switchboard 2 2 1 lim.now (recordInputs false 3) hSw_sz).imp fun _ h => h.1))
  · exact record_example_case true FEED_CUSTOM (judged false (seeCustom 1)) AdapterRecordHandler.customQuote_bounded
      recordCustomQuote (fun _ => DslEvent.verifiedBody_eq _ _) (by simp [AdapterRecordHandler.kinds, FEED_CUSTOM])
      (recordData_marker 0 (by simp))
      (recordRead_ok true 0 _ (by eval_rec_field) (by eval_rec_field) (by eval_rec_field) (by eval_rec_field)
        fun lim => judged_ok ((AdapterRead.custom 2 2 1 lim.now _ hCust_sz).imp fun _ h => h.1))
  · exact record_example_case true FEED_PYTH_V2 (fun lim => pythReading lim true) AdapterRecordHandler.pythQuote_bounded
      recordPythQuote (fun _ => DslEvent.verifiedBody_eq _ _) (by simp [AdapterRecordHandler.kinds, FEED_PYTH_V2])
      (recordData_marker 1 (by simp))
      (recordRead_ok true 1 _ (by eval_rec_field) (by eval_rec_field) (by eval_rec_field) (by eval_rec_field)
        fun _ => pythReading_ok hPyth_sz)
  · exact record_example_case true FEED_CHAINLINK (judged false (seeChainlink 1)) AdapterRecordHandler.chainlinkQuote_bounded
      recordChainlinkQuote (fun _ => DslEvent.verifiedBody_eq _ _) (by simp [AdapterRecordHandler.kinds, FEED_CHAINLINK])
      (recordData_marker 2 (by simp))
      (recordRead_ok true 2 _ (by eval_rec_field) (by eval_rec_field) (by eval_rec_field) (by eval_rec_field)
        fun lim => judged_ok ((AdapterRead.chainlink 2 2 1 lim.now _
          (by change 248 ≤ UInt64.ofNat chainlinkData.size; rw [hCL_sz]; decide)
          (by change 200 + (if (byteArrayReadU32 chainlinkData 148).toUInt64 = 0 then 0 else
                ((byteArrayReadU32 chainlinkData 152).toUInt64 + (byteArrayReadU32 chainlinkData 148).toUInt64 - 1) %
                  (byteArrayReadU32 chainlinkData 148).toUInt64) * 48 + 48 ≤ UInt64.ofNat chainlinkData.size
              rw [hCL_len, hCL_cur, hCL_sz]; decide)).imp fun _ h => h.1))
  · exact record_example_case true FEED_SWITCHBOARD (judged false (seeSwitchboard 1)) AdapterRecordHandler.switchboardQuote_bounded
      recordSwitchboardQuote (fun _ => DslEvent.verifiedBody_eq _ _) (by simp [AdapterRecordHandler.kinds, FEED_SWITCHBOARD])
      (recordData_marker 3 (by simp))
      (recordRead_ok true 3 _ (by eval_rec_field) (by eval_rec_field) (by eval_rec_field) (by eval_rec_field)
        fun lim => judged_ok ((AdapterRead.switchboard 2 2 1 lim.now (recordInputs true 3) hSw_sz).imp fun _ h => h.1))

/-! ### Crank -/

/-- SPL Token and System as the model has them; every other program, so the stand-in Core, accepts. -/
def accepting : VerifyCpiHandler := fun mem inv =>
  if isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv then defaultCpiHandler mem inv else (0, mem)

theorem accepting_allowed : CpiPolicyNested pid accepting := by
  refine ⟨fun mem inv known => ?_, fun mem mem' inv other _ run => ?_⟩
  · have builtin : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv :=
      known.elim (fun k => Or.inr k.1) (fun k => Or.inl k.1)
    simp [accepting, builtin]
  have builtin : ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := fun known => by
    have fails := defaultCpiHandler_unmodelled_fails known other
    have same : accepting mem inv = defaultCpiHandler mem inv := by simp [accepting, known]
    rw [← same, run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)
  simp only [accepting, builtin, ↓reduceIte, Prod.mk.injEq, true_and] at run
  subst run
  exact ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl,
    fun _ _ _ notOurs ours _ _ => absurd ours notOurs⟩

/-- A base side, live or not, with the publication `id` of the price 100, from `time` and looked at in slot `looked`. -/
def recorded (live id time looked : UInt64) : List (Nat × List UInt8) :=
  [(320, u64 id), (328, u64 live), (336, u64 id), (344, u64 100_000_000), (360, u64 time), (368, u64 looked)]

def crankChain (data : ByteArray) (slot : UInt64) : Chain :=
  { chain [adapterAccount data, ⟨market, core, 1_000_000, marketAccount.data, false⟩,
      ⟨core, systemProgId, 1, ⟨⟨[]⟩⟩, true⟩, ⟨authority, systemProgId, 0, ⟨⟨[]⟩⟩, false⟩] with slot := slot }

def crankMetas : List TxAccMeta := [⟨adapter, true⟩, ⟨market, true⟩, ⟨authority, false⟩, ⟨core, false⟩]

def crankIx : ByteArray := ⟨⟨[1]⟩⟩

def crankCall (data : ByteArray) (slot : UInt64) (fits : AgaveTxBounds (crankChain data slot) crankMetas [] crankIx) :
    Crank where
  c := crankChain data slot
  pid := pid
  sg := []
  ix := crankIx
  metas := crankMetas
  cpi := accepting
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := fits
  opcode := ⟨by decide, rfl⟩
  policy := accepting_allowed
  unlinked := unlinked_nil

theorem authority_signs :
    CanonicalBump (Percolator.Oracles.Audit.AdapterInit.seeds adapter) pid authority bump :=
  authority_canonical

private theorem memReadU64_toUInt8 (mem : UInt64 → UInt8) (addr : UInt64) :
    (memReadU64 mem addr).toUInt8 = mem addr := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · unfold memReadU64 memReadU32
    simp only [UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
      UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
      UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
      Nat.testBit_or, Nat.testBit_shiftLeft]
    have h8 : ¬ 8 ≤ i := by omega
    have h16 : ¬ 16 ≤ i := by omega
    have h24 : ¬ 24 ≤ i := by omega
    have h32' : ¬ 32 ≤ i := by omega
    simp [h8, h16, h24, h32']
  · have hlt1 : ((memReadU64 mem addr).toUInt8).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (memReadU64 mem addr).toUInt8.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt2 : (mem addr).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (mem addr).toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private theorem u64_or4_eq_zero_left {a b c d : UInt64} (h : a ||| b ||| c ||| d = 0) : a = 0 := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have ht := congrArg (fun x : UInt64 => x.toNat.testBit i) h
  simp only [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_zero, Nat.zero_testBit, Bool.or_eq_false_iff] at ht
  rw [ht.1.1.1, UInt64.toNat_zero, Nat.zero_testBit]

private theorem accepting_core_not_builtin {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hProg : memReadBytes mem inv.progKeyPtr 32 = pubkeyToBytes core) :
    ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := by
  have h0 : mem inv.progKeyPtr = 20 := by
    have := congrArg (fun l => l[0]?) hProg
    simpa [memReadBytes, core, pubkeyToBytes, u64ToLeBytes] using this
  rintro (hTok | hSys)
  · have hb0 : (memReadU64 mem inv.progKeyPtr).toUInt8 = mem inv.progKeyPtr := memReadU64_toUInt8 mem inv.progKeyPtr
    rw [hTok.1, h0] at hb0
    exact absurd hb0 (by decide)
  · unfold isSystemProgInv memIsZero32 at hSys
    simp only [beq_iff_eq] at hSys
    have hw0 : memReadU64 mem inv.progKeyPtr = 0 := u64_or4_eq_zero_left hSys
    have hb0 : (memReadU64 mem inv.progKeyPtr).toUInt8 = mem inv.progKeyPtr := memReadU64_toUInt8 mem inv.progKeyPtr
    rw [hw0, h0] at hb0
    exact absurd hb0 (by decide)

private theorem memReadBytes_len (mem : UInt64 → UInt8) (addr : UInt64) (n : Nat) :
    (memReadBytes mem addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp [memReadBytes, ih]

private theorem crank_adp_acct (data : ByteArray) (slot : UInt64) :
    (crankChain data slot).acctOrEmpty adapter = adapterAccount data := by
  simp [crankChain, chain, WitnessAuto.mkChain, Chain.acctOrEmpty, adapterAccount]

private theorem crank_mkt_acct (data : ByteArray) (slot : UInt64) :
    (crankChain data slot).acctOrEmpty market = ⟨market, core, 1_000_000, marketAccount.data, false⟩ := by
  simp [crankChain, chain, WitnessAuto.mkChain, Chain.acctOrEmpty, adapterAccount]

private theorem crank_auth_acct (data : ByteArray) (slot : UInt64) :
    (crankChain data slot).acctOrEmpty authority = ⟨authority, systemProgId, 0, ⟨⟨[]⟩⟩, false⟩ := by
  have h1 : (adapter == authority) = false := by decide
  have h2 : (market == authority) = false := by decide
  have h3 : (core == authority) = false := by decide
  simp [crankChain, chain, WitnessAuto.mkChain, Chain.acctOrEmpty, adapterAccount, h1, h2, h3]

private theorem crank_fits (format flags : UInt8) (extra : List (Nat × List UInt8)) (slot : UInt64) :
    AgaveTxBounds (crankChain (setup format flags extra) slot) crankMetas [] crankIx := by
  refine agave_bounds_fast 472 (by decide) (by decide) (by decide) fun m _ => ?_
  change ((chain [adapterAccount (setup format flags extra), ⟨market, core, 1_000_000, marketAccount.data, false⟩,
      ⟨core, systemProgId, 1, ⟨⟨[]⟩⟩, true⟩, ⟨authority, systemProgId, 0, ⟨⟨[]⟩⟩, false⟩]).acctOrEmpty m.key).data.size ≤ 472
  refine acctOrEmpty_size_le m.key ?_
  simp only [List.forall_mem_cons, adapterAccount, marketAccount, setup, bytes_size]
  decide

private theorem crank_core_accepts (data : ByteArray) (slot : UInt64)
    (fits : AgaveTxBounds (crankChain data slot) crankMetas [] crankIx) :
    (crankCall data slot fits).CoreAccepts := by
  refine ⟨by change ((crankChain data slot).acctOrEmpty market).executable = false; rw [crank_mkt_acct],
    fun u _ mem inv at_ => ?_⟩
  have notBuiltin := accepting_core_not_builtin at_.program
  refine ⟨mem, ?_, ?_⟩
  · change (if isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv then defaultCpiHandler mem inv else (0, mem)) = (0, mem)
    exact ite_eq_right fun h => absurd h notBuiltin
  refine at_.within_limits (fun info member _ => ?_) (fun _ _ => rfl)
  have hSnap : cpiSnapshot mem info ∈ inv.infos.map (cpiSnapshot mem) := List.mem_map_of_mem member
  rw [at_.infos] at hSnap
  have hLen : (cpiSnapshot mem info).data.length = info.dataLen.toNat := memReadBytes_len mem info.dataPtr info.dataLen.toNat
  change info.dataLen ≤ MAX_ACCOUNT_DATA_LEN
  rw [UInt64.le_iff_toNat_le, ← hLen]
  simp only [Crank.asked, crankCall, crankMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hSnap
  rcases hSnap with hM | hA
  · rw [hM]
    change ((crankChain data slot).acctOrEmpty market).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
    rw [crank_mkt_acct]
    exact Nat.le_trans (Nat.le_of_eq (bytes_size _ _)) (by decide)
  · rw [hA]
    change ((crankChain data slot).acctOrEmpty authority).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
    rw [crank_auth_acct]
    decide

private theorem crank_facts_eq (data : ByteArray) (slot : UInt64)
    (fits : AgaveTxBounds (crankChain data slot) crankMetas [] crankIx) :
    (crankCall data slot fits).facts =
      let a := Rec.Adapter.readBytes data
      let m := Percolator.Rec.Market.readBytes marketAccount.data
      let afterHours := a.flags &&& FLAG_HYBRID_AH != 0
      { side := Audit.AdapterRecord.side a
        pyth := fun quote => (Audit.AdapterRecord.feedOf a quote).1 == FEED_PYTH_V2
        hasQuote := a.flags &&& FLAG_HAS_QUOTE != 0
        average := ⟨a.average, a.movedAt⟩, fundingBps := a.fundingBps, now := ⟨slot, 1000⟩
        limits := {
          maxAge := a.maxFeedAge, maxConf := a.maxConfBps, smoothed := a.ewmaAlphaBps != 0 || afterHours
          hybrid := afterHours, horizon := m.maxStaleness }
        market := {
          mark := m.markPrice, maxMove := m.maxMoveBps, fundCfg := m.fundingCfg, lastSlot := m.lastOracleSlot
          empty := m.oiLong == 0 && m.oiShort == 0 && m.rawBasisLong == 0 && m.rawBasisShort == 0 } } := by
  unfold Crank.facts
  have ha : (crankCall data slot fits).adapter.before = Rec.Adapter.readBytes data := by
    change Rec.Adapter.readBytes ((crankChain data slot).acctOrEmpty adapter).data = _
    rw [crank_adp_acct]; rfl
  have hm : (crankCall data slot fits).market.before = Percolator.Rec.Market.readBytes marketAccount.data := by
    change Percolator.Rec.Market.readBytes ((crankChain data slot).acctOrEmpty market).data = _
    rw [crank_mkt_acct]
  rw [ha, hm]; rfl

private theorem crank_succeeded (data : ByteArray) (slot : UInt64)
    (fits : AgaveTxBounds (crankChain data slot) crankMetas [] crankIx)
    (hAdp : IsRecord (adapterAccount data) pid Rec.Adapter.size Rec.Adapter.marker)
    (hSame : let a := Rec.Adapter.readBytes data
             let m := Percolator.Rec.Market.readBytes marketAccount.data
             (a.percProg, a.market, a.dex, a.marketId) = (core, market, m.dex, m.marketId))
    (hDec : (crankCall data slot fits).facts.decides.isOk = true)
    (stored : (Rec.Adapter.readBytes data).pdaBump = bump) :
    Contract.succeeded (Adapter.dispatch ACC_MEM_LO (crankCall data slot fits).start) = true := by
  have hAdp' : (crankCall data slot fits).adapter.old = adapterAccount data := crank_adp_acct data slot
  have hMkt' : (crankCall data slot fits).market.old = marketAccount := crank_mkt_acct data slot
  have hMay : (crankCall data slot fits).Allowed := by
    refine ⟨by show [adapter, market, authority, core].Nodup; decide,
      hAdp' ▸ hAdp, hMkt' ▸ market_record, rfl, ?_, ?_⟩
    · change (let a := Rec.Adapter.readBytes (crankCall data slot fits).adapter.old.data
              let m := Percolator.Rec.Market.readBytes (crankCall data slot fits).market.old.data
              (a.percProg, a.market, a.dex, a.marketId) = (core, market, m.dex, m.marketId))
      rw [hAdp', hMkt']
      exact hSame
    · cases hD : (crankCall data slot fits).facts.decides with
      | error e => rw [hD] at hDec; cases hDec
      | ok u => exact ⟨u, rfl⟩
  have hSigns : (crankCall data slot fits).SignsAsItself := by
    change IsProgramAddress (Audit.AdapterInit.seeds adapter)
      (Rec.Adapter.readBytes (crankCall data slot fits).adapter.old.data).pdaBump pid authority
    rw [hAdp', show (adapterAccount data).data = data from rfl, stored]
    exact AdapterCrankPromises.of_canonical authority_signs
  obtain ⟨post, run⟩ := AdapterCrankPromises.works (crankCall data slot fits) hMay hSigns
    (crank_core_accepts data slot fits)
  rw [run]
  rfl

/-- One example, from what is stored in the adapter. -/
theorem runs {feed : UInt8} {afterHours : Bool} (data : ByteArray) (slot : UInt64)
    (fits : AgaveTxBounds (crankChain data slot) crankMetas [] crankIx)
    (good : Contract.succeeded (Adapter.dispatch ACC_MEM_LO (crankCall data slot fits).start) = true)
    (stored : (Rec.Adapter.readBytes data).pdaBump = bump) (format : (Rec.Adapter.readBytes data).feedType = feed)
    (hybrid : (crankCall data slot fits).facts.limits.hybrid = afterHours)
    (old : let x := (crankCall data slot fits).facts
      freshAt (x.pyth false) x.now (x.side false).time x.limits.maxAge = !afterHours) :
    ∃ d : Crank, d.ok ∧ CanonicalBump (Audit.AdapterInit.seeds d.adapter.key) d.pid d.authority.key
      d.adapter.before.pdaBump ∧ d.adapter.before.feedType = feed ∧ d.facts.limits.hybrid = afterHours ∧
      (Young (d.facts.pyth false) d.facts.now d.facts.limits.maxAge (d.facts.side false).time ↔
        afterHours = false) := by
  refine ⟨crankCall data slot fits, ok_of_run _ good, ?_, format, hybrid, ?_⟩
  · change CanonicalBump _ pid authority (Rec.Adapter.readBytes data).pdaBump
    rw [stored]
    exact authority_signs
  · refine (AdapterRead.young _ _ _ _).symm.trans ?_
    dsimp only at old
    rw [old]
    cases afterHours
    all_goals decide

/-- The average 100, moved in slot 100, and a look in slot 200 at the publication of slot 100. -/
def hoursData : ByteArray :=
  setup FEED_CUSTOM FLAG_HYBRID_AH ([(296, u64 100_000_000), (312, u64 100)] ++ recorded 0 100 100 200)

theorem hours_fits : AgaveTxBounds (crankChain hoursData 200) crankMetas [] crankIx :=
  crank_fits FEED_CUSTOM FLAG_HYBRID_AH _ 200

local macro "eval_crank" : tactic => `(tactic| (
  try rw [crank_facts_eq]
  try unfold hoursData
  simp only [setup, marketAccount, Rec.Adapter.readBytes, Percolator.Rec.Market.readBytes,
    bytes_read, bytes_readU32, bytes_readU64, bytes_readPubkey]
  decide +kernel))

theorem hours_run :
    Contract.succeeded (Adapter.dispatch ACC_MEM_LO (crankCall hoursData 200 hours_fits).start) = true :=
  crank_succeeded hoursData 200 hours_fits
    ⟨by decide, rfl, by unfold hoursData setup; exact bytes_size _ _, by eval_crank⟩
    (by eval_crank) (by eval_crank) (by eval_crank)

private theorem crank_example_case {feed : UInt8} {afterHours : Bool} (data : ByteArray) (slot : UInt64)
    (fits : AgaveTxBounds (crankChain data slot) crankMetas [] crankIx)
    (hAdp : IsRecord (adapterAccount data) pid Rec.Adapter.size Rec.Adapter.marker)
    (hSame : let a := Rec.Adapter.readBytes data
             let m := Percolator.Rec.Market.readBytes marketAccount.data
             (a.percProg, a.market, a.dex, a.marketId) = (core, market, m.dex, m.marketId))
    (hDec : (crankCall data slot fits).facts.decides.isOk = true)
    (stored : (Rec.Adapter.readBytes data).pdaBump = bump) (format : (Rec.Adapter.readBytes data).feedType = feed)
    (hybrid : (crankCall data slot fits).facts.limits.hybrid = afterHours)
    (old : let x := (crankCall data slot fits).facts
      freshAt (x.pyth false) x.now (x.side false).time x.limits.maxAge = !afterHours) :
    ∃ d : Crank, d.ok ∧ CanonicalBump (Audit.AdapterInit.seeds d.adapter.key) d.pid d.authority.key
      d.adapter.before.pdaBump ∧ d.adapter.before.feedType = feed ∧ d.facts.limits.hybrid = afterHours ∧
      (Young (d.facts.pyth false) d.facts.now d.facts.limits.maxAge (d.facts.side false).time ↔
        afterHours = false) :=
  runs data slot fits (crank_succeeded data slot fits hAdp hSame hDec stored) stored format hybrid old

theorem crankExample : ∀ k ∈ [(FEED_CUSTOM, false), (FEED_PYTH_V2, false), (FEED_CUSTOM, true)], ∃ d : Crank,
    d.ok ∧ CanonicalBump (Audit.AdapterInit.seeds d.adapter.key) d.pid d.authority.key d.adapter.before.pdaBump ∧
    d.adapter.before.feedType = k.1 ∧ d.facts.limits.hybrid = k.2 ∧
    (Young (d.facts.pyth false) d.facts.now d.facts.limits.maxAge (d.facts.side false).time ↔ k.2 = false) := by
  intro k listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact crank_example_case (setup FEED_CUSTOM 0 (recorded 1 100 100 100)) 100 (crank_fits _ _ _ _)
      ⟨by decide, rfl, by unfold setup; exact bytes_size _ _, by eval_crank⟩
      (by eval_crank) (by eval_crank) (by eval_crank) (by eval_crank)
      (by eval_crank) (by eval_crank)
  · exact crank_example_case (setup FEED_PYTH_V2 0 (recorded 1 1000 1000 100)) 100 (crank_fits _ _ _ _)
      ⟨by decide, rfl, by unfold setup; exact bytes_size _ _, by eval_crank⟩
      (by eval_crank) (by eval_crank) (by eval_crank) (by eval_crank)
      (by eval_crank) (by eval_crank)
  · exact runs hoursData 200 hours_fits hours_run
      (by eval_crank) (by eval_crank) (by eval_crank) (by eval_crank)

#print axioms initExample
#print axioms recordExample
#print axioms crankExample
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterRuns."

end Percolator.Oracles.Proofs.AdapterRuns
