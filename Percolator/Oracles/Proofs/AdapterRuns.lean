import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.CallAccepted
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.HandlerContract
import LeanSVM.Verify.WitnessAuto
import Percolator.Oracles.Proofs.AdapterCrank
import Percolator.Oracles.Proofs.AdapterInit
import Percolator.Oracles.Proofs.AdapterCrankPromises
import Percolator.Oracles.Proofs.AdapterRecordPromises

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
open LeanSVM.Verify.WitnessAuto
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
  ⟨market, core, 1_000_000, bytes Percolator.Rec.Market.size.toNat [(0, u32ToLeBytes MAGIC_MARKET), (8, u64 7), (16, key dex), (48, key authority),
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
  bytes Rec.Adapter.size.toNat
    ([(Rec.Adapter.dexOff.toNat, key dex), (Rec.Adapter.marketIdOff.toNat, u64 7),
    (0, u32ToLeBytes Percolator.Oracle.Rec.Adapter.marker), (Rec.Adapter.pdaBumpOff.toNat, [bump]),
    (Rec.Adapter.feedTypeOff.toNat, [format]), (Rec.Adapter.flagsOff.toNat, [flags]),
    (Rec.Adapter.percProgOff.toNat, key core), (Rec.Adapter.marketOff.toNat, key market),
    (Rec.Adapter.feedAccountOff.toNat, key feed), (Rec.Adapter.maxFeedAgeOff.toNat, u64 50),
    (Rec.Adapter.maxConfBpsOff.toNat, u64 100), (Rec.Adapter.feedOwnerOff.toNat, key source),
    (Rec.Adapter.feedIdOff.toNat, key pythId)] ++ extra)

def adapterAccount (data : ByteArray) : ChainAcct := ⟨adapter, pid, 1_000_000, data, false⟩

def chain (accounts : List ChainAcct) : Chain := mkChain 100 accounts (unixTimestamp := 1000)

/-! ### Init -/

theorem authority_signs :
    CanonicalBump (Percolator.Oracles.Audit.AdapterInit.seeds adapter) pid authority bump := by
  unfold CanonicalBump
  decide +kernel


/-- An example works if its run ends well and Solana accepts what it left. Both are computed. -/
theorem ok_of_run {op : UInt8} {n : Nat} (d : Attempt Adapter.dispatch op n)
    (good : acceptedAfter d.c d.metas d.sg d.pid (Adapter.dispatch ACC_MEM_LO d.start) = true) : d.ok :=
  d.ok_of_check good


def initData (hasQuote : UInt8) : ByteArray :=
  ⟨⟨[0, hasQuote, FEED_CUSTOM, if hasQuote = 1 then FEED_CUSTOM else 0] ++ u64 50 ++ u64 100 ++
    List.replicate 64 0 ++ [0] ++ u64 0 ++ u64 0⟩⟩

def fresh : ByteArray := bytes Rec.Adapter.size.toNat []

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

/-- What an `Init` of these chains asks, but for the quote feed: computed. -/
local macro "init_allowed" : tactic => `(tactic|
  refine
    { accounts := ⟨rfl, by unfold Attempt.Distinct; decide +kernel⟩, length := rfl
      args := by constructor <;> decide +kernel
      signed := ⟨List.mem_singleton_self adapter, show metaIsWritable (initMetas _) adapter = true by decide +kernel⟩
      fresh := by unfold IsRecord; decide +kernel
      authority := ⟨bump, authority_signs⟩
      market := by unfold IsRecord; decide +kernel
      named := by decide +kernel, feed := by decide +kernel
      quote := ?_ })

theorem initExample : Percolator.Oracles.Audit.AdapterInit.Example := by
  intro hasQuote small
  have two : hasQuote = 0 ∨ hasQuote = 1 := by
    have le : hasQuote.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp small
    by_cases zero : hasQuote.toNat = 0
    · exact .inl (UInt8.toNat_inj.mp zero)
    · exact .inr (UInt8.toNat_inj.mp (show hasQuote.toNat = 1 by omega))
  rcases two with rfl | rfl
  · refine ⟨initCall 0 (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel), rfl,
      AdapterInit.works _ ?_⟩
    init_allowed
    exact fun has => absurd has (by decide +kernel)
  · refine ⟨initCall 1 (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel), rfl,
      AdapterInit.works _ ?_⟩
    init_allowed
    exact fun _ => ⟨_, rfl, by decide +kernel⟩

/-! ### Record -/

def sideKey (quote : Bool) : Pubkey := if quote then quoteFeed else feed

/-- An adapter that reads both its feeds in `format`. -/
def recordData (format : UInt8) : ByteArray :=
  setup format FLAG_HAS_QUOTE [(Rec.Adapter.quoteFeedTypeOff.toNat, [format]),
    (Rec.Adapter.quoteFeedOff.toNat, key quoteFeed), (Rec.Adapter.quoteFeedOwnerOff.toNat, key source)]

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

private theorem some_of {α β : Type} {e : Except α β} (is : e.toOption.isSome = true) : ∃ r, e = .ok r := by
  cases e with
  | ok r => exact ⟨r, rfl⟩
  | error _ => exact Bool.noConfusion is

/-- What a `Record` of these chains asks: computed. -/
local macro "record_allowed" : tactic => `(tactic|
  first
    | exact some_of (by decide +kernel)
    | refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
        show metaIsWritable _ adapter = true by decide +kernel, by unfold IsRecord; decide +kernel,
        by decide +kernel, by decide +kernel⟩)

theorem recordExample : Audit.AdapterRecord.SomeCallSucceeds := by
  intro kind less
  have eight : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7 := by
    have := UInt8.lt_iff_toNat_lt.mp less
    simp only [← UInt8.toNat_inj, UInt8.reduceToNat] at this ⊢
    omega
  have records (d : Record)
      (may : 2 ≤ d.ix.size ∧ d.kind < 8 ∧ d.adapter.key ≠ d.feed.key ∧ d.adapter.writable ∧
        IsRecord d.adapter.old d.pid Rec.Adapter.size Rec.Adapter.marker ∧
        (d.quote = true → d.adapter.before.flags &&& FLAG_HAS_QUOTE ≠ 0) ∧
        Audit.AdapterRecord.feedOf d.adapter.before d.quote = (d.format, d.feed.key, d.feed.old.owner))
      (reads : ∃ r, d.Reads r) : d.ok := by
    obtain ⟨long, less, apart, writable, record, quote, fixed⟩ := may
    exact (AdapterRecordPromises.whoCan.2 d).mpr ⟨long, less, apart, writable, record, quote, fixed, reads⟩
  rcases eight with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨recordCall false 0 ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl, records _ ?_ ?_⟩
    all_goals record_allowed
  · refine ⟨recordCall false 1 ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl, records _ ?_ ?_⟩
    all_goals record_allowed
  · refine ⟨recordCall false 2 ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl, records _ ?_ ?_⟩
    all_goals record_allowed
  · refine ⟨recordCall false 3 ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl, records _ ?_ ?_⟩
    all_goals record_allowed
  · refine ⟨recordCall true 0 ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl, records _ ?_ ?_⟩
    all_goals record_allowed
  · refine ⟨recordCall true 1 ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl, records _ ?_ ?_⟩
    all_goals record_allowed
  · refine ⟨recordCall true 2 ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl, records _ ?_ ?_⟩
    all_goals record_allowed
  · refine ⟨recordCall true 3 ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl, records _ ?_ ?_⟩
    all_goals record_allowed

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
  [(Rec.Adapter.baseSeenOff.toNat, u64 id), (Rec.Adapter.baseLiveOff.toNat, u64 live),
    (Rec.Adapter.baseIdOff.toNat, u64 id), (Rec.Adapter.basePriceOff.toNat, u64 100_000_000),
    (Rec.Adapter.baseTimeOff.toNat, u64 time), (Rec.Adapter.baseLookedAtOff.toNat, u64 looked)]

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

/-- The stand-in Core accepts every call, on accounts of a size that an account can have. -/
private theorem accepting_accepts (data : List UInt8) (accounts : List (Pubkey × Bool × Bool)) (c : Chain)
    (small : ∀ a ∈ accounts, (c.acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
    Accepts accepting core data accounts c := by
  intro mem inv shown
  have is : memReadPubkey mem inv.progKeyPtr = core :=
    pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem mem inv.progKeyPtr).symm.trans shown.program)
  have other : ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := by
    rintro (token | system)
    · exact absurd ((congrArg (·.w0) is).symm.trans token.1) (by decide)
    · have zero : memIsZero32 mem inv.progKeyPtr = true := system
      unfold memIsZero32 at zero
      rw [show memReadU64 mem inv.progKeyPtr = core.w0 from congrArg (·.w0) is,
        show memReadU64 mem (inv.progKeyPtr + 8) = core.w1 from congrArg (·.w1) is,
        show memReadU64 mem (inv.progKeyPtr + 16) = core.w2 from congrArg (·.w2) is,
        show memReadU64 mem (inv.progKeyPtr + 24) = core.w3 from congrArg (·.w3) is] at zero
      exact absurd zero (by decide)
  refine ⟨mem, ite_eq_right other, Presents.within_limits shown (fun info member _ => ?_) (fun _ _ => rfl)⟩
  have listed : cpiSnapshot mem info ∈ accounts.map fun a => CpiAccountSnapshot.of (c.acctOrEmpty a.1) :=
    shown.infos ▸ List.mem_map_of_mem member
  obtain ⟨a, among, same⟩ := List.mem_map.mp listed
  have length : ∀ (n : Nat) (p : Ptr), (memReadBytes mem p n).length = n := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun p => congrArg (· + 1) (ih (p + 1))
  have size : (c.acctOrEmpty a.1).data.size = info.dataLen.toNat :=
    (congrArg (fun s => s.data.length) same).trans (length _ _)
  exact UInt64.le_iff_toNat_le.mpr (size ▸ small a among)

/-- One example, from what is stored in the adapter. -/
theorem runs {feed : UInt8} {afterHours : Bool} (data : ByteArray) (slot : UInt64)
    (fits : AgaveTxBounds (crankChain data slot) crankMetas [] crankIx)
    (good : (crankCall data slot fits).ok)
    (stored : (Rec.Adapter.readBytes data).pdaBump = bump) (format : (Rec.Adapter.readBytes data).feedType = feed)
    (hybrid : (crankCall data slot fits).facts.limits.hybrid = afterHours)
    (old : let x := (crankCall data slot fits).facts
      freshAt (x.pyth false) x.now (x.side false).time x.limits.maxAge = !afterHours) :
    ∃ d : Crank, d.ok ∧ CanonicalBump (Audit.AdapterInit.seeds d.adapter.key) d.pid d.authority.key
      d.adapter.before.pdaBump ∧ d.adapter.before.feedType = feed ∧ d.facts.limits.hybrid = afterHours ∧
      (Young (d.facts.pyth false) d.facts.now d.facts.limits.maxAge (d.facts.side false).time ↔
        afterHours = false) := by
  refine ⟨crankCall data slot fits, good, ?_, format, hybrid, ?_⟩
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
  setup FEED_CUSTOM FLAG_HYBRID_AH ([(Rec.Adapter.averageOff.toNat, u64 100_000_000), (Rec.Adapter.movedAtOff.toNat, u64 100)] ++ recorded 0 100 100 200)

theorem hours_fits : AgaveTxBounds (crankChain hoursData 200) crankMetas [] crankIx :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩

/-- A Crank of these chains succeeds: it is allowed, and the stand-in Core accepts it. -/
private theorem cranks (data : ByteArray) (slot : UInt64)
    (fits : AgaveTxBounds (crankChain data slot) crankMetas [] crankIx)
    (stored : (Rec.Adapter.readBytes data).pdaBump = bump)
    (adapter_ : IsRecord (adapterAccount data) pid Rec.Adapter.size Rec.Adapter.marker)
    (same : ((Rec.Adapter.readBytes data).percProg, (Rec.Adapter.readBytes data).market,
        (Rec.Adapter.readBytes data).dex, (Rec.Adapter.readBytes data).marketId) =
      (core, market, (Percolator.Rec.Market.readBytes marketAccount.data).dex,
        (Percolator.Rec.Market.readBytes marketAccount.data).marketId))
    (price : ∃ u, (crankCall data slot fits).facts.decides = .ok u)
    (small : ∀ a ∈ (crankCall data slot fits).asked,
      ((crankChain data slot).acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
    (crankCall data slot fits).ok := by
  have marketHere : IsRecord ⟨market, core, 1_000_000, marketAccount.data, false⟩ core Percolator.Rec.Market.size
      Percolator.Rec.Market.marker := by unfold IsRecord; decide +kernel
  have writable : (crankCall data slot fits).market.writable :=
    show metaIsWritable crankMetas market = true by decide +kernel
  refine AdapterCrankPromises.works _ ?_ ?_ ⟨rfl, fun u _ => accepting_accepts _ _ _ small⟩
  · refine ⟨?_, adapter_, marketHere, writable, same, price⟩
    change ([adapter, market, authority, core] : List Pubkey).Nodup
    decide
  · change LeanSVM.Verify.DslPdaExt.IsProgramAddress (Audit.AdapterInit.seeds adapter) (Rec.Adapter.readBytes data).pdaBump pid authority
    rw [stored]
    exact AdapterCrankPromises.of_canonical authority_signs

theorem crankExample : ∀ k ∈ [(FEED_CUSTOM, false), (FEED_PYTH_V2, false), (FEED_CUSTOM, true)], ∃ d : Crank,
    d.ok ∧ CanonicalBump (Audit.AdapterInit.seeds d.adapter.key) d.pid d.authority.key d.adapter.before.pdaBump ∧
    d.adapter.before.feedType = k.1 ∧ d.facts.limits.hybrid = k.2 ∧
    (Young (d.facts.pyth false) d.facts.now d.facts.limits.maxAge (d.facts.side false).time ↔ k.2 = false) := by
  intro k listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact runs (setup FEED_CUSTOM 0 (recorded 1 100 100 100)) 100 ⟨by decide, by decide +kernel, by decide +kernel⟩
      (cranks _ _ _ (by decide +kernel) (by unfold IsRecord; decide +kernel) (by decide +kernel) (some_of (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact runs (setup FEED_PYTH_V2 0 (recorded 1 1000 1000 100)) 100 ⟨by decide, by decide +kernel, by decide +kernel⟩
      (cranks _ _ _ (by decide +kernel) (by unfold IsRecord; decide +kernel) (by decide +kernel) (some_of (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact runs hoursData 200 hours_fits
      (cranks _ _ _ (by decide +kernel) (by unfold IsRecord; decide +kernel) (by decide +kernel) (some_of (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- After hours: the feed last published in slot 100, the average has its price and so has the mark. -/
def arrived : Percolator.Oracles.Audit.AdapterCrank.Facts where
  side _ := ⟨1, true, 1, 100_000_000, 0, 100, 200⟩
  pyth _ := false
  hasQuote := false
  average := ⟨100_000_000, 100⟩
  limits := ⟨50, 100, true, true, 1000⟩
  market := ⟨100_000_000, 100, 100, false⟩
  now := ⟨200, 1000⟩

/-- No crank of it: it would only make the old price look new. While the mark is still on the way, there is one. -/
theorem arrivedIsRefused : arrived.decides = .error Percolator.OracleAdapter.OErr.feedStale ∧
    ({ arrived with market := ⟨99_000_000, 100, 100, false⟩ }).decides = .ok 99_990_000 ∧
    ({ arrived with market := ⟨99_900_000, 100, 100, false⟩ }).decides = .ok 100_000_000 := ⟨rfl, rfl, rfl⟩

#print axioms initExample
#print axioms recordExample
#print axioms crankExample
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterRuns."

end Percolator.Oracles.Proofs.AdapterRuns
