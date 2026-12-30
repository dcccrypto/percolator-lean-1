import LeanSVM.Verify.CallLamports
import LeanSVM.Verify.ExampleHistory
import Percolator.Reward.Proofs.HistoryVault
import Percolator.Reward.Proofs.ClaimArrivesRule
import Percolator.Reward.Proofs.ClaimArrivesStart
import Percolator.Reward.Proofs.InitRewardWitness

/-!
# Percolator.Reward.Proofs.HistoryWitness

The start of one history on which the premises of the money sentences hold, so they are not empty: from a chain on which
the program owns nothing, the accounts of a reward are made, `InitReward` sets it up and `StartEpoch` claims 500,000
from Percolator Core. `HistoryWitnessClaim` ends it with two bids, the settlement and two paid claims.

One thing is assumed: the program's addresses do not include Core's vault. It is true unless SHA-256 has a collision,
and no computation can show it.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.HistoryWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Core.Abi
open Percolator.Core.Audit.PotPayout (exampleDex)
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority)
open Percolator.Reward.Proofs.InitReward (wTargetMint wTargetEscrow vaultData)
open Percolator.Reward.Proofs.ClaimArrivesWitness (market cpi claimAccounts)

def wReceipt : Pubkey := ⟨31, 31, 32, 33⟩
def wReceipt2 : Pubkey := ⟨35, 31, 32, 33⟩
def wBidder : Pubkey := ⟨40, 41, 42, 43⟩
def wSource : Pubkey := ⟨150, 151, 152, 153⟩
def wBidderQuote : Pubkey := ⟨160, 161, 162, 163⟩

/-- The history is of one of two kinds: the bids are wrapped SOL, or a token of the project's own. -/
class Kind where
  wrapped : Bool
variable [K : Kind]

-- Decide it, for both kinds where the goal depends on the kind.
set_option hygiene false in
macro "kinds" : tactic => `(tactic| first
  | decide +kernel
  | (cases K with | mk w => cases w <;> decide +kernel))

def tMint : Pubkey := if Kind.wrapped then Audit.InitReward.wrappedSol else wTargetMint
/-- What a token account of the target says it is: wrapped SOL or not. -/
def flag : UInt32 := if Kind.wrapped then 1 else 0

/-- The target mint, with a supply of 1,000,000. -/
def targetData : ByteArray :=
  ⟨⟨List.replicate 36 0 ++ u64ToLeBytes 1000000 ++ [6, 1] ++ List.replicate 36 0⟩⟩

/-- A token account of `mint` that holds `amount` of `owner`. -/
def tokenData (mint owner : Pubkey) (amount : UInt64) : ByteArray :=
  ⟨⟨pubkeyToBytes mint ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0⟩⟩

/-- A token account of the target. A wrapped SOL one holds its reserve and as many lamports as tokens. -/
def targetAccount (owner : Pubkey) (amount : UInt64) : ByteArray :=
  if Kind.wrapped then ⟨⟨pubkeyToBytes tMint ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ List.replicate 36 0 ++
    [1, 1, 0, 0, 0] ++ u64ToLeBytes 890 ++ List.replicate 44 0⟩⟩
  else tokenData tMint owner amount

/-- The accounts that others own: Core, its DEX, market and vault, the quote mint, the reward's two empty token
    accounts, and a bidder with 1,000,000 target tokens and an empty quote account. -/
def others : List ChainAcct :=
  [⟨abiVaultPid, Pubkey.zero, 1, ByteArray.empty, true⟩, exampleDex, market,
    abiMintAcct, openVaultAcct,
    mkTokAcct abiWDestKey wAuthority 0, ⟨tMint, splTokenProgId, 1000, targetData, false⟩,
    ⟨wTargetEscrow, splTokenProgId, 1000000, targetAccount wAuthority 0, false⟩,
    ⟨wBidder, Pubkey.zero, 1000, ByteArray.empty, false⟩,
    ⟨wSource, splTokenProgId, if Kind.wrapped then 1001000 else 1000, targetAccount wBidder 1000000, false⟩,
    ⟨wBidderQuote, splTokenProgId, 1000, tokenData abiWMintKey wBidder 0, false⟩]

def blankEpoch : ChainAcct := ⟨wEpoch, wPid, 1000, ⟨⟨List.replicate 96 0⟩⟩, false⟩

/-- A blank account of the program that a receipt will use. -/
def blankReceipt (k : Pubkey) : ChainAcct := ⟨k, wPid, 1000, ⟨⟨List.replicate 120 0⟩⟩, false⟩

def withConfig (data : List UInt8) : Chain :=
  WitnessAuto.mkChain 60 (⟨wConfig, wPid, 1000, ⟨⟨data⟩⟩, false⟩ :: blankEpoch :: blankReceipt wReceipt ::
    blankReceipt wReceipt2 :: others)

def c₀ : Chain := WitnessAuto.mkChain 60 others
def c₁ : Chain := withConfig (List.replicate 336 0)
def c₂ : Chain := withConfig (Audit.InitReward.record 253 6 abiVaultPid abiDexKey abiWMktKey abiWMintKey abiWDestKey
  tMint wTargetEscrow 100 1000 1000000 0 1)

def dep : Deployment :=
  { progId := wPid, entrypoint := dispatch,
    isOffCurve := fun k => Ed25519.isOffCurveBytes (pubkeyToBytes k) = true,
    isProgPda := fun k => ∃ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid k = true,
    userSigns := fun _ => True, pdaSigns := fun _ => False }

omit K in
theorem addresses : ProgramAddresses dep := fun seeds _ matched =>
  ⟨⟨seeds, matched⟩, ((DslPdaQuery.pdaMatchesBytes_eq_true_iff ..).mp matched).2, fun h => h⟩

/-- The lamports of the reward's escrow, more than the rent minimum of a token account. -/
def wFloor : Nat := 1000000

/-- The address of this reward's authority holds no multisig, and is no key whose tokens anybody can burn. -/
theorem authorityAlone (c : Chain) (bump : (rewardAt c wConfig).pdaBump = 253)
    (same : c.acctOrEmpty wAuthority = c₂.acctOrEmpty wAuthority) : AuthorityAlone c wPid wConfig := by
  intro _ k is
  have mine : IsAuthority c wPid wConfig wAuthority := by
    unfold IsAuthority
    rw [bump]
    kinds
  have key : k = wAuthority := by
    unfold IsAuthority at is mine
    exact pubkeyToBytes_injective (((DslPdaQuery.pdaMatchesBytes_eq_true_iff ..).mp is).1.symm.trans
      ((DslPdaQuery.pdaMatchesBytes_eq_true_iff ..).mp mine).1)
  subst key
  refine ⟨by decide, by decide, fun shaped => ?_⟩
  rw [same] at shaped
  exact absurd shaped.2 (by kinds)

omit K in
/-- Where the reward already is and the rent is the default one. -/
theorem solRent {c c' : Chain} (was : IsReward c wPid wConfig) (rent : c.rent = {}) :
    SolRent wFloor wPid wConfig c c' := fun _ _ =>
  ⟨fun _ => by rw [rent]; decide, fun no => absurd was no⟩

/-! ### The accounts are made -/

theorem made : AgaveExternalIxStep systemProgId dep.isOffCurve dep.isProgPda dep.userSigns c₀ c₁ := by
  have apart : ∀ a ∈ others, a.key ≠ wConfig ∧ a.key ≠ wEpoch ∧ a.key ≠ wReceipt ∧ a.key ≠ wReceipt2 := by
    kinds
  have kept : ∀ k a, c₀.accts k = some a → c₁.accts k = some a := fun k a was => by
    have found : others.find? (fun a => a.key == k) = some a := was
    have key : a.key = k := c₀.keysConsistent k a was
    have out := apart a (List.mem_of_find?_eq_some found)
    rw [c₁, withConfig, WitnessAuto.mkChain_accts,
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, ← key] using Ne.symm out.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, ← key, blankEpoch] using Ne.symm out.2.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, ← key, blankReceipt] using Ne.symm out.2.2.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, ← key, blankReceipt] using Ne.symm out.2.2.2)]
    exact found
  refine
    { slotMono := Nat.le_refl _
      ownerRule := fun k a was _ => ⟨a.lamports, Nat.le_refl _, kept k a was⟩
      assignZeroInit := fun target k a' _ before now owned i inside => ?_
      splTokenRule := fun is => absurd is (by decide) }
  rw [c₁, withConfig, WitnessAuto.mkChain_accts] at now
  have listed := List.mem_of_find?_eq_some now
  have zeros (n i : Nat) : byteArrayRead ⟨⟨List.replicate n 0⟩⟩ i = 0 := by
    unfold byteArrayRead
    split
    · exact List.getElem_replicate ..
    · rfl
  rcases List.mem_cons.mp listed with rfl | listed
  · exact zeros 336 i
  rcases List.mem_cons.mp listed with rfl | listed
  · exact zeros 96 i
  rcases List.mem_cons.mp listed with rfl | listed
  · exact zeros 120 i
  rcases List.mem_cons.mp listed with rfl | listed
  · exact zeros 120 i
  have was : c₀.accts k = some a' := by
    have key : a'.key = k := by
      have at_ : (withConfig (List.replicate 336 0)).accts k = some a' := by
        rw [withConfig, WitnessAuto.mkChain_accts]
        exact now
      exact (withConfig (List.replicate 336 0)).keysConsistent k a' at_
    subst key
    simp only [others, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (cases K with | mk w => cases w <;> rfl)
  rcases before with none_ | ⟨a, is, other⟩
  · exact absurd (none_.symm.trans was) (by simp)
  obtain rfl : a = a' := Option.some.inj (is.symm.trans was)
  exact absurd owned other

theorem madeStep : EntryStep dep c₀ (.other systemProgId) c₁ :=
  .other (by change systemProgId ≠ wPid; decide) made rfl

/-! ### `InitReward` -/

def initMetas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨abiVaultPid, false⟩, ⟨abiDexKey, false⟩, ⟨abiWMktKey, false⟩, ⟨wAuthority, false⟩,
    ⟨abiWMintKey, false⟩, ⟨abiWDestKey, false⟩, ⟨tMint, false⟩, ⟨wTargetEscrow, false⟩,
    ⟨splTokenProgId, false⟩]

noncomputable def init : Audit.InitReward.Call :=
  { c := c₁, pid := wPid, sg := [wConfig], ix := Percolator.Reward.Proofs.InitReward.initIx, metas := initMetas,
    cpi := cpi, linked := [], returns := fun _ _ => none, enough := Nat.le_refl _,
    fits := ⟨by kinds, by kinds, by kinds⟩, opcode := by kinds,
    policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy, unlinked := unlinked_nil }

theorem initReady : Percolator.Reward.Audit.InitReward.Ready init := by
  refine
    { lengths := ⟨rfl, by kinds⟩
      distinct := by unfold Attempt.Distinct; kinds
      funded := fun a listed => ?_
      config := ⟨List.mem_singleton.mpr rfl, by change metaIsWritable initMetas wConfig = true; kinds,
        by kinds, by kinds, by kinds⟩
      dex := ⟨by kinds, by kinds, by kinds, by kinds⟩
      market := ⟨by kinds, by kinds, by kinds, by kinds, by kinds⟩
      authority := ⟨253, by unfold CanonicalBump; kinds⟩
      vaults := ⟨by kinds, by kinds, ?_, ?_, by kinds, by kinds⟩
      mints := ?_
      numbers := by unfold Audit.InitReward.LimitsOk; kinds }
  · unfold Audit.InitReward.EmptyVault
    kinds
  · unfold Audit.InitReward.EmptyVault
    kinds
  · unfold Audit.InitReward.IsMint Audit.InitReward.NoFreeze
    kinds
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> kinds

theorem initOk : init.ok := Percolator.Reward.Proofs.InitReward.setUpWorks _ initReady

/-- Said of any such call, because the kernel would run the program to compare the one above. -/
theorem leavesConfig (d : Audit.InitReward.Call) (ok : d.ok) (on : d.c = c₁) (metas : d.metas = initMetas)
    (configKey : d.config.key = wConfig) (known : CanonicalBump d.seeds d.pid d.authority.key 253)
    (bytes : Audit.InitReward.record 253 (Audit.InitReward.decimals d.quoteMint.old)
      d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key
      d.targetMint.key d.targetEscrow.key d.epochSlots d.minBatch d.rate
        d.market.before.marketId d.minRate =
      (c₂.acctOrEmpty wConfig).data.data.toList) : d.committed = c₂ := by
  obtain ⟨bump, canonical, data⟩ := Percolator.Reward.Proofs.InitReward.configRecords _ ok
  obtain ⟨shape, _, _⟩ := Percolator.Reward.Proofs.InitReward.nothingElseChanges _ ok
  obtain rfl : bump = 253 := (Prod.mk.inj (Option.some.inj (canonical.symm.trans known))).2
  change d.committed.acctOrEmpty d.config.key =
    { d.c.acctOrEmpty d.config.key with data := (d.committed.acctOrEmpty d.config.key).data } at shape
  have lives : (d.committed.acctOrEmpty d.config.key).lamports ≠ 0 := by
    rw [shape, on, configKey]
    change (c₁.acctOrEmpty wConfig).lamports ≠ 0
    kinds
  have after : d.config.after = (d.committed.acctOrEmpty d.config.key).data :=
    congrArg (·.data) (Attempt.after_acct ok (.inl lives))
  rw [after, bytes] at data
  rw [ByteArray.ext (Array.toList_inj.mp data), on, configKey] at shape
  rw [configKey] at lives
  refine ExampleHistory.committed_accts ok (by rw [on]; rfl) (funext fun k => ?_)
  by_cases is : k = wConfig
  · subst is
    rw [ExampleHistory.accts_of lives, shape]
    rfl
  have readonly : metaIsWritable d.metas k = false := by
    simp [metas, metaIsWritable, initMetas, Ne.symm is]
  have same : d.committed.accts k = c₁.accts k := by
    obtain ⟨post, left⟩ := ExampleHistory.committed_eq ok
    rw [left, Handler.commitIx_untouched post k readonly, on]
  have skip (data : List UInt8) : (withConfig data).accts k =
      (blankEpoch :: blankReceipt wReceipt :: blankReceipt wReceipt2 :: others).find? (fun a => a.key == k) := by
    rw [withConfig, WitnessAuto.mkChain_accts,
      List.find?_cons_of_neg (by simpa only [beq_iff_eq] using Ne.symm is)]
  rw [same, c₁, c₂, skip, skip]

/-- What `InitReward` leaves is the chain with the record in the config. -/
theorem initLeaves : init.committed = c₂ :=
  leavesConfig init initOk rfl rfl rfl (by unfold CanonicalBump; kinds) (by kinds)

/-! ### `StartEpoch` -/

noncomputable def start : Audit.StartEpoch.Call :=
  { c := c₂, pid := wPid, sg := [wEpoch], ix := ⟨⟨[1]⟩⟩, metas := Percolator.Reward.Proofs.ClaimArrivesWitness.metas,
    cpi := cpi, linked := [pubkeyToBytes abiVaultPid], returns := fun _ _ => none, enough := by kinds,
    fits := ⟨by kinds, by kinds, by kinds⟩, opcode := by kinds,
    policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy,
    unlinked := by unfold PinnedUnlinked; kinds }

theorem claims : start.claim = 500000 := by kinds

theorem startOk : start.ok := by
  refine Percolator.Reward.Proofs.StartEpoch.works start ?_ (fun _ => ?_) ?_
  · refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
    all_goals
      first
        | kinds
        | (unfold Attempt.Distinct
           kinds)
        | (unfold IsRecord
           kinds)
        | (change metaIsWritable _ _ = true
           kinds)
        | exact List.mem_cons_self ..
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
        | kinds
        | (change metaIsWritable _ _ = true
           kinds)
  · exact Percolator.Reward.Proofs.ClaimArrivesWitness.accepts_of start rfl (by kinds) claims
      (by kinds) (by kinds) (fun a member => by
        simp only [claimAccounts, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals (cases K with | mk w => cases w <;> rfl)) (by kinds)

/-! ### The history -/

/-- A successful call of the program is a step, if what the sentences assume about other programs holds for it. -/
theorem stepOf {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ok : d.ok) (ours : d.pid = wPid)
    (good : CalleeKeepsTokenRule dep d.c.rent d.cpi ∧
      CoreRuns dep wConfig d.c (.ours d.metas d.sg d.ix d.calls) d.cpi d.linked)
    (signers : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns d.sg)
    (was : IsReward d.c wPid wConfig) (bump : (rewardAt d.c wConfig).pdaBump = 253) (rent : d.c.rent = {})
    (same : d.c.acctOrEmpty wAuthority = c₂.acctOrEmpty wAuthority) :
    MoneyStep dep wConfig wFloor d.c (.ours d.metas d.sg d.ix d.calls) d.committed ∧ d.committed.slot = d.c.slot := by
  obtain ⟨post, ran, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [d.result_of_run ran accepted]
  have calls : post.cpiCalls = d.calls := by
    unfold Attempt.calls
    rw [d.result_of_run ran accepted]
  have policy := d.policy
  have start : d.start = { serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi with
      linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } := rfl
  rw [start] at ran
  rw [ours] at ran policy
  refine ⟨⟨?_, authorityAlone d.c bump same, solRent was rent⟩, by rw [committed]; rfl⟩
  exact ⟨d.cpi, d.linked, d.returns, post, good, policy, signers, d.fits, d.unlinked, ran, calls, committed,
      by rw [show dep.progId = d.pid from ours.symm]; exact accepted⟩

theorem nobody : ∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId := fun k => by
  have each : ∀ a ∈ others, a.owner ≠ wPid := by kinds
  unfold Chain.acctOrEmpty
  cases found : c₀.accts k with
  | none => exact (by decide : (Pubkey.zero : Pubkey) ≠ wPid)
  | some a =>
    rw [c₀, WitnessAuto.mkChain_accts] at found
    exact each a (List.mem_of_find?_eq_some found)

theorem startsNew : StartsNew dep.progId c₀ where
  unowned := nobody
  funded := fun k a found => by
    have each : ∀ a ∈ others, a.lamports ≠ 0 := by kinds
    rw [c₀, WitnessAuto.mkChain_accts] at found
    exact each a (List.mem_of_find?_eq_some found)

end Percolator.Reward.Proofs.HistoryWitness
