import LeanSVM.Verify.WitnessAuto
import Percolator.Incentives.Audit.Example
import Percolator.Incentives.Proofs.AddFirstWorks
import Percolator.Incentives.Proofs.Claim
import Percolator.Incentives.Proofs.Init
import Percolator.Incentives.Proofs.OpenCheckpointWorks
import Percolator.Incentives.Proofs.OpenPoolWorks
import Percolator.Incentives.Proofs.SubmitWorks

/-!
# Percolator.Incentives.Proofs.Example

One history with a paying claim: `Init`, `AddFirst`, `OpenCheckpoint`, `OpenPool`, `Submit`, `Claim`.
-/
set_option autoImplicit false

namespace Percolator.Incentives.ExampleProof
open LeanSVM LeanSVM.Verify Percolator.Incentives

abbrev pid : Pubkey := ⟨1, 0, 0, 0⟩
abbrev cfgKey : Pubkey := ⟨2, 0, 0, 0⟩
abbrev mintKey : Pubkey := ⟨3, 0, 0, 0⟩
/-- Pays the rent, owns the receipt and signs. -/
abbrev user : Pubkey := ⟨4, 0, 0, 0⟩
abbrev rewarded : Pubkey := ⟨5, 0, 0, 0⟩
abbrev receiptProg : Pubkey := ⟨6, 0, 0, 0⟩
abbrev receiptKey : Pubkey := ⟨7, 0, 0, 0⟩
abbrev destKey : Pubkey := ⟨8, 0, 0, 0⟩
abbrev gov : Pubkey := ⟨9, 0, 0, 0⟩

/-! The four program addresses of these keys. -/
abbrev authKey : Pubkey :=
  ⟨5913215758099806965, 18370661728252466956, 9666360335052257595, 10045204889208664086⟩
abbrev targetKey : Pubkey :=
  ⟨10245291241474939144, 10112757215687263399, 13263060736476909706, 13657088116308609377⟩
abbrev chkKey : Pubkey :=
  ⟨5248171408386327164, 10293021130281220693, 3714376980258792839, 17659455879743437042⟩
abbrev poolKey : Pubkey :=
  ⟨5958668699234303227, 3823617188729619375, 1747273447322811362, 16774319842532338750⟩

theorem authAt : AtCanonical (u32ToLeBytes seedMint ++ pubkeyToBytes cfgKey) pid authKey :=
  ⟨255, by unfold CanonicalBump; decide +kernel⟩
theorem targetAt' : AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes cfgKey ++ pubkeyToBytes rewarded) pid
    targetKey := ⟨253, by unfold CanonicalBump; decide +kernel⟩
theorem chkAt : AtCanonical (u32ToLeBytes seedCheckpoint ++ pubkeyToBytes cfgKey ++ pubkeyToBytes receiptKey) pid
    chkKey := ⟨251, by unfold CanonicalBump; decide +kernel⟩
theorem poolAt' : AtCanonical (u32ToLeBytes seedPool ++ pubkeyToBytes targetKey ++ u64ToLeBytes 0) pid poolKey :=
  ⟨253, by unfold CanonicalBump; decide +kernel⟩

def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
def zeros (n : Nat) : List UInt8 := List.replicate n 0

def cfgAcct (who : Pubkey) : ChainAcct := ⟨cfgKey, who, 10000000, bytes (zeros 208), false⟩
def mintAcct : ChainAcct :=
  ⟨mintKey, splTokenProgId, 1, bytes (u32ToLeBytes 1 ++ pubkeyToBytes authKey ++ u64ToLeBytes 0 ++ [6, 1] ++
    zeros 36), false⟩
def userAcct : ChainAcct := ⟨user, systemProgId, 1000000000000, ByteArray.empty, false⟩
/-- A vault receipt of 1000 shares. -/
def receiptAcct : ChainAcct :=
  ⟨receiptKey, receiptProg, 1, bytes (u32ToLeBytes 0x524C5650 ++ zeros 4 ++ pubkeyToBytes rewarded ++
    pubkeyToBytes user ++ u64ToLeBytes 1000 ++ zeros 72), false⟩
def destAcct : ChainAcct :=
  ⟨destKey, splTokenProgId, 1, bytes (pubkeyToBytes mintKey ++ pubkeyToBytes user ++ u64ToLeBytes 0 ++ zeros 36 ++
    [1] ++ zeros 56), false⟩

/-! What the longer histories of `ExampleLong` use as well: a second person with a receipt and a token account, and
the Governance program's proposals. -/

abbrev user2 : Pubkey := ⟨14, 0, 0, 0⟩
abbrev receipt2 : Pubkey := ⟨15, 0, 0, 0⟩
abbrev dest2 : Pubkey := ⟨16, 0, 0, 0⟩
abbrev rateProp : Pubkey := ⟨11, 0, 0, 0⟩
abbrev weightProp : Pubkey := ⟨12, 0, 0, 0⟩
abbrev addProp : Pubkey := ⟨17, 0, 0, 0⟩
/-- What a second target rewards. -/
abbrev rewarded2 : Pubkey := ⟨19, 0, 0, 0⟩

def user2Acct : ChainAcct := ⟨user2, systemProgId, 1000000000000, ByteArray.empty, false⟩
def receipt2Acct : ChainAcct :=
  ⟨receipt2, receiptProg, 1, bytes (u32ToLeBytes 0x524C5650 ++ zeros 4 ++ pubkeyToBytes rewarded ++
    pubkeyToBytes user2 ++ u64ToLeBytes 1000 ++ zeros 72), false⟩
def dest2Acct : ChainAcct :=
  ⟨dest2, splTokenProgId, 1, bytes (pubkeyToBytes mintKey ++ pubkeyToBytes user2 ++ u64ToLeBytes 0 ++ zeros 36 ++
    [1] ++ zeros 56), false⟩

/-- The realm gives every proposal another number. -/
def numberOf (k : Pubkey) : UInt64 := if k = weightProp then 8 else if k = addProp then 9 else 7

/-- A Governance proposal: `passed` 1 is passed, 2 vetoed. `named` is the target's address for a weight and the
rewarded account for a new target. -/
def propBytes (number : UInt64) (passed kind : UInt8) (named : Pubkey) (value : UInt64) : List UInt8 :=
  u32ToLeBytes PROPOSAL ++ [passed, kind, 0, 0] ++ pubkeyToBytes gov ++ u64ToLeBytes number ++ pubkeyToBytes named ++
  pubkeyToBytes receiptProg ++ u64ToLeBytes value ++ u64ToLeBytes 10 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0

def propAcct (k : Pubkey) (passed kind : UInt8) (named : Pubkey) (value : UInt64) : ChainAcct :=
  ⟨k, gov, 10000000, bytes (propBytes (numberOf k) passed kind named value), false⟩

def others : List ChainAcct :=
  [mintAcct, userAcct, receiptAcct, destAcct, user2Acct, receipt2Acct, dest2Acct,
    propAcct rateProp 1 SET_RATE rewarded 5000, propAcct weightProp 1 SET_WEIGHT targetKey 6000,
    propAcct addProp 1 ADD_TARGET rewarded2 0]

def chain (who : Pubkey) : Chain := WitnessAuto.mkChain 10 (cfgAcct who :: others)

def dep : Deployment := Deployment.anyone pid entry (fun _ => False) (fun _ => False)

/-- Schedule: 1000 an epoch of 100 slots, delay 2, at most 4 targets. -/
def initData : ByteArray :=
  bytes ([0] ++ u64ToLeBytes 1000 ++ u64ToLeBytes 0 ++ u64ToLeBytes 1000 ++ u64ToLeBytes 100 ++ u64ToLeBytes 2 ++
    u64ToLeBytes 4 ++ pubkeyToBytes gov ++ pubkeyToBytes gov)
/-- A vault target with the whole weight; the last one. -/
def addData : ByteArray := bytes ([5, 0] ++ pubkeyToBytes receiptProg ++ u64ToLeBytes 10000 ++ [1])

/-! ### Proof tools -/

/-- A transaction of a few small accounts is within Agave's bounds. -/
theorem small {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (count : ms.length ≤ 8)
    (sizes : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size ≤ 1000) (data : ix.size ≤ 200) :
    AgaveTxBounds c ms sg ix := by
  have add : ABI.accStrideRoundAdd.toNat ≤ 20000 := by decide
  have total : ∀ (rest : List TxAccMeta) (seen : List Pubkey),
      (∀ m ∈ rest, (c.acctOrEmpty m.key).data.size ≤ 1000) →
      totalAccsBytes (txAccSpecsAux c ms sg seen rest) ≤ rest.length * 30000 := by
    intro rest
    induction rest with
    | nil => intro _ _; exact Nat.zero_le _
    | cons m rest ih =>
      intro seen bound
      have here := bound m List.mem_cons_self
      have tail := ih (m.key :: seen) fun x h => bound x (List.mem_cons_of_mem _ h)
      have step : ∀ (s : SerializedAccSpec) (l : List SerializedAccSpec),
          totalAccsBytes (s :: l) = s.stride.toNat + totalAccsBytes l := fun _ _ => rfl
      rw [txAccSpecsAux, step, List.length_cons]
      refine Nat.le_trans (Nat.add_le_add (b := 30000) ?_ tail) (by omega)
      cases findKeyIdx m.key seen.reverse with
      | some j => show (8 : UInt64).toNat ≤ 30000; decide
      | none =>
        show (UInt64.ofNat (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd &&& ABI.align8Mask).toNat ≤ 30000
        rw [UInt64.toNat_and]
        refine Nat.le_trans Nat.and_le_left ?_
        rw [UInt64.toNat_add, UInt64.toNat_ofNat']
        omega
  refine ⟨by omega, fun m h => by have := sizes m h; omega, ?_⟩
  have all : totalAccsBytes (txAccSpecs c ms sg) ≤ ms.length * 30000 := total ms [] sizes
  have low : ACC_MEM_LO.toNat ≤ 2 ^ 40 := by decide
  omega

/-- A successful instruction is an entry of the history. -/
theorem stepped {op : UInt8} {n : Nat} (d : Attempt entry op n) (ours : d.pid = pid) (ok : d.ok) :
    EntryStep dep d.c (.ours d.metas d.sg d.ix d.calls) d.committed := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed; rw [d.result_of_run run accepted]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls; rw [d.result_of_run run accepted]
  rw [committed, calls]
  refine EntryStep.ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) ?_
    (fun k _ => Or.inl ⟨trivial, id⟩) d.fits d.unlinked ?_ rfl
    (by rw [show dep.progId = d.pid from ours.symm]; exact accepted)
  · show CpiPolicyNested pid d.cpi
    exact ours ▸ d.policy
  · show entry ACC_MEM_LO { serializeTxWithCpi d.c d.metas d.sg d.ix pid d.cpi with
        linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } = _
    rw [← ours]
    exact run

theorem clock {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) :
    d.committed.slot = d.c.slot ∧ d.committed.rent = d.c.rent := by
  obtain ⟨post, run, accepted⟩ := ok
  unfold Attempt.committed
  rw [Attempt.result_of_run _ run accepted]
  exact ⟨rfl, rfl⟩

/-- What a later instruction finds of an account that the call left with lamports. -/
theorem stays {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) {k : Pubkey}
    (live : (d.after.acctOrEmpty k).lamports ≠ 0) : d.committed.acctOrEmpty k = d.after.acctOrEmpty k :=
  (d.after_survivor ok live).symm

theorem later (c : Chain) (slot : UInt64) (h : c.slot.toNat ≤ slot.toNat) {es : List TxEntry} {c' : Chain}
    (rest : HistoryPath (EntryStep dep) { c with slot } es c') : HistoryPath (EntryStep dep) c es c' :=
  .time (c' := { c with slot }) h rfl rest

/-- The program gets the config account, zeroed. -/
theorem assigned : EntryStep dep (chain systemProgId) (.other systemProgId) (chain pid) := by
  refine EntryStep.other (by decide) ?_ rfl
  have head : ∀ who, (chain who).accts cfgKey = some (cfgAcct who) := fun _ => rfl
  have rest : ∀ who k, k ≠ cfgKey → (chain who).accts k = (chain systemProgId).accts k := fun who k h => by
    have miss : ((cfgAcct who).key == k) = false := beq_false_of_ne (fun e => h e.symm)
    have miss' : ((cfgAcct systemProgId).key == k) = false := beq_false_of_ne (fun e => h e.symm)
    simp only [chain, WitnessAuto.mkChain_accts, List.find?_cons, miss, miss']
  refine ⟨Nat.le_refl _, fun k a found notSystem => ?_, fun target k a' _ before found owned i _ => ?_,
    fun h => absurd h (by decide)⟩
  · by_cases h : k = cfgKey
    · subst h
      cases Option.some.inj ((head _).symm.trans found)
      exact absurd rfl notSystem
    · exact ⟨a.lamports, Nat.le_refl _, (rest _ k h).trans found⟩
  · by_cases h : k = cfgKey
    · subst h
      cases Option.some.inj ((head _).symm.trans found)
      change byteArrayRead ⟨⟨List.replicate 208 0⟩⟩ i = 0
      unfold byteArrayRead
      split
      · exact List.getElem_replicate ..
      · rfl
    · rw [rest _ k h] at found
      rcases before with none | ⟨a, was, other⟩
      · rw [none] at found; cases found
      · cases Option.some.inj (was.symm.trans found)
        exact absurd owned other

/-- No account belongs to the program before it is given the config. -/
theorem fresh (k : Pubkey) : ((chain systemProgId).acctOrEmpty k).owner ≠ dep.progId := by
  unfold Chain.acctOrEmpty chain
  rw [WitnessAuto.mkChain_accts]
  cases found : (cfgAcct systemProgId :: others).find? (fun a => a.key == k) with
  | none => show systemProgId ≠ pid; decide
  | some a =>
    have member := List.mem_of_find?_eq_some found
    simp only [others, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [cfgAcct, mintAcct, userAcct, receiptAcct, destAcct, user2Acct, receipt2Acct, dest2Acct,
        propAcct]; decide +kernel)

/-- A history can start here: every account has lamports. -/
theorem starts_new : StartsNew dep.progId (chain systemProgId) := by
  refine ⟨fresh, fun k a found => ?_⟩
  rw [chain, WitnessAuto.mkChain_accts] at found
  have all : ∀ x ∈ cfgAcct systemProgId :: others, x.lamports ≠ 0 := by decide +kernel
  exact all a (List.mem_of_find?_eq_some found)

theorem alive {R : Type} (a : AttemptAccount R) (h : a.OnlyDataChanges) : a.new.lamports ≠ 0 := by
  rw [h.2.1]; exact h.1

/-! ### What the accounts hold between the calls -/

abbrev cfgOf (a : ChainAcct) : IncentiveConfig := IncentiveConfig.readBytes a.data
abbrev targetOf (a : ChainAcct) : IncentiveTarget := IncentiveTarget.readBytes a.data
abbrev poolOf (a : ChainAcct) : EpochPool := EpochPool.readBytes a.data
abbrev chkOf (a : ChainAcct) : ReceiptCheckpoint := ReceiptCheckpoint.readBytes a.data

structure CfgOk (a : ChainAcct) : Prop where
  is : IsRecord a pid IncentiveConfig.size CONFIG
  mint : (cfgOf a).mint = mintKey
  init : (cfgOf a).initEpochMint = 1000
  term : (cfgOf a).terminalEpochMint = 1000
  ramp : (cfgOf a).rampStep = 0
  len : (cfgOf a).epochLenSlots = 100
  gen : (cfgOf a).genesisSlot = 10
  rate : inForce (cfgOf a).activeMintBps (cfgOf a).pendingMintBps (cfgOf a).pendingMintActivateEpoch 0 = 10000

structure TargetOk (a : ChainAcct) : Prop where
  is : IsRecord a pid IncentiveTarget.size TARGET
  cfg : (targetOf a).cfg = cfgKey
  kind : (targetOf a).targetKind = 0
  prog : (targetOf a).receiptProgram = receiptProg
  key : (targetOf a).targetKey = rewarded
  weight : inForce (targetOf a).activeWeight (targetOf a).pendingWeight (targetOf a).pendingActivateEpoch 0 = 10000
  still : (targetOf a).pendingActivateEpoch = 0

structure PoolOk (a : ChainAcct) (total : Nat) : Prop where
  is : IsRecord a pid EpochPool.size POOL
  cfg : (poolOf a).cfg = cfgKey
  target : (poolOf a).target = targetKey
  epoch : (poolOf a).epoch = 0
  cap : (poolOf a).epochMintCap.toNat = 1000
  total : (poolOf a).totalScore.toNat = total
  minted : (poolOf a).totalMinted = 0

structure ChkOk (a : ChainAcct) (score : Nat) : Prop where
  is : IsRecord a pid ReceiptCheckpoint.size CHECKPOINT
  cfg : (chkOf a).cfg = cfgKey
  target : (chkOf a).target = targetKey
  receipt : (chkOf a).receiptKey = receiptKey
  owner : (chkOf a).owner = user
  last : (chkOf a).lastEpoch = 0
  claimed : (chkOf a).hasClaimed = 0
  score : (chkOf a).epochScore.toNat = score

/-- The default rent, a user with at least `money`, and every account that no call writes as at the start. -/
structure World (c : Chain) (money : Nat) : Prop where
  rent : c.rent = {}
  money : ∃ l : UInt64, c.acctOrEmpty user = { userAcct with lamports := l } ∧ money ≤ l.toNat
  rest : ∀ k, k ∉ [cfgKey, targetKey, chkKey, poolKey, user] → c.acctOrEmpty k = (chain pid).acctOrEmpty k

theorem World.userData {c : Chain} {m : Nat} (w : World c m) : (c.acctOrEmpty user).data.size = 0 := by
  obtain ⟨l, is, -⟩ := w.money
  rw [is]
  rfl

theorem usual {r : RentSysvar} (h : r = {}) : UsualRent r := by
  subst h; unfold UsualRent; decide +kernel

theorem cheap {R : Type} {rent : RentSysvar} (h : rent = {}) (a : AttemptAccount R) (size : UInt64)
    (le : rentExemptMinBalance {} size.toNat ≤ 10000000) : missing rent a size ≤ 10000000 := by
  unfold missing
  rw [h]
  exact Nat.le_trans (Nat.sub_le _ _) le

theorem canPay {P : Type} (payer : AttemptAccount P) {c : Chain} {m n amount : Nat} (w : World c m)
    (old : payer.old = c.acctOrEmpty user) (signed : payer.signed) (writable : payer.writable)
    (le : amount ≤ n) (has : n ≤ m) : CanPay payer amount := by
  obtain ⟨l, is, money⟩ := w.money
  refine ⟨signed, writable, fun _ => ⟨?_, ?_⟩⟩
  · unfold Unused; rw [old, is]; exact ⟨rfl, rfl⟩
  · rw [old, is]
    exact Nat.le_trans le (Nat.le_trans has money)

/-- A creating call leaves the user with what it had, less the rent. -/
theorem paidWorld {P : Type} (payer : AttemptAccount P) {c c' : Chain} {m amount : Nat} (w : World c (m + 10000000))
    (old : payer.old = c.acctOrEmpty user) (now : payer.committed = c'.acctOrEmpty user)
    (paid : Paid payer amount) (le : amount ≤ 10000000) (rent : c'.rent = {})
    (rest : ∀ k, k ∉ [cfgKey, targetKey, chkKey, poolKey, user] → c'.acctOrEmpty k = c.acctOrEmpty k) :
    World c' m := by
  obtain ⟨l, is, money⟩ := w.money
  obtain ⟨sum, same⟩ := paid
  refine ⟨rent, ⟨payer.committed.lamports, ?_, ?_⟩, fun k out => (rest k out).trans (w.rest k out)⟩
  · rw [← now]
    refine same.trans ?_
    rw [old, is]
  · rw [old, is] at sum
    change payer.committed.lamports.toNat + amount = l.toNat at sum
    omega

/-! ### `Init` -/

def initCall : Init where
  c := chain pid
  pid := pid
  sg := [cfgKey]
  ix := initData
  metas := [⟨cfgKey, true⟩, ⟨mintKey, false⟩, ⟨authKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 3
  fits := by
    refine small (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem init_allowed : initCall.Allowed := by
  refine ⟨by change [cfgKey, mintKey, authKey].Nodup; decide, rfl, by change initData.size = 113; decide +kernel,
    by change cfgKey ∈ [cfgKey]; decide, by rfl, ?_, ?_, authAt, ?_⟩
  · change IsRecord (cfgAcct pid) pid IncentiveConfig.size 0
    exact ⟨by decide, rfl, by decide +kernel, by decide +kernel⟩
  · change mintAcct.owner = splTokenProgId ∧ mintAcct.data.size = 82 ∧ byteArrayRead mintAcct.data 45 = 1 ∧
      byteArrayReadU32 mintAcct.data 46 = 0 ∧ byteArrayReadU32 mintAcct.data 0 = 1 ∧
      byteArrayReadPubkey mintAcct.data 4 = authKey
    decide +kernel
  · change 0 < (byteArrayReadU64 initData 1).toNat ∧ byteArrayReadU64 initData 1 ≤ byteArrayReadU64 initData 17 ∧
      2 ≤ (byteArrayReadU64 initData 25).toNat ∧ 2 ≤ (byteArrayReadU64 initData 33).toNat ∧
      1 ≤ (byteArrayReadU64 initData 41).toNat ∧ (byteArrayReadU64 initData 41).toNat ≤ 1024
    decide +kernel

/-- The config after `Init`: still being built, with no target. -/
structure Built (a : ChainAcct) : Prop where
  is : IsRecord a pid IncentiveConfig.size BUILDING
  mint : (cfgOf a).mint = mintKey
  init : (cfgOf a).initEpochMint = 1000
  term : (cfgOf a).terminalEpochMint = 1000
  ramp : (cfgOf a).rampStep = 0
  len : (cfgOf a).epochLenSlots = 100
  max : (cfgOf a).maxTargets = 4
  count : (cfgOf a).targetCount = 0
  reserve : (cfgOf a).weightReserve = 0
  rate : inForce (cfgOf a).activeMintBps (cfgOf a).pendingMintBps (cfgOf a).pendingMintActivateEpoch 0 = 10000
  program : (cfgOf a).govProgram = gov
  realm : (cfgOf a).govRealm = gov
  delay : (cfgOf a).activationDelayEpochs = 2
  nothing : (cfgOf a).pendingMintPropId = 0

/-- What a vote finds after `AddFirst`, in the config and in the first target. -/
structure Voting (cfg target : ChainAcct) : Prop where
  program : (cfgOf cfg).govProgram = gov
  realm : (cfgOf cfg).govRealm = gov
  delay : (cfgOf cfg).activationDelayEpochs = 2
  nothing : (cfgOf cfg).pendingMintPropId = 0
  count : (cfgOf cfg).targetCount = 1
  max : (cfgOf cfg).maxTargets = 4
  reserve : (cfgOf cfg).weightReserve = 10000
  active : (targetOf target).activeWeight = 10000
  still : (targetOf target).pendingActivateEpoch = 0
  none : (targetOf target).pendingPropId = 0

theorem afterInit : ∃ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep dep (chain pid) (.ours ms sg ix calls) c ∧ c.slot = 10 ∧ World c 100000000 ∧
    Built (c.acctOrEmpty cfgKey) ∧ ∀ k, k ≠ cfgKey → c.acctOrEmpty k = (chain pid).acctOrEmpty k := by
  have ok : initCall.ok := init_works _ init_allowed
  obtain ⟨data, tag, -, -, -, mint, program, realm, init, ramp, term, len, delay, max, -, bps, pend, from_, count,
    propId, reserve, only⟩ := init_effect _ ok
  have cfg : initCall.committed.acctOrEmpty cfgKey = initCall.cfg.new := stays initCall ok (alive _ data)
  have rest : ∀ k, k ≠ cfgKey → initCall.committed.acctOrEmpty k = (chain pid).acctOrEmpty k := fun k h =>
    only k (fun m => h (List.mem_singleton.1 m))
  refine ⟨_, _, _, _, _, stepped initCall rfl ok, (clock initCall ok).1, ⟨(clock initCall ok).2,
    ⟨1000000000000, rest user (by decide), by decide⟩,
    fun k out => rest k (fun h => out (h ▸ List.mem_cons_self))⟩, ?_, rest⟩
  rw [cfg]
  refine ⟨⟨alive _ data, congrArg ChainAcct.owner data.2.1, data.2.2.trans (by decide +kernel), tag⟩, mint,
    init.trans (show byteArrayReadU64 initData 1 = 1000 by decide +kernel),
    term.trans (show byteArrayReadU64 initData 17 = 1000 by decide +kernel),
    ramp.trans (show byteArrayReadU64 initData 9 = 0 by decide +kernel),
    len.trans (show byteArrayReadU64 initData 25 = 100 by decide +kernel),
    max.trans (show byteArrayReadU64 initData 41 = 4 by decide +kernel), count, reserve, ?_,
    program.trans (show byteArrayReadPubkey initData 49 = gov by decide +kernel),
    realm.trans (show byteArrayReadPubkey initData 81 = gov by decide +kernel),
    delay.trans (show byteArrayReadU64 initData 33 = 2 by decide +kernel), propId⟩
  change inForce initCall.cfg.after.activeMintBps initCall.cfg.after.pendingMintBps
    initCall.cfg.after.pendingMintActivateEpoch 0 = 10000
  rw [bps, pend, from_]
  decide

/-! ### `AddFirst` -/

abbrev addMetas : List TxAccMeta :=
  [⟨cfgKey, true⟩, ⟨targetKey, true⟩, ⟨user, true⟩, ⟨systemProgId, false⟩, ⟨rewarded, false⟩]

def addCall (c : Chain) (fits : AgaveTxBounds c addMetas [cfgKey, user] addData) : AddFirst where
  c := c
  pid := pid
  sg := [cfgKey, user]
  ix := addData
  metas := addMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 5
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem afterAdd (c : Chain) (slot : c.slot = 10) (w : World c 100000000) (b : Built (c.acctOrEmpty cfgKey))
    (free : c.acctOrEmpty targetKey = (chain pid).acctOrEmpty targetKey) :
    ∃ (c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep dep c (.ours ms sg ix calls) c' ∧ c'.slot = 10 ∧ World c' 90000000 ∧
    CfgOk (c'.acctOrEmpty cfgKey) ∧ TargetOk (c'.acctOrEmpty targetKey) ∧
    c'.acctOrEmpty chkKey = c.acctOrEmpty chkKey ∧ c'.acctOrEmpty poolKey = c.acctOrEmpty poolKey ∧
    Voting (c'.acctOrEmpty cfgKey) (c'.acctOrEmpty targetKey) := by
  have fits : AgaveTxBounds c addMetas [cfgKey, user] addData := by
    refine small (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · change (c.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [b.is.2.2.1]; decide
    · change (c.acctOrEmpty targetKey).data.size ≤ 1000
      rw [free]; decide +kernel
    · change (c.acctOrEmpty user).data.size ≤ 1000
      rw [w.userData]; decide
    · change (c.acctOrEmpty systemProgId).data.size ≤ 1000
      rw [w.rest _ (by decide)]; decide +kernel
    · change (c.acctOrEmpty rewarded).data.size ≤ 1000
      rw [w.rest _ (by decide)]; decide +kernel
  let d := addCall c fits
  have oldCfg : d.cfg.old = c.acctOrEmpty cfgKey := rfl
  have oldTarget : d.target.old = (chain pid).acctOrEmpty targetKey := free
  have oldUser : d.payer.old = c.acctOrEmpty user := rfl
  have before : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have rent : d.c.rent = {} := w.rent
  have allowed : d.Allowed := by
    refine ⟨by change [cfgKey, targetKey, user, systemProgId, rewarded].Nodup; decide, rfl,
      by change addData.size = 43; decide +kernel, rfl, by change cfgKey ∈ [cfgKey, user]; decide, by rfl,
      by rw [oldCfg]; exact b.is, by change user ∈ [cfgKey, user]; decide, by rfl, by rfl, ?_, targetAt',
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Unused
      rw [oldTarget]
      exact ⟨rfl, by decide +kernel⟩
    · change (byteArrayRead addData 1).toNat ≤ 2; decide +kernel
    · change 0 < (byteArrayReadU64 addData 34).toNat; decide +kernel
    · rw [before, b.init]
      change 0 < (1000 : UInt64).toNat * (byteArrayReadU64 addData 34).toNat / FULL
      decide +kernel
    · rw [before, b.count, b.max]; decide
    · rw [before, b.reserve]
      change (0 : UInt64).toNat + (byteArrayReadU64 addData 34).toNat ≤ FULL
      decide +kernel
    · change (byteArrayRead addData 42).toNat ≤ 1; decide +kernel
  have amount : missing d.c.rent d.target IncentiveTarget.size ≤ 10000000 :=
    cheap rent _ _ (by decide +kernel)
  have ok : d.ok :=
    addFirst_works _ (by rw [oldTarget]; decide +kernel) (by
      obtain ⟨l, is, -⟩ := w.money
      rw [oldUser, is]; rfl) (usual rent)
      (canPay d.payer w oldUser (by change user ∈ [cfgKey, user]; decide) (by rfl) amount (by decide)) allowed
  obtain ⟨new, live, ttag, tcfg, kind, tkey, prog, weight, pw, pf, propNone, -, countUp, reserveUp, ctag, gen,
    whole, cdata, paid, only⟩ := addFirst_effect _ ok
  have cfg : d.committed.acctOrEmpty cfgKey = d.cfg.new := stays d ok (alive _ cdata)
  have target : d.committed.acctOrEmpty targetKey = d.target.new := stays d ok live
  have out : ∀ k, k ∉ [cfgKey, targetKey, user] → d.committed.acctOrEmpty k = c.acctOrEmpty k := only
  have voting : Voting (d.committed.acctOrEmpty cfgKey) (d.committed.acctOrEmpty targetKey) := by
    have added : d.weight = 10000 := by change byteArrayReadU64 addData 34 = 10000; decide +kernel
    rw [cfg, target]
    have same : cfgOf d.cfg.new = d.cfg.after := rfl
    have same' : targetOf d.target.new = d.target.after := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | rw [same] | rw [same']
    · rw [whole]; exact b.program
    · rw [whole]; exact b.realm
    · rw [whole]; exact b.delay
    · rw [whole]; exact b.nothing
    · apply UInt64.toNat.inj
      rw [countUp, before, b.count]; decide
    · rw [whole]; exact b.max
    · apply UInt64.toNat.inj
      rw [reserveUp, before, b.reserve, added]; decide
    · exact weight.trans added
    · exact pf
    · exact propNone
  refine ⟨d.committed, _, _, _, _, stepped d rfl ok, (clock d ok).1.trans slot, ?_, ?_, ?_, out _ (by decide),
    out _ (by decide), voting⟩
  · refine paidWorld d.payer w oldUser rfl paid amount ((clock d ok).2.trans w.rent) fun k h => out k fun m => h ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with m | m | m
    · exact .inl m
    · exact .inr (.inl m)
    · exact .inr (.inr (.inr (.inr m)))
  · rw [cfg]
    have same : cfgOf d.cfg.new = d.cfg.after := rfl
    refine ⟨⟨alive _ cdata, (congrArg ChainAcct.owner cdata.2.1).trans b.is.2.1,
      cdata.2.2.trans b.is.2.2.1, ctag.trans (ite_eq_left (show byteArrayRead addData 42 = 1 by decide +kernel))⟩,
      ?_, ?_, ?_, ?_, ?_, gen.trans ((ite_eq_left (show byteArrayRead addData 42 = 1 by decide +kernel)).trans slot),
      ?_⟩
    all_goals rw [same, whole]
    · exact b.mint
    · exact b.init
    · exact b.term
    · exact b.ramp
    · exact b.len
    · exact b.rate
  · rw [target]
    have size : d.target.new.data.size = IncentiveTarget.size.toNat := by
      rw [← show d.target.committed = d.target.new from target]; exact new.2.2.1
    have owner : d.target.new.owner = pid := by
      rw [← show d.target.committed = d.target.new from target]; exact new.2.1
    refine ⟨⟨live, owner, size, ttag⟩, tcfg,
      kind.trans (show byteArrayRead addData 1 = 0 by decide +kernel),
      prog.trans (show byteArrayReadPubkey addData 2 = receiptProg by decide +kernel), tkey, ?_, pf⟩
    change inForce d.target.after.activeWeight d.target.after.pendingWeight d.target.after.pendingActivateEpoch 0 = _
    rw [weight, pw, pf, show d.weight = 10000 by change byteArrayReadU64 addData 34 = 10000; decide +kernel]
    decide

/-! ### The receipt fits -/

theorem fits' {cfg : AttemptAccount IncentiveConfig} {target : AttemptAccount IncentiveTarget}
    (keyCfg : cfg.key = cfgKey) (c : CfgOk cfg.old) (t : TargetOk target.old)
    (before : target.before = targetOf target.old) :
    ReceiptFits cfg target receiptAcct.owner receiptAcct.lamports receiptAcct.data user pid := by
  unfold ReceiptFits
  rw [before, keyCfg]
  refine ⟨c.is, t.is, t.cfg, by rw [t.kind]; decide, t.prog.symm, by decide, ?_, ?_, ?_, ?_⟩
  · rw [t.kind]; decide +kernel
  · rw [t.kind]; decide +kernel
  · rw [t.kind, t.key]
    change byteArrayReadPubkey receiptAcct.data 8 = rewarded
    decide +kernel
  · rw [t.kind]
    change user = byteArrayReadPubkey receiptAcct.data 40
    decide +kernel

/-! ### `OpenCheckpoint` -/

abbrev chkMetas : List TxAccMeta :=
  [⟨cfgKey, false⟩, ⟨targetKey, false⟩, ⟨chkKey, true⟩, ⟨receiptKey, false⟩, ⟨user, true⟩, ⟨systemProgId, false⟩]

def chkCall (c : Chain) (fits : AgaveTxBounds c chkMetas [user] (bytes [13])) : OpenCheckpoint where
  c := c
  pid := pid
  sg := [user]
  ix := bytes [13]
  metas := chkMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 6
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem afterChk (c : Chain) (slot : c.slot = 10) (w : World c 90000000) (cf : CfgOk (c.acctOrEmpty cfgKey))
    (t : TargetOk (c.acctOrEmpty targetKey))
    (free : c.acctOrEmpty chkKey = (chain pid).acctOrEmpty chkKey) :
    ∃ (c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep dep c (.ours ms sg ix calls) c' ∧ c'.slot = 10 ∧ World c' 80000000 ∧
    CfgOk (c'.acctOrEmpty cfgKey) ∧ TargetOk (c'.acctOrEmpty targetKey) ∧ ChkOk (c'.acctOrEmpty chkKey) 0 ∧
    (chkOf (c'.acctOrEmpty chkKey)).lastCountedSlot = 0 ∧ c'.acctOrEmpty poolKey = c.acctOrEmpty poolKey := by
  have receipt : c.acctOrEmpty receiptKey = receiptAcct := w.rest _ (by decide)
  have fits : AgaveTxBounds c chkMetas [user] (bytes [13]) := by
    refine small (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · change (c.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [cf.is.2.2.1]; decide
    · change (c.acctOrEmpty targetKey).data.size ≤ 1000
      rw [t.is.2.2.1]; decide
    · change (c.acctOrEmpty chkKey).data.size ≤ 1000
      rw [free]; decide +kernel
    · change (c.acctOrEmpty receiptKey).data.size ≤ 1000
      rw [receipt]; decide +kernel
    · change (c.acctOrEmpty user).data.size ≤ 1000
      rw [w.userData]; decide
    · change (c.acctOrEmpty systemProgId).data.size ≤ 1000
      rw [w.rest _ (by decide)]; decide +kernel
  let d := chkCall c fits
  have oldChk : d.chk.old = (chain pid).acctOrEmpty chkKey := free
  have oldUser : d.owner.old = c.acctOrEmpty user := rfl
  have oldReceipt : d.receipt.old = receiptAcct := receipt
  have rent : d.c.rent = {} := w.rent
  have allowed : d.Allowed := by
    refine ⟨by change [cfgKey, targetKey, chkKey, receiptKey, user, systemProgId].Nodup; decide, rfl,
      by change (bytes [13]).size = 1; decide +kernel, rfl, by rfl, by change user ∈ [user]; decide, by rfl, ?_,
      chkAt, ?_⟩
    · rw [oldReceipt]
      exact fits' rfl cf t rfl
    · unfold Unused
      rw [oldChk]
      exact ⟨rfl, by decide +kernel⟩
  have amount : missing d.c.rent d.chk ReceiptCheckpoint.size ≤ 10000000 := cheap rent _ _ (by decide +kernel)
  have ok : d.ok :=
    openCheckpoint_works _ (by rw [oldChk]; decide +kernel) (by
      obtain ⟨l, is, -⟩ := w.money
      rw [oldUser, is]; rfl) (usual rent)
      (canPay d.owner w oldUser (by change user ∈ [user]; decide) (by rfl) amount (by decide)) allowed
  obtain ⟨new, live, tag, kcfg, ktarget, kreceipt, kowner, klast, kclaimed, kscore, kcounted, paid, only⟩ :=
    openCheckpoint_effect _ ok
  have chk : d.committed.acctOrEmpty chkKey = d.chk.new := stays d ok live
  have out : ∀ k, k ∉ [chkKey, user] → d.committed.acctOrEmpty k = c.acctOrEmpty k := only
  refine ⟨d.committed, _, _, _, _, stepped d rfl ok, (clock d ok).1.trans slot, ?_,
    by rw [out _ (by decide)]; exact cf, by rw [out _ (by decide)]; exact t, ?_, by rw [chk]; exact kcounted,
    out _ (by decide)⟩
  · refine paidWorld d.owner w oldUser rfl paid amount ((clock d ok).2.trans w.rent) fun k h => out k fun m => h ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with m | m
    · exact .inr (.inr (.inl m))
    · exact .inr (.inr (.inr (.inr m)))
  · rw [chk]
    have size : d.chk.new.data.size = ReceiptCheckpoint.size.toNat := by
      rw [← show d.chk.committed = d.chk.new from chk]; exact new.2.2.1
    have owner : d.chk.new.owner = pid := by
      rw [← show d.chk.committed = d.chk.new from chk]; exact new.2.1
    exact ⟨⟨live, owner, size, tag⟩, kcfg, ktarget, kreceipt, kowner, klast, kclaimed,
      congrArg UInt64.toNat kscore⟩

/-! ### `OpenPool` -/

/-- With no plan in force, a pool leaves the two records as they were. -/
theorem poolKeeps (d : OpenPool) (ok : d.ok) (still : ¬d.Due) :
    IsRecord (d.committed.acctOrEmpty d.cfg.key) d.pid IncentiveConfig.size CONFIG ∧
    cfgOf (d.committed.acctOrEmpty d.cfg.key) = cfgOf d.cfg.old ∧
    IsRecord (d.committed.acctOrEmpty d.target.key) d.pid IncentiveTarget.size TARGET ∧
    targetOf (d.committed.acctOrEmpty d.target.key) = targetOf d.target.old := by
  obtain ⟨-, unchanged, cfgData, targetData⟩ := openPool_settles d ok
  have marks := openPool_keeps d ok
  obtain ⟨-, -, -, -, -, -, -, -, -, cfgRec, targetRec, -⟩ := openPool_onlyIf d ok
  have cfgLive : d.cfg.new.lamports ≠ 0 := by
    rw [show d.cfg.new.lamports = d.cfg.old.lamports from congrArg (·.lamports) cfgData.2.1]
    exact cfgRec.1
  have targetLive : d.target.new.lamports ≠ 0 := by
    rw [show d.target.new.lamports = d.target.old.lamports from congrArg (·.lamports) targetData.2.1]
    exact targetRec.1
  rw [show d.committed.acctOrEmpty d.cfg.key = d.cfg.new from stays d ok cfgLive,
    show d.committed.acctOrEmpty d.target.key = d.target.new from stays d ok targetLive]
  refine ⟨⟨cfgLive, ?_, cfgData.2.2.trans cfgRec.2.2.1, marks.1⟩, (unchanged still).2,
    ⟨targetLive, ?_, targetData.2.2.trans targetRec.2.2.1, marks.2⟩, (unchanged still).1⟩
  · rw [show d.cfg.new.owner = d.cfg.old.owner from congrArg (·.owner) cfgData.2.1]
    exact cfgRec.2.1
  · rw [show d.target.new.owner = d.target.old.owner from congrArg (·.owner) targetData.2.1]
    exact targetRec.2.1

theorem CfgOk.of {a b : ChainAcct} (is : IsRecord a pid IncentiveConfig.size CONFIG) (same : cfgOf a = cfgOf b)
    (h : CfgOk b) : CfgOk a := by
  exact ⟨is, by rw [same]; exact h.mint, by rw [same]; exact h.init, by rw [same]; exact h.term,
    by rw [same]; exact h.ramp, by rw [same]; exact h.len, by rw [same]; exact h.gen, by rw [same]; exact h.rate⟩

theorem TargetOk.of {a b : ChainAcct} (is : IsRecord a pid IncentiveTarget.size TARGET) (same : targetOf a = targetOf b)
    (h : TargetOk b) : TargetOk a := by
  exact ⟨is, by rw [same]; exact h.cfg, by rw [same]; exact h.kind, by rw [same]; exact h.prog,
    by rw [same]; exact h.key, by rw [same]; exact h.weight, by rw [same]; exact h.still⟩

abbrev poolIx : ByteArray := bytes ([1] ++ u64ToLeBytes 0)
abbrev poolMetas : List TxAccMeta :=
  [⟨cfgKey, true⟩, ⟨targetKey, true⟩, ⟨poolKey, true⟩, ⟨user, true⟩, ⟨systemProgId, false⟩]

def poolCall (c : Chain) (fits : AgaveTxBounds c poolMetas [user] poolIx) : OpenPool where
  c := c
  pid := pid
  sg := [user]
  ix := poolIx
  metas := poolMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 5
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem afterPool (c : Chain) (slot : c.slot = 10) (w : World c 80000000) (cf : CfgOk (c.acctOrEmpty cfgKey))
    (t : TargetOk (c.acctOrEmpty targetKey)) (free : c.acctOrEmpty poolKey = (chain pid).acctOrEmpty poolKey) :
    ∃ (c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep dep c (.ours ms sg ix calls) c' ∧ c'.slot = 10 ∧ World c' 70000000 ∧
    CfgOk (c'.acctOrEmpty cfgKey) ∧ TargetOk (c'.acctOrEmpty targetKey) ∧
    c'.acctOrEmpty chkKey = c.acctOrEmpty chkKey ∧ PoolOk (c'.acctOrEmpty poolKey) 0 := by
  have fits : AgaveTxBounds c poolMetas [user] poolIx := by
    refine small (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · change (c.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [cf.is.2.2.1]; decide
    · change (c.acctOrEmpty targetKey).data.size ≤ 1000
      rw [t.is.2.2.1]; decide
    · change (c.acctOrEmpty poolKey).data.size ≤ 1000
      rw [free]; decide +kernel
    · change (c.acctOrEmpty user).data.size ≤ 1000
      rw [w.userData]; decide
    · change (c.acctOrEmpty systemProgId).data.size ≤ 1000
      rw [w.rest _ (by decide)]; decide +kernel
  let d := poolCall c fits
  have oldPool : d.pool.old = (chain pid).acctOrEmpty poolKey := free
  have oldUser : d.payer.old = c.acctOrEmpty user := rfl
  have cfgBefore : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have targetBefore : d.target.before = targetOf (c.acctOrEmpty targetKey) := rfl
  have now : d.c.slot = 10 := slot
  have rent : d.c.rent = {} := w.rent
  have epoch : d.epoch = 0 := by
    change (byteArrayReadU64 poolIx 1).toNat = 0; decide +kernel
  have at0 : epochAt (cfgOf (c.acctOrEmpty cfgKey)) 10 = 0 := by
    unfold epochAt; rw [cf.gen, cf.len]; decide
  have weight : d.weight = 10000 := by
    unfold OpenPool.weight
    simp only [targetBefore, epoch, t.weight]
    decide
  have rate : d.rate = 10000 := by
    unfold OpenPool.rate
    simp only [cfgBefore, epoch, cf.rate]
    decide
  have cap : d.cap = 1000 := by
    unfold OpenPool.cap scheduled
    rw [rate, weight, epoch, cfgBefore, cf.init, cf.term, cf.ramp]
    decide
  have allowed : d.Allowed := by
    refine ⟨by change [cfgKey, targetKey, poolKey, user, systemProgId].Nodup; decide, rfl,
      by change poolIx.size = 9; decide +kernel, rfl, by rfl, by change user ∈ [user]; decide, by rfl, by rfl, by rfl,
      cf.is, t.is, t.cfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun due => absurd t.still due.1⟩
    · have zero : byteArrayReadU64 d.ix 1 = 0 := by
        change byteArrayReadU64 poolIx 1 = 0; decide +kernel
      rw [zero]
      exact poolAt'
    · unfold Unused
      rw [oldPool]
      exact ⟨rfl, by decide +kernel⟩
    · rw [cfgBefore, cf.len]; decide
    · rw [cfgBefore, cf.gen, now]; decide
    · rw [epoch, cfgBefore, now, at0]
    · rw [cfgBefore, cf.init, cf.term]; decide
    · rw [rate]; decide
    · exact .inl (by rw [weight]; decide)
    · rw [weight]; decide
  have amount : missing d.c.rent d.pool EpochPool.size ≤ 10000000 := cheap rent _ _ (by decide +kernel)
  have ok : d.ok :=
    openPool_works _ (by rw [oldPool]; decide +kernel) (by
      obtain ⟨l, is, -⟩ := w.money
      rw [oldUser, is]; rfl) (usual rent)
      (canPay d.payer w oldUser (by change user ∈ [user]; decide) (by rfl) amount (by decide)) allowed
  obtain ⟨new, live, tag, pcfg, ptarget, pepoch, pcap, pscore, pminted, paid, only⟩ := openPool_effect _ ok
  have pool : d.committed.acctOrEmpty poolKey = d.pool.new := stays d ok live
  have out : ∀ k, k ∉ [poolKey, user, cfgKey, targetKey] → d.committed.acctOrEmpty k = c.acctOrEmpty k := only
  obtain ⟨cfgRec, cfgSame, targetRec, targetSame⟩ := poolKeeps d ok fun due => due.1 t.still
  refine ⟨d.committed, _, _, _, _, stepped d rfl ok, (clock d ok).1.trans slot, ?_,
    CfgOk.of cfgRec cfgSame cf, TargetOk.of targetRec targetSame t, out _ (by decide), ?_⟩
  · refine paidWorld d.payer w oldUser rfl paid amount ((clock d ok).2.trans w.rent) fun k h => out k fun m => h ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with m | m | m | m
    · exact .inr (.inr (.inr (.inl m)))
    · exact .inr (.inr (.inr (.inr m)))
    · exact .inl m
    · exact .inr (.inl m)
  · rw [pool]
    have size : d.pool.new.data.size = EpochPool.size.toNat := by
      rw [← show d.pool.committed = d.pool.new from pool]; exact new.2.2.1
    have owner : d.pool.new.owner = pid := by
      rw [← show d.pool.committed = d.pool.new from pool]; exact new.2.1
    refine ⟨⟨live, owner, size, tag⟩, pcfg, ptarget,
      pepoch.trans (show byteArrayReadU64 poolIx 1 = 0 by decide +kernel), ?_, congrArg UInt64.toNat pscore, pminted⟩
    exact pcap.trans cap

/-! ### `Submit` -/

abbrev submitMetas : List TxAccMeta :=
  [⟨cfgKey, false⟩, ⟨targetKey, false⟩, ⟨poolKey, true⟩, ⟨chkKey, true⟩, ⟨receiptKey, false⟩, ⟨user, false⟩]

def submitCall (c : Chain) (fits : AgaveTxBounds c submitMetas [user] (bytes [2, 0])) : Submit where
  c := c
  pid := pid
  sg := [user]
  ix := bytes [2, 0]
  metas := submitMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 6
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem afterSubmit (c : Chain) (slot : c.slot = 60) (w : World c 70000000) (cf : CfgOk (c.acctOrEmpty cfgKey))
    (t : TargetOk (c.acctOrEmpty targetKey)) (k : ChkOk (c.acctOrEmpty chkKey) 0)
    (counted : (chkOf (c.acctOrEmpty chkKey)).lastCountedSlot = 0) (p : PoolOk (c.acctOrEmpty poolKey) 0) :
    ∃ d : Submit, d.c = c ∧ d.pid = pid ∧ d.ok ∧ 0 < d.added ∧ d.pool.key = poolKey ∧ d.chk.key = chkKey ∧
    d.cfg.key = cfgKey ∧ d.receipt.key = receiptKey ∧ d.to = 60 ∧
    (chkOf (d.committed.acctOrEmpty chkKey)).lastCountedSlot = 60 ∧
    EntryStep dep c (.ours d.metas d.sg d.ix d.calls) d.committed ∧ d.committed.slot = 60 ∧
    World d.committed 70000000 ∧ CfgOk (d.committed.acctOrEmpty cfgKey) ∧
    ChkOk (d.committed.acctOrEmpty chkKey) 500 ∧ PoolOk (d.committed.acctOrEmpty poolKey) 500 := by
  have receipt : c.acctOrEmpty receiptKey = receiptAcct := w.rest _ (by decide)
  have fits : AgaveTxBounds c submitMetas [user] (bytes [2, 0]) := by
    refine small (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · change (c.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [cf.is.2.2.1]; decide
    · change (c.acctOrEmpty targetKey).data.size ≤ 1000
      rw [t.is.2.2.1]; decide
    · change (c.acctOrEmpty poolKey).data.size ≤ 1000
      rw [p.is.2.2.1]; decide
    · change (c.acctOrEmpty chkKey).data.size ≤ 1000
      rw [k.is.2.2.1]; decide
    · change (c.acctOrEmpty receiptKey).data.size ≤ 1000
      rw [receipt]; decide +kernel
    · change (c.acctOrEmpty user).data.size ≤ 1000
      rw [w.userData]; decide
  let d := submitCall c fits
  have cfgBefore : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have targetBefore : d.target.before = targetOf (c.acctOrEmpty targetKey) := rfl
  have poolBefore : d.pool.before = poolOf (c.acctOrEmpty poolKey) := rfl
  have chkBefore : d.chk.before = chkOf (c.acctOrEmpty chkKey) := rfl
  have oldReceipt : d.receipt.old = receiptAcct := receipt
  have now : d.c.slot = 60 := slot
  have start : epochStart (cfgOf (c.acctOrEmpty cfgKey)) 0 = 10 := by
    unfold epochStart; rw [cf.gen, cf.len]; decide
  have stop : epochStart (cfgOf (c.acctOrEmpty cfgKey)) 1 = 110 := by
    unfold epochStart; rw [cf.gen, cf.len]; decide
  have open_ : claimOpen (cfgOf (c.acctOrEmpty cfgKey)) 0 = 160 := by
    unfold claimOpen
    rw [show (0 : Nat) + 1 = 1 from rfl, stop, cf.len]; decide
  have paper : d.paper = receiptOf 0 receiptAcct.data := by
    unfold Submit.paper
    rw [targetBefore, t.kind, oldReceipt]
  have added : d.added = 500 := by
    unfold Submit.added Submit.to Submit.from Submit.seen
    rw [paper, cfgBefore, poolBefore, chkBefore, p.epoch, counted, cf.len, now]
    rw [show (0 : UInt64).toNat = 0 from rfl, show (0 : Nat) + 1 = 1 from rfl, start, stop,
      show (receiptOf 0 receiptAcct.data).shares = 1000 by decide +kernel,
      show (receiptOf 0 receiptAcct.data).queued = 0 by decide +kernel,
      show (receiptOf 0 receiptAcct.data).start = 0 by decide +kernel]
    decide
  have allowed : d.Allowed := by
    refine ⟨by change [cfgKey, targetKey, poolKey, chkKey, receiptKey, user].Nodup; decide, rfl,
      by change (bytes [2, 0]).size = 2; decide +kernel, by rfl, by rfl, by change user ∈ [user]; decide,
      ⟨?_, p.is, p.cfg, p.target⟩, ⟨k.is, k.cfg, k.target, k.receipt, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [oldReceipt]
      exact fits' rfl cf t rfl
    · rw [chkBefore, poolBefore, k.last, p.epoch]; decide
    · intro _
      rw [chkBefore]
      refine ⟨k.claimed, k.owner, ?_⟩
      rw [k.score, added]; decide
    · intro h
      rw [chkBefore, poolBefore, k.last, p.epoch] at h
      exact absurd h (by decide)
    · rw [cfgBefore, cf.len]; decide
    · rw [poolBefore, p.cap]; decide
    · rw [cfgBefore, poolBefore, p.epoch, show (0 : UInt64).toNat = 0 from rfl, open_]; decide
    · rw [cfgBefore, poolBefore, p.epoch, show (0 : UInt64).toNat = 0 from rfl, open_, now]; decide
    · rw [poolBefore, p.total, added]; decide
  have ok : d.ok := submit_works _ allowed
  obtain ⟨total, psame, pdata, ktag, kcfg, ktarget, kreceipt, kowner, klast, kclaimed, kscore, kslot, kdata, only⟩ :=
    submit_scores _ ok
  have until_ : d.to = 60 := by
    unfold Submit.to
    rw [cfgBefore, poolBefore, p.epoch, now, show (0 : UInt64).toNat = 0 from rfl, show (0 : Nat) + 1 = 1 from rfl,
      stop]
    decide
  have pool : d.committed.acctOrEmpty poolKey = d.pool.new := stays d ok (alive _ pdata)
  have chk : d.committed.acctOrEmpty chkKey = d.chk.new := stays d ok (alive _ kdata)
  have out : ∀ a, a ∉ [poolKey, chkKey] → d.committed.acctOrEmpty a = c.acctOrEmpty a := only
  have score : d.chk.after.epochScore.toNat = 500 := by
    rw [kscore, added, ite_eq_right (show ¬ d.fresh by
      unfold Submit.fresh
      rw [chkBefore, poolBefore, k.last, p.epoch]; decide), chkBefore, k.score]
  have samePool : d.pool.after = { poolOf (c.acctOrEmpty poolKey) with totalScore := d.pool.after.totalScore } := psame
  have counted' : (chkOf (d.committed.acctOrEmpty chkKey)).lastCountedSlot = 60 := by
    rw [chk]
    change d.chk.after.lastCountedSlot = 60
    apply UInt64.toNat.inj
    rw [kslot, added, until_]
    rfl
  refine ⟨d, rfl, rfl, ok, by rw [added]; decide, rfl, rfl, rfl, rfl, until_, counted', stepped d rfl ok,
    (clock d ok).1.trans slot,
    ⟨(clock d ok).2.trans w.rent, ?_, fun a h => ?_⟩, by rw [out _ (by decide)]; exact cf, ?_, ?_⟩
  · rw [out _ (by decide)]; exact w.money
  · refine (out a fun m => h ?_).trans (w.rest a h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with m | m
    · exact .inr (.inr (.inr (.inl m)))
    · exact .inr (.inr (.inl m))
  · rw [chk]
    refine ⟨⟨alive _ kdata, (congrArg ChainAcct.owner kdata.2.1).trans k.is.2.1, kdata.2.2.trans k.is.2.2.1, ktag⟩,
      kcfg, ktarget, kreceipt, kowner, klast.trans p.epoch, kclaimed, score⟩
  · rw [pool]
    have same : poolOf d.pool.new = d.pool.after := rfl
    refine ⟨⟨alive _ pdata, (congrArg ChainAcct.owner pdata.2.1).trans p.is.2.1, pdata.2.2.trans p.is.2.2.1,
      submit_poolStays _ ok⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [same]
    · rw [samePool]; exact p.cfg
    · rw [samePool]; exact p.target
    · rw [samePool]; exact p.epoch
    · rw [samePool]; exact p.cap
    · rw [total, poolBefore, p.total, added]
    · rw [samePool]; exact p.minted

/-! ### `Claim` -/

abbrev claimMetas : List TxAccMeta :=
  [⟨cfgKey, false⟩, ⟨poolKey, true⟩, ⟨chkKey, true⟩, ⟨user, false⟩, ⟨mintKey, true⟩, ⟨destKey, true⟩,
    ⟨authKey, false⟩, ⟨splTokenProgId, false⟩]

def claimCall (c : Chain) (fits : AgaveTxBounds c claimMetas [user] (bytes [3])) : Claim where
  c := c
  pid := pid
  sg := [user]
  ix := bytes [3]
  metas := claimMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 8
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem theClaim (c : Chain) (slot : c.slot = 200) (w : World c 70000000) (cf : CfgOk (c.acctOrEmpty cfgKey))
    (k : ChkOk (c.acctOrEmpty chkKey) 500) (p : PoolOk (c.acctOrEmpty poolKey) 500) :
    ∃ d : Claim, d.c = c ∧ d.pid = pid ∧ d.Allowed ∧ d.ok ∧ d.TokensReady ∧ d.mint.old.lamports ≠ 0 ∧
    d.dest.old.lamports ≠ 0 ∧ 0 < d.payout ∧ d.pool.key = poolKey ∧ d.chk.key = chkKey ∧
    d.mint.old.executable = false ∧ d.dest.old.executable = false ∧
    EntryStep dep c (.ours d.metas d.sg d.ix d.calls) d.committed := by
  have mint : c.acctOrEmpty mintKey = mintAcct := w.rest _ (by decide)
  have dest : c.acctOrEmpty destKey = destAcct := w.rest _ (by decide)
  have fits : AgaveTxBounds c claimMetas [user] (bytes [3]) := by
    refine small (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (c.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [cf.is.2.2.1]; decide
    · change (c.acctOrEmpty poolKey).data.size ≤ 1000
      rw [p.is.2.2.1]; decide
    · change (c.acctOrEmpty chkKey).data.size ≤ 1000
      rw [k.is.2.2.1]; decide
    · change (c.acctOrEmpty user).data.size ≤ 1000
      rw [w.userData]; decide
    · change (c.acctOrEmpty mintKey).data.size ≤ 1000
      rw [mint]; decide +kernel
    · change (c.acctOrEmpty destKey).data.size ≤ 1000
      rw [dest]; decide +kernel
    · change (c.acctOrEmpty authKey).data.size ≤ 1000
      rw [w.rest _ (by decide)]; decide +kernel
    · change (c.acctOrEmpty splTokenProgId).data.size ≤ 1000
      rw [w.rest _ (by decide)]; decide +kernel
  let d := claimCall c fits
  have cfgBefore : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have poolBefore : d.pool.before = poolOf (c.acctOrEmpty poolKey) := rfl
  have chkBefore : d.chk.before = chkOf (c.acctOrEmpty chkKey) := rfl
  have oldMint : d.mint.old = mintAcct := mint
  have oldDest : d.dest.old = destAcct := dest
  have now : d.c.slot = 200 := slot
  have stop : epochStart (cfgOf (c.acctOrEmpty cfgKey)) 1 = 110 := by
    unfold epochStart; rw [cf.gen, cf.len]; decide
  have open_ : claimOpen (cfgOf (c.acctOrEmpty cfgKey)) 0 = 160 := by
    unfold claimOpen
    rw [show (0 : Nat) + 1 = 1 from rfl, stop, cf.len]; decide
  have payout : d.payout = 1000 := by
    unfold Claim.payout
    rw [chkBefore, poolBefore, k.score, p.cap, p.total]
  have allowed : d.Allowed := by
    refine ⟨⟨by change [cfgKey, poolKey, chkKey, user, mintKey, destKey, authKey, splTokenProgId].Nodup; decide, rfl,
      by change (bytes [3]).size = 1; decide +kernel, by change user ∈ [user]; decide, by rfl, by rfl, by rfl, by rfl,
      rfl, ?_, authAt, cf.is, p.is, k.is, p.cfg, k.cfg, p.target.trans k.target.symm, k.owner, ?_, k.claimed, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [cfgBefore]
      exact cf.mint.symm
    · rw [chkBefore, poolBefore, k.last, p.epoch]
    · rw [chkBefore, k.score]; decide
    · rw [cfgBefore, poolBefore, p.epoch, show (0 : UInt64).toNat = 0 from rfl, open_, now]; decide
    · rw [cfgBefore, poolBefore, p.epoch, show (0 : UInt64).toNat = 0 from rfl, open_]; decide
    · rw [poolBefore, p.total]; decide
    · rw [poolBefore, p.cap]; decide
    · rw [poolBefore, cfgBefore, cf.term, UInt64.le_iff_toNat_le, p.cap]; decide
    · rw [payout, poolBefore, p.minted, p.cap]; decide
  have ready : d.TokensReady := by
    unfold Claim.TokensReady
    rw [oldMint, oldDest, payout]
    change mintAcct.owner = splTokenProgId ∧ mintAcct.data.size = 82 ∧ byteArrayRead mintAcct.data 45 = 1 ∧
      byteArrayReadU32 mintAcct.data 0 = 1 ∧ byteArrayReadPubkey mintAcct.data 4 = authKey ∧
      destAcct.owner = splTokenProgId ∧ destAcct.data.size = 165 ∧ byteArrayRead destAcct.data 108 = 1 ∧
      byteArrayReadPubkey destAcct.data 0 = mintKey ∧ mintAcct.splSupply.toNat + 1000 < 2 ^ 64 ∧
      destAcct.splAmount.toNat + 1000 < 2 ^ 64
    decide +kernel
  have ok : d.ok := claim_works_holds _ (by rw [oldMint]; rfl) (by rw [oldDest]; rfl) allowed ready
  exact ⟨d, rfl, rfl, allowed, ok, ready, by rw [oldMint]; decide, by rw [oldDest]; decide,
    by rw [payout]; decide, rfl, rfl, by rw [oldMint]; rfl, by rw [oldDest]; rfl, stepped d rfl ok⟩

/-! ### The history -/

/-- The claim of `SomeClaim`, with mint and destination that are no programs. -/
theorem claimDue : ∃ (dep : Deployment) (s : Submit) (d : Claim), Later dep s d ∧ s.ok ∧ 0 < s.added ∧
    s.pool.key = d.pool.key ∧ s.chk.key = d.chk.key ∧ Reached entry dep d.c ∧ d.pid = dep.progId ∧ d.Allowed ∧
    d.ok ∧ d.TokensReady ∧ d.mint.old.lamports ≠ 0 ∧ d.dest.old.lamports ≠ 0 ∧ 0 < d.payout ∧
    d.mint.old.executable = false ∧ d.dest.old.executable = false := by
  obtain ⟨c1, _, _, _, _, e1, s1, w1, built, free⟩ := afterInit
  obtain ⟨c2, _, _, _, _, e2, s2, w2, cf2, t2, chk2, pool2, -⟩ :=
    afterAdd c1 s1 w1 built (free _ (by decide))
  obtain ⟨c3, _, _, _, _, e3, s3, w3, cf3, t3, k3, counted, pool3⟩ :=
    afterChk c2 s2 w2 cf2 t2 (chk2.trans (free _ (by decide)))
  obtain ⟨c4, _, _, _, _, e4, s4, w4, cf4, t4, chk4, p4⟩ :=
    afterPool c3 s3 w3 cf3 t3 (pool3.trans (pool2.trans (free _ (by decide))))
  obtain ⟨s, sc, sp, sok, added, spool, schk, -, -, -, -, e5, s5, w5, cf5, k5, p5⟩ :=
    afterSubmit { c4 with slot := 60 } rfl ⟨w4.rent, w4.money, w4.rest⟩ cf4 t4 (chk4 ▸ k3) (chk4 ▸ counted) p4
  obtain ⟨d, dc, dp, allowed, ok, ready, mintLive, destLive, pays, dpool, dchk, mintPlain,
    destPlain, e6⟩ :=
    theClaim { s.committed with slot := 200 } rfl ⟨w5.rent, w5.money, w5.rest⟩ cf5 k5 p5
  have reachedSubmit : Reached entry dep s.c := by
    rw [sc]
    exact ⟨rfl, by decide, chain systemProgId, _, starts_new,
      .entry assigned (.entry e1 (.entry e2 (.entry e3 (.entry e4 (later _ 60 (by rw [s4]; decide) (.nil _))))))⟩
  have between : HistoryPath (EntryStep dep) s.committed [] d.c := by
    rw [dc]
    exact later _ 200 (by rw [s5]; decide) (.nil _)
  have reached : Reached entry dep d.c := by
    rw [dc]
    exact ⟨rfl, by decide, chain systemProgId, _, starts_new,
      .entry assigned (.entry e1 (.entry e2 (.entry e3 (.entry e4
        (later _ 60 (by rw [s4]; decide) (.entry e5 (later _ 200 (by rw [s5]; decide) (.nil _))))))))⟩
  refine ⟨dep, s, d, ⟨reachedSubmit, ⟨sp, sc ▸ e5⟩, ⟨dp, dc ▸ e6⟩, [], between⟩, sok, added,
    spool.trans dpool.symm, schk.trans dchk.symm, reached, dp, allowed, ok, ready, mintLive, destLive, pays,
    mintPlain, destPlain⟩

theorem someClaim : SomeClaim := by
  obtain ⟨dep, s, d, later_, sok, added, pool, chk, reached, ours, allowed, ok, ready, mintLive, destLive, pays, -⟩ :=
    claimDue
  exact ⟨dep, s, d, later_, sok, added, pool, chk, reached, ours, allowed, ok, ready, mintLive, destLive, pays⟩

#print axioms someClaim

end Percolator.Incentives.ExampleProof

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.ExampleProof."
