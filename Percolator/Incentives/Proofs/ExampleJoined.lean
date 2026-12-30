import Percolator.Governance.Proofs.ExampleVeto
import Percolator.Incentives.Proofs.ExampleLong

/-!
# Example: one history of both programs

The premises of `ProposalUsedOnce`, met together, by two kinds of use. A distributor's Governance opens a realm, a
voter locks coins, somebody proposes a new target, the voter votes and the proposal passes. Somebody proposes a new
rate, and the voter votes for it. `AddTarget` adds the target. When the second vote is over, Governance marks the rate
proposal as passed, and `ApplyRate` applies it. A second `AddTarget` and a second `ApplyRate` are refused. Each program
sees what the other does as instructions of strangers. Each call succeeds by what its page says.
-/
set_option autoImplicit false

namespace Percolator.Incentives.ExampleJoined
open LeanSVM LeanSVM.Svm.WitnessKit LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator.Incentives Percolator.Incentives.ExampleProof Percolator.Incentives.ExampleLong
open Percolator.Governance.Abi
open LeanSVM.Verify.ExampleHistory (update committed_update wrote_at created_at)
open Percolator.Governance.Proofs.ExampleVeto (vetoProposeAccounts recordKey1 vote1Accounts voteRecord)

abbrev G : Deployment := Percolator.Governance.Proofs.Example.dep
abbrev I : Deployment := Percolator.Incentives.ExampleProof.dep

/-! ### What one program sees of the other -/

/-- An instruction of `q`, by the accounts that it may write. -/
theorem seen {op : UInt8} {n : Nat} {entry : Ptr → SolanaM Unit} (dep : Deployment) (d : Attempt entry op n) (ok : d.ok)
    (other : d.pid ≠ dep.progId) (notSystem : dep.progId ≠ systemProgId) (qSystem : d.pid ≠ systemProgId)
    (qToken : d.pid ≠ splTokenProgId)
    (changes : ∀ m ∈ d.metas, m.isWritable = true →
      d.committed.acctOrEmpty m.key = d.c.acctOrEmpty m.key ∧ d.committed.accts m.key = d.c.accts m.key ∨
      ((d.c.acctOrEmpty m.key).owner = d.pid ∧ (d.committed.acctOrEmpty m.key).owner = d.pid) ∨
      ((d.c.acctOrEmpty m.key).owner = systemProgId ∧
        ((d.committed.acctOrEmpty m.key).owner = systemProgId ∨ (d.committed.acctOrEmpty m.key).owner = d.pid))) :
    Strangers dep d.c d.committed := by
  refine strangers_of_creation dep d.pid _ _ other notSystem qSystem qToken ?_ fun k => ?_
  · obtain ⟨post, run, accepted⟩ := ok
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
    rfl
  cases writes : metaIsWritable d.metas k with
  | false =>
    refine .inl ?_
    unfold Attempt.committed
    split
    · next post _ =>
      rcases commitIx_accts_cases d.c d.metas d.sg post k with same | ⟨_, _, _, w, _⟩
      · exact same
      · rw [writes] at w; cases w
    · rfl
  | true =>
    obtain ⟨m, member, both⟩ := List.any_eq_true.mp writes
    rw [Bool.and_eq_true] at both
    obtain rfl := eq_of_beq both.1
    rcases changes m member both.2 with ⟨-, same⟩ | rest
    · exact .inl same
    · exact .inr rest

/-- One transaction of the System program, which gives zeroed accounts to a program. -/
theorem assignment (dep : Deployment) (c c' : Chain) (notSystem : dep.progId ≠ systemProgId)
    (clock : c' = { c with accts := c'.accts, keysConsistent := c'.keysConsistent })
    (changes : ∀ k, c'.accts k = c.accts k ∨
      (c.acctOrEmpty k).owner = systemProgId ∧ ∀ i, byteArrayRead (c'.acctOrEmpty k).data i = 0) :
    EntryStep dep c (.other systemProgId) c' := by
  refine .other notSystem.symm ?_ clock
  refine ⟨Nat.le_of_eq (congrArg (fun x : Chain => x.slot.toNat) clock).symm, fun k a had foreign => ?_,
    fun target k b _ before has owned i _ => ?_, fun token => absurd token (by decide)⟩
  · rcases changes k with same | ⟨was, -⟩
    · exact ⟨a.lamports, Nat.le_refl _, same.trans had⟩
    · simp only [Chain.acctOrEmpty, had] at was
      exact absurd was foreign
  · rcases changes k with same | ⟨-, zero⟩
    · rw [same] at has
      rcases before with none_ | ⟨y, was, not_⟩
      · exact nomatch none_.symm.trans has
      · exact absurd (Option.some.inj (was.symm.trans has) ▸ owned) not_
    · have := zero i
      simp only [Chain.acctOrEmpty, has] at this
      exact this

/-! ### The chain

Governance's accounts and voter as in its own example, and this program's as in its. `start i g` has the config of
`i` and five zeroed accounts of `g`. -/

def start (i g : Pubkey) : Chain :=
  update (Percolator.Governance.Proofs.Example.start g) (cfgAcct i :: others)

theorem out {c : Chain} {new : List ChainAcct} {k : Pubkey} (away : ∀ a ∈ new, a.key ≠ k) :
    (update c new).accts k = c.accts k := by
  have : new.find? (fun a => a.key == k) = none :=
    List.find?_eq_none.mpr fun a member h => away a member (eq_of_beq h)
  change (new.find? fun a => a.key == k).or (c.accts k) = _
  rw [this]
  rfl

abbrev govKeys : List Pubkey := Percolator.Governance.Proofs.Example.programKeys

/-- Zeroed accounts are given to Governance, then the config to this program. -/
theorem assigned : JoinedStep I G (start systemProgId systemProgId) (.other systemProgId) (start pid abiGovPid) := by
  have gives : ∀ dep : Deployment, dep.progId ≠ systemProgId →
      Strangers dep (start systemProgId systemProgId) (start pid abiGovPid) := by
    intro dep notSystem
    refine .step (c' := start systemProgId abiGovPid) (assignment dep _ _ notSystem rfl fun k => ?_)
      (.step (assignment dep _ _ notSystem rfl fun k => ?_) (.nil _))
    · by_cases listed : k ∈ govKeys
      · refine .inr ?_
        simp only [govKeys, Percolator.Governance.Proofs.Example.programKeys, List.mem_cons, List.not_mem_nil,
          or_false] at listed
        rcases listed with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide +kernel, fun i => byteArrayRead_mkZeroBytes _ i⟩
      · refine .inl ?_
        simp only [govKeys, Percolator.Governance.Proofs.Example.programKeys, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at listed
        obtain ⟨r, e, p, e2, v⟩ := listed
        simp only [start, Percolator.Governance.Proofs.Example.start,
          Percolator.Governance.Proofs.Example.blank, update, List.find?_cons, beq_false_of_ne (Ne.symm r),
          beq_false_of_ne (Ne.symm e), beq_false_of_ne (Ne.symm p), beq_false_of_ne (Ne.symm e2),
          beq_false_of_ne (Ne.symm v)]
    · by_cases config : k = cfgKey
      · subst config
        refine .inr ⟨by decide +kernel, fun i => ?_⟩
        change byteArrayRead (bytes (zeros 208)) i = 0
        unfold byteArrayRead
        split
        · exact List.getElem_replicate ..
        · rfl
      · refine .inl ?_
        have miss : ∀ who, ((cfgAcct who).key == k) = false := fun _ => beq_false_of_ne (Ne.symm config)
        simp only [start, update, List.find?_cons, miss]
  exact .third (gives I (by decide)) (gives G (by decide))

/-! ### Governance: open, lock, propose, vote, pass -/

/-- The proposal: a second target, which rewards `rewarded2`. -/
def myProp (passed : UInt8) (yes : UInt64) : ChainAcct :=
  ⟨abiPropKey, abiGovPid, 1_000_000, bytes (u32ToLeBytes PROPOSAL ++ [passed, ADD_TARGET, 0, 0] ++
    pubkeyToBytes abiRealmKey ++ u64ToLeBytes 0 ++ pubkeyToBytes rewarded2 ++ pubkeyToBytes receiptProg ++
    u64ToLeBytes 0 ++ u64ToLeBytes 60 ++ u64ToLeBytes 1000 ++ u64ToLeBytes yes), false⟩

def opened : Chain := update (start pid abiGovPid) Percolator.Governance.Proofs.Example.newRealm
def locked : Chain := update opened Percolator.Governance.Proofs.Example.newLock
def proposed : Chain := update locked [mkRealmAcct 50 abiEscBump 1, myProp 0 0]
def voted : Chain := update proposed
  [myProp 0 600, Percolator.Governance.Proofs.Example.escrow 60, Percolator.Governance.Proofs.Example.record,
    ⟨abiOwnerKey, systemProgId, 4_382_000, mkZeroBytes 0, false⟩]
def ended : Chain := { voted with slot := 60 }
def passedChain : Chain := update ended [myProp 1 600]

abbrev gcall := Percolator.Governance.Proofs.Example.call

open Percolator.Governance.Proofs.Example (escrowKey vetoPropKey record lockAccounts voteAccounts newRealm newLock)
open Percolator.Governance.Audit Percolator.GovernanceModule

def openCall : Percolator.Governance.Audit.OpenRealm := gcall 0 4 (start pid abiGovPid) initRealmMs [abiRealmKey]
  initRealmIx50 (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def lockCall : Percolator.Governance.Audit.LockCoins := gcall 1 7 opened
  Percolator.Governance.Proofs.Example.lockAccounts [abiOwnerKey, Percolator.Governance.Proofs.Example.escrowKey]
  (lockVoteIx 600) (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def proposeCall : Percolator.Governance.Audit.Propose := gcall 3 3 locked proposeMs [abiPropKey]
  (createProposalIx ADD_TARGET 0 0 rewarded2 receiptProg) (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def voteCall : Percolator.Governance.Audit.Vote := gcall 4 5 proposed
  Percolator.Governance.Proofs.Example.voteAccounts [abiOwnerKey] castVoteIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def passCall : Percolator.Governance.Audit.Finalize := gcall 5 3 ended finMs [] finalizeProposalIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem open_ok : openCall.ok := (Percolator.Governance.Proofs.OpenRealm.whoCan _).mpr {
  accounts := by reads!
  data := by reads!
  realm := by reads!
  mint := by reads!
  vault := by reads!
  authority := LeanSVM.Verify.ExampleHistory.canonical (by decide +kernel) }

open Percolator.Governance.Proofs in
theorem open_leaves : openCall.committed = opened := by
  have wrote := (OpenRealm.wrote _ open_ok).1
  refine committed_update open_ok (new := newRealm) ?_ (openCall.onlyChanges wrote (by decide) (by decide)) (by decide)
  refine List.forall_mem_cons.mpr ⟨?_, nofun⟩
  exact (wrote_at wrote (List.Mem.head _) (by decide) (by decide +kernel)).trans (by decide +kernel)

open Percolator.Governance.Proofs in
theorem lock_ok : lockCall.ok := by locks!
open Percolator.Governance.Proofs in
theorem lock_leaves : lockCall.committed = locked := by lock_leaves! lock_ok
open Percolator.Governance.Proofs in
theorem propose_ok : proposeCall.ok := by proposes!
open Percolator.Governance.Proofs in
theorem propose_leaves : proposeCall.committed = proposed := by
  two_records! propose_ok, (Propose.wrote _ propose_ok).2.1
open Percolator.Governance.Proofs in
theorem vote_ok : voteCall.ok := by votes!
open Percolator.Governance.Proofs in
theorem vote_leaves : voteCall.committed = voted := by vote_leaves! vote_ok
open Percolator.Governance.Proofs in
theorem pass_ok : passCall.ok := (Decide.finalize_whoCan _).mpr {
  accounts := by reads!
  proposal := by reads!
  realm := by reads!
  mint := by reads!
  undecided := by reads!
  time := by
    reads!
  majority := by
    reads! }
open Percolator.Governance.Proofs in
theorem pass_leaves : passCall.committed = passedChain := by
  have wrote := (Decide.finalize_wrote _ pass_ok).1
  refine committed_update pass_ok ?_ (Attempt.onlyChanges wrote (by decide) (by decide)) (by decide)
  refine List.forall_mem_cons.mpr ⟨?_, nofun⟩
  exact (wrote_at wrote (List.Mem.head _) (by decide) (by decide +kernel)).trans (by decide +kernel)


/-! ### The same steps, as this program sees them -/

/-- A change that the call may make to an account that it may write, by the owners. -/
macro "owners!" : tactic => `(tactic| first
  | exact .inr (.inl ⟨by decide +kernel, by decide +kernel⟩)
  | exact .inr (.inr ⟨by decide +kernel, .inl (by decide +kernel)⟩)
  | exact .inr (.inr ⟨by decide +kernel, .inr (by decide +kernel)⟩)
  | exact .inl ⟨rfl, rfl⟩)

/-- A Governance call that keys on the curve sign, seen by this program. -/
theorem governs {op : UInt8} {n : Nat} {d : Attempt dispatch op n} {c' : Chain} (ok : d.ok) (leaves : d.committed = c')
    (ours : d.pid = abiGovPid) (keys : ∀ k ∈ d.sg, Ed25519.isOffCurveBytes (pubkeyToBytes k) = false)
    (seenBy : Strangers I d.c c') : JoinedStep I G d.c (.other abiGovPid) c' :=
  .governance (Percolator.Governance.Proofs.Example.move ok leaves ours keys).2 seenBy

/-- What this program sees of a Governance call that writes no token account. -/
macro "sees! " d:term ", " ok:term ", " leaves:term : tactic => `(tactic| (
  refine $leaves ▸ seen I $d $ok (show abiGovPid ≠ pid by decide) (show pid ≠ systemProgId by decide)
    (show abiGovPid ≠ systemProgId by decide) (show abiGovPid ≠ splTokenProgId by decide) ?_
  rw [$leaves:term]
  simp only [$d:term, Percolator.Governance.Proofs.Example.call, ExampleHistory.call, initRealmMs, proposeMs,
    createProposalMetas, vetoProposeAccounts, voteAccounts, vote1Accounts, castVoteMetas, finMs,
    finalizeProposalMetas, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first
    | exact fun _ h => absurd h List.not_mem_nil
    | (intro writable; first | exact Bool.noConfusion writable | owners!)))

theorem opened_step : JoinedStep I G (start pid abiGovPid) (.other abiGovPid) opened :=
  governs open_ok open_leaves rfl (by decide +kernel) (by sees! openCall, open_ok, open_leaves)

/-- The token accounts after the lock: the voter's is empty and the vault has the coins. -/
def paid : Chain := update opened [mkSplTokAcct abiOwnTokKey abiOwnerKey 0,
  mkSplTokAcct abiVaultKey abiEscAuthKey 600]

/-- The voter's transfer to the vault, as a transaction of the token program. -/
theorem transfer : EntryStep I opened (.other splTokenProgId) paid := by
  have other : ∀ k, k ≠ abiOwnTokKey → k ≠ abiVaultKey → paid.accts k = opened.accts k := fun k a b => by
    refine out fun x member => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact Ne.symm a
    · exact Ne.symm b
  have token : ∀ k, k = abiOwnTokKey ∨ k = abiVaultKey →
      (opened.acctOrEmpty k).owner = splTokenProgId ∧ (paid.acctOrEmpty k).owner = splTokenProgId := by
    rintro k (rfl | rfl) <;> exact ⟨by decide +kernel, by decide +kernel⟩
  have split : ∀ k, paid.accts k = opened.accts k ∨ (k = abiOwnTokKey ∨ k = abiVaultKey) := fun k => by
    by_cases a : k = abiOwnTokKey
    · exact .inr (.inl a)
    by_cases b : k = abiVaultKey
    · exact .inr (.inr b)
    exact .inl (other k a b)
  refine .other (show splTokenProgId ≠ pid by decide) ?_ rfl
  refine ⟨Nat.le_refl _, fun k a had foreign => ?_, fun target k b ne before has owned i _ => ?_, fun _ => ?_⟩
  · rcases split k with same | listed
    · exact ⟨a.lamports, Nat.le_refl _, same.trans had⟩
    · have := (token k listed).1
      simp only [Chain.acctOrEmpty, had] at this
      exact absurd this foreign
  · exfalso
    rcases split k with same | listed
    · rw [same] at has
      rcases before with none_ | ⟨y, was, not_⟩
      · exact nomatch none_.symm.trans has
      · exact not_ (Option.some.inj (was.symm.trans has) ▸ owned)
    · have := (token k listed).2
      simp only [Chain.acctOrEmpty, has] at this
      exact ne (owned.symm.trans this)
  · refine ⟨[abiOwnerKey], fun k member => ?_, fun k => ?_⟩
    · simp [ExternalCannotSign, Percolator.Incentives.ExampleProof.dep, Deployment.anyone]
    rcases split k with same | rfl | rfl
    · rw [same]
      cases had : opened.accts k with
      | none =>
        have empty : (opened.acctOrEmpty k).data.size = 0 := by
          simp only [Chain.acctOrEmpty, had]
          rfl
        exact ⟨fun token => absurd (empty.symm.trans token.2.1) (by decide),
          fun mint => absurd (empty.symm.trans mint.2.1) (by decide), fun _ _ none_ => nomatch none_⟩
      | some a =>
        rw [show opened.acctOrEmpty k = a by simp only [Chain.acctOrEmpty, had]]
        exact .same_data rfl (Nat.le_refl _) rfl
    · rw [show opened.acctOrEmpty abiOwnTokKey = mkSplTokAcct abiOwnTokKey abiOwnerKey 600 from rfl]
      exact ⟨fun _ => .inr (.inl (.inl (List.mem_singleton.mpr (by decide +kernel)))),
        fun mint => absurd mint.2.1 (by decide +kernel), fun _ b after mint => by
          cases Option.some.inj ((show paid.accts abiOwnTokKey = some _ from rfl).symm.trans after)
          exact absurd mint.2.1 (by decide +kernel)⟩
    · rw [show opened.acctOrEmpty abiVaultKey = mkSplTokAcct abiVaultKey abiEscAuthKey 0 from rfl]
      refine ⟨fun _ => .inl ⟨mkSplTokAcct abiVaultKey abiEscAuthKey 600, rfl, ?_⟩,
        fun mint => absurd mint.2.1 (by decide +kernel), fun _ b after mint => by
          cases Option.some.inj ((show paid.accts abiVaultKey = some _ from rfl).symm.trans after)
          exact absurd mint.2.1 (by decide +kernel)⟩
      constructor
      · exact ⟨rfl, by decide +kernel, .inl (by decide +kernel)⟩
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact .inl (by decide +kernel)
      · exact .inl (by decide +kernel)
      · exact fun native =>
          absurd (show (mkSplTokAcct abiVaultKey abiEscAuthKey 0).splIsNative = 0 by decide +kernel) native

/-- What is left of the lock: the escrow. -/
theorem escrowed : Strangers I paid locked := by
  have same : ∀ k, k ≠ escrowKey → locked.accts k = paid.accts k := fun k away => by
    have miss : ((Percolator.Governance.Proofs.Example.escrow 0).key == k) = false := beq_false_of_ne (Ne.symm away)
    change (List.find? _ _).or _ = (List.find? _ _).or _
    simp only [newLock, List.find?_cons, miss, List.find?_nil]
  refine strangers_of_creation I abiGovPid _ _ (show abiGovPid ≠ pid by decide) (show pid ≠ systemProgId by decide)
    (by decide) (by decide) rfl fun k => ?_
  by_cases escrow : k = escrowKey
  · subst escrow
    exact .inr (.inl ⟨by decide +kernel, by decide +kernel⟩)
  · exact .inl (same k escrow)

theorem locked_step : JoinedStep I G opened (.other abiGovPid) locked :=
  governs lock_ok lock_leaves rfl (by decide +kernel) (.step transfer escrowed)
theorem proposed_step : JoinedStep I G locked (.other abiGovPid) proposed :=
  governs propose_ok propose_leaves rfl (by decide +kernel) (by sees! proposeCall, propose_ok, propose_leaves)
theorem voted_step : JoinedStep I G proposed (.other abiGovPid) voted :=
  governs vote_ok vote_leaves rfl (by decide +kernel) (by sees! voteCall, vote_ok, vote_leaves)
theorem passed_step : JoinedStep I G ended (.other abiGovPid) passedChain :=
  governs pass_ok pass_leaves rfl (by decide +kernel) (by sees! passCall, pass_ok, pass_leaves)


/-! ### A second proposal, for the rate -/

/-- Where the second proposal lives: the spare proposal account of Governance's example. -/
abbrev ratePropKey : Pubkey := vetoPropKey

/-- The second proposal of the realm, number 1: half the rate. -/
def rate (passed : UInt8) (yes : UInt64) : ChainAcct :=
  mkProposalAcct ratePropKey passed SET_RATE 0 1 abiOtherKey 110 1000 yes 5000

/-- With the first proposal passed, somebody proposes the rate. -/
def asked : Chain := update passedChain [mkRealmAcct 50 abiEscBump 2, rate 0 0]

/-- The voter votes for it with the coins that are still locked. -/
def backed : Chain := update asked
  [rate 0 600, Percolator.Governance.Proofs.Example.escrow 110, voteRecord recordKey1 abiOwnerKey,
    ⟨abiOwnerKey, systemProgId, 3_764_000, mkZeroBytes 0, false⟩]

def askCall : Percolator.Governance.Audit.Propose := gcall 3 3 passedChain vetoProposeAccounts [ratePropKey]
  (createProposalIx SET_RATE 0 5000 abiOtherKey Pubkey.zero) (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def backCall : Percolator.Governance.Audit.Vote := gcall 4 5 asked vote1Accounts [abiOwnerKey] castVoteIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

open Percolator.Governance.Proofs in
theorem ask_ok : askCall.ok := by proposes!
open Percolator.Governance.Proofs in
theorem ask_leaves : askCall.committed = asked := by
  two_records! ask_ok, (Propose.wrote _ ask_ok).2.1
open Percolator.Governance.Proofs in
theorem back_ok : backCall.ok := by votes!
open Percolator.Governance.Proofs in
theorem back_leaves : backCall.committed = backed := by vote_leaves! back_ok

theorem asked_step : JoinedStep I G passedChain (.other abiGovPid) asked :=
  governs ask_ok ask_leaves rfl (by decide +kernel) (by sees! askCall, ask_ok, ask_leaves)
theorem backed_step : JoinedStep I G asked (.other abiGovPid) backed :=
  governs back_ok back_leaves rfl (by decide +kernel) (by sees! backCall, back_ok, back_leaves)

/-! ### This program: `Init`, `AddFirst`, and the voted target -/

/-- Schedule as in the program's own example, and the Governance program and realm from above. -/
def initData' : ByteArray :=
  bytes ([0] ++ u64ToLeBytes 1000 ++ u64ToLeBytes 0 ++ u64ToLeBytes 1000 ++ u64ToLeBytes 100 ++ u64ToLeBytes 2 ++
    u64ToLeBytes 4 ++ pubkeyToBytes abiGovPid ++ pubkeyToBytes abiRealmKey)

def initCall' : Init where
  c := backed
  pid := pid
  sg := [cfgKey]
  ix := initData'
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

theorem init_ok : initCall'.ok := by
  refine init_works _ ⟨by change [cfgKey, mintKey, authKey].Nodup; decide, rfl,
    by change initData'.size = 113; decide +kernel, by change cfgKey ∈ [cfgKey]; decide, by rfl, ?_, ?_, authAt, ?_⟩
  · change IsRecord (cfgAcct pid) pid IncentiveConfig.size 0
    exact ⟨by decide, rfl, by decide +kernel, by decide +kernel⟩
  · change mintAcct.owner = splTokenProgId ∧ mintAcct.data.size = 82 ∧ byteArrayRead mintAcct.data 45 = 1 ∧
      byteArrayReadU32 mintAcct.data 46 = 0 ∧ byteArrayReadU32 mintAcct.data 0 = 1 ∧
      byteArrayReadPubkey mintAcct.data 4 = authKey
    decide +kernel
  · change 0 < (byteArrayReadU64 initData' 1).toNat ∧ byteArrayReadU64 initData' 1 ≤ byteArrayReadU64 initData' 17 ∧
      2 ≤ (byteArrayReadU64 initData' 25).toNat ∧ 2 ≤ (byteArrayReadU64 initData' 33).toNat ∧
      1 ≤ (byteArrayReadU64 initData' 41).toNat ∧ (byteArrayReadU64 initData' 41).toNat ≤ 1024
    decide +kernel

abbrev votedMetas : List TxAccMeta :=
  [⟨cfgKey, true⟩, ⟨abiPropKey, false⟩, ⟨user, true⟩, ⟨systemProgId, false⟩, ⟨target2, true⟩, ⟨rewarded2, false⟩]

def votedCall (c : Chain) (fits : AgaveTxBounds c votedMetas [user] (bytes [9])) : AddTarget where
  c := c
  pid := pid
  sg := [user]
  ix := bytes [9]
  metas := votedMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 6
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- What this program reads of the config from `AddTarget` on. -/
structure Adopted (c : Chain) : Prop where
  record : IsRecord (c.acctOrEmpty cfgKey) pid IncentiveConfig.size CONFIG
  program : (cfgOf (c.acctOrEmpty cfgKey)).govProgram = abiGovPid
  realm : (cfgOf (c.acctOrEmpty cfgKey)).govRealm = abiRealmKey
  delay : (cfgOf (c.acctOrEmpty cfgKey)).activationDelayEpochs = 2
  len : (cfgOf (c.acctOrEmpty cfgKey)).epochLenSlots = 100
  genesis : (cfgOf (c.acctOrEmpty cfgKey)).genesisSlot = 60
  pending : (cfgOf (c.acctOrEmpty cfgKey)).pendingMintPropId = 0

/-- After `Init` and `AddFirst`, `AddTarget` with the voted proposal. Each of the three is an instruction of this
program that Governance sees as strangers'. -/
theorem targets : ∃ (d : AddTarget) (before : List TxEntry), HistoryPath (JoinedStep I G) backed before d.c ∧
    d.ok ∧ JoinedRun I G d ∧ d.cfg.before.govProgram = abiGovPid ∧ d.prop.before.passed = PASSED ∧
    d.cfg.key = cfgKey ∧ d.prop.key = abiPropKey ∧ d.prop.old = myProp 1 600 ∧ d.committed.slot = 60 ∧
      d.committed.rent = {} ∧ Adopted d.committed ∧
    90000000 ≤ (d.committed.acctOrEmpty user).lamports.toNat ∧
    (d.committed.acctOrEmpty target2).owner = pid ∧ (d.committed.acctOrEmpty target2).lamports ≠ 0 ∧
    (d.committed.acctOrEmpty target2).data.size ≤ 1000 ∧
    d.committed.acctOrEmpty user = { userAcct with lamports := (d.committed.acctOrEmpty user).lamports } ∧
    (d.committed.acctOrEmpty targetKey).data.size ≤ 1000 ∧
    ∀ k, k ∉ [cfgKey, targetKey, user, target2] → d.committed.acctOrEmpty k = backed.acctOrEmpty k := by
  have seenInit : JoinedStep I G backed (.ours initCall'.metas initCall'.sg initCall'.ix initCall'.calls)
      initCall'.committed := by
    obtain ⟨data, -⟩ := init_effect _ init_ok
    refine .incentives (stepped initCall' rfl init_ok)
      (seen G initCall' init_ok (show pid ≠ abiGovPid by decide) (show abiGovPid ≠ systemProgId by decide)
        (show pid ≠ systemProgId by decide) (show pid ≠ splTokenProgId by decide) ?_)
    refine List.forall_mem_cons.mpr ⟨fun _ => .inr (.inl ⟨by decide +kernel, ?_⟩), ?_⟩
    · rw [show initCall'.committed.acctOrEmpty cfgKey = initCall'.cfg.new from stays initCall' init_ok (alive _ data)]
      exact (congrArg ChainAcct.owner data.2.1).trans (by decide +kernel)
    · refine List.forall_mem_cons.mpr ⟨fun w => Bool.noConfusion w, List.forall_mem_cons.mpr
        ⟨fun w => Bool.noConfusion w, fun _ h => absurd h List.not_mem_nil⟩⟩
  obtain ⟨data, tag, -, -, -, mint, program, realm, init, ramp, term, len, delay, max, -, bps, pend, from_, count,
    propId, reserve, only⟩ := init_effect _ init_ok
  obtain ⟨c, c_is⟩ : ∃ c, c = initCall'.committed := ⟨_, rfl⟩
  have cfg1 : c.acctOrEmpty cfgKey = initCall'.cfg.new := c_is ▸ stays initCall' init_ok (alive _ data)
  have rest : ∀ k, k ≠ cfgKey → c.acctOrEmpty k = backed.acctOrEmpty k := fun k h =>
    c_is ▸ only k (fun m => h (List.mem_singleton.1 m))
  have slot : c.slot = 60 := c_is ▸ (clock initCall' init_ok).1
  have rent : c.rent = {} := c_is ▸ (clock initCall' init_ok).2
  have user0 : c.acctOrEmpty user = userAcct := (rest _ (by decide)).trans (by decide +kernel)
  have target0 : c.acctOrEmpty targetKey = (chain pid).acctOrEmpty targetKey :=
    (rest _ (by decide)).trans (by decide +kernel)
  have isCfg : IsRecord (c.acctOrEmpty cfgKey) pid IncentiveConfig.size BUILDING := by
    rw [cfg1]
    exact ⟨alive _ data, (congrArg ChainAcct.owner data.2.1).trans (by decide +kernel),
      data.2.2.trans (by decide +kernel), tag⟩
  have fits : AgaveTxBounds c addMetas [cfgKey, user] ExampleProof.addData := by
    refine small (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · change (c.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [isCfg.2.2.1]; decide
    · change (c.acctOrEmpty targetKey).data.size ≤ 1000
      rw [target0]; decide +kernel
    · change (c.acctOrEmpty user).data.size ≤ 1000
      rw [user0]; decide +kernel
    · change (c.acctOrEmpty systemProgId).data.size ≤ 1000
      rw [rest _ (by decide)]; decide +kernel
    · change (c.acctOrEmpty rewarded).data.size ≤ 1000
      rw [rest _ (by decide)]; decide +kernel
  let a := addCall c fits
  have oldTarget : a.target.old = (chain pid).acctOrEmpty targetKey := target0
  have oldUser : a.payer.old = userAcct := user0
  have before : a.cfg.before = initCall'.cfg.after := congrArg (fun x : ChainAcct => cfgOf x) cfg1
  have allowed : a.Allowed := by
    refine ⟨by change [cfgKey, targetKey, user, systemProgId, rewarded].Nodup; decide, rfl,
      by change ExampleProof.addData.size = 43; decide +kernel, rfl, by change cfgKey ∈ [cfgKey, user]; decide, by rfl,
      isCfg, by change user ∈ [cfgKey, user]; decide, by rfl, by rfl, ?_, targetAt', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Unused
      rw [oldTarget]
      exact ⟨rfl, by decide +kernel⟩
    · change (byteArrayRead ExampleProof.addData 1).toNat ≤ 2; decide +kernel
    · change 0 < (byteArrayReadU64 ExampleProof.addData 34).toNat; decide +kernel
    · rw [before, init.trans (show byteArrayReadU64 initData' 1 = 1000 by decide +kernel)]
      change 0 < (1000 : UInt64).toNat * (byteArrayReadU64 ExampleProof.addData 34).toNat / FULL
      decide +kernel
    · rw [before, count, max.trans (show byteArrayReadU64 initData' 41 = 4 by decide +kernel)]; decide
    · rw [before, reserve]
      change (0 : UInt64).toNat + (byteArrayReadU64 ExampleProof.addData 34).toNat ≤ FULL
      decide +kernel
    · change (byteArrayRead ExampleProof.addData 42).toNat ≤ 1; decide +kernel
  have amount : missing a.c.rent a.target IncentiveTarget.size ≤ 10000000 :=
    cheap rent _ _ (by decide +kernel)
  have added_ok : a.ok :=
    addFirst_works _ (by rw [oldTarget]; decide +kernel) (by rw [oldUser]; rfl) (usual rent)
      (by
        refine ⟨by change user ∈ [cfgKey, user]; decide, by rfl, fun _ => ⟨?_, ?_⟩⟩
        · unfold Unused; rw [oldUser]; exact ⟨rfl, rfl⟩
        · rw [oldUser]; exact Nat.le_trans amount (by decide)) allowed
  obtain ⟨new, live, ttag, -, -, -, -, -, -, -, -, -, countUp, reserveUp, ctag, gen, whole, cdata, paid, only2⟩ :=
    addFirst_effect _ added_ok
  have cfg2 : a.committed.acctOrEmpty cfgKey = a.cfg.new := stays a added_ok (alive _ cdata)
  have target1 : a.committed.acctOrEmpty targetKey = a.target.new := stays a added_ok live
  have targetOwner : a.target.new.owner = pid := by rw [← target1]; exact new.2.1
  have user1 : a.committed.acctOrEmpty user =
      { userAcct with lamports := (a.committed.acctOrEmpty user).lamports } := by
    refine paid.2.trans ?_
    rw [oldUser]
    rfl
  have rich : 1000000000000 - 10000000 ≤ (a.committed.acctOrEmpty user).lamports.toNat := by
    have sum := paid.1
    rw [oldUser] at sum
    change (a.committed.acctOrEmpty user).lamports.toNat + missing a.c.rent a.target IncentiveTarget.size =
      1000000000000 at sum
    omega
  have money : 90000000 ≤ (a.committed.acctOrEmpty user).lamports.toNat := by
    have sum := paid.1
    rw [oldUser] at sum
    change (a.committed.acctOrEmpty user).lamports.toNat + missing a.c.rent a.target IncentiveTarget.size =
      1000000000000 at sum
    omega
  have seenAdd : JoinedStep I G c (.ours a.metas a.sg a.ix a.calls) a.committed := by
    refine .incentives (stepped a rfl added_ok)
      (seen G a added_ok (show pid ≠ abiGovPid by decide) (show abiGovPid ≠ systemProgId by decide)
        (show pid ≠ systemProgId by decide) (show pid ≠ splTokenProgId by decide) ?_)
    change ∀ m ∈ addMetas, m.isWritable = true → _
    refine List.forall_mem_cons.mpr ⟨fun _ => .inr (.inl ⟨isCfg.2.1, ?_⟩), List.forall_mem_cons.mpr
      ⟨fun _ => .inr (.inr ⟨?_, .inr ((congrArg ChainAcct.owner target1).trans targetOwner)⟩),
        List.forall_mem_cons.mpr ⟨fun _ => .inr (.inr ⟨?_, .inl ((congrArg ChainAcct.owner user1).trans rfl)⟩),
          List.forall_mem_cons.mpr ⟨fun w => Bool.noConfusion w, List.forall_mem_cons.mpr
            ⟨fun w => Bool.noConfusion w, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩
    · exact (congrArg ChainAcct.owner cfg2).trans ((congrArg ChainAcct.owner cdata.2.1).trans isCfg.2.1)
    · exact (congrArg ChainAcct.owner target0).trans (by decide +kernel)
    · exact (congrArg ChainAcct.owner user0).trans rfl
  obtain ⟨w, w_is⟩ : ∃ w, w = a.committed := ⟨_, rfl⟩
  have wcfg : w.acctOrEmpty cfgKey = a.cfg.new := w_is ▸ cfg2
  have out2 : ∀ k, k ∉ [cfgKey, targetKey, user] → w.acctOrEmpty k = c.acctOrEmpty k := w_is ▸ only2
  have kept : ∀ k, k ∉ [cfgKey, targetKey, user] → w.acctOrEmpty k = backed.acctOrEmpty k := fun k h =>
    (out2 k h).trans (rest k fun e => h (e ▸ List.mem_cons_self))
  have wslot : w.slot = 60 := w_is ▸ (clock a added_ok).1.trans slot
  have wrent : w.rent = {} := w_is ▸ (clock a added_ok).2.trans rent
  have wrecord : IsRecord (w.acctOrEmpty cfgKey) pid IncentiveConfig.size CONFIG := by
    rw [wcfg]
    exact ⟨alive _ cdata, (congrArg ChainAcct.owner cdata.2.1).trans isCfg.2.1, cdata.2.2.trans isCfg.2.2.1,
      ctag.trans (ite_eq_left (show byteArrayRead ExampleProof.addData 42 = 1 by decide +kernel))⟩
  have added : a.weight = 10000 := by change byteArrayReadU64 ExampleProof.addData 34 = 10000; decide +kernel
  have fields : cfgOf (w.acctOrEmpty cfgKey) = a.cfg.after := by rw [wcfg]; rfl
  have program' : (cfgOf (w.acctOrEmpty cfgKey)).govProgram = abiGovPid := by
    rw [fields, whole]
    change a.cfg.before.govProgram = _
    rw [before]
    exact program.trans (show byteArrayReadPubkey initData' 49 = abiGovPid by decide +kernel)
  have realm' : (cfgOf (w.acctOrEmpty cfgKey)).govRealm = abiRealmKey := by
    rw [fields, whole]
    change a.cfg.before.govRealm = _
    rw [before]
    exact realm.trans (show byteArrayReadPubkey initData' 81 = abiRealmKey by decide +kernel)
  have delay' : (cfgOf (w.acctOrEmpty cfgKey)).activationDelayEpochs = 2 := by
    rw [fields, whole]
    change a.cfg.before.activationDelayEpochs = _
    rw [before]
    exact delay.trans (show byteArrayReadU64 initData' 33 = 2 by decide +kernel)
  have len' : (cfgOf (w.acctOrEmpty cfgKey)).epochLenSlots = 100 := by
    rw [fields, whole]
    change a.cfg.before.epochLenSlots = _
    rw [before]
    exact len.trans (show byteArrayReadU64 initData' 25 = 100 by decide +kernel)
  have max' : (cfgOf (w.acctOrEmpty cfgKey)).maxTargets = 4 := by
    rw [fields, whole]
    change a.cfg.before.maxTargets = _
    rw [before]
    exact max.trans (show byteArrayReadU64 initData' 41 = 4 by decide +kernel)
  have pending' : (cfgOf (w.acctOrEmpty cfgKey)).pendingMintPropId = 0 := by
    rw [fields, whole]
    change a.cfg.before.pendingMintPropId = _
    rw [before]
    exact propId
  have gen' : (cfgOf (w.acctOrEmpty cfgKey)).genesisSlot = 60 := by
    rw [fields]
    exact gen.trans ((ite_eq_left (show byteArrayRead ExampleProof.addData 42 = 1 by decide +kernel)).trans slot)
  have count' : (cfgOf (w.acctOrEmpty cfgKey)).targetCount = 1 := by
    rw [fields]
    apply UInt64.toNat.inj
    rw [countUp, before, count]; decide
  have reserve' : (cfgOf (w.acctOrEmpty cfgKey)).weightReserve = 10000 := by
    rw [fields]
    apply UInt64.toNat.inj
    rw [reserveUp, before, reserve, added]; decide
  have wuser : w.acctOrEmpty user = { userAcct with lamports := (w.acctOrEmpty user).lamports } := w_is ▸ user1
  have wmoney : 90000000 ≤ (w.acctOrEmpty user).lamports.toNat := w_is ▸ money
  have wprop : w.acctOrEmpty abiPropKey = myProp 1 600 := (kept _ (by decide)).trans (by decide +kernel)
  have wsys : w.acctOrEmpty systemProgId = backed.acctOrEmpty systemProgId := kept _ (by decide)
  have wrewarded : w.acctOrEmpty rewarded2 = backed.acctOrEmpty rewarded2 := kept _ (by decide)
  have free : (w.acctOrEmpty target2).owner = systemProgId ∧ (w.acctOrEmpty target2).data.size = 0 ∧
      (w.acctOrEmpty target2).lamports = 0 ∧ (w.acctOrEmpty target2).executable = false := by
    rw [kept _ (by decide)]
    decide +kernel
  have fits2 : AgaveTxBounds w votedMetas [user] (bytes [9]) := by
    refine small (show 6 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · change (w.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [wrecord.2.2.1]; decide
    · change (w.acctOrEmpty abiPropKey).data.size ≤ 1000
      rw [wprop]; decide +kernel
    · change (w.acctOrEmpty user).data.size ≤ 1000
      rw [wuser]; exact Nat.zero_le _
    · change (w.acctOrEmpty systemProgId).data.size ≤ 1000
      rw [wsys]; decide +kernel
    · change (w.acctOrEmpty target2).data.size ≤ 1000
      rw [free.2.1]; decide
    · change (w.acctOrEmpty rewarded2).data.size ≤ 1000
      rw [wrewarded]; decide +kernel
  let d := votedCall w fits2
  have propOld : d.prop.old = myProp 1 600 := wprop
  have prop : d.prop.before = GovProposal.readBytes (myProp 1 600).data := by rw [← propOld]; rfl
  have cfg : d.cfg.before = cfgOf (w.acctOrEmpty cfgKey) := rfl
  have userOld : d.payer.old = { userAcct with lamports := (w.acctOrEmpty user).lamports } := wuser
  have now : d.c.slot = 60 := wslot
  have allowed2 : d.Allowed := by
    refine ⟨by change [cfgKey, abiPropKey, user, systemProgId, target2, rewarded2].Nodup; decide, rfl,
      by change (bytes [9]).size = 1; decide +kernel, rfl, by rfl, by change user ∈ [user]; decide, by rfl, by rfl,
      wrecord, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, target2At, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [propOld, cfg, program']; rfl
    · rw [propOld]; decide +kernel
    · rw [propOld]; decide
    · rw [prop]; decide +kernel
    · rw [prop, cfg, realm']; decide +kernel
    · rw [prop]; decide +kernel
    · unfold applyDeadline
      rw [prop, cfg, delay', len', now]; decide +kernel
    · rw [prop]; decide +kernel
    · change rewarded2 = d.prop.before.targetKey
      rw [prop]; decide +kernel
    · exact ⟨free.1, free.2.1⟩
    · rw [prop]; decide +kernel
    · rw [prop]; decide +kernel
    · rw [cfg, count', max']; decide
    · rw [cfg, max']; decide
    · rw [cfg, reserve', prop]; decide +kernel
    · rw [cfg, delay']; decide
    · rw [cfg, len']; decide
    · rw [cfg, gen', now]; decide
    · unfold applyDeadline
      rw [prop, cfg, delay', len']; decide +kernel
    · unfold epochAt
      rw [cfg, delay', len', gen', now]; decide
  have amount2 : missing d.c.rent d.target IncentiveTarget.size ≤ 10000000 := cheap wrent _ _ (by decide +kernel)
  have can : CanPay d.payer (missing d.c.rent d.target IncentiveTarget.size) := by
    refine ⟨by change user ∈ [user]; decide, by rfl, fun _ => ⟨?_, ?_⟩⟩
    · unfold Unused; rw [userOld]; exact ⟨rfl, rfl⟩
    · rw [userOld]
      exact Nat.le_trans amount2 (Nat.le_trans (by decide) wmoney)
  have ok : d.ok := addTarget_works d free.2.2.2 (by rw [userOld]; rfl) (usual wrent) can allowed2
  obtain ⟨new3, live3, -, -, -, -, -, -, -, -, -, -, -, -, whole3, cdata3, paid3, only3⟩ := addTarget_effect d ok
  have joined : JoinedRun I G d := by
    refine ⟨rfl, .incentives (stepped d rfl ok)
      (seen G d ok (show pid ≠ abiGovPid by decide) (show abiGovPid ≠ systemProgId by decide)
        (show pid ≠ systemProgId by decide) (show pid ≠ splTokenProgId by decide) ?_)⟩
    change ∀ m ∈ votedMetas, m.isWritable = true → _
    have cfg3 : d.committed.acctOrEmpty cfgKey = d.cfg.new := stays d ok (alive _ cdata3)
    have target3 : d.committed.acctOrEmpty target2 = d.target.new := stays d ok live3
    have owner3 : (d.committed.acctOrEmpty target2).owner = pid := new3.2.1
    have user3 : (d.committed.acctOrEmpty user).owner = systemProgId := by
      refine (congrArg ChainAcct.owner paid3.2).trans ?_
      change d.payer.old.owner = _
      rw [userOld]
      rfl
    refine List.forall_mem_cons.mpr ⟨fun _ => .inr (.inl ⟨wrecord.2.1,
        (congrArg ChainAcct.owner cfg3).trans ((congrArg ChainAcct.owner cdata3.2.1).trans wrecord.2.1)⟩),
      List.forall_mem_cons.mpr ⟨fun w => Bool.noConfusion w, List.forall_mem_cons.mpr
        ⟨fun _ => .inr (.inr ⟨(congrArg ChainAcct.owner wuser).trans rfl, .inl user3⟩),
          List.forall_mem_cons.mpr ⟨fun w => Bool.noConfusion w, List.forall_mem_cons.mpr
            ⟨fun _ => .inr (.inr ⟨free.1, .inr owner3⟩), List.forall_mem_cons.mpr
              ⟨fun w => Bool.noConfusion w, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩
  have second : JoinedStep I G initCall'.committed (.ours a.metas a.sg a.ix a.calls) w := by
    rw [w_is, ← c_is]
    exact seenAdd
  have path : HistoryPath (JoinedStep I G) backed _ w := .entry seenInit (.entry second (.nil _))
  have cfg4 : d.committed.acctOrEmpty cfgKey = d.cfg.new := stays d ok (alive _ cdata3)
  have target4 : d.committed.acctOrEmpty target2 = d.target.new := stays d ok live3
  have config : IsRecord (d.committed.acctOrEmpty cfgKey) pid IncentiveConfig.size CONFIG := by
    rw [cfg4]
    exact ⟨alive _ cdata3, (congrArg ChainAcct.owner cdata3.2.1).trans wrecord.2.1, cdata3.2.2.trans wrecord.2.2.1,
      (addTarget_keeps d ok)⟩
  have read : cfgOf (d.committed.acctOrEmpty cfgKey) = d.cfg.after := by rw [cfg4]; rfl
  have adopted : Adopted d.committed := by
    refine ⟨config, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [read, whole3]
    all_goals first
      | exact program' | exact realm' | exact delay' | exact len' | exact gen' | exact pending'
  have left : 90000000 ≤ (d.committed.acctOrEmpty user).lamports.toNat := by
    have sum := paid3.1
    change (d.committed.acctOrEmpty user).lamports.toNat + missing d.c.rent d.target IncentiveTarget.size =
      d.payer.old.lamports.toNat at sum
    rw [userOld] at sum
    have rich : 1000000000000 - 10000000 ≤ (w.acctOrEmpty user).lamports.toNat := w_is ▸ rich
    change _ = (w.acctOrEmpty user).lamports.toNat at sum
    omega
  refine ⟨d, _, path, ok, joined, program', ?_, rfl, rfl, propOld, (clock d ok).1.trans wslot,
    (clock d ok).2.trans wrent, adopted, left, ?_, ?_, ?_, ?_, ?_, fun k away => ?_⟩
  · rw [prop]; decide +kernel
  · exact new3.2.1
  · rw [target4]; exact live3
  · rw [show (d.committed.acctOrEmpty target2).data.size = IncentiveTarget.size.toNat from new3.2.2.1]; decide
  · refine paid3.2.trans ?_
    rw [userOld]
    rfl
  · have same : d.committed.acctOrEmpty targetKey = a.committed.acctOrEmpty targetKey :=
      (only3 targetKey (by change targetKey ∉ [cfgKey, user, target2]; decide)).trans
        (by change w.acctOrEmpty targetKey = _; rw [w_is])
    have size : (a.committed.acctOrEmpty targetKey).data.size = IncentiveTarget.size.toNat := new.2.2.1
    rw [same, size]; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at away
    have three : k ∉ [cfgKey, user, target2] := by simp [away.1, away.2.2.1, away.2.2.2]
    refine (only3 k three).trans (kept k ?_)
    simp [away.1, away.2.1, away.2.2.1]

/-! ### One history -/

theorem unowned (p : Pubkey) (notSystem : p = pid ∨ p = abiGovPid) (k : Pubkey) :
    ((start systemProgId systemProgId).acctOrEmpty k).owner ≠ p := by
  have no : ∀ q : Pubkey, q = pid ∨ q = abiGovPid → systemProgId ≠ q := by
    rintro q (rfl | rfl) <;> decide
  cases found : (start systemProgId systemProgId).accts k with
  | none =>
    simp only [Chain.acctOrEmpty, found]
    exact no p notSystem
  | some a =>
    simp only [Chain.acctOrEmpty, found]
    change ((cfgAcct systemProgId :: others).find? fun x => x.key == k).or
      ((Percolator.Governance.Proofs.Example.start systemProgId).accts k) = some a at found
    rcases Option.or_eq_some_iff.mp found with here | ⟨-, there⟩
    · have all : ∀ x ∈ cfgAcct systemProgId :: others, x.owner ≠ pid ∧ x.owner ≠ abiGovPid := by decide +kernel
      have := all a (List.mem_of_find?_eq_some here)
      rcases notSystem with rfl | rfl
      · exact this.1
      · exact this.2
    · simp only [Percolator.Governance.Proofs.Example.start, update, mkChain] at there
      rcases Option.or_eq_some_iff.mp there with blanks | ⟨-, given⟩
      · have all : ∀ x ∈ [Percolator.Governance.Proofs.Example.blank abiRealmKey systemProgId GovRealm.size.toNat,
            Percolator.Governance.Proofs.Example.blank Percolator.Governance.Proofs.Example.escrowKey systemProgId
              VoteEscrow.size.toNat,
            Percolator.Governance.Proofs.Example.blank abiPropKey systemProgId GovProposal.size.toNat,
            Percolator.Governance.Proofs.Example.blank Percolator.Governance.Proofs.Example.escrow2Key systemProgId
              VoteEscrow.size.toNat,
            Percolator.Governance.Proofs.Example.blank Percolator.Governance.Proofs.Example.vetoPropKey systemProgId
              GovProposal.size.toNat,
            ⟨Percolator.Governance.Proofs.Example.voter2Key, systemProgId, 5_000_000, mkZeroBytes 0, false⟩,
            mkSplTokAcct Percolator.Governance.Proofs.Example.tok2Key Percolator.Governance.Proofs.Example.voter2Key
              400], x.owner ≠ pid ∧ x.owner ≠ abiGovPid := by
          decide +kernel
        have := all a (List.mem_of_find?_eq_some blanks)
        rcases notSystem with rfl | rfl
        · exact this.1
        · exact this.2
      · obtain ⟨e, at_, rfl⟩ := Option.map_eq_some_iff.mp given
        have member := List.mem_of_find?_eq_some at_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases notSystem with rfl | rfl <;> rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide +kernel

theorem starts_new (p : Pubkey) (notSystem : p = pid ∨ p = abiGovPid) :
    StartsNew p (start systemProgId systemProgId) := by
  refine ⟨unowned p notSystem, fun k a found => ?_⟩
  change ((cfgAcct systemProgId :: others).find? fun x => x.key == k).or
    ((Percolator.Governance.Proofs.Example.start systemProgId).accts k) = some a at found
  rcases Option.or_eq_some_iff.mp found with here | ⟨-, there⟩
  · have all : ∀ x ∈ cfgAcct systemProgId :: others, x.lamports ≠ 0 := by decide +kernel
    exact all a (List.mem_of_find?_eq_some here)
  · exact Percolator.Governance.Proofs.Example.funded there

/-! ### After `AddTarget`: the rate proposal passes and is applied -/

theorem clockOf {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) :
    d.committed.slot = d.c.slot ∧ d.committed.rent = d.c.rent := by
  obtain ⟨post, run, accepted⟩ := ok
  unfold Attempt.committed
  rw [Attempt.result_of_run _ run accepted]
  exact ⟨rfl, rfl⟩

/-- Once the second vote is over, Governance marks the rate proposal as passed. -/
theorem decided (w t : Chain) (accts : t.accts = w.accts) (slot : t.slot = 110)
    (proposal : w.acctOrEmpty ratePropKey = rate 0 600)
    (realm : w.acctOrEmpty abiRealmKey = backed.acctOrEmpty abiRealmKey)
    (mint : w.acctOrEmpty abiMintKey = backed.acctOrEmpty abiMintKey) :
    ∃ f : Percolator.Governance.Audit.Finalize, f.c = t ∧ f.ok ∧ JoinedStep I G t (.other abiGovPid) f.committed ∧
      f.committed.acctOrEmpty ratePropKey = rate 1 600 ∧
      ∀ k, k ≠ ratePropKey → f.committed.acctOrEmpty k = w.acctOrEmpty k := by
  have at_ : ∀ k, t.acctOrEmpty k = w.acctOrEmpty k := fun k => by unfold Chain.acctOrEmpty; rw [accts]
  have tRealm : t.acctOrEmpty abiRealmKey = mkRealmAcct 50 abiEscBump 2 :=
    (at_ _).trans (realm.trans (by decide +kernel))
  have tMint : t.acctOrEmpty abiMintKey = mkMintAcct 1000 := (at_ _).trans (mint.trans (by decide +kernel))
  have tProp : t.acctOrEmpty ratePropKey = rate 0 600 := (at_ _).trans proposal
  have fits : AgaveTxBounds t (finalizeProposalMetas ratePropKey abiRealmKey abiMintKey) [] finalizeProposalIx := by
    refine small (by decide +kernel) (fun m hm => ?_) (by decide +kernel)
    simp only [finalizeProposalMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · change (t.acctOrEmpty ratePropKey).data.size ≤ 1000
      rw [tProp]; decide +kernel
    · change (t.acctOrEmpty abiRealmKey).data.size ≤ 1000
      rw [tRealm]; decide +kernel
    · change (t.acctOrEmpty abiMintKey).data.size ≤ 1000
      rw [tMint]; decide +kernel
  let f : Percolator.Governance.Audit.Finalize := gcall 5 3 t (finalizeProposalMetas ratePropKey abiRealmKey abiMintKey)
    [] finalizeProposalIx (by decide +kernel) fits (by decide +kernel)
  have pOld : f.proposal.old = rate 0 600 := tProp
  have rOld : f.realm.old = mkRealmAcct 50 abiEscBump 2 := tRealm
  have mOld : f.mint.old = mkMintAcct 1000 := tMint
  have pNow : f.proposal.before = Percolator.GovernanceModule.GovProposal.readBytes (rate 0 600).data := by
    rw [← pOld]; rfl
  have rNow : f.realm.before =
      Percolator.GovernanceModule.GovRealm.readBytes (mkRealmAcct 50 abiEscBump 2).data := by
    rw [← rOld]; rfl
  have now : f.c.slot = 110 := slot
  have ok : f.ok := by
    refine (Percolator.Governance.Proofs.Decide.finalize_whoCan f).mpr ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, ?_⟩, ?_, ?_⟩
    · change [ratePropKey, abiRealmKey, abiMintKey].Nodup
      decide
    · rw [pOld]
      exact ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩
    · rw [rOld]
      exact ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩
    · rw [pNow]
      change _ = abiRealmKey
      decide +kernel
    · rw [rNow]
      change _ = abiMintKey
      decide +kernel
    · rw [mOld]; decide +kernel
    · rw [pNow]; decide +kernel
    · rw [pNow]; decide +kernel
    · unfold InTime
      rw [pNow, rNow, now]; decide +kernel
    · unfold coins
      rw [pNow, mOld]; decide +kernel
  have wrote := (Percolator.Governance.Proofs.Decide.finalize_wrote _ ok).1
  obtain ⟨-, data, only, -⟩ := Percolator.Governance.Proofs.Decide.finalize_effect f ok
  have after : f.committed.acctOrEmpty ratePropKey = rate 1 600 := by
    have live : (f.c.acctOrEmpty f.proposal.key).lamports ≠ 0 := by
      change f.proposal.old.lamports ≠ 0
      rw [pOld]; decide +kernel
    refine (wrote_at wrote (List.Mem.head _) List.not_mem_nil live).trans ?_
    rw [show f.c.acctOrEmpty f.proposal.key = rate 0 600 from pOld, pOld]
    decide +kernel
  have rest : ∀ k, k ≠ ratePropKey → f.committed.acctOrEmpty k = w.acctOrEmpty k := fun k away =>
    (only k (fun m => away (List.mem_singleton.1 m))).trans (at_ k)
  refine ⟨f, rfl, ok, ?_, after, rest⟩
  refine .governance (Percolator.Governance.Proofs.Example.step f rfl ok fun _ h => absurd h List.not_mem_nil).2
    (seen I f ok (show abiGovPid ≠ pid by decide) (show pid ≠ systemProgId by decide)
      (show abiGovPid ≠ systemProgId by decide) (show abiGovPid ≠ splTokenProgId by decide) ?_)
  change ∀ m ∈ finalizeProposalMetas ratePropKey abiRealmKey abiMintKey, m.isWritable = true → _
  simp only [finalizeProposalMetas, List.forall_mem_cons]
  refine ⟨fun _ => .inr (.inl ⟨?_, ?_⟩), fun w => Bool.noConfusion w, fun w => Bool.noConfusion w,
    fun _ h => absurd h List.not_mem_nil⟩
  · exact (congrArg ChainAcct.owner tProp).trans rfl
  · exact (congrArg ChainAcct.owner after).trans rfl

/-- The one address of the mark of the rate proposal. -/
abbrev rateMark2 : Pubkey :=
  ⟨11281291162703575969, 6849731448324118144, 12862774072377426839, 18206302736379038453⟩

theorem rateMark2At : AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes cfgKey ++ pubkeyToBytes ratePropKey) pid
    rateMark2 := ⟨255, by unfold CanonicalBump; decide +kernel⟩

/-- `ApplyRate` of the rate proposal, and then once more. -/
theorem applied (g : Chain) (slot : g.slot = 110) (rent : g.rent = {}) (adopted : Adopted g)
    (proposal : g.acctOrEmpty ratePropKey = rate 1 600)
    (mark : g.acctOrEmpty rateMark2 = backed.acctOrEmpty rateMark2)
    (money : 90000000 ≤ (g.acctOrEmpty user).lamports.toNat)
    (payer : g.acctOrEmpty user = { userAcct with lamports := (g.acctOrEmpty user).lamports })
    (system : g.acctOrEmpty systemProgId = backed.acctOrEmpty systemProgId)
    (target : (g.acctOrEmpty targetKey).data.size ≤ 1000) :
    ∃ r again : ApplyRate, r.c = g ∧ r.ok ∧ JoinedRun I G r ∧ r.cfg.key = cfgKey ∧
      r.cfg.before.govProgram = abiGovPid ∧ r.prop.before.proposalId = 1 ∧
      HistoryPath (JoinedStep I G) g [.ours r.metas r.sg r.ix r.calls] again.c ∧ again.cfg.key = cfgKey ∧
      again.prop.before.proposalId = 1 ∧ again.pid = pid ∧ ¬ again.ok := by
  have sizes : Sizes g ratePropKey rateMark2 := by
    refine ⟨by rw [adopted.record.2.2.1]; decide, by rw [proposal]; decide +kernel, by rw [mark]; decide +kernel,
      by rw [payer]; exact Nat.zero_le _, by rw [system]; decide +kernel, target⟩
  let r := rateCall g ratePropKey rateMark2 (rateFits sizes)
  have propOld : r.prop.old = rate 1 600 := proposal
  have markOld : r.applied.old = backed.acctOrEmpty rateMark2 := mark
  have userOld : r.payer.old = { userAcct with lamports := (g.acctOrEmpty user).lamports } := payer
  have prop : r.prop.before = GovProposal.readBytes (rate 1 600).data := by
    rw [← propOld]; rfl
  have cfg : r.cfg.before = cfgOf (g.acctOrEmpty cfgKey) := rfl
  have rrent : r.c.rent = {} := rent
  have now : r.c.slot = 110 := slot
  have allowed : r.Allowed := by
    refine ⟨by change [cfgKey, ratePropKey, rateMark2, user, systemProgId].Nodup; decide, rfl,
      by change (bytes [4]).size = 1; decide +kernel, rfl, by rfl, by rfl, by change user ∈ [user]; decide, by rfl,
      adopted.record, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rateMark2At, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [propOld, cfg, adopted.program]; rfl
    · rw [propOld]; decide +kernel
    · rw [propOld]; decide +kernel
    · rw [prop]; decide +kernel
    · rw [prop, cfg, adopted.realm]; decide +kernel
    · rw [prop]; decide +kernel
    · unfold applyDeadline
      rw [prop, cfg, adopted.delay, adopted.len, now]; decide +kernel
    · unfold Unused; rw [markOld]; exact ⟨by decide +kernel, by decide +kernel⟩
    · rw [cfg, adopted.delay]; decide
    · rw [cfg, adopted.len]; decide
    · rw [cfg, adopted.genesis, now]; decide
    · unfold applyDeadline
      rw [prop, cfg, adopted.delay, adopted.len]; decide +kernel
    · unfold epochAt
      rw [cfg, adopted.delay, adopted.len, adopted.genesis, now]; decide
    · rw [prop]; decide +kernel
    · rw [prop]; decide +kernel
    · rw [cfg, adopted.pending, prop]; decide +kernel
  have amount : missing r.c.rent r.applied AppliedProposal.size ≤ 10000000 := cheap rrent _ _ (by decide +kernel)
  have can : CanPay r.payer (missing r.c.rent r.applied AppliedProposal.size) := by
    refine ⟨by change user ∈ [user]; decide, by rfl, fun _ => ⟨?_, ?_⟩⟩
    · unfold Unused; rw [userOld]; exact ⟨rfl, rfl⟩
    · rw [userOld]
      exact Nat.le_trans amount (Nat.le_trans (by decide) money)
  have ok : r.ok := applyRate_works r (by rw [markOld]; decide +kernel) (by rw [userOld]; rfl) (usual rrent) can
    allowed
  obtain ⟨-, new, live, -, -, -, cdata, paid, only⟩ := applyRate_both r ok
  have out : ∀ k, k ∉ [cfgKey, rateMark2, user] → r.committed.acctOrEmpty k = g.acctOrEmpty k := only
  have made : (r.committed.acctOrEmpty rateMark2).data.size = AppliedProposal.size.toNat := new.2.2.1
  have cfg' : r.committed.acctOrEmpty cfgKey = r.cfg.new := stays r ok (alive _ cdata)
  have after : Sizes r.committed ratePropKey rateMark2 := by
    refine marked r sizes ?_ made ?_ (fun k hk => out k ?_) ?_
    · rw [cfg', cdata.2.2]
      exact sizes.cfg
    · have data := congrArg ChainAcct.data paid.2
      exact data
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> decide
    · rw [out _ (by decide)]; exact sizes.target
  have nonzero : (r.committed.acctOrEmpty rateMark2).data.size ≠ 0 := by rw [made]; decide
  have joined : JoinedRun I G r := by
    refine ⟨rfl, .incentives (stepped r rfl ok)
      (seen G r ok (show pid ≠ abiGovPid by decide) (show abiGovPid ≠ systemProgId by decide)
        (show pid ≠ systemProgId by decide) (show pid ≠ splTokenProgId by decide) ?_)⟩
    change ∀ m ∈ rateMetas ratePropKey rateMark2, m.isWritable = true → _
    have userNow : (r.committed.acctOrEmpty user).owner = systemProgId := by
      refine (congrArg ChainAcct.owner paid.2).trans ?_
      change r.payer.old.owner = _
      rw [userOld]
      rfl
    refine List.forall_mem_cons.mpr ⟨fun _ => .inr (.inl ⟨adopted.record.2.1,
        (congrArg ChainAcct.owner cfg').trans ((congrArg ChainAcct.owner cdata.2.1).trans adopted.record.2.1)⟩),
      List.forall_mem_cons.mpr ⟨fun w => Bool.noConfusion w, List.forall_mem_cons.mpr
        ⟨fun _ => .inr (.inr ⟨(congrArg ChainAcct.owner mark).trans (by decide +kernel), .inr new.2.1⟩),
          List.forall_mem_cons.mpr ⟨fun _ => .inr (.inr ⟨(congrArg ChainAcct.owner payer).trans rfl, .inl userNow⟩),
            List.forall_mem_cons.mpr ⟨fun w => Bool.noConfusion w, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩
  obtain ⟨no, -⟩ := markRefused nonzero (rateFits after) (weightFits after)
  have number : r.prop.before.proposalId = 1 := by rw [prop]; decide +kernel
  have same : (rateCall r.committed ratePropKey rateMark2 (rateFits after)).prop.before = r.prop.before :=
    congrArg (fun x : ChainAcct => GovProposal.readBytes x.data) (out ratePropKey (by decide))
  refine ⟨r, rateCall r.committed ratePropKey rateMark2 (rateFits after), rfl, ok, joined, rfl, ?_, number,
    .entry joined.2 (.nil _), rfl, (congrArg _ same).trans number, rfl, no⟩
  rw [cfg]
  exact adopted.program

/-- The premises of `ProposalUsedOnce` are met together, by a new target and by a new rate. One history of both
programs, from a chain where neither owns an account. `AddTarget` (`d₁`) uses proposal 0. After it Governance marks
proposal 1 as passed (`f`). A second `AddTarget` of proposal 0 (`d₂`) is refused. `ApplyRate` (`r₁`) then uses
proposal 1, and a second one (`r₂`) is refused. -/
theorem oneHistory : ∃ (inc gov : Deployment) (d₁ d₂ : AddTarget) (f : Percolator.Governance.Audit.Finalize)
    (r₁ r₂ : ApplyRate) (c₀ : Chain) (before : List TxEntry),
    (∀ k, (c₀.acctOrEmpty k).owner ≠ inc.progId ∧ (c₀.acctOrEmpty k).owner ≠ gov.progId) ∧
    HistoryPath (JoinedStep inc gov) c₀ before d₁.c ∧
    Reached entry inc d₁.c ∧ Percolator.Governance.Audit.OnChain gov d₁.c ∧
    d₁.cfg.before.govProgram = gov.progId ∧ d₁.prop.before.passed = PASSED ∧ JoinedRun inc gov d₁ ∧
    Uses inc gov d₁.cfg.key d₁.prop.before.proposalId d₁.c d₁.committed ∧

    f.c.accts = d₁.committed.accts ∧ f.ok ∧ d₂.c = f.committed ∧
    HistoryPath (JoinedStep inc gov) d₁.committed [.other gov.progId] d₂.c ∧
    d₁.cfg.key = d₂.cfg.key ∧ d₁.prop.before.proposalId = d₂.prop.before.proposalId ∧ d₂.pid = inc.progId ∧
    ¬ d₂.ok ∧

    r₁.c = f.committed ∧ Reached entry inc r₁.c ∧ Percolator.Governance.Audit.OnChain gov r₁.c ∧
    Uses inc gov d₁.cfg.key r₁.prop.before.proposalId r₁.c r₁.committed ∧
    r₁.prop.before.proposalId ≠ d₁.prop.before.proposalId ∧
    HistoryPath (JoinedStep inc gov) r₁.c [.ours r₁.metas r₁.sg r₁.ix r₁.calls] r₂.c ∧
    r₂.cfg.key = r₁.cfg.key ∧ r₂.prop.before.proposalId = r₁.prop.before.proposalId ∧ r₂.pid = inc.progId ∧
    ¬ r₂.ok := by
  obtain ⟨d, tail, path, ok, joined, names, passed, cfgKey_, propKey, propOld, slot, rent, adopted, money, towner,
    tlive, tsize, payer, first, kept⟩ := targets
  have prop : d.committed.acctOrEmpty abiPropKey = myProp 1 600 := (kept _ (by decide)).trans (by decide +kernel)
  obtain ⟨t, t_is⟩ : ∃ t : Chain, t = { d.committed with slot := 110 } := ⟨_, rfl⟩
  have taccts : t.accts = d.committed.accts := by rw [t_is]
  have tslot : t.slot = 110 := by rw [t_is]
  have trent : t.rent = {} := by rw [t_is]; exact rent
  obtain ⟨f, at_, fok, seenDecision, rated, only⟩ := decided d.committed t taccts tslot
    ((kept _ (by decide)).trans (by decide +kernel)) (kept _ (by decide)) (kept _ (by decide))
  have clocked := clockOf f fok
  rw [at_] at clocked
  have later : HistoryPath (JoinedStep I G) d.committed [.other abiGovPid] f.committed :=
    .time (c' := t) (by rw [slot, tslot]; decide) taccts (.entry seenDecision (.nil _))
  have cfg5 : f.committed.acctOrEmpty cfgKey = d.committed.acctOrEmpty cfgKey := only _ (by decide)
  have prop5 : f.committed.acctOrEmpty abiPropKey = myProp 1 600 := (only _ (by decide)).trans prop
  have target5 : f.committed.acctOrEmpty target2 = d.committed.acctOrEmpty target2 := only _ (by decide)
  have fits : AgaveTxBounds f.committed votedMetas [user] (bytes [9]) := by
    refine small (show 6 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · change (f.committed.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [cfg5, adopted.record.2.2.1]; decide
    · change (f.committed.acctOrEmpty abiPropKey).data.size ≤ 1000
      rw [prop5]; decide +kernel
    · change (f.committed.acctOrEmpty user).data.size ≤ 1000
      rw [only _ (by decide), payer]; exact Nat.zero_le _
    · change (f.committed.acctOrEmpty systemProgId).data.size ≤ 1000
      rw [only _ (by decide), kept _ (by decide)]; decide +kernel
    · change (f.committed.acctOrEmpty target2).data.size ≤ 1000
      rw [target5]; exact tsize
    · change (f.committed.acctOrEmpty rewarded2).data.size ≤ 1000
      rw [only _ (by decide), kept _ (by decide)]; decide +kernel
  let d₂ := votedCall f.committed fits
  have refused : ¬ d₂.ok := fun again => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, unused, -⟩ := addTarget_onlyIf d₂ again
    refine absurd (show pid = systemProgId from ?_) (by decide)
    exact towner.symm.trans ((congrArg ChainAcct.owner target5.symm).trans unused.1)
  have sameNumber : d.prop.before.proposalId = d₂.prop.before.proposalId := by
    have same : d₂.prop.before = d.prop.before := by
      have now : d₂.prop.old = d.prop.old := by
        change f.committed.acctOrEmpty abiPropKey = _
        exact prop5.trans propOld.symm
      exact congrArg (fun x : ChainAcct => GovProposal.readBytes x.data) now
    rw [same]
  have zero : d.prop.before.proposalId = 0 := by
    rw [show d.prop.before = GovProposal.readBytes (myProp 1 600).data by rw [← propOld]; rfl]
    decide +kernel
  have user5 : f.committed.acctOrEmpty user = d.committed.acctOrEmpty user := only _ (by decide)
  have adopted5 : Adopted f.committed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [cfg5]
    all_goals first
      | exact adopted.record | exact adopted.program | exact adopted.realm | exact adopted.delay
      | exact adopted.len | exact adopted.genesis | exact adopted.pending
  obtain ⟨r, again, rc, rok, rjoined, rcfg, rnames, rnumber, rpath, acfg, anumber, apid, arefused⟩ :=
    applied f.committed (clocked.1.trans tslot) (clocked.2.trans trent)
      adopted5
      rated ((only _ (by decide)).trans (kept _ (by decide))) (by rw [user5]; exact money) (by rw [user5]; exact payer)
      ((only _ (by decide)).trans (kept _ (by decide))) (by rw [only _ (by decide)]; exact first)
  have upToVote : HistoryPath (JoinedStep I G) (start systemProgId systemProgId) _ voteCall.c :=
    .entry assigned (.entry opened_step (.entry locked_step (.entry proposed_step (.nil _))))
  have rest : HistoryPath (JoinedStep I G) voteCall.c
      (.other abiGovPid :: .other abiGovPid :: .other abiGovPid :: .other abiGovPid :: tail) d.c := by
    have vote : JoinedStep I G voteCall.c (.other abiGovPid) voted := voted_step
    exact .entry vote (.time (c' := ended) (show voted.slot.toNat ≤ (60 : UInt64).toNat by decide +kernel) rfl
      (.entry passed_step (.entry asked_step (.entry backed_step path))))
  have whole := path_append upToVote rest
  obtain ⟨⟨_, incPath⟩, ⟨_, govPath⟩⟩ := joinedSees whole
  have applyAt : HistoryPath (JoinedStep I G) (start systemProgId systemProgId) _ f.committed :=
    path_append whole (.entry joined.2 later)
  obtain ⟨⟨_, incLater⟩, ⟨_, govLater⟩⟩ := joinedSees applyAt
  exact ⟨I, G, d, d₂, f, r, again, start systemProgId systemProgId, _,
    fun k => ⟨unowned _ (.inl rfl) k, unowned _ (.inr rfl) k⟩, whole,
    ⟨rfl, by decide, _, _, starts_new _ (.inl rfl), incPath⟩,
    ⟨⟨rfl, by decide, _, _, starts_new _ (.inr rfl), govPath⟩, show abiGovPid ≠ splTokenProgId by decide⟩,
    names, passed, joined, .target d joined rfl names rfl, at_ ▸ taccts, fok, rfl, later, cfgKey_, sameNumber, rfl,
    refused, rc, rc ▸ ⟨rfl, by decide, _, _, starts_new _ (.inl rfl), incLater⟩,
    rc ▸ ⟨⟨rfl, by decide, _, _, starts_new _ (.inr rfl), govLater⟩, show abiGovPid ≠ splTokenProgId by decide⟩,
    .rate r rjoined (rcfg.trans cfgKey_.symm) rnames rfl,
    by rw [rnumber, zero]; decide, rc ▸ rpath, acfg.trans rcfg.symm, anumber.trans rnumber.symm, apid, arefused⟩

end Percolator.Incentives.ExampleJoined

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.ExampleJoined."
