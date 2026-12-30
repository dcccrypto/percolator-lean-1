import Percolator.Incentives.Proofs.ExampleLong
import Percolator.Incentives.Proofs.PastEpoch

/-!
# Percolator.Incentives.Proofs.ExamplePast

A history on which every premise of `PastEpochAtItsRate` holds, with a vote that raises the rate afterwards. A vote
lowers the rate to 5,000 from epoch 2. In epoch 2 a pool opens. Governance then writes a second proposal, it is applied,
and from epoch 4 the rate is 10,000 again. The pool of epoch 2 is still there.
-/
set_option autoImplicit false

namespace Percolator.Incentives.ExamplePast

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator.Incentives
  Percolator.Incentives.ExampleProof Percolator.Incentives.ExampleLong

abbrev pool1 : Pubkey :=
  ⟨5930994113284575479, 2767538427302104179, 7602724416876260312, 9231159015827338314⟩
abbrev rate2Prop : Pubkey := ⟨20, 0, 0, 0⟩
abbrev rate2Mark : Pubkey :=
  ⟨10814344421103022566, 10395868309403552482, 13175431465191422692, 12633167288061920690⟩

theorem pool1At : AtCanonical (u32ToLeBytes seedPool ++ pubkeyToBytes targetKey ++ u64ToLeBytes 2) pid pool1 :=
  ⟨253, by unfold CanonicalBump; decide +kernel⟩
theorem rate2MarkAt : AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes cfgKey ++ pubkeyToBytes rate2Prop) pid
    rate2Mark := ⟨255, by unfold CanonicalBump; decide +kernel⟩

/-- A passed proposal of the realm, number 10: the rate goes to 10,000. -/
def rate2Acct : ChainAcct :=
  ⟨rate2Prop, gov, 10000000, bytes (u32ToLeBytes PROPOSAL ++ [1, SET_RATE, 0, 0] ++ pubkeyToBytes gov ++
    u64ToLeBytes 10 ++ pubkeyToBytes rewarded ++ pubkeyToBytes receiptProg ++ u64ToLeBytes 10000 ++ u64ToLeBytes 10 ++
    u64ToLeBytes 0 ++ u64ToLeBytes 0), false⟩

/-- The config of the longer histories, with these rate fields. -/
structure Rates (a : ChainAcct) (active pending activate number : UInt64) : Prop where
  is : IsRecord a pid IncentiveConfig.size CONFIG
  init : (cfgOf a).initEpochMint = 1000
  term : (cfgOf a).terminalEpochMint = 1000
  ramp : (cfgOf a).rampStep = 0
  len : (cfgOf a).epochLenSlots = 100
  gen : (cfgOf a).genesisSlot = 10
  delay : (cfgOf a).activationDelayEpochs = 2
  program : (cfgOf a).govProgram = gov
  realm : (cfgOf a).govRealm = gov
  active : (cfgOf a).activeMintBps = active
  pending : (cfgOf a).pendingMintBps = pending
  activate : (cfgOf a).pendingMintActivateEpoch = activate
  number : (cfgOf a).pendingMintPropId = number

/-- An account that is not there yet. -/
def Free (a : ChainAcct) : Prop := a.owner = systemProgId ∧ a.data.size = 0 ∧ a.executable = false

/-- A passed proposal for the rate, in the words of the call that applies it. -/
structure RateProp (a : ChainAcct) (value number : UInt64) : Prop where
  owner : a.owner = gov
  size : a.data.size = GovProposal.size.toNat
  live : a.lamports ≠ 0
  magic : (GovProposal.readBytes a.data).magic = PROPOSAL
  realm : (GovProposal.readBytes a.data).realm = gov
  passed : (GovProposal.readBytes a.data).passed = PASSED
  kind : (GovProposal.readBytes a.data).actionKind = SET_RATE
  value_ : (GovProposal.readBytes a.data).newValue = value
  number_ : (GovProposal.readBytes a.data).proposalId = number
  ends : (GovProposal.readBytes a.data).votingEndSlot = 10

theorem Rates.of {a b : ChainAcct} {active pending activate number : UInt64}
    (is : IsRecord a pid IncentiveConfig.size CONFIG) (same : cfgOf a = cfgOf b)
    (h : Rates b active pending activate number) : Rates a active pending activate number := by
  exact ⟨is, by rw [same]; exact h.init, by rw [same]; exact h.term, by rw [same]; exact h.ramp,
    by rw [same]; exact h.len, by rw [same]; exact h.gen, by rw [same]; exact h.delay,
    by rw [same]; exact h.program, by rw [same]; exact h.realm, by rw [same]; exact h.active,
    by rw [same]; exact h.pending, by rw [same]; exact h.activate, by rw [same]; exact h.number⟩

/-- `ApplyRate` of a proposal, in epoch `e`. -/
theorem vote {c : Chain} {prop mark : Pubkey} {money active pending activate old value number : UInt64} {e : Nat}
    (rent : c.rent = {}) (slot : c.slot.toNat < 410) (start : 10 ≤ c.slot.toNat)
    (epoch : (c.slot.toNat - 10) / 100 = e)
    (cfg : Rates (c.acctOrEmpty cfgKey) active pending activate old) (newer : old ≤ number)
    (full : value.toNat ≤ FULL) (user : c.acctOrEmpty user = { userAcct with lamports := money })
    (rich : 30000000 ≤ money.toNat) (is : RateProp (c.acctOrEmpty prop) value number)
    (unused : Free (c.acctOrEmpty mark)) (sys : (c.acctOrEmpty systemProgId).data.size ≤ 1000)
    (target : (c.acctOrEmpty targetKey).data.size ≤ 1000)
    (canonical : AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes cfgKey ++ pubkeyToBytes prop) pid mark)
    (distinct : [cfgKey, prop, mark, ExampleProof.user, systemProgId].Nodup) :
    ∃ (d : ApplyRate) (after : UInt64), d.c = c ∧ d.pid = pid ∧ d.ok ∧ after.toNat = e + 2 ∧
      Rates (d.committed.acctOrEmpty cfgKey) (inForce active pending activate e) value after number ∧
      (∀ k, k ∉ [cfgKey, mark, ExampleProof.user] → d.committed.acctOrEmpty k = c.acctOrEmpty k) ∧
      ∃ left : UInt64, d.committed.acctOrEmpty ExampleProof.user = { userAcct with lamports := left } ∧
        money.toNat ≤ left.toNat + 10000000 := by
  have sizes : Sizes c prop mark :=
    ⟨by rw [cfg.is.2.2.1]; decide, by rw [is.size]; decide, by rw [unused.2.1]; decide,
      by rw [user]; exact Nat.zero_le _, sys, target⟩
  let d := rateCall c prop mark (rateFits sizes)
  have propOld : d.prop.old = c.acctOrEmpty prop := rfl
  have before : d.prop.before = GovProposal.readBytes (c.acctOrEmpty prop).data := rfl
  have cfgBefore : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have userOld : d.payer.old = { userAcct with lamports := money } := user
  have markOld : d.applied.old = c.acctOrEmpty mark := rfl
  have now : epochAt (cfgOf (c.acctOrEmpty cfgKey)) c.slot = e := by
    unfold epochAt
    rw [cfg.gen, cfg.len]
    exact epoch
  have nodup := distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nodup
  obtain ⟨⟨-, cfgMark, cfgUser, -⟩, ⟨-, propUser, -⟩, ⟨markUser, -⟩, -⟩ := nodup
  have writes : ∀ k ∈ [cfgKey, mark, ExampleProof.user], metaIsWritable (rateMetas prop mark) k = true := by
    intro k listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    simp only [metaIsWritable, rateMetas, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    rcases listed with rfl | rfl | rfl <;> simp
  have allowed : d.Allowed := by
    refine ⟨distinct, rfl, by change (bytes [4]).size = 1; decide +kernel, rfl, writes _ List.mem_cons_self,
      writes mark (by simp), by change ExampleProof.user ∈ [ExampleProof.user]; decide,
      writes ExampleProof.user (by simp), cfg.is, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      canonical, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [propOld, cfgBefore, cfg.program]; exact is.owner
    · rw [propOld]; exact is.size
    · rw [propOld]; exact is.live
    · rw [before]; exact is.magic
    · rw [before, cfgBefore, cfg.realm]; exact is.realm
    · rw [before]; exact is.passed
    · unfold applyDeadline
      rw [before, cfgBefore, is.ends, cfg.delay, cfg.len]
      exact slot
    · unfold Unused; rw [markOld]; exact ⟨unused.1, unused.2.1⟩
    · rw [cfgBefore, cfg.delay]; decide
    · rw [cfgBefore, cfg.len]; decide
    · rw [cfgBefore, cfg.gen]; exact start
    · unfold applyDeadline
      rw [before, cfgBefore, is.ends, cfg.delay, cfg.len]; decide
    · rw [cfgBefore]
      change epochAt (cfgOf (c.acctOrEmpty cfgKey)) c.slot + _ < _
      rw [now, cfg.delay]
      have : e < 4 := by omega
      show e + 2 < 2 ^ 64
      omega
    · rw [before]; exact is.kind
    · rw [before, is.value_]; exact full
    · rw [before, cfgBefore, is.number_, cfg.number]; exact newer
  have amount : missing d.c.rent d.applied AppliedProposal.size ≤ 10000000 := cheap rent _ _ (by decide +kernel)
  have can : CanPay d.payer (missing d.c.rent d.applied AppliedProposal.size) := by
    refine ⟨by change ExampleProof.user ∈ [ExampleProof.user]; decide, writes ExampleProof.user (by simp),
      fun _ => ⟨?_, ?_⟩⟩
    · unfold Unused; rw [userOld]; exact ⟨rfl, rfl⟩
    · rw [userOld]
      exact Nat.le_trans amount (Nat.le_trans (by decide) rich)
  have ok : d.ok :=
    applyRate_works d (by rw [markOld]; exact unused.2.2) (by rw [userOld]; rfl) (usual rent) can allowed
  obtain ⟨activeIs, pendingIs, from_, whole, cdata, paid, only⟩ := applyRate_rate d ok
  have cfgAfter : d.committed.acctOrEmpty cfgKey = d.cfg.new := stays d ok (alive _ cdata)
  have fields : cfgOf d.cfg.new = d.cfg.after := rfl
  have userNow : d.committed.acctOrEmpty ExampleProof.user =
      { userAcct with lamports := (d.committed.acctOrEmpty ExampleProof.user).lamports } := by
    refine paid.2.trans ?_
    rw [userOld]
    rfl
  have sum : (d.committed.acctOrEmpty ExampleProof.user).lamports.toNat +
      missing d.c.rent d.applied AppliedProposal.size = money.toNat := by
    refine paid.1.trans ?_
    rw [userOld]
  have nowD : epochAt d.cfg.before d.c.slot = e := now
  refine ⟨d, d.cfg.after.pendingMintActivateEpoch, rfl, rfl, ok, ?_, ?_, only,
    (d.committed.acctOrEmpty ExampleProof.user).lamports, userNow, by omega⟩
  · rw [from_, nowD, cfgBefore, cfg.delay]; rfl
  · rw [cfgAfter]
    have record : IsRecord d.cfg.new pid IncentiveConfig.size CONFIG :=
      ⟨alive _ cdata, (congrArg ChainAcct.owner cdata.2.1).trans cfg.is.2.1, cdata.2.2.trans cfg.is.2.2.1,
        applyRate_keeps d ok⟩
    refine ⟨record, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [fields]
    · rw [whole]; exact cfg.init
    · rw [whole]; exact cfg.term
    · rw [whole]; exact cfg.ramp
    · rw [whole]; exact cfg.len
    · rw [whole]; exact cfg.gen
    · rw [whole]; exact cfg.delay
    · rw [whole]; exact cfg.program
    · rw [whole]; exact cfg.realm
    · rw [activeIs, nowD, cfgBefore, cfg.active, cfg.pending, cfg.activate]
    · rw [pendingIs, before]; exact is.value_
    · rw [whole]
      change (GovProposal.readBytes (c.acctOrEmpty prop).data).proposalId = _
      exact is.number_

/-- `OpenPool` of the target's pool for epoch 2. -/
def poolOneCall (c : Chain) (fits : AgaveTxBounds c
    [⟨cfgKey, true⟩, ⟨targetKey, true⟩, ⟨pool1, true⟩, ⟨user, true⟩, ⟨systemProgId, false⟩] [user]
    (bytes ([1] ++ u64ToLeBytes 2))) : OpenPool where
  c := c
  pid := pid
  sg := [user]
  ix := bytes ([1] ++ u64ToLeBytes 2)
  metas := [⟨cfgKey, true⟩, ⟨targetKey, true⟩, ⟨pool1, true⟩, ⟨user, true⟩, ⟨systemProgId, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 5
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- A step of the Governance program that writes a new proposal where there was no account. -/
def proposed (c : Chain) : Chain :=
  { c with
    accts := fun k => if k = rate2Prop then some rate2Acct else c.accts k
    keysConsistent := fun k a found => by
      by_cases is : k = rate2Prop
      · rw [ite_eq_left is] at found
        cases found
        exact is.symm
      · rw [ite_eq_right is] at found
        exact c.keysConsistent k a found }

theorem proposed_other (c : Chain) (k : Pubkey) (other : k ≠ rate2Prop) :
    (proposed c).acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty proposed
  simp only [ite_eq_right other]

theorem proposed_prop (c : Chain) : (proposed c).acctOrEmpty rate2Prop = rate2Acct := by
  unfold Chain.acctOrEmpty proposed
  simp only [ite_eq_left]

theorem proposed_step (c : Chain) (none_ : c.accts rate2Prop = none) :
    EntryStep dep c (.other gov) (proposed c) := by
  refine EntryStep.other (by decide) ⟨Nat.le_refl _, fun k a found _ => ?_,
    fun target k a' notGov before found owned i _ => ?_, fun is => absurd is (by decide)⟩ rfl
  · have other : k ≠ rate2Prop := fun is => by
      rw [is, none_] at found
      cases found
    exact ⟨a.lamports, Nat.le_refl _, (ite_eq_right other).trans found⟩
  · by_cases is : k = rate2Prop
    · change (if k = rate2Prop then some rate2Acct else c.accts k) = some a' at found
      rw [ite_eq_left is] at found
      cases found
      exact absurd owned.symm notGov
    · change (if k = rate2Prop then some rate2Acct else c.accts k) = some a' at found
      rw [ite_eq_right is] at found
      rcases before with empty | ⟨a, was, other⟩
      · rw [empty] at found; cases found
      · cases Option.some.inj (was.symm.trans found)
        exact absurd owned other

/-- Removing the empty accounts leaves the others. -/
theorem reap_live (c : Chain) (k : Pubkey) (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
  cases had : c.accts k with
  | none => exact absurd (by simp [Chain.acctOrEmpty, had]) live
  | some x =>
    have old : c.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, had]
    have still := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ live⟩
    rw [old]
    simp only [Chain.acctOrEmpty, still]

theorem reap_gone (c : Chain) (k : Pubkey) (empty : (c.acctOrEmpty k).lamports = 0) :
    (reapZeroLamportAccounts c).accts k = none := by
  cases now : (reapZeroLamportAccounts c).accts k with
  | none => rfl
  | some x =>
    obtain ⟨was, live⟩ := reapZeroLamportAccounts_accts_some.mp now
    refine absurd ?_ live
    have old : c.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, was]
    rw [← old]
    exact empty

theorem reap_free (c : Chain) (k : Pubkey) (free : Free (c.acctOrEmpty k)) :
    Free ((reapZeroLamportAccounts c).acctOrEmpty k) := by
  by_cases live : (c.acctOrEmpty k).lamports = 0
  · unfold Chain.acctOrEmpty
    rw [reap_gone c k live]
    exact ⟨(by decide : Pubkey.zero = systemProgId), rfl, rfl⟩
  · rw [reap_live c k live]
    exact free

/-- Every premise of `PastEpochAtItsRate` holds, the pool of epoch 2 was opened at the rate 5,000, and at the end the
rate in force is 10,000. -/
theorem pastEpoch : ∃ (c c' : Chain) (history : List TxEntry), Reached entry dep c ∧
    HistoryPath (EntryStep dep) c history c' ∧
    IsRecord (c.acctOrEmpty cfgKey) pid IncentiveConfig.size CONFIG ∧
    epochAt (configAt c cfgKey) c.slot = 2 ∧
    (∀ k ∈ [pool1], PoolIn c' pid k ∧ (poolAt c' k).cfg = cfgKey ∧ (poolAt c' k).epoch = 2) ∧
    epochAt (configAt c' cfgKey) c'.slot = 4 ∧
    inForce (configAt c cfgKey).activeMintBps (configAt c cfgKey).pendingMintBps
      (configAt c cfgKey).pendingMintActivateEpoch 2 = 5000 ∧
    inForce (configAt c' cfgKey).activeMintBps (configAt c' cfgKey).pendingMintBps
      (configAt c' cfgKey).pendingMintActivateEpoch 4 = 10000 := by
  obtain ⟨c0, h, reach⟩ := started
  obtain ⟨money, isUser, rich⟩ := h.world.money
  have cfg0 : Rates (c0.acctOrEmpty cfgKey) (cfgOf (c0.acctOrEmpty cfgKey)).activeMintBps
      (cfgOf (c0.acctOrEmpty cfgKey)).pendingMintBps (cfgOf (c0.acctOrEmpty cfgKey)).pendingMintActivateEpoch 0 :=
    ⟨h.cfg.is, h.cfg.init, h.cfg.term, h.cfg.ramp, h.cfg.len, h.cfg.gen, h.voting.delay, h.voting.program,
      h.voting.realm, rfl, rfl, rfl, h.voting.nothing⟩
  have free0 : ∀ k, k ∉ [cfgKey, targetKey, chkKey, poolKey, user] → Free ((chain pid).acctOrEmpty k) →
      Free (c0.acctOrEmpty k) := fun k out free => by rw [h.atStart k out]; exact free
  have prop0 : RateProp (c0.acctOrEmpty rateProp) 5000 7 := by
    rw [h.atStart rateProp (by decide)]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨d1, after1, at1, ours1, ok1, is1, cfg1, out1, left1, user1, rich1⟩ :=
    vote (c := c0) (prop := rateProp) (mark := ExampleLong.rateMark) (e := 0) h.world.rent (by rw [h.slot]; decide)
      (by rw [h.slot]; decide) (by rw [h.slot]; decide) cfg0 (number := 7) (by decide) (by decide) isUser
      (Nat.le_trans (by decide) rich) prop0
      (free0 ExampleLong.rateMark (by decide) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)
      (by rw [h.atStart _ (by decide)]; decide +kernel) (by rw [h.target.is.2.2.1]; decide) ExampleLong.rateMarkAt
      (by decide)
  have two : after1 = 2 := UInt64.toNat.inj is1
  subst two
  -- epoch 2: the pool opens at the rate 5,000
  let b : Chain := { d1.committed with slot := 210 }
  have slot1 : d1.committed.slot.toNat ≤ (210 : UInt64).toNat := by
    rw [(clock d1 ok1).1, at1, h.slot]; decide
  have rent1 : b.rent = {} := by
    change d1.committed.rent = {}
    rw [(clock d1 ok1).2, at1]
    exact h.world.rent
  have target1 : b.acctOrEmpty targetKey = c0.acctOrEmpty targetKey := by
    change d1.committed.acctOrEmpty targetKey = _
    exact out1 _ (by decide)
  have pool0 : b.acctOrEmpty pool1 = (chain pid).acctOrEmpty pool1 := by
    change d1.committed.acctOrEmpty pool1 = _
    rw [out1 _ (by decide), h.atStart _ (by decide)]
  have sys1 : (b.acctOrEmpty systemProgId).data.size ≤ 1000 := by
    change (d1.committed.acctOrEmpty systemProgId).data.size ≤ 1000
    rw [out1 _ (by decide), h.atStart _ (by decide)]; decide +kernel
  have userB : b.acctOrEmpty user = { userAcct with lamports := left1 } := user1
  have cfgB : b.acctOrEmpty cfgKey = d1.committed.acctOrEmpty cfgKey := rfl
  have fits : AgaveTxBounds b
      [⟨cfgKey, true⟩, ⟨targetKey, true⟩, ⟨pool1, true⟩, ⟨user, true⟩, ⟨systemProgId, false⟩] [user]
      (bytes ([1] ++ u64ToLeBytes 2)) := by
    refine small (show 5 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · change (b.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [cfgB, cfg1.is.2.2.1]; decide
    · change (b.acctOrEmpty targetKey).data.size ≤ 1000
      rw [target1, h.target.is.2.2.1]; decide
    · change (b.acctOrEmpty pool1).data.size ≤ 1000
      rw [pool0]; decide +kernel
    · change (b.acctOrEmpty ExampleProof.user).data.size ≤ 1000
      rw [userB]; exact Nat.zero_le _
    · exact sys1
  let o := poolOneCall b fits
  have oldPool : o.pool.old = (chain pid).acctOrEmpty pool1 := pool0
  have oldUser : o.payer.old = { userAcct with lamports := left1 } := userB
  have cfgBefore : o.cfg.before = cfgOf (d1.committed.acctOrEmpty cfgKey) := rfl
  have targetBefore : o.target.before = targetOf (c0.acctOrEmpty targetKey) := by
    change targetOf (b.acctOrEmpty targetKey) = _
    rw [target1]
  have now1 : o.c.slot = 210 := rfl
  have epoch : o.epoch = 2 := by
    change (byteArrayReadU64 (bytes ([1] ++ u64ToLeBytes 2)) 1).toNat = 2; decide +kernel
  have at1' : epochAt (cfgOf (d1.committed.acctOrEmpty cfgKey)) 210 = 2 := by
    unfold epochAt; rw [cfg1.gen, cfg1.len]; decide
  have weight : o.weight = 10000 := by
    unfold OpenPool.weight
    simp only [targetBefore, epoch, inForce, h.voting.still, h.voting.active]
    rw [ite_eq_right (fun on => on.1 rfl)]
    rfl
  have rate : o.rate = 5000 := by
    unfold OpenPool.rate
    simp only [cfgBefore, epoch, cfg1.active, cfg1.pending, cfg1.activate]
    unfold inForce
    rw [ite_eq_left (by decide)]
    rfl
  have allowed : o.Allowed := by
    refine ⟨by change [cfgKey, targetKey, pool1, user, systemProgId].Nodup; decide, rfl,
      by change (bytes ([1] ++ u64ToLeBytes 2)).size = 9; decide +kernel, rfl, by rfl,
      by change user ∈ [user]; decide, by rfl, by rfl, by rfl, cfg1.is, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun due => absurd (show o.target.before.pendingActivateEpoch = 0 by rw [targetBefore]; exact h.voting.still)
        due.1⟩
    · change IsRecord (b.acctOrEmpty targetKey) pid IncentiveTarget.size TARGET
      rw [target1]; exact h.target.is
    · rw [targetBefore]; exact h.target.cfg
    · have number : byteArrayReadU64 o.ix 1 = 2 := by
        change byteArrayReadU64 (bytes ([1] ++ u64ToLeBytes 2)) 1 = 2; decide +kernel
      rw [number]
      exact pool1At
    · unfold Unused
      rw [oldPool]
      exact ⟨by decide +kernel, by decide +kernel⟩
    · rw [cfgBefore, cfg1.len]; decide
    · rw [cfgBefore, cfg1.gen, now1]; decide
    · rw [epoch, cfgBefore, now1, at1']
    · rw [cfgBefore, cfg1.init, cfg1.term]; decide
    · rw [rate]; decide
    · exact .inl (by rw [weight]; decide)
    · rw [weight]; decide
  have amount : missing o.c.rent o.pool EpochPool.size ≤ 10000000 := cheap rent1 _ _ (by decide +kernel)
  have rich1' : 80000000 ≤ left1.toNat := by omega
  have can : CanPay o.payer (missing o.c.rent o.pool EpochPool.size) := by
    refine ⟨by change user ∈ [user]; decide, by rfl, fun _ => ⟨?_, ?_⟩⟩
    · unfold Unused; rw [oldUser]; exact ⟨rfl, rfl⟩
    · rw [oldUser]
      exact Nat.le_trans amount (Nat.le_trans (by decide) rich1')
  have ok2 : o.ok := openPool_works _ (by rw [oldPool]; decide +kernel) (by rw [oldUser]; rfl) (usual rent1) can
    allowed
  obtain ⟨new, live, tag, pcfg, -, pepoch, -, -, -, paid, only⟩ := openPool_effect _ ok2
  have pool : o.committed.acctOrEmpty pool1 = o.pool.new := stays o ok2 live
  have out2 : ∀ k, k ∉ [pool1, user, cfgKey, targetKey] → o.committed.acctOrEmpty k = b.acctOrEmpty k := only
  obtain ⟨cfgRec2, cfgKept, targetRec2, -⟩ := poolKeeps o ok2 fun due =>
    due.1 (show o.target.before.pendingActivateEpoch = 0 by rw [targetBefore]; exact h.voting.still)
  have slot2 : o.committed.slot = 210 := (clock o ok2).1
  change IsRecord (o.committed.acctOrEmpty cfgKey) pid IncentiveConfig.size CONFIG at cfgRec2
  change IsRecord (o.committed.acctOrEmpty targetKey) pid IncentiveTarget.size TARGET at targetRec2
  have cfg2 : cfgOf (o.committed.acctOrEmpty cfgKey) = cfgOf (d1.committed.acctOrEmpty cfgKey) := cfgKept
  have left2 : ∃ l : UInt64, o.committed.acctOrEmpty user = { userAcct with lamports := l } ∧
      70000000 ≤ l.toNat := by
    have sum : (o.committed.acctOrEmpty user).lamports.toNat + missing o.c.rent o.pool EpochPool.size =
        left1.toNat := by
      refine paid.1.trans ?_
      rw [oldUser]
    refine ⟨(o.committed.acctOrEmpty user).lamports, ?_, by omega⟩
    refine paid.2.trans ?_
    rw [oldUser]
    rfl
  have poolSize : o.pool.new.data.size = EpochPool.size.toNat := by
    rw [← show o.pool.committed = o.pool.new from pool]; exact new.2.2.1
  have poolOwner : o.pool.new.owner = pid := by
    rw [← show o.pool.committed = o.pool.new from pool]; exact new.2.1
  have there : PoolIn o.committed pid pool1 ∧ (poolAt o.committed pool1).cfg = cfgKey ∧
      (poolAt o.committed pool1).epoch = 2 := by
    unfold PoolIn poolAt
    rw [pool]
    exact ⟨⟨live, poolOwner, poolSize, tag⟩, pcfg,
      pepoch.trans (show byteArrayReadU64 (bytes ([1] ++ u64ToLeBytes 2)) 1 = 2 by decide +kernel)⟩
  -- the empty accounts go, Governance writes a second proposal, and it is applied
  let r := reapZeroLamportAccounts o.committed
  obtain ⟨l2, user2_, rich2⟩ := left2
  have userLive : (o.committed.acctOrEmpty user).lamports ≠ 0 := by
    rw [user2_]
    intro zero
    change l2 = 0 at zero
    rw [zero] at rich2
    exact absurd rich2 (by decide)
  have cfgLive : (o.committed.acctOrEmpty cfgKey).lamports ≠ 0 := cfgRec2.1
  have gone : r.accts rate2Prop = none := by
    refine reap_gone _ _ ?_
    rw [out2 _ (by decide)]
    change (d1.committed.acctOrEmpty rate2Prop).lamports = 0
    rw [out1 _ (by decide), h.atStart _ (by decide)]; decide +kernel
  let g := proposed r
  have same : ∀ k, k ≠ rate2Prop → (o.committed.acctOrEmpty k).lamports ≠ 0 →
      g.acctOrEmpty k = o.committed.acctOrEmpty k := fun k other alive_ =>
    (proposed_other r k other).trans (reap_live _ k alive_)
  have cfgG : g.acctOrEmpty cfgKey = o.committed.acctOrEmpty cfgKey := same _ (by decide) cfgLive
  have userG : g.acctOrEmpty user = { userAcct with lamports := l2 } := (same _ (by decide) userLive).trans user2_
  have markG : Free (g.acctOrEmpty rate2Mark) := by
    rw [proposed_other r _ (by decide)]
    refine reap_free _ _ ?_
    rw [out2 _ (by decide)]
    change Free (d1.committed.acctOrEmpty rate2Mark)
    rw [out1 _ (by decide)]
    exact free0 rate2Mark (by decide) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have propG : RateProp (g.acctOrEmpty rate2Prop) 10000 10 := by
    rw [proposed_prop]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have sysG : (g.acctOrEmpty systemProgId).data.size ≤ 1000 := by
    rw [proposed_other r _ (by decide)]
    by_cases zero : (o.committed.acctOrEmpty systemProgId).lamports = 0
    · unfold Chain.acctOrEmpty
      rw [reap_gone _ _ zero]
      exact Nat.zero_le _
    · rw [reap_live _ _ zero, out2 _ (by decide)]
      exact sys1
  have targetG : (g.acctOrEmpty targetKey).data.size ≤ 1000 := by
    rw [same _ (by decide) targetRec2.1, targetRec2.2.2.1]; decide
  have slotG : g.slot = 210 := slot2
  have rentG : g.rent = {} := by
    change o.committed.rent = {}
    rw [(clock o ok2).2]
    exact rent1
  obtain ⟨d3, after3, at3, ours3, ok3, is3, cfg3, out3, -⟩ :=
    vote (c := g) (prop := rate2Prop) (mark := rate2Mark) (e := 2) rentG (by rw [slotG]; decide)
      (by rw [slotG]; decide) (by rw [slotG]; decide) (show Rates (g.acctOrEmpty cfgKey) _ _ _ _ by
        rw [cfgG]; exact Rates.of cfgRec2 cfg2 cfg1) (number := 10) (by decide) (by decide) userG
      (Nat.le_trans (by decide) rich2) propG markG sysG targetG rate2MarkAt (by decide)
  have four : after3 = 4 := UInt64.toNat.inj is3
  subst four
  -- epoch 4
  let z : Chain := { d3.committed with slot := 410 }
  have slot3 : d3.committed.slot = 210 := (clock d3 ok3).1.trans (by rw [at3]; exact slotG)
  have poolZ : z.acctOrEmpty pool1 = o.committed.acctOrEmpty pool1 := by
    change d3.committed.acctOrEmpty pool1 = _
    rw [out3 _ (by decide)]
    refine same _ (by decide) ?_
    rw [pool]
    exact live
  have path : HistoryPath (EntryStep dep) o.committed
      [.other gov, .ours d3.metas d3.sg d3.ix d3.calls] z := by
    refine .reap (.entry (proposed_step r gone) ?_)
    have step := stepped d3 ours3 ok3
    rw [at3] at step
    refine .entry step (.time (c' := z) ?_ rfl (.nil _))
    rw [slot3]
    change (210 : UInt64).toNat ≤ (410 : UInt64).toNat
    decide
  have reached : Reached entry dep o.committed :=
    reach (.entry (stepped d1 ours1 ok1 |> (at1 ▸ ·)) (ExampleProof.later d1.committed 210 slot1
      (.entry (stepped o rfl ok2) (.nil _))))
  have cfgZ : z.acctOrEmpty cfgKey = d3.committed.acctOrEmpty cfgKey := rfl
  have atC : configAt o.committed cfgKey = cfgOf (d1.committed.acctOrEmpty cfgKey) := by
    exact cfg2
  have atZ : configAt z cfgKey = cfgOf (d3.committed.acctOrEmpty cfgKey) := rfl
  refine ⟨o.committed, z, _, reached, path, cfgRec2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [atC, slot2]; exact at1'
  · intro k listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    unfold PoolIn poolAt at there ⊢
    rw [poolZ]
    exact there
  · rw [atZ]
    unfold epochAt
    rw [cfg3.gen, cfg3.len]
    change ((410 : UInt64).toNat - (10 : UInt64).toNat) / (100 : UInt64).toNat = 4
    decide
  · rw [atC, cfg1.active, cfg1.pending, cfg1.activate]
    unfold inForce
    rw [ite_eq_left (by decide)]
  · rw [atZ, cfg3.active, cfg3.pending, cfg3.activate]
    unfold inForce
    rw [ite_eq_left (by decide)]

/-- The sentence applies to this history: at most 500 of epoch 2 may be minted, though the rate is 10,000 by now. -/
example : True := by
  obtain ⟨c, c', history, reached, path, record, now, pools, -⟩ := pastEpoch
  have := Percolator.Incentives.pastEpochAtItsRate dep c c' history cfgKey 2 [pool1] reached path record
    now.symm (List.nodup_cons.2 ⟨by decide, List.nodup_nil⟩) pools
  trivial

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.ExamplePast."

end Percolator.Incentives.ExamplePast
