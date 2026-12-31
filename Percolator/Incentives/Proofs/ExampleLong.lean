import Percolator.Incentives.Proofs.TargetOnce
import Percolator.Incentives.Proofs.Example
import Percolator.Incentives.Proofs.AddTargetWorks
import Percolator.Incentives.Proofs.ApplyRateWorks
import Percolator.Incentives.Proofs.ApplyWeightWorks
import Percolator.Incentives.Proofs.VetoAddEffect
import Percolator.Incentives.Proofs.Claim
import Percolator.Incentives.Proofs.SubmitWorks
import Percolator.Incentives.Proofs.OpenCheckpointWorks
import Percolator.Incentives.Audit.History

/-!
# Percolator.Incentives.Proofs.ExampleLong

Longer histories of one distributor, for what the sentences over histories ask for. Each begins like `Example`'s.

* A proposal is applied and then tried again, as the same kind and as the other: `noApplyTwice` (a lemma of
  `Applied`), up to the second call, which is refused.
* A target is added, its proposal is vetoed, `VetoAdd` closes it, and the same proposal cannot add it again:
  the premises of `oneTarget_of_keeps`, with its premise about the governance program.
* Two submissions of one receipt (`NoSlotTwice`), and two claims from one pool by two people (`SameShares`).
* After a claim: the same claim again (`NoClaimTwice`) and a submission (`NoSubmitAfterClaim`) are refused.
-/
set_option autoImplicit false

namespace Percolator.Incentives.ExampleLong
open LeanSVM LeanSVM.Verify Percolator.Incentives Percolator.Incentives.ExampleProof

/-- `d₁` succeeded on a history of the program, and `d₂`, which comes later, is refused. -/
def Refused {op₁ op₂ : UInt8} {n₁ n₂ : Nat} (d₁ : Attempt entry op₁ n₁) (d₂ : Attempt entry op₂ n₂) : Prop :=
  Reached entry dep d₁.c ∧ Stepped dep d₁ ∧ (∃ between, HistoryPath (EntryStep dep) d₁.committed between d₂.c) ∧
  ¬d₂.ok

theorem keepsExecutable {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) (k : Pubkey) :
    (d.committed.acctOrEmpty k).executable = (d.c.acctOrEmpty k).executable := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed; rw [d.result_of_run run accepted]
  rw [committed]
  cases writes : metaIsWritable d.metas k with
  | true =>
    obtain ⟨j, hj, -, -, held⟩ := DslCreateRecord.commitIx_writable_slot d.c d.metas d.sg post writes
    unfold Chain.acctOrEmpty at held ⊢
    rw [held]
    rfl
  | false =>
    rcases commitIx_accts_cases d.c d.metas d.sg post k with same | ⟨_, _, _, w, _⟩
    · unfold Chain.acctOrEmpty; rw [same]
    · rw [writes] at w; cases w

/-! ### Where the longer histories start: after `AddFirst` -/

structure Start (c : Chain) : Prop where
  slot : c.slot = 10
  world : World c 90000000
  cfg : CfgOk (c.acctOrEmpty cfgKey)
  target : TargetOk (c.acctOrEmpty targetKey)
  voting : Voting (c.acctOrEmpty cfgKey) (c.acctOrEmpty targetKey)
  chk : c.acctOrEmpty chkKey = (chain pid).acctOrEmpty chkKey
  pool : c.acctOrEmpty poolKey = (chain pid).acctOrEmpty poolKey

theorem started : ∃ c : Chain, Start c ∧ ∀ {es : List TxEntry} {c' : Chain},
    HistoryPath (EntryStep dep) c es c' → Reached entry dep c' := by
  obtain ⟨c1, _, _, _, _, e1, s1, w1, built, free⟩ := afterInit
  obtain ⟨c2, _, _, _, _, e2, s2, w2, cf2, t2, chk2, pool2, voting⟩ := afterAdd c1 s1 w1 built (free _ (by decide))
  exact ⟨c2, ⟨s2, w2, cf2, t2, voting, chk2.trans (free _ (by decide)), pool2.trans (free _ (by decide))⟩,
    fun rest => ⟨rfl, by decide, chain systemProgId, _, starts_new, .entry assigned (.entry e1 (.entry e2 rest))⟩⟩

theorem Start.atStart {c : Chain} (h : Start c) (k : Pubkey) (out : k ∉ [cfgKey, targetKey, chkKey, poolKey, user]) :
    c.acctOrEmpty k = (chain pid).acctOrEmpty k := h.world.rest k out

/-! ### `ApplyRate` and `ApplyWeight` -/

abbrev rateMark : Pubkey :=
  ⟨12070607498463918655, 6386797184873633656, 10106820700609737664, 1291629133102807883⟩
abbrev weightMark : Pubkey :=
  ⟨3115836189649289682, 5752153298395011355, 16392728313261219747, 3950719245233838064⟩

theorem rateMarkAt : AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes cfgKey ++ pubkeyToBytes rateProp) pid
    rateMark := ⟨255, by unfold CanonicalBump; decide +kernel⟩
theorem weightMarkAt : AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes cfgKey ++ pubkeyToBytes weightProp) pid
    weightMark := ⟨255, by unfold CanonicalBump; decide +kernel⟩

abbrev rateMetas (prop mark : Pubkey) : List TxAccMeta :=
  [⟨cfgKey, true⟩, ⟨prop, false⟩, ⟨mark, true⟩, ⟨user, true⟩, ⟨systemProgId, false⟩]

abbrev weightMetas (prop mark : Pubkey) : List TxAccMeta :=
  [⟨cfgKey, true⟩, ⟨prop, false⟩, ⟨mark, true⟩, ⟨user, true⟩, ⟨systemProgId, false⟩, ⟨targetKey, true⟩]

def rateCall (c : Chain) (prop mark : Pubkey) (fits : AgaveTxBounds c (rateMetas prop mark) [user] (bytes [4])) :
    ApplyRate where
  c := c
  pid := pid
  sg := [user]
  ix := bytes [4]
  metas := rateMetas prop mark
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 5
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def weightCall (c : Chain) (prop mark : Pubkey)
    (fits : AgaveTxBounds c (weightMetas prop mark) [user] (bytes [12])) : ApplyWeight where
  c := c
  pid := pid
  sg := [user]
  ix := bytes [12]
  metas := weightMetas prop mark
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 6
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-! What the two calls read, said once for any chain: the kernel must never compare two chains by running them. -/

theorem rateReads (c : Chain) (prop mark : Pubkey) (fits : AgaveTxBounds c (rateMetas prop mark) [user] (bytes [4])) :
    (rateCall c prop mark fits).cfg.key = cfgKey ∧ (rateCall c prop mark fits).prop.key = prop ∧
    (rateCall c prop mark fits).prop.before = GovProposal.readBytes (c.acctOrEmpty prop).data :=
  ⟨rfl, rfl, rfl⟩

theorem weightReads (c : Chain) (prop mark : Pubkey)
    (fits : AgaveTxBounds c (weightMetas prop mark) [user] (bytes [12])) :
    (weightCall c prop mark fits).cfg.key = cfgKey ∧ (weightCall c prop mark fits).prop.key = prop ∧
    (weightCall c prop mark fits).prop.before = GovProposal.readBytes (c.acctOrEmpty prop).data :=
  ⟨rfl, rfl, rfl⟩

/-- The sizes of what an application reads, which is all a transaction of them needs to be within bounds. -/
structure Sizes (c : Chain) (prop mark : Pubkey) : Prop where
  cfg : (c.acctOrEmpty cfgKey).data.size ≤ 1000
  prop : (c.acctOrEmpty prop).data.size ≤ 1000
  mark : (c.acctOrEmpty mark).data.size ≤ 1000
  user : (c.acctOrEmpty user).data.size ≤ 1000
  sys : (c.acctOrEmpty systemProgId).data.size ≤ 1000
  target : (c.acctOrEmpty targetKey).data.size ≤ 1000

theorem rateFits {c : Chain} {prop mark : Pubkey} (h : Sizes c prop mark) :
    AgaveTxBounds c (rateMetas prop mark) [user] (bytes [4]) := by
  refine small (show 5 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h.cfg | exact h.prop | exact h.mark | exact h.user | exact h.sys

theorem weightFits {c : Chain} {prop mark : Pubkey} (h : Sizes c prop mark) :
    AgaveTxBounds c (weightMetas prop mark) [user] (bytes [12]) := by
  refine small (show 6 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h.cfg | exact h.prop | exact h.mark | exact h.user | exact h.sys | exact h.target

theorem Start.sizes {c : Chain} (h : Start c) (prop mark : Pubkey)
    (propSmall : ((chain pid).acctOrEmpty prop).data.size ≤ 1000)
    (markSmall : ((chain pid).acctOrEmpty mark).data.size ≤ 1000)
    (propOut : prop ∉ [cfgKey, targetKey, chkKey, poolKey, user])
    (markOut : mark ∉ [cfgKey, targetKey, chkKey, poolKey, user]) : Sizes c prop mark := by
  refine ⟨by rw [h.cfg.is.2.2.1]; decide, by rw [h.atStart _ propOut]; exact propSmall,
    by rw [h.atStart _ markOut]; exact markSmall, by rw [h.world.userData]; decide,
    by rw [h.atStart _ (by decide)]; decide +kernel, by rw [h.target.is.2.2.1]; decide⟩

theorem rateOk {c : Chain} (h : Start c) (fits : AgaveTxBounds c (rateMetas rateProp rateMark) [user] (bytes [4])) :
    (rateCall c rateProp rateMark fits).ok := by
  let d := rateCall c rateProp rateMark fits
  have propOld : d.prop.old = propAcct rateProp 1 SET_RATE rewarded 5000 := h.atStart rateProp (by decide)
  have markOld : d.applied.old = (chain pid).acctOrEmpty rateMark := h.atStart rateMark (by decide)
  have userOld : d.payer.old = c.acctOrEmpty user := rfl
  have prop : d.prop.before = GovProposal.readBytes (propAcct rateProp 1 SET_RATE rewarded 5000).data := by
    rw [← propOld]; rfl
  have cfg : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have rent : d.c.rent = {} := h.world.rent
  have now : d.c.slot = 10 := h.slot
  have allowed : d.Allowed := by
    refine ⟨by change [cfgKey, rateProp, rateMark, user, systemProgId].Nodup; decide, rfl,
      by change (bytes [4]).size = 1; decide +kernel, rfl, by rfl, by rfl, by change user ∈ [user]; decide, by rfl,
      h.cfg.is, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rateMarkAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [propOld, cfg, h.voting.program]; rfl
    · rw [propOld]; decide +kernel
    · rw [propOld]; decide
    · rw [prop]; decide +kernel
    · rw [prop, cfg, h.voting.realm]; decide +kernel
    · rw [prop]; decide +kernel
    · unfold applyDeadline
      rw [prop, cfg, h.voting.delay, h.cfg.len, now]; decide +kernel
    · unfold Unused; rw [markOld]; exact ⟨by decide +kernel, by decide +kernel⟩
    · rw [cfg, h.voting.delay]; decide
    · rw [cfg, h.cfg.len]; decide
    · rw [cfg, h.cfg.gen, now]; decide
    · unfold applyDeadline
      rw [prop, cfg, h.voting.delay, h.cfg.len]; decide +kernel
    · unfold epochAt
      rw [cfg, h.voting.delay, h.cfg.len, h.cfg.gen, now]; decide
    · rw [prop]; decide +kernel
    · rw [prop]; decide +kernel
    · rw [cfg, h.voting.nothing, prop]; decide +kernel
  have amount : missing d.c.rent d.applied AppliedProposal.size ≤ 10000000 := cheap rent _ _ (by decide +kernel)
  exact applyRate_works d (by rw [markOld]; decide +kernel) (by
      obtain ⟨l, is, -⟩ := h.world.money
      rw [userOld, is]; rfl) (usual rent)
    (canPay d.payer h.world userOld (by change user ∈ [user]; decide) (by rfl) amount (by decide)) allowed

theorem weightOk {c : Chain} (h : Start c)
    (fits : AgaveTxBounds c (weightMetas weightProp weightMark) [user] (bytes [12])) :
    (weightCall c weightProp weightMark fits).ok := by
  let d := weightCall c weightProp weightMark fits
  have propOld : d.prop.old = propAcct weightProp 1 SET_WEIGHT targetKey 6000 := h.atStart weightProp (by decide)
  have markOld : d.applied.old = (chain pid).acctOrEmpty weightMark := h.atStart weightMark (by decide)
  have userOld : d.payer.old = c.acctOrEmpty user := rfl
  have prop : d.prop.before = GovProposal.readBytes (propAcct weightProp 1 SET_WEIGHT targetKey 6000).data := by
    rw [← propOld]; rfl
  have cfg : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have target : d.target.before = targetOf (c.acctOrEmpty targetKey) := rfl
  have rent : d.c.rent = {} := h.world.rent
  have now : d.c.slot = 10 := h.slot
  have epoch : epochAt d.cfg.before d.c.slot = 0 := by
    unfold epochAt; rw [cfg, h.cfg.gen, h.cfg.len, now]; decide
  have held : reserved d.target.before.activeWeight d.target.before.pendingWeight
      d.target.before.pendingActivateEpoch = 10000 := by
    unfold reserved; rw [target, h.voting.still, h.voting.active]; simp
  have allowed : d.Allowed := by
    refine ⟨by change [cfgKey, weightProp, weightMark, user, systemProgId, targetKey].Nodup; decide, rfl,
      by change (bytes [12]).size = 1; decide +kernel, rfl, by rfl, by rfl, by change user ∈ [user]; decide, by rfl,
      h.cfg.is, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, weightMarkAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rfl,
      h.target.is, h.target.cfg, ?_, ?_, ?_, ?_⟩
    · rw [propOld, cfg, h.voting.program]; rfl
    · rw [propOld]; decide +kernel
    · rw [propOld]; decide
    · rw [prop]; decide +kernel
    · rw [prop, cfg, h.voting.realm]; decide +kernel
    · rw [prop]; decide +kernel
    · unfold applyDeadline
      rw [prop, cfg, h.voting.delay, h.cfg.len, now]; decide +kernel
    · unfold Unused; rw [markOld]; exact ⟨by decide +kernel, by decide +kernel⟩
    · rw [cfg, h.voting.delay]; decide
    · rw [cfg, h.cfg.len]; decide
    · rw [cfg, h.cfg.gen, now]; decide
    · unfold applyDeadline
      rw [prop, cfg, h.voting.delay, h.cfg.len]; decide +kernel
    · rw [epoch, cfg, h.voting.delay]; decide
    · rw [prop]; decide +kernel
    · rw [prop]; decide +kernel
    · change targetKey = d.prop.before.targetKey
      rw [prop]; decide +kernel
    · rw [held, cfg, h.voting.reserve]; decide
    · rw [held, epoch, cfg, h.voting.reserve, h.voting.delay, target, h.voting.still, h.voting.active, prop]
      rw [show ∀ x, inForce 10000 x 0 0 = 10000 from fun x => by simp [inForce]]
      decide +kernel
    · rw [target, h.voting.none]
      refine ⟨UInt64.zero_le, fun _ => ?_⟩
      rw [h.voting.still]; exact Nat.zero_le _
  have amount : missing d.c.rent d.applied AppliedProposal.size ≤ 10000000 := cheap rent _ _ (by decide +kernel)
  exact applyWeight_works d (by rw [markOld]; decide +kernel) (by
      obtain ⟨l, is, -⟩ := h.world.money
      rw [userOld, is]; rfl) (usual rent)
    (canPay d.payer h.world userOld (by change user ∈ [user]; decide) (by rfl) amount (by decide)) allowed

/-- After a successful call that made the mark, paid by `user`, the sizes are still those of small accounts. -/
theorem marked {op : UInt8} {n : Nat} (d : Attempt entry op n) {c : Chain} {prop mark : Pubkey}
    (before : Sizes c prop mark)
    (cfg : (d.committed.acctOrEmpty cfgKey).data.size ≤ 1000)
    (made : (d.committed.acctOrEmpty mark).data.size = AppliedProposal.size.toNat)
    (paid : (d.committed.acctOrEmpty user).data = (c.acctOrEmpty user).data)
    (out : ∀ k, k ∈ [prop, systemProgId] → d.committed.acctOrEmpty k = c.acctOrEmpty k)
    (target : (d.committed.acctOrEmpty targetKey).data.size ≤ 1000) : Sizes d.committed prop mark := by
  refine ⟨cfg, ?_, by rw [made]; decide, by rw [paid]; exact before.user, ?_, target⟩
  · rw [out _ List.mem_cons_self]; exact before.prop
  · rw [out _ (List.mem_cons_of_mem _ List.mem_cons_self)]; exact before.sys

/-- Once the mark is there, both applications of the proposal are refused. -/
theorem markRefused {c : Chain} {prop mark : Pubkey} (made : (c.acctOrEmpty mark).data.size ≠ 0)
    (fits : AgaveTxBounds c (rateMetas prop mark) [user] (bytes [4]))
    (fits' : AgaveTxBounds c (weightMetas prop mark) [user] (bytes [12])) :
    ¬(rateCall c prop mark fits).ok ∧ ¬(weightCall c prop mark fits').ok := by
  refine ⟨fun ok => ?_, fun ok => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, unused, -⟩ := applyRate_onlyIf _ ok
    exact made unused.2
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, unused, -⟩ := applyWeight_onlyIf _ ok
    exact made unused.2

/-- A rate proposal is applied; then both applications of it are refused. -/
theorem rateOnce : ∃ (d again : ApplyRate) (other : ApplyWeight), d.ok ∧ Refused d again ∧
    Refused d other ∧ again.cfg.key = d.cfg.key ∧ again.prop.key = d.prop.key ∧
    other.cfg.key = d.cfg.key ∧ other.prop.key = d.prop.key ∧
    again.prop.before.votingEndSlot = d.prop.before.votingEndSlot ∧
    other.prop.before.votingEndSlot = d.prop.before.votingEndSlot := by
  obtain ⟨c, h, reach⟩ := started
  have sizes : Sizes c rateProp rateMark :=
    h.sizes _ _ (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  let d := rateCall c rateProp rateMark (rateFits sizes)
  have ok : d.ok := rateOk h _
  obtain ⟨-, new, live, -, -, -, cdata, paid, only⟩ := applyRate_both d ok
  have out : ∀ k, k ∉ [cfgKey, rateMark, user] → d.committed.acctOrEmpty k = c.acctOrEmpty k := only
  have made : (d.committed.acctOrEmpty rateMark).data.size = AppliedProposal.size.toNat := new.2.2.1
  have after : Sizes d.committed rateProp rateMark := by
    refine marked d sizes ?_ made ?_ (fun k hk => out k ?_) ?_
    · rw [show d.committed.acctOrEmpty cfgKey = d.cfg.new from stays d ok (alive _ cdata), cdata.2.2]
      exact sizes.cfg
    · have data := congrArg ChainAcct.data paid.2
      exact data
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> decide
    · rw [out _ (by decide)]; exact sizes.target
  have nonzero : (d.committed.acctOrEmpty rateMark).data.size ≠ 0 := by rw [made]; decide
  obtain ⟨no, no'⟩ := markRefused nonzero (rateFits after) (weightFits after)
  have same : d.committed.acctOrEmpty rateProp = c.acctOrEmpty rateProp := out _ (by decide)
  have refused : ∀ {op₂ : UInt8} {n₂ : Nat} (e : Attempt entry op₂ n₂), e.c = d.committed → ¬e.ok → Refused d e :=
    fun e at_ no => ⟨reach (.nil _), ⟨rfl, stepped d rfl ok⟩, ⟨[], at_ ▸ .nil _⟩, no⟩
  obtain ⟨cfg1, key1, before1⟩ := rateReads c rateProp _ (rateFits sizes)
  obtain ⟨cfg2, key2, before2⟩ := rateReads d.committed rateProp _ (rateFits after)
  obtain ⟨cfg3, key3, before3⟩ := weightReads d.committed rateProp _ (weightFits after)
  rw [same] at before2 before3
  exact ⟨d, _, _, ok, refused (rateCall _ _ _ (rateFits after)) rfl no,
    refused (weightCall _ _ _ (weightFits after)) rfl no', cfg2.trans cfg1.symm, key2.trans key1.symm,
    cfg3.trans cfg1.symm, key3.trans key1.symm,
    congrArg GovProposal.votingEndSlot (before2.trans before1.symm),
    congrArg GovProposal.votingEndSlot (before3.trans before1.symm)⟩

/-- The same for a weight proposal. -/
theorem weightOnce : ∃ (d again : ApplyWeight) (other : ApplyRate), d.ok ∧ Refused d again ∧
    Refused d other ∧ again.cfg.key = d.cfg.key ∧ again.prop.key = d.prop.key ∧
    other.cfg.key = d.cfg.key ∧ other.prop.key = d.prop.key ∧
    again.prop.before.votingEndSlot = d.prop.before.votingEndSlot ∧
    other.prop.before.votingEndSlot = d.prop.before.votingEndSlot := by
  obtain ⟨c, h, reach⟩ := started
  have sizes : Sizes c weightProp weightMark :=
    h.sizes _ _ (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  let d := weightCall c weightProp weightMark (weightFits sizes)
  have ok : d.ok := weightOk h _
  obtain ⟨-, new, live, -, -, -, cdata, -, tdata, paid, only⟩ := applyWeight_both d ok
  have out : ∀ k, k ∉ [cfgKey, weightMark, user, targetKey] → d.committed.acctOrEmpty k = c.acctOrEmpty k := only
  have made : (d.committed.acctOrEmpty weightMark).data.size = AppliedProposal.size.toNat := new.2.2.1
  have after : Sizes d.committed weightProp weightMark := by
    refine marked d sizes ?_ made ?_ (fun k hk => out k ?_) ?_
    · rw [show d.committed.acctOrEmpty cfgKey = d.cfg.new from stays d ok (alive _ cdata), cdata.2.2]
      exact sizes.cfg
    · have data := congrArg ChainAcct.data paid.2
      exact data
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> decide
    · rw [show d.committed.acctOrEmpty targetKey = d.target.new from stays d ok (alive _ tdata), tdata.2.2]
      exact sizes.target
  have nonzero : (d.committed.acctOrEmpty weightMark).data.size ≠ 0 := by rw [made]; decide
  obtain ⟨no, no'⟩ := markRefused nonzero (rateFits after) (weightFits after)
  have same : d.committed.acctOrEmpty weightProp = c.acctOrEmpty weightProp := out _ (by decide)
  have refused : ∀ {op₂ : UInt8} {n₂ : Nat} (e : Attempt entry op₂ n₂), e.c = d.committed → ¬e.ok → Refused d e :=
    fun e at_ no => ⟨reach (.nil _), ⟨rfl, stepped d rfl ok⟩, ⟨[], at_ ▸ .nil _⟩, no⟩
  obtain ⟨cfg1, key1, before1⟩ := weightReads c weightProp _ (weightFits sizes)
  obtain ⟨cfg2, key2, before2⟩ := weightReads d.committed weightProp _ (weightFits after)
  obtain ⟨cfg3, key3, before3⟩ := rateReads d.committed weightProp _ (rateFits after)
  rw [same] at before2 before3
  exact ⟨d, _, _, ok, refused (weightCall _ _ _ (weightFits after)) rfl no',
    refused (rateCall _ _ _ (rateFits after)) rfl no, cfg2.trans cfg1.symm, key2.trans key1.symm,
    cfg3.trans cfg1.symm, key3.trans key1.symm,
    congrArg GovProposal.votingEndSlot (before2.trans before1.symm),
    congrArg GovProposal.votingEndSlot (before3.trans before1.symm)⟩

/-! ### `AddTarget`, `VetoAdd`, `AddTarget` -/

abbrev target2 : Pubkey :=
  ⟨2756503608983434951, 11641678011116467556, 13707314733519373650, 5173669519147801234⟩

theorem target2At : AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes cfgKey ++ pubkeyToBytes rewarded2) pid
    target2 := ⟨255, by unfold CanonicalBump; decide +kernel⟩

abbrev targetMetas : List TxAccMeta :=
  [⟨cfgKey, true⟩, ⟨addProp, false⟩, ⟨user, true⟩, ⟨systemProgId, false⟩, ⟨target2, true⟩, ⟨rewarded2, false⟩]

abbrev vetoMetas : List TxAccMeta := [⟨cfgKey, true⟩, ⟨addProp, false⟩, ⟨target2, true⟩, ⟨user, true⟩]

def targetCall (c : Chain) (fits : AgaveTxBounds c targetMetas [user] (bytes [9])) : AddTarget where
  c := c
  pid := pid
  sg := [user]
  ix := bytes [9]
  metas := targetMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 6
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def vetoCall (c : Chain) (fits : AgaveTxBounds c vetoMetas [] (bytes [11])) : VetoAdd where
  c := c
  pid := pid
  sg := []
  ix := bytes [11]
  metas := vetoMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem targetReads (c : Chain) (fits : AgaveTxBounds c targetMetas [user] (bytes [9])) :
    (targetCall c fits).cfg.key = cfgKey ∧ (targetCall c fits).prop.key = addProp ∧
    (targetCall c fits).target.key = target2 ∧
    (targetCall c fits).prop.before = GovProposal.readBytes (c.acctOrEmpty addProp).data := ⟨rfl, rfl, rfl, rfl⟩

/-- What `AddTarget` of the second target asks of a chain: the config as after `AddFirst`, the proposal, no account at
the target, and a user who can pay. With `passed` 1 the call succeeds, with 2 it is refused. -/
structure Addable (passed : UInt8) (c : Chain) (money : UInt64) : Prop where
  slot : c.slot = 10
  rent : c.rent = {}
  cfg : IsRecord (c.acctOrEmpty cfgKey) pid IncentiveConfig.size CONFIG
  program : (cfgOf (c.acctOrEmpty cfgKey)).govProgram = gov
  realm : (cfgOf (c.acctOrEmpty cfgKey)).govRealm = gov
  delay : (cfgOf (c.acctOrEmpty cfgKey)).activationDelayEpochs = 1
  len : (cfgOf (c.acctOrEmpty cfgKey)).epochLenSlots = 100
  gen : (cfgOf (c.acctOrEmpty cfgKey)).genesisSlot = 10
  count : (cfgOf (c.acctOrEmpty cfgKey)).targetCount = 1
  max : (cfgOf (c.acctOrEmpty cfgKey)).maxTargets = 4
  reserve : (cfgOf (c.acctOrEmpty cfgKey)).weightReserve = 10000
  user : c.acctOrEmpty user = { userAcct with lamports := money }
  enough : 90000000 ≤ money.toNat
  free : (c.acctOrEmpty target2).owner = systemProgId ∧ (c.acctOrEmpty target2).data.size = 0 ∧
    (c.acctOrEmpty target2).lamports = 0 ∧ (c.acctOrEmpty target2).executable = false
  prop : c.acctOrEmpty addProp = propAcct addProp passed ADD_TARGET rewarded2 0
  sys : c.acctOrEmpty systemProgId = (chain pid).acctOrEmpty systemProgId
  rewarded : c.acctOrEmpty rewarded2 = (chain pid).acctOrEmpty rewarded2

theorem Addable.fits {passed : UInt8} {c : Chain} {money : UInt64} (h : Addable passed c money)
    (size : (propAcct addProp passed ADD_TARGET rewarded2 0).data.size ≤ 1000) :
    AgaveTxBounds c targetMetas [ExampleProof.user] (bytes [9]) := by
  refine small (show 6 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · change (c.acctOrEmpty cfgKey).data.size ≤ 1000
    rw [h.cfg.2.2.1]; decide
  · change (c.acctOrEmpty addProp).data.size ≤ 1000
    rw [h.prop]; exact size
  · change (c.acctOrEmpty ExampleProof.user).data.size ≤ 1000
    rw [h.user]; exact Nat.zero_le _
  · change (c.acctOrEmpty systemProgId).data.size ≤ 1000
    rw [h.sys]; decide +kernel
  · change (c.acctOrEmpty target2).data.size ≤ 1000
    rw [h.free.2.1]; decide
  · change (c.acctOrEmpty rewarded2).data.size ≤ 1000
    rw [h.rewarded]; decide +kernel

theorem addOk {c : Chain} {money : UInt64} (h : Addable 1 c money)
    (fits : AgaveTxBounds c targetMetas [user] (bytes [9])) : (targetCall c fits).ok := by
  let d := targetCall c fits
  have propOld : d.prop.old = propAcct addProp 1 ADD_TARGET rewarded2 0 := h.prop
  have prop : d.prop.before = GovProposal.readBytes (propAcct addProp 1 ADD_TARGET rewarded2 0).data := by
    rw [← propOld]; rfl
  have cfg : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have userOld : d.payer.old = { userAcct with lamports := money } := h.user
  have now : d.c.slot = 10 := h.slot
  have allowed : d.Allowed := by
    refine ⟨by change [cfgKey, addProp, user, systemProgId, target2, rewarded2].Nodup; decide, rfl,
      by change (bytes [9]).size = 1; decide +kernel, rfl, by rfl, by change user ∈ [user]; decide, by rfl, by rfl,
      h.cfg, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, target2At, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [propOld, cfg, h.program]; rfl
    · rw [propOld]; decide +kernel
    · rw [propOld]; decide
    · rw [prop]; decide +kernel
    · rw [prop, cfg, h.realm]; decide +kernel
    · rw [prop]; decide +kernel
    · unfold applyDeadline
      rw [prop, cfg, h.delay, h.len, now]; decide +kernel
    · rw [prop]; decide +kernel
    · change rewarded2 = d.prop.before.targetKey
      rw [prop]; decide +kernel
    · exact ⟨h.free.1, h.free.2.1⟩
    · rw [prop]; decide +kernel
    · rw [prop]; decide +kernel
    · rw [cfg, h.count, h.max]; decide
    · rw [cfg, h.max]; decide
    · rw [cfg, h.reserve, prop]; decide +kernel
    · rw [cfg, h.delay]; decide
    · rw [cfg, h.len]; decide
    · rw [cfg, h.gen, now]; decide
    · unfold applyDeadline
      rw [prop, cfg, h.delay, h.len]; decide +kernel
    · unfold epochAt
      rw [cfg, h.delay, h.len, h.gen, now]; decide
  have amount : missing d.c.rent d.target IncentiveTarget.size ≤ 10000000 := cheap h.rent _ _ (by decide +kernel)
  have can : CanPay d.payer (missing d.c.rent d.target IncentiveTarget.size) := by
    refine ⟨by change user ∈ [user]; decide, by rfl, fun _ => ⟨?_, ?_⟩⟩
    · unfold Unused; rw [userOld]; exact ⟨rfl, rfl⟩
    · rw [userOld]
      exact Nat.le_trans amount (Nat.le_trans (by decide) h.enough)
  exact addTarget_works d h.free.2.2.2 (by rw [userOld]; rfl) (usual h.rent) can allowed

/-! What the premise about the governance program needs of the chains of this history. -/

/-- The proposals of the realm, `addProp` with `passed`, and nothing else is the Governance program's. -/
structure Proposals (passed : UInt8) (c : Chain) : Prop where
  rate : c.acctOrEmpty rateProp = propAcct rateProp 1 SET_RATE rewarded 5000
  weight : c.acctOrEmpty weightProp = propAcct weightProp 1 SET_WEIGHT targetKey 6000
  add : c.acctOrEmpty addProp = propAcct addProp passed ADD_TARGET rewarded2 0
  only : ∀ k, (c.acctOrEmpty k).owner = gov → k = rateProp ∨ k = weightProp ∨ k = addProp

theorem unchanged (a : GovProposal) : SameProposal a a := ⟨by cases a; rfl, Nat.le_refl _, .inl rfl⟩

/-- The Governance program keeps its two rules from a chain with `addProp` passed to a later one where it is as it was,
or vetoed. -/
theorem keeps {before after : UInt8} {c c' : Chain} (h : Proposals before c) (h' : Proposals after c')
    (step : (before = 1 ∧ after = 1) ∨ (before = 1 ∧ after = 2) ∨ (before = 2 ∧ after = 2)) :
    GovernanceKeeps gov c c' := by
  have one : ∀ k, IsGovProposal c gov k → k = rateProp ∨ k = weightProp ∨ k = addProp :=
    fun k is => h.only k is.2.1
  have one' : ∀ k, IsGovProposal c' gov k → k = rateProp ∨ k = weightProp ∨ k = addProp :=
    fun k is => h'.only k is.2.1
  have same : ∀ k, k = rateProp ∨ k = weightProp ∨ k = addProp →
      SameProposal (govProposalAt c k) (govProposalAt c' k) := by
    intro k which
    unfold govProposalAt
    rcases which with rfl | rfl | rfl
    · rw [h.rate, h'.rate]
      exact unchanged _
    · rw [h.weight, h'.weight]
      exact unchanged _
    · rw [h.add, h'.add]
      rcases step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact unchanged _
      · exact ⟨by decide +kernel, by decide +kernel,
          .inr (.inr ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)⟩
      · exact unchanged _
  have numbers : ∀ (p : UInt8) (d : Chain), Proposals p d → (p = 1 ∨ p = 2) →
      (govProposalAt d rateProp).proposalId = 7 ∧ (govProposalAt d weightProp).proposalId = 8 ∧
      (govProposalAt d addProp).proposalId = 9 := by
    intro p d hd which
    unfold govProposalAt
    rw [hd.rate, hd.weight, hd.add]
    rcases which with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨rate, weight, add⟩ := numbers before c h (by
    rcases step with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)
  obtain ⟨rate', weight', add'⟩ := numbers after c' h' (by
    rcases step with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide)
  refine ⟨fun k k' is is' _ number => ?_, fun k is _ _ => ?_⟩
  · have equal : k = k' := by
      rcases one k is with rfl | rfl | rfl <;> rcases one' k' is' with rfl | rfl | rfl <;>
        first
        | rfl
        | (simp only [rate, weight, add, rate', weight', add'] at number; exact absurd number (by decide))
    subst equal
    exact ⟨rfl, same k (one k is)⟩
  · have which := one k is
    have kept := same k which
    have live : (c'.acctOrEmpty k).lamports ≠ 0 ∧ (c'.acctOrEmpty k).owner = gov ∧
        (c'.acctOrEmpty k).data.size = GovProposal.size.toNat ∧
        byteArrayReadU32 (c'.acctOrEmpty k).data 0 = PROPOSAL := by
      have p : after = 1 ∨ after = 2 := by
        rcases step with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
      rcases which with rfl | rfl | rfl
      · rw [h'.rate]; decide +kernel
      · rw [h'.weight]; decide +kernel
      · rw [h'.add]
        rcases p with rfl | rfl <;> decide +kernel
    exact ⟨live, kept⟩

/-- A step of the Governance program that marks `addProp` as vetoed. -/
def vetoed (c : Chain) : Chain :=
  { c with
    accts := fun k => if k = addProp then some (propAcct addProp 2 ADD_TARGET rewarded2 0) else c.accts k
    keysConsistent := fun k a found => by
      by_cases is : k = addProp
      · rw [ite_eq_left is] at found
        cases found
        exact is.symm
      · rw [ite_eq_right is] at found
        exact c.keysConsistent k a found }

theorem vetoed_other (c : Chain) (k : Pubkey) (other : k ≠ addProp) : (vetoed c).acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty vetoed
  simp only [ite_eq_right other]

theorem vetoed_prop (c : Chain) : (vetoed c).acctOrEmpty addProp = propAcct addProp 2 ADD_TARGET rewarded2 0 := by
  unfold Chain.acctOrEmpty vetoed
  simp only [ite_eq_left]

theorem vetoed_step (c : Chain) (passed : c.acctOrEmpty addProp = propAcct addProp 1 ADD_TARGET rewarded2 0) :
    EntryStep dep c (.other gov) (vetoed c) := by
  have there : ∀ a, c.accts addProp = some a → a.owner = gov := by
    intro a found
    unfold Chain.acctOrEmpty at passed
    rw [found] at passed
    exact congrArg ChainAcct.owner passed
  refine EntryStep.other (by decide) ⟨Nat.le_refl _, fun k a found notGov => ?_,
    fun target k a' notGov before found owned i _ => ?_, fun is => absurd is (by decide)⟩ rfl
  · have other : k ≠ addProp := fun is => notGov (there a (is ▸ found))
    exact ⟨a.lamports, Nat.le_refl _, (ite_eq_right other).trans found⟩
  · by_cases is : k = addProp
    · change (if k = addProp then some _ else c.accts k) = some a' at found
      rw [ite_eq_left is] at found
      cases found
      exact absurd owned.symm notGov
    · change (if k = addProp then some _ else c.accts k) = some a' at found
      rw [ite_eq_right is] at found
      rcases before with none | ⟨a, was, other⟩
      · rw [none] at found; cases found
      · cases Option.some.inj (was.symm.trans found)
        exact absurd owned other

/-- At the start of the longer histories, only the proposals are the Governance program's. -/
theorem Start.proposals {c : Chain} (h : Start c) : Proposals 1 c := by
  refine ⟨h.atStart rateProp (by decide), h.atStart weightProp (by decide), h.atStart addProp (by decide),
    fun k owned => ?_⟩
  by_cases touched : k ∈ [cfgKey, targetKey, chkKey, poolKey, user]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at touched
    rcases touched with rfl | rfl | rfl | rfl | rfl
    · rw [h.cfg.is.2.1] at owned
      exact absurd owned (by decide)
    · rw [h.target.is.2.1] at owned
      exact absurd owned (by decide)
    · rw [h.chk] at owned
      exact absurd owned (by decide +kernel)
    · rw [h.pool] at owned
      exact absurd owned (by decide +kernel)
    · obtain ⟨l, is, -⟩ := h.world.money
      rw [is] at owned
      exact absurd owned (show systemProgId ≠ gov by decide)
  · rw [h.atStart k touched] at owned
    unfold Chain.acctOrEmpty chain at owned
    rw [WitnessAuto.mkChain_accts] at owned
    cases found : (cfgAcct pid :: others).find? (fun a => a.key == k) with
    | none =>
      rw [found] at owned
      exact absurd owned (show Pubkey.zero ≠ gov by decide)
    | some a =>
      rw [found] at owned
      have member := List.mem_of_find?_eq_some found
      have key : a.key = k := eq_of_beq (List.find?_some (p := fun a : ChainAcct => a.key == k) found)
      simp only [others, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        dsimp only at owned
        first
        | (subst key; first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl))
        | exact absurd owned (by decide)

/-- A step that changes only accounts which are not the Governance program's, before or after. -/
theorem Proposals.same {passed : UInt8} {c c' : Chain} (h : Proposals passed c) (keys : List Pubkey)
    (out : ∀ k, k ∉ keys → c'.acctOrEmpty k = c.acctOrEmpty k)
    (free : ∀ k ∈ keys, (c'.acctOrEmpty k).owner ≠ gov)
    (apart : rateProp ∉ keys ∧ weightProp ∉ keys ∧ addProp ∉ keys) : Proposals passed c' := by
  refine ⟨(out _ apart.1).trans h.rate, (out _ apart.2.1).trans h.weight, (out _ apart.2.2).trans h.add,
    fun k owned => ?_⟩
  by_cases changed : k ∈ keys
  · exact absurd owned (free k changed)
  · rw [out k changed] at owned
    exact h.only k owned

/-- A target is added. The realm vetoes the proposal that added it, anyone sends `VetoAdd` with that same proposal, and
the target is gone. The same proposal cannot add it again, although its address is free. The premise of
`oneTarget_of_keeps` holds in this history. -/
theorem targetOnce : ∃ (d₁ d₂ : AddTarget) (between : List TxEntry), Reached entry dep d₁.c ∧ Stepped dep d₁ ∧
    GovernanceKeeps d₁.cfg.before.govProgram d₁.c d₁.committed ∧
    HistoryPath (GovernedStep dep d₁.cfg.before.govProgram) d₁.committed between d₂.c ∧
    d₁.cfg.key = d₂.cfg.key ∧ d₁.prop.before.proposalId = d₂.prop.before.proposalId ∧
    (∃ e ∈ between, VetoesTarget d₁.target.key e) ∧ Unused d₂.target ∧ ¬d₂.ok := by
  obtain ⟨c, h, reach⟩ := started
  obtain ⟨money, isUser, rich⟩ := h.world.money
  have first : Addable 1 c money := by
    have at_ := h.atStart
    refine ⟨h.slot, h.world.rent, h.cfg.is, h.voting.program, h.voting.realm, h.voting.delay, h.cfg.len, h.cfg.gen,
      h.voting.count, h.voting.max, h.voting.reserve, isUser, rich, ?_, at_ addProp (by decide),
      at_ systemProgId (by decide), at_ rewarded2 (by decide)⟩
    rw [at_ target2 (by decide)]
    decide +kernel
  have short : (propAcct addProp 1 ADD_TARGET rewarded2 0).data.size ≤ 1000 := by decide +kernel
  let d := targetCall c (first.fits short)
  have ok : d.ok := addOk first _
  obtain ⟨new, live, tag, tcfg, tkey, -, -, active, pending, from_, propId, payer, countUp, reserveUp, whole, cdata,
    paid, only⟩ := addTarget_effect d ok
  have out : ∀ k, k ∉ [cfgKey, user, target2] → d.committed.acctOrEmpty k = c.acctOrEmpty k := only
  have cfg1 : d.committed.acctOrEmpty cfgKey = d.cfg.new := stays d ok (alive _ cdata)
  have target1 : d.committed.acctOrEmpty target2 = d.target.new := stays d ok live
  have user1 : d.committed.acctOrEmpty user =
      { userAcct with lamports := (d.committed.acctOrEmpty user).lamports } := by
    refine paid.2.trans ?_
    rw [show d.payer.old = _ from isUser]
    rfl
  have sum : (d.committed.acctOrEmpty user).lamports.toNat + missing d.c.rent d.target IncentiveTarget.size =
      money.toNat := by
    refine paid.1.trans ?_
    rw [show d.payer.old = _ from isUser]
  have held : (d.committed.acctOrEmpty target2).lamports.toNat = missing d.c.rent d.target IncentiveTarget.size := by
    refine new.2.2.2.trans ?_
    rw [show d.target.old.lamports = 0 from first.free.2.2.1]
    exact Nat.zero_add _
  have size1 : d.target.new.data.size = IncentiveTarget.size.toNat := by
    rw [← target1]; exact new.2.2.1
  have owner1 : d.target.new.owner = pid := by rw [← target1]; exact new.2.1
  have cfgSame : cfgOf d.cfg.new = d.cfg.after := rfl
  have before : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have reserve1 : d.cfg.after.weightReserve = 10000 := by
    apply UInt64.toNat.inj
    rw [reserveUp, before, h.voting.reserve]
    change _ + (GovProposal.readBytes (c.acctOrEmpty addProp).data).newValue.toNat = _
    rw [first.prop]; decide +kernel
  have count1 : d.cfg.after.targetCount = 2 := by
    apply UInt64.toNat.inj
    rw [countUp, before, h.voting.count]; decide
  let w := vetoed d.committed
  have held2 : d.committed.acctOrEmpty addProp = propAcct addProp 1 ADD_TARGET rewarded2 0 :=
    (out _ (by decide)).trans first.prop
  have wsame : ∀ k, k ≠ addProp → w.acctOrEmpty k = d.committed.acctOrEmpty k := vetoed_other _
  have wprop : w.acctOrEmpty addProp = propAcct addProp 2 ADD_TARGET rewarded2 0 := vetoed_prop _
  have vfits : AgaveTxBounds w vetoMetas [] (bytes [11]) := by
    refine small (show 4 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · change (w.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [wsame _ (by decide), cfg1, cdata.2.2, show d.cfg.old = c.acctOrEmpty cfgKey from rfl, h.cfg.is.2.2.1]; decide
    · change (w.acctOrEmpty addProp).data.size ≤ 1000
      rw [wprop]; decide +kernel
    · change (w.acctOrEmpty target2).data.size ≤ 1000
      rw [wsame _ (by decide), show (d.committed.acctOrEmpty target2).data.size = _ from new.2.2.1]; decide
    · change (w.acctOrEmpty user).data.size ≤ 1000
      rw [wsame _ (by decide), user1]; exact Nat.zero_le _
  let v := vetoCall w vfits
  have vslot : v.c.slot = 10 := (clock d ok).1.trans h.slot
  have vcfg : v.cfg.before = d.cfg.after := by
    change cfgOf (w.acctOrEmpty cfgKey) = _
    rw [wsame _ (by decide), cfg1]
    rfl
  have vtarget : v.target.before = d.target.after := by
    change targetOf (w.acctOrEmpty target2) = _
    rw [wsame _ (by decide), target1]
    rfl
  have vprop : v.prop.old = propAcct addProp 2 ADD_TARGET rewarded2 0 := wprop
  have vpropRead : v.prop.before = GovProposal.readBytes (propAcct addProp 2 ADD_TARGET rewarded2 0).data := by
    rw [← vprop]; rfl
  have pendingAt : d.target.after.pendingActivateEpoch.toNat = 1 := by
    rw [from_]
    unfold epochAt
    rw [before, h.cfg.gen, h.cfg.len, h.voting.delay, show d.c.slot = 10 from h.slot]
    decide
  have pendingIs : d.target.after.pendingActivateEpoch = 1 := UInt64.toNat.inj pendingAt
  have heldNone : reserved d.target.after.activeWeight d.target.after.pendingWeight
      d.target.after.pendingActivateEpoch = 0 := by
    have value : d.target.after.pendingWeight = 0 := by
      refine pending.trans ?_
      change (GovProposal.readBytes (c.acctOrEmpty addProp).data).newValue = 0
      rw [first.prop]; decide +kernel
    rw [active, value, pendingIs]; decide
  have vallowed : v.Allowed := by
    have cfgFields : d.cfg.after = { cfgOf (c.acctOrEmpty cfgKey) with
        targetCount := d.cfg.after.targetCount, weightReserve := d.cfg.after.weightReserve } := whole
    refine ⟨by change [cfgKey, addProp, target2, user].Nodup; decide, rfl,
      by change (bytes [11]).size = 1; decide +kernel, ⟨by rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨by rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, by rfl, ?_⟩
    · change IsRecord (w.acctOrEmpty cfgKey) pid IncentiveConfig.size CONFIG
      rw [wsame _ (by decide), cfg1]
      exact ⟨alive _ cdata, (congrArg ChainAcct.owner cdata.2.1).trans h.cfg.is.2.1,
        cdata.2.2.trans h.cfg.is.2.2.1, addTarget_keeps d ok⟩
    · rw [vprop, vcfg, cfgFields]
      change gov = (cfgOf (c.acctOrEmpty cfgKey)).govProgram
      rw [h.voting.program]
    · rw [vprop]; decide +kernel
    · rw [vprop]; decide
    · rw [vpropRead]; decide +kernel
    · rw [vpropRead, vcfg, cfgFields]
      change _ = (cfgOf (c.acctOrEmpty cfgKey)).govRealm
      rw [h.voting.realm]; decide +kernel
    · rw [vpropRead]; decide +kernel
    · rw [vpropRead]; decide +kernel
    · rw [vcfg, cfgFields]
      change 0 < (cfgOf (c.acctOrEmpty cfgKey)).epochLenSlots.toNat
      rw [h.cfg.len]; decide
    · rw [vcfg, vslot, cfgFields]
      change (cfgOf (c.acctOrEmpty cfgKey)).genesisSlot.toNat ≤ _
      rw [h.cfg.gen]; decide
    · change IsRecord (w.acctOrEmpty target2) pid IncentiveTarget.size TARGET
      rw [wsame _ (by decide), target1]
      exact ⟨live, owner1, size1, tag⟩
    · rw [vtarget]; exact tcfg
    · unfold epochAt
      rw [vtarget, vcfg, vslot, pendingAt, cfgFields]
      change (_ - (cfgOf (c.acctOrEmpty cfgKey)).genesisSlot.toNat) /
        (cfgOf (c.acctOrEmpty cfgKey)).epochLenSlots.toNat < 1
      rw [h.cfg.gen, h.cfg.len]; decide
    · rw [vtarget, vpropRead]
      refine propId.trans ?_
      change (GovProposal.readBytes (c.acctOrEmpty addProp).data).proposalId = _
      rw [first.prop]; decide +kernel
    · rw [vtarget, heldNone]; exact Nat.zero_le _
    · rw [vtarget, vpropRead]
      refine tkey.trans ?_
      change rewarded2 = _
      decide +kernel
    · rw [vtarget]; exact active
    · rw [vcfg, count1]; decide
    · rw [vtarget]
      exact payer.symm
    · have u : v.payer.old = d.committed.acctOrEmpty user := wsame user (by decide)
      have t : v.target.old = d.committed.acctOrEmpty target2 := wsame target2 (by decide)
      rw [u, t, held, sum]
      exact money.toNat_lt
  have vok : v.ok := vetoAdd_works v vallowed
  obtain ⟨closed, gets, payerSame, countDown, reserveDown, vwhole, vdata, vonly⟩ := vetoAdd_effect v vok
  have vout : ∀ k, k ∉ [cfgKey, target2, user] → v.committed.acctOrEmpty k = w.acctOrEmpty k := vonly
  have cfg2 : v.committed.acctOrEmpty cfgKey = v.cfg.new := stays v vok (alive _ vdata)
  have back : v.payer.new.lamports = money := by
    apply UInt64.toNat.inj
    rw [gets, show v.payer.old = d.committed.acctOrEmpty user from wsame user (by decide),
      show v.target.old = d.committed.acctOrEmpty target2 from wsame target2 (by decide), held, sum]
  have userBack : v.committed.acctOrEmpty user = { userAcct with lamports := money } := by
    have new_ : v.payer.new = { userAcct with lamports := money } := by
      rw [payerSame, back, show v.payer.old = d.committed.acctOrEmpty user from wsame user (by decide), user1]
    have alive_ : v.payer.new.lamports ≠ 0 := by
      rw [back]
      intro zero
      rw [zero] at rich
      exact absurd rich (by decide)
    exact (stays v vok alive_).trans new_
  have second : Addable 2 v.committed money := by
    have vafter : cfgOf v.cfg.new = v.cfg.after := rfl
    have fields : v.cfg.after = { cfgOf (c.acctOrEmpty cfgKey) with
        targetCount := v.cfg.after.targetCount, weightReserve := v.cfg.after.weightReserve } := by
      refine vwhole.trans ?_
      rw [vcfg, show d.cfg.after = _ from whole]
      rfl
    have count2 : v.cfg.after.targetCount = 1 := by
      apply UInt64.toNat.inj
      rw [vcfg, count1] at countDown
      exact Nat.add_right_cancel (countDown.trans (by decide))
    have reserve2 : v.cfg.after.weightReserve = 10000 := by
      apply UInt64.toNat.inj
      rw [vcfg, vtarget, heldNone, reserve1] at reserveDown
      exact reserveDown
    refine ⟨(clock v vok).1.trans vslot, ((clock v vok).2.trans (clock d ok).2).trans h.world.rent, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, userBack, rich, ?_, ?_, ?_, ?_⟩
    · rw [cfg2]
      refine ⟨alive _ vdata, (congrArg ChainAcct.owner vdata.2.1).trans ?_, vdata.2.2.trans ?_, vetoAdd_keeps v vok⟩
      · change (w.acctOrEmpty cfgKey).owner = pid
        rw [wsame _ (by decide), cfg1]
        exact (congrArg ChainAcct.owner cdata.2.1).trans h.cfg.is.2.1
      · change (w.acctOrEmpty cfgKey).data.size = _
        rw [wsame _ (by decide), cfg1]
        exact cdata.2.2.trans h.cfg.is.2.2.1
    all_goals try rw [cfg2, vafter]
    · rw [fields]; exact h.voting.program
    · rw [fields]; exact h.voting.realm
    · rw [fields]; exact h.voting.delay
    · rw [fields]; exact h.cfg.len
    · rw [fields]; exact h.cfg.gen
    · exact count2
    · rw [fields]; exact h.voting.max
    · exact reserve2
    · have plain : (v.committed.acctOrEmpty target2).executable = false := by
        rw [keepsExecutable v vok]
        change (w.acctOrEmpty target2).executable = false
        rw [wsame _ (by decide), keepsExecutable d ok]
        exact first.free.2.2.2
      exact ⟨closed.2.2, closed.2.1, closed.1, plain⟩
    · rw [vout _ (by decide)]; exact wprop
    · rw [vout _ (by decide), wsame _ (by decide), out _ (by decide)]; exact first.sys
    · rw [vout _ (by decide), wsame _ (by decide), out _ (by decide)]; exact first.rewarded
  have long : (propAcct addProp 2 ADD_TARGET rewarded2 0).data.size ≤ 1000 := by decide +kernel
  let d₂ := targetCall v.committed (second.fits long)
  have unused : Unused d₂.target := ⟨second.free.1, second.free.2.1⟩
  have refused : ¬d₂.ok := by
    intro accepted
    obtain ⟨-, -, -, -, -, -, -, -, -, ⟨-, -, -, -, -, passed, -⟩, -⟩ := addTarget_onlyIf d₂ accepted
    change (GovProposal.readBytes (v.committed.acctOrEmpty addProp).data).passed = PASSED at passed
    rw [second.prop] at passed
    exact absurd passed (by decide +kernel)
  have p1 : Proposals 1 c := h.proposals
  have p2 : Proposals 1 d.committed := by
    refine p1.same [cfgKey, user, target2] out (fun k changed => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at changed
    rcases changed with rfl | rfl | rfl
    · rw [cfg1, show d.cfg.new.owner = pid from (congrArg ChainAcct.owner cdata.2.1).trans h.cfg.is.2.1]
      decide
    · rw [user1]
      exact show systemProgId ≠ gov by decide
    · rw [show (d.committed.acctOrEmpty target2).owner = pid from new.2.1]
      decide
  have p3 : Proposals 2 w := by
    refine ⟨(wsame _ (by decide)).trans p2.rate, (wsame _ (by decide)).trans p2.weight, wprop, fun k owned => ?_⟩
    by_cases is : k = addProp
    · exact .inr (.inr is)
    · rw [wsame k is] at owned
      exact p2.only k owned
  have p4 : Proposals 2 v.committed := by
    refine p3.same [cfgKey, target2, user] vout (fun k changed => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at changed
    rcases changed with rfl | rfl | rfl
    · rw [cfg2, show v.cfg.new.owner = pid from
        (congrArg ChainAcct.owner vdata.2.1).trans (by
          change (w.acctOrEmpty cfgKey).owner = pid
          rw [wsame _ (by decide), cfg1]
          exact (congrArg ChainAcct.owner cdata.2.1).trans h.cfg.is.2.1)]
      decide
    · rw [second.free.1]
      decide
    · rw [userBack]
      exact show systemProgId ≠ gov by decide
  have govern : d.cfg.before.govProgram = gov := h.voting.program
  have between : HistoryPath (GovernedStep dep gov) d.committed [.other gov, .ours v.metas v.sg v.ix v.calls] d₂.c :=
    .entry ⟨.inl (vetoed_step _ held2), keeps p2 p3 (.inr (.inl ⟨rfl, rfl⟩))⟩
      (.entry ⟨.inl (stepped v rfl vok), keeps p3 p4 (.inr (.inr ⟨rfl, rfl⟩))⟩ (.nil _))
  obtain ⟨cfgA, -, targetA, propA⟩ := targetReads c (first.fits short)
  obtain ⟨cfgB, -, -, propB⟩ := targetReads v.committed (second.fits long)
  have numbers : d.prop.before.proposalId = d₂.prop.before.proposalId := by
    rw [propA, propB, first.prop, second.prop]
    decide +kernel
  refine ⟨d, d₂, _, reach (.nil _), ⟨rfl, stepped d rfl ok⟩, govern ▸ keeps p1 p2 (.inl ⟨rfl, rfl⟩),
    govern ▸ between, cfgA.trans cfgB.symm, numbers,
    ⟨_, .tail _ (.head _), v.metas, v.sg, v.ix, v.calls, rfl, ?_, ?_⟩, unused, refused⟩
  · change byteArrayRead (bytes [11]) 0 = 11
    decide +kernel
  · rw [targetA]; rfl

/-! ### Two submissions of one receipt, and two claims from one pool -/

abbrev chk2 : Pubkey :=
  ⟨6109881714460948142, 15191915481002865326, 7646164192618473963, 10785987033963755968⟩

theorem chk2At : AtCanonical (u32ToLeBytes seedCheckpoint ++ pubkeyToBytes cfgKey ++ pubkeyToBytes receipt2) pid
    chk2 := ⟨254, by unfold CanonicalBump; decide +kernel⟩

abbrev submitMetasOf (chk receipt owner : Pubkey) : List TxAccMeta :=
  [⟨cfgKey, false⟩, ⟨targetKey, false⟩, ⟨poolKey, true⟩, ⟨chk, true⟩, ⟨receipt, false⟩, ⟨owner, false⟩]

abbrev openMetas : List TxAccMeta :=
  [⟨cfgKey, false⟩, ⟨targetKey, false⟩, ⟨chk2, true⟩, ⟨receipt2, false⟩, ⟨user2, true⟩, ⟨systemProgId, false⟩]

abbrev claimMetasOf (chk owner dest : Pubkey) : List TxAccMeta :=
  [⟨cfgKey, false⟩, ⟨poolKey, true⟩, ⟨chk, true⟩, ⟨owner, false⟩, ⟨mintKey, true⟩, ⟨dest, true⟩,
    ⟨authKey, false⟩, ⟨splTokenProgId, false⟩]

def submitOf (c : Chain) (chk receipt owner : Pubkey)
    (fits : AgaveTxBounds c (submitMetasOf chk receipt owner) [owner] (bytes [2, 0])) : Submit where
  c := c
  pid := pid
  sg := [owner]
  ix := bytes [2, 0]
  metas := submitMetasOf chk receipt owner
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 6
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def openCall (c : Chain) (fits : AgaveTxBounds c openMetas [user2] (bytes [13])) : OpenCheckpoint where
  c := c
  pid := pid
  sg := [user2]
  ix := bytes [13]
  metas := openMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 6
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def claimOf (c : Chain) (chk owner dest : Pubkey)
    (fits : AgaveTxBounds c (claimMetasOf chk owner dest) [owner] (bytes [3])) : Claim where
  c := c
  pid := pid
  sg := [owner]
  ix := bytes [3]
  metas := claimMetasOf chk owner dest
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 8
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- One person's receipt, checkpoint and accounts. -/
structure Person where
  chk : Pubkey
  receipt : Pubkey
  owner : Pubkey
  dest : Pubkey
  paper : ChainAcct
  tokens : ChainAcct

def one : Person := ⟨chkKey, receiptKey, user, destKey, receiptAcct, destAcct⟩
def two : Person := ⟨chk2, receipt2, user2, dest2, receipt2Acct, dest2Acct⟩

/-- The two people of the history. -/
def Known (p : Person) : Prop := p = one ∨ p = two

/-- What a person brings: a vault receipt of 1000 shares of the rewarded vault, none queued. -/
structure Good (p : Person) : Prop where
  program : p.paper.owner = receiptProg
  live : p.paper.lamports ≠ 0
  size : p.paper.data.size = 152
  magic : byteArrayReadU32 p.paper.data 0 = 0x524C5650
  vault : byteArrayReadPubkey p.paper.data 8 = rewarded
  holder : byteArrayReadPubkey p.paper.data 40 = p.owner
  shares : (receiptOf 0 p.paper.data).shares = 1000
  queued : (receiptOf 0 p.paper.data).queued = 0
  start : (receiptOf 0 p.paper.data).start = 0

theorem oneGood : Good one := by
  constructor <;> first | decide +kernel | rfl
theorem twoGood : Good two := by
  constructor <;> first | decide +kernel | rfl

/-- What a person's checkpoint of epoch 0 says. -/
structure ChkAt (a : ChainAcct) (p : Person) (score : Nat) (counted : Nat) : Prop where
  is : IsRecord a pid ReceiptCheckpoint.size CHECKPOINT
  cfg : (chkOf a).cfg = cfgKey
  target : (chkOf a).target = targetKey
  receipt : (chkOf a).receiptKey = p.receipt
  owner : (chkOf a).owner = p.owner
  last : (chkOf a).lastEpoch = 0
  claimed : (chkOf a).hasClaimed = 0
  score : (chkOf a).epochScore.toNat = score
  counted : (chkOf a).lastCountedSlot.toNat = counted

/-- The config, the target and the pool, at `slot`. -/
structure Running (c : Chain) (slot : UInt64) (total : Nat) : Prop where
  slot : c.slot = slot
  rent : c.rent = {}
  cfg : CfgOk (c.acctOrEmpty cfgKey)
  target : TargetOk (c.acctOrEmpty targetKey)
  pool : PoolOk (c.acctOrEmpty poolKey) total

theorem fitsReceipt {p : Person} (good : Good p) {cfg : AttemptAccount IncentiveConfig}
    {target : AttemptAccount IncentiveTarget} (keyCfg : cfg.key = cfgKey) (c : CfgOk cfg.old)
    (t : TargetOk target.old) (before : target.before = targetOf target.old) :
    ReceiptFits cfg target p.paper.owner p.paper.lamports p.paper.data p.owner pid := by
  unfold ReceiptFits
  rw [before, keyCfg]
  refine ⟨c.is, t.is, t.cfg, by rw [t.kind]; decide, good.program.trans t.prog.symm, good.live, ?_, ?_, ?_, ?_⟩
  · rw [t.kind]; exact good.size
  · rw [t.kind]; exact good.magic
  · rw [t.kind, t.key]; exact good.vault
  · rw [t.kind]; exact good.holder.symm

/-- A submission at slot 80 of epoch 0 counts from `lo`, the later of the epoch's start and the slot counted last. -/
theorem submitAt {c : Chain} {total score counted lo add : Nat} {p : Person} (who : Known p) (good : Good p)
    (r : Running c 80 total) (k : ChkAt (c.acctOrEmpty p.chk) p score counted)
    (paper : c.acctOrEmpty p.receipt = p.paper) (small_ : (c.acctOrEmpty p.owner).data.size = 0)
    (from_ : max (max 0 10) counted = lo) (amount : (1000 - 0) * (80 - lo) / 100 = add) (positive : 0 < add)
    (bounded : total + add < 2 ^ 64) (bounded' : score + add < 2 ^ 64) :
    ∃ d : Submit, d.c = c ∧ d.pid = pid ∧ d.ok ∧ d.added = add ∧ d.from = lo ∧ d.to = 80 ∧
      d.cfg.key = cfgKey ∧ d.receipt.key = p.receipt ∧ d.pool.key = poolKey ∧
      Running d.committed 80 (total + add) ∧ ChkAt (d.committed.acctOrEmpty p.chk) p (score + add) 80 ∧
      ∀ a, a ∉ [poolKey, p.chk] → d.committed.acctOrEmpty a = c.acctOrEmpty a := by
  have fits : AgaveTxBounds c (submitMetasOf p.chk p.receipt p.owner) [p.owner] (bytes [2, 0]) := by
    refine small (show 6 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · change (c.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [r.cfg.is.2.2.1]; decide
    · change (c.acctOrEmpty targetKey).data.size ≤ 1000
      rw [r.target.is.2.2.1]; decide
    · change (c.acctOrEmpty poolKey).data.size ≤ 1000
      rw [r.pool.is.2.2.1]; decide
    · change (c.acctOrEmpty p.chk).data.size ≤ 1000
      rw [k.is.2.2.1]; decide
    · change (c.acctOrEmpty p.receipt).data.size ≤ 1000
      rw [paper, good.size]; decide
    · change (c.acctOrEmpty p.owner).data.size ≤ 1000
      rw [small_]; exact Nat.zero_le _
  let d := submitOf c p.chk p.receipt p.owner fits
  have distinct : (submitMetasOf p.chk p.receipt p.owner |>.map (·.key)).Nodup := by
    rcases who with rfl | rfl <;> decide +kernel
  have writes : d.pool.writable ∧ d.chk.writable := by
    rcases who with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have cfgBefore : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have targetBefore : d.target.before = targetOf (c.acctOrEmpty targetKey) := rfl
  have poolBefore : d.pool.before = poolOf (c.acctOrEmpty poolKey) := rfl
  have chkBefore : d.chk.before = chkOf (c.acctOrEmpty p.chk) := rfl
  have oldReceipt : d.receipt.old = p.paper := paper
  have now : d.c.slot = 80 := r.slot
  have start : epochStart (cfgOf (c.acctOrEmpty cfgKey)) 0 = 10 := by
    unfold epochStart; rw [r.cfg.gen, r.cfg.len]; decide
  have stop : epochStart (cfgOf (c.acctOrEmpty cfgKey)) 1 = 110 := by
    unfold epochStart; rw [r.cfg.gen, r.cfg.len]; decide
  have open_ : claimOpen (cfgOf (c.acctOrEmpty cfgKey)) 0 = 160 := by
    unfold claimOpen
    rw [show (0 : Nat) + 1 = 1 from rfl, stop, r.cfg.len]; decide
  have paper_ : d.paper = receiptOf 0 p.paper.data := by
    unfold Submit.paper
    rw [targetBefore, r.target.kind, oldReceipt]
  have fromIs : d.from = lo := by
    unfold Submit.from Submit.seen
    rw [paper_, cfgBefore, poolBefore, chkBefore, r.pool.epoch, show (0 : UInt64).toNat = 0 from rfl, start,
      good.start, k.counted]
    exact from_
  have toIs : d.to = 80 := by
    unfold Submit.to
    rw [cfgBefore, poolBefore, r.pool.epoch, now, show (0 : UInt64).toNat = 0 from rfl,
      show (0 : Nat) + 1 = 1 from rfl, stop]
    decide
  have added : d.added = add := by
    unfold Submit.added
    rw [fromIs, toIs, paper_, cfgBefore, r.cfg.len, good.shares, good.queued]
    exact amount
  have allowed : d.Allowed := by
    refine ⟨distinct, rfl, by change (bytes [2, 0]).size = 2; decide +kernel,
      writes.1, writes.2,
      by change p.owner ∈ [p.owner]; exact List.mem_cons_self,
      ⟨?_, r.pool.is, r.pool.cfg, r.pool.target⟩, ⟨k.is, k.cfg, k.target, k.receipt, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [oldReceipt]
      exact fitsReceipt good rfl r.cfg r.target rfl
    · rw [chkBefore, poolBefore, k.last, r.pool.epoch]; decide
    · intro _
      rw [chkBefore]
      exact ⟨k.claimed, k.owner, by rw [k.score, added]; exact bounded'⟩
    · intro h
      rw [chkBefore, poolBefore, k.last, r.pool.epoch] at h
      exact absurd h (by decide)
    · rw [cfgBefore, r.cfg.len]; decide
    · rw [poolBefore, r.pool.cap]; decide
    · rw [cfgBefore, poolBefore, r.pool.epoch, show (0 : UInt64).toNat = 0 from rfl, open_]; decide
    · rw [cfgBefore, poolBefore, r.pool.epoch, show (0 : UInt64).toNat = 0 from rfl, open_, now]; decide
    · rw [poolBefore, r.pool.total, added]; exact bounded
  have ok : d.ok := submit_works _ allowed
  obtain ⟨totalUp, psame, pdata, ktag, kcfg, ktarget, kreceipt, kowner, klast, kclaimed, kscore, kslot, kdata,
    only⟩ := submit_scores _ ok
  have pool : d.committed.acctOrEmpty poolKey = d.pool.new := stays d ok (alive _ pdata)
  have chk : d.committed.acctOrEmpty p.chk = d.chk.new := stays d ok (alive _ kdata)
  have out : ∀ a, a ∉ [poolKey, p.chk] → d.committed.acctOrEmpty a = c.acctOrEmpty a := only
  have notFresh : ¬d.fresh := by
    unfold Submit.fresh
    rw [chkBefore, poolBefore, k.last, r.pool.epoch]; decide
  have samePool : d.pool.after = { poolOf (c.acctOrEmpty poolKey) with totalScore := d.pool.after.totalScore } := psame
  have others : ∀ a ∈ [cfgKey, targetKey], a ∉ [poolKey, p.chk] := by
    intro a ha hm
    have inChk : a = p.chk := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hm
      rcases hm with rfl | h
      · rcases ha with h | h <;> exact absurd h (by decide)
      · exact h
    subst inChk
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at distinct ha
    rcases ha with h | h
    · exact distinct.1.2.2.1 h.symm
    · exact distinct.2.1.2.1 h.symm
  refine ⟨d, rfl, rfl, ok, added, fromIs, toIs, rfl, rfl, rfl,
    ⟨(clock d ok).1.trans r.slot, (clock d ok).2.trans r.rent, ?_, ?_, ?_⟩, ?_, out⟩
  · rw [out _ (others _ List.mem_cons_self)]; exact r.cfg
  · rw [out _ (others _ (List.mem_cons_of_mem _ List.mem_cons_self))]; exact r.target
  · rw [pool]
    have same : poolOf d.pool.new = d.pool.after := rfl
    refine ⟨⟨alive _ pdata, (congrArg ChainAcct.owner pdata.2.1).trans r.pool.is.2.1,
      pdata.2.2.trans r.pool.is.2.2.1, submit_poolStays _ ok⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [same]
    · rw [samePool]; exact r.pool.cfg
    · rw [samePool]; exact r.pool.target
    · rw [samePool]; exact r.pool.epoch
    · rw [samePool]; exact r.pool.cap
    · rw [totalUp, poolBefore, r.pool.total, added]
    · rw [samePool]; exact r.pool.minted
  · rw [chk]
    have same : chkOf d.chk.new = d.chk.after := rfl
    refine ⟨⟨alive _ kdata, (congrArg ChainAcct.owner kdata.2.1).trans k.is.2.1, kdata.2.2.trans k.is.2.2.1, ktag⟩,
      kcfg, ktarget, kreceipt, kowner, klast.trans r.pool.epoch, kclaimed, ?_, ?_⟩
    all_goals rw [same]
    · rw [kscore, added, ite_eq_right notFresh, chkBefore, k.score]
    · rw [kslot, added, ite_eq_left positive, toIs]

/-- The mint and a token account of it, as the token program leaves them. -/
structure MintAt (a : ChainAcct) (supply : Nat) : Prop where
  owner : a.owner = splTokenProgId
  size : a.data.size = 82
  init : byteArrayRead a.data 45 = 1
  tag : byteArrayReadU32 a.data 0 = 1
  auth : byteArrayReadPubkey a.data 4 = authKey
  supply : a.splSupply.toNat = supply
  plain : a.executable = false
  live : a.lamports ≠ 0

structure Tokens (p : Person) : Prop where
  owner : p.tokens.owner = splTokenProgId
  size : p.tokens.data.size = 165
  init : byteArrayRead p.tokens.data 108 = 1
  mint : byteArrayReadPubkey p.tokens.data 0 = mintKey
  empty : p.tokens.splAmount.toNat = 0
  plain : p.tokens.executable = false
  live : p.tokens.lamports ≠ 0

theorem oneTokens : Tokens one := by
  constructor <;> first | decide +kernel | rfl
theorem twoTokens : Tokens two := by
  constructor <;> first | decide +kernel | rfl

/-- A claim of 700 points of 1400 at slot 200: half of the pool's cap of 1000. -/
theorem claimAt {c : Chain} {minted : UInt64} {counted : Nat} {p : Person} (who : Known p) (tokens : Tokens p)
    (slot : c.slot = 200) (cf : CfgOk (c.acctOrEmpty cfgKey))
    (pool : IsRecord (c.acctOrEmpty poolKey) pid EpochPool.size POOL)
    (pcfg : (poolOf (c.acctOrEmpty poolKey)).cfg = cfgKey)
    (ptarget : (poolOf (c.acctOrEmpty poolKey)).target = targetKey)
    (pepoch : (poolOf (c.acctOrEmpty poolKey)).epoch = 0)
    (pcap : (poolOf (c.acctOrEmpty poolKey)).epochMintCap.toNat = 1000)
    (ptotal : (poolOf (c.acctOrEmpty poolKey)).totalScore.toNat = 1400)
    (pminted : (poolOf (c.acctOrEmpty poolKey)).totalMinted.toNat ≤ 500)
    (k : ChkAt (c.acctOrEmpty p.chk) p 700 counted) (mint : MintAt (c.acctOrEmpty mintKey) minted.toNat)
    (low : minted.toNat ≤ 500) (dest : c.acctOrEmpty p.dest = p.tokens)
    (small_ : (c.acctOrEmpty p.owner).data.size = 0)
    (auth : (c.acctOrEmpty authKey).data.size ≤ 1000) (tok : (c.acctOrEmpty splTokenProgId).data.size ≤ 1000) :
    ∃ d : Claim, d.c = c ∧ d.pid = pid ∧ d.ok ∧ d.cfg.key = cfgKey ∧ d.pool.key = poolKey ∧ d.chk.key = p.chk ∧
      d.mint.key = mintKey ∧ d.dest.key = p.dest ∧ d.auth.key = authKey ∧
      d.pool.before = poolOf (c.acctOrEmpty poolKey) ∧ d.chk.before = chkOf (c.acctOrEmpty p.chk) ∧
      d.payout = 500 ∧ d.mint.old.lamports ≠ 0 ∧ d.dest.old.lamports ≠ 0 := by
  have fits : AgaveTxBounds c (claimMetasOf p.chk p.owner p.dest) [p.owner] (bytes [3]) := by
    refine small (show 8 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (c.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [cf.is.2.2.1]; decide
    · change (c.acctOrEmpty poolKey).data.size ≤ 1000
      rw [pool.2.2.1]; decide
    · change (c.acctOrEmpty p.chk).data.size ≤ 1000
      rw [k.is.2.2.1]; decide
    · change (c.acctOrEmpty p.owner).data.size ≤ 1000
      rw [small_]; exact Nat.zero_le _
    · change (c.acctOrEmpty mintKey).data.size ≤ 1000
      rw [mint.size]; decide
    · change (c.acctOrEmpty p.dest).data.size ≤ 1000
      rw [dest, tokens.size]; decide
    · exact auth
    · exact tok
  let d := claimOf c p.chk p.owner p.dest fits
  have distinct : (claimMetasOf p.chk p.owner p.dest |>.map (·.key)).Nodup := by
    rcases who with rfl | rfl <;> decide +kernel
  have writes : d.pool.writable ∧ d.chk.writable ∧ d.mint.writable ∧ d.dest.writable := by
    rcases who with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have cfgBefore : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have poolBefore : d.pool.before = poolOf (c.acctOrEmpty poolKey) := rfl
  have chkBefore : d.chk.before = chkOf (c.acctOrEmpty p.chk) := rfl
  have oldMint : d.mint.old = c.acctOrEmpty mintKey := rfl
  have oldDest : d.dest.old = p.tokens := dest
  have now : d.c.slot = 200 := slot
  have stop : epochStart (cfgOf (c.acctOrEmpty cfgKey)) 1 = 110 := by
    unfold epochStart; rw [cf.gen, cf.len]; decide
  have open_ : claimOpen (cfgOf (c.acctOrEmpty cfgKey)) 0 = 160 := by
    unfold claimOpen
    rw [show (0 : Nat) + 1 = 1 from rfl, stop, cf.len]; decide
  have payout : d.payout = 500 := by
    unfold Claim.payout
    rw [chkBefore, poolBefore, k.score, pcap, ptotal]
  have allowed : d.Allowed := by
    refine ⟨⟨distinct, rfl, by change (bytes [3]).size = 1; decide +kernel,
      by change p.owner ∈ [p.owner]; exact List.mem_cons_self, writes.1, writes.2.1, writes.2.2.1, writes.2.2.2, rfl,
      ?_, authAt, cf.is, pool, k.is, pcfg, k.cfg, ptarget.trans k.target.symm, k.owner, ?_, k.claimed, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [cfgBefore]
      exact cf.mint.symm
    · rw [chkBefore, poolBefore, k.last, pepoch]
    · rw [chkBefore, k.score]; decide
    · rw [cfgBefore, poolBefore, pepoch, show (0 : UInt64).toNat = 0 from rfl, open_, now]; decide
    · rw [cfgBefore, poolBefore, pepoch, show (0 : UInt64).toNat = 0 from rfl, open_]; decide
    · rw [poolBefore, ptotal]; decide
    · rw [poolBefore, pcap]; decide
    · rw [poolBefore, cfgBefore, cf.term, UInt64.le_iff_toNat_le, pcap]; decide
    · rw [payout, poolBefore, pcap]; exact Nat.add_le_add_right pminted 500
  have ready : d.TokensReady := by
    unfold Claim.TokensReady
    rw [oldMint, oldDest, payout]
    refine ⟨mint.owner, mint.size, mint.init, mint.tag, mint.auth, tokens.owner, tokens.size, tokens.init,
      tokens.mint, ?_, ?_⟩
    · rw [mint.supply]; omega
    · rw [tokens.empty]; decide
  have ok : d.ok :=
    claim_works_holds _ (by rw [oldMint]; exact mint.plain) (by rw [oldDest]; exact tokens.plain) allowed ready
  exact ⟨d, rfl, rfl, ok, rfl, rfl, rfl, rfl, rfl, rfl, poolBefore, chkBefore, payout, by rw [oldMint]; exact mint.live,
    by rw [oldDest]; exact tokens.live⟩

/-- The history of the two people: `one` submits at slot 60 (`Example`) and again at 80, `two` opens a checkpoint and
submits at 80; after the epoch both claim. -/
theorem twoPeople :
    (∃ d₁ d₂ : Submit, Later dep d₁ d₂ ∧ d₁.ok ∧ d₂.ok ∧ d₁.cfg.key = d₂.cfg.key ∧
      d₁.receipt.key = d₂.receipt.key ∧ 0 < d₁.added ∧ 0 < d₂.added) ∧
    (∃ d₁ d₂ : Claim, Later dep d₁ d₂ ∧ d₁.ok ∧ d₂.ok ∧ d₁.pool.key = d₂.pool.key ∧ d₁.chk.key ≠ d₂.chk.key) ∧
    (∃ d₁ d₂ : Claim, Refused d₁ d₂ ∧ d₁.cfg.key = d₂.cfg.key ∧ d₁.chk.key = d₂.chk.key ∧
      d₁.chk.before.lastEpoch = d₂.chk.before.lastEpoch) ∧
    (∃ (d₁ : Claim) (d₂ : Submit), Refused d₁ d₂ ∧ d₁.pool.key = d₂.pool.key) ∧
    -- what `ClaimsWithinPool` and `ClaimsWithinSchedule` assume, with two claims
    (∃ d₁ d₂ : Claim, InRow dep (chain systemProgId) [d₁, d₂] d₂.committed ∧
      ∀ d ∈ [d₁, d₂], d.ok ∧ d.cfg.key = cfgKey ∧ d.pool.key = poolKey ∧ d.pool.before.epoch = 0) := by
  obtain ⟨c1, _, _, _, _, e1, s1, w1, built, free⟩ := afterInit
  obtain ⟨c2, _, _, _, _, e2, s2, w2, cf2, t2, chk0, pool0, -⟩ :=
    afterAdd c1 s1 w1 built (free _ (by decide))
  obtain ⟨c3, _, _, _, _, e3, s3, w3, cf3, t3, k3, counted, pool3⟩ :=
    afterChk c2 s2 w2 cf2 t2 (chk0.trans (free _ (by decide)))
  obtain ⟨c4, _, _, _, _, e4, s4_, w4, cf4, t4, chk4, p4⟩ :=
    afterPool c3 s3 w3 cf3 t3 (pool3.trans (pool0.trans (free _ (by decide))))
  obtain ⟨a, ac, ap, aok, apos, apool, achk, acfg, areceipt, ato, acounted, e5, a5, w5, cf5, k5, p5⟩ :=
    afterSubmit { c4 with slot := 60 } rfl ⟨w4.rent, w4.money, w4.rest⟩ cf4 t4 (chk4 ▸ k3) (chk4 ▸ counted) p4
  have t5 : TargetOk (a.committed.acctOrEmpty targetKey) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, only⟩ := submit_scores _ aok
    rw [show a.committed.acctOrEmpty targetKey = a.c.acctOrEmpty targetKey from
      only targetKey (by rw [apool, achk]; decide), ac]
    exact t4
  have rest5 : ∀ k, k ∉ [cfgKey, targetKey, chkKey, poolKey, user] →
      a.committed.acctOrEmpty k = (chain pid).acctOrEmpty k := w5.rest
  -- the same receipt again, at slot 80
  have chk5 : ChkAt (a.committed.acctOrEmpty chkKey) one 500 60 :=
    ⟨k5.is, k5.cfg, k5.target, k5.receipt, k5.owner, k5.last, k5.claimed, k5.score,
      congrArg UInt64.toNat acounted⟩
  obtain ⟨b, bc, bp, bok, badded, -, -, bcfg, breceipt, bpool, run2, chkB, bout⟩ :=
    submitAt (c := { a.committed with slot := 80 }) (p := one) (lo := 60) (add := 200) (.inl rfl) oneGood
      ⟨rfl, w5.rent, cf5, t5, p5⟩ chk5 (rest5 receiptKey (by decide)) w5.userData (by decide) (by decide)
      (by decide) (by decide) (by decide)
  change ChkAt (b.committed.acctOrEmpty chkKey) one 700 80 at chkB
  -- the second person opens a checkpoint
  have kept : ∀ k, k ∉ [cfgKey, targetKey, chkKey, poolKey, user] →
      b.committed.acctOrEmpty k = (chain pid).acctOrEmpty k := fun k h => by
    refine (bout k fun m => h ?_).trans (rest5 k h)
    simp only [one, List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with m | m
    · exact .inr (.inr (.inr (.inl m)))
    · exact .inr (.inr (.inl m))
  have user2At : b.committed.acctOrEmpty user2 = user2Acct := kept user2 (by decide)
  have paper2 : b.committed.acctOrEmpty receipt2 = receipt2Acct := kept receipt2 (by decide)
  have free2 : b.committed.acctOrEmpty chk2 = (chain pid).acctOrEmpty chk2 := kept chk2 (by decide)
  have ofits : AgaveTxBounds b.committed openMetas [user2] (bytes [13]) := by
    refine small (show 6 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · change (b.committed.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [run2.cfg.is.2.2.1]; decide
    · change (b.committed.acctOrEmpty targetKey).data.size ≤ 1000
      rw [run2.target.is.2.2.1]; decide
    · change (b.committed.acctOrEmpty chk2).data.size ≤ 1000
      rw [free2]; decide +kernel
    · change (b.committed.acctOrEmpty receipt2).data.size ≤ 1000
      rw [paper2]; decide +kernel
    · change (b.committed.acctOrEmpty user2).data.size ≤ 1000
      rw [user2At]; decide
    · change (b.committed.acctOrEmpty systemProgId).data.size ≤ 1000
      rw [kept systemProgId (by decide)]; decide +kernel
  let o := openCall b.committed ofits
  have oOldChk : o.chk.old = (chain pid).acctOrEmpty chk2 := free2
  have oOldUser : o.owner.old = user2Acct := user2At
  have oOldPaper : o.receipt.old = receipt2Acct := paper2
  have oallowed : o.Allowed := by
    refine ⟨by change [cfgKey, targetKey, chk2, receipt2, user2, systemProgId].Nodup; decide, rfl,
      by change (bytes [13]).size = 1; decide +kernel, rfl, by rfl, by change user2 ∈ [user2]; decide, by rfl, ?_,
      chk2At, ?_⟩
    · rw [oOldPaper]
      exact fitsReceipt (p := two) twoGood rfl run2.cfg run2.target rfl
    · unfold Unused
      rw [oOldChk]
      exact ⟨by decide +kernel, by decide +kernel⟩
  have orent : o.c.rent = {} := run2.rent
  have amount : missing o.c.rent o.chk ReceiptCheckpoint.size ≤ 10000000 := cheap orent _ _ (by decide +kernel)
  have can : CanPay o.owner (missing o.c.rent o.chk ReceiptCheckpoint.size) := by
    refine ⟨by change user2 ∈ [user2]; decide, by rfl, fun _ => ⟨?_, ?_⟩⟩
    · unfold Unused; rw [oOldUser]; exact ⟨rfl, rfl⟩
    · rw [oOldUser]
      exact Nat.le_trans amount (by decide)
  have ook : o.ok :=
    openCheckpoint_works o (by rw [oOldChk]; decide +kernel) (by rw [oOldUser]; rfl) (usual orent) can oallowed
  obtain ⟨onew, olive, otag, ocfg, otarget, oreceipt, oowner, olast, oclaimed, oscore, ocounted, opaid, oonly⟩ :=
    openCheckpoint_effect o ook
  have oout : ∀ k, k ∉ [chk2, user2] → o.committed.acctOrEmpty k = b.committed.acctOrEmpty k := oonly
  have chkO : o.committed.acctOrEmpty chk2 = o.chk.new := stays o ook olive
  have chkTwo : ChkAt (o.committed.acctOrEmpty chk2) two 0 0 := by
    have size : o.chk.new.data.size = ReceiptCheckpoint.size.toNat := by rw [← chkO]; exact onew.2.2.1
    have owner : o.chk.new.owner = pid := by rw [← chkO]; exact onew.2.1
    rw [chkO]
    exact ⟨⟨olive, owner, size, otag⟩, ocfg, otarget, oreceipt, oowner, olast, oclaimed,
      congrArg UInt64.toNat oscore, congrArg UInt64.toNat ocounted⟩
  have user2Data : (o.committed.acctOrEmpty user2).data.size = 0 := by
    have data := congrArg ChainAcct.data opaid.2
    have same : (o.committed.acctOrEmpty user2).data = o.owner.old.data := data
    rw [same, oOldUser]
    rfl
  have runO : Running o.committed 80 700 := by
    refine ⟨(clock o ook).1.trans run2.slot, (clock o ook).2.trans run2.rent, ?_, ?_, ?_⟩
    all_goals rw [oout _ (by decide)]
    · exact run2.cfg
    · exact run2.target
    · exact run2.pool
  -- the second person submits
  obtain ⟨t, tc, tp, tok, -, -, -, -, -, tpool, run3, chkT, tout⟩ :=
    submitAt (c := o.committed) (p := two) (lo := 10) (add := 700) (.inr rfl) twoGood runO chkTwo
      ((oout receipt2 (by decide)).trans paper2) user2Data (by decide) (by decide) (by decide) (by decide)
      (by decide)
  change ChkAt (t.committed.acctOrEmpty chk2) two 700 80 at chkT
  -- after the epoch
  have low : ∀ k, k ∉ [cfgKey, targetKey, chkKey, poolKey, user] → k ∉ [chk2, user2] →
      t.committed.acctOrEmpty k = (chain pid).acctOrEmpty k := fun k h h2 => by
    refine (tout k fun m => ?_).trans ((oout k h2).trans (kept k h))
    simp only [two, List.mem_cons, List.not_mem_nil, or_false] at m h h2
    rcases m with m | m
    · exact h (.inr (.inr (.inr (.inl m))))
    · exact h2 (.inl m)
  have chkOne : ChkAt (t.committed.acctOrEmpty chkKey) one 700 80 := by
    rw [tout chkKey (by decide), oout chkKey (by decide)]; exact chkB
  have user1Data : (t.committed.acctOrEmpty user).data.size = 0 := by
    rw [tout user (by decide), oout user (by decide), bout user (by decide)]; exact w5.userData
  have user2Data' : (t.committed.acctOrEmpty user2).data.size = 0 := by
    rw [tout user2 (by decide)]; exact user2Data
  have mint0 : t.committed.acctOrEmpty mintKey = mintAcct := low mintKey (by decide) (by decide)
  have dest1 : t.committed.acctOrEmpty destKey = destAcct := low destKey (by decide) (by decide)
  have dest2At : t.committed.acctOrEmpty dest2 = dest2Acct := low dest2 (by decide) (by decide)
  have authSmall : (t.committed.acctOrEmpty authKey).data.size ≤ 1000 := by
    rw [low authKey (by decide) (by decide)]; decide +kernel
  have tokSmall : (t.committed.acctOrEmpty splTokenProgId).data.size ≤ 1000 := by
    rw [low splTokenProgId (by decide) (by decide)]; decide +kernel
  have minted0 : (poolOf (t.committed.acctOrEmpty poolKey)).totalMinted.toNat ≤ 500 := by
    rw [run3.pool.minted]; decide
  have mintOk : MintAt (t.committed.acctOrEmpty mintKey) (0 : UInt64).toNat := by
    rw [mint0]; constructor <;> first | decide +kernel | rfl
  obtain ⟨k, kc, kp, kok, kcfg, kpool, kchk, kmint, kdest, kauth, kpoolBefore, kchkBefore, kpays, kmintLive,
    kdestLive⟩ :=
    claimAt (c := { t.committed with slot := 200 }) (minted := 0) (p := one) (.inl rfl) oneTokens rfl run3.cfg
      run3.pool.is run3.pool.cfg run3.pool.target run3.pool.epoch run3.pool.cap run3.pool.total minted0 chkOne
      mintOk (by decide) dest1 user1Data authSmall tokSmall
  change k.chk.key = chkKey at kchk
  change k.dest.key = destKey at kdest
  -- what the first claim leaves
  obtain ⟨kchkAfter, kchkData, kpoolUp, kpoolAfter, kpoolData, -, konly⟩ := claim_effect k kok
  have kout : ∀ a, a ∉ [poolKey, chkKey, mintKey, destKey] → k.committed.acctOrEmpty a = t.committed.acctOrEmpty a := by
    intro a h
    have := konly a (by rw [kpool, kchk, kmint, kdest]; exact h)
    rw [kc] at this
    exact this
  have moved := claim_tokens_holds k kmintLive kdestLive kok
  rw [kmint, kdest, kauth, kc] at moved
  have mintAfter : k.committed.acctOrEmpty mintKey = k.after.acctOrEmpty mintKey := by
    refine stays k kok ?_
    rw [moved.lamports.2]
    exact mintOk.live
  have destAfter : k.committed.acctOrEmpty destKey = k.after.acctOrEmpty destKey := by
    refine stays k kok ?_
    rw [moved.lamports.1]
    change (t.committed.acctOrEmpty destKey).lamports ≠ 0
    rw [dest1]; decide
  have same : ∀ i, i < 36 ∨ 44 ≤ i → byteArrayRead (k.after.acctOrEmpty mintKey).data i =
      byteArrayRead (t.committed.acctOrEmpty mintKey).data i := moved.mintBytes.2.2.2
  have mint1 : MintAt (k.committed.acctOrEmpty mintKey) (500 : UInt64).toNat := by
    have plain : (k.committed.acctOrEmpty mintKey).executable = false := by
      rw [keepsExecutable k kok, kc]; exact mintOk.plain
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, plain, ?_⟩
    all_goals rw [mintAfter]
    · exact moved.mintBytes.1.trans mintOk.owner
    · exact moved.mintBytes.2.1.trans mintOk.size
    · exact (same 45 (.inr (by decide))).trans mintOk.init
    · refine (DslSubWordAndSize.byteArrayReadU32_congr fun i hi => same (0 + i) (.inl (by omega))).trans mintOk.tag
    · refine (DslSubWordAndSize.byteArrayReadPubkey_congr fun i hi => same (4 + i) (.inl (by omega))).trans mintOk.auth
    · refine moved.supply.trans ?_
      change (t.committed.acctOrEmpty mintKey).splSupply.toNat + _ = _
      rw [mintOk.supply, kpays]; decide
    · rw [moved.lamports.2]; exact mintOk.live
  have pool1 : k.committed.acctOrEmpty poolKey = k.pool.new := by
    rw [← kpool]; exact stays k kok (alive _ kpoolData)
  have chk1 : k.committed.acctOrEmpty chkKey = k.chk.new := by
    rw [← show k.chk.key = chkKey from kchk]; exact stays k kok (alive _ kchkData)
  have poolRec : IsRecord (k.committed.acctOrEmpty poolKey) pid EpochPool.size POOL := by
    rw [pool1]
    have old : k.pool.old = t.committed.acctOrEmpty poolKey := by
      change k.c.acctOrEmpty k.pool.key = _
      rw [kc, kpool]; rfl
    refine ⟨alive _ kpoolData, (congrArg ChainAcct.owner kpoolData.2.1).trans ?_, kpoolData.2.2.trans ?_,
      claim_poolStays k kok⟩
    · rw [old]; exact run3.pool.is.2.1
    · rw [old]; exact run3.pool.is.2.2.1
  have poolIs : poolOf (k.committed.acctOrEmpty poolKey) = k.pool.after := by rw [pool1]; rfl
  have chkIs : chkOf (k.committed.acctOrEmpty chkKey) = k.chk.after := by rw [chk1]; rfl
  have poolFields : k.pool.after = { poolOf (t.committed.acctOrEmpty poolKey) with
      totalMinted := k.pool.after.totalMinted } := by
    refine kpoolAfter.trans ?_
    rw [kpoolBefore]
    rfl
  have minted1 : k.pool.after.totalMinted.toNat = 500 := by
    rw [kpoolUp, kpoolBefore, kpays]
    change (poolOf (t.committed.acctOrEmpty poolKey)).totalMinted.toNat + 500 = 500
    rw [run3.pool.minted]; decide
  have cfg1 : CfgOk (k.committed.acctOrEmpty cfgKey) := by rw [kout cfgKey (by decide)]; exact run3.cfg
  have slot1 : k.committed.slot = 200 := (clock k kok).1.trans (by rw [kc])
  -- the same claim again
  have cfits : AgaveTxBounds k.committed (claimMetasOf chkKey user destKey) [user] (bytes [3]) := by
    refine small (show 8 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (k.committed.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [cfg1.is.2.2.1]; decide
    · change (k.committed.acctOrEmpty poolKey).data.size ≤ 1000
      rw [poolRec.2.2.1]; decide
    · change (k.committed.acctOrEmpty chkKey).data.size ≤ 1000
      rw [chk1, kchkData.2.2, show k.chk.old = t.committed.acctOrEmpty chkKey by
        change k.c.acctOrEmpty k.chk.key = _
        rw [kc, kchk]; rfl, chkOne.is.2.2.1]; decide
    · change (k.committed.acctOrEmpty user).data.size ≤ 1000
      rw [kout user (by decide), user1Data]; decide
    · change (k.committed.acctOrEmpty mintKey).data.size ≤ 1000
      rw [mint1.size]; decide
    · change (k.committed.acctOrEmpty destKey).data.size ≤ 1000
      rw [destAfter, moved.destinationBytes.2.1]
      change (t.committed.acctOrEmpty destKey).data.size ≤ 1000
      rw [dest1]; decide +kernel
    · change (k.committed.acctOrEmpty authKey).data.size ≤ 1000
      rw [kout authKey (by decide)]; exact authSmall
    · change (k.committed.acctOrEmpty splTokenProgId).data.size ≤ 1000
      rw [kout splTokenProgId (by decide)]; exact tokSmall
  let k3 := claimOf k.committed chkKey user destKey cfits
  have claimed : (chkOf (k.committed.acctOrEmpty chkKey)).hasClaimed = 1 := by rw [chkIs, kchkAfter]
  have k3no : ¬k3.ok := fun ok => by
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, unclaimed, -, -⟩,
      -, -, -, -, -⟩ := claim_onlyIf k3 ok
    change (chkOf (k.committed.acctOrEmpty chkKey)).hasClaimed = 0 at unclaimed
    rw [claimed] at unclaimed
    exact absurd unclaimed (by decide)
  have lastSame : k.chk.before.lastEpoch = k3.chk.before.lastEpoch := by
    change _ = (chkOf (k.committed.acctOrEmpty chkKey)).lastEpoch
    rw [chkIs, kchkAfter]
  -- a submission after the claim
  have chk2After : k.committed.acctOrEmpty chk2 = t.committed.acctOrEmpty chk2 := kout chk2 (by decide)
  have sfits : AgaveTxBounds k.committed (submitMetasOf chk2 receipt2 user2) [user2] (bytes [2, 0]) := by
    refine small (show 6 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · change (k.committed.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [cfg1.is.2.2.1]; decide
    · change (k.committed.acctOrEmpty targetKey).data.size ≤ 1000
      rw [kout targetKey (by decide), run3.target.is.2.2.1]; decide
    · change (k.committed.acctOrEmpty poolKey).data.size ≤ 1000
      rw [poolRec.2.2.1]; decide
    · change (k.committed.acctOrEmpty chk2).data.size ≤ 1000
      rw [chk2After, chkT.is.2.2.1]; decide
    · change (k.committed.acctOrEmpty receipt2).data.size ≤ 1000
      rw [kout receipt2 (by decide), low receipt2 (by decide) (by decide)]; decide +kernel
    · change (k.committed.acctOrEmpty user2).data.size ≤ 1000
      rw [kout user2 (by decide), user2Data']; decide
  let s4 := submitOf k.committed chk2 receipt2 user2 sfits
  have s4no : ¬s4.ok := fun ok => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, early, -⟩ := submit_onlyIf s4 ok
    have pepoch : s4.pool.before.epoch = 0 := by
      change (poolOf (k.committed.acctOrEmpty poolKey)).epoch = 0
      rw [poolIs, poolFields]; exact run3.pool.epoch
    have open_ : claimOpen s4.cfg.before 0 = 160 := by
      change claimOpen (cfgOf (k.committed.acctOrEmpty cfgKey)) 0 = 160
      unfold claimOpen epochStart
      rw [cfg1.gen, cfg1.len]; decide
    rw [pepoch, show (0 : UInt64).toNat = 0 from rfl, open_, show s4.c.slot = 200 from slot1] at early
    exact absurd early (by decide)
  -- the second claim
  have chkTwo' : ChkAt (k.committed.acctOrEmpty chk2) two 700 80 := by rw [chk2After]; exact chkT
  have dest2' : k.committed.acctOrEmpty dest2 = dest2Acct := (kout dest2 (by decide)).trans dest2At
  obtain ⟨m, mc, mp, mok, mcfg, mpool, mchk, -, -, -, mbefore, -⟩ :=
    claimAt (c := k.committed) (minted := 500) (p := two) (.inr rfl) twoTokens slot1 cfg1 poolRec
      (by rw [poolIs, poolFields]; exact run3.pool.cfg) (by rw [poolIs, poolFields]; exact run3.pool.target)
      (by rw [poolIs, poolFields]; exact run3.pool.epoch) (by rw [poolIs, poolFields]; exact run3.pool.cap)
      (by rw [poolIs, poolFields]; exact run3.pool.total) (by rw [poolIs, minted1]; decide) chkTwo' mint1 (by decide)
      dest2' ((congrArg (fun a => a.data.size) (kout user2 (by decide))).trans user2Data')
      (by rw [kout authKey (by decide)]; exact authSmall) (by rw [kout splTokenProgId (by decide)]; exact tokSmall)
  -- the histories
  have toSubmit : ∀ {es : List TxEntry} {c' : Chain}, HistoryPath (EntryStep dep) { c4 with slot := 60 } es c' →
      ∃ es', HistoryPath (EntryStep dep) (chain systemProgId) es' c' := fun rest =>
    ⟨_, .entry assigned (.entry e1 (.entry e2 (.entry e3 (.entry e4
      (ExampleProof.later _ 60 (by rw [s4_]; decide) rest)))))⟩
  have reach : ∀ {es : List TxEntry} {c' : Chain}, HistoryPath (EntryStep dep) { c4 with slot := 60 } es c' →
      Reached entry dep c' := fun rest => by
    obtain ⟨es', path⟩ := toSubmit rest
    exact ⟨rfl, by decide, chain systemProgId, es', starts_new, path⟩
  have stepA : EntryStep dep { c4 with slot := 60 } (.ours a.metas a.sg a.ix a.calls) a.committed := ac ▸ e5
  have stepB := stepped b bp bok
  have stepO := stepped o rfl ook
  have stepT := stepped t tp tok
  have stepK := stepped k kp kok
  have toB : HistoryPath (EntryStep dep) a.committed [] b.c := by
    rw [bc]; exact ExampleProof.later _ 80 (by rw [a5]; decide) (.nil _)
  have reachK : Reached entry dep k.c := by
    rw [bc] at stepB
    rw [tc] at stepT
    rw [kc]
    exact reach (.entry stepA (ExampleProof.later _ 80 (by rw [a5]; decide) (.entry stepB (.entry stepO (.entry stepT
      (ExampleProof.later _ 200 (by rw [run3.slot]; decide) (.nil _)))))))
  refine ⟨⟨a, b, ⟨ac ▸ reach (.nil _), ⟨ap, ac ▸ stepA⟩, ⟨bp, stepB⟩, _, toB⟩, aok, bok,
      acfg.trans bcfg.symm, areceipt.trans breceipt.symm, apos, by rw [badded]; decide⟩,
    ⟨k, m, ⟨reachK, ⟨kp, stepK⟩, ⟨mp, stepped m mp mok⟩, [], mc ▸ .nil _⟩, kok, mok,
      kpool.trans mpool.symm, by rw [kchk, mchk]; decide⟩,
    ⟨k, k3, ⟨reachK, ⟨kp, stepK⟩, ⟨[], .nil _⟩, k3no⟩, kcfg.trans rfl, kchk.trans rfl, lastSame⟩,
    ⟨k, s4, ⟨reachK, ⟨kp, stepK⟩, ⟨[], .nil _⟩, s4no⟩, kpool.trans rfl⟩, ?_⟩
  obtain ⟨es, path⟩ : ∃ es, HistoryPath (EntryStep dep) (chain systemProgId) es k.c := by
    rw [bc] at stepB
    rw [tc] at stepT
    rw [kc]
    exact toSubmit (.entry stepA (ExampleProof.later _ 80 (by rw [a5]; decide) (.entry stepB (.entry stepO (.entry stepT
      (ExampleProof.later _ 200 (by rw [run3.slot]; decide) (.nil _)))))))
  have kepoch : k.pool.before.epoch = 0 := by rw [kpoolBefore]; exact run3.pool.epoch
  have mepoch : m.pool.before.epoch = 0 := by
    rw [mbefore, poolIs, poolFields]; exact run3.pool.epoch
  have next : HistoryPath (EntryStep dep) k.committed [] m.c := mc ▸ .nil _
  refine ⟨k, m, ⟨⟨es, path⟩, ⟨kp, stepK⟩, ⟨[], next⟩, ⟨mp, stepped m mp mok⟩, [], .nil _⟩, fun d member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨kok, kcfg, kpool, kepoch⟩
  · exact ⟨mok, mcfg, mpool, mepoch⟩

end Percolator.Incentives.ExampleLong

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.ExampleLong."
