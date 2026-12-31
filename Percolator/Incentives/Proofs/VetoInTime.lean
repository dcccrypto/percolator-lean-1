import Percolator.Incentives.Proofs.UsedOnce

/-!
# Percolator.Incentives.Proofs.VetoInTime

What was vetoed never takes effect. A vetoed proposal is not applied, because every apply asks for `passed = 1`. A
pending change is found by its veto until it starts: along any history, the record keeps the proposal's number and
start, or no longer carries the number.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-! ### What holds along a history of both programs -/

theorem slot_later {dep : Deployment} {a b : Chain} {fs : List TxEntry} (path : HistoryPath (EntryStep dep) a fs b) :
    a.slot.toNat ≤ b.slot.toNat := by
  induction path with
  | nil => exact Nat.le_refl _
  | entry step _ ih =>
    refine Nat.le_trans (Nat.le_of_eq ?_) ih
    cases step with
    | ours => rfl
    | other _ _ clock => rw [clock]
  | reap _ ih => exact ih
  | time slot _ _ ih => exact Nat.le_trans slot ih

theorem reap_keeps (c : Chain) (k : Pubkey) (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
  cases had : c.accts k with
  | none => exact absurd (by simp [Chain.acctOrEmpty, had]) live
  | some x =>
    have old : c.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, had]
    have still := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ live⟩
    rw [old]
    simp only [Chain.acctOrEmpty, still]

/-- `I` holds at the end if it holds at the start, every step of the joined history keeps it, and so does time and the
removal of empty accounts, which leave every account that is there. -/
theorem along {inc gov : Deployment} {c₀ c' : Chain} {seen : List TxEntry} (I : Chain → Prop)
    (step : ∀ (a b : Chain) (e : TxEntry) (fs : List TxEntry), HistoryPath (JoinedStep inc gov) c₀ fs a →
      a.slot.toNat ≤ c'.slot.toNat → JoinedStep inc gov a e b → e ∈ seen → I a → I b)
    (quiet : ∀ (a b : Chain) (gs : List TxEntry), HistoryPath (JoinedStep inc gov) a gs b →
      (∀ k, (a.acctOrEmpty k).lamports ≠ 0 → b.acctOrEmpty k = a.acctOrEmpty k) → I a → I b)
    (path : HistoryPath (JoinedStep inc gov) c₀ seen c') (start : I c₀) : I c' := by
  have go : ∀ (a b : Chain) (es : List TxEntry), HistoryPath (JoinedStep inc gov) a es b →
      b = c' → (∀ e ∈ es, e ∈ seen) → (∃ fs, HistoryPath (JoinedStep inc gov) c₀ fs a) → I a → I b := by
    intro a b es path
    induction path with
    | nil => exact fun _ _ _ h => h
    | @entry a m b e es one rest ih =>
      intro end_ listed before h
      obtain ⟨fs, pre⟩ := before
      have later : a.slot.toNat ≤ c'.slot.toNat := by
        obtain ⟨⟨_, whole⟩, _⟩ := joinedSees (HistoryPath.entry one rest)
        exact end_ ▸ slot_later whole
      exact ih end_ (fun x has => listed x (List.mem_cons_of_mem _ has))
        ⟨_, path_append pre (.entry one (.nil _))⟩
        (step a m e fs pre later one (listed e List.mem_cons_self) h)
    | @reap a b es rest ih =>
      intro end_ listed before h
      obtain ⟨fs, pre⟩ := before
      exact ih end_ listed ⟨_, path_append pre (.reap (.nil _))⟩
        (quiet a _ _ (.reap (.nil _)) (reap_keeps a) h)
    | @time a m b es slot accts rest ih =>
      intro end_ listed before h
      obtain ⟨fs, pre⟩ := before
      exact ih end_ listed ⟨_, path_append pre (.time slot accts (.nil _))⟩
        (quiet a _ _ (.time slot accts (.nil _)) (fun k _ => by simp only [Chain.acctOrEmpty, accts]) h)
  exact go c₀ c' seen path rfl (fun _ h => h) ⟨_, .nil _⟩ start

/-- The instructions of this program in a step of a joined history: its own one, or only strangers'. -/
theorem JoinedStep.sees {inc gov : Deployment} {a b : Chain} {e : TxEntry} (step : JoinedStep inc gov a e b) :
    EntryStep inc a e b ∨ Strangers inc a b := by
  cases step with
  | incentives run _ => exact .inl run
  | governance _ forInc => exact .inr forInc
  | third forInc _ => exact .inr forInc

/-! ### The proposal that was applied, at any later time -/

/-- `d₁` used the proposal `p` with the number `number`, on a chain where both programs run. -/
structure From (inc gov : Deployment) (c₁ : Chain) (cfg p : Pubkey) (number : UInt64) (kind : UInt8) : Prop where
  reached : Reached entry inc c₁
  onChain : Percolator.Governance.Audit.OnChain gov c₁
  used : Used inc gov cfg number kind c₁ p

theorem prop_not_veto {kind : UInt8} (k : kind = SET_RATE ∨ kind = SET_WEIGHT ∨ kind = ADD_TARGET) :
    kind ≠ Percolator.GovernanceModule.VETO := by
  rcases k with h | h | h <;> subst h <;> decide

/-- At a later chain: the config has its schedule, the proposal is there, and no other one has its number. -/
structure Later' (inc gov : Deployment) (c₁ c : Chain) (cfg p : Pubkey) : Prop where
  config : IsRecord (c.acctOrEmpty cfg) inc.progId IncentiveConfig.size CONFIG
  fixed : Kept (configAt c₁ cfg) (configAt c cfg)
  prop : IsGovProposal c gov.progId p
  same : SameProposal (govProposalAt c₁ p) (govProposalAt c p)
  only : ∀ w, IsGovProposal c gov.progId w → (govProposalAt c w).realm = (govProposalAt c₁ p).realm →
    (govProposalAt c w).proposalId = (govProposalAt c₁ p).proposalId → w = p

theorem From.later {inc gov : Deployment} {c₁ c : Chain} {cfg p : Pubkey} {number : UInt64} {kind : UInt8}
    {es : List TxEntry} (start : From inc gov c₁ cfg p number kind)
    (notVeto : kind ≠ Percolator.GovernanceModule.VETO) (path : HistoryPath (JoinedStep inc gov) c₁ es c) :
    Later' inc gov c₁ c cfg p := by
  obtain ⟨⟨_, incPath⟩, ⟨_, govPath⟩⟩ := joinedSees path
  have keeps := keepsAlong gov start.onChain govPath
  have fixed := scheduleFixed inc c₁ c _ cfg start.reached incPath start.used.record
  have passed : (govProposalAt c₁ p).passed ≠ 0 := by
    rw [start.used.passed]
    decide
  have kinds : (govProposalAt c₁ p).actionKind ≠ Percolator.GovernanceModule.VETO := by
    rw [start.used.kind]
    exact notVeto
  obtain ⟨there, same⟩ := keeps.whatPassedStays p start.used.is passed kinds
  exact ⟨fixed.1, fixed.2, there, same, fun w is realm number =>
    (keeps.oneProposalPerNumber p w start.used.is is realm.symm number.symm).1.symm⟩

theorem Later'.epoch {inc gov : Deployment} {c₁ c : Chain} {cfg p : Pubkey} (l : Later' inc gov c₁ c cfg p)
    (slot : UInt64) : epochAt (configAt c cfg) slot = epochAt (configAt c₁ cfg) slot := by
  have fixed := l.fixed
  unfold Kept at fixed
  unfold epochAt
  rw [fixed]

/-- A second apply with the number of the first one is refused: the mark of the first is there while the proposal
has not expired, and Governance has no other proposal with the number. -/
theorem no_second {inc gov : Deployment} {c₁ c₁' a : Chain} {cfg p : Pubkey} {number : UInt64} {kind : UInt8}
    {es : List TxEntry} {q : GovProposal} (start : From inc gov c₁ cfg p number kind)
    (notVeto : kind ≠ Percolator.GovernanceModule.VETO) (first : Applies inc c₁ c₁' cfg p q)
    (own : q = govProposalAt c₁ p) {e : TxEntry} (step : JoinedStep inc gov c₁ e c₁')
    (path : HistoryPath (JoinedStep inc gov) c₁' es a) {p₂ m₂ : Pubkey} (same : p₂ = p)
    (canonical : AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes cfg ++ pubkeyToBytes p₂) inc.progId m₂)
    (unused : (a.acctOrEmpty m₂).owner = systemProgId)
    (early : a.slot.toNat < applyDeadline (configAt a cfg) (govProposalAt a p)) : False := by
  have later := start.later notVeto (.entry step path)
  obtain ⟨m, at_, -, mark, close⟩ := first.fresh
  subst same
  have one : m₂ = m := AtCanonical.unique canonical at_
  subst one
  obtain ⟨⟨_, incFirst⟩, _⟩ := joinedSees (HistoryPath.entry step (.nil _))
  obtain ⟨⟨_, incPath⟩, _⟩ := joinedSees path
  have next : Reached entry inc c₁' := reached_after start.reached incFirst
  have expired : closeAt c₁' m₂ ≤ a.slot.toNat := by
    rcases mark_kept next incPath m₂ mark with ⟨still, -⟩ | h
    · exact absurd (still.2.1.symm.trans unused) start.reached.2.1
    · exact h
  have deadline : applyDeadline (configAt a cfg) (govProposalAt a p₂) = applyDeadline (configAt c₁ cfg) q := by
    have fixed := later.fixed
    unfold Kept at fixed
    have ends : (govProposalAt a p₂).votingEndSlot = (govProposalAt c₁ p₂).votingEndSlot := by rw [later.same.same]
    unfold applyDeadline
    rw [fixed, ends, own]
  omega

/-! ### Strangers, time and empty accounts leave a record as it was -/

theorem target_quiet {inc : Deployment} {a b : Chain} {k : Pubkey}
    (quiet : ∀ k, (a.acctOrEmpty k).lamports ≠ 0 → b.acctOrEmpty k = a.acctOrEmpty k)
    (there : TargetIn a inc.progId k) : TargetIn b inc.progId k ∧ targetNow b k = targetNow a k := by
  have same := quiet k there.1
  unfold TargetIn targetNow
  rw [same]
  exact ⟨there, rfl⟩

theorem target_strangers {inc : Deployment} {a b : Chain} {k : Pubkey} (run : Strangers inc a b)
    (there : TargetIn a inc.progId k) : TargetIn b inc.progId k ∧ targetNow b k = targetNow a k := by
  have kept := run.record there
  unfold TargetIn targetNow
  rw [kept.2]
  exact ⟨kept.1, rfl⟩

/-! ### A vetoed proposal is not applied -/

theorem vetoedNeverApplied : VetoedNeverApplied := by
  intro inc gov cfg k c c' c'' between reached onChain record names is realm vetoed notVeto path use
  obtain ⟨⟨_, incPath⟩, ⟨_, govPath⟩⟩ := joinedSees path
  have keeps := keepsAlong gov onChain govPath
  have fixed := (scheduleFixed inc c c' _ cfg reached incPath record).2
  have isHere : IsGovProposal c gov.progId k := is
  have passed : (govProposalAt c k).passed = 2 := vetoed
  have kind : (govProposalAt c k).actionKind ≠ Percolator.GovernanceModule.VETO := notVeto
  have used : ∃ p kind', Used inc gov cfg (govProposalAt c k).proposalId kind' c' p := by
    rcases use.used reached.1 reached.2.1 with ⟨p, _, u, -⟩ | ⟨p, _, u, -⟩ | ⟨d, at_, -, -, -, -, -, -, u⟩
    · exact ⟨p, _, u⟩
    · exact ⟨p, _, u⟩
    · exact ⟨_, _, u⟩
  obtain ⟨p, kind', u⟩ := used
  have realms : (configAt c' cfg).govRealm = (configAt c cfg).govRealm := by rw [fixed]
  obtain ⟨one, same⟩ := keeps.oneProposalPerNumber k p isHere u.is
    ((show (govProposalAt c k).realm = (configAt c cfg).govRealm from realm).trans
      (realms.symm.trans u.realm.symm)) u.number.symm
  have still : (govProposalAt c' p).passed = 2 := by
    rcases same.passed with h | ⟨zero, -⟩ | ⟨le, -, -⟩
    · exact h.trans passed
    · rw [passed] at zero
      exact absurd zero (by decide)
    · rw [passed] at le
      exact absurd le (by decide)
  rw [u.passed] at still
  exact absurd still (by decide)

/-! ### A new rate -/

theorem vetoStopsRate : VetoStopsRate := by
  intro inc gov d₁ between d veto names sameCfg sameProp vetoed soon two one distinct writable
  obtain ⟨reached, onChain, run, path, program⟩ := veto
  replace vetoed : (govProposalAt d.c d₁.prop.key).passed = 2 := sameProp ▸ vetoed
  by_cases dropped : Dropped d₁.prop.before.proposalId (configAt d.c d₁.cfg.key).pendingMintPropId
      (configAt d.c d₁.cfg.key).pendingMintActivateEpoch
  · exact .inr dropped
  left
  obtain ⟨cpi, linked, returns, policy, unlinked, ok, after, stepped⟩ := joined_ran reached.1 run
  let d' : ApplyRate := withCallees d₁ cpi linked returns policy unlinked
  have program₁ : d'.pid = inc.progId := stepped.1
  have start : From inc gov d₁.c d₁.cfg.key d₁.prop.key d₁.prop.before.proposalId SET_RATE :=
    ⟨reached, onChain, rate_used (d := d') ok program₁ names⟩
  have applies : Applies inc d₁.c d₁.committed d₁.cfg.key d₁.prop.key d₁.prop.before :=
    after ▸ applyRate_applies (d := d') stepped ok reached.2.1
  have notVeto : SET_RATE ≠ Percolator.GovernanceModule.VETO := by decide
  have first : JoinedStep inc gov d₁.c (.ours d₁.metas d₁.sg d₁.ix d₁.calls) d₁.committed := run.2
  -- what `d₁` wrote
  obtain ⟨-, -, activate, cfgAfter, cfgData, -⟩ := applyRate_rate d' ok
  have written : configAt d₁.committed d₁.cfg.key = d'.cfg.after := by
    rw [← after]
    unfold configAt
    rw [show d'.committed.acctOrEmpty d₁.cfg.key = _ from now_data ok cfgData]
    rfl
  let start_ := (configAt d₁.committed d₁.cfg.key).pendingMintActivateEpoch
  let I : Chain → Prop := fun c => IsRecord (c.acctOrEmpty d₁.cfg.key) inc.progId IncentiveConfig.size CONFIG ∧
    ((configAt c d₁.cfg.key).pendingMintPropId = d₁.prop.before.proposalId →
      (configAt c d₁.cfg.key).pendingMintActivateEpoch = start_ ∨
      ((configAt c d₁.cfg.key).pendingMintActivateEpoch = 0 ∧ (configAt c d₁.cfg.key).pendingMintPropId = 0))
  have holds : I d.c := by
    refine along (inc := inc) (gov := gov) I ?_ ?_ path ⟨?_, fun _ => .inl rfl⟩
    · intro a b e fs before _ step _ here
      rcases step.sees with mine | row
      rotate_left
      · have kept := row.record here.1
        refine ⟨kept.1, ?_⟩
        unfold configAt
        rw [kept.2]
        exact here.2
      let Rel : IncentiveConfig → IncentiveConfig → Prop := fun x y =>
        (x.pendingMintPropId = d₁.prop.before.proposalId →
          x.pendingMintActivateEpoch = start_ ∨ (x.pendingMintActivateEpoch = 0 ∧ x.pendingMintPropId = 0)) →
        (y.pendingMintPropId = d₁.prop.before.proposalId →
          y.pendingMintActivateEpoch = start_ ∨ (y.pendingMintActivateEpoch = 0 ∧ y.pendingMintPropId = 0))
      have unchanged : ∀ x y, SamePending x y → Rel x y := fun x y same h => by
        rw [same.2.2, same.2.1]
        exact h
      have applied : ∀ d₂ : ApplyRate, d₂.c = a → d₂.pid = inc.progId → d₂.ok → d₁.cfg.key = d₂.cfg.key →
          Rel d₂.cfg.before d₂.cfg.after := by
        intro d₂ at_ program₂ ok₂ key _ second
        exfalso
        obtain ⟨-, -, -, cfgAfter₂, -⟩ := applyRate_rate d₂ ok₂
        obtain ⟨-, -, -, -, -, -, -, -, -, passed₂, canonical₂, unused₂, -⟩ := applyRate_onlyIf d₂ ok₂
        have number : d₂.prop.before.proposalId = d₁.prop.before.proposalId := by
          rw [cfgAfter₂] at second
          exact second
        have later := start.later notVeto (.entry first before)
        have prop₂ : d₂.prop.before = govProposalAt a d₂.prop.key := by
          show GovProposal.readBytes (d₂.c.acctOrEmpty d₂.prop.key).data = _
          rw [at_]
          rfl
        have account : d₂.prop.old = a.acctOrEmpty d₂.prop.key := by
          show d₂.c.acctOrEmpty d₂.prop.key = _
          rw [at_]
        have config : d₂.cfg.before = configAt a d₁.cfg.key := by
          show IncentiveConfig.readBytes (d₂.c.acctOrEmpty d₂.cfg.key).data = _
          rw [at_, ← key]
          rfl
        obtain ⟨owner, size, live, magic, realm, -, early⟩ := passed₂
        rw [account, config] at owner
        rw [account] at size live
        rw [prop₂] at magic realm number
        rw [config] at realm early
        have gov_ : (configAt a d₁.cfg.key).govProgram = gov.progId := by
          have fixed := later.fixed
          unfold Kept at fixed
          rw [fixed]
          exact start.used.names
        have realms : (configAt a d₁.cfg.key).govRealm = (govProposalAt d₁.c d₁.prop.key).realm := by
          have fixed := later.fixed
          unfold Kept at fixed
          rw [fixed]
          exact start.used.realm.symm
        have p₂ : d₂.prop.key = d₁.prop.key := later.only _ ⟨live, owner.trans gov_, size, magic⟩
          (realm.trans realms) (number.trans start.used.number.symm)
        have mark : (a.acctOrEmpty d₂.applied.key).owner = systemProgId := by
          have := unused₂.1
          change (d₂.c.acctOrEmpty d₂.applied.key).owner = systemProgId at this
          rwa [at_] at this
        rw [prop₂, p₂, show d₂.c.slot = a.slot by rw [at_]] at early
        refine no_second (q := d₁.prop.before) start notVeto applies rfl first before p₂ ?_ mark early
        rw [key, ← program₂]
        exact canonical₂
      have vetoes : ∀ d₂ : VetoRate, d₂.c = a → d₂.pid = inc.progId → d₂.ok → d₁.cfg.key = d₂.cfg.key →
          Rel d₂.cfg.before d₂.cfg.after := by
        intro d₂ _ _ ok₂ _ _ _
        obtain ⟨cfgAfter₂, -⟩ := vetoRate_effect d₂ ok₂
        rw [cfgAfter₂]
        exact .inr ⟨rfl, rfl⟩
      have stepped_ := step_fixed (Rel := Rel) unchanged inc reached.1 reached.2.1 a b e mine d₁.cfg.key applied vetoes
        here.1
      exact ⟨stepped_.1, stepped_.2.2 here.2⟩
    · intro a b _ _ same here
      have kept := same d₁.cfg.key here.1.1
      unfold I configAt
      rw [kept]
      exact here
    · obtain ⟨⟨_, incFirst⟩, _⟩ := joinedSees (HistoryPath.entry first (.nil _))
      exact (scheduleFixed inc d₁.c d₁.committed _ d₁.cfg.key reached incFirst start.used.record).1
  -- the veto finds it
  have later := start.later notVeto (.entry first path)
  have number : (configAt d.c d₁.cfg.key).pendingMintPropId = d₁.prop.before.proposalId :=
    Decidable.byContradiction fun other => dropped (.inl other)
  have at_start : (configAt d.c d₁.cfg.key).pendingMintActivateEpoch = start_ :=
    (holds.2 number).resolve_right fun none => dropped (.inr ⟨none.2, none.1⟩)
  have config : d.cfg.before = configAt d.c d₁.cfg.key := by
    show IncentiveConfig.readBytes (d.c.acctOrEmpty d.cfg.key).data = _
    rw [sameCfg]
    rfl
  have prop : d.prop.before = govProposalAt d.c d₁.prop.key := by
    show GovProposal.readBytes (d.c.acctOrEmpty d.prop.key).data = _
    rw [sameProp]
    rfl
  have account : d.prop.old = d.c.acctOrEmpty d₁.prop.key := by
    show d.c.acctOrEmpty d.prop.key = _
    rw [sameProp]
  have record : d.cfg.old = d.c.acctOrEmpty d₁.cfg.key := by
    show d.c.acctOrEmpty d.cfg.key = _
    rw [sameCfg]
  have kept := later.fixed
  unfold Kept at kept
  obtain ⟨live, owner, size, magic⟩ := later.prop
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, len, started, -⟩ := applyRate_onlyIf d' ok
  refine (vetoRate_whoCan d).mpr ⟨distinct, two, one, ?_, ?_, ?_⟩
  · refine ⟨writable, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [record, program]
      exact holds.1
    · rw [account, config, owner, kept]
      exact start.used.names.symm
    · rw [account]
      exact size
    · rw [account]
      exact live
    · rw [prop]
      exact magic
    · rw [prop, config, kept, later.same.same]
      exact start.used.realm
    · rw [prop]
      exact vetoed
    · rw [prop, later.same.same]
      exact start.used.kind
    · rw [config, kept]
      exact len
    · rw [config, kept]
      obtain ⟨⟨_, incAll⟩, _⟩ := joinedSees (HistoryPath.entry first path)
      exact Nat.le_trans started (slot_later incAll)
  · rw [config, later.epoch, at_start]
    exact soon
  · rw [config, number, prop, later.same.same]
    rfl

/-! ### A weight and a new target: what the target record keeps -/

/-- What an attempt reads at the chain it runs on. -/
theorem reads_at {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) {a : Chain}
    (at_ : d.c = a) (k : Pubkey) : d.c.acctOrEmpty k = a.acctOrEmpty k := by rw [at_]

/-- The number `m` is that of a passed weight proposal of the realm, seen on this history before `a`. -/
def NotAdd (inc gov : Deployment) (c₁ a : Chain) (realm : Pubkey) (m : UInt64) : Prop :=
  ∃ (b : Chain) (w : Pubkey) (fs gs : List TxEntry), HistoryPath (JoinedStep inc gov) c₁ fs b ∧
    HistoryPath (JoinedStep inc gov) b gs a ∧ IsGovProposal b gov.progId w ∧ (govProposalAt b w).passed ≠ 0 ∧
    (govProposalAt b w).actionKind = SET_WEIGHT ∧ (govProposalAt b w).realm = realm ∧
    (govProposalAt b w).proposalId = m

theorem NotAdd.on {inc gov : Deployment} {c₁ a a' : Chain} {realm : Pubkey} {m : UInt64} {es : List TxEntry}
    (h : NotAdd inc gov c₁ a realm m) (path : HistoryPath (JoinedStep inc gov) a es a') :
    NotAdd inc gov c₁ a' realm m := by
  obtain ⟨b, w, fs, gs, before, after, rest⟩ := h
  exact ⟨b, w, fs, _, before, path_append after path, rest⟩

/-- A `VetoAdd` of `k` needs the number that `k` waits for to be that of a new target. So none succeeds while `k` waits
for a weight. -/
theorem no_vetoAdd {inc gov : Deployment} {c₁ a b : Chain} {e : TxEntry} {cfg k realm : Pubkey}
    (onChain : Percolator.Governance.Audit.OnChain gov c₁) (same : inc.entrypoint = entry)
    (step : EntryStep inc a e b) (cfgRealm : (configAt a cfg).govRealm = realm)
    (cfgGov : (configAt a cfg).govProgram = gov.progId) (mine : (targetNow a k).cfg = cfg)
    (number : (targetNow a k).pendingActivateEpoch = 0 ∨
      NotAdd inc gov c₁ a realm (targetNow a k).pendingPropId) : ¬VetoesTarget k e := by
  intro ⟨ms, sg, ix, calls, is, byte, third⟩
  subst is
  refine ours_cases_at (P := fun x _ => x = a → False) same step
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl
  case refine_12 =>
    intro d metas data _ ok at_
    obtain ⟨-, length, -, vetoed, pending, -⟩ := vetoAdd_onlyIf d ok
    obtain ⟨-, -, owner, size, live, magic, realm_, passed, kind, -, -⟩ := vetoed
    obtain ⟨-, -, tcfg, soon, id, -⟩ := pending
    have key : d.target.key = k := by
      subst metas
      rw [List.getElem?_eq_getElem (show 2 < d.metas.length by omega)] at third
      exact Option.some.inj third
    have target : d.target.before = targetNow a k := by
      show IncentiveTarget.readBytes (d.c.acctOrEmpty d.target.key).data = _
      rw [at_, key]
      rfl
    have config : d.cfg.key = cfg := by rw [← tcfg, target]; exact mine
    have before : d.cfg.before = configAt a cfg := by
      show IncentiveConfig.readBytes (d.c.acctOrEmpty d.cfg.key).data = _
      rw [at_, config]
      rfl
    have prop : d.prop.before = govProposalAt a d.prop.key := by
      show GovProposal.readBytes (d.c.acctOrEmpty d.prop.key).data = _
      rw [at_]
      rfl
    have account : d.prop.old = a.acctOrEmpty d.prop.key := reads_at d at_ _
    rw [before, cfgGov, account] at owner
    rw [account] at size live
    rw [prop] at magic realm_ kind passed id
    rw [before, cfgRealm] at realm_
    rw [target] at soon id
    rcases number with zero | ⟨x, w, fs, gs, seen, later, isW, passedW, kindW, realmW, numberW⟩
    · rw [zero] at soon
      exact Nat.not_lt_zero _ soon
    obtain ⟨⟨_, incSeen⟩, ⟨_, govSeen⟩⟩ := joinedSees seen
    obtain ⟨_, ⟨_, govLater⟩⟩ := joinedSees later
    have keeps := keepsAlong gov (onChain_after onChain govSeen) govLater
    have isV : IsGovProposal a gov.progId d.prop.key := ⟨live, owner, size, magic⟩
    obtain ⟨one, sameW⟩ := keeps.oneProposalPerNumber w d.prop.key isW isV (realmW.trans realm_.symm)
      (numberW.trans id)
    have kinds : (govProposalAt a d.prop.key).actionKind = (govProposalAt x w).actionKind := by rw [sameW.same]
    rw [kind, kindW] at kinds
    exact absurd kinds (by decide)
  all_goals
    intro d _ data _ _ _
    have := d.opcode.2
    rw [data, byte] at this
    exact absurd this (by decide)

theorem vetoStopsWeight : VetoStopsWeight := by
  intro inc gov d₁ between d veto names sameCfg sameProp vetoed sameTarget soon three one distinct writable
    targetWritable
  obtain ⟨reached, onChain, run, path, program⟩ := veto
  replace vetoed : (govProposalAt d.c d₁.prop.key).passed = 2 := sameProp ▸ vetoed
  by_cases dropped : Dropped d₁.prop.before.proposalId (targetNow d.c d₁.target.key).pendingPropId
      (targetNow d.c d₁.target.key).pendingActivateEpoch
  · exact .inr dropped
  left
  obtain ⟨cpi, linked, returns, policy, unlinked, ok, after, stepped⟩ := joined_ran reached.1 run
  let d' : ApplyWeight := withCallees d₁ cpi linked returns policy unlinked
  have program₁ : d'.pid = inc.progId := stepped.1
  have start : From inc gov d₁.c d₁.cfg.key d₁.prop.key d₁.prop.before.proposalId SET_WEIGHT :=
    ⟨reached, onChain, weight_used (d := d') ok program₁ names⟩
  have applies : Applies inc d₁.c d₁.committed d₁.cfg.key d₁.prop.key d₁.prop.before :=
    after ▸ applyWeight_applies (d := d') stepped ok reached.2.1
  have notVeto : SET_WEIGHT ≠ Percolator.GovernanceModule.VETO := by decide
  have first : JoinedStep inc gov d₁.c (.ours d₁.metas d₁.sg d₁.ix d₁.calls) d₁.committed := run.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, len, started, -, -, -, -, -, record₁, mine₁, named₁, -⟩ :=
    applyWeight_onlyIf d' ok
  obtain ⟨-, -, activate, targetEq, -, -, -, tdata, -⟩ := applyWeight_weight d' ok
  have written : targetNow d₁.committed d₁.target.key = d'.target.after := by
    rw [← after]
    unfold targetNow
    rw [show d'.committed.acctOrEmpty d₁.target.key = _ from now_data ok tdata]
    rfl
  let k := d₁.target.key
  let cfg := d₁.cfg.key
  let realm := (govProposalAt d₁.c d₁.prop.key).realm
  let A := (targetNow d₁.committed k).pendingActivateEpoch
  let Q : Chain → ByteArray → Prop := fun a data =>
    let t := IncentiveTarget.readBytes data
    t.cfg = cfg ∧
    (t.pendingPropId = d₁.prop.before.proposalId →
      t.pendingActivateEpoch = A ∨ (t.pendingActivateEpoch = 0 ∧ t.pendingPropId = 0)) ∧
    (t.pendingActivateEpoch = 0 ∨ NotAdd inc gov d₁.c a realm t.pendingPropId)
  let I : Chain → Prop := fun a => TargetIn a inc.progId k ∧ Q a (a.acctOrEmpty k).data
  have carry : ∀ (a b : Chain) (es : List TxEntry) (data : ByteArray),
      HistoryPath (JoinedStep inc gov) a es b → Q a data → Q b data := fun a b es data p h =>
    ⟨h.1, h.2.1, h.2.2.imp id fun n => n.on p⟩
  have atStart : I d₁.committed := by
    obtain ⟨⟨_, incFirst⟩, _⟩ := joinedSees (HistoryPath.entry first (.nil _))
    have there : TargetIn d₁.committed inc.progId k := by
      have made := rec_written ok record₁ tdata (applyWeight_keeps d' ok).2
      have now : d'.committed.acctOrEmpty k = d'.target.new := now_data ok tdata
      rw [← after]
      refine ⟨made.2, ?_⟩
      rw [← program₁]
      exact made.1
    have t : targetNow d₁.committed k = d'.target.after := written
    refine ⟨there, ?_⟩
    change (targetNow d₁.committed k).cfg = cfg ∧
      ((targetNow d₁.committed k).pendingPropId = _ → (targetNow d₁.committed k).pendingActivateEpoch = A ∨ _) ∧
      ((targetNow d₁.committed k).pendingActivateEpoch = 0 ∨
        NotAdd inc gov d₁.c d₁.committed realm (targetNow d₁.committed k).pendingPropId)
    refine ⟨?_, fun _ => .inl rfl, .inr ?_⟩
    · rw [t, targetEq]
      exact mine₁
    · refine ⟨d₁.c, d₁.prop.key, [], _, .nil _, .entry first (.nil _), start.used.is, ?_, start.used.kind, rfl, ?_⟩
      · rw [start.used.passed]
        decide
      · rw [start.used.number, t, targetEq]
        rfl
  have holds : I d.c := by
    refine along (inc := inc) (gov := gov) I ?_ ?_ path atStart
    · intro a b e fs before early step _ here
      have onward := HistoryPath.entry step (.nil _)
      rcases step.sees with mine | row
      rotate_left
      · have kept := target_strangers row here.1
        refine ⟨kept.1, ?_⟩
        have data : (b.acctOrEmpty k).data = (a.acctOrEmpty k).data := (row.record here.1).2
        rw [data]
        exact carry _ _ _ _ onward here.2
      have whole : HistoryPath (JoinedStep inc gov) d₁.c (_ :: fs) a := .entry first before
      have later := start.later notVeto whole
      have fixed := later.fixed
      unfold Kept at fixed
      have cfgRealm : (configAt a cfg).govRealm = realm := by
        rw [fixed]
        exact start.used.realm.symm
      have cfgGov : (configAt a cfg).govProgram = gov.progId := by
        rw [fixed]
        exact start.used.names
      have notVetoed : ¬VetoesTarget k e :=
        no_vetoAdd onChain reached.1 mine cfgRealm cfgGov here.2.1 here.2.2.2
      have weight : ∀ d₂ : ApplyWeight, d₂.c = a → d₂.pid = inc.progId → d₂.ok → k = d₂.target.key →
          Q a d₂.target.old.data → Q a d₂.target.new.data := by
        intro d₂ at_ program₂ ok₂ key was
        obtain ⟨-, -, -, -, -, -, -, -, -, passed₂, canonical₂, unused₂, -, -, -, -, -, kind, -, -, -, tcfg, -⟩ :=
          applyWeight_onlyIf d₂ ok₂
        obtain ⟨-, -, -, after₂, -⟩ := applyWeight_weight d₂ ok₂
        have old : d₂.target.before = IncentiveTarget.readBytes d₂.target.old.data := rfl
        have new : d₂.target.after = IncentiveTarget.readBytes d₂.target.new.data := rfl
        have config : d₂.cfg.key = cfg := by rw [← tcfg, old]; exact was.1
        have cfgBefore : d₂.cfg.before = configAt a cfg := by
          show IncentiveConfig.readBytes (d₂.c.acctOrEmpty d₂.cfg.key).data = _
          rw [at_, config]
          rfl
        have prop : d₂.prop.before = govProposalAt a d₂.prop.key := by
          show GovProposal.readBytes (d₂.c.acctOrEmpty d₂.prop.key).data = _
          rw [at_]
          rfl
        have account : d₂.prop.old = a.acctOrEmpty d₂.prop.key := reads_at d₂ at_ _
        obtain ⟨owner, size, live, magic, realm₂, passed, early⟩ := passed₂
        rw [cfgBefore, cfgGov, account] at owner
        rw [account] at size live
        rw [prop] at magic realm₂ passed kind
        rw [cfgBefore, cfgRealm] at realm₂
        have isW : IsGovProposal a gov.progId d₂.prop.key := ⟨live, owner, size, magic⟩
        change Q a d₂.target.new.data
        unfold Q
        have mineNew : d₂.target.after.cfg = d₂.target.before.cfg := by rw [after₂]
        have idNew : d₂.target.after.pendingPropId = d₂.prop.before.proposalId := by rw [after₂]
        simp only [← new]
        rw [mineNew, idNew]
        refine ⟨was.1, fun number => ?_, .inr ⟨a, d₂.prop.key, _, [], whole, .nil _, isW, ?_, kind,
          realm₂, by rw [prop]⟩⟩
        · exfalso
          have p₂ : d₂.prop.key = d₁.prop.key := by
            refine later.only _ isW realm₂ ?_
            rw [← prop, start.used.number]
            exact number
          have mark : (a.acctOrEmpty d₂.applied.key).owner = systemProgId := by
            have := unused₂.1
            change (d₂.c.acctOrEmpty d₂.applied.key).owner = systemProgId at this
            rwa [at_] at this
          rw [cfgBefore, prop, p₂, show d₂.c.slot = a.slot by rw [at_]] at early
          refine no_second (q := d₁.prop.before) start notVeto applies rfl first before p₂ ?_ mark early
          have key : d₂.cfg.key = d₁.cfg.key := config
          rw [← key, ← program₂]
          exact canonical₂
        · rw [passed]
          decide
      have unweight : ∀ d₂ : VetoWeight, d₂.c = a → d₂.pid = inc.progId → d₂.ok → k = d₂.target.key →
          Q a d₂.target.old.data → Q a d₂.target.new.data := by
        intro d₂ _ _ ok₂ _ was
        obtain ⟨after₂, -⟩ := vetoWeight_effect d₂ ok₂
        have new : d₂.target.after = IncentiveTarget.readBytes d₂.target.new.data := rfl
        change Q a d₂.target.new.data
        unfold Q
        simp only [← new, after₂]
        exact ⟨was.1, fun _ => .inr ⟨trivial, trivial⟩, .inl trivial⟩
      have waits : epochAt (configAt a cfg) a.slot < A.toNat := by
        rw [later.epoch]
        exact Nat.lt_of_le_of_lt (epochAt_mono _ early) soon
      have opened : ∀ d₂ : OpenPool, d₂.c = a → d₂.pid = inc.progId → d₂.ok → k = d₂.target.key →
          Q a d₂.target.old.data → Q a d₂.target.new.data := by
        intro d₂ at_ _ ok₂ _ was
        have settles := openPool_settles d₂ ok₂
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, targetCfg, -, -, -, -, epoch, -⟩ := openPool_onlyIf d₂ ok₂
        have new : d₂.target.after = IncentiveTarget.readBytes d₂.target.new.data := rfl
        have old : d₂.target.before = IncentiveTarget.readBytes d₂.target.old.data := rfl
        have config : d₂.cfg.key = cfg := by rw [← targetCfg, old]; exact was.1
        have cfgBefore : d₂.cfg.before = configAt a cfg := by
          show IncentiveConfig.readBytes (d₂.c.acctOrEmpty d₂.cfg.key).data = _
          rw [at_, config]
          rfl
        change Q a d₂.target.new.data
        unfold Q
        simp only [← new]
        by_cases due : d₂.Due
        · have mineNew : d₂.target.after.cfg = d₂.target.before.cfg := by rw [(settles.1 due).1]
          have idNew : d₂.target.after.pendingPropId = d₂.target.before.pendingPropId := by rw [(settles.1 due).1]
          have startNew : d₂.target.after.pendingActivateEpoch = 0 := by rw [(settles.1 due).1]
          rw [mineNew, idNew, startNew, old]
          refine ⟨was.1, fun number => .inr ⟨rfl, ?_⟩, .inl rfl⟩
          rcases was.2.1 number with atA | none
          · have reached_ := due.2
            rw [old, atA, epoch, cfgBefore, show d₂.c.slot = a.slot by rw [at_]] at reached_
            exact absurd reached_ (Nat.not_le.mpr waits)
          · exact none.2
        · rw [(settles.2.1 due).1, old]
          exact was
      have kept := step_lives (Q := Q a) inc reached.1 reached.2.1 a b e mine k notVetoed weight unweight opened
        here.1 here.2
      exact ⟨kept.1, carry _ _ _ _ onward kept.2⟩
    · intro a b gs p same here
      have data := same k here.1.1
      refine ⟨(target_quiet same here.1).1, ?_⟩
      rw [data]
      exact carry _ _ _ _ p here.2
  -- the veto finds it
  have later := start.later notVeto (.entry first path)
  have number : (targetNow d.c k).pendingPropId = d₁.prop.before.proposalId :=
    Decidable.byContradiction fun other => dropped (.inl other)
  have at_start : (targetNow d.c k).pendingActivateEpoch = A :=
    (holds.2.2.1 number).resolve_right fun none => dropped (.inr ⟨none.2, none.1⟩)
  have config : d.cfg.before = configAt d.c cfg := by
    show IncentiveConfig.readBytes (d.c.acctOrEmpty d.cfg.key).data = _
    rw [sameCfg]
    rfl
  have prop : d.prop.before = govProposalAt d.c d₁.prop.key := by
    show GovProposal.readBytes (d.c.acctOrEmpty d.prop.key).data = _
    rw [sameProp]
    rfl
  have account : d.prop.old = d.c.acctOrEmpty d₁.prop.key := by
    show d.c.acctOrEmpty d.prop.key = _
    rw [sameProp]
  have record : d.cfg.old = d.c.acctOrEmpty cfg := by
    show d.c.acctOrEmpty d.cfg.key = _
    rw [sameCfg]
  have target : d.target.before = targetNow d.c k := by
    show IncentiveTarget.readBytes (d.c.acctOrEmpty d.target.key).data = _
    rw [sameTarget]
    rfl
  have targetRecord : d.target.old = d.c.acctOrEmpty k := by
    show d.c.acctOrEmpty d.target.key = _
    rw [sameTarget]
  have kept := later.fixed
  unfold Kept at kept
  obtain ⟨live, owner, size, magic⟩ := later.prop
  obtain ⟨⟨_, incAll⟩, _⟩ := joinedSees (HistoryPath.entry first path)
  have now : Reached entry inc d.c := reached_after reached incAll
  have reserve : reserved (targetNow d.c k).activeWeight (targetNow d.c k).pendingWeight
      (targetNow d.c k).pendingActivateEpoch ≤ (configAt d.c cfg).weightReserve.toNat := by
    have most := (reserveExact inc d.c cfg now later.config).2.1 [k]
      ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun x listed => by
        rw [List.mem_singleton.mp listed]
        exact ⟨holds.1, holds.2.1⟩⟩
    simpa [heldBy, targetNow] using most
  refine (vetoWeight_whoCan d).mpr ⟨distinct, three, one, ?_, ?_, ?_⟩
  · refine ⟨writable, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [record, program]
      exact later.config
    · rw [account, config, owner, kept]
      exact start.used.names.symm
    · rw [account]
      exact size
    · rw [account]
      exact live
    · rw [prop]
      exact magic
    · rw [prop, config, kept, later.same.same]
      exact start.used.realm
    · rw [prop]
      exact vetoed
    · rw [prop, later.same.same]
      exact start.used.kind
    · rw [config, kept]
      exact len
    · rw [config, kept]
      exact Nat.le_trans started (slot_later incAll)
  · refine ⟨targetWritable, ?_, ?_, ?_, ?_, ?_⟩
    · rw [targetRecord, program]
      exact holds.1
    · rw [target, sameCfg]
      exact holds.2.1
    · rw [config, later.epoch, target, at_start]
      exact soon
    · rw [target, number, prop, later.same.same]
      rfl
    · rw [target, config]
      exact reserve
  · rw [sameTarget, prop]
    have keyAt : d₁.prop.before.targetKey = d₁.target.key := named₁.symm
    rw [later.same.same]
    exact keyAt.symm

/-! ### A new target -/

theorem vetoStopsAdd : VetoStopsAdd := by
  intro inc gov d₁ between d veto names sameCfg sameProp vetoed sameTarget samePayer soon four one distinct writable
    targetWritable payerWritable room
  obtain ⟨reached, onChain, run, path, program⟩ := veto
  replace vetoed : (govProposalAt d.c d₁.prop.key).passed = 2 := sameProp ▸ vetoed
  by_cases already : ∃ e ∈ between, VetoesTarget d₁.target.key e
  · exact .inr already
  left
  obtain ⟨cpi, linked, returns, policy, unlinked, ok, after, stepped⟩ := joined_ran reached.1 run
  let d' : AddTarget := withCallees d₁ cpi linked returns policy unlinked
  have program₁ : d'.pid = inc.progId := stepped.1
  have start : From inc gov d₁.c d₁.cfg.key d₁.prop.key d₁.prop.before.proposalId ADD_TARGET :=
    ⟨reached, onChain, target_used (d := d') ok program₁ names⟩
  have notVeto : ADD_TARGET ≠ Percolator.GovernanceModule.VETO := by decide
  have first : JoinedStep inc gov d₁.c (.ours d₁.metas d₁.sg d₁.ix d₁.calls) d₁.committed := run.2
  obtain ⟨-, -, -, -, -, -, -, -, record₁, -, -, rewarded₁, -, -, -, -, -, -, -, -, len, started, -⟩ :=
    addTarget_onlyIf d' ok
  obtain ⟨new, survives, marker, mine₁, named₁, -, -, active₁, pending₁, activate₁, number₁, payer₁, -⟩ :=
    addTarget_effect d' ok
  have written : targetNow d₁.committed d₁.target.key = d'.target.after := by
    rw [← after]
    unfold targetNow
    rw [show d'.committed.acctOrEmpty d₁.target.key = d'.target.new from (d'.after_survivor ok survives).symm]
    rfl
  let k := d₁.target.key
  let cfg := d₁.cfg.key
  let T := targetNow d₁.committed k
  let I : Chain → Prop := fun a => TargetIn a inc.progId k ∧ targetNow a k = T
  have atStart : I d₁.committed := by
    refine ⟨?_, rfl⟩
    have made := rec_new ok new survives marker
    rw [← after]
    refine ⟨made.2, ?_⟩
    rw [← program₁]
    exact made.1
  have schedule : epochAt d₁.cfg.before d.c.slot < T.pendingActivateEpoch.toNat := soon
  have holds : I d.c := by
    refine along (inc := inc) (gov := gov) I ?_ ?_ path atStart
    · intro a b e fs before early step listed here
      rcases step.sees with mine | row
      rotate_left
      · have kept := target_strangers row here.1
        exact ⟨kept.1, kept.2.trans here.2⟩
      have whole : HistoryPath (JoinedStep inc gov) d₁.c (_ :: fs) a := .entry first before
      have later := start.later notVeto whole
      have waits : epochAt (configAt a cfg) a.slot < T.pendingActivateEpoch.toNat := by
        rw [later.epoch]
        exact Nat.lt_of_le_of_lt (epochAt_mono _ early) schedule
      have notVetoed : ¬VetoesTarget k e := fun is => already ⟨e, listed, is⟩
      have tcfg : T.cfg = cfg := by
        unfold T k
        rw [written]
        exact mine₁
      have weight : ∀ d₂ : ApplyWeight, d₂.c = a → d₂.pid = inc.progId → d₂.ok → k = d₂.target.key →
          IncentiveTarget.readBytes d₂.target.old.data = T → IncentiveTarget.readBytes d₂.target.new.data = T := by
        intro d₂ at_ _ ok₂ _ was
        exfalso
        have allowed := applyWeight_onlyIf d₂ ok₂
        unfold ApplyWeight.Allowed at allowed
        have old : d₂.target.before = T := was
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, targetCfg, -, -, -, -, untouched⟩ :=
          allowed
        have config : d₂.cfg.key = cfg := by rw [← targetCfg, old, tcfg]
        have cfgBefore : d₂.cfg.before = configAt a cfg := by
          show IncentiveConfig.readBytes (d₂.c.acctOrEmpty d₂.cfg.key).data = _
          rw [at_, config]
          rfl
        have none : T.activeWeight = 0 := by
          unfold T k
          rw [written]
          exact active₁
        rw [old, cfgBefore, show d₂.c.slot = a.slot by rw [at_]] at untouched
        exact Nat.not_le.mpr waits (untouched none)
      have unweight : ∀ d₂ : VetoWeight, d₂.c = a → d₂.pid = inc.progId → d₂.ok → k = d₂.target.key →
          IncentiveTarget.readBytes d₂.target.old.data = T → IncentiveTarget.readBytes d₂.target.new.data = T := by
        intro d₂ at_ _ ok₂ _ was
        exfalso
        obtain ⟨-, -, -, vetoed₂, pending, -⟩ := vetoWeight_onlyIf d₂ ok₂
        obtain ⟨-, -, owner, size, live, magic, realm, -, kind, -, -⟩ := vetoed₂
        obtain ⟨-, -, targetCfg, -, id, -⟩ := pending
        have old : d₂.target.before = T := was
        have config : d₂.cfg.key = cfg := by rw [← targetCfg, old, tcfg]
        have cfgBefore : d₂.cfg.before = configAt a cfg := by
          show IncentiveConfig.readBytes (d₂.c.acctOrEmpty d₂.cfg.key).data = _
          rw [at_, config]
          rfl
        have prop : d₂.prop.before = govProposalAt a d₂.prop.key := by
          show GovProposal.readBytes (d₂.c.acctOrEmpty d₂.prop.key).data = _
          rw [at_]
          rfl
        have account : d₂.prop.old = a.acctOrEmpty d₂.prop.key := reads_at d₂ at_ _
        have fixed := later.fixed
        unfold Kept at fixed
        have cfgRealm : (configAt a cfg).govRealm = (govProposalAt d₁.c d₁.prop.key).realm := by
          rw [fixed]
          exact start.used.realm.symm
        have cfgGov : (configAt a cfg).govProgram = gov.progId := by
          rw [fixed]
          exact start.used.names
        rw [cfgBefore, cfgGov, account] at owner
        rw [account] at size live
        rw [prop] at magic realm kind id
        rw [cfgBefore, cfgRealm] at realm
        have isW : IsGovProposal a gov.progId d₂.prop.key := ⟨live, owner, size, magic⟩
        have number : T.pendingPropId = d₁.prop.before.proposalId := by
          unfold T k
          rw [written]
          exact number₁
        have p₂ : d₂.prop.key = d₁.prop.key := by
          refine later.only _ isW realm ?_
          rw [start.used.number, ← number, ← old]
          exact id.symm
        rw [p₂, later.same.same] at kind
        have addKind := start.used.kind
        rw [addKind] at kind
        exact absurd kind (by decide)
      have opened : ∀ d₂ : OpenPool, d₂.c = a → d₂.pid = inc.progId → d₂.ok → k = d₂.target.key →
          IncentiveTarget.readBytes d₂.target.old.data = T → IncentiveTarget.readBytes d₂.target.new.data = T := by
        intro d₂ at_ _ ok₂ _ was
        have old : d₂.target.before = T := was
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, targetCfg, -, -, -, -, epoch, -⟩ := openPool_onlyIf d₂ ok₂
        have config : d₂.cfg.key = cfg := by rw [← targetCfg, old, tcfg]
        have cfgBefore : d₂.cfg.before = configAt a cfg := by
          show IncentiveConfig.readBytes (d₂.c.acctOrEmpty d₂.cfg.key).data = _
          rw [at_, config]
          rfl
        have notDue : ¬d₂.Due := by
          intro due
          have reached_ := due.2
          rw [old, epoch, cfgBefore, show d₂.c.slot = a.slot by rw [at_]] at reached_
          exact Nat.not_le.mpr waits reached_
        show d₂.target.after = T
        rw [((openPool_settles d₂ ok₂).2.1 notDue).1, old]
      have kept := step_lives (Q := fun data => IncentiveTarget.readBytes data = T) inc reached.1 reached.2.1 a b e
        mine k notVetoed weight unweight opened here.1 here.2
      exact ⟨kept.1, kept.2⟩
    · intro a b _ _ same here
      have kept := target_quiet same here.1
      exact ⟨kept.1, kept.2.trans here.2⟩
  -- the veto finds it
  have later := start.later notVeto (.entry first path)
  have config : d.cfg.before = configAt d.c cfg := by
    show IncentiveConfig.readBytes (d.c.acctOrEmpty d.cfg.key).data = _
    rw [sameCfg]
    rfl
  have prop : d.prop.before = govProposalAt d.c d₁.prop.key := by
    show GovProposal.readBytes (d.c.acctOrEmpty d.prop.key).data = _
    rw [sameProp]
    rfl
  have account : d.prop.old = d.c.acctOrEmpty d₁.prop.key := by
    show d.c.acctOrEmpty d.prop.key = _
    rw [sameProp]
  have record : d.cfg.old = d.c.acctOrEmpty cfg := by
    show d.c.acctOrEmpty d.cfg.key = _
    rw [sameCfg]
  have target : d.target.before = T := by
    show IncentiveTarget.readBytes (d.c.acctOrEmpty d.target.key).data = _
    rw [sameTarget]
    exact holds.2
  have targetRecord : d.target.old = d.c.acctOrEmpty k := by
    show d.c.acctOrEmpty d.target.key = _
    rw [sameTarget]
  have T_cfg : T.cfg = cfg := by
    unfold T k
    rw [written]
    exact mine₁
  have T_named : T.targetKey = d₁.prop.before.targetKey := by
    unfold T k
    rw [written, named₁]
    exact rewarded₁
  have T_none : T.activeWeight = 0 := by
    unfold T k
    rw [written]
    exact active₁
  have T_number : T.pendingPropId = d₁.prop.before.proposalId := by
    unfold T k
    rw [written]
    exact number₁
  have T_payer : T.payer = d₁.payer.key := by
    unfold T k
    rw [written]
    exact payer₁
  have kept := later.fixed
  unfold Kept at kept
  obtain ⟨live, owner, size, magic⟩ := later.prop
  obtain ⟨⟨_, incAll⟩, _⟩ := joinedSees (HistoryPath.entry first path)
  have now : Reached entry inc d.c := reached_after reached incAll
  have listed : TargetsOf d.c inc.progId cfg [k] :=
    ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun x here => by
      rw [List.mem_singleton.mp here]
      refine ⟨holds.1, ?_⟩
      show (targetNow d.c k).cfg = cfg
      rw [holds.2, T_cfg]⟩
  have reserve : reserved T.activeWeight T.pendingWeight T.pendingActivateEpoch ≤
      (configAt d.c cfg).weightReserve.toNat := by
    have most := (reserveExact inc d.c cfg now later.config).2.1 [k] listed
    have same : (IncentiveTarget.readBytes (d.c.acctOrEmpty k).data) = T := holds.2
    simpa [heldBy, same] using most
  have counted : 0 < (configAt d.c cfg).targetCount.toNat := by
    have inv := epochInv_of_reached inc d.c now
    have most := inv.counted cfg (.inl later.config.2) [k] listed.1
    have one_ : cnt inc.progId d.c cfg k = 1 :=
      cnt_of holds.1.2 (show (targetNow d.c k).cfg = cfg by rw [holds.2, T_cfg])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_] at most
    exact most
  refine (vetoAdd_whoCan d).mpr ⟨distinct, four, one, ?_, ?_, ?_, ?_, ?_, ?_, payerWritable, room⟩
  · refine ⟨writable, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [record, program]
      exact later.config
    · rw [account, config, owner, kept]
      exact start.used.names.symm
    · rw [account]
      exact size
    · rw [account]
      exact live
    · rw [prop]
      exact magic
    · rw [prop, config, kept, later.same.same]
      exact start.used.realm
    · rw [prop]
      exact vetoed
    · rw [prop, later.same.same]
      exact start.used.kind
    · rw [config, kept]
      exact len
    · rw [config, kept]
      exact Nat.le_trans started (slot_later incAll)
  · refine ⟨targetWritable, ?_, ?_, ?_, ?_, ?_⟩
    · rw [targetRecord, program]
      exact holds.1
    · rw [target, sameCfg]
      exact T_cfg
    · rw [config, later.epoch, target]
      exact schedule
    · rw [target, prop, later.same.same]
      exact T_number
    · rw [target, config]
      exact reserve
  · rw [target, prop, later.same.same]
    exact T_named
  · rw [target]
    exact T_none
  · rw [config]
    exact counted
  · rw [target, samePayer]
    exact T_payer.symm

#print axioms vetoedNeverApplied
#print axioms vetoStopsRate
#print axioms vetoStopsWeight
#print axioms vetoStopsAdd

end Percolator.Incentives
