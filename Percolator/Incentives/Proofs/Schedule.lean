import Percolator.Incentives.Proofs.EpochOps

/-!
# Percolator.Incentives.Proofs.Schedule

No instruction changes what an active distributor was started with.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- All of a config but the rate fields and the two target counts is as it was. -/
def Kept (a b : IncentiveConfig) : Prop :=
  b = { a with activeMintBps := b.activeMintBps, pendingMintBps := b.pendingMintBps,
               pendingMintActivateEpoch := b.pendingMintActivateEpoch, pendingMintPropId := b.pendingMintPropId,
               targetCount := b.targetCount, weightReserve := b.weightReserve }

theorem Kept.refl (a : IncentiveConfig) : Kept a a := rfl

theorem Kept.trans {a b c : IncentiveConfig} (first : Kept a b) (then_ : Kept b c) : Kept a c := by
  unfold Kept at *
  rw [then_, first]

/-- The pending rate is as it was. -/
def SamePending (a b : IncentiveConfig) : Prop :=
  b.pendingMintBps = a.pendingMintBps ∧ b.pendingMintActivateEpoch = a.pendingMintActivateEpoch ∧
  b.pendingMintPropId = a.pendingMintPropId

/-- What one instruction has to show for one account. `Rel` is one more thing that holds of the config before and after:
any relation that holds whenever the pending rate is as it was, and that the two ops which write it have to show. -/
def Fixed (Rel : IncentiveConfig → IncentiveConfig → Prop) (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty k) pid IncentiveConfig.size CONFIG →
    IsRecord (c'.acctOrEmpty k) pid IncentiveConfig.size CONFIG ∧ Kept (configAt c k) (configAt c' k) ∧
    Rel (configAt c k) (configAt c' k)

variable {Rel : IncentiveConfig → IncentiveConfig → Prop} (hR : ∀ a b, SamePending a b → Rel a b)
include hR

section
variable {pid : Pubkey} {c c' : Chain} {k : Pubkey}

theorem fixed_lamports {l : UInt64} (only : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := l })
    (kept : (c.acctOrEmpty k).lamports ≠ 0 → l ≠ 0) : Fixed Rel pid c c' k := by
  intro record
  unfold configAt IsRecord
  rw [only]
  exact ⟨⟨kept record.1, record.2⟩, Kept.refl _, hR _ _ ⟨rfl, rfl, rfl⟩⟩

theorem fixed_same (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Fixed Rel pid c c' k :=
  fixed_lamports hR (l := (c.acctOrEmpty k).lamports) same id

omit hR in
theorem fixed_size {n : Nat} (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ IncentiveConfig.size.toNat) :
    Fixed Rel pid c c' k := fun record => absurd (size.symm.trans record.2.2.1) other

end

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {i : Fin n} {R : Type}
  {read : ByteArray → R}

omit hR in
theorem fixed_record {size : UInt64} {tag : UInt32} (record : IsRecord (d.account i read).old d.pid size tag)
    (other : size.toNat ≠ IncentiveConfig.size.toNat) : Fixed Rel d.pid d.c d.committed (d.account i read).key :=
  fixed_size record.2.2.1 other

omit hR in
/-- A config that is not active yet, or not a config yet. -/
theorem fixed_inactive {size : UInt64} {tag : UInt32} (record : IsRecord (d.account i read).old d.pid size tag)
    (other : tag ≠ CONFIG) : Fixed Rel d.pid d.c d.committed (d.account i read).key := fun active =>
  absurd (record.2.2.2.symm.trans active.2.2.2) other

omit hR in
theorem fixed_unused (program : d.pid ≠ systemProgId) (unused : Unused (d.account i read)) :
    Fixed Rel d.pid d.c d.committed (d.account i read).key :=
  fun record => absurd (record.2.1.symm.trans unused.1) program

theorem fixed_paid {amount : Nat} (paid : Paid (d.account i read) amount)
    (empty : 0 < amount → (d.account i read).old.data.size = 0) :
    Fixed Rel d.pid d.c d.committed (d.account i read).key := by
  by_cases none : amount = 0
  · refine fixed_same hR ?_
    obtain ⟨sum, only⟩ := paid
    have lamports : (d.account i read).committed.lamports = (d.account i read).old.lamports :=
      UInt64.toNat_inj.mp (by omega)
    rw [lamports] at only
    exact only
  · exact fixed_size (empty (Nat.pos_of_ne_zero none)) (by decide)

theorem fixed_gained (h : d.ok)
    (only : (d.account i read).new =
      { (d.account i read).old with lamports := (d.account i read).new.lamports })
    (more : (d.account i read).old.lamports.toNat ≤ (d.account i read).new.lamports.toNat) :
    Fixed Rel d.pid d.c d.committed (d.account i read).key := by
  by_cases kept : (d.account i read).new.lamports = 0
  · intro record
    refine absurd (UInt64.toNat_inj.mp ?_) record.1
    have z : (d.account i read).new.lamports.toNat = 0 := by rw [kept]; rfl
    show (d.account i read).old.lamports.toNat = 0
    omega
  · have now : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
      (d.after_survivor h kept).symm
    exact fixed_lamports hR (now.trans only) fun _ => kept

omit hR in
/-- A config that is written: it keeps its tag and what it was started with. -/
theorem fixed_written (h : d.ok) (only : (d.account i read).OnlyDataChanges)
    (marker : byteArrayReadU32 (d.account i read).new.data 0 = CONFIG)
    (fields : Kept (IncentiveConfig.readBytes (d.account i read).old.data)
      (IncentiveConfig.readBytes (d.account i read).new.data) ∧
      Rel (IncentiveConfig.readBytes (d.account i read).old.data)
        (IncentiveConfig.readBytes (d.account i read).new.data)) :
    Fixed Rel d.pid d.c d.committed (d.account i read).key := by
  intro record
  have now := now_data h only
  unfold configAt IsRecord
  rw [now]
  have owner : (d.account i read).new.owner = (d.account i read).old.owner := congrArg (·.owner) only.2.1
  have lamports : (d.account i read).new.lamports = (d.account i read).old.lamports :=
    congrArg (·.lamports) only.2.1
  refine ⟨⟨?_, ?_, only.2.2.trans record.2.2.1, marker⟩, fields⟩
  · rw [lamports]
    exact record.1
  · rw [owner]
    exact record.2.1

theorem fixed_rest {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (out : k ∉ keys) :
    Fixed Rel d.pid d.c d.committed k := fixed_same hR (only k out)

end

/-! ### The fourteen ops -/

theorem init_fixed (d : Init) (h : d.ok) (k : Pubkey) : Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, only⟩ := init_effect d h
  by_cases cfg : k = d.cfg.key
  · subst cfg
    obtain ⟨-, -, -, -, -, record, -⟩ := init_onlyIf d h
    exact fixed_inactive record (by decide)
  · exact fixed_rest hR only (by simpa using cfg)

theorem openPool_fixed (d : OpenPool) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨new, -, -, -, -, -, -, -, -, paid, only⟩ := openPool_effect d h
  obtain ⟨-, -, -, -, -, -, -, -, -, record, targetRecord, -⟩ := openPool_onlyIf d h
  obtain ⟨-, -, -, -, -, -, cfgData, -⟩ := openPool_both d h
  by_cases config : k = d.cfg.key
  · subst config
    refine fixed_written h cfgData (openPool_keeps d h).1 ⟨?_, ?_⟩
    · change Kept d.cfg.before d.cfg.after
      rw [(openPool_target_names d h).2.2]
      rfl
    · change Rel d.cfg.before d.cfg.after
      refine hR _ _ ?_
      rw [(openPool_target_names d h).2.2]
      exact ⟨rfl, rfl, rfl⟩
  by_cases ofTarget : k = d.target.key
  · subst ofTarget
    exact fixed_record targetRecord (by decide)
  by_cases pool : k = d.pool.key
  · subst pool
    exact fixed_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact fixed_paid hR paid (openPool_payer d h)
  exact fixed_rest hR only (by simp [config, ofTarget, pool, payer])

theorem submit_fixed (d : Submit) (h : d.ok) (k : Pubkey) : Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, ⟨-, poolRecord, -⟩, ready, -⟩ := submit_onlyIf d h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, only⟩ := submit_scores d h
  by_cases pool : k = d.pool.key
  · subst pool
    exact fixed_record poolRecord (by decide)
  by_cases chk : k = d.chk.key
  · subst chk
    exact fixed_record ready.1 (by decide)
  exact fixed_rest hR only (by simp [pool, chk])

theorem claim_fixed (d : Claim) (h : d.ok) (k : Pubkey) : Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, poolRecord, chkRecord, -, -, -, -, -, -, -, -⟩,
      -, -, -, -, -⟩ := claim_onlyIf d h
  obtain ⟨-, -, -, -, -, -, only⟩ := claim_effect d h
  by_cases pool : k = d.pool.key
  · subst pool
    exact fixed_record poolRecord (by decide)
  by_cases chk : k = d.chk.key
  · subst chk
    exact fixed_record chkRecord (by decide)
  have sizes := claim_token_sizes_before d h
  by_cases mint : k = d.mint.key
  · subst mint
    exact fixed_size sizes.1 (by decide)
  by_cases dest : k = d.dest.key
  · subst dest
    exact fixed_size sizes.2 (by decide)
  exact fixed_rest hR only (by simp [pool, chk, mint, dest])

theorem applyRate_fixed (d : ApplyRate) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey)
    (rate : k = d.cfg.key → Rel d.cfg.before d.cfg.after) :
    Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨new, -⟩ := applyRate_marks d h
  obtain ⟨-, -, -, cfgAfter, cfgData, paid, only⟩ := applyRate_rate d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := applyRate_onlyIf d h
  by_cases config : k = d.cfg.key
  · subst config
    refine fixed_written h cfgData (applyRate_keeps d h) ⟨?_, ?_⟩
    · change Kept d.cfg.before d.cfg.after
      rw [cfgAfter]
      rfl
    · exact rate rfl
  by_cases mark : k = d.applied.key
  · subst mark
    exact fixed_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact fixed_paid hR paid (applyRate_payer d h)
  exact fixed_rest hR only (by simp [config, mark, payer])

theorem addFirst_fixed (d : AddFirst) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, record, -⟩ := addFirst_onlyIf d h
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := addFirst_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact fixed_inactive record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact fixed_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact fixed_paid hR paid (addFirst_payer d h)
  exact fixed_rest hR only (by simp [config, target, payer])

theorem closeCheckpoint_fixed (d : CloseCheckpoint) (h : d.ok) (k : Pubkey) : Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨-, sum, paid, only⟩ := closeCheckpoint_effect d h
  obtain ⟨-, -, -, -, -, -, -, record, -⟩ := closeCheckpoint_onlyIf d h
  by_cases chk : k = d.chk.key
  · subst chk
    exact fixed_record record (by decide)
  by_cases owner : k = d.owner.key
  · subst owner
    exact fixed_gained hR h paid (show d.owner.old.lamports.toNat ≤ d.owner.new.lamports.toNat by omega)
  exact fixed_rest hR only (by simp [chk, owner])

theorem closeApplied_fixed (d : CloseApplied) (h : d.ok) (k : Pubkey) : Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨-, sum, paid, only⟩ := closeApplied_effect d h
  obtain ⟨-, -, -, -, -, record, -⟩ := closeApplied_onlyIf d h
  by_cases applied : k = d.applied.key
  · subst applied
    exact fixed_record record (by decide)
  by_cases payer : k = d.payer.key
  · subst payer
    exact fixed_gained hR h paid (show d.payer.old.lamports.toNat ≤ d.payer.new.lamports.toNat by omega)
  exact fixed_rest hR only (by simp [applied, payer])

theorem vetoRate_fixed (d : VetoRate) (h : d.ok) (k : Pubkey)
    (rate : k = d.cfg.key → Rel d.cfg.before d.cfg.after) : Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, -⟩ := vetoRate_onlyIf d h
  obtain ⟨cfgAfter, cfgData, only⟩ := vetoRate_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    refine fixed_written h cfgData (vetoRate_keeps d h) ⟨?_, ?_⟩
    · change Kept d.cfg.before d.cfg.after
      rw [cfgAfter]
      rfl
    · exact rate rfl
  exact fixed_rest hR only (by simpa using config)

theorem addTarget_fixed (d : AddTarget) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := addTarget_onlyIf d h
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, cfgAfter, cfgData, paid, only⟩ := addTarget_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    refine fixed_written h cfgData (addTarget_keeps d h) ⟨?_, ?_⟩
    · change Kept d.cfg.before d.cfg.after
      rw [cfgAfter]
      rfl
    · change Rel d.cfg.before d.cfg.after
      refine hR _ _ ?_
      rw [cfgAfter]
      exact ⟨rfl, rfl, rfl⟩
  by_cases target : k = d.target.key
  · subst target
    exact fixed_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact fixed_paid hR paid (addTarget_payer d h)
  exact fixed_rest hR only (by simp [config, target, payer])

theorem vetoWeight_fixed (d : VetoWeight) (h : d.ok) (k : Pubkey) : Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, -⟩, -⟩ := vetoWeight_onlyIf d h
  obtain ⟨-, -, cfgAfter, cfgData, -, only⟩ := vetoWeight_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    refine fixed_written h cfgData (vetoWeight_keeps d h).1 ⟨?_, ?_⟩
    · change Kept d.cfg.before d.cfg.after
      rw [cfgAfter]
      rfl
    · change Rel d.cfg.before d.cfg.after
      refine hR _ _ ?_
      rw [cfgAfter]
      exact ⟨rfl, rfl, rfl⟩
  by_cases target : k = d.target.key
  · subst target
    exact fixed_record targetRecord (by decide)
  exact fixed_rest hR only (by simp [config, target])

theorem vetoAdd_fixed (d : VetoAdd) (h : d.ok) (k : Pubkey) : Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, -⟩, -⟩ := vetoAdd_onlyIf d h
  obtain ⟨-, sum, paid, -, -, cfgAfter, cfgData, only⟩ := vetoAdd_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    refine fixed_written h cfgData (vetoAdd_keeps d h) ⟨?_, ?_⟩
    · change Kept d.cfg.before d.cfg.after
      rw [cfgAfter]
      rfl
    · change Rel d.cfg.before d.cfg.after
      refine hR _ _ ?_
      rw [cfgAfter]
      exact ⟨rfl, rfl, rfl⟩
  by_cases target : k = d.target.key
  · subst target
    exact fixed_record targetRecord (by decide)
  by_cases payer : k = d.payer.key
  · subst payer
    exact fixed_gained hR h paid (show d.payer.old.lamports.toNat ≤ d.payer.new.lamports.toNat by omega)
  exact fixed_rest hR only (by simp [config, target, payer])

theorem applyWeight_fixed (d : ApplyWeight) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨new, -⟩ := applyWeight_marks d h
  obtain ⟨-, -, -, -, -, cfgAfter, cfgData, -, paid, only⟩ := applyWeight_weight d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, -, -, -, -, -, -, -, -, targetRecord, -⟩ := applyWeight_onlyIf d h
  by_cases config : k = d.cfg.key
  · subst config
    refine fixed_written h cfgData (applyWeight_keeps d h).1 ⟨?_, ?_⟩
    · change Kept d.cfg.before d.cfg.after
      rw [cfgAfter]
      rfl
    · change Rel d.cfg.before d.cfg.after
      refine hR _ _ ?_
      rw [cfgAfter]
      exact ⟨rfl, rfl, rfl⟩
  by_cases mark : k = d.applied.key
  · subst mark
    exact fixed_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact fixed_paid hR paid (applyWeight_payer d h)
  by_cases target : k = d.target.key
  · subst target
    exact fixed_record targetRecord (by decide)
  exact fixed_rest hR only (by simp [config, mark, payer, target])

theorem openCheckpoint_fixed (d : OpenCheckpoint) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Fixed Rel d.pid d.c d.committed k := by
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := openCheckpoint_effect d h
  by_cases chk : k = d.chk.key
  · subst chk
    exact fixed_unused program new.1
  by_cases owner : k = d.owner.key
  · subst owner
    exact fixed_paid hR paid (openCheckpoint_payer d h)
  exact fixed_rest hR only (by simp [chk, owner])

theorem step_fixed (dep : Deployment) (same : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    (c c' : Chain) (e : TxEntry) (step : EntryStep dep c e c') (k : Pubkey)
    (applied : ∀ d : ApplyRate, d.c = c → d.pid = dep.progId → d.ok → k = d.cfg.key → Rel d.cfg.before d.cfg.after)
    (vetoed : ∀ d : VetoRate, d.c = c → d.pid = dep.progId → d.ok → k = d.cfg.key → Rel d.cfg.before d.cfg.after) :
    Fixed Rel dep.progId c c' k := by
  cases e with
  | ours ms sg ix calls =>
    refine ours_cases_at (P := fun a b =>
        (∀ d : ApplyRate, d.c = a → d.pid = dep.progId → d.ok → k = d.cfg.key → Rel d.cfg.before d.cfg.after) →
        (∀ d : VetoRate, d.c = a → d.pid = dep.progId → d.ok → k = d.cfg.key → Rel d.cfg.before d.cfg.after) →
        Fixed Rel dep.progId a b k) same step
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ applied vetoed <;>
      · intro d _ _ program ok applied vetoed
        have user : d.pid ≠ systemProgId := by
          rw [program]
          exact notSystem
        rw [← program]
        first
        | exact init_fixed hR d ok k
        | exact openPool_fixed hR d user ok k
        | exact submit_fixed hR d ok k
        | exact claim_fixed hR d ok k
        | exact applyRate_fixed hR d user ok k (applied d rfl program ok)
        | exact addFirst_fixed hR d user ok k
        | exact closeCheckpoint_fixed hR d ok k
        | exact closeApplied_fixed hR d ok k
        | exact vetoRate_fixed hR d ok k (vetoed d rfl program ok)
        | exact addTarget_fixed hR d user ok k
        | exact vetoWeight_fixed hR d ok k
        | exact vetoAdd_fixed hR d ok k
        | exact applyWeight_fixed hR d user ok k
        | exact openCheckpoint_fixed hR d user ok k
  | other p =>
    cases step with
    | other notOurs rules _ =>
      intro record
      cases had : c.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, had]) record.1
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        have mine : a.owner = dep.progId := old ▸ record.2.1
        obtain ⟨lam, more, now⟩ := rules.ownerRule k a had (fun same => notOurs (same.symm.trans mine))
        refine fixed_lamports hR (l := lam) ?_ (fun live zero => live (UInt64.toNat_inj.mp ?_)) record
        · rw [old]
          simp only [Chain.acctOrEmpty, now]
        · have z : lam.toNat = 0 := by rw [zero]; rfl
          rw [old]
          show a.lamports.toNat = 0
          omega

omit hR in
theorem scheduleFixed : ScheduleFixed := by
  intro dep c c' history k reached path record
  obtain ⟨same, notSystem, -⟩ := reached
  change IsRecord (c'.acctOrEmpty k) dep.progId IncentiveConfig.size CONFIG ∧ Kept (configAt c k) (configAt c' k)
  have any : ∀ a b, SamePending a b → (fun _ _ : IncentiveConfig => True) a b := fun _ _ _ => trivial
  induction path with
  | nil => exact ⟨record, Kept.refl _⟩
  | @entry a b _ e _ step _ ih =>
    have first := step_fixed any dep same notSystem a b e step k
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) record
    have then_ := ih first.1
    exact ⟨then_.1, first.2.1.trans then_.2⟩
  | @reap a _ _ _ ih =>
    have first : Fixed (fun _ _ => True) dep.progId a (reapZeroLamportAccounts a) k := by
      intro was
      refine fixed_same any ?_ was
      cases had : a.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, had]) was.1
      | some x =>
        have old : a.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, had]
        have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ was.1⟩
        rw [old]
        simp only [Chain.acctOrEmpty, kept]
    have then_ := ih (first record).1
    exact ⟨then_.1, (first record).2.1.trans then_.2⟩
  | @time a b _ _ _ accts _ ih =>
    have first : Fixed (fun _ _ => True) dep.progId a b k := fixed_same any (by simp only [Chain.acctOrEmpty, accts])
    have then_ := ih (first record).1
    exact ⟨then_.1, (first record).2.1.trans then_.2⟩

#print axioms scheduleFixed

end Percolator.Incentives
