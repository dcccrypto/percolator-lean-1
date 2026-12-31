import Percolator.Incentives.Proofs.Epoch
import Percolator.Incentives.Proofs.Schedule
import Percolator.Incentives.Proofs.Short

/-!
# Percolator.Incentives.Proofs.PastEpoch

From a reached state in epoch `e` of an active distributor, in every later state the pools of epoch `e` together
may mint, and have minted, at most what the schedule gives `e` at the rate in force in that earlier state.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

structure PastBound (dep : Deployment) (c : Chain) (cfg : Pubkey) (epoch : UInt64) (s : Chain) : Prop where
  reached : Reached entry dep s
  active : IsRecord (s.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG
  sched : SameSchedule (configAt c cfg) (configAt s cfg)
  ge : epoch.toNat ≤ epochNow s cfg
  rate : epochNow s cfg = epoch.toNat → rateIn (configAt s cfg) epoch.toNat = rateIn (configAt c cfg) epoch.toNat
  caps : ∀ L : List Pubkey, L.Nodup →
    (∀ k ∈ L, PoolIn s dep.progId k ∧ (poolAt s k).cfg = cfg ∧ (poolAt s k).epoch = epoch) →
    (L.map fun k => (poolAt s k).epochMintCap.toNat).sum ≤ budget (configAt c cfg) epoch.toNat

theorem kept_sameSchedule {a b : IncentiveConfig} (h : Kept a b) : SameSchedule a b := by
  have h_use := congrArg IncentiveConfig.initEpochMint h
  have h_use_1 := congrArg IncentiveConfig.rampStep h
  have h_use_2 := congrArg IncentiveConfig.terminalEpochMint h
  have h_use_3 := congrArg IncentiveConfig.epochLenSlots h
  have h_use_4 := congrArg IncentiveConfig.genesisSlot h
  simp_all only [SameSchedule, and_self]

theorem sameSchedule_trans {a b c : IncentiveConfig} (h1 : SameSchedule a b) (h2 : SameSchedule b c) :
    SameSchedule a c := by
  simp_all only [SameSchedule, and_self]

/-- A new pool created by a step is of the running epoch of its distributor. -/
def NewPoolRunning (pid : Pubkey) (a b : Chain) (k : Pubkey) : Prop :=
  IsPool pid b k → ¬ IsPool pid a k → (poolAt b k).epoch.toNat = epochNow a (poolAt b k).cfg

/-- The rate in force in the running epoch of an active distributor does not change in one step. -/
def RateKept (pid : Pubkey) (a b : Chain) (cfg : Pubkey) : Prop :=
  IsRecord (a.acctOrEmpty cfg) pid IncentiveConfig.size CONFIG →
    rateIn (configAt b cfg) (epochNow a cfg) = rateIn (configAt a cfg) (epochNow a cfg)

theorem step_slot (dep : Deployment) (_same : dep.entrypoint = entry) (a b : Chain) (e : TxEntry)
    (step : EntryStep dep a e b) : b.slot = a.slot := by
  have h_use :=
    EntryStep.casesOn (motive := fun _ b _ => b.slot = a.slot) step (fun _ _ _ _ _ _ _ => rfl)
      (fun _ _ clock => Eq.trans (congrArg Chain.slot clock) rfl)
  simp_all only

theorem newPool_sameData {pid : Pubkey} {a b : Chain} {k : Pubkey}
    (own : (b.acctOrEmpty k).owner = (a.acctOrEmpty k).owner)
    (data : (b.acctOrEmpty k).data = (a.acctOrEmpty k).data) : NewPoolRunning pid a b k := by
  intro _
  intro _
  simp_all only [IsPool, Rec, and_self, not_true_eq_false]

theorem newPool_size_after {pid : Pubkey} {a b : Chain} {k : Pubkey} {n : Nat}
    (size : (b.acctOrEmpty k).data.size = n) (ne : n ≠ EpochPool.size.toNat) : NewPoolRunning pid a b k := by
  intro _
  intro _
  subst size
  simp_all only [IsPool, Rec, false_and, and_false]

theorem newPool_owner_after {pid : Pubkey} {a b : Chain} {k : Pubkey}
    (own : (b.acctOrEmpty k).owner ≠ pid) : NewPoolRunning pid a b k := by
  intro _
  intro _
  simp_all only [ne_eq, IsPool, Rec, false_and]

theorem newPool_was {pid : Pubkey} {a b : Chain} {k : Pubkey}
    (was : IsPool pid a k) : NewPoolRunning pid a b k := by
  intro _
  intro _
  simp_all only

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {i : Fin n} {R : Type}
  {read : ByteArray → R}

theorem newPool_rest {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (out : k ∉ keys) :
    NewPoolRunning d.pid d.c d.committed k := by
  have h_use := only k out
  simp_all only [newPool_sameData]

theorem newPool_paid {amount : Nat} (paid : Paid (d.account i read) amount) :
    NewPoolRunning d.pid d.c d.committed (d.account i read).key := by
  have hown :
    (d.committed.acctOrEmpty (d.account i read).key).owner =
      (d.c.acctOrEmpty (d.account i read).key).owner :=
    by
    have h_use := congrArg (·.owner) paid.2
    simp_all only [Attempt.account]
    exact h_use
  have hdata :
    (d.committed.acctOrEmpty (d.account i read).key).data =
      (d.c.acctOrEmpty (d.account i read).key).data :=
    by
    have h_use := congrArg (·.data) paid.2
    simp_all only [Attempt.account]
    exact h_use
  have h_use : ∀ {x_0 : Pubkey}, NewPoolRunning x_0 d.c d.committed (d.account i read).key :=
    newPool_sameData hown hdata
  simp_all only

theorem newPool_gained (h : d.ok)
    (own : (d.account i read).new.owner = (d.account i read).old.owner)
    (data : (d.account i read).new.data = (d.account i read).old.data)
    (kept : (d.account i read).new.lamports ≠ 0) :
    NewPoolRunning d.pid d.c d.committed (d.account i read).key := by
  have hnow : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
    by
    have h_use := (d.after_survivor h kept).symm
    simp_all only [Attempt.account, Attempt.accountAt, ne_eq]
  simp_all only [Attempt.account, Attempt.accountAt, ne_eq, newPool_sameData]

theorem newPool_written_nonPool (h : d.ok) {size : UInt64} {tag : UInt32}
    (record : IsRecord (d.account i read).old d.pid size tag)
    (only : (d.account i read).OnlyDataChanges) (ne : size.toNat ≠ EpochPool.size.toNat) :
    NewPoolRunning d.pid d.c d.committed (d.account i read).key := by
  have hnow : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
    by
    have h_use := now_data h only
    simp_all only [ne_eq]
  have hsize : (d.committed.acctOrEmpty (d.account i read).key).data.size = size.toNat :=
    by
    have h_use := only.2.2
    have h_use_1 := record.2.2.1
    simp_all only [ne_eq]
  have h_use :
    ∀ {x_0 : Pubkey} {x_1 : Chain}, NewPoolRunning x_0 x_1 d.committed (d.account i read).key :=
    newPool_size_after hsize ne
  simp_all only [ne_eq]

theorem newPool_was_acc (record : IsRecord (d.account i read).old d.pid EpochPool.size POOL) :
    NewPoolRunning d.pid d.c d.committed (d.account i read).key := by
  intro _
  intro _
  simp_all only [IsRecord, Attempt.account, Attempt.accountAt, ne_eq, IsPool, Rec, and_self,
    not_true_eq_false]

theorem newPool_closed_acc (program : d.pid ≠ systemProgId)
    (own : (d.account i read).committed.owner = systemProgId) :
    NewPoolRunning d.pid d.c d.committed (d.account i read).key := by
  intro _
  intro _
  simp_all only [ne_eq, Attempt.account, Attempt.accountAt, IsPool, Rec, not_and, not_true_eq_false]

theorem newPool_new_nonPool {rent : RentSysvar} {size : UInt64}
    (new : New rent d.pid size (d.account i read)) (ne : size.toNat ≠ EpochPool.size.toNat) :
    NewPoolRunning d.pid d.c d.committed (d.account i read).key := by
  have hsize : (d.committed.acctOrEmpty (d.account i read).key).data.size = size.toNat :=
    by
    have h_use := new.2.2.1
    simp_all only [ne_eq]
    exact h_use
  have h_use :
    ∀ {x_0 : Pubkey} {x_1 : Chain}, NewPoolRunning x_0 x_1 d.committed (d.account i read).key :=
    newPool_size_after hsize ne
  simp_all only [ne_eq]

end

theorem rateKept_sameData {pid : Pubkey} {a b : Chain} {cfg : Pubkey}
    (data : (b.acctOrEmpty cfg).data = (a.acctOrEmpty cfg).data) : RateKept pid a b cfg := by
  intro _
  simp_all only [configAt]

theorem rateKept_size {pid : Pubkey} {a b : Chain} {cfg : Pubkey} {n : Nat}
    (size : (a.acctOrEmpty cfg).data.size = n) (ne : n ≠ IncentiveConfig.size.toNat) : RateKept pid a b cfg := by
  intro _
  subst size
  simp_all only [IsRecord, ne_eq, false_and, and_false]

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {i : Fin n} {R : Type}
  {read : ByteArray → R}

theorem rateKept_rest {keys : List Pubkey} (only : d.OnlyChanges keys) {cfg : Pubkey} (out : cfg ∉ keys) :
    RateKept d.pid d.c d.committed cfg := by
  have h_use := only cfg out
  simp_all only [rateKept_sameData]

theorem rateKept_paid {amount : Nat} (paid : Paid (d.account i read) amount) :
    RateKept d.pid d.c d.committed (d.account i read).key := by
  have hdata :
    (d.committed.acctOrEmpty (d.account i read).key).data =
      (d.c.acctOrEmpty (d.account i read).key).data :=
    by
    have h_use := congrArg (·.data) paid.2
    simp_all only [Attempt.account]
    exact h_use
  have h_use : ∀ {x_0 : Pubkey}, RateKept x_0 d.c d.committed (d.account i read).key :=
    rateKept_sameData hdata
  simp_all only

theorem rateKept_gained (h : d.ok)
    (data : (d.account i read).new.data = (d.account i read).old.data)
    (more : (d.account i read).old.lamports.toNat ≤ (d.account i read).new.lamports.toNat) :
    RateKept d.pid d.c d.committed (d.account i read).key := by
  intro _
  have h_use :
    ∀ {x_0 : Pubkey},
      (d.after.acctOrEmpty x_0).lamports ≠ 0 →
        d.after.acctOrEmpty x_0 = d.committed.acctOrEmpty x_0 :=
    d.after_survivor h
  rename_i a
  simp_all only [Attempt.account, Attempt.accountAt, IsRecord, ne_eq, configAt]
  obtain ⟨left, right⟩ := a
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  (grind [RateKept, IsRecord, Attempt.account, Attempt.accountAt, configAt, UInt64.toNat_inj])

theorem rateKept_record {size : UInt64} {tag : UInt32} (record : IsRecord (d.account i read).old d.pid size tag)
    (ne : size.toNat ≠ IncentiveConfig.size.toNat) :
    RateKept d.pid d.c d.committed (d.account i read).key := by
  intro _
  simp_all only [IsRecord, Attempt.account, Attempt.accountAt, ne_eq, not_false_eq_true, false_and,
    and_false]

theorem rateKept_inactive {size : UInt64} {tag : UInt32} (record : IsRecord (d.account i read).old d.pid size tag)
    (ne : tag ≠ CONFIG) :
    RateKept d.pid d.c d.committed (d.account i read).key := by
  intro _
  simp_all only [IsRecord, Attempt.account, Attempt.accountAt, ne_eq, not_false_eq_true, and_false]

theorem rateKept_unused (program : d.pid ≠ systemProgId) (unused : Unused (d.account i read)) :
    RateKept d.pid d.c d.committed (d.account i read).key := by
  intro _
  simp_all only [ne_eq, Unused, Attempt.account, Attempt.accountAt, ByteArray.size_eq_zero_iff,
    IsRecord, ByteArray.size_empty, not_true_eq_false]

theorem rateKept_written (h : d.ok) (only : (d.account i read).OnlyDataChanges)
    (fields : let a := IncentiveConfig.readBytes (d.account i read).old.data
      let b := IncentiveConfig.readBytes (d.account i read).new.data
      b.activeMintBps = a.activeMintBps ∧ b.pendingMintBps = a.pendingMintBps ∧
      b.pendingMintActivateEpoch = a.pendingMintActivateEpoch) :
    RateKept d.pid d.c d.committed (d.account i read).key := by
  intro _
  have hnow : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
    by
    have h_use := now_data h only
    simp_all only
  simp_all only [rateIn, configAt]
  obtain ⟨left, right⟩ := fields
  obtain ⟨left_1, right⟩ := right
  rfl

end

theorem dispatch2 {α : Type} [DecidableEq α] {P : α → Prop} {a b x : α}
    (ha : P a) (hb : P b) (hrest : x ≠ a → x ≠ b → P x) : P x := by
  have h_use := if h1 : x = a then h1 ▸ ha else if h2 : x = b then h2 ▸ hb else hrest h1 h2
  simp_all only [ne_eq, implies_true]

theorem dispatch3 {α : Type} [DecidableEq α] {P : α → Prop} {a b c x : α}
    (ha : P a) (hb : P b) (hc : P c)
    (hrest : x ≠ a → x ≠ b → x ≠ c → P x) : P x := by
  have h_use :=
    if h1 : x = a then h1 ▸ ha
    else if h2 : x = b then h2 ▸ hb else if h3 : x = c then h3 ▸ hc else hrest h1 h2 h3
  simp_all only [ne_eq, implies_true]

theorem dispatch4 {α : Type} [DecidableEq α] {P : α → Prop} {a b c d x : α}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hrest : x ≠ a → x ≠ b → x ≠ c → x ≠ d → P x) : P x := by
  have h_use :=
    if h1 : x = a then h1 ▸ ha
    else
      if h2 : x = b then h2 ▸ hb
      else if h3 : x = c then h3 ▸ hc else if h4 : x = d then h4 ▸ hd else hrest h1 h2 h3 h4
  simp_all only [ne_eq, implies_true]

theorem init_newPool (d : Init) (h : d.ok) (k : Pubkey) : NewPoolRunning d.pid d.c d.committed k := by
  have h_use := init_onlyIf d h
  have h_use_1 := init_effect d h
  simp_all only [Init.Allowed, Init.cfg, IncentiveConfig.size]
  obtain ⟨left, right⟩ := h_use
  obtain ⟨left_1, right_1⟩ := h_use_1
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right_1⟩ := right_1
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right_1⟩ := right_1
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right_1⟩ := right_1
  obtain ⟨left_8, right⟩ := right
  obtain ⟨left_9, right_1⟩ := right_1
  obtain ⟨left_10, right⟩ := right
  obtain ⟨left_11, right_1⟩ := right_1
  obtain ⟨left_12, right⟩ := right
  obtain ⟨left_13, right_1⟩ := right_1
  obtain ⟨left_14, right⟩ := right
  obtain ⟨left_15, right_1⟩ := right_1
  obtain ⟨left_16, right⟩ := right
  obtain ⟨left_17, right_1⟩ := right_1
  obtain ⟨left_18, right⟩ := right
  obtain ⟨left_19, right_1⟩ := right_1
  obtain ⟨left_20, right⟩ := right
  obtain ⟨left_21, right_1⟩ := right_1
  obtain ⟨left_22, right⟩ := right
  obtain ⟨left_23, right_1⟩ := right_1
  obtain ⟨left_24, right⟩ := right
  obtain ⟨left_25, right_1⟩ := right_1
  obtain ⟨left_26, right_1⟩ := right_1
  obtain ⟨left_27, right_1⟩ := right_1
  obtain ⟨left_28, right_1⟩ := right_1
  obtain ⟨left_29, right_1⟩ := right_1
  obtain ⟨left_30, right_1⟩ := right_1
  obtain ⟨left_31, right_1⟩ := right_1
  obtain ⟨left_32, right_1⟩ := right_1
  obtain ⟨left_33, right_1⟩ := right_1
  (grind [newPool_written_nonPool, newPool_rest, Init.Allowed])
theorem lamports_nonzero_of_add {a b c : UInt64} (h : c.toNat = a.toNat + b.toNat) (hb : b ≠ 0) : c ≠ 0 := by
  simp_all only [ne_eq]
  apply Not.intro
  intro a_1
  subst a_1
  simp_all only [UInt64.toNat_zero]
  (grind [UInt64.toNat_inj])

theorem openPool_newPool_pool (d : OpenPool) (h : d.ok) : NewPoolRunning d.pid d.c d.committed d.pool.key := by
  intro _
  intro _
  have hnow : d.committed.acctOrEmpty d.pool.key = d.pool.new :=
    by
    have h_use := (d.after_survivor h (openPool_effect d h).2.1).symm
    simp_all only [OpenPool.pool, Attempt.account, Attempt.accountAt, Fin.val_two]
  have hpoolAt : poolAt d.committed d.pool.key = d.pool.after :=
    by
    simp_all only [poolAt, AttemptAccount.after]
    rfl
  have hcfgAt : configAt d.c d.cfg.key = d.cfg.before := by
    simp_all only [Attempt.account, Attempt.accountAt, Fin.val_two, configAt, OpenPool.cfg,
      Fin.val_zero, AttemptAccount.before]
  have h_use := (openPool_effect d h).2.2.2.1
  have h_use_1 := (openPool_effect d h).2.2.2.2.2.1
  have h_use_2 := (openPool_onlyIf d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp_all only [OpenPool.epoch, epochNow]

theorem openPool_newPool (d : OpenPool) (h : d.ok) (k : Pubkey) : NewPoolRunning d.pid d.c d.committed k := by
  have allowed := openPool_onlyIf d h
  obtain ⟨-, -, -, -, -, -, -, -, -, record, targetRecord, -⟩ := allowed
  obtain ⟨-, -, -, -, -, -, cfgData, -, tdata, -⟩ := openPool_both d h
  have h_use : ∀ {x_0 : Pubkey}, NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    dispatch4 (P := NewPoolRunning d.pid d.c d.committed)
      (newPool_written_nonPool h record cfgData (by decide))
      (newPool_written_nonPool h targetRecord tdata (by decide))
      (openPool_newPool_pool d h)
      (newPool_paid (openPool_effect d h).2.2.2.2.2.2.2.2.2.1)
      (fun h1 h2 h3 h4 =>
        newPool_rest (openPool_effect d h).2.2.2.2.2.2.2.2.2.2 (by simp [h1, h2, h3, h4]))
  simp_all only

theorem submit_newPool (d : Submit) (h : d.ok) (k : Pubkey) : NewPoolRunning d.pid d.c d.committed k := by
  have h_use := newPool_was_acc (submit_onlyIf d h).2.2.2.2.2.2.1.2.1
  have h_use_1 :=
    newPool_written_nonPool h (submit_onlyIf d h).2.2.2.2.2.2.2.1.1
      (submit_scores d h).2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  have h_use_2 :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.pool.key, d.chk.key] → NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    newPool_rest (submit_scores d h).2.2.2.2.2.2.2.2.2.2.2.2.2
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
  (set_option tactic.hygienic false in cases h_case_8 : Decidable.em (k = d.pool.key))
  · subst h_1
    simp_all only [not_true_eq_false, or_false]
  · simp_all only [not_false_eq_true, or_true]
    (grind [])
theorem claim_newPool (d : Claim) (h : d.ok) (k : Pubkey) : NewPoolRunning d.pid d.c d.committed k := by
  have h_use : ∀ {x_0 : Pubkey}, NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    dispatch4 (P := NewPoolRunning d.pid d.c d.committed)
      (newPool_was_acc (claim_onlyIf d h).1.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (newPool_written_nonPool h (claim_onlyIf d h).1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (claim_effect d h).2.1
        (by decide))
      (newPool_size_after (claim_token_sizes d h).1 (by decide))
      (newPool_size_after (claim_token_sizes d h).2 (by decide))
      (fun h1 h2 h3 h4 => newPool_rest (claim_effect d h).2.2.2.2.2.2 (by simp [h1, h2, h3, h4]))
  simp_all only
theorem applyRate_newPool (d : ApplyRate) (h : d.ok) (k : Pubkey) : NewPoolRunning d.pid d.c d.committed k := by
  have h_use :=
    newPool_written_nonPool h (applyRate_onlyIf d h).2.2.2.2.2.2.2.2.1
      (applyRate_rate d h).2.2.2.2.1 (by decide)
  have h_use_1 := newPool_new_nonPool (applyRate_marks d h).1 (by decide)
  have h_use_2 := newPool_paid (applyRate_rate d h).2.2.2.2.2.1
  have h_use_3 :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.cfg.key, d.applied.key, d.payer.key] →
        NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    newPool_rest (applyRate_rate d h).2.2.2.2.2.2
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
  (set_option tactic.hygienic false in cases h_case_34 : Decidable.em (k = d.applied.key))
  · subst h_1
    simp_all only [not_true_eq_false, or_false]
  · simp_all only [not_false_eq_true, or_true]
    (set_option tactic.hygienic false in cases h_case_33 : Decidable.em (k = d.cfg.key))
    · subst h_2
      simp_all only [not_true_eq_false, or_false]
    · simp_all only [not_false_eq_true, or_true]
      (grind [])
theorem addFirst_newPool (d : AddFirst) (h : d.ok) (k : Pubkey) : NewPoolRunning d.pid d.c d.committed k := by
  have h_use :=
    newPool_written_nonPool h (addFirst_onlyIf d h).2.2.2.2.2.2.1
      (addFirst_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  have h_use_1 := newPool_new_nonPool (addFirst_effect d h).1 (by decide)
  have h_use_2 := newPool_paid (addFirst_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h_use_3 :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.cfg.key, d.target.key, d.payer.key] →
        NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    newPool_rest (addFirst_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
  (set_option tactic.hygienic false in cases h_case_40 : Decidable.em (k = d.target.key))
  · subst h_1
    simp_all only [not_true_eq_false, or_false]
  · simp_all only [not_false_eq_true, or_true]
    (set_option tactic.hygienic false in cases h_case_39 : Decidable.em (k = d.cfg.key))
    · subst h_2
      simp_all only [not_true_eq_false, or_false]
    · simp_all only [not_false_eq_true, or_true]
      (grind [])
theorem closeCheckpoint_newPool (d : CloseCheckpoint) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    NewPoolRunning d.pid d.c d.committed k := by
  have hkept : d.owner.new.lamports ≠ 0 :=
    by
    have h_use :=
      lamports_nonzero_of_add (closeCheckpoint_effect d h).2.1
        (closeCheckpoint_onlyIf d h).2.2.2.2.2.2.2.1.1
    simp_all only [ne_eq, not_false_eq_true]
  have h_use := newPool_closed_acc program (closeCheckpoint_effect d h).1.2.2
  have h_use_1 :=
    newPool_gained h (congrArg (·.owner) (closeCheckpoint_effect d h).2.2.1)
      (congrArg (·.data) (closeCheckpoint_effect d h).2.2.1) hkept
  have h_use_2 :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.chk.key, d.owner.key] → NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    newPool_rest (closeCheckpoint_effect d h).2.2.2
  simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
  (set_option tactic.hygienic false in cases h_case_21 : Decidable.em (k = d.owner.key))
  · subst h_1
    simp_all only [not_true_eq_false, or_false]
  · simp_all only [not_false_eq_true, or_true]
    (grind [])
theorem closeApplied_newPool (d : CloseApplied) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    NewPoolRunning d.pid d.c d.committed k := by
  have hkept : d.payer.new.lamports ≠ 0 :=
    by
    have h_use :=
      lamports_nonzero_of_add (closeApplied_effect d h).2.1 (closeApplied_onlyIf d h).2.2.2.2.2.1.1
    simp_all only [ne_eq, not_false_eq_true]
  have h_use := newPool_closed_acc program (closeApplied_effect d h).1.2.2
  have h_use_1 :=
    newPool_gained h (congrArg (·.owner) (closeApplied_effect d h).2.2.1)
      (congrArg (·.data) (closeApplied_effect d h).2.2.1) hkept
  have h_use_2 :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.applied.key, d.payer.key] → NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    newPool_rest (closeApplied_effect d h).2.2.2
  simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
  (set_option tactic.hygienic false in cases h_case_28 : Decidable.em (k = d.payer.key))
  · subst h_1
    simp_all only [not_true_eq_false, or_false]
  · simp_all only [not_false_eq_true, or_true]
    (grind [])
theorem vetoRate_newPool (d : VetoRate) (h : d.ok) (k : Pubkey) : NewPoolRunning d.pid d.c d.committed k := by
  have h_use :=
    newPool_written_nonPool h (vetoRate_onlyIf d h).2.2.2.1.2.1 (vetoRate_effect d h).2.1
      (by decide)
  have h_use_1 :
    ∀ {x_0 : Pubkey}, ¬x_0 ∈ [d.cfg.key] → NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    newPool_rest (vetoRate_effect d h).2.2
  simp_all only [List.mem_cons, List.not_mem_nil, or_false]
  (grind [])
theorem addTarget_newPool (d : AddTarget) (h : d.ok) (k : Pubkey) : NewPoolRunning d.pid d.c d.committed k := by
  have h_use :=
    newPool_written_nonPool h (addTarget_onlyIf d h).2.2.2.2.2.2.2.2.1
      (addTarget_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  have h_use_1 := newPool_new_nonPool (addTarget_effect d h).1 (by decide)
  have h_use_2 := newPool_paid (addTarget_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h_use_3 :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.cfg.key, d.payer.key, d.target.key] →
        NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    newPool_rest (addTarget_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
  (set_option tactic.hygienic false in cases h_case_38 : Decidable.em (k = d.cfg.key))
  · subst h_1
    simp_all only [not_true_eq_false, or_false]
  · simp_all only [not_false_eq_true, or_true]
    (set_option tactic.hygienic false in cases h_case_39 : Decidable.em (k = d.target.key))
    · subst h_2
      simp_all only [not_false_eq_true, not_true_eq_false, or_false]
    · simp_all only [not_false_eq_true, or_true]
      (grind [])
theorem vetoWeight_newPool (d : VetoWeight) (h : d.ok) (k : Pubkey) : NewPoolRunning d.pid d.c d.committed k := by
  have h_use :=
    newPool_written_nonPool h (vetoWeight_onlyIf d h).2.2.2.1.2.1 (vetoWeight_effect d h).2.2.2.1
      (by decide)
  have h_use_1 :=
    newPool_written_nonPool h (vetoWeight_onlyIf d h).2.2.2.2.1.2.1
      (vetoWeight_effect d h).2.2.2.2.1 (by decide)
  have h_use_2 :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.cfg.key, d.target.key] → NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    newPool_rest (vetoWeight_effect d h).2.2.2.2.2
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
  (set_option tactic.hygienic false in cases h_case_44 : Decidable.em (k = d.cfg.key))
  · subst h_1
    simp_all only [not_true_eq_false, or_false]
  · simp_all only [not_false_eq_true, or_true]
    (grind [])
theorem vetoAdd_newPool (d : VetoAdd) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    NewPoolRunning d.pid d.c d.committed k := by
  have hkept : d.payer.new.lamports ≠ 0 :=
    by
    have h_use :=
      lamports_nonzero_of_add (vetoAdd_effect d h).2.1 (vetoAdd_onlyIf d h).2.2.2.2.1.2.1.1
    simp_all only [ne_eq, not_false_eq_true]
  have h_use : ∀ {x_0 : Pubkey}, NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    dispatch3 (P := NewPoolRunning d.pid d.c d.committed)
      (newPool_written_nonPool h (vetoAdd_onlyIf d h).2.2.2.1.2.1 (vetoAdd_effect d h).2.2.2.2.2.2.1
        (by decide))
      (newPool_closed_acc program (vetoAdd_effect d h).1.2.2)
      (newPool_gained h (congrArg (·.owner) (vetoAdd_effect d h).2.2.1)
        (congrArg (·.data) (vetoAdd_effect d h).2.2.1) hkept)
      (fun h1 h2 h3 => newPool_rest (vetoAdd_effect d h).2.2.2.2.2.2.2 (by simp [h1, h2, h3]))
  simp_all only [ne_eq]
theorem applyWeight_newPool (d : ApplyWeight) (h : d.ok) (k : Pubkey) : NewPoolRunning d.pid d.c d.committed k := by
  have h_use : ∀ {x_0 : Pubkey}, NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    dispatch4 (P := NewPoolRunning d.pid d.c d.committed)
      (newPool_written_nonPool h (applyWeight_onlyIf d h).2.2.2.2.2.2.2.2.1
        (applyWeight_weight d h).2.2.2.2.2.2.1 (by decide))
      (newPool_written_nonPool h (applyWeight_onlyIf d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (applyWeight_weight d h).2.2.2.2.2.2.2.1 (by decide))
      (newPool_new_nonPool (applyWeight_marks d h).1 (by decide))
      (newPool_paid (applyWeight_weight d h).2.2.2.2.2.2.2.2.1)
      (fun h1 h2 h3 h4 =>
        newPool_rest (applyWeight_weight d h).2.2.2.2.2.2.2.2.2 (by simp [h1, h2, h3, h4]))
  simp_all only
theorem openCheckpoint_newPool (d : OpenCheckpoint) (h : d.ok) (k : Pubkey) :
    NewPoolRunning d.pid d.c d.committed k := by
  have h_use := newPool_new_nonPool (openCheckpoint_effect d h).1 (by decide)
  have h_use_1 := newPool_paid (openCheckpoint_effect d h).2.2.2.2.2.2.2.2.2.2.2.1
  have h_use_2 :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.chk.key, d.owner.key] → NewPoolRunning d.pid d.c (Attempt.committed d) x_0 :=
    newPool_rest (openCheckpoint_effect d h).2.2.2.2.2.2.2.2.2.2.2.2
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
  (set_option tactic.hygienic false in cases h_case_64 : Decidable.em (k = d.chk.key))
  · subst h_1
    simp_all only [not_true_eq_false, or_false]
  · simp_all only [not_false_eq_true, or_true]
    (grind [])

theorem other_rules {dep : Deployment} {a b : Chain} {p : Pubkey}
    (step : EntryStep dep a (.other p) b) :
    p ≠ dep.progId ∧ AgaveExternalIxStep p dep.isOffCurve dep.isProgPda dep.userSigns a b := by
  have h_use :=
    EntryStep.casesOn (motive := fun e b _ =>
      match e with
      | .other p =>
        p ≠ dep.progId ∧ AgaveExternalIxStep p dep.isOffCurve dep.isProgPda dep.userSigns a b
      | .ours _ _ _ _ => True)
      step (fun _ _ _ _ _ _ _ => trivial) (fun notOurs rules _ => ⟨notOurs, rules⟩)
  simp_all only [ne_eq, not_false_eq_true, and_self]

theorem zero_bytes_not_pool {data : ByteArray} (size : data.size = EpochPool.size.toNat)
    (zeros : ∀ i < data.size, byteArrayRead data i = 0) :
    byteArrayReadU32 data 0 ≠ POOL := by
  have h0 : byteArrayRead data 0 = 0 := by
    have h_use := zeros 0
    simp_all only [EpochPool.size, UInt64.reduceToNat, Nat.zero_lt_succ, imp_self]
  have h1 : byteArrayRead data 1 = 0 := by
    have h_use := zeros 1
    simp_all only [EpochPool.size, UInt64.reduceToNat, Nat.zero_lt_succ, Nat.reduceLT, imp_self]
  have h2 : byteArrayRead data 2 = 0 := by
    have h_use := zeros 2
    simp_all only [EpochPool.size, UInt64.reduceToNat, Nat.zero_lt_succ, Nat.reduceLT, imp_self]
  have h3 : byteArrayRead data 3 = 0 := by
    have h_use := zeros 3
    simp_all only [EpochPool.size, UInt64.reduceToNat, Nat.zero_lt_succ, Nat.reduceLT, imp_self]
  have hzero : byteArrayReadU32 data 0 = 0 := by
    simp_all only [byteArrayReadU32, Nat.zero_lt_succ, UInt8.toUInt32_ofNat, Nat.zero_add,
      UInt32.zero_shiftLeft, UInt32.or_self]
  have h_use := (by decide : (0 : UInt32) ≠ POOL)
  simp_all only [ne_eq, not_false_eq_true]

theorem other_newPool_mine (dep : Deployment) (notSystem : dep.progId ≠ systemProgId)
    (a b : Chain) (p : Pubkey) (notOurs : p ≠ dep.progId)
    (rules : AgaveExternalIxStep p dep.isOffCurve dep.isProgPda dep.userSigns a b) (k : Pubkey)
    (mine : (a.acctOrEmpty k).owner = dep.progId) :
    NewPoolRunning dep.progId a b k := by
  have h_use := rules.ownerRule
  simp_all only [systemProgId, ne_eq, Chain.acctOrEmpty]
  (grind [Chain.acctOrEmpty, systemProgId, newPool_sameData])

theorem other_newPool_notMine (dep : Deployment) (_notSystem : dep.progId ≠ systemProgId)
    (a b : Chain) (p : Pubkey) (notOurs : p ≠ dep.progId)
    (rules : AgaveExternalIxStep p dep.isOffCurve dep.isProgPda dep.userSigns a b) (k : Pubkey)
    (notMine : (a.acctOrEmpty k).owner ≠ dep.progId) :
    NewPoolRunning dep.progId a b k := by
  intro _
  intro _
  have h_use := rules.assignZeroInit
  rename_i a_1 a_2
  simp_all only [ne_eq, Chain.acctOrEmpty, IsPool, Rec, false_and, not_false_eq_true]
  obtain ⟨left, right⟩ := a_1
  obtain ⟨left_1, right⟩ := right
  split at notMine
  next x a_1 heq =>
    split at left
    next x_1 a_2 heq_1 =>
      split at left_1
      next x_2 a_3 heq_2 =>
        split at right
        next x_3 a_4 heq_3 =>
          simp_all only [Option.some.injEq]
          subst heq_1 heq_2
          (grind [NewPoolRunning, IsPool, Rec, Chain.acctOrEmpty, zero_bytes_not_pool])
        next x_3 heq_3 => simp_all only [Option.some.injEq, reduceCtorEq]
      next x_2 heq_2 =>
        split at right
        next x_3 a_3 heq_3 => simp_all only [reduceCtorEq]
        next x_3 heq_3 => simp_all only [reduceCtorEq]
    next x_1 heq_1 =>
      split at left_1
      next x_2 a_2 heq_2 =>
        split at right
        next x_3 a_3 heq_3 => simp_all only [reduceCtorEq]
        next x_3 heq_3 => simp_all only [reduceCtorEq]
      next x_2 heq_2 =>
        split at right
        next x_3 a_2 heq_3 => simp_all only [reduceCtorEq]
        next x_3 heq_3 =>
          simp_all only [ByteArray.size_empty]
          (grind [NewPoolRunning, IsPool, Rec, Chain.acctOrEmpty, zero_bytes_not_pool])
  next x heq =>
    split at left
    next x_1 a_1 heq_1 =>
      split at left_1
      next x_2 a_2 heq_2 =>
        split at right
        next x_3 a_3 heq_3 =>
          simp_all only [Option.some.injEq]
          subst heq_1 heq_2
          (grind [NewPoolRunning, IsPool, Rec, Chain.acctOrEmpty, zero_bytes_not_pool])
        next x_3 heq_3 => simp_all only [Option.some.injEq, reduceCtorEq]
      next x_2 heq_2 =>
        split at right
        next x_3 a_2 heq_3 => simp_all only [reduceCtorEq]
        next x_3 heq_3 => simp_all only [reduceCtorEq]
    next x_1 heq_1 =>
      split at left_1
      next x_2 a_1 heq_2 =>
        split at right
        next x_3 a_2 heq_3 => simp_all only [reduceCtorEq]
        next x_3 heq_3 => simp_all only [reduceCtorEq]
      next x_2 heq_2 =>
        split at right
        next x_3 a_1 heq_3 => simp_all only
        next x_3 heq_3 => simp_all only

theorem other_newPool (dep : Deployment) (notSystem : dep.progId ≠ systemProgId)
    (a b : Chain) (p : Pubkey) (notOurs : p ≠ dep.progId)
    (rules : AgaveExternalIxStep p dep.isOffCurve dep.isProgPda dep.userSigns a b) (k : Pubkey) :
    NewPoolRunning dep.progId a b k := by
  have h_use := other_newPool_mine dep notSystem a b p notOurs rules k
  have h_use_1 := other_newPool_notMine dep notSystem a b p notOurs rules k
  simp_all only [ne_eq]
  (grind [])

theorem step_newPool_running (dep : Deployment) (same : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    (a b : Chain) (e : TxEntry) (step : EntryStep dep a e b) (k : Pubkey) :
    NewPoolRunning dep.progId a b k := by
  have h_use := other_newPool dep notSystem a b
  simp_all only [ne_eq]
  (set_option tactic.hygienic false in cases h_case_52 : e)
  · subst h_case_52
    (have h_use_1 :=
        ours_cases (P := fun c c' => NewPoolRunning dep.progId c c' k) same step
          (fun d h ok => h ▸ init_newPool d ok k) (fun d h ok => h ▸ openPool_newPool d ok k)
          (fun d h ok => h ▸ submit_newPool d ok k) (fun d h ok => h ▸ claim_newPool d ok k)
          (fun d h ok => h ▸ applyRate_newPool d ok k) (fun d h ok => h ▸ addFirst_newPool d ok k)
          (fun d h ok => h ▸ closeCheckpoint_newPool d (h ▸ notSystem) ok k)
          (fun d h ok => h ▸ closeApplied_newPool d (h ▸ notSystem) ok k)
          (fun d h ok => h ▸ vetoRate_newPool d ok k) (fun d h ok => h ▸ addTarget_newPool d ok k)
          (fun d h ok => h ▸ vetoWeight_newPool d ok k)
          (fun d h ok => h ▸ vetoAdd_newPool d (h ▸ notSystem) ok k)
          (fun d h ok => h ▸ applyWeight_newPool d ok k)
          (fun d h ok => h ▸ openCheckpoint_newPool d ok k))
    simp_all only
  · subst h_case_52
    have fwd :
      programId ≠ dep.progId ∧
        AgaveExternalIxStep programId dep.isOffCurve dep.isProgPda dep.userSigns a b :=
      other_rules step
    simp_all only [ne_eq]
    obtain ⟨left, right⟩ := fwd
    have fwd : NewPoolRunning dep.progId a b programId := h_use programId left right programId
    have fwd_1 : NewPoolRunning dep.progId a b k := h_use programId left right k
    simp_all only

theorem init_rate (d : Init) (h : d.ok) (k : Pubkey) : RateKept d.pid d.c d.committed k := by
  have h_use :=
    if h1 : k = d.cfg.key then h1 ▸ rateKept_inactive (init_onlyIf d h).2.2.2.2.2.1 (by decide)
    else rateKept_rest (init_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [h1])
  simp_all only
theorem openPool_rate (d : OpenPool) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    RateKept d.pid d.c d.committed k := by
  have allowed := openPool_onlyIf d h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, targetRecord, -⟩ := allowed
  obtain ⟨-, -, -, -, -, -, cfgData, -⟩ := openPool_both d h
  have cfgAfter := (openPool_target_names d h).2.2
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch4 (P := RateKept d.pid d.c d.committed)
      (rateKept_written h cfgData
        ⟨congrArg (·.activeMintBps) cfgAfter, congrArg (·.pendingMintBps) cfgAfter,
          congrArg (·.pendingMintActivateEpoch) cfgAfter⟩)
      (rateKept_record targetRecord (by decide))
      (rateKept_unused program (openPool_effect d h).1.1)
      (rateKept_paid (openPool_effect d h).2.2.2.2.2.2.2.2.2.1)
      (fun h1 h2 h3 h4 =>
        rateKept_rest (openPool_effect d h).2.2.2.2.2.2.2.2.2.2 (by simp [h1, h2, h3, h4]))
  simp_all only [ne_eq]

theorem submit_rate (d : Submit) (h : d.ok) (k : Pubkey) : RateKept d.pid d.c d.committed k := by
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch2 (P := RateKept d.pid d.c d.committed)
      (rateKept_record (submit_onlyIf d h).2.2.2.2.2.2.1.2.1 (by decide))
      (rateKept_record (submit_onlyIf d h).2.2.2.2.2.2.2.1.1 (by decide))
      (fun h1 h2 => rateKept_rest (submit_scores d h).2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [h1, h2]))
  simp_all only
theorem claim_rate (d : Claim) (h : d.ok) (k : Pubkey) : RateKept d.pid d.c d.committed k := by
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch4 (P := RateKept d.pid d.c d.committed) (a := d.pool.key) (b := d.chk.key) (c :=
      d.mint.key) (d := d.dest.key) (rateKept_record (claim_onlyIf d h).1.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide))
      (rateKept_record (claim_onlyIf d h).1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide))
      (rateKept_size (claim_token_sizes_before d h).1 (by decide))
      (rateKept_size (claim_token_sizes_before d h).2 (by decide))
      (fun h1 h2 h3 h4 => rateKept_rest (claim_effect d h).2.2.2.2.2.2 (by simp [h1, h2, h3, h4]))
  simp_all only
theorem applyRate_rate_cfg (d : ApplyRate) (h : d.ok) : RateKept d.pid d.c d.committed d.cfg.key := by
  intro _
  have hnow : d.committed.acctOrEmpty d.cfg.key = d.cfg.new :=
    by
    have h_use := now_data h (applyRate_rate d h).2.2.2.2.1
    simp_all only [ApplyRate.cfg, Attempt.account, Attempt.accountAt, Fin.val_zero]
  have hcfgB : configAt d.committed d.cfg.key = d.cfg.after :=
    by
    simp_all only [configAt, AttemptAccount.after]
    rfl
  have hcfgA : configAt d.c d.cfg.key = d.cfg.before := by
    simp_all only [ApplyRate.cfg, Attempt.account, Attempt.accountAt, Fin.val_zero, configAt,
      AttemptAccount.before]
  have hact :
    d.cfg.after.activeMintBps =
      inForce d.cfg.before.activeMintBps d.cfg.before.pendingMintBps
        d.cfg.before.pendingMintActivateEpoch (epochAt d.cfg.before d.c.slot) :=
    by
    have h_use := (applyRate_rate d h).1
    simp_all only [inForce, ne_eq]
  have hpend :
    d.cfg.after.pendingMintActivateEpoch.toNat =
      epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat :=
    by
    have h_use := (applyRate_rate d h).2.2.1
    simp_all only [inForce, ne_eq]
  have hdelay : 1 ≤ d.cfg.before.activationDelayEpochs.toNat :=
    by
    have h_use := (applyRate_onlyIf d h).2.2.2.2.2.2.2.2.2.2.2.2.1
    simp_all only [inForce, ne_eq]
  simp_all only [inForce, ne_eq, rateIn, epochNow]
  (grind [RateKept, rateIn, inForce, epochNow])
theorem applyRate_rate_op (d : ApplyRate) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    RateKept d.pid d.c d.committed k := by
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch3 (P := RateKept d.pid d.c d.committed) (applyRate_rate_cfg d h)
      (rateKept_unused program (applyRate_marks d h).1.1)
      (rateKept_paid (applyRate_rate d h).2.2.2.2.2.1)
      (fun h1 h2 h3 => rateKept_rest (applyRate_rate d h).2.2.2.2.2.2 (by simp [h1, h2, h3]))
  simp_all only [ne_eq]
theorem addFirst_rate (d : AddFirst) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    RateKept d.pid d.c d.committed k := by
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch3 (P := RateKept d.pid d.c d.committed)
      (rateKept_inactive (addFirst_onlyIf d h).2.2.2.2.2.2.1 (by decide))
      (rateKept_unused program (addFirst_effect d h).1.1)
      (rateKept_paid (addFirst_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun h1 h2 h3 =>
        rateKept_rest (addFirst_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          (by simp [h1, h2, h3]))
  simp_all only [ne_eq]
theorem closeCheckpoint_rate (d : CloseCheckpoint) (h : d.ok) (k : Pubkey) :
    RateKept d.pid d.c d.committed k := by
  have hle : d.owner.old.lamports.toNat ≤ d.owner.new.lamports.toNat :=
    by
    have h_use := (closeCheckpoint_effect d h).2.1
    simp_all only [Nat.le_add_right]
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch2 (P := RateKept d.pid d.c d.committed)
      (rateKept_record (closeCheckpoint_onlyIf d h).2.2.2.2.2.2.2.1 (by decide))
      (rateKept_gained h (congrArg (·.data) (closeCheckpoint_effect d h).2.2.1) hle)
      (fun h1 h2 => rateKept_rest (closeCheckpoint_effect d h).2.2.2 (by simp [h1, h2]))
  simp_all only
theorem closeApplied_rate (d : CloseApplied) (h : d.ok) (k : Pubkey) : RateKept d.pid d.c d.committed k := by
  have hle : d.payer.old.lamports.toNat ≤ d.payer.new.lamports.toNat :=
    by
    have h_use := (closeApplied_effect d h).2.1
    simp_all only [Nat.le_add_right]
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch2 (P := RateKept d.pid d.c d.committed)
      (rateKept_record (closeApplied_onlyIf d h).2.2.2.2.2.1 (by decide))
      (rateKept_gained h (congrArg (·.data) (closeApplied_effect d h).2.2.1) hle)
      (fun h1 h2 => rateKept_rest (closeApplied_effect d h).2.2.2 (by simp [h1, h2]))
  simp_all only
theorem vetoRate_rate_cfg (d : VetoRate) (h : d.ok) : RateKept d.pid d.c d.committed d.cfg.key := by
  intro _
  have hnow : d.committed.acctOrEmpty d.cfg.key = d.cfg.new :=
    by
    have h_use := now_data h (vetoRate_effect d h).2.1
    simp_all only [VetoRate.cfg, Attempt.account, Attempt.accountAt, Fin.val_zero]
  have hcfgB : configAt d.committed d.cfg.key = d.cfg.after :=
    by
    simp_all only [configAt, AttemptAccount.after]
    rfl
  have hcfgA : configAt d.c d.cfg.key = d.cfg.before := by
    simp_all only [VetoRate.cfg, Attempt.account, Attempt.accountAt, Fin.val_zero, configAt,
      AttemptAccount.before]
  have hact : d.cfg.after.activeMintBps = d.cfg.before.activeMintBps :=
    by
    have h_use := congrArg (·.activeMintBps) (vetoRate_effect d h).1
    simp_all only
  have hpend : d.cfg.after.pendingMintActivateEpoch = 0 :=
    by
    have h_use := congrArg (·.pendingMintActivateEpoch) (vetoRate_effect d h).1
    simp_all only
  have hlater : epochAt d.cfg.before d.c.slot < d.cfg.before.pendingMintActivateEpoch.toNat :=
    by
    have h_use := (vetoRate_onlyIf d h).2.2.2.2.1
    simp_all only
  have hnot :
    ¬(d.cfg.before.pendingMintActivateEpoch ≠ 0 ∧
        d.cfg.before.pendingMintActivateEpoch.toNat ≤ epochAt d.cfg.before d.c.slot) :=
    by simp_all only [ne_eq, not_and, Nat.not_le, implies_true]
  simp_all only [ne_eq, not_and, Nat.not_le, implies_true, rateIn, inForce, not_true_eq_false,
    UInt64.toNat_zero, epochNow, Nat.zero_le, and_true, ↓reduceIte]
  (grind [RateKept, rateIn, inForce, epochNow])
theorem vetoRate_rate (d : VetoRate) (h : d.ok) (k : Pubkey) : RateKept d.pid d.c d.committed k := by
  have h_use :=
    if h1 : k = d.cfg.key then h1 ▸ vetoRate_rate_cfg d h
    else rateKept_rest (vetoRate_effect d h).2.2 (by simp [h1])
  simp_all only
theorem addTarget_rate (d : AddTarget) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    RateKept d.pid d.c d.committed k := by
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch3 (P := RateKept d.pid d.c d.committed)
      (rateKept_written h (addTarget_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ⟨congrArg (·.activeMintBps) (addTarget_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          congrArg (·.pendingMintBps) (addTarget_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          congrArg (·.pendingMintActivateEpoch)
            (addTarget_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      (rateKept_unused program (addTarget_effect d h).1.1)
      (rateKept_paid (addTarget_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun h1 h2 h3 =>
        rateKept_rest (addTarget_effect d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          (by simp [h1, h2, h3]))
  simp_all only [ne_eq]
theorem vetoWeight_rate (d : VetoWeight) (h : d.ok) (k : Pubkey) : RateKept d.pid d.c d.committed k := by
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch2 (P := RateKept d.pid d.c d.committed)
      (rateKept_written h (vetoWeight_effect d h).2.2.2.1
        ⟨congrArg (·.activeMintBps) (vetoWeight_effect d h).2.2.1,
          congrArg (·.pendingMintBps) (vetoWeight_effect d h).2.2.1,
          congrArg (·.pendingMintActivateEpoch) (vetoWeight_effect d h).2.2.1⟩)
      (rateKept_record (vetoWeight_onlyIf d h).2.2.2.2.1.2.1 (by decide))
      (fun h1 h2 => rateKept_rest (vetoWeight_effect d h).2.2.2.2.2 (by simp [h1, h2]))
  simp_all only
theorem vetoAdd_rate (d : VetoAdd) (h : d.ok) (k : Pubkey) : RateKept d.pid d.c d.committed k := by
  have hle : d.payer.old.lamports.toNat ≤ d.payer.new.lamports.toNat :=
    by
    have h_use := (vetoAdd_effect d h).2.1
    simp_all only [Nat.le_add_right]
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch3 (P := RateKept d.pid d.c d.committed)
      (rateKept_written h (vetoAdd_effect d h).2.2.2.2.2.2.1
        ⟨congrArg (·.activeMintBps) (vetoAdd_effect d h).2.2.2.2.2.1,
          congrArg (·.pendingMintBps) (vetoAdd_effect d h).2.2.2.2.2.1,
          congrArg (·.pendingMintActivateEpoch) (vetoAdd_effect d h).2.2.2.2.2.1⟩)
      (rateKept_record (vetoAdd_onlyIf d h).2.2.2.2.1.2.1 (by decide))
      (rateKept_gained h (congrArg (·.data) (vetoAdd_effect d h).2.2.1) hle)
      (fun h1 h2 h3 => rateKept_rest (vetoAdd_effect d h).2.2.2.2.2.2.2 (by simp [h1, h2, h3]))
  simp_all only
theorem applyWeight_rate (d : ApplyWeight) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    RateKept d.pid d.c d.committed k := by
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch4 (P := RateKept d.pid d.c d.committed)
      (rateKept_written h (applyWeight_weight d h).2.2.2.2.2.2.1
        ⟨congrArg (·.activeMintBps) (applyWeight_weight d h).2.2.2.2.2.1,
          congrArg (·.pendingMintBps) (applyWeight_weight d h).2.2.2.2.2.1,
          congrArg (·.pendingMintActivateEpoch) (applyWeight_weight d h).2.2.2.2.2.1⟩)
      (rateKept_record (applyWeight_onlyIf d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by decide))
      (rateKept_unused program (applyWeight_marks d h).1.1)
      (rateKept_paid (applyWeight_weight d h).2.2.2.2.2.2.2.2.1)
      (fun h1 h2 h3 h4 =>
        rateKept_rest (applyWeight_weight d h).2.2.2.2.2.2.2.2.2 (by simp [h1, h2, h3, h4]))
  simp_all only [ne_eq]
theorem openCheckpoint_rate (d : OpenCheckpoint) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    RateKept d.pid d.c d.committed k := by
  have h_use : ∀ {x_0 : Pubkey}, RateKept d.pid d.c (Attempt.committed d) x_0 :=
    dispatch2 (P := RateKept d.pid d.c d.committed)
      (rateKept_unused program (openCheckpoint_effect d h).1.1)
      (rateKept_paid (openCheckpoint_effect d h).2.2.2.2.2.2.2.2.2.2.2.1)
      (fun h1 h2 =>
        rateKept_rest (openCheckpoint_effect d h).2.2.2.2.2.2.2.2.2.2.2.2 (by simp [h1, h2]))
  simp_all only [ne_eq]

theorem other_rate (dep : Deployment) (a b : Chain) (p : Pubkey) (notOurs : p ≠ dep.progId)
    (rules : AgaveExternalIxStep p dep.isOffCurve dep.isProgPda dep.userSigns a b) (cfg : Pubkey) :
    RateKept dep.progId a b cfg := by
  intro _
  have h_use := rules.ownerRule
  rename_i a_1
  simp_all only [ne_eq, IsRecord, Chain.acctOrEmpty, configAt]
  obtain ⟨left, right⟩ := a_1
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  (grind [RateKept, IsRecord, Chain.acctOrEmpty, configAt])

theorem step_rate_kept (dep : Deployment) (same : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    (a b : Chain) (e : TxEntry) (step : EntryStep dep a e b) (cfg : Pubkey) :
    RateKept dep.progId a b cfg := by
  have h_use := other_rate dep a b
  simp_all only [ne_eq]
  (set_option tactic.hygienic false in cases h_case_41 : e)
  · subst h_case_41
    (have h_use_1 :=
        ours_cases (P := fun c c' => RateKept dep.progId c c' cfg) same step
          (fun d h ok => h ▸ init_rate d ok cfg)
          (fun d h ok => h ▸ openPool_rate d (h ▸ notSystem) ok cfg)
          (fun d h ok => h ▸ submit_rate d ok cfg) (fun d h ok => h ▸ claim_rate d ok cfg)
          (fun d h ok => h ▸ applyRate_rate_op d (h ▸ notSystem) ok cfg)
          (fun d h ok => h ▸ addFirst_rate d (h ▸ notSystem) ok cfg)
          (fun d h ok => h ▸ closeCheckpoint_rate d ok cfg)
          (fun d h ok => h ▸ closeApplied_rate d ok cfg) (fun d h ok => h ▸ vetoRate_rate d ok cfg)
          (fun d h ok => h ▸ addTarget_rate d (h ▸ notSystem) ok cfg)
          (fun d h ok => h ▸ vetoWeight_rate d ok cfg) (fun d h ok => h ▸ vetoAdd_rate d ok cfg)
          (fun d h ok => h ▸ applyWeight_rate d (h ▸ notSystem) ok cfg)
          (fun d h ok => h ▸ openCheckpoint_rate d (h ▸ notSystem) ok cfg))
    simp_all only
  · subst h_case_41
    have fwd :
      programId ≠ dep.progId ∧
        AgaveExternalIxStep programId dep.isOffCurve dep.isProgPda dep.userSigns a b :=
      other_rules step
    simp_all only [ne_eq]
    obtain ⟨left, right⟩ := fwd
    have fwd : RateKept dep.progId a b programId := h_use programId left right programId
    have fwd_1 : RateKept dep.progId a b cfg := h_use programId left right cfg
    simp_all only

theorem isPool_to_poolIn (dep : Deployment) (c : Chain) (k : Pubkey)
    (reached : Reached entry dep c) (h : IsPool dep.progId c k) : PoolIn c dep.progId k := by
  have hlive : (c.acctOrEmpty k).lamports ≠ 0 :=
    by
    have h_use := ((short_of_reached dep c reached).pool k h).live
    simp_all only [IsPool, Rec, ne_eq, not_false_eq_true]
  simp_all only [IsPool, Rec, ne_eq, PoolIn, IsRecord, not_false_eq_true, and_self]

theorem sum_caps_congr {L : List Pubkey} {a b : Chain}
    (eq : ∀ k ∈ L, (poolAt b k).epochMintCap = (poolAt a k).epochMintCap) :
    (L.map fun k => (poolAt b k).epochMintCap.toNat).sum =
    (L.map fun k => (poolAt a k).epochMintCap.toNat).sum := by
  have h_use :=
    congrArg List.sum (List.map_congr_left (fun k hk => congrArg UInt64.toNat (eq k hk)))
  simp_all only

theorem reap_acct_of_nonzero (a : Chain) (k : Pubkey) (h : (a.acctOrEmpty k).lamports ≠ 0) :
    (reapZeroLamportAccounts a).acctOrEmpty k = a.acctOrEmpty k := by
  simp_all only [Chain.acctOrEmpty, ne_eq]
  split
  next x a_1 heq => simp_all only [reapZeroLamportAccounts_accts_some, ne_eq]
  next x heq =>
    split
    next x_1 a_1 heq_1 =>
      simp_all only
      (grind [Chain.acctOrEmpty, reapZeroLamportAccounts_accts_some])
    next x_1 heq_1 => simp_all only [not_true_eq_false]

theorem reap_pool_back (a : Chain) (pid k : Pubkey) (h : PoolIn (reapZeroLamportAccounts a) pid k) :
    PoolIn a pid k ∧ (reapZeroLamportAccounts a).acctOrEmpty k = a.acctOrEmpty k := by
  simp_all only [PoolIn, IsRecord, Chain.acctOrEmpty, ne_eq]
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  subst left_1
  split
  next x a_1 heq =>
    split
    next x_1 a_2 heq_1 =>
      simp_all only [reapZeroLamportAccounts_accts_some, Option.some.injEq, ne_eq,
        not_false_eq_true, and_true, and_self]
    next x_1 heq_1 => simp_all only [not_true_eq_false]
  next x heq =>
    simp_all only [not_true_eq_false, ByteArray.size_empty, false_and]
    split at left
    next x_1 a_1 heq_1 =>
      split at left_2
      next x_2 a_2 heq_2 =>
        split at right
        next x_3 a_3 heq_3 =>
          simp_all only [Option.some.injEq, reapZeroLamportAccounts_accts_some, reduceCtorEq, ne_eq,
            not_false_eq_true, and_true]
        next x_3 heq_3 => simp_all only [Option.some.injEq, reduceCtorEq]
      next x_2 heq_2 =>
        split at right
        next x_3 a_2 heq_3 => simp_all only [reduceCtorEq]
        next x_3 heq_3 => simp_all only [reduceCtorEq]
    next x_1 heq_1 =>
      split at left_2
      next x_2 a_1 heq_2 =>
        split at right
        next x_3 a_2 heq_3 => simp_all only [reduceCtorEq]
        next x_3 heq_3 => simp_all only [reduceCtorEq]
      next x_2 heq_2 =>
        split at right
        next x_3 a_1 heq_3 => simp_all only [not_true_eq_false]
        next x_3 heq_3 => simp_all only [not_true_eq_false]

theorem pastBound_base (dep : Deployment) (c : Chain) (cfg : Pubkey) (epoch : UInt64)
    (reached : Reached entry dep c)
    (active : IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG)
    (now : epoch.toNat = epochAt (configAt c cfg) c.slot) :
    PastBound dep c cfg epoch c := by
  have fwd : RunningEpochAtItsRate := runningEpochAtItsRate
  simp_all [RunningEpochAtItsRate]
  (grind [PastBound.mk, SameSchedule.refl, runningEpochAtItsRate, RunningEpochAtItsRate, epochNow,
      budget, rateIn])

theorem entry_pool_was (dep : Deployment) (same : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    (a b : Chain) (e : TxEntry) (step : EntryStep dep a e b) (cfg : Pubkey) (epoch : UInt64)
    (reachedA : Reached entry dep a)
    (ne : epochNow a cfg ≠ epoch.toNat) (k : Pubkey)
    (isB : PoolIn b dep.progId k) (kcfg : (poolAt b k).cfg = cfg) (kepoch : (poolAt b k).epoch = epoch) :
    PoolIn a dep.progId k ∧ (poolAt a k).cfg = cfg ∧ (poolAt a k).epoch = epoch ∧
    (poolAt b k).epochMintCap = (poolAt a k).epochMintCap := by
  have hisA : IsPool dep.progId a k :=
    by
    have h_use := step_newPool_running dep same notSystem a b e step k isB.2
    subst kcfg kepoch
    simp_all only [ne_eq]
    (grind [SamePool])
  have hwas : PoolIn a dep.progId k :=
    by
    have h_use := isPool_to_poolIn dep a k reachedA hisA
    subst kcfg kepoch
    simp_all only [ne_eq]
  have hsamePool : SamePool dep.progId a b k :=
    by
    have h_use := step_stays dep same notSystem a b e step k hwas
    subst kcfg kepoch
    simp_all only [ne_eq, SamePool, true_and, and_self]
  subst kcfg kepoch
  simp_all only [ne_eq, SamePool, true_and, and_self]

theorem pastBound_entry_caps_running (dep : Deployment) (c b : Chain) (cfg : Pubkey) (epoch : UInt64)
    (reachedB : Reached entry dep b)
    (schedB : SameSchedule (configAt c cfg) (configAt b cfg))
    (isNow : epochNow b cfg = epoch.toNat)
    (rateB : rateIn (configAt b cfg) epoch.toNat = rateIn (configAt c cfg) epoch.toNat)
    (L : List Pubkey) (nodup : L.Nodup)
    (here : ∀ k ∈ L, PoolIn b dep.progId k ∧ (poolAt b k).cfg = cfg ∧ (poolAt b k).epoch = epoch) :
    (L.map fun k => (poolAt b k).epochMintCap.toNat).sum ≤ budget (configAt c cfg) epoch.toNat := by
  have hrun :
    (L.map fun k => (poolAt b k).epochMintCap.toNat).sum ≤ budget (configAt b cfg) epoch.toNat :=
    by
    have h_use := runningEpochAtItsRate dep b cfg epoch L reachedB nodup here
    simp_all only [epochNow, rateIn, forall_const, budget]
  have hsched : scheduled (configAt b cfg) epoch.toNat = scheduled (configAt c cfg) epoch.toNat :=
    by
    have h_use := schedB.scheduled epoch.toNat
    simp_all only [budget]
  simp_all only [budget]

theorem pastBound_entry_caps_past (dep : Deployment) (c a b : Chain) (cfg : Pubkey) (epoch : UInt64) (e : TxEntry)
    (pb : PastBound dep c cfg epoch a) (step : EntryStep dep a e b)
    (ne : epochNow a cfg ≠ epoch.toNat)
    (L : List Pubkey) (nodup : L.Nodup)
    (here : ∀ k ∈ L, PoolIn b dep.progId k ∧ (poolAt b k).cfg = cfg ∧ (poolAt b k).epoch = epoch) :
    (L.map fun k => (poolAt b k).epochMintCap.toNat).sum ≤ budget (configAt c cfg) epoch.toNat := by
  have hsame : dep.entrypoint = entry :=
    by
    have h_use := pb.reached.1
    simp_all only [ne_eq]
  have hnotSys : dep.progId ≠ systemProgId :=
    by
    have h_use := pb.reached.2.1
    simp_all only [ne_eq, not_false_eq_true]
  have hwas :
    ∀ k ∈ L,
      PoolIn a dep.progId k ∧
        (poolAt a k).cfg = cfg ∧
          (poolAt a k).epoch = epoch ∧ (poolAt b k).epochMintCap = (poolAt a k).epochMintCap :=
    by
    intro k
    intro _
    have h_use := entry_pool_was dep hsame hnotSys a b e step cfg epoch pb.reached ne
    simp_all only [ne_eq, and_self]
  have hsumEq :
    (L.map fun k => (poolAt b k).epochMintCap.toNat).sum =
      (L.map fun k => (poolAt a k).epochMintCap.toNat).sum :=
    by
    have h_use := sum_caps_congr (fun k hk => (hwas k hk).2.2.2)
    simp_all only [ne_eq]
  have hbound :
    (L.map fun k => (poolAt a k).epochMintCap.toNat).sum ≤ budget (configAt c cfg) epoch.toNat :=
    by
    have h_use := pb.caps L nodup (fun k hk => ⟨(hwas k hk).1, (hwas k hk).2.1, (hwas k hk).2.2.1⟩)
    simp_all only [ne_eq]
  simp_all only [ne_eq]

theorem pastBound_entry_caps (dep : Deployment) (c a b : Chain) (cfg : Pubkey) (epoch : UInt64) (e : TxEntry)
    (pb : PastBound dep c cfg epoch a) (step : EntryStep dep a e b)
    (reachedB : Reached entry dep b)
    (schedB : SameSchedule (configAt c cfg) (configAt b cfg))
    (nowEq : epochNow b cfg = epochNow a cfg)
    (rateB : epochNow b cfg = epoch.toNat → rateIn (configAt b cfg) epoch.toNat = rateIn (configAt c cfg) epoch.toNat)
    (L : List Pubkey) (nodup : L.Nodup)
    (here : ∀ k ∈ L, PoolIn b dep.progId k ∧ (poolAt b k).cfg = cfg ∧ (poolAt b k).epoch = epoch) :
    (L.map fun k => (poolAt b k).epochMintCap.toNat).sum ≤ budget (configAt c cfg) epoch.toNat := by
  have h_use := pastBound_entry_caps_running dep c b cfg epoch reachedB schedB
  have h_use_1 := pastBound_entry_caps_past dep c a b cfg epoch e pb step
  simp_all
  (grind [])

theorem pastBound_entry (dep : Deployment) (c a b : Chain) (cfg : Pubkey) (epoch : UInt64) (e : TxEntry)
    (pb : PastBound dep c cfg epoch a) (step : EntryStep dep a e b) :
    PastBound dep c cfg epoch b := by
  have hsame : dep.entrypoint = entry :=
    by
    have h_use := pb.reached.1
    simp_all only
  have hnotSys : dep.progId ≠ systemProgId :=
    by
    have h_use := pb.reached.2.1
    simp_all only [ne_eq, not_false_eq_true]
  have hreachedB : Reached entry dep b :=
    by
    have h_use := reached_after pb.reached (.entry step (.nil b))
    simp_all only [ne_eq]
  have hfixed :
    IsRecord (b.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG ∧
      Kept (configAt a cfg) (configAt b cfg) :=
    by
    have h_use := step_fixed (Rel := fun _ _ => True) (fun _ _ _ => trivial) dep hsame hnotSys a b e step cfg
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) pb.active
    simp_all only [ne_eq, and_self]
  have hschedAB : SameSchedule (configAt a cfg) (configAt b cfg) :=
    by
    have h_use := kept_sameSchedule hfixed.2
    simp_all only [ne_eq]
  have hschedB : SameSchedule (configAt c cfg) (configAt b cfg) :=
    by
    have h_use := sameSchedule_trans pb.sched hschedAB
    simp_all only [ne_eq]
  have hslot : b.slot = a.slot :=
    by
    have h_use := step_slot dep hsame a b e step
    simp_all only [ne_eq]
  have hnowEq : epochNow b cfg = epochNow a cfg :=
    by
    have h_use := hschedAB.epochAt
    simp_all only [ne_eq, epochNow]
  have hrateAB :
    rateIn (configAt b cfg) (epochNow a cfg) = rateIn (configAt a cfg) (epochNow a cfg) :=
    by
    have h_use := step_rate_kept dep hsame hnotSys a b e step cfg pb.active
    simp_all only [ne_eq]
  have hrateB :
    epochNow b cfg = epoch.toNat →
      rateIn (configAt b cfg) epoch.toNat = rateIn (configAt c cfg) epoch.toNat :=
    by
    intro _
    have h_use := pb.rate
    simp_all only [ne_eq, forall_const]
  have h_use := pb.ge
  have h_use_1 := pastBound_entry_caps dep c a b cfg epoch e pb step hreachedB hschedB hnowEq hrateB
  simp_all only [ne_eq]
  obtain ⟨left, right⟩ := hfixed
  (grind [PastBound.mk])

theorem pastBound_reap_caps (dep : Deployment) (c a : Chain) (cfg : Pubkey) (epoch : UInt64)
    (pb : PastBound dep c cfg epoch a) (L : List Pubkey) (nodup : L.Nodup)
    (here : ∀ k ∈ L, PoolIn (reapZeroLamportAccounts a) dep.progId k ∧
      (poolAt (reapZeroLamportAccounts a) k).cfg = cfg ∧ (poolAt (reapZeroLamportAccounts a) k).epoch = epoch) :
    (L.map fun k => (poolAt (reapZeroLamportAccounts a) k).epochMintCap.toNat).sum ≤
    budget (configAt c cfg) epoch.toNat := by
  have hback :
    ∀ k ∈ L, PoolIn a dep.progId k ∧ (reapZeroLamportAccounts a).acctOrEmpty k = a.acctOrEmpty k :=
    by
    intro k
    intro _
    have h_use := reap_pool_back a dep.progId
    simp_all only [and_self]
  have hpoolEq : ∀ k ∈ L, poolAt (reapZeroLamportAccounts a) k = poolAt a k :=
    by
    intro k
    intro _
    simp_all only [poolAt]
  have hsumEq :
    (L.map fun k => (poolAt (reapZeroLamportAccounts a) k).epochMintCap.toNat).sum =
      (L.map fun k => (poolAt a k).epochMintCap.toNat).sum :=
    by
    have h_use := sum_caps_congr (fun k hk => congrArg EpochPool.epochMintCap (hpoolEq k hk))
    simp_all only
  have hbound :
    (L.map fun k => (poolAt a k).epochMintCap.toNat).sum ≤ budget (configAt c cfg) epoch.toNat :=
    by
    have h_use :=
      pb.caps L nodup
        (fun k hk =>
          ⟨(hback k hk).1, (hpoolEq k hk) ▸ (here k hk).2.1, (hpoolEq k hk) ▸ (here k hk).2.2⟩)
    simp_all only
  simp_all only

theorem pastBound_reap (dep : Deployment) (c a : Chain) (cfg : Pubkey) (epoch : UInt64)
    (pb : PastBound dep c cfg epoch a) :
    PastBound dep c cfg epoch (reapZeroLamportAccounts a) := by
  have hreachedB : Reached entry dep (reapZeroLamportAccounts a) :=
    by
    have h_use := reached_after pb.reached (.reap (.nil _))
    simp_all only
  have hcfg : (reapZeroLamportAccounts a).acctOrEmpty cfg = a.acctOrEmpty cfg :=
    by
    have h_use := reap_acct_of_nonzero a cfg pb.active.1
    simp_all only
  have hcfgAt : configAt (reapZeroLamportAccounts a) cfg = configAt a cfg := by
    simp_all only [configAt]
  have hslot : (reapZeroLamportAccounts a).slot = a.slot := by
    simp_all only [reapZeroLamportAccounts, beq_iff_eq]
  have hnow : epochNow (reapZeroLamportAccounts a) cfg = epochNow a cfg := by
    simp_all only [epochNow]
  have h_use := pb.active
  have h_use_1 := pb.sched
  have h_use_2 := pb.ge
  have h_use_3 := pb.rate
  have h_use_4 := pastBound_reap_caps dep c a cfg epoch pb
  (grind [PastBound.mk])

theorem pastBound_time (dep : Deployment) (c a b : Chain) (cfg : Pubkey) (epoch : UInt64)
    (pb : PastBound dep c cfg epoch a) (slot : a.slot.toNat ≤ b.slot.toNat) (accts : b.accts = a.accts) :
    PastBound dep c cfg epoch b := by
  have hreachedB : Reached entry dep b :=
    by
    have h_use := reached_after pb.reached (.time slot accts (.nil _))
    simp_all only
  have hacct : ∀ k, b.acctOrEmpty k = a.acctOrEmpty k :=
    by
    intro k
    simp_all only [Chain.acctOrEmpty]
  have hcfgAt : configAt b cfg = configAt a cfg := by simp_all only [configAt]
  have hmono : epochNow a cfg ≤ epochNow b cfg :=
    by
    have h_use := epochAt_mono (configAt a cfg) slot
    simp_all only [epochNow]
  have h_use := pb.active
  have h_use_1 := pb.sched
  have h_use_2 := pb.ge
  have h_use_3 := pb.rate
  have h_use_4 := pb.caps
  simp_all only [PoolIn, poolAt]
  apply Percolator.Incentives.PastBound.mk
  · simp_all only
  · simp_all only
  · simp_all only
  · (omega)
  · intro a_1
    simp_all only
    (omega)
  · intro L a_1 a_2
    simp_all only [PoolIn, poolAt]
    (grind [PastBound.mk, PoolIn, poolAt])

theorem pastBound_carry (dep : Deployment) (c a b : Chain) (es : List TxEntry) (cfg : Pubkey) (epoch : UInt64)
    (path : HistoryPath (EntryStep dep) a es b) (pb : PastBound dep c cfg epoch a) :
    PastBound dep c cfg epoch b := by
  set_option tactic.hygienic false in induction path
  · simp_all only
  · (grind [pastBound_entry, pastBound_reap, pastBound_time])
  · (grind [pastBound_entry, pastBound_reap, pastBound_time])
  · (grind [pastBound_entry, pastBound_reap, pastBound_time])

theorem pastBound_of_path (dep : Deployment) (c c' : Chain) (history : List TxEntry) (cfg : Pubkey) (epoch : UInt64)
    (reached : Reached entry dep c) (path : HistoryPath (EntryStep dep) c history c')
    (active : IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG)
    (now : epoch.toNat = epochAt (configAt c cfg) c.slot) :
    PastBound dep c cfg epoch c' := by
  have fwd : PastBound dep c cfg epoch c := pastBound_base dep c cfg epoch reached active now
  (grind [pastBound_base, pastBound_carry])

theorem pool_minted_le_cap (dep : Deployment) (c : Chain) (k : Pubkey)
    (reached : Reached entry dep c) (pool : PoolIn c dep.progId k) :
    (poolAt c k).totalMinted.toNat ≤ (poolAt c k).epochMintCap.toNat := by
  have h_use := ((epochInv_of_reached dep c reached).pool k pool.2).paid
  simp_all only

theorem sum_minted_le_caps (dep : Deployment) (c : Chain) (pools : List Pubkey)
    (reached : Reached entry dep c)
    (here : ∀ k ∈ pools, PoolIn c dep.progId k) :
    (pools.map fun k => (poolAt c k).totalMinted.toNat).sum ≤
    (pools.map fun k => (poolAt c k).epochMintCap.toNat).sum := by
  set_option tactic.hygienic false in induction pools
  ·
    simp_all only [List.not_mem_nil, false_implies, implies_true, List.map_nil, List.sum_nil,
      Std.le_refl]
  · simp_all
    obtain ⟨left, right⟩ := here
    have fwd : (poolAt c head).totalMinted.toNat ≤ (poolAt c head).epochMintCap.toNat :=
      pool_minted_le_cap dep c head reached left
    (grind [pool_minted_le_cap, Nat.add_le_add])

theorem pastEpoch_aux (dep : Deployment) (c c' : Chain) (history : List TxEntry) (cfg : Pubkey)
    (epoch : UInt64) (pools : List Pubkey)
    (reached : Reached entry dep c) (path : HistoryPath (EntryStep dep) c history c')
    (active : IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG)
    (now : epoch.toNat = epochAt (configAt c cfg) c.slot)
    (nodup : pools.Nodup)
    (here : ∀ k ∈ pools, PoolIn c' dep.progId k ∧ (poolAt c' k).cfg = cfg ∧ (poolAt c' k).epoch = epoch) :
    let a := configAt c cfg
    let most := scheduled a epoch.toNat *
      (inForce a.activeMintBps a.pendingMintBps a.pendingMintActivateEpoch epoch.toNat).toNat / FULL
    (pools.map fun k => (poolAt c' k).epochMintCap.toNat).sum ≤ most ∧
    (pools.map fun k => (poolAt c' k).totalMinted.toNat).sum ≤ most := by
  intro a
  intro most
  have hpb : PastBound dep c cfg epoch c' :=
    by
    have h_use := pastBound_of_path dep c c' history cfg epoch reached path active now
    simp_all only
  have hcaps :
    (pools.map fun k => (poolAt c' k).epochMintCap.toNat).sum ≤
      budget (configAt c cfg) epoch.toNat :=
    by
    have h_use := hpb.caps pools nodup here
    simp_all only [budget, rateIn]
  have hminted :
    (pools.map fun k => (poolAt c' k).totalMinted.toNat).sum ≤
      (pools.map fun k => (poolAt c' k).epochMintCap.toNat).sum :=
    by
    have h_use := sum_minted_le_caps dep c' pools hpb.reached (fun k hk => (here k hk).1)
    simp_all only [budget, rateIn]
  simp_all only [budget, rateIn, true_and, ge_iff_le, most, a]
  (omega)

theorem pastEpochAtItsRate : PastEpochAtItsRate := by
  intro dep
  intro c
  intro c'
  intro history
  intro cfg
  intro epoch
  intro pools
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro a
  intro most
  rename_i a_1 a_2 a_3 a_4 a_5 a_6
  simp_all only [most, a]
  have fwd :
    have a := configAt c cfg;
    have most :=
      scheduled a epoch.toNat *
          (inForce a.activeMintBps a.pendingMintBps a.pendingMintActivateEpoch epoch.toNat).toNat /
        FULL;
    List.sum (List.map (fun (k : Pubkey) => (poolAt c' k).epochMintCap.toNat) pools) ≤ most ∧
      List.sum (List.map (fun (k : Pubkey) => (poolAt c' k).totalMinted.toNat) pools) ≤ most :=
    pastEpoch_aux dep c c' history cfg epoch pools a_1 a_2 a_3 a_4 a_5 a_6
  simp_all only [and_self]

end Percolator.Incentives
