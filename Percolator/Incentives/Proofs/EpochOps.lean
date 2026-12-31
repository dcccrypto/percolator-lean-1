import Percolator.Incentives.Proofs.EpochStep
import Percolator.Incentives.Proofs.Pools

/-!
# Percolator.Incentives.Proofs.EpochOps

Each of the fourteen ops keeps the invariant behind `EpochWithinSchedule`.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

section
variable {pid : Pubkey} {c c' : Chain} {k : Pubkey}

theorem nothing_size {n : Nat} (size : (c.acctOrEmpty k).data.size = n) (other : n ∉ [208, 104, 168]) :
    Nothing pid c k := fun _ listed => absurd (size ▸ listed) other

theorem nothing_owner (other : (c.acctOrEmpty k).owner ≠ pid) : Nothing pid c k := fun own => absurd own other

theorem quiet_same (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Quiet pid c c' k :=
  .inl ⟨by rw [same], by rw [same], fun live => by rwa [same]⟩

theorem quiet_sizes {n m : Nat} (before : (c.acctOrEmpty k).data.size = n) (after : (c'.acctOrEmpty k).data.size = m)
    (b : n ∉ [208, 104, 168]) (a : m ∉ [208, 104, 168]) : Quiet pid c c' k :=
  .inr ⟨nothing_size before b, nothing_size after a⟩

end

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {i : Fin n} {R : Type}
  {read : ByteArray → R}

theorem committed_slot (d : Attempt entry op n) : d.committed.slot = d.c.slot := by
  unfold Attempt.committed
  split <;> rfl

theorem quiet_rest {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (out : k ∉ keys) :
    Quiet d.pid d.c d.committed k := quiet_same (only k out)

/-- A record made now, of a size that the invariant does not look at. -/
theorem quiet_new (program : d.pid ≠ systemProgId) {rent : RentSysvar} {size : UInt64}
    (new : New rent d.pid size (d.account i read)) (other : size.toNat ∉ [208, 104, 168]) :
    Quiet d.pid d.c d.committed (d.account i read).key :=
  .inr ⟨nothing_owner fun own => program (own.symm.trans new.1.1), nothing_size new.2.2.1 other⟩

theorem quiet_paid {amount : Nat} (paid : Paid (d.account i read) amount)
    (empty : 0 < amount → (d.account i read).old.data.size = 0) :
    Quiet d.pid d.c d.committed (d.account i read).key := by
  by_cases none : amount = 0
  · refine quiet_same ?_
    obtain ⟨sum, only⟩ := paid
    have lamports : (d.account i read).committed.lamports = (d.account i read).old.lamports :=
      UInt64.toNat_inj.mp (by omega)
    rw [lamports] at only
    exact only
  · have before := empty (Nat.pos_of_ne_zero none)
    have after : (d.account i read).committed.data.size = 0 := by
      rw [paid.2]
      exact before
    exact quiet_sizes before after (by decide) (by decide)

theorem quiet_gained (h : d.ok)
    (only : (d.account i read).new =
      { (d.account i read).old with lamports := (d.account i read).new.lamports })
    (kept : (d.account i read).new.lamports ≠ 0) : Quiet d.pid d.c d.committed (d.account i read).key := by
  have now : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
    (d.after_survivor h kept).symm
  refine .inl ⟨?_, ?_, fun _ => now ▸ kept⟩
  · rw [now]
    exact congrArg (·.owner) only
  · rw [now]
    exact congrArg (·.data) only

/-- A record that was there before. -/
theorem rec_before {size : UInt64} {tag : UInt32} (record : IsRecord (d.account i read).old d.pid size tag) :
    Rec d.pid d.c (d.account i read).key size tag := record.2

theorem rec_written (h : d.ok) {size : UInt64} {tag tag' : UInt32}
    (record : IsRecord (d.account i read).old d.pid size tag) (only : (d.account i read).OnlyDataChanges)
    (marker : byteArrayReadU32 (d.account i read).new.data 0 = tag') :
    Rec d.pid d.committed (d.account i read).key size tag' ∧
      (d.committed.acctOrEmpty (d.account i read).key).lamports ≠ 0 := by
  have now := now_data h only
  unfold Rec
  rw [now]
  have owner : (d.account i read).new.owner = (d.account i read).old.owner := congrArg (·.owner) only.2.1
  have lamports : (d.account i read).new.lamports = (d.account i read).old.lamports :=
    congrArg (·.lamports) only.2.1
  exact ⟨⟨owner.trans record.2.1, only.2.2.trans record.2.2.1, marker⟩, lamports ▸ record.1⟩

theorem rec_new (h : d.ok) {rent : RentSysvar} {size : UInt64} {tag : UInt32}
    (new : New rent d.pid size (d.account i read)) (survives : (d.account i read).Survives)
    (marker : byteArrayReadU32 (d.account i read).new.data 0 = tag) :
    Rec d.pid d.committed (d.account i read).key size tag ∧
      (d.committed.acctOrEmpty (d.account i read).key).lamports ≠ 0 := by
  have now : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
    (d.after_survivor h survives).symm
  refine ⟨⟨new.2.1, new.2.2.1, ?_⟩, ?_⟩
  · rw [now]
    exact marker
  · rw [now]
    exact survives

end

/-- An account that was unused holds no record. -/
theorem unused_apart {pid : Pubkey} {c : Chain} {k : Pubkey} (program : pid ≠ systemProgId)
    (system : (c.acctOrEmpty k).owner = systemProgId) : ¬IsCfg pid c k ∧ ¬IsTarget pid c k ∧ ¬IsPool pid c k := by
  have other : ∀ size tag, ¬Rec pid c k size tag := fun _ _ r => program (r.1.symm.trans system)
  exact ⟨fun h => h.elim (other _ _) (other _ _), other _ _, other _ _⟩

theorem rsv_of {pid : Pubkey} {c : Chain} {g k : Pubkey} (is : IsTarget pid c k) (mine : (targetAt c k).cfg = g) :
    rsv pid c g k = reserved (targetAt c k).activeWeight (targetAt c k).pendingWeight
      (targetAt c k).pendingActivateEpoch := ite_eq_left ⟨is, mine⟩

theorem cnt_of {pid : Pubkey} {c : Chain} {g k : Pubkey} (is : IsTarget pid c k) (mine : (targetAt c k).cfg = g) :
    cnt pid c g k = 1 := ite_eq_left ⟨is, mine⟩

theorem cnt_none {pid : Pubkey} {c : Chain} {g k : Pubkey} (none : ¬IsTarget pid c k) : cnt pid c g k = 0 :=
  ite_eq_right fun h => none h.1

theorem rsv_none {pid : Pubkey} {c : Chain} {g k : Pubkey} (none : ¬IsTarget pid c k) : rsv pid c g k = 0 :=
  ite_eq_right fun h => none h.1

theorem weight_le_reserved (c : Chain) (k : Pubkey) (e : Nat) :
    weightAt c k e ≤ reserved (targetAt c k).activeWeight (targetAt c k).pendingWeight
      (targetAt c k).pendingActivateEpoch := inForce_le_reserved _ _ _ _

/-! ### The fourteen ops -/

theorem init_epoch (d : Init) (h : d.ok) (inv : EpochInv d.pid d.c) : EpochInv d.pid d.committed := by
  obtain ⟨data, marker, -, -, -, -, -, -, -, -, -, -, delay, max, -, active, pending, -, count, -, weight, only⟩ :=
    init_effect d h
  obtain ⟨-, -, -, -, -, record, -, -, -, -, -, wait, -, most⟩ := init_onlyIf d h
  have written := rec_written h record data marker
  have now : configAt d.committed d.cfg.key = d.cfg.after := by
    unfold configAt
    rw [now_data h data]
    rfl
  refine keeps_new (c := d.c) (g := d.cfg.key) (committed_slot d) (fun k ne => quiet_rest only (by simpa using
    ne)) (rec_before record)
    written.1 written.2 ?_ ?_ inv
  · unfold wr
    rw [now, weight]
    rfl
  · rw [Bounded, RatesWithin, now, active, pending, count, max, delay]
    exact ⟨⟨by decide, by decide⟩, Nat.zero_le _, most, wait⟩

theorem openCheckpoint_epoch (d : OpenCheckpoint) (program : d.pid ≠ systemProgId) (h : d.ok)
    (inv : EpochInv d.pid d.c) : EpochInv d.pid d.committed := by
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := openCheckpoint_effect d h
  refine keeps_quiet (c := d.c) (fun k => ?_) (committed_slot d) inv
  by_cases chk : k = d.chk.key
  · subst chk
    exact quiet_new program new (by decide)
  by_cases owner : k = d.owner.key
  · subst owner
    exact quiet_paid paid (openCheckpoint_payer d h)
  exact quiet_rest only (by simp [chk, owner])

theorem closeCheckpoint_epoch (d : CloseCheckpoint) (program : d.pid ≠ systemProgId) (h : d.ok)
    (inv : EpochInv d.pid d.c) : EpochInv d.pid d.committed := by
  obtain ⟨closed, sum, paid, only⟩ := closeCheckpoint_effect d h
  obtain ⟨-, -, -, -, -, -, -, record, -⟩ := closeCheckpoint_onlyIf d h
  refine keeps_quiet (c := d.c) (fun k => ?_) (committed_slot d) inv
  by_cases chk : k = d.chk.key
  · subst chk
    exact .inr ⟨nothing_size record.2.2.1 (by decide), nothing_owner fun own => program (own.symm.trans closed.2.2)⟩
  by_cases owner : k = d.owner.key
  · subst owner
    refine quiet_gained h paid fun zero => record.1 (UInt64.toNat_inj.mp ?_)
    have z : d.owner.new.lamports.toNat = 0 := by rw [zero]; rfl
    show d.chk.old.lamports.toNat = 0
    omega
  exact quiet_rest only (by simp [chk, owner])

theorem closeApplied_epoch (d : CloseApplied) (program : d.pid ≠ systemProgId) (h : d.ok)
    (inv : EpochInv d.pid d.c) : EpochInv d.pid d.committed := by
  obtain ⟨closed, sum, paid, only⟩ := closeApplied_effect d h
  obtain ⟨-, -, -, -, -, record, -⟩ := closeApplied_onlyIf d h
  refine keeps_quiet (c := d.c) (fun k => ?_) (committed_slot d) inv
  by_cases applied : k = d.applied.key
  · subst applied
    exact .inr ⟨nothing_size record.2.2.1 (by decide), nothing_owner fun own => program (own.symm.trans closed.2.2)⟩
  by_cases payer : k = d.payer.key
  · subst payer
    refine quiet_gained h paid fun zero => record.1 (UInt64.toNat_inj.mp ?_)
    have z : d.payer.new.lamports.toNat = 0 := by rw [zero]; rfl
    show d.applied.old.lamports.toNat = 0
    omega
  exact quiet_rest only (by simp [applied, payer])

theorem vetoRate_epoch (d : VetoRate) (h : d.ok) (inv : EpochInv d.pid d.c) : EpochInv d.pid d.committed := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, -⟩ := vetoRate_onlyIf d h
  obtain ⟨after, data, only⟩ := vetoRate_effect d h
  have written := rec_written h record data (vetoRate_keeps d h)
  have now : configAt d.committed d.cfg.key = d.cfg.after := by
    unfold configAt
    rw [now_data h data]
    rfl
  have was : configAt d.c d.cfg.key = d.cfg.before := rfl
  refine keeps_rate (c := d.c) (g := d.cfg.key) (committed_slot d) (fun k ne => quiet_rest only (by simpa using
    ne)) (rec_before record)
    written.1 written.2 ?_ ?_ ?_ (fun r => ?_) (by rw [now, was, after]) inv
  · rw [now, was, after]
    exact SameSchedule.refl _
  · unfold wr
    rw [now, was, after]
  · obtain ⟨-, -, -, -, later, -⟩ := vetoRate_onlyIf d h
    have current : epochNow d.c d.cfg.key = epochAt d.cfg.before d.c.slot := rfl
    unfold rateIn
    rw [now, was, after, current]
    show (inForce d.cfg.before.activeMintBps 0 0 _).toNat = (inForce _ _ _ _).toNat
    unfold inForce
    rw [ite_eq_right fun h => h.1 rfl, ite_eq_right fun h => by omega]
  · rw [now, after]
    exact ⟨⟨r.1.1, Nat.zero_le _⟩, r.2⟩

theorem applyRate_epoch (d : ApplyRate) (program : d.pid ≠ systemProgId) (h : d.ok)
    (inv : EpochInv d.pid d.c) : EpochInv d.pid d.committed := by
  obtain ⟨new, -⟩ := applyRate_marks d h
  obtain ⟨activeEq, pendingEq, activate, after, data, paid, only⟩ := applyRate_rate d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, delay, -, -, -, -, -, most, -⟩ := applyRate_onlyIf d h
  have written := rec_written h record data (applyRate_keeps d h)
  have now : configAt d.committed d.cfg.key = d.cfg.after := by
    unfold configAt
    rw [now_data h data]
    rfl
  have was : configAt d.c d.cfg.key = d.cfg.before := rfl
  refine keeps_rate (c := d.c) (g := d.cfg.key) (committed_slot d) (fun k ne => ?_) (rec_before record)
    written.1 written.2 ?_ ?_ ?_ (fun r => ?_) (by rw [now, was, after]) inv
  · by_cases mark : k = d.applied.key
    · subst mark
      exact quiet_new program new (by decide)
    by_cases payer : k = d.payer.key
    · subst payer
      exact quiet_paid paid (applyRate_payer d h)
    exact quiet_rest only (by simp [ne, mark, payer])
  · rw [now, was, after]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · unfold wr
    rw [now, was, after]
  · have current : epochNow d.c d.cfg.key = epochAt d.cfg.before d.c.slot := rfl
    unfold rateIn
    rw [now, was, current]
    have later : ¬(d.cfg.after.pendingMintActivateEpoch ≠ 0 ∧
        d.cfg.after.pendingMintActivateEpoch.toNat ≤ epochAt d.cfg.before d.c.slot) := fun h => by omega
    unfold inForce at activeEq ⊢
    rw [ite_eq_right later, activeEq]
  · rw [now]
    refine ⟨⟨?_, pendingEq ▸ most⟩, by rw [after]; exact r.2⟩
    rw [activeEq]
    unfold inForce
    split
    · exact r.1.2
    · exact r.1.1

theorem openPool_epoch (d : OpenPool) (program : d.pid ≠ systemProgId) (h : d.ok)
    (one : OnePool d.pid d.committed) (inv : EpochInv d.pid d.c) : EpochInv d.pid d.committed := by
  have allowed := openPool_onlyIf d h
  obtain ⟨-, -, -, -, -, -, -, -, -, cfgRecord, targetRecord, mine, -, unused, len, started, epoch, -, rate, -⟩ :=
    allowed
  obtain ⟨new, survives, marker, cfg, target, at_, cap, -, minted, paid, only⟩ := openPool_effect d h
  obtain ⟨-, -, -, -, -, -, data, -, tdata, -⟩ := openPool_both d h
  obtain ⟨settled, kept, -⟩ := openPool_settles d h
  have written := rec_written h cfgRecord data (openPool_keeps d h).1
  have twritten := rec_written h targetRecord tdata (openPool_keeps d h).2
  have apart := unused_apart (c := d.c) (k := d.pool.key) program unused.1
  have made := rec_new h new survives marker
  -- first the config and the target, then the pool
  let mid : Chain := { d.c with
    accts := fun k => if k = d.cfg.key ∨ k = d.target.key then d.committed.accts k else d.c.accts k
    keysConsistent := fun k a found => by
      by_cases is : k = d.cfg.key ∨ k = d.target.key
      · rw [ite_eq_left is] at found
        exact d.committed.keysConsistent k a found
      · rw [ite_eq_right is] at found
        exact d.c.keysConsistent k a found }
  have new_at (k : Pubkey) (is : k = d.cfg.key ∨ k = d.target.key) :
      mid.acctOrEmpty k = d.committed.acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    simp only [mid, ite_eq_left is]
  have old_at (k : Pubkey) (a : k ≠ d.cfg.key) (b : k ≠ d.target.key) : mid.acctOrEmpty k = d.c.acctOrEmpty k := by
    have no : ¬(k = d.cfg.key ∨ k = d.target.key) := fun h => h.elim a b
    unfold Chain.acctOrEmpty
    simp only [mid, ite_eq_right no]
  have cfgAt := new_at d.cfg.key (.inl rfl)
  have targetAt_ := new_at d.target.key (.inr rfl)
  have now_cfg : configAt mid d.cfg.key = d.cfg.after := by
    unfold configAt
    rw [cfgAt, now_data h data]
    rfl
  have now_target : targetAt mid d.target.key = d.target.after := by
    unfold targetAt
    rw [targetAt_, now_data h tdata]
    rfl
  have was_cfg : configAt d.c d.cfg.key = d.cfg.before := rfl
  have was_target : targetAt d.c d.target.key = d.target.before := rfl
  have cfgAfter := (openPool_target_names d h).2.2
  have names := (openPool_target_names d h).1
  have current : d.epoch = epochNow d.c d.cfg.key := epoch
  have midCfg : Rec d.pid mid d.cfg.key IncentiveConfig.size CONFIG := by
    have r := written.1
    unfold Rec at r ⊢
    rw [cfgAt]
    exact r
  have midTarget : IsTarget d.pid mid d.target.key := by
    have r := twritten.1
    unfold IsTarget Rec at *
    rw [targetAt_]
    exact r
  -- the weight of the current epoch stays
  have sameWeight : weightAt mid d.target.key d.epoch = d.weight := by
    unfold weightAt
    rw [now_target]
    change _ = (inForce d.target.before.activeWeight d.target.before.pendingWeight
      d.target.before.pendingActivateEpoch d.epoch).toNat
    by_cases due : d.Due
    · have old : inForce d.target.before.activeWeight d.target.before.pendingWeight
          d.target.before.pendingActivateEpoch d.epoch = d.target.before.pendingWeight := ite_eq_left due
      have new : inForce d.target.before.pendingWeight 0 0 d.epoch = d.target.before.pendingWeight :=
        ite_eq_right (fun x => x.1 rfl)
      rw [(settled due).1, old]
      exact congrArg UInt64.toNat new
    · rw [(kept due).1]
  -- what the record holds, before and after
  have book : d.cfg.after.weightReserve.toNat + reserved d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch = d.cfg.before.weightReserve.toNat +
        reserved d.target.after.activeWeight d.target.after.pendingWeight d.target.after.pendingActivateEpoch ∧
      d.cfg.after.weightReserve.toNat ≤ d.cfg.before.weightReserve.toNat := by
    by_cases due : d.Due
    · obtain ⟨target', sum, -⟩ := settled due
      have new_held : reserved d.target.after.activeWeight d.target.after.pendingWeight
          d.target.after.pendingActivateEpoch = d.target.before.pendingWeight.toNat := by
        rw [target']
        unfold reserved
        rw [ite_eq_right (fun x => x.1 rfl)]
      have le := pending_le_reserved d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch due.1
      rw [new_held]
      exact ⟨sum, by omega⟩
    · rw [(kept due).1, (kept due).2]
      exact ⟨rfl, Nat.le_refl _⟩
  have old_rsv := rsv_of (g := d.cfg.key) (rec_before targetRecord) (was_target ▸ mine)
  have mine' : (targetAt mid d.target.key).cfg = d.cfg.key := by
    rw [now_target, names]
    exact mine
  have new_rsv := rsv_of midTarget mine'
  rw [was_target] at old_rsv
  rw [now_target] at new_rsv
  have midInv : EpochInv d.pid mid := by
    refine keeps_cfg (c := d.c) (g := d.cfg.key) (t := d.target.key) ?_ inv
    refine
      { slot := rfl, others := fun k a b => quiet_same (old_at k a b), was := .inl (rec_before cfgRecord),
        is := .inl midCfg, lamports := cfgAt ▸ written.2,
        active := fun _ => ⟨midCfg, ?_, ?_⟩, apart := ?_, target := ?_, book := ?_,
        tally := by
          rw [now_cfg, was_cfg, cnt_of (rec_before targetRecord) (was_target ▸ mine), cnt_of midTarget mine', cfgAfter]
        bounds := fun r => by
          rw [now_cfg, cfgAfter]
          exact r }
    · rw [now_cfg, was_cfg, cfgAfter]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [now_cfg, was_cfg, cfgAfter]
      rfl
    · exact ⟨fun a => cfg_not_target a (rec_before targetRecord), target_not_pool (rec_before targetRecord),
        fun a => cfg_not_target a midTarget, target_not_pool midTarget⟩
    · refine .inr (.inl ⟨midTarget, targetAt_ ▸ twritten.2, mine', fun _ => ⟨was_target ▸ mine, ?_⟩⟩)
      rw [← current, sameWeight]
      rfl
    · have most := (inv.reserve d.cfg.key (.inl (rec_before cfgRecord))).2
      unfold wr at most ⊢
      rw [was_cfg] at most ⊢
      rw [now_cfg, old_rsv, new_rsv]
      exact ⟨book.1, Nat.le_trans book.2 most⟩
  -- the pool
  have poolApart : d.pool.key ≠ d.cfg.key ∧ d.pool.key ≠ d.target.key :=
    ⟨fun eq => apart.1 (eq ▸ .inl (rec_before cfgRecord)), fun eq => apart.2.1 (eq ▸ rec_before targetRecord)⟩
  have poolMid : mid.acctOrEmpty d.pool.key = d.c.acctOrEmpty d.pool.key := old_at _ poolApart.1 poolApart.2
  have unusedMid := unused_apart (c := mid) (k := d.pool.key) program (by rw [poolMid]; exact unused.1)
  have others : ∀ k, k ≠ d.pool.key → Quiet d.pid mid d.committed k := by
    intro k ne
    by_cases changed : k = d.cfg.key ∨ k = d.target.key
    · exact quiet_same (new_at k changed).symm
    have same := old_at k (fun e => changed (.inl e)) (fun e => changed (.inr e))
    have before : Quiet d.pid d.c d.committed k := by
      by_cases payer : k = d.payer.key
      · subst payer
        exact quiet_paid paid (openPool_payer d h)
      exact quiet_rest only (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨ne, payer, fun e => changed (.inl e), fun e => changed (.inr e)⟩)
    unfold Quiet Nothing at before ⊢
    rw [same]
    exact before
  have now : poolAt d.committed d.pool.key = d.pool.after := by
    unfold poolAt
    rw [show d.committed.acctOrEmpty d.pool.key = d.pool.new from (d.after_survivor h survives).symm]
    rfl
  have cfgKept := (others d.cfg.key (Ne.symm poolApart.1)).keep counted_config midCfg
  have targetKept := (others d.target.key (Ne.symm poolApart.2)).keep counted_target midTarget
  have cfgSame : configAt d.committed d.cfg.key = d.cfg.after := (sameData cfgKept.2.1).1.trans now_cfg
  have targetSame : targetAt d.committed d.target.key = d.target.after := (sameData targetKept.2.1).2.1.trans now_target
  have slot : d.committed.slot = d.c.slot := committed_slot d
  have epochNat : (poolAt d.committed d.pool.key).epoch.toNat = d.epoch := by
    rw [now, at_]
    rfl
  have midNow : epochNow d.committed d.cfg.key = d.epoch := by
    unfold epochNow
    rw [cfgSame, slot, cfgAfter, current]
    rfl
  refine keeps_pool (c := mid) (p := d.pool.key) slot others ⟨unusedMid.1, unusedMid.2.1⟩ made.1 one (fun _ => ?_)
    (fun was => absurd was unusedMid.2.2) (fun _ => ?_) midInv
  · have poolCfg : (poolAt d.committed d.pool.key).cfg = d.cfg.key := by rw [now, cfg]
    refine ⟨poolCfg ▸ cfgKept.1, ?_, ?_, fun _ _ => ?_,
      by rw [poolCfg, cfgSame, slot, cfgAfter]
         exact started⟩
    · rw [epochNat, poolCfg]
      exact Nat.le_of_eq midNow.symm
    · rw [now, minted]
      exact Nat.zero_le _
    have poolTarget : (poolAt d.committed d.pool.key).target = d.target.key := by rw [now, target]
    refine ⟨poolTarget ▸ targetKept.1, ?_, ?_⟩
    · rw [poolTarget, targetSame, poolCfg, names]
      exact mine
    · have weight : weightAt d.committed d.target.key d.epoch = d.weight := by
        rw [← sameWeight]
        unfold weightAt
        rw [targetSame, now_target]
      rw [poolCfg, poolTarget, epochNat, cfgSame, weight, now, cap, cfgAfter]
      exact ⟨Nat.le_refl _, rate⟩
  · have poolCfg : (poolAt d.committed d.pool.key).cfg = d.cfg.key := by rw [now, cfg]
    rw [epochNat, poolCfg]
    exact midNow.symm

/-- A pool of which only the scores and the minted amount change. -/
theorem keeps_written {pid : Pubkey} {c c' : Chain} {p : Pubkey} (slot : c'.slot = c.slot)
    (others : ∀ k, k ≠ p → Quiet pid c c' k) (was : IsPool pid c p) (is : IsPool pid c' p) (one : OnePool pid c')
    (same : (poolAt c' p).cfg = (poolAt c p).cfg ∧ (poolAt c' p).target = (poolAt c p).target ∧
      (poolAt c' p).epoch = (poolAt c p).epoch ∧ (poolAt c' p).epochMintCap = (poolAt c p).epochMintCap)
    (paid : (poolAt c' p).totalMinted.toNat ≤ (poolAt c p).epochMintCap.toNat)
    (inv : EpochInv pid c) : EpochInv pid c' := by
  have apart : ¬IsCfg pid c p ∧ ¬IsTarget pid c p :=
    ⟨fun a => cfg_not_pool a was, fun a => target_not_pool a was⟩
  obtain ⟨cfg, target, epoch, cap⟩ := same
  refine keeps_pool slot others apart is one (fun _ => ?_) (fun _ => ⟨cfg, epoch, cap⟩)
    (fun none => absurd was none) inv
  obtain ⟨config, past, -, backed, born⟩ := inv.pool p was
  have kept := (others _ fun eq => apart.1 (eq ▸ .inl config)).keep counted_config config
  have schedule : configAt c' (poolAt c p).cfg = configAt c (poolAt c p).cfg := (sameData kept.2.1).1
  have when_ : epochNow c' (poolAt c p).cfg = epochNow c (poolAt c p).cfg := by
    unfold epochNow
    rw [slot, schedule]
  refine ⟨cfg ▸ kept.1, ?_, cap ▸ paid, ?_, ?born⟩
  case born =>
    rw [cfg, schedule, slot]
    exact born
  · rw [cfg, epoch, when_]
    exact past
  intro current positive
  rw [cfg, epoch, when_] at current
  rw [cap] at positive
  obtain ⟨there, tcfg, bound⟩ := backed current positive
  have quiet := (others _ fun eq => apart.2 (eq ▸ there)).keep counted_target there
  have tsame : targetAt c' (poolAt c p).target = targetAt c (poolAt c p).target := (sameData quiet.2.1).2.1
  unfold Backed weightAt
  rw [cfg, target, epoch, cap, schedule, tsame]
  exact ⟨quiet.1, tcfg, bound⟩

theorem submit_epoch (d : Submit) (h : d.ok) (one : OnePool d.pid d.committed) (inv : EpochInv d.pid d.c) :
    EpochInv d.pid d.committed := by
  obtain ⟨-, -, -, -, -, -, ⟨-, poolRecord, -⟩, ready, -⟩ := submit_onlyIf d h
  obtain ⟨-, poolEq, poolData, -, -, -, -, -, -, -, -, -, chkData, only⟩ := submit_scores d h
  have written := rec_written h poolRecord poolData (submit_poolStays d h)
  have now : poolAt d.committed d.pool.key = d.pool.after := by
    unfold poolAt
    rw [now_data h poolData]
    rfl
  have was : poolAt d.c d.pool.key = d.pool.before := rfl
  have paid := (inv.pool d.pool.key (rec_before poolRecord)).paid
  refine keeps_written (c := d.c) (p := d.pool.key) (committed_slot d) (fun k ne => ?_) (rec_before poolRecord)
    written.1 one ?_ ?_ inv
  · by_cases chk : k = d.chk.key
    · subst chk
      refine quiet_sizes ready.1.2.2.1 ?_ (m := ReceiptCheckpoint.size.toNat) (by decide) (by decide)
      rw [now_data h chkData, chkData.2.2]
      exact ready.1.2.2.1
    exact quiet_rest only (by simp [ne, chk])
  · rw [now, was, poolEq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [now, poolEq]
    exact paid

theorem claim_epoch (d : Claim) (h : d.ok) (one : OnePool d.pid d.committed) (inv : EpochInv d.pid d.c) :
    EpochInv d.pid d.committed := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, poolRecord, chkRecord, -, -, -, -, -, -, -, -⟩,
      -, -, -, -, within⟩ := claim_onlyIf d h
  obtain ⟨-, chkData, minted, poolEq, poolData, -, only⟩ := claim_effect d h
  have written := rec_written h poolRecord poolData (claim_poolStays d h)
  have now : poolAt d.committed d.pool.key = d.pool.after := by
    unfold poolAt
    rw [now_data h poolData]
    rfl
  have was : poolAt d.c d.pool.key = d.pool.before := rfl
  refine keeps_written (c := d.c) (p := d.pool.key) (committed_slot d) (fun k ne => ?_) (rec_before poolRecord)
    written.1 one ?_ ?_ inv
  · by_cases chk : k = d.chk.key
    · subst chk
      refine quiet_sizes chkRecord.2.2.1 ?_ (m := ReceiptCheckpoint.size.toNat) (by decide) (by decide)
      rw [now_data h chkData, chkData.2.2]
      exact chkRecord.2.2.1
    have before := claim_token_sizes_before d h
    have after := claim_token_sizes d h
    by_cases mint : k = d.mint.key
    · subst mint
      exact quiet_sizes before.1 after.1 (by decide) (by decide)
    by_cases dest : k = d.dest.key
    · subst dest
      exact quiet_sizes before.2 after.2 (by decide) (by decide)
    exact quiet_rest only (by simp [ne, chk, mint, dest])
  · rw [now, was]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [poolEq]
  · rw [now, minted, was]
    exact within

theorem addFirst_epoch (d : AddFirst) (program : d.pid ≠ systemProgId) (h : d.ok)
    (inv : EpochInv d.pid d.c) : EpochInv d.pid d.committed := by
  have allowed := addFirst_onlyIf d h
  obtain ⟨-, -, -, -, -, -, record, -, -, -, unused, -, -, -, -, room, fits, -⟩ := allowed
  obtain ⟨new, survives, marker, mine, -, -, -, active, pending, activate, -, -, count, weights, cfgMark, -, cfgEq,
      data,
    paid, only⟩ := addFirst_effect d h
  have apart := unused_apart (c := d.c) (k := d.target.key) program unused.1
  have made := rec_new h new survives marker
  have now : configAt d.committed d.cfg.key = d.cfg.after := by
    unfold configAt
    rw [now_data h data]
    rfl
  have tnow : targetAt d.committed d.target.key = d.target.after := by
    unfold targetAt
    rw [show d.committed.acctOrEmpty d.target.key = d.target.new from (d.after_survivor h survives).symm]
    rfl
  have was : configAt d.c d.cfg.key = d.cfg.before := rfl
  have cfg' : IsCfg d.pid d.committed d.cfg.key ∧ (d.committed.acctOrEmpty d.cfg.key).lamports ≠ 0 := by
    have written := rec_written h record data cfgMark
    refine ⟨?_, written.2⟩
    by_cases last : d.last = 1
    · rw [ite_eq_left last] at written
      exact .inl written.1
    · rw [ite_eq_right last] at written
      exact .inr written.1
  have width : wr d.committed d.cfg.key = wr d.c d.cfg.key + d.weight.toNat := by
    unfold wr
    rw [now, was]
    exact weights
  have new_rsv : rsv d.pid d.committed d.cfg.key d.target.key = d.weight.toNat := by
    rw [rsv_of made.1 (by rw [tnow, mine]), tnow, active, activate]
    exact ite_eq_right fun h => h.1 rfl
  have old_rsv : rsv d.pid d.c d.cfg.key d.target.key = 0 := rsv_none apart.2.1
  refine keeps_cfg (c := d.c) (g := d.cfg.key) (t := d.target.key) ?_ inv
  refine
    { slot := committed_slot d, others := ?_, was := .inr (rec_before record), is := cfg'.1, lamports := cfg'.2,
      active := fun a => ?_, apart := ?_, target := ?_, book := ?_, tally := by
        rw [now, was, count, cnt_none apart.2.1, cnt_of made.1 (by rw [tnow, mine])]
      bounds := fun r => by
        have max : d.cfg.after.maxTargets = d.cfg.before.maxTargets := by rw [cfgEq]
        rw [now]
        refine ⟨by rw [cfgEq]; exact r.1, by rw [max, count]; omega, by rw [cfgEq]; exact r.2.2⟩ }
  · intro k kg kt
    by_cases payer : k = d.payer.key
    · subst payer
      exact quiet_paid paid (addFirst_payer d h)
    exact quiet_rest only (by simp [kg, kt, payer])
  · exact absurd (a.2.2.symm.trans (rec_before record).2.2) (by decide)
  · refine ⟨apart.1, apart.2.2, fun a => ?_, fun a => ?_⟩
    · rcases a with a | a <;> exact absurd (a.size_of made.1) (by decide)
    · exact target_not_pool made.1 a
  · exact .inr (.inl ⟨made.1, made.2, by rw [tnow, mine], fun a => absurd a apart.2.1⟩)
  · refine ⟨by rw [width, new_rsv, old_rsv]; omega, ?_⟩
    rw [width]
    unfold wr
    rw [was]
    exact fits

theorem addTarget_epoch (d : AddTarget) (program : d.pid ≠ systemProgId) (h : d.ok)
    (inv : EpochInv d.pid d.c) : EpochInv d.pid d.committed := by
  have allowed := addTarget_onlyIf d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, -, unused, -, -, -, -, fits, delay, -, -, -, bound⟩ := allowed
  obtain ⟨new, survives, marker, mine, -, -, -, active, pending, activate, -, -, count, weights, cfgEq, data, paid,
      only⟩ :=
    addTarget_effect d h
  have apart := unused_apart (c := d.c) (k := d.target.key) program unused.1
  have made := rec_new h new survives marker
  have written := rec_written h record data (addTarget_keeps d h)
  have now : configAt d.committed d.cfg.key = d.cfg.after := by
    unfold configAt
    rw [now_data h data]
    rfl
  have tnow : targetAt d.committed d.target.key = d.target.after := by
    unfold targetAt
    rw [show d.committed.acctOrEmpty d.target.key = d.target.new from (d.after_survivor h survives).symm]
    rfl
  have was : configAt d.c d.cfg.key = d.cfg.before := rfl
  have width : wr d.committed d.cfg.key = wr d.c d.cfg.key + d.prop.before.newValue.toNat := by
    unfold wr
    rw [now, was]
    exact weights
  have new_rsv : rsv d.pid d.committed d.cfg.key d.target.key = d.prop.before.newValue.toNat := by
    rw [rsv_of made.1 (by rw [tnow, mine]), tnow, active, pending]
    unfold reserved
    have nonzero : d.target.after.pendingActivateEpoch ≠ 0 := fun zero => by
      rw [zero] at activate
      have : (0 : UInt64).toNat = 0 := rfl
      omega
    by_cases more : (0 : UInt64) < d.prop.before.newValue
    · rw [ite_eq_left ⟨nonzero, more⟩]
    · rw [ite_eq_right fun h => more h.2]
      have le : ¬(0 : UInt64).toNat < d.prop.before.newValue.toNat := fun h => more (UInt64.lt_iff_toNat_lt.mpr h)
      have : (0 : UInt64).toNat = 0 := rfl
      omega
  have old_rsv : rsv d.pid d.c d.cfg.key d.target.key = 0 := rsv_none apart.2.1
  refine keeps_cfg (c := d.c) (g := d.cfg.key) (t := d.target.key) ?_ inv
  refine
    { slot := committed_slot d, others := ?_, was := .inl (rec_before record), is := .inl written.1,
      lamports := written.2,
      active := fun _ => ⟨written.1, ?_, ?_⟩, apart := ?_, target := ?_, book := ?_,
      tally := by
        rw [now, was, count, cnt_none apart.2.1, cnt_of made.1 (by rw [tnow, mine])]
      bounds := fun r => by
        have max : d.cfg.after.maxTargets = d.cfg.before.maxTargets := by rw [cfgEq]
        have room := (addTarget_onlyIf d h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [now]
        refine ⟨by rw [cfgEq]; exact r.1, by rw [max, count]; omega, by rw [cfgEq]; exact r.2.2⟩ }
  · intro k kg kt
    by_cases payer : k = d.payer.key
    · subst payer
      exact quiet_paid paid (addTarget_payer d h)
    exact quiet_rest only (by simp [kg, kt, payer])
  · rw [now, was, cfgEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [now, was, cfgEq]
    rfl
  · refine ⟨apart.1, apart.2.2, fun a => ?_, fun a => ?_⟩
    · rcases a with a | a <;> exact absurd (a.size_of made.1) (by decide)
    · exact target_not_pool made.1 a
  · exact .inr (.inl ⟨made.1, made.2, by rw [tnow, mine], fun a => absurd a apart.2.1⟩)
  · refine ⟨by rw [width, new_rsv, old_rsv]; omega, ?_⟩
    rw [width]
    unfold wr
    rw [was]
    exact fits

theorem applyWeight_epoch (d : ApplyWeight) (program : d.pid ≠ systemProgId) (h : d.ok)
    (inv : EpochInv d.pid d.c) : EpochInv d.pid d.committed := by
  have allowed := applyWeight_onlyIf d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, delay, -, -, -, bound, -, -, -, targetRecord, mine, -, held,
    fits, -⟩ := allowed
  obtain ⟨new, -⟩ := applyWeight_marks d h
  obtain ⟨activeEq, pendingEq, activate, targetEq, book, cfgEq, data, tdata, paid, only⟩ := applyWeight_weight d h
  have written := rec_written h record data (applyWeight_keeps d h).1
  have twritten := rec_written h targetRecord tdata (applyWeight_keeps d h).2
  have now : configAt d.committed d.cfg.key = d.cfg.after := by
    unfold configAt
    rw [now_data h data]
    rfl
  have tnow : targetAt d.committed d.target.key = d.target.after := by
    unfold targetAt
    rw [now_data h tdata]
    rfl
  have was : configAt d.c d.cfg.key = d.cfg.before := rfl
  have twas : targetAt d.c d.target.key = d.target.before := rfl
  have mine' : (targetAt d.committed d.target.key).cfg = d.cfg.key := by
    rw [tnow, targetEq]
    exact mine
  have old_rsv := rsv_of (g := d.cfg.key) (rec_before targetRecord) (twas ▸ mine)
  have new_rsv := rsv_of twritten.1 mine'
  rw [twas] at old_rsv
  rw [tnow] at new_rsv
  refine keeps_cfg (c := d.c) (g := d.cfg.key) (t := d.target.key) ?_ inv
  refine
    { slot := committed_slot d, others := ?_, was := .inl (rec_before record), is := .inl written.1,
      lamports := written.2,
      active := fun _ => ⟨written.1, ?_, ?_⟩, apart := ?_, target := ?_, book := ?_,
      tally := by
        rw [now, was, cnt_of (rec_before targetRecord) (twas ▸ mine), cnt_of twritten.1 mine', cfgEq]
      bounds := fun r => by
        rw [now, cfgEq]
        exact r }
  · intro k kg kt
    by_cases mark : k = d.applied.key
    · subst mark
      exact quiet_new program new (by decide)
    by_cases payer : k = d.payer.key
    · subst payer
      exact quiet_paid paid (applyWeight_payer d h)
    exact quiet_rest only (by simp [kg, kt, mark, payer])
  · rw [now, was, cfgEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [now, was, cfgEq]
    rfl
  · refine ⟨fun a => cfg_not_target a (rec_before targetRecord), target_not_pool (rec_before targetRecord),
      fun a => cfg_not_target a twritten.1, target_not_pool twritten.1⟩
  · refine .inr (.inl ⟨twritten.1, twritten.2, mine', fun _ => ⟨twas ▸ mine, ?_⟩⟩)
    have current : epochNow d.c d.cfg.key = epochAt d.cfg.before d.c.slot := rfl
    unfold weightAt
    rw [tnow, twas, current]
    have later : ¬(d.target.after.pendingActivateEpoch ≠ 0 ∧
        d.target.after.pendingActivateEpoch.toNat ≤ epochAt d.cfg.before d.c.slot) := fun h => by omega
    show (inForce _ _ _ _).toNat = _
    unfold inForce at activeEq ⊢
    rw [ite_eq_right later, activeEq]
  · have at_ : d.target.after.pendingActivateEpoch =
        UInt64.ofNat (epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat) := by
      rw [← activate, UInt64.ofNat_toNat]
    rw [← activeEq, ← pendingEq, ← at_] at fits
    refine ⟨?_, ?_⟩
    · unfold wr
      rw [now, was, old_rsv, new_rsv]
      exact book
    · unfold wr
      rw [now]
      omega

theorem vetoWeight_epoch (d : VetoWeight) (h : d.ok) (inv : EpochInv d.pid d.c) : EpochInv d.pid d.committed := by
  have allowed := vetoWeight_onlyIf d h
  obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, mine, pendingLater, -, held⟩, -⟩ := allowed
  obtain ⟨targetEq, book, cfgEq, data, tdata, only⟩ := vetoWeight_effect d h
  have written := rec_written h record data (vetoWeight_keeps d h).1
  have twritten := rec_written h targetRecord tdata (vetoWeight_keeps d h).2
  have now : configAt d.committed d.cfg.key = d.cfg.after := by
    unfold configAt
    rw [now_data h data]
    rfl
  have tnow : targetAt d.committed d.target.key = d.target.after := by
    unfold targetAt
    rw [now_data h tdata]
    rfl
  have was : configAt d.c d.cfg.key = d.cfg.before := rfl
  have twas : targetAt d.c d.target.key = d.target.before := rfl
  have mine' : (targetAt d.committed d.target.key).cfg = d.cfg.key := by
    rw [tnow, targetEq]
    exact mine
  have old_rsv := rsv_of (g := d.cfg.key) (rec_before targetRecord) (twas ▸ mine)
  have new_rsv := rsv_of twritten.1 mine'
  rw [twas] at old_rsv
  rw [tnow, targetEq] at new_rsv
  have after : reserved d.target.before.activeWeight 0 0 = d.target.before.activeWeight.toNat :=
    ite_eq_right fun h => h.1 rfl
  have le : d.target.before.activeWeight.toNat ≤ reserved d.target.before.activeWeight
      d.target.before.pendingWeight d.target.before.pendingActivateEpoch := by
    refine Nat.le_trans ?_ (inForce_le_reserved _ _ _ (epochAt d.cfg.before d.c.slot))
    unfold inForce
    rw [ite_eq_right fun h => by omega]
    exact Nat.le_refl _
  have most := (inv.reserve d.cfg.key (.inl (rec_before record))).2
  unfold wr at most
  rw [was] at most
  refine keeps_cfg (c := d.c) (g := d.cfg.key) (t := d.target.key) ?_ inv
  refine
    { slot := committed_slot d, others := ?_, was := .inl (rec_before record), is := .inl written.1,
      lamports := written.2,
      active := fun _ => ⟨written.1, ?_, ?_⟩, apart := ?_, target := ?_, book := ?_,
      tally := by
        rw [now, was, cnt_of (rec_before targetRecord) (twas ▸ mine), cnt_of twritten.1 mine', cfgEq]
      bounds := fun r => by
        rw [now, cfgEq]
        exact r }
  · intro k kg kt
    exact quiet_rest only (by simp [kg, kt])
  · rw [now, was, cfgEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [now, was, cfgEq]
    rfl
  · refine ⟨fun a => cfg_not_target a (rec_before targetRecord), target_not_pool (rec_before targetRecord),
      fun a => cfg_not_target a twritten.1, target_not_pool twritten.1⟩
  · refine .inr (.inl ⟨twritten.1, twritten.2, mine', fun _ => ⟨twas ▸ mine, ?_⟩⟩)
    have current : epochNow d.c d.cfg.key = epochAt d.cfg.before d.c.slot := rfl
    unfold weightAt
    rw [tnow, twas, current, targetEq]
    show (inForce d.target.before.activeWeight 0 0 _).toNat = (inForce _ _ _ _).toNat
    unfold inForce
    rw [ite_eq_right fun h => h.1 rfl, ite_eq_right fun h => by omega]
  · refine ⟨?_, ?_⟩
    · unfold wr
      rw [now, was, old_rsv, new_rsv]
      change _ = _ + reserved d.target.before.activeWeight 0 0
      rw [after]
      exact book
    · unfold wr
      rw [now]
      omega

theorem vetoAdd_epoch (d : VetoAdd) (program : d.pid ≠ systemProgId) (h : d.ok) (inv : EpochInv d.pid d.c) :
    EpochInv d.pid d.committed := by
  have allowed := vetoAdd_onlyIf d h
  obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, mine, pendingLater, -, held⟩, -, zero, -⟩ := allowed
  obtain ⟨closed, sum, paid, count, weights, cfgEq, data, only⟩ := vetoAdd_effect d h
  have written := rec_written h record data (vetoAdd_keeps d h)
  have now : configAt d.committed d.cfg.key = d.cfg.after := by
    unfold configAt
    rw [now_data h data]
    rfl
  have was : configAt d.c d.cfg.key = d.cfg.before := rfl
  have twas : targetAt d.c d.target.key = d.target.before := rfl
  have gone : ∀ size tag, ¬Rec d.pid d.committed d.target.key size tag := fun size tag r =>
    program (r.1.symm.trans closed.2.2)
  have old_rsv := rsv_of (g := d.cfg.key) (rec_before targetRecord) (twas ▸ mine)
  rw [twas] at old_rsv
  have new_rsv : rsv d.pid d.committed d.cfg.key d.target.key = 0 := rsv_none (gone _ _)
  have most := (inv.reserve d.cfg.key (.inl (rec_before record))).2
  unfold wr at most
  rw [was] at most
  refine keeps_cfg (c := d.c) (g := d.cfg.key) (t := d.target.key) ?_ inv
  refine
    { slot := committed_slot d, others := ?_, was := .inl (rec_before record), is := .inl written.1,
      lamports := written.2,
      active := fun _ => ⟨written.1, ?_, ?_⟩, apart := ?_, target := ?_, book := ?_,
      tally := by
        rw [now, was, cnt_of (rec_before targetRecord) (twas ▸ mine), cnt_none (gone _ _)]
        omega
      bounds := fun r => by
        have max : d.cfg.after.maxTargets = d.cfg.before.maxTargets := by rw [cfgEq]
        have le : d.cfg.before.targetCount.toNat ≤ d.cfg.before.maxTargets.toNat := r.2.1
        rw [now]
        refine ⟨by rw [cfgEq]; exact r.1, by rw [max]; omega, by rw [cfgEq]; exact r.2.2⟩ }
  · intro k kg kt
    by_cases payer : k = d.payer.key
    · subst payer
      refine quiet_gained h paid fun z => targetRecord.1 (UInt64.toNat_inj.mp ?_)
      have z' : d.payer.new.lamports.toNat = 0 := by rw [z]; rfl
      show d.target.old.lamports.toNat = 0
      omega
    exact quiet_rest only (by simp [kg, kt, payer])
  · rw [now, was, cfgEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [now, was, cfgEq]
    rfl
  · exact ⟨fun a => cfg_not_target a (rec_before targetRecord), target_not_pool (rec_before targetRecord),
      fun a => a.elim (gone _ _) (gone _ _), gone _ _⟩
  · refine .inr (.inr ⟨gone _ _, rec_before targetRecord, twas ▸ mine, ?_⟩)
    have current : epochNow d.c d.cfg.key = epochAt d.cfg.before d.c.slot := rfl
    unfold weightAt
    rw [twas, current]
    show (inForce _ _ _ _).toNat = 0
    unfold inForce
    rw [ite_eq_right fun h => by omega, zero]
    rfl
  · refine ⟨?_, ?_⟩
    · unfold wr
      rw [now, was, old_rsv, new_rsv]
      omega
    · unfold wr
      rw [now]
      omega

end Percolator.Incentives
