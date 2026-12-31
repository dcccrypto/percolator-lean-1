import Percolator.Incentives.Proofs.EpochOps
import Percolator.Incentives.Proofs.History

/-!
# Percolator.Incentives.Proofs.Epoch

The invariant holds in every chain that the program can be in, so the pools of an epoch stay within the schedule.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

theorem path_append {R : Chain → TxEntry → Chain → Prop} {a b c : Chain} {es fs : List TxEntry}
    (first : HistoryPath R a es b) (then_ : HistoryPath R b fs c) : HistoryPath R a (es ++ fs) c := by
  induction first with
  | nil => exact then_
  | entry step _ ih => exact .entry step (ih then_)
  | reap _ ih => exact .reap (ih then_)
  | time slot accts _ ih => exact .time slot accts (ih then_)

theorem reached_after {dep : Deployment} {a b : Chain} {es : List TxEntry} (reached : Reached entry dep a)
    (path : HistoryPath (EntryStep dep) a es b) : Reached entry dep b := by
  obtain ⟨same, notSystem, c₀, history, fresh, before⟩ := reached
  exact ⟨same, notSystem, c₀, history ++ es, fresh, path_append before path⟩

theorem onePool_of_reached (dep : Deployment) (c : Chain) (reached : Reached entry dep c) : OnePool dep.progId c := by
  intro a b poolA poolB target epoch
  have at_ (k : Pubkey) (pool : IsPool dep.progId c k) :
      AtCanonical (Addressed.pool.seeds (c.acctOrEmpty k).data) dep.progId k := by
    obtain ⟨owner, size, tag⟩ := pool
    cases get : c.accts k with
    | none =>
      have empty : (c.acctOrEmpty k).data.size = 0 := by
        simp only [Chain.acctOrEmpty, get]
        rfl
      exact absurd (empty.symm.trans size) (show ¬(0 = EpochPool.size.toNat) by decide)
    | some x =>
      have now : c.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, get]
      rw [now] at owner size tag ⊢
      exact addressed_of_reached .pool dep c reached k x get owner ⟨size, tag⟩
  have first := at_ a poolA
  have second := at_ b poolB
  change (poolAt c a).target = (poolAt c b).target at target
  change (poolAt c a).epoch = (poolAt c b).epoch at epoch
  have seeds : Addressed.pool.seeds (c.acctOrEmpty b).data = Addressed.pool.seeds (c.acctOrEmpty a).data := by
    change u32ToLeBytes seedPool ++ pubkeyToBytes (poolAt c b).target ++ u64ToLeBytes (poolAt c b).epoch =
      u32ToLeBytes seedPool ++ pubkeyToBytes (poolAt c a).target ++ u64ToLeBytes (poolAt c a).epoch
    rw [target, epoch]
  rw [seeds] at second
  exact AtCanonical.unique first second

/-- A chain without accounts of the program has no records. -/
theorem epochInv_start {pid : Pubkey} {c : Chain} (fresh : ∀ k, (c.acctOrEmpty k).owner ≠ pid) : EpochInv pid c := by
  have none : ∀ k size tag, ¬Rec pid c k size tag := fun k _ _ r => fresh k r.1
  have cfg : ∀ k, ¬IsCfg pid c k := fun k h => h.elim (none _ _ _) (none _ _ _)
  refine ⟨fun k a => a.elim (fun a => absurd a (cfg k)) (fun a => absurd a (none _ _ _)),
    fun k a => absurd a (none _ _ _), fun k a => absurd a (none _ _ _), fun g a => absurd a (cfg g), ?_,
    fun g a => absurd a (cfg g), fun g a => absurd a (cfg g), fun g a => absurd a (cfg g)⟩
  intro g e L _ here
  cases L with
  | nil => exact Nat.zero_le _
  | cons first rest => exact absurd (here first List.mem_cons_self).1 (none _ _ _)

theorem step_epoch (dep : Deployment) (same : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    (c c' : Chain) (e : TxEntry) (step : EntryStep dep c e c') (one : OnePool dep.progId c')
    (inv : EpochInv dep.progId c) : EpochInv dep.progId c' := by
  cases e with
  | ours ms sg ix calls =>
    revert one inv
    refine ours_cases (P := fun c c' => OnePool dep.progId c' → EpochInv dep.progId c → EpochInv dep.progId c')
      same step ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · intro d program ok one inv
        have user : d.pid ≠ systemProgId := by
          rw [program]
          exact notSystem
        rw [← program] at one inv ⊢
        first
        | exact init_epoch d ok inv
        | exact openPool_epoch d user ok one inv
        | exact submit_epoch d ok one inv
        | exact claim_epoch d ok one inv
        | exact applyRate_epoch d user ok inv
        | exact addFirst_epoch d user ok inv
        | exact closeCheckpoint_epoch d user ok inv
        | exact closeApplied_epoch d user ok inv
        | exact vetoRate_epoch d ok inv
        | exact addTarget_epoch d user ok inv
        | exact vetoWeight_epoch d ok inv
        | exact vetoAdd_epoch d user ok inv
        | exact applyWeight_epoch d user ok inv
        | exact openCheckpoint_epoch d user ok inv
  | other p =>
    cases step with
    | other notOurs rules clock =>
      refine keeps_quiet (fun k => ?_) (congrArg (·.slot) clock) inv
      by_cases mine : (c.acctOrEmpty k).owner = dep.progId
      · cases had : c.accts k with
        | none =>
          refine absurd mine fun mine => notSystem (mine.symm.trans ?_)
          simp only [Chain.acctOrEmpty, had]
          rfl
        | some a =>
          have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
          rw [old] at mine
          obtain ⟨lam, more, now⟩ := rules.ownerRule k a had (fun same => notOurs (same.symm.trans mine))
          have new : c'.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, now]
          refine .inl ⟨by rw [new, old], by rw [new, old], fun live zero => live (UInt64.toNat_inj.mp ?_)⟩
          rw [new] at zero
          have z : lam.toNat = 0 := by
            rw [show lam = 0 from zero]
            rfl
          rw [old]
          show a.lamports.toNat = 0
          omega
      · refine .inr ⟨nothing_owner mine, fun own listed => ?_⟩
        cases get : c'.accts k with
        | none =>
          refine absurd own fun own => notSystem (own.symm.trans ?_)
          simp only [Chain.acctOrEmpty, get]
          rfl
        | some a' =>
          have now : c'.acctOrEmpty k = a' := by simp only [Chain.acctOrEmpty, get]
          rw [now] at own listed ⊢
          have new : c.accts k = none ∨ ∃ a, c.accts k = some a ∧ a.owner ≠ dep.progId := by
            cases had : c.accts k with
            | none => exact .inl rfl
            | some a =>
              have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
              exact .inr ⟨a, rfl, old ▸ mine⟩
          have zeros := rules.assignZeroInit dep.progId k a' (fun same => notOurs same.symm) new get own
          have long : 4 ≤ a'.data.size := by
            rcases List.mem_cons.mp listed with h | h
            · omega
            rcases List.mem_cons.mp h with h | h
            · omega
            rcases List.mem_cons.mp h with h | h
            · omega
            exact absurd h List.not_mem_nil
          unfold byteArrayReadU32
          simp only [zeros 0 (by omega), zeros 1 (by omega), zeros 2 (by omega), zeros 3 (by omega), Nat.zero_add]
          rfl

theorem epochInv_of_reached (dep : Deployment) (c : Chain) (reached : Reached entry dep c) :
    EpochInv dep.progId c := by
  obtain ⟨same, notSystem, c₀, history, fresh, path⟩ := reached
  have start : Reached entry dep c₀ := ⟨same, notSystem, c₀, [], fresh, .nil c₀⟩
  have carry {a b es} (path : HistoryPath (EntryStep dep) a es b) :
      Reached entry dep a → EpochInv dep.progId a → EpochInv dep.progId b := by
    induction path with
    | nil => exact fun _ inv => inv
    | @entry a b _ e _ step _ ih =>
      intro reached inv
      have next : Reached entry dep b := reached_after reached (.entry step (.nil b))
      exact ih next (step_epoch dep same notSystem a b e step (onePool_of_reached dep b next) inv)
    | @reap a _ _ _ ih =>
      intro reached inv
      refine ih (reached_after reached (.reap (.nil _))) ?_
      refine keeps_sub (c := a) (fun k size tag _ r => ?_) (fun k is => ?_) (Nat.le_of_eq rfl) inv
      · cases get : (reapZeroLamportAccounts a).accts k with
        | none =>
          refine absurd r.1 fun own => notSystem (own.symm.trans ?_)
          simp only [Chain.acctOrEmpty, get]
          rfl
        | some x =>
          have had := (reapZeroLamportAccounts_accts_some.mp get).1
          have equal : (reapZeroLamportAccounts a).acctOrEmpty k = a.acctOrEmpty k := by
            simp only [Chain.acctOrEmpty, get, had]
          unfold Rec at r ⊢
          rw [equal] at r
          exact ⟨r, by rw [equal]⟩
      · have live := inv.alive k is
        cases had : a.accts k with
        | none => exact absurd (by simp [Chain.acctOrEmpty, had]) live
        | some x =>
          have old : a.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, had]
          have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ live⟩
          have equal : (reapZeroLamportAccounts a).acctOrEmpty k = a.acctOrEmpty k := by
            simp only [Chain.acctOrEmpty, kept, had]
          rw [equal]
          exact ⟨rfl, rfl, live⟩
    | @time a b _ _ slot accts _ ih =>
      intro reached inv
      refine ih (reached_after reached (.time slot accts (.nil _))) ?_
      have equal : ∀ k, b.acctOrEmpty k = a.acctOrEmpty k := fun k => by simp only [Chain.acctOrEmpty, accts]
      refine keeps_sub (c := a) (fun k size tag _ r => ?_) (fun k is => ?_) slot inv
      · unfold Rec at r ⊢
        rw [equal] at r
        exact ⟨r, by rw [equal]⟩
      · rw [equal]
        exact ⟨rfl, rfl, inv.alive k is⟩
  exact carry path start (epochInv_start fresh.unowned)

/-- No targets of a distributor hold more than its reserve. Part of `ReserveExact`. -/
def WeightsWithinWhole : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey) (targets : List Pubkey),
  Reached entry dep c → targets.Nodup → IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
  (∀ k ∈ targets, IsRecord (c.acctOrEmpty k) dep.progId IncentiveTarget.size TARGET ∧
    (IncentiveTarget.readBytes (c.acctOrEmpty k).data).cfg = cfg) →
  (targets.map fun k =>
      let t := IncentiveTarget.readBytes (c.acctOrEmpty k).data
      reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch).sum ≤ (configAt c cfg).weightReserve.toNat ∧
    (configAt c cfg).weightReserve.toNat ≤ FULL

/-- Some targets of a distributor hold exactly its reserve. Part of `ReserveExact`. -/
def ReserveHeld : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Reached entry dep c →
  IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
  ∃ targets : List Pubkey, targets.Nodup ∧
    (∀ k ∈ targets, IsRecord (c.acctOrEmpty k) dep.progId IncentiveTarget.size TARGET ∧
      (IncentiveTarget.readBytes (c.acctOrEmpty k).data).cfg = cfg) ∧
    (targets.map fun k =>
      let t := IncentiveTarget.readBytes (c.acctOrEmpty k).data
      reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch).sum = (configAt c cfg).weightReserve.toNat

/-- `PastEpochAtItsRate` while the epoch still runs, from which the rest of it is proved. -/
def RunningEpochAtItsRate : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey) (epoch : UInt64)
  (pools : List Pubkey), Reached entry dep c → pools.Nodup →
  (∀ k ∈ pools, PoolIn c dep.progId k ∧ (poolAt c k).cfg = cfg ∧ (poolAt c k).epoch = epoch) →
  epoch.toNat = epochAt (configAt c cfg) c.slot →
  let a := configAt c cfg
  let most := scheduled a epoch.toNat *
    (inForce a.activeMintBps a.pendingMintBps a.pendingMintActivateEpoch epoch.toNat).toNat / FULL
  (pools.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ most ∧
  (pools.map fun k => (poolAt c k).totalMinted.toNat).sum ≤ most

theorem weightsWithinWhole : WeightsWithinWhole := by
  intro dep c cfg targets reached nodup config here
  have inv := epochInv_of_reached dep c reached
  have reserve := inv.reserve cfg (.inl config.2)
  have same : (targets.map fun k =>
        let t := IncentiveTarget.readBytes (c.acctOrEmpty k).data
        reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch) =
      targets.map (rsv dep.progId c cfg) := by
    refine List.map_congr_left fun k listed => ?_
    obtain ⟨record, mine⟩ := here k listed
    unfold rsv
    rw [ite_eq_left ⟨record.2, mine⟩]
    rfl
  exact ⟨same ▸ reserve.1 targets nodup, reserve.2⟩

theorem ratesWithinWhole : RatesWithinWhole := by
  intro dep c cfg reached config
  exact ((epochInv_of_reached dep c reached).bounds cfg (.inl config.2)).1

theorem targetsWithinMax : TargetsWithinMax := by
  intro dep c cfg reached config
  exact ((epochInv_of_reached dep c reached).bounds cfg (.inl config.2)).2.imp_right And.left

/-- `delay - 1` epochs later the number of the epoch has not reached `now + delay`. -/
theorem epoch_in_time {c c' : IncentiveConfig} {now slot : UInt64} (genesis : c'.genesisSlot = c.genesisSlot)
    (len : c'.epochLenSlots = c.epochLenSlots) (some_ : 0 < c.epochLenSlots.toNat)
    (started : c.genesisSlot.toNat ≤ now.toNat) (delay : 2 ≤ c.activationDelayEpochs.toNat)
    (soon : slot.toNat ≤ now.toNat + (c.activationDelayEpochs.toNat - 1) * c.epochLenSlots.toNat) :
    epochAt c' slot < epochAt c now + c.activationDelayEpochs.toNat := by
  unfold epochAt
  rw [genesis, len]
  have most : (slot.toNat - c.genesisSlot.toNat) / c.epochLenSlots.toNat ≤
      (now.toNat - c.genesisSlot.toNat + (c.activationDelayEpochs.toNat - 1) * c.epochLenSlots.toNat) /
        c.epochLenSlots.toNat :=
    Nat.div_le_div_right (by omega)
  rw [Nat.add_mul_div_right _ _ some_] at most
  omega

theorem vetoInTime : VetoInTime := by
  have waits : ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Reached entry dep c →
      IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
      2 ≤ (configAt c cfg).activationDelayEpochs.toNat := fun dep c cfg reached config =>
    ((epochInv_of_reached dep c reached).bounds cfg (.inl config.2)).2.2.2
  refine ⟨waits, fun dep d slot reached ours ok soon => ?_, fun dep d slot reached ours ok soon => ?_,
    fun dep d slot reached ours ok soon => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, -, len, started, -⟩ := applyRate_onlyIf d ok
    obtain ⟨-, -, from_, whole, -⟩ := applyRate_rate d ok
    rw [from_]
    exact epoch_in_time (by rw [whole]) (by rw [whole]) len started (waits dep d.c d.cfg.key reached (ours ▸ record))
      soon
  · obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, -, len, started, -⟩ := applyWeight_onlyIf d ok
    obtain ⟨-, -, from_, -, -, whole, -⟩ := applyWeight_weight d ok
    rw [from_]
    exact epoch_in_time (by rw [whole]) (by rw [whole]) len started (waits dep d.c d.cfg.key reached (ours ▸ record))
      soon
  · obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, -, -, -, -, -, -, -, -, len, started, -⟩ := addTarget_onlyIf d ok
    obtain ⟨-, -, -, -, -, -, -, -, -, from_, -, -, -, -, whole, -⟩ := addTarget_effect d ok
    rw [from_]
    exact epoch_in_time (by rw [whole]) (by rw [whole]) len started (waits dep d.c d.cfg.key reached (ours ▸ record))
      soon

theorem reserveHeld : ReserveHeld := by
  intro dep c cfg reached config
  obtain ⟨L, nodup, whole⟩ := (epochInv_of_reached dep c reached).covered cfg (.inl config.2)
  have most := ((epochInv_of_reached dep c reached).reserve cfg (.inl config.2)).1
  -- only targets of `cfg` take any of the reserve
  let T := L.filter fun k => rsv dep.progId c cfg k != 0
  have same : (T.map (rsv dep.progId c cfg)).sum = (L.map (rsv dep.progId c cfg)).sum := by
    show ((L.filter _).map _).sum = _
    clear nodup whole
    induction L with
    | nil => rfl
    | cons a L ih =>
      by_cases zero : rsv dep.progId c cfg a = 0
      · rw [List.filter_cons_of_neg (p := fun k => rsv dep.progId c cfg k != 0) (by simp [zero])]
        simpa [zero] using ih
      · rw [List.filter_cons_of_pos (p := fun k => rsv dep.progId c cfg k != 0) (bne_iff_ne.mpr zero)]
        simpa using ih
  have mine : ∀ k ∈ T, IsTarget dep.progId c k ∧ (targetAt c k).cfg = cfg := fun k listed => by
    have some_ := bne_iff_ne.mp (List.mem_filter.mp listed).2
    unfold rsv at some_
    by_cases is : IsTarget dep.progId c k ∧ (targetAt c k).cfg = cfg
    · exact is
    · exact absurd (ite_eq_right is) some_
  refine ⟨T, nodup.filter _, fun k listed => ?_, ?_⟩
  · obtain ⟨is, its⟩ := mine k listed
    exact ⟨⟨(epochInv_of_reached dep c reached).alive k (.inr is), is⟩, its⟩
  · have values : (T.map fun k => reserved (targetAt c k).activeWeight (targetAt c k).pendingWeight
        (targetAt c k).pendingActivateEpoch) = T.map (rsv dep.progId c cfg) :=
      List.map_congr_left fun k listed => (rsv_of (mine k listed).1 (mine k listed).2).symm
    show _ = (configAt c cfg).weightReserve.toNat
    rw [show (T.map fun k => reserved (IncentiveTarget.readBytes (c.acctOrEmpty k).data).activeWeight
        (IncentiveTarget.readBytes (c.acctOrEmpty k).data).pendingWeight
        (IncentiveTarget.readBytes (c.acctOrEmpty k).data).pendingActivateEpoch) =
        T.map (rsv dep.progId c cfg) from values, same]
    exact Nat.le_antisymm (most L nodup) whole

theorem reserveExact : ReserveExact := by
  intro dep c cfg reached config
  obtain ⟨some_, nodup, mine, exact_⟩ := reserveHeld dep c cfg reached config
  refine ⟨(weightsWithinWhole dep c cfg [] reached List.nodup_nil config fun k h => nomatch h).2,
    fun targets is => (weightsWithinWhole dep c cfg targets reached is.1 config is.2).1, some_, ⟨nodup, mine⟩, exact_⟩

theorem reserveCoversCut : ReserveCoversCut := by
  intro dep c cfg target reached config is
  have held := (reserveExact dep c cfg reached config).2.1 [target] is
  simp only [heldBy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at held
  exact Nat.le_trans (Nat.sub_le _ _) held

theorem epochWithinSchedule : EpochWithinSchedule := by
  intro dep c cfg epoch pools reached nodup here
  have inv := epochInv_of_reached dep c reached
  have recs : ∀ k ∈ pools, IsPool dep.progId c k ∧ (poolAt c k).cfg = cfg ∧ (poolAt c k).epoch = epoch :=
    fun k listed => ⟨(here k listed).1.2, (here k listed).2⟩
  have caps := inv.within cfg epoch pools nodup recs
  exact ⟨caps, Nat.le_trans (sum_le_sum pools fun k listed => (inv.pool k (recs k listed).1).paid) caps⟩

theorem runningEpochAtItsRate : RunningEpochAtItsRate := by
  intro dep c cfg epoch pools reached nodup here running_
  dsimp only
  have inv := epochInv_of_reached dep c reached
  have recs : ∀ k ∈ pools, IsPool dep.progId c k ∧ (poolAt c k).cfg = cfg ∧ (poolAt c k).epoch = epoch :=
    fun k listed => ⟨(here k listed).1.2, (here k listed).2⟩
  have caps : (pools.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ budget (configAt c cfg) epoch.toNat := by
    cases pools with
    | nil => exact Nat.zero_le _
    | cons first rest =>
      have active : Active dep.progId c cfg := by
        obtain ⟨pool, mine, -⟩ := recs first List.mem_cons_self
        exact mine ▸ (inv.pool first pool).config
      exact running_rate cfg epoch active running_ inv.pool (inv.reserve cfg (.inl active))
        (onePool_of_reached dep c reached) _ nodup recs
  exact ⟨caps, Nat.le_trans (sum_le_sum pools fun k listed => (inv.pool k (recs k listed).1).paid) caps⟩

#print axioms weightsWithinWhole
#print axioms ratesWithinWhole
#print axioms targetsWithinMax
#print axioms vetoInTime
#print axioms reserveHeld
#print axioms reserveExact
#print axioms reserveCoversCut
#print axioms epochWithinSchedule
#print axioms runningEpochAtItsRate

end Percolator.Incentives
