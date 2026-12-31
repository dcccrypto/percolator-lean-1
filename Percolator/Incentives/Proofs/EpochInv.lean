import Percolator.Incentives.Audit.History

/-!
# Percolator.Incentives.Proofs.EpochInv

The invariant behind `EpochWithinSchedule`, and what one instruction has to show to keep it.

The reserve of a config covers the weights of its targets, and a pool of the running epoch has at most the share of
the schedule that its target's weight gives. Pools are opened only in the running epoch and their caps never change,
so the sum of an epoch is fixed when the epoch ends.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- A record of the program, whatever its lamports. -/
def Rec (pid : Pubkey) (c : Chain) (k : Pubkey) (size : UInt64) (tag : UInt32) : Prop :=
  (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size = size.toNat ∧
  byteArrayReadU32 (c.acctOrEmpty k).data 0 = tag

instance (pid : Pubkey) (c : Chain) (k : Pubkey) (size : UInt64) (tag : UInt32) : Decidable (Rec pid c k size tag) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Active (pid : Pubkey) (c : Chain) (g : Pubkey) : Prop := Rec pid c g IncentiveConfig.size CONFIG
def IsCfg (pid : Pubkey) (c : Chain) (g : Pubkey) : Prop :=
  Rec pid c g IncentiveConfig.size CONFIG ∨ Rec pid c g IncentiveConfig.size BUILDING
def IsTarget (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop := Rec pid c k IncentiveTarget.size TARGET
def IsPool (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop := Rec pid c k EpochPool.size POOL

instance (pid : Pubkey) (c : Chain) (k : Pubkey) : Decidable (IsTarget pid c k) :=
  inferInstanceAs (Decidable (Rec _ _ _ _ _))

def targetAt (c : Chain) (k : Pubkey) : IncentiveTarget := IncentiveTarget.readBytes (c.acctOrEmpty k).data
def epochNow (c : Chain) (g : Pubkey) : Nat := epochAt (configAt c g) c.slot
def wr (c : Chain) (g : Pubkey) : Nat := (configAt c g).weightReserve.toNat
/-- The weight of the target `k` in the epoch `e`. -/
def weightAt (c : Chain) (k : Pubkey) (e : Nat) : Nat :=
  let t := targetAt c k
  (inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch e).toNat
/-- What the target `k` takes of the reserve of `g`. -/
def rsv (pid : Pubkey) (c : Chain) (g k : Pubkey) : Nat :=
  if IsTarget pid c k ∧ (targetAt c k).cfg = g then
    reserved (targetAt c k).activeWeight (targetAt c k).pendingWeight (targetAt c k).pendingActivateEpoch
  else 0

/-- What the target `k` adds to the number of targets of `g`. -/
def cnt (pid : Pubkey) (c : Chain) (g k : Pubkey) : Nat :=
  if IsTarget pid c k ∧ (targetAt c k).cfg = g then 1 else 0

/-- The schedule of a config: what never changes once it is active. -/
def SameSchedule (a b : IncentiveConfig) : Prop :=
  b.initEpochMint = a.initEpochMint ∧ b.rampStep = a.rampStep ∧ b.terminalEpochMint = a.terminalEpochMint ∧
  b.epochLenSlots = a.epochLenSlots ∧ b.genesisSlot = a.genesisSlot

theorem SameSchedule.refl (a : IncentiveConfig) : SameSchedule a a := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameSchedule.scheduled {a b : IncentiveConfig} (same : SameSchedule a b) (e : Nat) :
    scheduled b e = scheduled a e := by
  unfold Percolator.Incentives.scheduled
  rw [same.1, same.2.1, same.2.2.1]

theorem SameSchedule.epochAt {a b : IncentiveConfig} (same : SameSchedule a b) (slot : UInt64) :
    epochAt b slot = epochAt a slot := by
  unfold Percolator.Incentives.epochAt
  rw [same.2.2.2.1, same.2.2.2.2]

theorem inForce_le_reserved (active pending activate : UInt64) (e : Nat) :
    (inForce active pending activate e).toNat ≤ reserved active pending activate := by
  unfold inForce reserved
  have lt : active < pending ↔ active.toNat < pending.toNat := UInt64.lt_iff_toNat_lt
  by_cases held : activate ≠ 0 ∧ activate.toNat ≤ e
  · rw [ite_eq_left held]
    by_cases more : activate ≠ 0 ∧ active < pending
    · rw [ite_eq_left more]
      exact Nat.le_refl _
    · rw [ite_eq_right more]
      exact Nat.le_of_not_lt fun h => more ⟨held.1, lt.mpr h⟩
  · rw [ite_eq_right held]
    by_cases more : activate ≠ 0 ∧ active < pending
    · rw [ite_eq_left more]
      exact Nat.le_of_lt (lt.mp more.2)
    · rw [ite_eq_right more]
      exact Nat.le_refl _

/-- The rate in force in the epoch `e`. -/
def rateIn (cfg : IncentiveConfig) (e : Nat) : Nat :=
  (inForce cfg.activeMintBps cfg.pendingMintBps cfg.pendingMintActivateEpoch e).toNat
/-- What the schedule gives the epoch `e` at the rate in force in it. -/
def budget (cfg : IncentiveConfig) (e : Nat) : Nat := scheduled cfg e * rateIn cfg e / FULL

/-- The pool `p` with the share of the epoch's budget that its target's weight gives. -/
def Backed (pid : Pubkey) (c : Chain) (p : EpochPool) : Prop :=
  IsTarget pid c p.target ∧ (targetAt c p.target).cfg = p.cfg ∧
  p.epochMintCap.toNat ≤ budget (configAt c p.cfg) p.epoch.toNat * weightAt c p.target p.epoch.toNat / FULL ∧
  rateIn (configAt c p.cfg) p.epoch.toNat ≤ FULL

structure PoolFine (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop where
  config : Active pid c (poolAt c k).cfg
  past : (poolAt c k).epoch.toNat ≤ epochNow c (poolAt c k).cfg
  paid : (poolAt c k).totalMinted.toNat ≤ (poolAt c k).epochMintCap.toNat
  backed : (poolAt c k).epoch.toNat = epochNow c (poolAt c k).cfg → 0 < (poolAt c k).epochMintCap.toNat →
    Backed pid c (poolAt c k)
  born : (configAt c (poolAt c k).cfg).genesisSlot.toNat ≤ c.slot.toNat

def RatesWithin (a : IncentiveConfig) : Prop := a.activeMintBps.toNat ≤ FULL ∧ a.pendingMintBps.toNat ≤ FULL

/-- The limits of a config: the rates, and the number of targets. -/
def Bounded (a : IncentiveConfig) : Prop :=
  RatesWithin a ∧ a.targetCount.toNat ≤ a.maxTargets.toNat ∧ a.maxTargets.toNat ≤ 1024 ∧
  2 ≤ a.activationDelayEpochs.toNat

structure EpochInv (pid : Pubkey) (c : Chain) : Prop where
  alive : ∀ k, IsCfg pid c k ∨ IsTarget pid c k → (c.acctOrEmpty k).lamports ≠ 0
  pool : ∀ k, IsPool pid c k → PoolFine pid c k
  target : ∀ k, IsTarget pid c k → IsCfg pid c (targetAt c k).cfg
  reserve : ∀ g, IsCfg pid c g → (∀ L : List Pubkey, L.Nodup → (L.map (rsv pid c g)).sum ≤ wr c g) ∧ wr c g ≤ FULL
  within : ∀ (g : Pubkey) (e : UInt64) (L : List Pubkey), L.Nodup →
    (∀ k ∈ L, IsPool pid c k ∧ (poolAt c k).cfg = g ∧ (poolAt c k).epoch = e) →
    (L.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ scheduled (configAt c g) e.toNat
  bounds : ∀ g, IsCfg pid c g → Bounded (configAt c g)
  /-- A config counts every one of its targets, so the count is not 0 while there is one. -/
  counted : ∀ g, IsCfg pid c g → ∀ L : List Pubkey, L.Nodup →
    (L.map (cnt pid c g)).sum ≤ (configAt c g).targetCount.toNat
  covered : ∀ g, IsCfg pid c g → ∃ L : List Pubkey, L.Nodup ∧ wr c g ≤ (L.map (rsv pid c g)).sum

/-! ### Sums -/

theorem sum_le_sum {α : Type} {f g : α → Nat} : ∀ (L : List α), (∀ x ∈ L, f x ≤ g x) →
    (L.map f).sum ≤ (L.map g).sum
  | [], _ => Nat.le_refl _
  | x :: rest, le => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le x List.mem_cons_self) (sum_le_sum rest fun y h => le y (List.mem_cons_of_mem _ h))

theorem sum_share (s : Nat) {α : Type} (w : α → Nat) : ∀ (L : List α),
    (L.map fun x => s * w x / FULL).sum ≤ s * (L.map w).sum / FULL
  | [] => Nat.zero_le _
  | x :: rest => by
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.mul_add]
    refine Nat.le_trans (Nat.add_le_add_left (sum_share s w rest) _) ?_
    unfold FULL
    omega

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {L : List α}, L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) →
    (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: rest, nodup, inj => by
    rw [List.nodup_cons] at nodup
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun member => ?_, nodup_map_on nodup.2 fun a ha b hb =>
      inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨y, listed, same⟩ := List.mem_map.mp member
    exact nodup.1 (inj y (List.mem_cons_of_mem _ listed) x List.mem_cons_self same ▸ listed)

/-- A function that changes at one place. -/
theorem sum_update {α : Type} [DecidableEq α] {f f' : α → Nat} {x : α} (others : ∀ k, k ≠ x → f' k = f k)
    {bound bound' : Nat} (old : ∀ L : List α, L.Nodup → (L.map f).sum ≤ bound)
    (book : bound' + f x = bound + f' x) (L : List α) (nodup : L.Nodup) : (L.map f').sum ≤ bound' := by
  have split : ∀ (g : α → Nat) (M : List α), x ∈ M → (M.map g).sum = g x + ((M.erase x).map g).sum := by
    intro g M member
    have := ((List.perm_cons_erase member).map g).sum_nat
    simpa using this
  have rest : ((L.erase x).map f').sum = ((L.erase x).map f).sum := by
    refine congrArg List.sum (List.map_congr_left fun k member => others k ?_)
    exact ((List.Nodup.mem_erase_iff nodup).mp member).1
  have wide : (x :: L.erase x).Nodup :=
    List.nodup_cons.mpr ⟨fun h => ((List.Nodup.mem_erase_iff nodup).mp h).1 rfl, nodup.erase x⟩
  have bounded := old _ wide
  simp only [List.map_cons, List.sum_cons] at bounded
  by_cases here : x ∈ L
  · rw [split f' L here, rest]
    omega
  · rw [List.erase_of_not_mem here] at bounded rest
    rw [rest]
    omega

/-! ### The sum of the running epoch -/

/-- The caps of the running epoch add up to no more than its budget, from the pools and the reserve alone. -/
theorem running_rate {pid : Pubkey} {c : Chain} (g : Pubkey) (e : UInt64) (_ : Active pid c g)
    (now : e.toNat = epochNow c g)
    (pools : ∀ k, IsPool pid c k → PoolFine pid c k)
    (reserve : (∀ L : List Pubkey, L.Nodup → (L.map (rsv pid c g)).sum ≤ wr c g) ∧ wr c g ≤ FULL)
    (one : ∀ a b, IsPool pid c a → IsPool pid c b → (poolAt c a).target = (poolAt c b).target →
      (poolAt c a).epoch = (poolAt c b).epoch → a = b)
    (L : List Pubkey) (nodup : L.Nodup)
    (here : ∀ k ∈ L, IsPool pid c k ∧ (poolAt c k).cfg = g ∧ (poolAt c k).epoch = e) :
    (L.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ budget (configAt c g) e.toNat := by
  have share : ∀ k ∈ L, (poolAt c k).epochMintCap.toNat ≤
      budget (configAt c g) e.toNat * rsv pid c g (poolAt c k).target / FULL := by
    intro k listed
    obtain ⟨pool, mine, epoch⟩ := here k listed
    by_cases zero : (poolAt c k).epochMintCap.toNat = 0
    · rw [zero]
      exact Nat.zero_le _
    have backed := (pools k pool).backed (by rw [epoch, mine]; exact now) (Nat.pos_of_ne_zero zero)
    obtain ⟨is, tcfg, cap, -⟩ := backed
    rw [mine] at tcfg cap
    rw [epoch] at cap
    refine Nat.le_trans cap (Nat.div_le_div_right (Nat.mul_le_mul_left _ ?_))
    unfold rsv
    rw [ite_eq_left ⟨is, tcfg⟩]
    exact inForce_le_reserved _ _ _ _
  have targets : (L.map fun k => (poolAt c k).target).Nodup := by
    refine nodup_map_on nodup fun a ha b hb same => ?_
    exact one a b (here a ha).1 (here b hb).1 same ((here a ha).2.2.trans (here b hb).2.2.symm)
  have weights := Nat.le_trans (reserve.1 _ targets) reserve.2
  rw [List.map_map] at weights
  refine Nat.le_trans (sum_le_sum L share) (Nat.le_trans (sum_share _ _ L) ?_)
  refine Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ weights)) ?_
  rw [Nat.mul_div_cancel _ (by decide : 0 < FULL)]
  exact Nat.le_refl _

/-- And so no more than the schedule: an epoch with a pool that may mint has a rate of at most `FULL`. -/
theorem running {pid : Pubkey} {c : Chain} (g : Pubkey) (e : UInt64) (cfg : Active pid c g)
    (now : e.toNat = epochNow c g)
    (pools : ∀ k, IsPool pid c k → PoolFine pid c k)
    (reserve : (∀ L : List Pubkey, L.Nodup → (L.map (rsv pid c g)).sum ≤ wr c g) ∧ wr c g ≤ FULL)
    (one : ∀ a b, IsPool pid c a → IsPool pid c b → (poolAt c a).target = (poolAt c b).target →
      (poolAt c a).epoch = (poolAt c b).epoch → a = b)
    (L : List Pubkey) (nodup : L.Nodup)
    (here : ∀ k ∈ L, IsPool pid c k ∧ (poolAt c k).cfg = g ∧ (poolAt c k).epoch = e) :
    (L.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ scheduled (configAt c g) e.toNat := by
  by_cases some_ : ∃ k ∈ L, 0 < (poolAt c k).epochMintCap.toNat
  · obtain ⟨k, listed, positive⟩ := some_
    obtain ⟨pool, mine, epoch⟩ := here k listed
    have backed := (pools k pool).backed (by rw [epoch, mine]; exact now) positive
    have rate := backed.2.2.2
    rw [mine, epoch] at rate
    refine Nat.le_trans (running_rate g e cfg now pools reserve one L nodup here) ?_
    unfold budget
    refine Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ rate)) ?_
    rw [Nat.mul_div_cancel _ (by decide : 0 < FULL)]
    exact Nat.le_refl _
  · refine Nat.le_trans (sum_le_sum (g := fun _ => 0) L fun k listed => ?_) ?_
    · exact Nat.le_of_not_lt fun h => some_ ⟨k, listed, h⟩
    have zeros : ∀ M : List Pubkey, (M.map fun _ => 0).sum = 0 := fun M => by
      induction M with
      | nil => rfl
      | cons _ _ ih => simpa using ih
    rw [zeros]
    exact Nat.zero_le _

end Percolator.Incentives
