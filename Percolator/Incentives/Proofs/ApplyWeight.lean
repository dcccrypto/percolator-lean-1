import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.TransactionHandlerCreate
import Percolator.Incentives.Audit.ApplyWeight
import Percolator.Incentives.Proofs.OpenPool
import Percolator.Incentives.Proofs.Shared

/-!
# Percolator.Incentives.Proofs.ApplyWeight

The handler of op 12 in the words of its audit: what it checks, reads and calculates.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

theorem applyWeightCreate_eq : applyWeightCreate = Handler.createEntry weightMark applyWeight Err.invalidAccountData :=
  rfl

theorem weightApply_safe (now : UInt64) : (applyWeight now).toUpdateN.Safe := by
  refine (applyWeight now).safe
    (tSpecs := fun i => if i = 0 then IncentiveConfig.account { writable := true }
      else IncentiveTarget.account { writable := true })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact .inl (List.Mem.head _)
    | 1, 0 => exact .inr (List.Mem.head _)
    | 1, 1 => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => exact fun f hf => IncentiveConfig.set_inside _ f hf
    | 1 => exact fun f hf => IncentiveTarget.set_inside _ f hf

theorem weightApply_bounded (now : UInt64) : (applyWeight now).toUpdateN.Bounded := by
  refine (applyWeight now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [applyWeight, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 144 by decide⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, show 0 + 4 ≤ 168 by decide⟩
  · have cfgSize : UInt64.ofNat (x.acct WeightApplyAcc.cfg).data.size = 208 :=
      (sat _ (List.Mem.head _)).exactSize 208 rfl
    have propSize : UInt64.ofNat (x.acct WeightApplyAcc.prop).data.size = 144 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 144 rfl
    have targetSize : UInt64.ofNat (x.acct WeightApplyAcc.target).data.size = 168 :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))).exactSize
        168 rfl
    change 1 ≤ x.ix.size at long
    simp only [applyWeight]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct WeightApplyAcc.cfg).data.size).toNat
         rw [cfgSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct WeightApplyAcc.prop).data.size).toNat
         rw [propSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct WeightApplyAcc.target).data.size).toNat
         rw [targetSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 1 by decide) long

/-- What the check of the proposal account says. -/
theorem weightProp_sat_iff (d : ApplyWeight) : AccountSpec.Sat d.inputs WeightApplyAcc.prop proposalSpec ↔
    d.prop.old.data.size = 144 ∧ d.prop.before.magic = PROPOSAL := by
  have small : d.prop.old.data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[WeightApplyAcc.prop.val]'(Nat.lt_of_lt_of_le (by decide) d.enough))
      (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have length : UInt64.ofNat d.prop.old.data.size = 144 ↔ d.prop.old.data.size = 144 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    exact Iff.rfl
  constructor
  · intro sat
    exact ⟨length.mp (sat.exactSize 144 rfl), sat.tag 0 0x50525647 rfl⟩
  · rintro ⟨size, magic⟩
    have len := length.mpr size
    exact {
      writable := nofun
      signer := nofun
      owner := trivial
      minSize := fun _ => UInt64.le_of_eq len.symm
      magic := nofun
      tag := fun _ _ same => by
        cases same
        exact magic
      lamports := nofun
      exactSize := fun _ same => by
        cases same
        exact len }

theorem weightApply_specs_iff (d : ApplyWeight) : (∀ p ∈ (applyWeight d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.cfg.writable ∧ IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker) ∧
    AccountSpec.Sat d.inputs WeightApplyAcc.prop proposalSpec ∧ d.applied.writable ∧
    (d.payer.writable ∧ d.payer.signed) ∧
    (d.target.writable ∧ IsRecord d.target.old d.pid IncentiveTarget.size IncentiveTarget.marker) := by
  spec_facts [applyWeight, IncentiveConfig.account, IncentiveConfig.accountOf, IncentiveTarget.account,
    IncentiveTarget.accountOf]
  exact Iff.rfl

private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {c : β} :
    (x >>= f) = .ok c ↔ ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x
  · exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  · exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by injection e with e; subst e; exact h⟩

private theorem add_eq_ok {a b c : UInt64} :
    (Scalar.add a b).eval = .ok c ↔ a.toNat + b.toNat < 2 ^ 64 ∧ c = a + b := by
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error _) = .ok c ↔ _
  split
  · simp [*, eq_comm]
  · simp [*]

private theorem mulOne_eq_ok {a b c : UInt64} : (Scalar.mulDiv a b 1).eval = .ok c ↔
    a.toNat * b.toNat < 2 ^ 64 ∧ c = UInt64.ofNat (a.toNat * b.toNat) := by
  change (if (1 : UInt64) ≠ 0 ∧ a.toNat * b.toNat / (1 : UInt64).toNat < 2 ^ 64
    then Except.ok (UInt64.ofNat (a.toNat * b.toNat / (1 : UInt64).toNat)) else Except.error _) = .ok c ↔ _
  rw [show (1 : UInt64).toNat = 1 from rfl, Nat.div_one]
  split
  · rename_i h
    simp [h.2, eq_comm]
  · rename_i h
    exact iff_of_false (fun e => by cases e) (fun p => h ⟨by decide, p.1⟩)

def weightView (d : ApplyWeight) : ApplyWeightView :=
  let c := d.cfg.before
  let p := d.prop.before
  let t := d.target.before
  ⟨c.genesisSlot, c.epochLenSlots, c.activationDelayEpochs, t.activeWeight, t.pendingWeight, t.pendingActivateEpoch,
    c.weightReserve, p.votingEndSlot, p.newValue, p.proposalId, d.cfg.key, d.prop.key, d.payer.key⟩

theorem weightApply_reads_iff (d : ApplyWeight) (v : ApplyWeightView) :
    (applyWeight d.c.slot).read.eval d.inputs = .ok v ↔
    UInt64.ofNat d.ix.size = 1 ∧ d.prop.old.owner = d.cfg.before.govProgram ∧ d.prop.old.lamports ≠ 0 ∧
    d.prop.before.realm = d.cfg.before.govRealm ∧ d.prop.before.passed = PASSED ∧
    d.prop.before.actionKind = SET_WEIGHT ∧ d.target.before.cfg = d.cfg.key ∧
    d.prop.before.targetKey = d.target.key ∧ d.target.before.pendingPropId ≤ d.prop.before.proposalId ∧
    weightView d = v := by
  simp only [applyWeight]
  query_ok [GovProposal.q.realm, GovProposal.q.targetKey, IncentiveTarget.q.cfg, IncentiveConfig.q.govProgram,
    IncentiveConfig.q.govRealm, GovProposal.eval_q.passed, GovProposal.eval_q.actionKind,
    GovProposal.eval_q.votingEndSlot, GovProposal.eval_q.newValue, GovProposal.eval_q.proposalId,
    IncentiveConfig.eval_q.genesisSlot, IncentiveConfig.eval_q.epochLenSlots,
    IncentiveConfig.eval_q.activationDelayEpochs, IncentiveConfig.eval_q.weightReserve,
    IncentiveTarget.eval_q.activeWeight, IncentiveTarget.eval_q.pendingWeight,
    IncentiveTarget.eval_q.pendingActivateEpoch,
    IncentiveTarget.eval_q.pendingPropId, readKey]
  exact Iff.rfl

/-- The values that the handler calculates. -/
def weightOut (d : ApplyWeight) : ApplyWeightOut :=
  let c := d.cfg.before
  let t := d.target.before
  let now := epochAt c d.c.slot
  let effective := inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch now
  ⟨UInt64.ofNat (applyDeadline c d.prop.before), effective, UInt64.ofNat (now + c.activationDelayEpochs.toNat),
    UInt64.ofNat (c.weightReserve.toNat - reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch +
      reserved effective d.prop.before.newValue (UInt64.ofNat (now + c.activationDelayEpochs.toNat)))⟩

theorem weightApply_computed_iff (d : ApplyWeight) (out : ApplyWeightOut) :
    ((applyWeight d.c.slot).compute (weightView d) d.c.slot).eval = .ok out ↔
    1 ≤ d.cfg.before.activationDelayEpochs.toNat ∧ 0 < d.cfg.before.epochLenSlots.toNat ∧
    d.cfg.before.genesisSlot.toNat ≤ d.c.slot.toNat ∧ applyDeadline d.cfg.before d.prop.before < 2 ^ 64 ∧
    d.c.slot.toNat < applyDeadline d.cfg.before d.prop.before ∧
    epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat < 2 ^ 64 ∧
    d.prop.before.newValue.toNat ≤ FULL ∧
    (d.target.before.activeWeight = 0 →
      d.target.before.pendingActivateEpoch.toNat ≤ epochAt d.cfg.before d.c.slot) ∧
    reserved d.target.before.activeWeight d.target.before.pendingWeight d.target.before.pendingActivateEpoch ≤
      d.cfg.before.weightReserve.toNat ∧
    d.cfg.before.weightReserve.toNat -
        reserved d.target.before.activeWeight d.target.before.pendingWeight d.target.before.pendingActivateEpoch +
      reserved (inForce d.target.before.activeWeight d.target.before.pendingWeight
          d.target.before.pendingActivateEpoch (epochAt d.cfg.before d.c.slot)) d.prop.before.newValue
        (UInt64.ofNat (epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat)) ≤ FULL ∧
    out = weightOut d := by
  have le (a b : UInt64) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le
  have lt (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  have nat (n : Nat) (small : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have sum (a b : UInt64) (small : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt small]
  have one : (1 : UInt64).toNat = 1 := rfl
  have two : (2 : UInt64).toNat = 2 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  have full : (10000 : UInt64).toNat = 10000 := rfl
  have now (start : d.cfg.before.genesisSlot ≤ d.c.slot) :
      ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots).toNat = epochAt d.cfg.before d.c.slot := by
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ start]
    rfl
  have inNow (start : d.cfg.before.genesisSlot ≤ d.c.slot) :
      inEffect d.target.before.activeWeight d.target.before.pendingWeight d.target.before.pendingActivateEpoch
        ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots) = (weightOut d).inForce := by
    rw [inEffect_eq, now start]
    rfl
  -- the three steps of the deadline, given that it fits
  have steps (len : 0 < d.cfg.before.epochLenSlots.toNat)
      (fits : applyDeadline d.cfg.before d.prop.before < 2 ^ 64) :
      d.cfg.before.activationDelayEpochs.toNat + 2 < 2 ^ 64 ∧
      (d.cfg.before.activationDelayEpochs.toNat + 2) * d.cfg.before.epochLenSlots.toNat < 2 ^ 64 := by
    unfold applyDeadline at fits
    have grow := Nat.le_mul_of_pos_right (d.cfg.before.activationDelayEpochs.toNat + 2) len
    exact ⟨by omega, by omega⟩
  simp only [applyWeight, Scalar.eval_bind, bind_eq_ok, Scalar.eval_ok_require]
  change (∃ _, decide (1 ≤ d.cfg.before.activationDelayEpochs) = true ∧
    ∃ _, decide (0 < d.cfg.before.epochLenSlots) = true ∧
    ∃ _, decide (d.cfg.before.genesisSlot ≤ d.c.slot) = true ∧
    ∃ epochs, (Scalar.add d.cfg.before.activationDelayEpochs 2).eval = .ok epochs ∧
    ∃ span, (Scalar.mulDiv epochs d.cfg.before.epochLenSlots 1).eval = .ok span ∧
    ∃ deadline, (Scalar.add d.prop.before.votingEndSlot span).eval = .ok deadline ∧
    ∃ _, decide (d.c.slot < deadline) = true ∧
    ∃ activate, (Scalar.add ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots)
      d.cfg.before.activationDelayEpochs).eval = .ok activate ∧
    ∃ _, decide (d.prop.before.newValue ≤ 10000) = true ∧
    ∃ _, (d.target.before.activeWeight != 0 || decide (d.target.before.pendingActivateEpoch ≤
      (d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots)) = true ∧
    ∃ _, decide (taken d.target.before.activeWeight d.target.before.pendingWeight
      d.target.before.pendingActivateEpoch ≤ d.cfg.before.weightReserve) = true ∧
    ∃ free, (Scalar.sub d.cfg.before.weightReserve (taken d.target.before.activeWeight d.target.before.pendingWeight
      d.target.before.pendingActivateEpoch)).eval = .ok free ∧
    ∃ reserve, (Scalar.add free (taken (inEffect d.target.before.activeWeight d.target.before.pendingWeight
      d.target.before.pendingActivateEpoch ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots))
      d.prop.before.newValue activate)).eval = .ok reserve ∧
    ∃ _, decide (reserve ≤ 10000) = true ∧
    (Scalar.pure (⟨deadline, inEffect d.target.before.activeWeight d.target.before.pendingWeight
      d.target.before.pendingActivateEpoch ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots),
      activate, reserve⟩ : ApplyWeightOut)).eval = .ok out) ↔ _
  have pure_ok (a b : ApplyWeightOut) : (Scalar.pure a).eval = .ok b ↔ a = b :=
    ⟨fun h => Except.ok.inj h, fun h => h ▸ rfl⟩
  have sub_eq_ok {a b c : UInt64} : (Scalar.sub a b).eval = .ok c ↔ b.toNat ≤ a.toNat ∧ c = a - b := sub_ok
  simp only [decide_eq_true_eq, le, lt, add_eq_ok, mulOne_eq_ok, sub_eq_ok, pure_ok, one, two, zero, full, FULL]
  have untouched (start : d.cfg.before.genesisSlot ≤ d.c.slot) :
      (d.target.before.activeWeight != 0 || decide (d.target.before.pendingActivateEpoch ≤
        (d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots)) = true ↔
      (d.target.before.activeWeight = 0 →
        d.target.before.pendingActivateEpoch.toNat ≤ epochAt d.cfg.before d.c.slot) := by
    rw [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, le, now start]
    by_cases none : d.target.before.activeWeight = 0
    · simp [none]
    · simp [none]
  have value (len : 0 < d.cfg.before.epochLenSlots.toNat)
      (fits : applyDeadline d.cfg.before d.prop.before < 2 ^ 64) :
      d.prop.before.votingEndSlot + UInt64.ofNat
        ((d.cfg.before.activationDelayEpochs + 2).toNat * d.cfg.before.epochLenSlots.toNat) =
        (weightOut d).deadline ∧
      d.prop.before.votingEndSlot.toNat + (UInt64.ofNat
        ((d.cfg.before.activationDelayEpochs + 2).toNat * d.cfg.before.epochLenSlots.toNat)).toNat =
        applyDeadline d.cfg.before d.prop.before := by
    obtain ⟨a, b⟩ := steps len fits
    have e : (d.cfg.before.activationDelayEpochs + 2).toNat = d.cfg.before.activationDelayEpochs.toNat + 2 :=
      sum _ _ (by rw [two]; exact a)
    rw [e]
    have total : d.prop.before.votingEndSlot.toNat + (UInt64.ofNat
        ((d.cfg.before.activationDelayEpochs.toNat + 2) * d.cfg.before.epochLenSlots.toNat)).toNat =
        applyDeadline d.cfg.before d.prop.before := by
      rw [nat _ b]
      rfl
    refine ⟨UInt64.toNat_inj.mp ?_, total⟩
    rw [sum _ _ (by rw [total]; exact fits), total]
    exact (nat _ fits).symm
  have next (start : d.cfg.before.genesisSlot ≤ d.c.slot)
      (fits : epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat < 2 ^ 64) :
      (d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots + d.cfg.before.activationDelayEpochs =
        (weightOut d).activate := by
    refine UInt64.toNat_inj.mp ?_
    rw [sum _ _ (by rw [now start]; exact fits), now start]
    exact (nat _ fits).symm
  -- the new reserve
  have kept (start : d.cfg.before.genesisSlot ≤ d.c.slot)
      (fits : epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat < 2 ^ 64)
      (held : reserved d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch ≤ d.cfg.before.weightReserve.toNat) :
      (d.cfg.before.weightReserve - taken d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch).toNat = d.cfg.before.weightReserve.toNat -
          reserved d.target.before.activeWeight d.target.before.pendingWeight d.target.before.pendingActivateEpoch ∧
      (taken (weightOut d).inForce d.prop.before.newValue (weightOut d).activate).toNat =
        reserved (inForce d.target.before.activeWeight d.target.before.pendingWeight
          d.target.before.pendingActivateEpoch (epochAt d.cfg.before d.c.slot)) d.prop.before.newValue
          (UInt64.ofNat (epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat)) := by
    refine ⟨?_, taken_eq _ _ _⟩
    rw [UInt64.toNat_sub_of_le _ _ ((le _ _).mpr (by rw [taken_eq]; exact held)), taken_eq]
  constructor
  · rintro ⟨_, delay, _, len, _, start, epochs, ⟨f1, rfl⟩, span, ⟨f2, rfl⟩, deadline, ⟨f3, rfl⟩, _, before, activate,
      ⟨f4, rfl⟩, _, part, _, waits, _, held, free, ⟨-, rfl⟩, reserve, ⟨f5, rfl⟩, _, room, rfl⟩
    have start' := (le _ _).mpr start
    have e : (d.cfg.before.activationDelayEpochs + 2).toNat = d.cfg.before.activationDelayEpochs.toNat + 2 :=
      sum _ _ (by rw [two]; exact f1)
    have fits : applyDeadline d.cfg.before d.prop.before < 2 ^ 64 := by
      rw [nat _ f2, e] at f3
      exact f3
    obtain ⟨same, total⟩ := value len fits
    rw [now start'] at f4
    rw [sum _ _ f3, total] at before
    rw [inNow start', next start' f4] at f5 room
    rw [taken_eq] at held
    obtain ⟨free, more⟩ := kept start' f4 held
    rw [sum _ _ f5] at room
    rw [free, more] at room
    refine ⟨delay, len, start, fits, before, f4, part, (untouched start').mp waits, held, room, ?_⟩
    have reserve : d.cfg.before.weightReserve - taken d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch +
        taken (weightOut d).inForce d.prop.before.newValue (weightOut d).activate = (weightOut d).reserve := by
      refine UInt64.toNat_inj.mp ?_
      have small := Nat.lt_of_le_of_lt room (by decide : 10000 < 2 ^ 64)
      rw [sum _ _ (by rw [free, more]; exact small), free, more]
      exact (nat _ small).symm
    rw [same, inNow start', next start' f4, reserve]
  · rintro ⟨delay, len, start, fits, before, soon, part, waits, held, room, rfl⟩
    have start' := (le _ _).mpr start
    obtain ⟨a, b⟩ := steps len fits
    have e : (d.cfg.before.activationDelayEpochs + 2).toNat = d.cfg.before.activationDelayEpochs.toNat + 2 :=
      sum _ _ (by rw [two]; exact a)
    obtain ⟨same, total⟩ := value len fits
    have f3 : d.prop.before.votingEndSlot.toNat + (UInt64.ofNat
        ((d.cfg.before.activationDelayEpochs + 2).toNat * d.cfg.before.epochLenSlots.toNat)).toNat < 2 ^ 64 := by
      rw [total]
      exact fits
    obtain ⟨free, more⟩ := kept start' soon held
    have small := Nat.lt_of_le_of_lt room (by decide : 10000 < 2 ^ 64)
    have reserve : d.cfg.before.weightReserve - taken d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch +
        taken (weightOut d).inForce d.prop.before.newValue (weightOut d).activate = (weightOut d).reserve := by
      refine UInt64.toNat_inj.mp ?_
      rw [sum _ _ (by rw [free, more]; exact small), free, more]
      exact (nat _ small).symm
    have total' : (d.cfg.before.weightReserve - taken d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch).toNat +
        (taken (weightOut d).inForce d.prop.before.newValue (weightOut d).activate).toNat < 2 ^ 64 := by
      rw [free, more]
      exact small
    refine ⟨(), delay, (), len, (), start, _, ⟨a, rfl⟩, _, ⟨by rw [e]; exact b, rfl⟩, _, ⟨f3, rfl⟩, (), ?_, _,
      ⟨by rw [now start']; exact soon, rfl⟩, (), part, (),
        (untouched start').mpr waits, (), (by rw [taken_eq]; exact held),
        _,
          ⟨by rw [taken_eq]; exact held, rfl⟩, _,
      ⟨by rw [inNow start', next start' soon]; exact total', rfl⟩, (), ?_, ?_⟩
    · rw [sum _ _ f3, total]
      exact before
    · rw [inNow start', next start' soon, reserve]
      change (UInt64.ofNat _).toNat ≤ 10000
      rw [nat _ small]
      exact room
    · rw [same, inNow start', next start' soon, reserve]

end Percolator.Incentives
