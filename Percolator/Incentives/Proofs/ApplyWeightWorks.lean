import LeanSVM.Verify.PassedWalkAttempt
import Percolator.Incentives.Proofs.ApplyWeight

/-!
# Percolator.Incentives.Proofs.ApplyWeightWorks

The audit's promises of op 12: what a success had and did, and that an allowed call succeeds.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

/-- What the address of the mark of a proposal is made of. -/
def weightMarkSeeds (cfg prop : Pubkey) : List UInt8 :=
  u32ToLeBytes seedMarker ++ pubkeyToBytes cfg ++ pubkeyToBytes prop

theorem weightMark_accepted_iff (x : Query.Inputs (Fin WeightApplyAcc.count)) : weightMark.address.matchesPda x = true ↔
    AtCanonical (weightMarkSeeds (x.key WeightApplyAcc.cfg) (x.key WeightApplyAcc.prop)) x.pid (x.key
        WeightApplyAcc.applied) := by
  have bytes : weightMark.address.flatBytes x = weightMarkSeeds (x.key WeightApplyAcc.cfg) (x.key
      WeightApplyAcc.prop) := by
    rw [weightMarkSeeds, List.append_assoc]
    rfl
  constructor
  · intro ok
    rw [PdaCheck.matchesPda_iff] at ok
    unfold PdaSeeds.canonical at ok
    rw [bytes] at ok
    exact ⟨_, ok⟩
  · rintro ⟨bump, found⟩
    rw [PdaCheck.matchesPda_iff]
    unfold PdaSeeds.canonical
    rw [bytes]
    have same : weightMark.address.bump x = bump := by
      unfold PdaCheck.bump PdaSeeds.canonical
      rw [bytes]
      exact congrArg (fun r : Option (List UInt8 × UInt8) => (r.map Prod.snd).getD 0) found
    rw [same]
    exact found

/-- The mark that op 12 writes. -/
def weightMarkData (d : ApplyWeight) : AppliedProposal :=
  AppliedProposal.mk d.cfg.key d.prop.key d.prop.before.proposalId (weightOut d).deadline d.payer.key

/-- The config that op 12 leaves. -/
def weightCfgAfter (d : ApplyWeight) : IncentiveConfig := { d.cfg.before with weightReserve := (weightOut d).reserve }

/-- The target that op 12 leaves. -/
def weightTargetAfter (d : ApplyWeight) : IncentiveTarget :=
  { d.target.before with
    activeWeight := (weightOut d).inForce
    pendingWeight := d.prop.before.newValue
    pendingActivateEpoch := (weightOut d).activate
    pendingPropId := d.prop.before.proposalId }

theorem applyWeight_full (d : ApplyWeight) (h : d.ok) : (d.Allowed ∧
    (New d.c.rent d.pid AppliedProposal.size d.applied ∧ d.applied.Survives ∧
      byteArrayReadU32 d.applied.new.data 0 = MARKER ∧ d.applied.after = weightMarkData d ∧
      d.cfg.after = weightCfgAfter d ∧ d.cfg.OnlyDataChanges ∧ d.target.after = weightTargetAfter d ∧
      d.target.OnlyDataChanges ∧ Paid d.payer (missing d.c.rent d.applied AppliedProposal.size) ∧
      d.OnlyChanges [d.cfg.key, d.applied.key, d.payer.key, d.target.key])) ∧
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG ∧ byteArrayReadU32 d.target.new.data 0 = TARGET := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((12 : UInt8), applyWeightEntry) ∈ rows) h
  unfold applyWeightEntry at ran
  obtain ⟨six, ran⟩ := RanCalling.exactly d.fits ran (show 6 < 2 ^ 64 by decide)
  rw [applyWeightCreate_eq] at ran
  obtain ⟨many, v, new, _, saw, differ, address, signed, system, sat, read, computed, _, made, _, wrote⟩ :=
    Handler.ran_create applyWeight (create := weightMark) (weightApply_safe _) (weightApply_bounded _) d.fits ran
      (fun i => by
        match i with
        | 0 => exact ⟨show (0 : Fin 6) ≠ 3 by decide, show (0 : Fin 6) ≠ 2 by decide⟩
        | 1 => exact ⟨show (5 : Fin 6) ≠ 3 by decide, show (5 : Fin 6) ≠ 2 by decide⟩)
      (show WeightApplyAcc.count < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have same : trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex WeightApplyAcc.count many) WeightApplyAcc.count
      = d.inputs := rfl
  simp only [same] at differ address signed system sat read computed made wrote key
  have pid : d.inputs.pid = d.pid := saw.program ▸ by rw [same]
  obtain ⟨⟨cfgW, cfgRec⟩, propSat, appliedW, ⟨payerW, payerS⟩, targetW, targetRec⟩ := (weightApply_specs_iff d).mp sat
  obtain ⟨propSize, magic⟩ := (weightProp_sat_iff d).mp propSat
  obtain ⟨len, owner, live, realm, passed, kind, tcfg, tkey, newer, rfl⟩ := (weightApply_reads_iff d v).mp read
  obtain ⟨delay, span, start, fits, soon, next, begun, part, held, room, rfl⟩ := (weightApply_computed_iff d new).mp computed
  have distinct : d.Distinct := by
    unfold Attempt.Distinct
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.length_map] at hi hj
    have ne := differ ⟨i, show i < 6 by omega⟩ ⟨j, show j < 6 by omega⟩ (fun e => Nat.ne_of_lt lt (Fin.mk.inj e))
    rw [← key, ← key] at ne
    rw [List.getElem_map, List.getElem_map]
    exact ne
  have size : d.ix.size = 1 := (d.ix_size_iff 1 (by decide)).mp len
  have at' := (weightMark_accepted_iff d.inputs).mp address
  rw [← key, ← key, ← key, pid] at at'
  have made' : Created d.c d.committed d.pid (d.key WeightApplyAcc.payer) (d.key WeightApplyAcc.applied)
      AppliedProposal.size (AppliedProposal.init (weightMarkData d)).words := by
    rw [key, key]
    exact made
  obtain ⟨fresh, paid, stays, bytes⟩ := d.created h made' id AppliedProposal.readBytes
  have sys : d.sys.key = systemProgId := (key WeightApplyAcc.sys).trans system
  have zeros : 120 ≤ (DslCreateRecord.zeroData AppliedProposal.size).size := by
    rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]
    decide
  -- the writes to the config and the target
  have cfgSize : d.cfg.old.data.size = 208 := cfgRec.2.2.1
  have targetSize : d.target.old.data.size = 168 := targetRec.2.2.1
  let cfgWords := (IncentiveConfig.set [.weightReserve (weightOut d).reserve]).words
  let targetWords := (IncentiveTarget.set [.activeWeight (weightOut d).inForce, .pendingWeight d.prop.before.newValue,
    .pendingActivateEpoch (weightOut d).activate, .pendingPropId d.prop.before.proposalId]).words
  let list : List (Pubkey × Contract.Words) := List.ofFn (n := 2) fun i =>
    if i = 0 then (d.key WeightApplyAcc.cfg, cfgWords) else (d.key WeightApplyAcc.target, targetWords)
  have listedCfg : (d.key WeightApplyAcc.cfg, cfgWords) ∈ list := List.mem_ofFn.mpr ⟨0, rfl⟩
  have listedTarget : (d.key WeightApplyAcc.target, targetWords) ∈ list := List.mem_ofFn.mpr ⟨1, rfl⟩
  have writes : WroteBut d.c d.committed d.pid list
      [d.key WeightApplyAcc.payer, d.key WeightApplyAcc.applied] := by
    have shape : list = List.ofFn (n := 2) fun i =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex WeightApplyAcc.count many) WeightApplyAcc.count).key
          ((applyWeight d.c.slot).targets i),
          ((applyWeight d.c.slot).fields i (weightView d) d.c.slot (weightOut d)).words) := by
      refine congrArg List.ofFn (funext fun i => ?_)
      match i with
      | 0 => exact Prod.ext (key _) rfl
      | 1 => exact Prod.ext (key _) rfl
    rw [shape, key, key]
    exact wrote
  have freeCfg : d.key WeightApplyAcc.cfg ∉ [d.key WeightApplyAcc.payer, d.key WeightApplyAcc.applied] := by
    rw [key, key, key]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨differ _ _ (by decide), differ _ _ (by decide)⟩
  have freeTarget : d.key WeightApplyAcc.target ∉ [d.key WeightApplyAcc.payer, d.key WeightApplyAcc.applied] := by
    rw [key, key, key]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨differ _ _ (by decide), differ _ _ (by decide)⟩
  have apart : d.key WeightApplyAcc.cfg ≠ d.key WeightApplyAcc.target := by
    rw [key, key]
    exact differ _ _ (by decide)
  have dataCfg := d.newData h writes listedCfg freeCfg cfgRec.1 IncentiveConfig.readBytes
  have dataTarget := d.newData h writes listedTarget freeTarget targetRec.1 IncentiveTarget.readBytes
  have cfgMark : byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
    change byteArrayReadU32 (d.account WeightApplyAcc.cfg IncentiveConfig.readBytes).new.data 0 = _
    rw [dataCfg]
    change byteArrayReadU32 (afterWrites d.cfg.old cfgWords) 0 = _
    rw [TypedRecord.afterWrites_eq, IncentiveConfig.set_marker _ _ (show 208 ≤ d.cfg.old.data.size by omega)]
    · rfl
    · exact cfgRec.2.2.2
  have targetMark : byteArrayReadU32 d.target.new.data 0 = TARGET := by
    change byteArrayReadU32 (d.account WeightApplyAcc.target IncentiveTarget.readBytes).new.data 0 = _
    rw [dataTarget]
    change byteArrayReadU32 (afterWrites d.target.old targetWords) 0 = _
    rw [TypedRecord.afterWrites_eq, IncentiveTarget.set_marker _ _ (show 168 ≤ d.target.old.data.size by omega)]
    · rfl
    · exact targetRec.2.2.2
  refine ⟨?_, cfgMark, targetMark⟩
  refine ⟨⟨distinct, six, size, sys, cfgW, appliedW, payerS, payerW, cfgRec,
    ⟨owner, propSize, live, magic, realm, passed, soon⟩, at', fresh.1, delay, span, start, fits, next, kind, part,
    targetW, targetRec, tcfg, tkey.symm, held, room, newer, begun⟩,
    fresh, stays, ?_, ?_, ?_, d.onlyData h writes listedCfg freeCfg cfgRec.1 _, ?_,
    d.onlyData h writes listedTarget freeTarget targetRec.1 _, paid, ?_⟩
  · rw [bytes]
    exact AppliedProposal.init_marker _ _ zeros
  · change AppliedProposal.readBytes (d.account WeightApplyAcc.applied AppliedProposal.readBytes).new.data = _
    rw [bytes]
    exact AppliedProposal.readBytes_init _ _ zeros
  · change IncentiveConfig.readBytes (d.account WeightApplyAcc.cfg IncentiveConfig.readBytes).new.data = _
    rw [dataCfg]
    change IncentiveConfig.readBytes (afterWrites d.cfg.old cfgWords) = _
    rw [TypedRecord.afterWrites_eq, IncentiveConfig.readBytes_set _ _ (show 208 ≤ d.cfg.old.data.size by omega)]
    rfl
  · change IncentiveTarget.readBytes (d.account WeightApplyAcc.target IncentiveTarget.readBytes).new.data = _
    rw [dataTarget]
    change IncentiveTarget.readBytes (afterWrites d.target.old targetWords) = _
    rw [TypedRecord.afterWrites_eq, IncentiveTarget.readBytes_set _ _ (show 168 ≤ d.target.old.data.size by omega)]
    rfl
  · refine d.onlyChanges writes (fun p member => ?_) (fun k member => ?_)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      match i with
      | 0 => exact List.Mem.head _
      | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      rcases member with rfl | rfl
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inl rfl)

theorem applyWeight_both (d : ApplyWeight) (h : d.ok) : d.Allowed ∧
    (New d.c.rent d.pid AppliedProposal.size d.applied ∧ d.applied.Survives ∧
      byteArrayReadU32 d.applied.new.data 0 = MARKER ∧ d.applied.after = weightMarkData d ∧
      d.cfg.after = weightCfgAfter d ∧ d.cfg.OnlyDataChanges ∧ d.target.after = weightTargetAfter d ∧
      d.target.OnlyDataChanges ∧ Paid d.payer (missing d.c.rent d.applied AppliedProposal.size) ∧
      d.OnlyChanges [d.cfg.key, d.applied.key, d.payer.key, d.target.key]) := (applyWeight_full d h).1

theorem applyWeight_onlyIf : ApplyWeight.OnlyIf := fun d h => (applyWeight_both d h).1

theorem applyWeight_marks : ApplyWeight.Marks := fun d h => by
  obtain ⟨allowed, new, stays, mark, after, _⟩ := applyWeight_both d h
  have fits : applyDeadline d.cfg.before d.prop.before < 2 ^ 64 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fits, _⟩ := allowed
    exact fits
  refine ⟨new, stays, mark, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [after]; try rfl)
  change (UInt64.ofNat (applyDeadline d.cfg.before d.prop.before)).toNat = _
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]

theorem applyWeight_weight : ApplyWeight.Weight := fun d h => by
  obtain ⟨allowed, _, _, _, _, cfgAfter, cfgOnly, after, only, paid, changes⟩ := applyWeight_both d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, next, _, part, _, _, _, _, held, room, _⟩ := allowed
  dsimp only
  have activate : (weightOut d).activate.toNat =
      epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat := by
    change (UInt64.ofNat (epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat)).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt next]
  rw [after, cfgAfter]
  refine ⟨rfl, rfl, activate, rfl, ?_, rfl, cfgOnly, only, paid, changes⟩
  have small := Nat.lt_of_le_of_lt room (by decide : FULL < 2 ^ 64)
  have reserve : (weightOut d).reserve.toNat = d.cfg.before.weightReserve.toNat -
      reserved d.target.before.activeWeight d.target.before.pendingWeight d.target.before.pendingActivateEpoch +
      reserved (weightOut d).inForce d.prop.before.newValue (weightOut d).activate := by
    change (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    rfl
  change (weightOut d).reserve.toNat +
      reserved d.target.before.activeWeight d.target.before.pendingWeight d.target.before.pendingActivateEpoch =
    d.cfg.before.weightReserve.toNat +
      reserved (weightOut d).inForce d.prop.before.newValue (weightOut d).activate
  rw [reserve]
  omega

theorem applyWeight_works : ApplyWeight.Works := fun d plain plainPayer usual pays allowed => by
  obtain ⟨distinct, six, size, sys, cfgW, appliedW, payerS, payerW, cfgRec,
    ⟨owner, propSize, live, magic, realm, passed, soon⟩, address, unused, delay, span, start, fits, next, kind, part,
    targetW, targetRec, tcfg, tkey, held, room, newer, begun⟩ := allowed
  have long : UInt64.toNat 1 ≤ d.ix.size := by rw [size]; decide
  have len : UInt64.ofNat d.ix.size = 1 := by rw [size]; rfl
  have different : d.payer.key ≠ d.applied.key := by
    have few : (d.metas.map (·.key)).length = 6 := (List.length_map _).trans six
    intro same
    refine absurd ?_ (List.pairwise_iff_getElem.mp distinct 2 3 (few ▸ by decide) (few ▸ by decide) (by decide))
    simp only [List.getElem_map]
    exact same.symm
  have unique : ((d.metas.take WeightApplyAcc.count).map (·.key)).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq six)]
    exact distinct
  have runs : entry ACC_MEM_LO d.start =
      Handler.createEntry weightMark applyWeight Err.invalidAccountData ACC_MEM_LO d.start := by
    rw [d.row_start (rows := rows) rfl (by simp [rows] : ((12 : UInt8), applyWeightEntry) ∈ rows)]
    unfold applyWeightEntry
    refine (CheckedDispatch.exactly_run (n := 6) (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
      (st := d.start) d.fits rfl (by decide)).trans ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), applyWeightCreate_eq]
  have apart : d.cfg.key ≠ d.target.key := by
    have few : (d.metas.map (·.key)).length = 6 := (List.length_map _).trans six
    intro same
    refine absurd ?_ (List.pairwise_iff_getElem.mp distinct 0 5 (few ▸ by decide) (few ▸ by decide) (by decide))
    simp only [List.getElem_map]
    exact same
  refine d.create_ok applyWeight (create := weightMark) (dupErr := Err.invalidAccountData) (weightApply_safe _)
    (weightApply_bounded _) runs unique long
    ((weightApply_specs_iff d).mpr ⟨⟨cfgW, cfgRec⟩, (weightProp_sat_iff d).mpr ⟨propSize, magic⟩, appliedW,
        ⟨payerW, payerS⟩, targetW, targetRec⟩)
    (fun p member => by
      rcases List.mem_singleton.mp member with rfl
      exact apart) (v := weightView d)
    ((weightApply_reads_iff d _).mpr ⟨len, owner, live, realm, passed, kind, tcfg, tkey.symm, newer, rfl⟩)
    ((weightApply_computed_iff d _).mpr ⟨delay, span, start, fits, soon, next, begun, part, held, room,
      rfl⟩) ?_
  exact {
    atItsAddress := (weightMark_accepted_iff d.inputs).mpr address
    seedsInside := ⟨trivial, trivial, trivial, trivial⟩
    system := sys
    signs := payerS
    different := different
    writable := ⟨payerW, appliedW⟩
    unused := ⟨unused.1, unused.2, plain⟩
    pays := fun less => by
      have need := pays.2.2 (Nat.sub_pos_of_lt less)
      exact ⟨need.1.1, need.1.2, plainPayer, Nat.sub_le_iff_le_add'.mp need.2⟩
    rent := usual }

#print axioms applyWeight_onlyIf
#print axioms applyWeight_works
#print axioms applyWeight_marks
#print axioms applyWeight_weight

theorem applyWeight_keeps : ∀ d : ApplyWeight, d.ok →
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG ∧ byteArrayReadU32 d.target.new.data 0 = TARGET :=
  fun d h => (applyWeight_full d h).2

end Percolator.Incentives
