import Percolator.Governance.Audit.Decide
import Percolator.Governance.Proofs.Propose

/-!
# Proofs of `Governance/Audit/Decide.lean`
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.Decide
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Audit Percolator.Governance.Proofs.Lock
open Percolator.Governance.Proofs.Propose (byte4 byte5 byte6 byte_ext bit_mod)
open scoped Percolator.Governance.Proofs.Propose

/-! ### The first word of a proposal -/

theorem with_magic (w : UInt64) (p : UInt8) : (withPassed w p).toUInt32 = w.toUInt32 := by
  apply UInt32.toBitVec_inj.mp
  unfold withPassed
  ext i hi
  have ones : ∀ i (h : i < 32), (4294967295#32)[i] = true := by decide
  simp [ones i hi]

theorem with_passed (w : UInt64) (p : UInt8) : (withPassed w p >>> 32).toUInt8 = p := by
  unfold withPassed
  bits

theorem with_action (w : UInt64) (p : UInt8) : (withPassed w p >>> 40).toUInt8 = (w >>> 40).toUInt8 := by
  unfold withPassed
  bits

theorem with_target (w : UInt64) (p : UInt8) : (withPassed w p >>> 48).toUInt8 = (w >>> 48).toUInt8 := by
  unfold withPassed
  bits

/-- Only `passed` of the proposal changes. -/
theorem decided (d : ByteArray) (size : d.size = 144) (p : UInt8) :
    GovProposal.readBytes (patch d 0 (u64ToLeBytes (withPassed (byteArrayReadU64 d 0) p))) =
      { GovProposal.readBytes d with passed := p } := by
  simp only [GovProposal.readBytes, u32_low, byte4 _ 0, byte5 _ 0, byte6 _ 0, GovProposal.magicOff,
    GovProposal.passedOff, GovProposal.actionKindOff, GovProposal.targetKindOff, GovProposal.realmOff,
    GovProposal.proposalIdOff, GovProposal.targetKeyOff, GovProposal.receiptProgramOff, GovProposal.newValueOff,
    GovProposal.votingEndSlotOff, GovProposal.snapshotSupplyOff, GovProposal.yesVotesOff, UInt64.reduceToNat]
  dsl_read_back
  simp only [with_magic, with_passed, with_action, with_target]

/-! ### What both ops ask of the votes -/

theorem strictMajority_iff_nat (yes snapshot live : UInt64) :
    strictMajority yes snapshot live = true ↔ max snapshot.toNat live.toNat < 2 * yes.toNat := by
  simp only [strictMajority, gt_iff_lt, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_div,
    UInt64.reduceToNat, LeanSVM.Verify.maxU64_toNat]
  omega

theorem veto_majority (yes recorded current other : UInt64) : strictVetoMajority yes recorded current other = true ↔
    0 < max recorded.toNat current.toNat ∧ max recorded.toNat current.toNat < 2 * yes.toNat ∧
      (other < yes ∨ max recorded.toNat current.toNat ≤ yes.toNat) := by
  simp only [strictVetoMajority, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt,
    LeanSVM.Verify.maxU64_toNat, LeanSVM.Verify.minU64_toNat, UInt64.toNat_div, UInt64.reduceToNat]
  grind [LeanSVM.Verify.maxU64_toNat, UInt64.toNat_sub_of_le, UInt64.le_iff_toNat_le]

/-- The yes votes of the target on the coins of today, `a * min c d / d`. It exists for every `d` above 0. -/
theorem barred {a c d bar : UInt64} : (Scalar.mulDiv a (LeanSVM.Verify.minU64 c d) d).eval = .ok bar ↔
    0 < d.toNat ∧ bar.toNat = a.toNat * min c.toNat d.toNat / d.toNat := by
  change (if d ≠ 0 ∧ a.toNat * (LeanSVM.Verify.minU64 c d).toNat / d.toNat < 2 ^ 64 then
      Except.ok (UInt64.ofNat (a.toNat * (LeanSVM.Verify.minU64 c d).toNat / d.toNat))
    else .error Err.arithmeticOverflow) = .ok bar ↔ _
  rw [LeanSVM.Verify.minU64_toNat]
  have positive : d ≠ 0 ↔ 0 < d.toNat := by
    rw [ne_eq, ← UInt64.toNat_inj]
    exact Nat.pos_iff_ne_zero.symm
  have fits : a.toNat * min c.toNat d.toNat / d.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.div_le_of_le_mul (Nat.mul_comm d.toNat a.toNat ▸ Nat.mul_le_mul_left _ (Nat.min_le_right _ _)))
      a.toNat_lt
  have value := UInt64.toNat_ofNat_of_lt' fits
  by_cases nonzero : 0 < d.toNat
  · rw [ite_eq_left ⟨positive.mpr nonzero, fits⟩]
    constructor
    · intro same
      cases same
      exact ⟨nonzero, value⟩
    · rintro ⟨-, is⟩
      exact congrArg _ (UInt64.toNat_inj.mp (value.trans is.symm))
  · rw [ite_eq_right (fun h => nonzero (positive.mp h.1))]
    exact ⟨nofun, fun h => absurd h.1 nonzero⟩

/-- A veto has more votes than that exactly if it has a larger share of those coins. -/
theorem barred_lt {a c d bar yes : UInt64} (some_ : 0 < d.toNat)
    (is : bar.toNat = a.toNat * min c.toNat d.toNat / d.toNat) :
    bar < yes ↔ a.toNat * min c.toNat d.toNat < yes.toNat * d.toNat := by
  rw [UInt64.lt_iff_toNat_lt, is]
  exact Nat.div_lt_iff_lt_mul some_

/-- `dsl_unpack` for the two handlers and what they share. -/
local macro "open_decide" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| (
  svm_query_ok [finalizeHandler, vetoHandler, ballot, Ballot.inTime] $[$loc]?
  try dsimp (config := { instances := true }) only [Key.get] $[$loc]?
  try simp only [decide_eq_true_eq, bne_iff_ne] $[$loc]?))

/-- What `ballot` reads. -/
abbrev ballotOf (p : GovProposal) (r : GovRealm) (mint : ChainAcct) (first : UInt64) : Ballot :=
  ⟨first, p.proposalId, p.votingEndSlot, r.votingPeriodSlots, p.yesVotes, p.snapshotSupply, mint.splSupply⟩

theorem inTime_iff (p : GovProposal) (r : GovRealm) (mint : ChainAcct) (first slot : UInt64) :
    ((ballotOf p r mint first).inTime slot).eval = .ok () ↔ InTime p r slot := by
  open_decide
  constructor
  · rintro ⟨_, sum, before⟩
    obtain ⟨rfl, fits⟩ := add_ok sum
    exact ⟨fits ▸ UInt64.toNat_lt _, fits ▸ UInt64.lt_iff_toNat_lt.mp before⟩
  · rintro ⟨fits, before⟩
    refine ⟨_, ite_eq_left fits, UInt64.lt_iff_toNat_lt.mpr ?_⟩
    rw [MathAuto.toNat_add_eq fits]
    exact before

/-! ### The accounts -/

theorem mint_iff {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (i : Fin n) :
    ({ minSize := 82 } : AccountSpec (Fin n)).Sat d.inputs i ↔ 82 ≤ (d.c.acctOrEmpty (d.key i)).data.size := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have same : (82 : UInt64) ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size ↔
      82 ≤ (d.c.acctOrEmpty (d.key i)).data.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' small]
    rfl
  refine ⟨fun sat => same.mp (sat.minSize (show (82 : UInt64) > 0 by decide)), fun size => ?_⟩
  exact {
    writable := nofun
    signer := nofun
    owner := trivial
    minSize := fun _ => same.mpr size
    magic := nofun
    tag := nofun
    lamports := nofun
    exactSize := nofun }

/-! ### Op 5 -/

section Finalize
variable (d : Audit.Finalize)

theorem finalize_safe (now : UInt64) : (finalizeHandler now).toUpdateN.Safe := by dsl_safe finalizeHandler now
theorem finalize_bounded (now : UInt64) : (finalizeHandler now).toUpdateN.Bounded := by
  dsl_bounded finalizeHandler now

theorem finalize_eq : handleFinalizeProposal =
    exactly 3 (Handler.entry finalizeHandler getClockSlot GErr.aliased) Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem finalize_member : ((5 : UInt8), exactly 3 (Handler.entry finalizeHandler getClockSlot GErr.aliased)
    Err.invalidArgument) ∈ rows := by
  rw [← finalize_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

/-- What the handler reads. -/
abbrev Read : Ballot :=
  ballotOf d.proposal.before d.realm.before d.mint.old (byteArrayReadU64 d.proposal.old.data 0)

theorem finalize_read (v : Ballot) : (finalizeHandler d.c.slot).read.eval d.inputs = .ok v ↔
    d.proposal.before.actionKind ≠ VETO ∧ d.proposal.before.realm = d.realm.key ∧
    d.realm.before.mint = d.mint.key ∧ d.proposal.before.passed = 0 ∧ Read d = v := by
  open_decide
  exact Iff.rfl

theorem finalize_compute (p : GovProposal) (r : GovRealm) (mint : ChainAcct) (first slot now : UInt64) :
    ((finalizeHandler now).compute (ballotOf p r mint first) slot).eval = .ok () ↔
      InTime p r slot ∧ coins p mint < 2 * p.yesVotes.toNat := by
  rw [← inTime_iff p r mint first slot]
  open_decide
  rw [strictMajority_iff_nat]
  exact Iff.rfl

theorem finalize_specs : (∀ p ∈ (finalizeHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.proposal.writable ∧ IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC) ∧
    IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC ∧ 82 ≤ d.mint.old.data.size := by
  have proposal := d.sat_record 0 (openProposalSpec : AccountSpec (Fin 3)) rfl rfl rfl rfl (by decide)
  have realm := d.sat_record 1 (realmSpec : AccountSpec (Fin 3)) rfl rfl rfl rfl (by decide)
  constructor
  · intro all
    have first := proposal.mp (all _ (List.Mem.head _))
    exact ⟨⟨first.1 rfl, first.2.2⟩, (realm.mp (all _ (List.Mem.tail _ (List.Mem.head _)))).2.2,
      (mint_iff d 2).mp (all _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩
  · rintro ⟨⟨writable, record⟩, record', size⟩
    exact List.forall_mem_cons.mpr ⟨proposal.mpr ⟨fun _ => writable, nofun, record⟩,
      List.forall_mem_cons.mpr ⟨realm.mpr ⟨nofun, nofun, record'⟩,
        List.forall_mem_cons.mpr ⟨(mint_iff d 2).mpr size, nofun⟩⟩⟩

theorem finalize_meets_iff : d.Meets (finalizeHandler d.c.slot) ↔ d.Allowed := by
  constructor
  · rintro ⟨count, distinct, sat, v, new, read, computed⟩
    obtain ⟨kind, sameRealm, mint, undecided, rfl⟩ := (finalize_read d v).mp read
    obtain ⟨time, majority⟩ := (finalize_compute _ _ _ _ _ _).mp computed
    obtain ⟨proposal, realm, size⟩ := (finalize_specs d).mp sat
    exact ⟨⟨count, distinct⟩, proposal, ⟨realm, sameRealm⟩, ⟨mint, size⟩, ⟨undecided, kind⟩, time, majority⟩
  · rintro ⟨⟨count, distinct⟩, proposal, ⟨realm, sameRealm⟩, ⟨mint, size⟩, ⟨undecided, kind⟩, time, majority⟩
    exact ⟨count, distinct, (finalize_specs d).mpr ⟨proposal, realm, size⟩, _, (),
      (finalize_read d _).mpr ⟨kind, sameRealm, mint, undecided, rfl⟩,
      (finalize_compute _ _ _ _ _ _).mpr ⟨time, majority⟩⟩

theorem finalize_whoCan : Finalize.WhoCan := by
  intro d
  constructor
  · intro ok
    exact (finalize_meets_iff d).mp
      (d.met finalizeHandler dispatch_eq finalize_member (finalize_safe _) (finalize_bounded _) ok)
  · intro allowed
    exact d.meets finalizeHandler dispatch_eq finalize_member (finalize_safe _) (finalize_bounded _)
      (fun _ _ _ => rfl) nofun d.opcode.1 ((finalize_meets_iff d).mpr allowed)

theorem finalize_wrote (ok : d.ok) : WroteBut d.c d.committed d.pid
    [(d.proposal.key, [(0, withPassed (byteArrayReadU64 d.proposal.old.data 0) 1)])] [] ∧ d.calls = [] := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Attempt.Routes.of_rows dispatch_eq finalize_member) ok)
  obtain ⟨_, _, same, stack, now, _, none, _, _, _, _, _, _, run, after, calls⟩ := ran
  obtain ⟨_, v, new, _, _, _, read, _, silent, wrote⟩ := Handler.ran_no_call finalizeHandler
    (finalize_safe _) (finalize_bounded _) (fun _ _ _ => rfl) d.fits same stack now none run
  obtain ⟨-, -, -, -, rfl⟩ := (finalize_read d v).mp read
  rw [← after] at wrote
  exact ⟨.of_agree wrote (fun _ _ => rfl) wrote.slot, calls.symm.trans silent⟩

theorem finalize_effect : Finalize.Effect := by
  intro d ok
  obtain ⟨writes, silent⟩ := finalize_wrote d ok
  have proposal := ((finalize_whoCan d).mp ok).proposal.2
  have new := d.newData ok writes (List.Mem.head _) nofun proposal.1 GovProposal.readBytes
  refine ⟨?_, d.onlyData ok writes (List.Mem.head _) nofun proposal.1 _,
    d.onlyChanges writes (fun p listed => ?_) nofun, silent⟩
  · exact (congrArg (fun a : ChainAcct => GovProposal.readBytes a.data) new).trans
      (decided d.proposal.old.data proposal.2.2.1 1)
  · cases List.mem_singleton.mp listed
    exact List.Mem.head _

end Finalize

/-! ### Op 9 -/

section Veto
variable (d : Audit.Veto)

theorem veto_safe (now : UInt64) : (vetoHandler now).toUpdateN.Safe := by dsl_safe vetoHandler now
theorem veto_bounded (now : UInt64) : (vetoHandler now).toUpdateN.Bounded := by dsl_bounded vetoHandler now

theorem veto_eq : handleVetoProposal =
    exactly 4 (Handler.entry vetoHandler getClockSlot GErr.aliased) Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem veto_member : ((9 : UInt8), exactly 4 (Handler.entry vetoHandler getClockSlot GErr.aliased)
    Err.invalidArgument) ∈ rows := by
  rw [← veto_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))

/-- What the handler reads. -/
abbrev VetoRead : Vetoed :=
  ⟨ballotOf d.veto.before d.realm.before d.mint.old (byteArrayReadU64 d.veto.old.data 0),
    byteArrayReadU64 d.proposal.old.data 0, d.proposal.before.proposalId, d.proposal.before.yesVotes,
    d.proposal.before.snapshotSupply⟩

theorem veto_read (v : Vetoed) : (vetoHandler d.c.slot).read.eval d.inputs = .ok v ↔
    d.veto.before.actionKind = VETO ∧ d.veto.before.realm = d.realm.key ∧ d.realm.before.mint = d.mint.key ∧
    d.veto.before.passed = 0 ∧ d.proposal.before.realm = d.realm.key ∧ d.veto.before.targetKey = d.proposal.key ∧
    d.veto.before.newValue = d.proposal.before.proposalId ∧ d.proposal.before.actionKind ≠ VETO ∧
    d.proposal.before.passed = 1 ∧ VetoRead d = v := by
  open_decide
  constructor
  · rintro ⟨kind, _, ⟨vetoRealm, mint, undecided, rfl⟩, rest⟩
    exact ⟨kind, vetoRealm, mint, undecided, rest⟩
  · rintro ⟨kind, vetoRealm, mint, undecided, rest⟩
    exact ⟨kind, _, ⟨vetoRealm, mint, undecided, rfl⟩, rest⟩

theorem veto_compute (now slot : UInt64) (p q : GovProposal) (r : GovRealm) (mint : ChainAcct)
    (first other number : UInt64) :
    ((vetoHandler now).compute ⟨ballotOf p r mint first, other, number, q.yesVotes, q.snapshotSupply⟩ slot).eval =
      .ok () ↔ InTime p r slot ∧ Veto.Enough q p mint := by
  rw [← inTime_iff p r mint first slot]
  open_decide
  have coinsIs : (LeanSVM.Verify.maxU64 p.snapshotSupply mint.splSupply).toNat = coins p mint :=
    LeanSVM.Verify.maxU64_toNat _ _
  have positive : 0 < q.snapshotSupply ↔ 0 < q.snapshotSupply.toNat := UInt64.lt_iff_toNat_lt
  constructor
  · rintro ⟨time, bar, divided, enough⟩
    obtain ⟨opened, is⟩ := barred.mp divided
    obtain ⟨some_, half, more⟩ := (veto_majority _ _ _ _).mp enough
    exact ⟨time, some_, half, positive.mpr opened, more.imp (fun m => coinsIs ▸ (barred_lt opened is).mp m) id⟩
  · rintro ⟨time, some_, half, opened, more⟩
    have opened' := positive.mp opened
    have below : q.yesVotes.toNat *
        min (LeanSVM.Verify.maxU64 p.snapshotSupply mint.splSupply).toNat q.snapshotSupply.toNat ≤
        q.snapshotSupply.toNat * q.yesVotes.toNat := by
      rw [Nat.mul_comm q.yesVotes.toNat]
      exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
    have fits := Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul below) q.yesVotes.toNat_lt
    have is := UInt64.toNat_ofNat_of_lt' fits
    exact ⟨time, _, barred.mpr ⟨opened', is⟩, (veto_majority _ _ _ _).mpr
      ⟨some_, half, more.imp (fun m => (barred_lt opened' is).mpr (coinsIs ▸ m)) id⟩⟩

theorem veto_specs : (∀ p ∈ (vetoHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.veto.writable ∧ IsRecord d.veto.old d.pid GovProposal.size GOV_PROP_MAGIC) ∧
    (d.proposal.writable ∧ IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC) ∧
    IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC ∧ 82 ≤ d.mint.old.data.size := by
  have veto := d.sat_record 0 (openProposalSpec : AccountSpec (Fin 4)) rfl rfl rfl rfl (by decide)
  have proposal := d.sat_record 1 (openProposalSpec : AccountSpec (Fin 4)) rfl rfl rfl rfl (by decide)
  have realm := d.sat_record 2 (realmSpec : AccountSpec (Fin 4)) rfl rfl rfl rfl (by decide)
  constructor
  · intro all
    have first := veto.mp (all _ (List.Mem.head _))
    have second := proposal.mp (all _ (List.Mem.tail _ (List.Mem.head _)))
    exact ⟨⟨first.1 rfl, first.2.2⟩, ⟨second.1 rfl, second.2.2⟩,
      (realm.mp (all _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))).2.2,
      (mint_iff d 3).mp (all _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
  · rintro ⟨⟨writable, record⟩, ⟨writable', record'⟩, record'', size⟩
    exact List.forall_mem_cons.mpr ⟨veto.mpr ⟨fun _ => writable, nofun, record⟩,
      List.forall_mem_cons.mpr ⟨proposal.mpr ⟨fun _ => writable', nofun, record'⟩,
        List.forall_mem_cons.mpr ⟨realm.mpr ⟨nofun, nofun, record''⟩,
          List.forall_mem_cons.mpr ⟨(mint_iff d 3).mpr size, nofun⟩⟩⟩⟩

theorem veto_meets_iff : d.Meets (vetoHandler d.c.slot) ↔ d.Allowed := by
  constructor
  · rintro ⟨count, distinct, sat, v, new, read, computed⟩
    obtain ⟨kind, vetoRealm, mint, undecided, sameRealm, target, number, other, passed, rfl⟩ := (veto_read d v).mp read
    obtain ⟨time, majority⟩ := (veto_compute _ _ _ _ _ _ _ _ _).mp computed
    obtain ⟨veto, proposal, realm, size⟩ := (veto_specs d).mp sat
    exact ⟨⟨count, distinct⟩, veto, proposal, ⟨realm, vetoRealm, sameRealm⟩, ⟨mint, size⟩, ⟨target, number⟩,
      ⟨undecided, kind⟩, ⟨passed, other⟩, time, majority⟩
  · rintro ⟨⟨count, distinct⟩, veto, proposal, ⟨realm, vetoRealm, sameRealm⟩, ⟨mint, size⟩, ⟨target, number⟩,
      ⟨undecided, kind⟩, ⟨passed, other⟩, time, majority⟩
    exact ⟨count, distinct, (veto_specs d).mpr ⟨veto, proposal, realm, size⟩, _, (),
      (veto_read d _).mpr ⟨kind, vetoRealm, mint, undecided, sameRealm, target, number, other, passed, rfl⟩,
      (veto_compute _ _ _ _ _ _ _ _ _).mpr ⟨time, majority⟩⟩

theorem veto_whoCan : Veto.WhoCan := by
  intro d
  constructor
  · intro ok
    exact (veto_meets_iff d).mp (d.met vetoHandler dispatch_eq veto_member (veto_safe _) (veto_bounded _) ok)
  · intro allowed
    exact d.meets vetoHandler dispatch_eq veto_member (veto_safe _) (veto_bounded _) (fun _ _ _ => rfl)
      (fun p listed => List.mem_singleton.mp listed ▸ by decide) d.opcode.1 ((veto_meets_iff d).mpr allowed)

theorem veto_wrote (ok : d.ok) : WroteBut d.c d.committed d.pid
    [(d.veto.key, [(0, withPassed (byteArrayReadU64 d.veto.old.data 0) 1)]),
      (d.proposal.key, [(0, withPassed (byteArrayReadU64 d.proposal.old.data 0) 2)])] [] ∧ d.calls = [] := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Attempt.Routes.of_rows dispatch_eq veto_member) ok)
  obtain ⟨_, _, same, stack, now, _, none, _, _, _, _, _, _, run, after, calls⟩ := ran
  obtain ⟨_, v, new, _, _, _, read, _, silent, wrote⟩ := Handler.ran_no_call vetoHandler
    (veto_safe _) (veto_bounded _) (fun _ _ _ => rfl) d.fits same stack now none run
  obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := (veto_read d v).mp read
  rw [← after] at wrote
  exact ⟨.of_agree wrote (fun _ _ => rfl) wrote.slot, calls.symm.trans silent⟩

theorem veto_largerShare : Veto.LargerShareIsEnough := by
  intro p v mint some_ half share
  refine ⟨some_, half, ?_, Or.inl (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.min_le_left _ _)) share)⟩
  refine UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun none => ?_)
  have zero : p.snapshotSupply.toNat = 0 := none
  rw [zero, Nat.mul_zero] at share
  exact absurd share (Nat.not_lt_zero _)

theorem veto_effect : Veto.Effect := by
  intro d ok
  obtain ⟨writes, silent⟩ := veto_wrote d ok
  have allowed := (veto_whoCan d).mp ok
  have veto := allowed.veto.2
  have proposal := allowed.proposal.2
  have first := d.newData ok writes (List.Mem.head _) nofun veto.1 GovProposal.readBytes
  have second := d.newData ok writes (List.Mem.tail _ (List.Mem.head _)) nofun proposal.1 GovProposal.readBytes
  refine ⟨?_, ?_, d.onlyData ok writes (List.Mem.head _) nofun veto.1 _,
    d.onlyData ok writes (List.Mem.tail _ (List.Mem.head _)) nofun proposal.1 _,
    d.onlyChanges writes (fun p listed => ?_) nofun, silent⟩
  · exact (congrArg (fun a : ChainAcct => GovProposal.readBytes a.data) first).trans
      (decided d.veto.old.data veto.2.2.1 1)
  · exact (congrArg (fun a : ChainAcct => GovProposal.readBytes a.data) second).trans
      (decided d.proposal.old.data proposal.2.2.1 2)
  · rcases List.mem_cons.mp listed with rfl | listed
    · exact List.Mem.head _
    · cases List.mem_singleton.mp listed
      exact List.Mem.tail _ (List.Mem.head _)

end Veto

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.Decide."

end Percolator.Governance.Proofs.Decide
