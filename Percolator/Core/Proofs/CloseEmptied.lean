import Percolator.Core.Audit.CloseThin
import Percolator.Core.Proofs.ExactSteps
import Percolator.Core.Proofs.OwnerSane

/-! # Proofs of `CloseEmptiedText`: Op 27 -/
set_option autoImplicit false

namespace Percolator.Core.Audit.CloseEmptiedText
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Impl Percolator.Core.Impl.ClosePortfolio
open Percolator.Core.Audit.OwnerOps (places_iff)
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Exact

/-- lean-svm's `query_ok` with `exists_unused` in place of `exists_const`. -/
local macro "reads_ok" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Query.query_bind, Query.query_pure, Query.check_ok, Query.ixLen, Query.lamports, Query.same,
    Query.byte, Query.tag, Query.word, Query.argByteAt, Query.argAt, Query.key_program, Query.key_account,
    Query.key_owner, Query.key_field, Except.ok.injEq, exists_eq_left, exists_eq_left', exists_and_left,
    Percolator.Core.exists_unused, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
    $defs,*])

theorem entry_eq : closeEmptiedEntry =
    exactly CloseEmptied.count (Handler.entry closeEmptied LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes : Attempt.Routes Percolator.Core.program IxOp.closeEmptied
    (exactly CloseEmptied.count (Handler.entry closeEmptied LeanSVM.getClockSlot 1) Err.invalidArgument) :=
  entry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem safe (now : UInt64) : (closeEmptiedBase now).toUpdateN.Safe := by
  refine (closeEmptiedBase now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  cases hf

theorem bounded (now : UInt64) : (closeEmptiedBase now).toUpdateN.Bounded := by
  refine (closeEmptiedBase now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [closeEmptiedBase, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 904 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct CloseEmptied.pfl).data.size = 904 :=
      (sat _ (List.Mem.head _)).exactSize 904 rfl
    simp only [closeEmptiedBase, noPlaceTaken]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct CloseEmptied.pfl).data.size).toNat
      rw [held]
      decide

theorem meets_iff (d : Call) : d.Meets (closeEmptiedBase d.c.slot) ↔
    d.metas.length = 2 ∧ d.Distinct ∧ (d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid ∧ d.taker.writable) ∧
    UInt64.ofNat d.ix.size = 1 ∧ d.pfl.before.bankrupt = 1 ∧
    (d.pfl.before.capital = 0 ∧ d.pfl.before.totalLockedMm = 0 ∧ d.pfl.before.totalMm = 0 ∧
      d.pfl.before.totalIm = 0) ∧ (∀ j < MAX_LEGS.toNat, (positionIn d.pfl.old.data j).active = 0) := by
  have specs : (∀ p ∈ (closeEmptiedBase d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid ∧ d.taker.writable := by
    spec_facts [closeEmptiedBase, Rec.Portfolio.accountOf]
    exact and_assoc
  have reads : (closeEmptiedBase d.c.slot).read.eval d.inputs = .ok () ↔
      UInt64.ofNat d.ix.size = 1 ∧ d.pfl.before.bankrupt = 1 ∧
      (d.pfl.before.capital = 0 ∧ d.pfl.before.totalLockedMm = 0 ∧ d.pfl.before.totalMm = 0 ∧
        d.pfl.before.totalIm = 0) ∧ (∀ j < MAX_LEGS.toNat, (positionIn d.pfl.old.data j).active = 0) := by
    rw [places_iff]
    simp only [closeEmptiedBase, noPlaceTaken]
    reads_ok [Rec.Portfolio.eval_q.bankrupt, Rec.Portfolio.eval_q.capital, Rec.Portfolio.eval_q.totalLockedMm,
      Rec.Portfolio.eval_q.totalMm, Rec.Portfolio.eval_q.totalIm, Rec.Leg.eval_qAt.active]
    simp only [and_assoc]
    exact Iff.rfl
  constructor
  · rintro ⟨count, distinct, sat, v, _, read, done⟩
    exact ⟨count, distinct, specs.mp sat, reads.mp read⟩
  · rintro ⟨count, distinct, sat, rest⟩
    exact ⟨count, distinct, specs.mpr sat, (), (), reads.mpr rest, rfl⟩

theorem met (d : Call) (ok : d.ok) : d.Meets (closeEmptiedBase d.c.slot) ∧
    (d.c.acctOrEmpty (d.key CloseEmptied.taker)).lamports.toNat +
      (d.c.acctOrEmpty (d.key CloseEmptied.pfl)).lamports.toNat < 2 ^ 64 :=
  d.met_closes_routed closeEmptiedBase 0 CloseEmptied.taker routes (safe _) (bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (by change (0 : Fin 2) ≠ 1; decide) (fun _ _ _ => rfl)
    (fun _ => ⟨_, List.Mem.head _, rfl, rfl⟩) ok

theorem onlyIf : OnlyIf := by
  intro d ok
  obtain ⟨meets, room⟩ := met d ok
  obtain ⟨count, distinct, ⟨wp, record, wt⟩, len, marked, ⟨cap, locked, mm, im⟩, places⟩ := (meets_iff d).mp meets
  exact ⟨count, distinct, (d.ix_size_iff 1 (by decide)).mp len, wp, wt, record, marked, cap, locked, mm, im,
    places, room⟩

theorem works : Works := by
  intro d ⟨count, distinct, one, wp, wt, record, marked, cap, locked, mm, im, places, room⟩
  exact d.meets_closes_routed closeEmptiedBase 0 CloseEmptied.taker routes (safe _) (bounded _)
    ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    (by change (0 : Fin 2) ≠ 1; decide) (fun _ _ _ => rfl) (fun _ => ⟨_, List.Mem.head _, rfl, rfl⟩)
    (fun p listed => by
      simp only [closeEmptiedBase, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl <;> decide) (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide)
    ((meets_iff d).mpr ⟨count, distinct, ⟨wp, record, wt⟩, (d.ix_size_iff 1 (by decide)).mpr one, marked,
      ⟨cap, locked, mm, im⟩, places⟩) room

/-- What a successful call left. -/
theorem closed (d : Call) (ok : d.ok) :
    d.pfl.Closed ∧ d.after.acctOrEmpty d.taker.key =
      { d.c.acctOrEmpty d.taker.key with lamports := (d.after.acctOrEmpty d.taker.key).lamports } ∧
    (d.after.acctOrEmpty d.taker.key).lamports.toNat =
      (d.c.acctOrEmpty d.taker.key).lamports.toNat + (d.c.acctOrEmpty d.pfl.key).lamports.toNat ∧
    d.OnlyChanges [d.pfl.key, d.taker.key] := by
  obtain ⟨_, _, ⟨_, record, _⟩, _⟩ := (meets_iff d).mp (met d ok).1
  have ran := d.ran_routed routes ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨shut, paid, sum, only, _⟩ := Handler.closes_effect closeEmptiedBase 0 CloseEmptied.taker
    d (safe d.c.slot) (bounded d.c.slot) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (by change (0 : Fin 2) ≠ 1; decide)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => record.1) ok ran (show 2 < 2 ^ 64 by decide)
  exact ⟨shut _, paid, sum, only⟩

theorem effect : Effect := by
  intro d ok
  obtain ⟨shut, paid, sum, only⟩ := closed d ok
  exact ⟨shut, sum, paid, only⟩

/-! What the rows of the tables over all instructions use. -/

/-- The portfolio held no position. -/
theorem positions_before (d : Call) (ok : d.ok) : positions d.c d.pfl.key = [] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, free, -⟩ := onlyIf d ok
  unfold positions
  refine List.filter_eq_nil_iff.mpr fun l has => ?_
  obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
  have zero : (positionIn (d.c.acctOrEmpty d.pfl.key).data j).active = 0 := free j (List.mem_range.mp within)
  simpa using zero

/-- The closed account holds none. -/
theorem positions_empty {c : Chain} {p : Pubkey} (gone : (c.acctOrEmpty p).data.size = 0) : positions c p = [] := by
  unfold positions
  rw [ByteArray.size_eq_zero_iff.mp gone]
  decide

theorem staysSane (d : Call) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex) : Sane d.after d.pid dex := by
  have record : PortfolioAt d.pfl.old d.pid := (onlyIf d ok).2.2.2.2.2.1
  obtain ⟨shut, paid, more, only⟩ := closed d ok
  have rest := Proofs.OwnerSane.beside_close d ok only paid more
  refine Proofs.OwnerSane.sane_without (later := Percolator.DexSol.later d ok) sane
      (OwnerOps.gone d ok d.pfl.key shut.2.1 shut.2.2).1
      (fun k ne => ⟨(rest k ne).1, (rest k ne).2.1⟩)
    (fun k ne => (rest k ne).2.2) fun p hp x hx e => ?_
  have market := ((sane.2.1 p hp).2.2.2 x hx).1
  rw [e] at market
  have size : (d.c.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat := record.2.2.1
  exact absurd (size.symm.trans market.2.1) (by decide)

theorem keepsExact (d : Call) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  obtain ⟨shut, paid, -, only⟩ := closed d ok
  refine Proofs.Exact.of_accounts was sane [d.pfl.key, d.taker.key]
    (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  rcases List.mem_cons.mp m with rfl | m
  · have size := (OwnerOps.gone d ok _ shut.2.1 shut.2.2).1
    exact .gone (fun _ => positions_before d ok) (fun h => absurd (size.symm.trans h) (by decide))
      (fun h => absurd (size.symm.trans h) (by decide))
  obtain rfl := List.mem_singleton.mp m
  exact .lamports was paid

theorem money (d : Call) (ok : d.ok) (dex vault : Pubkey) (apart : vault ≠ d.pfl.key) :
    Proofs.MoneyBooked d.pid dex vault [d.pfl.key] d.c d.after := by
  obtain ⟨shut, paid, -, only⟩ := closed d ok
  obtain ⟨-, -, -, -, -, record, -, capital, locked, -⟩ := onlyIf d ok
  have size : (d.c.acctOrEmpty d.pfl.key).data.size = 904 := record.2.2.1
  refine OwnerOps.balanced_close d ok only paid shut.2.1 shut.2.2 (fun dex => ?_) dex vault apart
  have m : ¬ MarketOf d.c d.pid dex d.pfl.key := fun h => by
    have := h.2.1
    rw [size] at this
    exact absurd this (by decide)
  unfold owedBy
  rw [ite_eq_right m]
  split
  · change (d.pfl.before.capital.toNat + d.pfl.before.totalLockedMm.toNat) = 0
    rw [capital, locked]
    rfl
  · rfl

end Percolator.Core.Audit.CloseEmptiedText

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Audit.CloseEmptiedText."
