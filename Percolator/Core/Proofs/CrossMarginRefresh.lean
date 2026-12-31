import Percolator.Core.Proofs.ExitRelease
import Percolator.Core.Proofs.LentSteps

/-!
# Cross margin in full (1): one refresh of a portfolio that pays its own losses
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exit (Unsigned)
open Percolator.Core.Audit.PortfolioText (Call)

theorem sum_filter_le {α : Type} (f : α → Nat) (p : α → Bool) (ls : List α) :
    ((ls.filter p).map f).sum ≤ (ls.map f).sum := by
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.filter_nil, List.map_nil, List.sum_nil, Std.le_refl]
  · simp_all only [List.map_cons, List.sum_cons]
    (grind [])

private theorem sum_filter_add_le {α : Type} (f : α → Nat) (p : α → Bool) :
    ∀ (ls : List α) {x : α}, x ∈ ls → p x = false → f x + ((ls.filter p).map f).sum ≤ (ls.map f).sum := by
  intro ls
  intro x
  intro _
  intro _
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.not_mem_nil]
  · simp_all only [List.mem_cons, List.map_cons, List.sum_cons]
    (grind [sum_filter_le])

theorem debt_older_le {op : UInt8} (r : Call op) {l : Rec.Leg} (hl : l ∈ r.mine) :
    r.debt l + ((r.older l).map r.debt).sum ≤ (r.mine.map r.debt).sum := by
  have p_false : decide (l.marketId < l.marketId) = false := by
    simp_all only [UInt64.lt_irrefl, decide_false]
  have h_use :=
    sum_filter_add_le r.debt (fun x => decide (x.marketId < l.marketId)) r.mine hl p_false
  simp_all only [UInt64.lt_irrefl, decide_false, Call.older]

/-- Warm-up 1, one call: who can pay all losses from free money has no broke position, so a refresh is not refused. -/
theorem nobody_broke (r : Call IxOp.refreshLeg) (_happens : Sane r.c r.pid r.dex.key)
    (_is : PortfolioOf r.c r.pid r.dex.key r.portfolio.key)
    (covered : ((r.mine.map r.debt).sum) ≤ r.h.capital.toNat) : ∀ l ∈ r.mine, ¬ r.Broke l := by
  intro l
  intro _
  have hfree : r.h.capital.toNat ≤ r.free := by
    simp_all only [Call.free, Call.sum, Nat.le_add_right]
  have hbound : ∀ l ∈ r.mine, r.debt l + ((r.older l).map r.debt).sum ≤ (r.mine.map r.debt).sum :=
    by
    intro l
    intro _
    rename_i l_1 a a_1
    have fwd : r.debt l_1 + (List.map r.debt (r.older l_1)).sum ≤ (List.map r.debt r.mine).sum :=
      debt_older_le r a
    have fwd_1 : r.debt l + (List.map r.debt (r.older l)).sum ≤ (List.map r.debt r.mine).sum :=
      debt_older_le r a_1
    simp_all only
  rename_i a
  have fwd : r.debt l + (List.map r.debt (r.older l)).sum ≤ (List.map r.debt r.mine).sum :=
    hbound l a
  apply Not.intro
  intro a_1
  (grind [Call.Broke, Call.missing, Call.sum])

theorem path_snoc {R : Chain → TxEntry → Chain → Prop} {c₀ a b : Chain} {es : List TxEntry} {e : TxEntry}
    (h : HistoryPath R c₀ es a) (step : R a e b) : ∃ es', HistoryPath R c₀ es' b := by
  have h_use := Never.path_append h (HistoryPath.entry step (HistoryPath.nil b))
  (grind [])

theorem path_reap {R : Chain → TxEntry → Chain → Prop} {c₀ a : Chain} {es : List TxEntry}
    (h : HistoryPath R c₀ es a) : ∃ es', HistoryPath R c₀ es' (reapZeroLamportAccounts a) := by
  have h_use := Never.path_append h (HistoryPath.reap (HistoryPath.nil (reapZeroLamportAccounts a)))
  simp_all only [List.append_nil]
  (grind [])

theorem path_time {R : Chain → TxEntry → Chain → Prop} {c₀ a b : Chain} {es : List TxEntry}
    (h : HistoryPath R c₀ es a) (slot : a.slot.toNat ≤ b.slot.toNat) (accts : b.accts = a.accts) :
    ∃ es', HistoryPath R c₀ es' b := by
  have h_use := Never.path_append h (HistoryPath.time slot accts (HistoryPath.nil b))
  simp_all only [List.append_nil]
  (grind [])

theorem opcodes_eq : Percolator.Core.Audit.Program.opcodes = Percolator.Core.rows.map Prod.fst := by
  simp_all only [Program.opcodes]
  rfl

theorem entry_ours_listed {dep : Deployment} {a b : Chain} {metas sg data calls}
    (entry : dep.entrypoint = Percolator.Core.program)
    (step : EntryStep dep a (.ours metas sg data calls) b) :
    byteArrayRead data 0 ∈ Percolator.Core.rows.map Prod.fst := by
  have r :
    AgaveTxBounds a metas sg data ∧ Ran Percolator.Core.program a metas sg data dep.progId b :=
    by
    have h_use := EntryStep.ran step
    simp_all only [and_self]
  have h : byteArrayRead data 0 ∈ Percolator.Core.Audit.Program.opcodes :=
    by
    have h_use := (Percolator.Core.onlyListed a b metas sg data dep.progId r.1 r.2).2
    simp_all only [opcodes_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
  simp_all only [opcodes_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right]

theorem reached_prog_ne_zero {dep : Deployment} {c : Chain}
    (r : Reached Percolator.Core.program dep c) : dep.progId ≠ Pubkey.zero := by
  simp_all only [Reached, systemProgId, ne_eq, exists_and_left, not_false_eq_true]

theorem reached_nil {dep : Deployment} {c₀ : Chain}
    (e : dep.entrypoint = Percolator.Core.program) (ne : dep.progId ≠ systemProgId)
    (fresh : StartsNew dep.progId c₀) : Reached Percolator.Core.program dep c₀ :=
  ⟨e, ne, c₀, [], fresh, .nil _⟩

theorem owes_fresh (pid dex k : Pubkey) {c₀ : Chain}
    (fresh : ∀ a, (c₀.acctOrEmpty a).owner ≠ pid) : Lent.Owes c₀ pid dex k := by
  intro _
  intro _
  have fwd : (c₀.acctOrEmpty pid).owner ≠ pid := fresh pid
  have fwd_1 : (c₀.acctOrEmpty k).owner ≠ pid := fresh k
  have fwd_2 : (c₀.acctOrEmpty dex).owner ≠ pid := fresh dex
  simp_all only [ne_eq, MarketOf, false_and]

theorem due_settled_zero (c : Chain) (k p : Pubkey)
    (settled : ∀ l ∈ sided c p, l.market = k → l.entryK = index (marketAt c k) l.side) :
    Lent.due c p k = 0 := by
  simp_all only [Lent.due, Lent.held, List.mem_filter, decide_eq_true_eq, Lent.open_, Int.sub_self,
    Int.mul_zero, implies_true, Lent.sum_zero]

theorem reached_of_path {dep : Deployment} {c₀ b : Chain} {es : List TxEntry}
    (e : dep.entrypoint = Percolator.Core.program) (ne : dep.progId ≠ systemProgId)
    (fresh : StartsNew dep.progId c₀)
    (h : HistoryPath (EntryStep dep) c₀ es b) : Reached Percolator.Core.program dep b :=
  ⟨e, ne, c₀, es, fresh, h⟩

theorem reached_step_entry {dep : Deployment} {a b : Chain} {e : TxEntry}
    (ra : Reached Percolator.Core.program dep a) (step : EntryStep dep a e b) :
    Reached Percolator.Core.program dep b := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := ra
  exact ⟨entry, ne, c₀, _, fresh, Percolator.Core.Proofs.Never.path_append path (.entry step (.nil _))⟩

theorem reached_step_reap {dep : Deployment} {a : Chain}
    (ra : Reached Percolator.Core.program dep a) :
    Reached Percolator.Core.program dep (reapZeroLamportAccounts a) := by
  simp_all only [Reached, ne_eq, exists_and_left, not_false_eq_true, true_and]
  obtain ⟨left, right⟩ := ra
  obtain ⟨left_1, right⟩ := right
  obtain ⟨w, h⟩ := right
  obtain ⟨left_2, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  (grind [Reached, path_reap])

theorem reached_step_time {dep : Deployment} {a b : Chain}
    (ra : Reached Percolator.Core.program dep a) (slot : a.slot.toNat ≤ b.slot.toNat) (accts : b.accts = a.accts) :
    Reached Percolator.Core.program dep b := by
  simp_all only [Reached, ne_eq, exists_and_left, not_false_eq_true, true_and]
  obtain ⟨left, right⟩ := ra
  obtain ⟨left_1, right⟩ := right
  obtain ⟨w, h⟩ := right
  obtain ⟨left_2, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  (grind [Reached, path_time])

theorem owes_step_ours {dep : Deployment} {dex k : Pubkey} {a b : Chain} {metas sg data calls}
    (ra : Reached Percolator.Core.program dep a) (rb : Reached Percolator.Core.program dep b)
    (fits : LossesFit a dep.progId dex k) (step : EntryStep dep a (.ours metas sg data calls) b)
    (owes : Lent.Owes a dep.progId dex k) : Lent.Owes b dep.progId dex k := by
  have listed : byteArrayRead data 0 ∈ Percolator.Core.rows.map Prod.fst :=
    by
    have h_use := entry_ours_listed ra.1 step
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
  have h_use :=
    Lent.lentOpSteps _ listed dep dex k a b metas sg data calls ra.1
      (Never.reached_sane Never.opsStep ra).2 (Never.reached_sane Never.opsStep rb).2
      (Exact.reached_exact_of Never.opsStep ra dex) fits rfl step owes
  simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]

theorem owes_step_other {dep : Deployment} {dex k : Pubkey} {a b : Chain} {p : Pubkey}
    (ra : Reached Percolator.Core.program dep a) (step : EntryStep dep a (.other p) b)
    (owes : Lent.Owes a dep.progId dex k) : Lent.Owes b dep.progId dex k := by
  have fwd : dep.progId ≠ Pubkey.zero := reached_prog_ne_zero ra
  have fwd_1 : Never.OpsStep := Never.opsStep
  have fwd_2 : Never.Quiet dep.progId a b := Never.quiet_other fwd step
  have fwd_3 : Never.Numbered a dep.progId ∧ ∀ (dex : Pubkey), Sane a dep.progId dex :=
    Never.reached_sane fwd_1 ra
  simp_all only [ne_eq]
  obtain ⟨left, right⟩ := fwd_3
  (grind [Lent.owes_quiet, Never.quiet_other, reached_prog_ne_zero, Never.reached_sane,
      Never.opsStep])

theorem owes_step_entry {dep : Deployment} {dex k : Pubkey} {a b : Chain} {e : TxEntry}
    (ra : Reached Percolator.Core.program dep a) (rb : Reached Percolator.Core.program dep b)
    (fits : LossesFit a dep.progId dex k) (step : EntryStep dep a e b)
    (owes : Lent.Owes a dep.progId dex k) : Lent.Owes b dep.progId dex k := by
  set_option tactic.hygienic false in cases h_case_14 : e
  · subst h_case_14
    (grind [owes_step_ours, owes_step_other])
  · subst h_case_14
    (grind [owes_step_ours, owes_step_other])

theorem reached_owes (dep : Deployment) (dex k : Pubkey) :
    ∀ a es b (_path : HistoryPath (fun a e b => LossesFit a dep.progId dex k ∧ EntryStep dep a e b) a es b),
      Reached Percolator.Core.program dep a → Lent.Owes a dep.progId dex k →
      Reached Percolator.Core.program dep b ∧ Lent.Owes b dep.progId dex k := by
  intro a
  intro es
  intro b
  intro path
  intro _
  intro _
  set_option tactic.hygienic false in induction path
  · rename_i a_1 a_2
    have fwd : dep.progId ≠ Pubkey.zero := reached_prog_ne_zero a_1
    have fwd_1 : Never.OpsStep := Never.opsStep
    have fwd_2 : Never.Quiet dep.progId a (reapZeroLamportAccounts a) := Never.quiet_reap fwd
    have fwd_3 : Never.Quiet dep.progId b (reapZeroLamportAccounts b) := Never.quiet_reap fwd
    have fwd_4 : Never.Quiet dep.progId c (reapZeroLamportAccounts c) := Never.quiet_reap fwd
    have fwd_5 : Never.Numbered c dep.progId ∧ ∀ (dex : Pubkey), Sane c dep.progId dex :=
      Never.reached_sane fwd_1 a_1
    simp_all only [ne_eq, and_self]
  · rename_i a_1 a_2
    have fwd : dep.progId ≠ Pubkey.zero := reached_prog_ne_zero a_1
    have fwd_1 : Never.OpsStep := Never.opsStep
    have fwd_2 : Never.Quiet dep.progId c' (reapZeroLamportAccounts c') := Never.quiet_reap fwd
    have fwd_3 : Never.Quiet dep.progId a (reapZeroLamportAccounts a) := Never.quiet_reap fwd
    have fwd_4 : Never.Quiet dep.progId b (reapZeroLamportAccounts b) := Never.quiet_reap fwd
    have fwd_5 : Never.Quiet dep.progId c'' (reapZeroLamportAccounts c'') := Never.quiet_reap fwd
    have fwd_6 : Never.Quiet dep.progId c (reapZeroLamportAccounts c) := Never.quiet_reap fwd
    have fwd_7 : Never.Numbered c dep.progId ∧ ∀ (dex : Pubkey), Sane c dep.progId dex :=
      Never.reached_sane fwd_1 a_1
    simp_all only [ne_eq]
    obtain ⟨left, right⟩ := step
    obtain ⟨left_1, right_1⟩ := fwd_7
    (grind [reached_prog_ne_zero, reached_step_entry, reached_step_reap, reached_step_time,
        owes_step_entry, Lent.owes_quiet, Never.quiet_reap, Never.quiet_time, Never.reached_sane,
        Never.opsStep])
  · rename_i a_1 a_2
    have fwd : dep.progId ≠ Pubkey.zero := reached_prog_ne_zero a_1
    have fwd_1 : Never.OpsStep := Never.opsStep
    have fwd_2 : Never.Quiet dep.progId a (reapZeroLamportAccounts a) := Never.quiet_reap fwd
    have fwd_3 : Never.Quiet dep.progId b (reapZeroLamportAccounts b) := Never.quiet_reap fwd
    have fwd_4 : Never.Quiet dep.progId c (reapZeroLamportAccounts c) := Never.quiet_reap fwd
    have fwd_5 : Never.Quiet dep.progId c'' (reapZeroLamportAccounts c'') := Never.quiet_reap fwd
    have fwd_6 : Never.Numbered c dep.progId ∧ ∀ (dex : Pubkey), Sane c dep.progId dex :=
      Never.reached_sane fwd_1 a_1
    simp_all only [ne_eq]
    obtain ⟨left, right⟩ := fwd_6
    (grind [reached_prog_ne_zero, reached_step_entry, reached_step_reap, reached_step_time,
        owes_step_entry, Lent.owes_quiet, Never.quiet_reap, Never.quiet_time, Never.reached_sane,
        Never.opsStep])
  · rename_i a_1 a_2; have fwd : dep.progId ≠ Pubkey.zero := reached_prog_ne_zero a_1;
    have fwd_1 : Never.OpsStep := Never.opsStep;
    have fwd_2 : Never.Quiet dep.progId c' (reapZeroLamportAccounts c') := Never.quiet_reap fwd;
    have fwd_3 : Never.Quiet dep.progId a (reapZeroLamportAccounts a) := Never.quiet_reap fwd;
    have fwd_4 : Never.Quiet dep.progId c'' (reapZeroLamportAccounts c'') := Never.quiet_reap fwd;
    have fwd_5 : Never.Quiet dep.progId b (reapZeroLamportAccounts b) := Never.quiet_reap fwd;
    have fwd_6 : Never.Quiet dep.progId c (reapZeroLamportAccounts c) := Never.quiet_reap fwd;
    have fwd_7 : Never.Quiet dex c c' := Never.quiet_time accts;
    have fwd_8 : Never.Quiet k c c' := Never.quiet_time accts;
    have fwd_9 : Never.Numbered c dep.progId ∧ ∀ (dex : Pubkey), Sane c dep.progId dex :=
      Never.reached_sane fwd_1 a_1;
    simp_all only [ne_eq]; obtain ⟨left, right⟩ := fwd_9; apply rest_ih;
    ·
      (grind [reached_prog_ne_zero, reached_step_entry, reached_step_reap, reached_step_time,
          owes_step_entry, Lent.owes_quiet, Never.quiet_reap, Never.quiet_time, Never.reached_sane,
          Never.opsStep]);
    · apply Percolator.Core.Proofs.Lent.owes_quiet;
      (rotate_left 2;
        (focus { exact a_2
          });
        rotate_right 2);
      ·
        (grind [reached_prog_ne_zero, reached_step_entry, reached_step_reap, reached_step_time,
            owes_step_entry, Lent.owes_quiet, Never.quiet_reap, Never.quiet_time,
            Never.reached_sane, Never.opsStep]);
      · simp_all only

theorem reachedWithLosses_owes {dep : Deployment} {dex k : Pubkey} {c : Chain}
    (reached : ReachedWithLossesInFull dep dex k c) :
    Reached Percolator.Core.program dep c ∧ Lent.Owes c dep.progId dex k := by
  simp_all only [ReachedWithLossesInFull, ne_eq, exists_and_left]
  obtain ⟨left, right⟩ := reached
  obtain ⟨left_1, right⟩ := right
  obtain ⟨w, h⟩ := right
  obtain ⟨left_2, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  have fwd : Lent.Owes w dep.progId k dex := owes_fresh dep.progId k dex left_2.unowned
  have fwd_1 : Lent.Owes w dep.progId dex dex := owes_fresh dep.progId dex dex left_2.unowned
  have fwd_2 : Lent.Owes w dep.progId k k := owes_fresh dep.progId k k left_2.unowned
  have fwd_3 : Lent.Owes w dep.progId dex k := owes_fresh dep.progId dex k left_2.unowned
  have fwd_4 : Reached program dep w := reached_nil left left_1 left_2
  (grind [ReachedWithLossesInFull, reached_nil, owes_fresh, reached_owes])

theorem dues_settled_zero (c : Chain) (pid dex k : Pubkey) (ps : List Pubkey)
    (are : ∀ p ∈ ps, PortfolioOf c pid dex p)
    (settled : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ sided c p, l.market = k →
      l.entryK = index (marketAt c k) l.side) : Lent.dues c ps k = 0 := by
  simp_all only [Lent.dues]
  (grind [Lent.dues, Lent.sum_zero, due_settled_zero])

theorem balanced_settled_can_pay {c : Chain} {pid dex k : Pubkey}
    (bal : Lent.Balanced c pid dex k) (active : (marketAt c k).status = STATUS_ACTIVE)
    (settled : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ sided c p, l.market = k →
      l.entryK = index (marketAt c k) l.side) : CanPay (marketAt c k) := by
  have z : ∀ ps : List Pubkey, (∀ p ∈ ps, PortfolioOf c pid dex p) → Lent.dues c ps k = 0 :=
    by
    intro ps
    intro _
    rename_i a
    have fwd : Lent.dues c ps k = 0 := dues_settled_zero c pid dex k ps a settled
    simp_all only [Lent.Balanced, ne_eq, Lent.room, POS_SCALE, UInt64.reduceToNat, K_SCALE,
      Nat.reduceMul, Int.cast_ofNat_Int]
  simp_all only [Lent.Balanced, ne_eq, Lent.room, POS_SCALE, UInt64.reduceToNat, K_SCALE,
    Nat.reduceMul, Int.cast_ofNat_Int, Positions.CanPay, funds, true_and, ge_iff_le]
  obtain ⟨w, h⟩ := bal
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  have fwd : Lent.dues c w k = 0 := z w left_1
  simp_all only [implies_true]
  (omega)

/-- Warm-up 2, one state: once every position of an active market is settled, the market can pay every gain it owes. -/
theorem settled_market_can_pay (dep : Deployment) (dex k : Pubkey) (c : Chain)
    (reached : ReachedWithLossesInFull dep dex k c) (market : MarketOf c dep.progId dex k)
    (active : (marketAt c k).status = STATUS_ACTIVE)
    (settled : ∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ sided c p, l.market = k →
      l.entryK = index (marketAt c k) l.side) : CanPay (marketAt c k) := by
  have fwd : Reached program dep c ∧ Lent.Owes c dep.progId dex k := reachedWithLosses_owes reached
  obtain ⟨left, right⟩ := fwd
  apply Percolator.Core.Proofs.CrossMarginFull.balanced_settled_can_pay
  · apply right
    · simp_all only
    · simp_all only
  · simp_all only
  · intro p a l a_1 a_2
    subst a_2
    have fwd : Reached program dep c ∧ Lent.Owes c dep.progId dex l.market :=
      reachedWithLosses_owes reached
    simp_all only
    obtain ⟨left, right⟩ := fwd
    (grind [reachedWithLosses_owes, balanced_settled_can_pay])

/-! ### Step 3: One refresh of a portfolio with `PaysOwnLosses` -/

def refreshCall {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    Call IxOp.refreshLeg :=
  h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ (by decide) (by decide) (by decide)

theorem refreshCall_dex {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).dex.key = dex := by
  simp_all only [Call.dex, Attempt.account, Attempt.accountAt, refreshCall, Exit.Holder.call,
    Exit.metasOf, Fin.val_zero, List.getElem_cons_zero, List.not_mem_nil]

theorem refreshCall_portfolio {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).portfolio.key = p := by
  simp_all only [Call.portfolio, Attempt.account, Attempt.accountAt, refreshCall, Exit.Holder.call,
    Exit.metasOf, Exit.writable, Fin.val_one, List.getElem_cons_succ, List.getElem_cons_zero,
    List.not_mem_nil]

theorem refreshCall_keys {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).markets.map (·.key) = Exit.keysOf c p := by
  simp_all only [Call.markets, Attempt.passed, Attempt.accountAt, refreshCall, Exit.Holder.call,
    Exit.metasOf, Exit.writable, List.not_mem_nil, List.drop_succ_cons, List.drop_zero,
    List.map_map]
  ext i a : 2
  simp_all only [List.getElem?_map, Option.map_eq_some_iff, Function.comp_apply, Exit.writable,
    exists_eq_right]

theorem refreshCall_writable {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).portfolio.writable ∧ ∀ m ∈ (refreshCall h).markets, m.writable := by
  simp_all only [Call.portfolio, Attempt.account, Attempt.accountAt, refreshCall, Exit.Holder.call,
    Exit.metasOf, Exit.writable, Fin.val_one, List.getElem_cons_succ, List.getElem_cons_zero,
    List.not_mem_nil, metaIsWritable, List.any_cons, Bool.and_false, BEq.rfl, Bool.and_self,
    List.any_map, Bool.true_or, Bool.or_true, Call.markets, Attempt.passed, Bool.and_true,
    Bool.false_or, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Function.comp_apply,
    exists_eq_right, List.drop_succ_cons, List.drop_zero, List.map_map, List.mem_map,
    forall_exists_index, and_imp, or_true, forall_apply_eq_imp_iff₂, implies_true, and_self]

theorem refreshCall_mine {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).mine = positions c p := by
  have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
  simp_all only [refreshCall_portfolio, Call.mine]
  rfl

theorem refreshCall_h {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).h = portfolioAt c p := by
  have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
  simp_all only [refreshCall_portfolio, Call.h]
  rfl

theorem refreshCall_debt {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) (l : Rec.Leg) :
    (refreshCall h).debt l = shortBy c l := by
  simp_all only [Call.debt, Call.loss, Call.result, Call.m, shortBy, booked, result]
  rfl

theorem refreshCall_c {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).c = c := by
  simp_all only [refreshCall, Exit.Holder.call]

theorem refreshCall_pid {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).pid = pid := by
  simp_all only [refreshCall, Exit.Holder.call]

theorem refreshCall_ix {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).ix = ⟨#[IxOp.refreshLeg]⟩ := by
  simp_all only [refreshCall, Exit.Holder.call]

theorem call_capital_eq {op : UInt8} (r : Call op) :
    r.h.capital.toNat = (portfolioAt r.c r.portfolio.key).capital.toNat := by
  simp_all only [Call.h, Call.portfolio, Attempt.account, Attempt.accountAt, Fin.val_one,
    portfolioAt]
  rfl

theorem pays_def (c : Chain) (p : Pubkey) (h : PaysOwnLosses c p) :
    ((positions c p).map (shortBy c)).sum ≤ (portfolioAt c p).capital.toNat := by
  simp_all only [PaysOwnLosses]

theorem debt_eq_shortBy (r : Call IxOp.refreshLeg) (l : Rec.Leg) :
    r.debt l = shortBy r.c l := by
  simp_all only [Call.debt, Call.loss, Call.result, Call.m, shortBy, booked, result]

theorem call_mine {op : UInt8} (r : Call op) : r.mine = positions r.c r.portfolio.key := by
  simp_all only [Call.mine]

theorem debt_sum_eq (r : Call IxOp.refreshLeg) :
    (r.mine.map r.debt).sum = ((positions r.c r.portfolio.key).map (shortBy r.c)).sum := by
  have h_use :
    ∀ {x_0 : List Rec.Leg}, (List.map r.debt x_0).sum = (List.map (shortBy r.c) x_0).sum :=
    congrArg List.sum (List.map_congr_left fun l _ => debt_eq_shortBy r l)
  simp_all only [Call.mine]

theorem nat_le_of_eq_le_eq {a b c d : Nat} (h1 : a = b) (h2 : b ≤ c) (h3 : d = c) : a ≤ d := by
  subst h1 h3
  simp_all only

theorem covered_of_pays (r : Call IxOp.refreshLeg) (pays : PaysOwnLosses r.c r.portfolio.key) :
    (r.mine.map r.debt).sum ≤ r.h.capital.toNat := by
  have h_use :=
    nat_le_of_eq_le_eq (debt_sum_eq r) (pays_def r.c r.portfolio.key pays) (call_capital_eq r)
  simp_all only

theorem call_not_broke {c : Chain} {pid dex p : Pubkey} (r : Call IxOp.refreshLeg)
    (atC : r.c = c) (atPid : r.pid = pid) (atDex : r.dex.key = dex) (atP : r.portfolio.key = p)
    (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) (pays : PaysOwnLosses c p) :
    ∀ l ∈ r.mine, ¬ r.Broke l := by
  intro l
  intro _
  have h_use :=
    nobody_broke r (atC ▸ atPid ▸ atDex ▸ sane) (atC ▸ atPid ▸ atDex ▸ atP ▸ is)
      (covered_of_pays r (atC ▸ atP ▸ pays))
  rename_i a
  subst atC atPid atDex atP
  have fwd : ¬r.Broke l := h_use l a
  simp_all only [not_false_eq_true]

theorem refreshCall_not_broke {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (pays : PaysOwnLosses c p) : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l := by
  intro l
  intro _
  have h_use :=
    call_not_broke (refreshCall h) rfl rfl (refreshCall_dex h) (refreshCall_portfolio h)
      h.ready.sane h.is pays
  rename_i a
  have fwd : ¬(refreshCall h).Broke l := h_use l a
  simp_all only [not_false_eq_true]

theorem call_ok {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (r : Call IxOp.refreshLeg) (atC : r.c = c) (atPid : r.pid = pid) (atDex : r.dex.key = dex)
    (atP : r.portfolio.key = p) (atIx : r.ix = ⟨#[IxOp.refreshLeg]⟩)
    (atKeys : r.markets.map (·.key) = Exit.keysOf c p)
    (wp : r.portfolio.writable) (wm : ∀ m ∈ r.markets, m.writable)
    (none : ∀ l ∈ r.mine, ¬ r.Broke l) : r.ok := by
  have hsane : Sane r.c r.pid r.dex.key :=
    by
    have h_use := h.ready.sane
    subst atC atPid atDex atP
    simp_all only
  have hback : VaultCovers r.c r.pid r.dex.key vault :=
    by
    have h_use := h.ready.backed
    subst atC atPid atDex atP
    simp_all only
  have hdex : DexOf r.c r.pid r.dex.key :=
    by
    have h_use := h.there
    subst atC atPid atDex atP
    simp_all only
  have his : PortfolioOf r.c r.pid r.dex.key r.portfolio.key :=
    by
    have h_use := h.is
    subst atC atPid atDex atP
    simp_all only
  have hfew : tokens r.c vault < most :=
    by
    have h_use := h.ready.few
    subst atC atPid atDex atP
    simp_all only
  have hkeys : (r.markets.map (·.key)).Perm (r.mine.map (·.market)) :=
    by
    have h_use := Exit.Holder.keys_perm r.c r.portfolio.key
    subst atC atPid atDex atP
    simp_all only [Call.mine]
  have hrising : (r.markets.map fun k => (marketAt r.c k.key).marketId.toNat).Pairwise (· < ·) :=
    by
    have h_use := Exit.Holder.rising h
    subst atC atPid atDex atP
    simp_all only
    (grind [])
  have h_use :=
    PortfolioWorkable.oneOfThemWorks r vault hsane hback hfew hdex his hkeys hrising wp wm
  have h_use_1 := atIx
  have h_use_2 := none
  subst atC atPid atDex atP
  simp_all only [not_false_eq_true, implies_true, forall_const, ByteArray.mk.injEq, Array.mk.injEq,
    List.cons.injEq, and_true, false_implies, forall_exists_index, and_imp]

theorem refreshCall_ok {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (pays : PaysOwnLosses c p) : (refreshCall h).ok := by
  have h_use :=
    call_ok h (refreshCall h) (refreshCall_c h) (refreshCall_pid h) (refreshCall_dex h)
      (refreshCall_portfolio h) (refreshCall_ix h) (refreshCall_keys h) (refreshCall_writable h).1
      (refreshCall_writable h).2 (refreshCall_not_broke h pays)
  simp_all only

theorem nat_sum_zero {α : Type} (f : α → Nat) : ∀ ls : List α, (∀ a ∈ ls, f a = 0) → (ls.map f).sum = 0 := by
  intro ls
  intro _
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.not_mem_nil, false_implies, implies_true, List.map_nil, List.sum_nil]
  ·
    simp_all only [List.mem_cons, or_true, implies_true, forall_const, forall_eq_or_imp,
      List.map_cons, List.sum_cons, Nat.add_zero]

theorem gain_loss_of_result_zero {op : UInt8} (r : Call op) (l : Rec.Leg) (h : r.result l = 0) :
    r.gain l = l.posPnl.toNat ∧ r.loss l = 0 := by
  simp_all only [Call.gain, Int.add_zero, Int.toNat_natCast, Call.loss, Int.toNat_neg_natCast,
    and_self]

theorem call_before_money_eq {op : UInt8} (r : Call op) :
    r.h.capital.toNat + r.h.totalLockedMm.toNat = money r.c r.portfolio.key := by
  simp_all only [Call.h, Call.portfolio, Attempt.account, Attempt.accountAt, Fin.val_one, money,
    portfolioAt]
  rfl

theorem call_after_money_eq {op : UInt8} (r : Call op) :
    r.h'.capital.toNat + r.h'.totalLockedMm.toNat = money r.after r.portfolio.key := by
  simp_all only [Call.h', Call.portfolio, Attempt.account, Attempt.accountAt, Fin.val_one, money,
    portfolioAt]
  rfl

theorem sum_gain_sub_loss (r : Call IxOp.refreshLeg) (ls : List Rec.Leg) :
    (Call.sum r.gain ls : Int) - Call.sum r.loss ls =
      Call.sum (·.posPnl.toNat) ls + (ls.map r.result).sum := by
  set_option tactic.hygienic false in induction ls
  ·
    simp_all only [Call.sum, List.map_nil, List.sum_nil, Int.cast_ofNat_Int, Int.sub_self,
      Int.add_zero]
  · simp_all only [Call.sum, List.map_cons, Call.gain, List.sum_cons, Int.natCast_add,
      Int.ofNat_toNat, Call.loss]
    (omega)

theorem sum_sub_paid (r : Call IxOp.refreshLeg) (ls : List Rec.Leg) :
    Call.sum (fun l => r.gain l - r.paid l) ls + Call.sum r.paid ls = Call.sum r.gain ls := by
  set_option tactic.hygienic false in induction ls
  · simp_all only [Call.sum, List.map_nil, List.sum_nil, Nat.add_zero]
  · simp_all only [Call.sum, List.map_cons, List.sum_cons]
    (grind [Call.sum, Proofs.PortfolioThen.paid_le_gain])

theorem call_mine_after {op : UInt8} (r : Call op) : r.mine' = positions r.after r.portfolio.key := by
  simp_all only [Call.mine']

theorem refresh_missing_sum_zero (r : Call IxOp.refreshLeg) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    Call.sum r.missing r.mine = 0 := by
  simp_all only [Call.Broke, Nat.not_lt, Nat.le_zero_eq, Call.sum, implies_true, nat_sum_zero]

theorem table_pair (r : Call IxOp.refreshLeg) (h : r.Happened) :
    ∃ p : List Rec.Leg × List Rec.Leg, Proofs.PortfolioThen.Table r p.1 p.2 := by
  have h_use := Proofs.PortfolioThen.table (.inl rfl) h
  simp_all only [Prod.exists]

/-- A refresh closes nothing. -/
theorem refresh_not_goes (r : Call IxOp.refreshLeg) {l : Rec.Leg} (fine : ¬ r.Broke l) : ¬ r.Goes l :=
  fun goes => goes.elim (fun broke => fine broke.2)
    (fun spent => absurd spent.1 (show IxOp.refreshLeg ≠ IxOp.liquidate by decide))

theorem table_money_of (r : Call IxOp.refreshLeg) (h : r.Happened) {L A : List Rec.Leg}
    (t : Proofs.PortfolioThen.Table r L A) :
    Call.sum (·.posPnl.toNat) r.mine' = Call.sum (fun l => r.gain l - r.paid l) r.mine ∧
    r.h'.capital.toNat + r.h'.totalLockedMm.toNat + Call.sum r.loss r.mine =
      r.h.capital.toNat + r.h.totalLockedMm.toNat + Call.sum r.paid r.mine + Call.sum r.missing r.mine := by
  have h_use := (Proofs.PortfolioThen.Table.money (.inl rfl) h t).2
  have none : ∀ l, r.forfeit l = 0 := fun l => by
    unfold Call.forfeit
    exact ite_eq_right fun spent => absurd spent.1 (show IxOp.refreshLeg ≠ IxOp.liquidate by decide)
  have zero : Call.sum r.forfeit r.mine = 0 := by
    unfold Call.sum
    induction r.mine <;> simp_all
  refine ⟨h_use.1, ?_⟩
  have := h_use.2
  omega

theorem call_table_money (r : Call IxOp.refreshLeg) (h : r.Happened) :
    Call.sum (·.posPnl.toNat) r.mine' = Call.sum (fun l => r.gain l - r.paid l) r.mine ∧
    r.h'.capital.toNat + r.h'.totalLockedMm.toNat + Call.sum r.loss r.mine =
      r.h.capital.toNat + r.h.totalLockedMm.toNat + Call.sum r.paid r.mine + Call.sum r.missing r.mine := by
  set_option tactic.hygienic false in cases h_case_9 : table_pair r h
  have fwd :
    Call.sum (fun (x : Rec.Leg) => x.posPnl.toNat) r.mine' =
        Call.sum (fun (l : Rec.Leg) => r.gain l - r.paid l) r.mine ∧
      r.h'.capital.toNat + r.h'.totalLockedMm.toNat + Call.sum r.loss r.mine =
        r.h.capital.toNat + r.h.totalLockedMm.toNat + Call.sum r.paid r.mine +
          Call.sum r.missing r.mine :=
    table_money_of r h h_1
  simp_all only [Prod.exists, and_self]

theorem worth_arith (m1 m2 p1 p2 g l pd ms : Nat) (rz : Int)
    (h1 : p2 + pd = g) (h2 : m2 + l = m1 + pd + ms) (h3 : ms = 0)
    (h4 : (g : Int) - l = p1 + rz) :
    (m2 : Int) + p2 = m1 + p1 + rz := by
  subst h1 h3
  simp_all only [Int.natCast_add, Nat.add_zero]
  (omega)

theorem nat_worth_1 {a b c d e : Nat} (h1 : a = b) (h2 : b + c = d) (h3 : a = e) : e + c = d := by
  subst h1 h2 h3
  simp_all only []

theorem nat_worth_2 {a1 a2 m1 m2 l pd ms : Nat} (h : a2 + l = a1 + pd + ms) (h1 : a1 = m1) (h2 : a2 = m2)
    (h3 : ms = 0) : m2 + l = m1 + pd := by
  subst h1 h2 h3
  simp_all only [Nat.add_zero]

theorem int_worth_3 {a b c d : Nat} {x y : Int} (h1 : (a : Int) - b = c + x) (h2 : c = d) (h3 : x = y) :
    (a : Int) - b = d + y := by
  subst h2 h3
  simp_all only

theorem int_eq_of_five {a1 b1 a2 b2 c1 d1 c2 d2 : Nat} {e1 e2 : Int}
    (h : (b1 : Int) + b2 = a1 + a2 + e1)
    (ha1 : a1 = c1) (hb1 : b1 = d1) (ha2 : a2 = c2) (hb2 : b2 = d2) (he : e1 = e2) :
    (d1 : Int) + d2 = c1 + c2 + e2 := by
  subst ha1 hb1 ha2 hb2 he
  simp_all only

theorem nat_worth_1_bounds {a b c d e : Nat} (h1 : a = b) (h2 : b + c = d) (h3 : a = e) :
    e + c ≤ d ∧ d ≤ e + c := by
  subst h1 h2 h3
  simp_all only [Std.le_refl, and_self]

theorem worth_arith_bounds (m1 m2 p1 p2 g l pd ms : Nat) (rz : Int)
    (h1 : p2 + pd ≤ g ∧ g ≤ p2 + pd) (h2 : m2 + l = m1 + pd + ms) (h3 : ms = 0)
    (h4 : (g : Int) - l = p1 + rz) :
    (m2 : Int) + p2 ≤ m1 + p1 + rz ∧ (m1 : Int) + p1 + rz ≤ m2 + p2 := by
  subst h3
  simp_all only [Nat.add_zero]
  obtain ⟨left, right⟩ := h1
  (omega)

theorem int_eq_of_five_bounds {a1 b1 a2 b2 c1 d1 c2 d2 : Nat} {e1 e2 : Int}
    (h : (b1 : Int) + b2 ≤ a1 + a2 + e1 ∧ (a1 : Int) + a2 + e1 ≤ b1 + b2)
    (ha1 : a1 = c1) (hb1 : b1 = d1) (ha2 : a2 = c2) (hb2 : b2 = d2) (he : e1 = e2) :
    (d1 : Int) + d2 ≤ c1 + c2 + e2 ∧ (c1 : Int) + c2 + e2 ≤ d1 + d2 := by
  subst ha1 hb1 ha2 hb2 he
  simp_all only [and_self]

theorem call_mine_sum (r : Call IxOp.refreshLeg) :
    Call.sum (·.posPnl.toNat) r.mine = ((positions r.c r.portfolio.key).map (·.posPnl.toNat)).sum := by
  simp_all only [Call.sum, Call.mine]

theorem call_mine_after_sum (r : Call IxOp.refreshLeg) :
    Call.sum (·.posPnl.toNat) r.mine' = ((positions r.after r.portfolio.key).map (·.posPnl.toNat)).sum := by
  simp_all only [Call.sum, Call.mine']

theorem call_worth_1_bounds (r : Call IxOp.refreshLeg) (h : r.Happened) :
    Call.sum (·.posPnl.toNat) r.mine' + Call.sum r.paid r.mine ≤ Call.sum r.gain r.mine ∧
    Call.sum r.gain r.mine ≤ Call.sum (·.posPnl.toNat) r.mine' + Call.sum r.paid r.mine := by
  have h_use := nat_worth_1_bounds (call_table_money r h).1 (sum_sub_paid r r.mine) rfl
  simp_all only [and_self]

theorem call_worth_clean_bounds (r : Call IxOp.refreshLeg)
    (sane : Sane r.c r.pid r.dex.key) (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    ((r.h'.capital.toNat + r.h'.totalLockedMm.toNat : Nat) : Int) +
        ((Call.sum (·.posPnl.toNat) r.mine' : Nat) : Int) ≤
      (r.h.capital.toNat + r.h.totalLockedMm.toNat : Nat) +
        (Call.sum (·.posPnl.toNat) r.mine : Nat) + (r.mine.map r.result).sum ∧
    (r.h.capital.toNat + r.h.totalLockedMm.toNat : Nat) +
        (Call.sum (·.posPnl.toNat) r.mine : Nat) + (r.mine.map r.result).sum ≤
      ((r.h'.capital.toNat + r.h'.totalLockedMm.toNat : Nat) : Int) +
        ((Call.sum (·.posPnl.toNat) r.mine' : Nat) : Int) := by
  have happ : r.Happened := by
    have h_use := ok
    have h_use_1 := sane
    simp_all only [Call.Happened, and_self]
  have h_use :=
    worth_arith_bounds (r.h.capital.toNat + r.h.totalLockedMm.toNat)
      (r.h'.capital.toNat + r.h'.totalLockedMm.toNat) (Call.sum (·.posPnl.toNat) r.mine)
      (Call.sum (·.posPnl.toNat) r.mine') (Call.sum r.gain r.mine) (Call.sum r.loss r.mine)
      (Call.sum r.paid r.mine) (Call.sum r.missing r.mine) (r.mine.map r.result).sum
      (call_worth_1_bounds r happ) (call_table_money r happ).2 (refresh_missing_sum_zero r none)
      (sum_gain_sub_loss r r.mine)
  simp_all only [Int.natCast_add, and_self]

theorem call_worth_bounds (r : Call IxOp.refreshLeg)
    (sane : Sane r.c r.pid r.dex.key) (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    (money r.after r.portfolio.key : Int) + ((positions r.after r.portfolio.key).map (·.posPnl.toNat)).sum ≤
      money r.c r.portfolio.key + ((positions r.c r.portfolio.key).map (·.posPnl.toNat)).sum +
        ((positions r.c r.portfolio.key).map r.result).sum ∧
    money r.c r.portfolio.key + ((positions r.c r.portfolio.key).map (·.posPnl.toNat)).sum +
        ((positions r.c r.portfolio.key).map r.result).sum ≤
      (money r.after r.portfolio.key : Int) + ((positions r.after r.portfolio.key).map (·.posPnl.toNat)).sum := by
  have h_use :=
    int_eq_of_five_bounds (call_worth_clean_bounds r sane ok none) (call_before_money_eq r)
      (call_after_money_eq r) (call_mine_sum r) (call_mine_after_sum r)
      (congrArg List.sum (congrArg (List.map r.result) (call_mine r)))
  simp_all only [and_self]

theorem call_worth (r : Call IxOp.refreshLeg)
    (sane : Sane r.c r.pid r.dex.key) (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    (money r.after r.portfolio.key : Int) + ((positions r.after r.portfolio.key).map (·.posPnl.toNat)).sum =
      money r.c r.portfolio.key + ((positions r.c r.portfolio.key).map (·.posPnl.toNat)).sum +
        ((positions r.c r.portfolio.key).map r.result).sum := by
  have h_use :=
    Int.le_antisymm (call_worth_bounds r sane ok none).1 (call_worth_bounds r sane ok none).2
  simp_all only

theorem onlyMoneyMoved_index {m m' : Rec.Market} (h : OnlyMoneyMoved m m') (s : UInt8) :
    index m' s = index m s := by
  by_cases h_case_3 : s = SIDE_LONG
  · subst h_case_3
    (grind [OnlyMoneyMoved, Positions.index])
  · (grind [OnlyMoneyMoved, Positions.index])

theorem market_ne_portfolio {c : Chain} {pid dex k p : Pubkey}
    (mk : MarketOf c pid dex k) (pf : PortfolioOf c pid dex p) : k ≠ p := by
  have sm : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat :=
    by
    have h_use := mk.2.1
    simp_all only [Rec.Market.size, UInt64.reduceToNat]
  have sp : (c.acctOrEmpty p).data.size = Rec.Portfolio.accountSize.toNat :=
    by
    have h_use := pf.2.1
    simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize,
      Rec.Portfolio.size, Rec.Leg.size, MAX_LEGS, UInt64.reduceMul, UInt64.reduceAdd]
  simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize, Rec.Portfolio.size,
    Rec.Leg.size, MAX_LEGS, UInt64.reduceMul, UInt64.reduceAdd, ne_eq]
  apply Not.intro
  intro a
  subst a
  simp_all only [Nat.reduceEqDiff]

theorem list_map_natCast_sum {α : Type} (f : α → Nat) (ls : List α) :
    ((ls.map (fun x => (f x : Int))).sum) = ((ls.map f).sum : Int) := by
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.map_nil, List.sum_nil, Int.cast_ofNat_Int]
  · simp_all only [List.map_cons, List.sum_cons, Int.natCast_add]

theorem call_onlyMoneyMoved_of_mem (r : Call IxOp.refreshLeg) (happ : r.Happened)
    (none : ∀ l ∈ r.mine, ¬ r.Broke l) {l : Rec.Leg} (hl : l ∈ positions r.c r.portfolio.key) :
    OnlyMoneyMoved (marketAt r.c l.market) (marketAt r.after l.market) := by
  have mem : l ∈ r.mine := by
    have h_use := call_mine r
    simp_all only
  have h_use := Proofs.PortfolioMoney.onlyMoneyMoves (.inl rfl) happ mem (refresh_not_goes r (none l mem))
  have fwd : ¬r.Broke l := none l mem
  simp_all only [Call.m, not_false_eq_true]

theorem call_index_in_keys {vault : Pubkey} (r : Call IxOp.refreshLeg)
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l)
    {k : Pubkey} (hk : k ∈ Exit.keysOf r.c r.portfolio.key) (s : UInt8) :
    index (marketAt r.after k) s = index (marketAt r.c k) s := by
  have happ : r.Happened := by
    have h_use := ok
    have h_use_1 := h.ready.sane
    simp_all only [Call.Happened, and_self]
  have h_use :
    ∀ {x_0 : Rec.Leg},
      x_0 ∈ positions r.c r.portfolio.key →
        OnlyMoneyMoved (marketAt r.c x_0.market) (marketAt (Attempt.after r) x_0.market) :=
    call_onlyMoneyMoved_of_mem r happ none
  set_option tactic.hygienic false in cases h_case_16 : h.mem_keys hk
  simp_all only
  obtain ⟨left, right⟩ := h_1
  subst right
  have fwd : OnlyMoneyMoved (marketAt r.c w.market) (marketAt (Attempt.after r) w.market) :=
    h_use left
  have fwd_1 : index (marketAt (Attempt.after r) w.market) s = index (marketAt r.c w.market) s :=
    onlyMoneyMoved_index fwd s
  simp_all only

theorem call_index_not_in_keys {vault : Pubkey} (r : Call IxOp.refreshLeg)
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) {k : Pubkey} (mk : MarketOf r.c r.pid r.dex.key k)
    (hk : k ∉ Exit.keysOf r.c r.portfolio.key) (s : UInt8) :
    index (marketAt r.after k) s = index (marketAt r.c k) s := by
  have notP : k ≠ r.portfolio.key :=
    by
    have h_use := market_ne_portfolio mk h.is
    simp_all only [ne_eq, not_false_eq_true]
  have only : r.OnlyChanges (r.portfolio.key :: r.markets.map (·.key)) :=
    by
    have h_use := (Proofs.PortfolioRan.onlyTheseAccounts r (.inl rfl) ok).1
    simp_all only [ne_eq]
  have same_acct : r.after.acctOrEmpty k = r.c.acctOrEmpty k :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        ¬x_0 ∈
              r.portfolio.key :: List.map (fun (x : AttemptAccount Rec.Market) => x.key) r.markets →
          (Attempt.after r).acctOrEmpty x_0 = r.c.acctOrEmpty x_0 :=
      r.after_of_onlyChanges ok only
    simp_all only [ne_eq, List.mem_cons, not_or, and_imp, not_false_eq_true]
  simp_all only [ne_eq, index, marketAt]

theorem call_index_preserved (r : Call IxOp.refreshLeg) {vault : Pubkey}
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    ∀ k, MarketOf r.c r.pid r.dex.key k → ∀ s, index (marketAt r.after k) s = index (marketAt r.c k) s := by
  intro k
  intro _
  intro s
  have h_use :
    ∀ {x_0 : Pubkey},
      x_0 ∈ Exit.keysOf r.c r.portfolio.key →
        ∀ (s : UInt8), index (marketAt (Attempt.after r) x_0) s = index (marketAt r.c x_0) s :=
    call_index_in_keys r h ok none
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      MarketOf r.c r.pid r.dex.key x_0 →
        ¬x_0 ∈ Exit.keysOf r.c r.portfolio.key →
          ∀ (s : UInt8), index (marketAt (Attempt.after r) x_0) s = index (marketAt r.c x_0) s :=
    call_index_not_in_keys r h atKeys ok
  by_cases h_case_19 : k ∈ Exit.keysOf r.c r.portfolio.key
  · have fwd : index (marketAt (Attempt.after r) k) s = index (marketAt r.c k) s :=
      h_use h_case_19 s
    simp_all only
  · rename_i a
    have fwd : index (marketAt (Attempt.after r) k) s = index (marketAt r.c k) s :=
      h_use_1 a h_case_19 s
    simp_all only [not_false_eq_true]

theorem call_positions_stay_fwd_of (r : Call IxOp.refreshLeg) (none : ∀ l ∈ r.mine, ¬ r.Broke l)
    {L A : List Rec.Leg} (t : Proofs.PortfolioThen.Table r L A) :
    ∀ l ∈ sided r.c r.portfolio.key, ∃ l' ∈ positions r.after r.portfolio.key,
      l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  intro l
  intro _
  have mem : l ∈ r.mine := by
    have h_use := call_mine r
    simp_all only [Call.mine, sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not]
  have fine : ¬r.Broke l := by
    have h_use := none l mem
    simp_all only [not_false_eq_true]
  have notDone : ¬r.Done l := by
    simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, not_false_eq_true, Call.Done, false_and]
  have ex : ∃ l' ∈ r.mine', Proofs.PortfolioThen.Now r l l' :=
    by
    have h_use := Proofs.PortfolioThen.Table.forth t mem (refresh_not_goes r fine) notDone
    simp_all only [not_false_eq_true]
  have h_use := call_mine_after r
  set_option tactic.hygienic false in cases h_case_32 : ex
  subst h_case_32
  simp_all only [not_false_eq_true]
  obtain ⟨left, right⟩ := h
  have fwd :
    l.marketId = w.marketId ∧ l.market = w.market ∧ l.side = w.side ∧ l.rawBasis = w.rawBasis :=
    PortfolioThen.Now.id right
  simp_all only
  obtain ⟨left_1, right_1⟩ := fwd
  obtain ⟨left_2, right_1⟩ := right_1
  obtain ⟨left_3, right_1⟩ := right_1
  (grind [Proofs.PortfolioThen.Now.id])

theorem call_positions_stay_bwd_of (r : Call IxOp.refreshLeg)
    {L A : List Rec.Leg} (t : Proofs.PortfolioThen.Table r L A) :
    ∀ l' ∈ positions r.after r.portfolio.key, ∃ l ∈ positions r.c r.portfolio.key,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis := by
  intro l'
  intro _
  have mem' : l' ∈ r.mine' := by
    have h_use := call_mine_after r
    simp_all only
  have ex : ∃ l ∈ r.mine, ¬r.Goes l ∧ ¬r.Done l ∧ Proofs.PortfolioThen.Now r l l' :=
    by
    have h_use := Proofs.PortfolioThen.Table.back t mem'
    simp_all only
  have h_use := call_mine r
  set_option tactic.hygienic false in cases h_case_39 : ex
  subst h_case_39
  simp_all only
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  have fwd :
    w.marketId = l'.marketId ∧ w.market = l'.market ∧ w.side = l'.side ∧ w.rawBasis = l'.rawBasis :=
    PortfolioThen.Now.id right
  obtain ⟨left_3, right_1⟩ := fwd
  obtain ⟨left_4, right_1⟩ := right_1
  obtain ⟨left_5, right_1⟩ := right_1
  (grind [Proofs.PortfolioThen.Now.id])

theorem call_positions_stay_fwd (r : Call IxOp.refreshLeg) (happ : r.Happened) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    ∀ l ∈ sided r.c r.portfolio.key, ∃ l' ∈ positions r.after r.portfolio.key,
      l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  intro l
  intro _
  set_option tactic.hygienic false in cases h_case_2 : table_pair r happ
  rename_i a
  have fwd :
    ∃ (l' : Rec.Leg),
      l' ∈ positions (Attempt.after r) r.portfolio.key ∧
        l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    call_positions_stay_fwd_of r none h l a
  simp_all only [Prod.exists]

theorem call_positions_stay_bwd (r : Call IxOp.refreshLeg) (happ : r.Happened) :
    ∀ l' ∈ positions r.after r.portfolio.key, ∃ l ∈ positions r.c r.portfolio.key,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis := by
  intro l'
  intro _
  set_option tactic.hygienic false in cases h_case_6 : table_pair r happ
  rename_i a
  have fwd :
    ∃ (l : Rec.Leg),
      l ∈ positions r.c r.portfolio.key ∧
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    call_positions_stay_bwd_of r h l' a
  simp_all only [Prod.exists]

theorem call_result_eq {c : Chain} (r : Call IxOp.refreshLeg) (atC : r.c = c) (l : Rec.Leg) :
    r.result l = result c l := by
  subst atC
  simp_all only [Call.result, Call.m, result]

theorem settled_result_zero {c : Chain} {p : Pubkey}
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side)
    {l : Rec.Leg} (hl : l ∈ positions c p) : result c l = 0 := by
  by_cases h_case_14 : l.side = SIDE_FLAT
  ·
    simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, result, PortfolioText.resultOf, ↓reduceIte]
  · simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, result, PortfolioText.resultOf, ↓reduceIte,
      not_false_eq_true, Int.sub_self, Int.mul_zero, Int.zero_ediv]
    rfl

theorem settled_paysOwnLosses {c : Chain} {p : Pubkey}
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) :
    PaysOwnLosses c p := by
  have z : ∀ l ∈ positions c p, result c l = 0 :=
    by
    intro l
    intro _
    have h_use : ∀ {x_0 : Rec.Leg}, x_0 ∈ positions c p → result c x_0 = 0 :=
      settled_result_zero settled
    rename_i a
    have fwd : result c l = 0 := h_use a
    simp_all only
  simp_all only [PaysOwnLosses, shortBy, booked, Int.add_zero, Int.toNat_neg_natCast, Nat.zero_le,
    Nat.sub_eq_zero_of_le, implies_true, nat_sum_zero]

theorem settled_worthNow_eq {c : Chain} {p : Pubkey}
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) :
    worthNow c p = money c p + ((positions c p).map (·.posPnl.toNat)).sum := by
  have z : ∀ l ∈ positions c p, result c l = 0 :=
    by
    intro l
    intro _
    have h_use : ∀ {x_0 : Rec.Leg}, x_0 ∈ positions c p → result c x_0 = 0 :=
      settled_result_zero settled
    rename_i a
    have fwd : result c l = 0 := h_use a
    simp_all only
  have bk : ∀ l ∈ positions c p, booked c l = (l.posPnl.toNat : Int) :=
    by
    intro l
    intro _
    have h_use := z
    rename_i a
    have fwd : result c l = 0 := z l a
    simp_all only [implies_true, booked, Int.add_zero]
  have map_eq :
    (positions c p).map (booked c) = (positions c p).map (fun l => (l.posPnl.toNat : Int)) :=
    by
    have h_use := List.map_congr_left fun l hl => bk l hl
    simp_all only [List.map_inj_left, implies_true]
  have h_use :=
    Eq.trans (congrArg List.sum map_eq)
      (list_map_natCast_sum (fun l : Rec.Leg => l.posPnl.toNat) (positions c p))
  simp_all only [List.map_inj_left, implies_true, worthNow]

theorem paid_of_canPay {op : UInt8} (r : Call op) {l : Rec.Leg}
    (can : CanPay (r.m l)) (owed : l.posPnl.toNat ≤ (r.m l).totalPosPnl.toNat)
    (gain_eq : r.gain l = l.posPnl.toNat) : r.paid l = r.gain l := by
  unfold Call.paid Positions.payable
  dsimp only
  rw [ite_eq_right (not_not_intro can.1), ite_eq_left]
  rw [gain_eq, Nat.sub_add_cancel owed]
  exact can.2

theorem funds_after_paid {m m' : Rec.Market} {paid : Nat}
    (le : paid ≤ funds m)
    (hpool : m'.realizedPool.toNat = m.realizedPool.toNat - paid)
    (hins : m'.crossMarginBuffer.toNat + (paid - m.realizedPool.toNat) = m.crossMarginBuffer.toNat)
    (hfront : m'.crossMarginLent.toNat = m.crossMarginLent.toNat + (paid - m.realizedPool.toNat))
    (hbps : m'.maxFrontBps = m.maxFrontBps) :
    funds m' = funds m - paid := by
  have hsum : m'.crossMarginBuffer.toNat + m'.crossMarginLent.toNat =
      m.crossMarginBuffer.toNat + m.crossMarginLent.toNat :=
    by
    simp_all only [funds]
    (omega)
  simp_all only [funds]
  (omega)

theorem onlyMoneyMoved_status_bps {m m' : Rec.Market} (h : OnlyMoneyMoved m m') :
    m'.status = m.status ∧ m'.maxFrontBps = m.maxFrontBps := by
  (grind [OnlyMoneyMoved])

theorem refresh_paid_eq {op : UInt8} (r : Call op) (which : r.isRefresh ∨ r.isClose) (happ : r.Happened)
    {l : Rec.Leg} (member : l ∈ r.mine) (fine : ¬ r.Broke l)
    (can : CanPay (r.m l)) (settled : r.result l = 0) :
    r.paid l = l.posPnl.toNat ∧ r.gain l = l.posPnl.toNat ∧ r.loss l = 0 ∧ r.missing l = 0 := by
  have owed : l.posPnl.toNat ≤ (r.m l).totalPosPnl.toNat :=
    by
    have h_use :=
      Proofs.PortfolioMoney.held happ.2 (Proofs.PortfolioThen.is_portfolio which happ) member
    obtain ⟨left, right⟩ := h_use
    exact left
  have gl : r.gain l = l.posPnl.toNat ∧ r.loss l = 0 :=
    by
    have h_use := gain_loss_of_result_zero r l settled
    simp_all only [Call.Broke, Nat.not_lt, Nat.le_zero_eq, and_self]
  have paid_eq : r.paid l = r.gain l :=
    by
    have h_use := paid_of_canPay r can owed gl.1
    simp_all only [Call.Broke, Nat.not_lt, Nat.le_zero_eq]
  simp_all only [Call.Broke, Nat.not_lt, Nat.le_zero_eq, and_self]

theorem withPool_fields (m : Rec.Market) (p : Impl.Settle.Pool) :
    (Proofs.PortfolioMarkets.withPool m p).realizedPool = p.cash ∧
    (Proofs.PortfolioMarkets.withPool m p).crossMarginBuffer = p.crossMarginBuffer ∧
    (Proofs.PortfolioMarkets.withPool m p).crossMarginLent = p.lent ∧
    (Proofs.PortfolioMarkets.withPool m p).totalPosPnl = p.owed := by
  simp_all only [PortfolioMarkets.withPool, and_self]

theorem at_pool (r : Call IxOp.refreshLeg) (l : Rec.Leg) :
    (Proofs.PortfolioMoney.at_ r l).pool =
      ⟨(r.m l).realizedPool, (r.m l).crossMarginBuffer, (r.m l).totalPosPnl, (r.m l).crossMarginLent⟩ := by
  by_cases h_case_8 : l.side = SIDE_FLAT
  · by_cases h_case_9 : l.side = SIDE_LONG;
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte];
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte]
  · by_cases h_case_9 : l.side = SIDE_LONG;
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte];
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte]

theorem at_unpaid (r : Call IxOp.refreshLeg) (l : Rec.Leg) :
    (Proofs.PortfolioMoney.at_ r l).trader.unpaid = l.posPnl := by
  by_cases h_case_11 : l.side = SIDE_FLAT
  · by_cases h_case_12 : l.side = SIDE_LONG;
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte];
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte]
  · by_cases h_case_12 : l.side = SIDE_LONG;
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte];
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte]

theorem bookedTo_pool {q q' : Impl.Portfolio.Position} {paidIn lock : Nat}
    (b : Proofs.Portfolio.BookedTo q q' paidIn lock) :
    q'.pool.cash.toNat = q.pool.cash.toNat + (paidIn - min paidIn q.pool.lent.toNat) - Proofs.Portfolio.paidOf q ∧
    q'.pool.crossMarginBuffer.toNat + (Proofs.Portfolio.paidOf q - (q.pool.cash.toNat + (paidIn -
      min paidIn q.pool.lent.toNat))) =
      q.pool.crossMarginBuffer.toNat + min paidIn q.pool.lent.toNat ∧
    q'.pool.lent.toNat + min paidIn q.pool.lent.toNat =
      q.pool.lent.toNat + (Proofs.Portfolio.paidOf q - (q.pool.cash.toNat + (paidIn - min paidIn q.pool.lent.toNat))) ∧
    q'.pool.owed.toNat + q.trader.unpaid.toNat + Proofs.Portfolio.paidOf q =
      q.pool.owed.toNat + Proofs.Portfolio.gainOf q := by
  have h_use := b.flows.cash
  have h_use_1 := b.flows.crossMarginBuffer
  have h_use_2 := b.flows.lent
  have h_use_3 := b.owed
  simp_all only [and_self]

theorem refresh_each_pool (r : Call IxOp.refreshLeg) (happ : r.Happened) {l : Rec.Leg} (member : l ∈ r.mine)
    (loss0 : r.loss l = 0) :
    (marketAt r.after l.market).realizedPool.toNat =
      (r.m l).realizedPool.toNat - Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) ∧
    (marketAt r.after l.market).crossMarginBuffer.toNat +
      (Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) - (r.m l).realizedPool.toNat) =
      (r.m l).crossMarginBuffer.toNat ∧
    (marketAt r.after l.market).crossMarginLent.toNat =
      (r.m l).crossMarginLent.toNat + (Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) -
        (r.m l).realizedPool.toNat) ∧
    (marketAt r.after l.market).totalPosPnl.toNat + l.posPnl.toNat +
      Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) =
      (r.m l).totalPosPnl.toNat + Proofs.Portfolio.gainOf (Proofs.PortfolioMoney.at_ r l) := by
  have ex :
    ∃ q : Impl.Portfolio.Position,
      marketAt r.after l.market = Proofs.PortfolioMarkets.withPool (r.m l) q.pool ∧
        Proofs.Portfolio.BookedTo (Proofs.PortfolioMoney.at_ r l) q (r.loss l)
          (r.kept l + min (r.lacks l) (r.spare - Call.sum r.lacks (r.older l))) :=
    by
    have h_use := (Proofs.PortfolioMoney.refresh_each happ).2 l member
    simp_all only
  set_option tactic.hygienic false in cases h_case_18 : ex
  subst h_case_18
  simp_all only
  obtain ⟨left, right⟩ := h
  have fwd :
    w.pool.cash.toNat =
        (PortfolioMoney.at_ r l).pool.cash.toNat +
            (0 - min 0 (PortfolioMoney.at_ r l).pool.lent.toNat) -
          Portfolio.paidOf (PortfolioMoney.at_ r l) ∧
      w.pool.crossMarginBuffer.toNat +
            (Portfolio.paidOf (PortfolioMoney.at_ r l) -
              ((PortfolioMoney.at_ r l).pool.cash.toNat +
                (0 - min 0 (PortfolioMoney.at_ r l).pool.lent.toNat))) =
          (PortfolioMoney.at_ r l).pool.crossMarginBuffer.toNat +
            min 0 (PortfolioMoney.at_ r l).pool.lent.toNat ∧
        w.pool.lent.toNat + min 0 (PortfolioMoney.at_ r l).pool.lent.toNat =
            (PortfolioMoney.at_ r l).pool.lent.toNat +
              (Portfolio.paidOf (PortfolioMoney.at_ r l) -
                ((PortfolioMoney.at_ r l).pool.cash.toNat +
                  (0 - min 0 (PortfolioMoney.at_ r l).pool.lent.toNat))) ∧
          w.pool.owed.toNat + (PortfolioMoney.at_ r l).trader.unpaid.toNat +
              Portfolio.paidOf (PortfolioMoney.at_ r l) =
            (PortfolioMoney.at_ r l).pool.owed.toNat + Portfolio.gainOf (PortfolioMoney.at_ r l) :=
    bookedTo_pool right
  simp_all only [at_pool, Nat.zero_le, Nat.min_eq_left, Nat.sub_self, Nat.add_zero, at_unpaid]
  obtain ⟨left_1, right_1⟩ := fwd
  obtain ⟨left_2, right_1⟩ := right_1
  obtain ⟨left_3, right_1⟩ := right_1
  (grind [withPool_fields, at_pool, at_unpaid, bookedTo_pool])

theorem canPay_after_arith {m m' : Rec.Market} {paid pnl : Nat}
    (st : m'.status = m.status) (act : m.status = STATUS_ACTIVE)
    (f_eq : funds m' = funds m - paid) (le : m.totalPosPnl.toNat ≤ funds m)
    (owed_eq : m'.totalPosPnl.toNat + pnl + paid = m.totalPosPnl.toNat + pnl) :
    CanPay m' := by
  simp_all only [Positions.CanPay, true_and]
  (omega)

theorem refresh_canPay (r : Call IxOp.refreshLeg) (happ : r.Happened)
    {l : Rec.Leg} (member : l ∈ r.mine) (fine : ¬ r.Broke l)
    (can : CanPay (r.m l)) (settled : r.result l = 0) :
    r.paid l = r.gain l ∧ CanPay (marketAt r.after l.market) := by
  have pq :
    r.paid l = l.posPnl.toNat ∧ r.gain l = l.posPnl.toNat ∧ r.loss l = 0 ∧ r.missing l = 0 :=
    by
    have h_use := refresh_paid_eq r (.inl rfl) happ member fine can settled
    simp_all only [and_self]
  have same_paid : Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) = r.paid l :=
    by
    have h_use :=
      (Proofs.PortfolioMoney.same r happ.2 (Proofs.PortfolioThen.is_portfolio (.inl rfl) happ)
          member).paid
    simp_all only
  have same_gain : Proofs.Portfolio.gainOf (Proofs.PortfolioMoney.at_ r l) = r.gain l :=
    by
    have h_use := Proofs.PortfolioMoney.gain_eq r l
    simp_all only
  have pool_eq :
    (marketAt r.after l.market).realizedPool.toNat = (r.m l).realizedPool.toNat - r.paid l ∧
      (marketAt r.after l.market).crossMarginBuffer.toNat + (r.paid l - (r.m l).realizedPool.toNat) =
          (r.m l).crossMarginBuffer.toNat ∧
        (marketAt r.after l.market).crossMarginLent.toNat =
            (r.m l).crossMarginLent.toNat + (r.paid l - (r.m l).realizedPool.toNat) ∧
          (marketAt r.after l.market).totalPosPnl.toNat + l.posPnl.toNat + r.paid l =
            (r.m l).totalPosPnl.toNat + r.gain l :=
    by
    have h_use := refresh_each_pool r happ member pq.2.2.1
    simp_all only [Nat.add_right_cancel_iff, and_self]
  have st_bps :
    (marketAt r.after l.market).status = (r.m l).status ∧
      (marketAt r.after l.market).maxFrontBps = (r.m l).maxFrontBps :=
    by
    have h_use :=
      onlyMoneyMoved_status_bps (Proofs.PortfolioMoney.onlyMoneyMoves (.inl rfl) happ member (refresh_not_goes r fine))
    simp_all only [Nat.add_right_cancel_iff, and_self]
  have owed : l.posPnl.toNat ≤ (r.m l).totalPosPnl.toNat :=
    by
    have h_use :=
      (Proofs.PortfolioMoney.held happ.2 (Proofs.PortfolioThen.is_portfolio (.inl rfl) happ)
          member).1
    simp_all only [Call.m, Nat.add_right_cancel_iff]
  have paid_le_f : r.paid l ≤ Positions.funds (r.m l) :=
    by
    have h_use := Nat.le_trans (Nat.le_of_eq pq.1) (Nat.le_trans owed can.2)
    simp_all only [Nat.add_right_cancel_iff]
  have f_eq : Positions.funds (marketAt r.after l.market) = Positions.funds (r.m l) - r.paid l :=
    by
    have h_use := funds_after_paid paid_le_f pool_eq.1 pool_eq.2.1 pool_eq.2.2.1 st_bps.2
    simp_all only [Nat.add_right_cancel_iff]
  have owed_eq :
    (marketAt r.after l.market).totalPosPnl.toNat + l.posPnl.toNat + r.paid l =
      (r.m l).totalPosPnl.toNat + l.posPnl.toNat :=
    by
    have h_use := pool_eq.2.2.2
    have h_use_1 := pq.2.1
    simp_all only [true_and, Nat.add_right_cancel_iff]
  have h_use := canPay_after_arith st_bps.1 can.1 f_eq can.2 owed_eq
  simp_all only [Nat.add_right_cancel_iff, and_self]

theorem refreshCall_holder {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    Exit.Holder (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key vault (refreshCall h).portfolio.key := by
  have fwd : (refreshCall h).c = c := refreshCall_c h
  have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
  have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
  have fwd_3 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
  simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, refreshCall_portfolio]

theorem call_posPnl_zero (r : Call IxOp.refreshLeg) (happ : r.Happened)
    (none : ∀ l ∈ r.mine, ¬ r.Broke l)
    (settled : ∀ l ∈ sided r.c r.portfolio.key, l.entryK = index (marketAt r.c l.market) l.side)
    (can : ∀ l ∈ r.mine, CanPay (r.m l)) :
    ∀ l' ∈ positions r.after r.portfolio.key, l'.posPnl = 0 := by
  intro l'
  intro _
  have rz : ∀ l ∈ r.mine, r.result l = 0 := by
    intro l
    intro _
    rename_i a_1
    have fwd : Positions.CanPay (r.m l) := can l a_1
    have fwd_1 : ¬r.Broke l := none l a_1
    have fwd_2 : PortfolioText.GainsPaidOrKept := @PortfolioThen.gainsPaidOrKept
    simp_all only [call_mine, not_false_eq_true, PortfolioText.GainsPaidOrKept, Call.isRefresh,
      call_mine_after, call_result_eq]
    have fwd_3 : result r.c l = 0 := settled_result_zero settled a_1
    simp_all only
  have pq :
    ∀ l ∈ r.mine,
      r.paid l = l.posPnl.toNat ∧ r.gain l = l.posPnl.toNat ∧ r.loss l = 0 ∧ r.missing l = 0 :=
    by
    intro l
    intro _
    rename_i a_1
    have fwd : Positions.CanPay (r.m l) := can l a_1
    have fwd_1 : ¬r.Broke l := none l a_1
    have fwd_2 : r.result l = 0 := rz l a_1
    have fwd_3 : PortfolioText.GainsPaidOrKept := @PortfolioThen.gainsPaidOrKept
    simp_all only [not_false_eq_true, PortfolioText.GainsPaidOrKept, Call.isRefresh,
      call_mine_after]
    (grind [refresh_paid_eq, PortfolioText.GainsPaidOrKept, Call.isRefresh,
        Proofs.PortfolioThen.gainsPaidOrKept, call_mine_after, UInt64.toNat_inj])
  have fwd : PortfolioText.GainsPaidOrKept := @PortfolioThen.gainsPaidOrKept
  simp_all only [PortfolioText.GainsPaidOrKept, Call.isRefresh, call_mine_after]
  (grind [PortfolioText.GainsPaidOrKept, Call.isRefresh, Proofs.PortfolioThen.gainsPaidOrKept,
      call_mine_after, UInt64.toNat_inj])

theorem call_acct_not_in_keys {vault : Pubkey} (r : Call IxOp.refreshLeg)
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) {k : Pubkey} (mk : MarketOf r.c r.pid r.dex.key k)
    (hk : k ∉ Exit.keysOf r.c r.portfolio.key) :
    r.after.acctOrEmpty k = r.c.acctOrEmpty k := by
  have notP : k ≠ r.portfolio.key := by
    have h_use := h.is
    have fwd : k ≠ r.portfolio.key := market_ne_portfolio mk h_use
    simp_all only [ne_eq, not_false_eq_true]
  have only : r.OnlyChanges (r.portfolio.key :: r.markets.map (·.key)) :=
    by
    have fwd : PortfolioText.OnlyTheseAccounts := @PortfolioRan.onlyTheseAccounts
    simp_all only [ne_eq, PortfolioText.OnlyTheseAccounts, Call.isRefresh]
    (grind [PortfolioText.OnlyTheseAccounts, Call.isRefresh, Proofs.PortfolioRan.onlyTheseAccounts])
  have h_use := r.after_of_onlyChanges
  have h_use_1 := atKeys
  simp_all only [ne_eq, forall_const]
  (grind [])

theorem call_canPay_preserved (r : Call IxOp.refreshLeg) {vault : Pubkey}
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l)
    (settled : ∀ l ∈ sided r.c r.portfolio.key, l.entryK = index (marketAt r.c l.market) l.side) :
    ∀ k, MarketOf r.c r.pid r.dex.key k → CanPay (marketAt r.c k) → CanPay (marketAt r.after k) := by
  intro k
  intro _
  intro _
  have happ : r.Happened := by
    have h_use := h.ready.sane
    simp_all only [call_mine, marketAt, Call.Happened, and_self]
  have rz : ∀ l ∈ r.mine, r.result l = 0 := by
    intro l
    intro _
    rename_i a_2
    have fwd : ¬r.Broke l := none l a_2
    simp_all only [call_mine, marketAt, not_false_eq_true, call_result_eq]
    (grind [call_result_eq, settled_result_zero, call_mine, Call.m, marketAt, refresh_canPay,
        call_acct_not_in_keys])
  have ex :
    (∃ l ∈ positions r.c r.portfolio.key, l.market = k) ∨ k ∉ Exit.keysOf r.c r.portfolio.key :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ Exit.keysOf r.c r.portfolio.key →
          ∃ (l : Rec.Leg), l ∈ positions r.c r.portfolio.key ∧ l.market = x_0 :=
      h.mem_keys
    simp_all only [call_mine, marketAt]
    (grind [Call.m, marketAt, refresh_canPay, call_mine, call_acct_not_in_keys])
  set_option tactic.hygienic false in cases h_case_33 : ex
  · subst h_case_33
    simp_all only [call_mine, marketAt]
    obtain ⟨w, h_1⟩ := h_1
    obtain ⟨left, right⟩ := h_1
    subst right
    (with_reducible
        refine
          ((by simpa [Call.m, marketAt] using @refresh_canPay :
                ∀ (r : PortfolioText.Call IxOp.refreshLeg),
                  r.Happened →
                    ∀ {l : Rec.Leg},
                      l ∈ r.mine →
                        ¬r.Broke l →
                          Positions.CanPay (Rec.Market.readBytes (r.c.acctOrEmpty l.market).data) →
                            r.result l = 0 →
                              r.paid l = r.gain l ∧
                                Positions.CanPay
                                  (Rec.Market.readBytes
                                    ((Attempt.after r).acctOrEmpty l.market).data))
              _ ?_ ?_ ?_ ?_ ?_).2)
    · simp_all only
    · simp_all only [call_mine]
    · simp_all only [not_false_eq_true]
    · simp_all only
    · simp_all only
  · rename_i a a_1
    subst h_case_33
    have fwd : (Attempt.after r).acctOrEmpty k = r.c.acctOrEmpty k :=
      call_acct_not_in_keys r h atKeys ok a h_1
    simp_all only [call_mine, marketAt]

theorem refreshCall_stay_bwd {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (happ : (refreshCall h).Happened) :
    ∀ l' ∈ positions (refreshCall h).after p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis := by
  intro l'
  intro _
  have p_eq : (refreshCall h).portfolio.key = p :=
    by
    have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_portfolio]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have h_use := call_positions_stay_bwd (refreshCall h) happ
  simp_all only

theorem call_status_preserved (r : Call IxOp.refreshLeg) {vault : Pubkey}
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    ∀ k, MarketOf r.c r.pid r.dex.key k → (marketAt r.after k).status = (marketAt r.c k).status := by
  intro k
  intro _
  have happ : r.Happened := by
    have h_use := h.ready.sane
    simp_all only [Call.Happened, and_self]
  have ex :
    (∃ l ∈ positions r.c r.portfolio.key, l.market = k) ∨ k ∉ Exit.keysOf r.c r.portfolio.key :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ Exit.keysOf r.c r.portfolio.key →
          ∃ (l : Rec.Leg), l ∈ positions r.c r.portfolio.key ∧ l.market = x_0 :=
      h.mem_keys
    (grind [call_onlyMoneyMoved_of_mem, onlyMoneyMoved_status_bps, call_acct_not_in_keys, marketAt])
  set_option tactic.hygienic false in cases h_case_7 : ex
  · subst h_case_7
    simp_all only [marketAt]
    obtain ⟨w, h_1⟩ := h_1
    obtain ⟨left, right⟩ := h_1
    subst right
    have fwd : OnlyMoneyMoved (marketAt r.c w.market) (marketAt (Attempt.after r) w.market) :=
      call_onlyMoneyMoved_of_mem r happ none left
    have fwd_1 :
      (marketAt (Attempt.after r) w.market).status = (marketAt r.c w.market).status ∧
        (marketAt (Attempt.after r) w.market).maxFrontBps = (marketAt r.c w.market).maxFrontBps :=
      onlyMoneyMoved_status_bps fwd
    simp_all only [marketAt]
  · rename_i a
    subst h_case_7
    have fwd : (Attempt.after r).acctOrEmpty k = r.c.acctOrEmpty k :=
      call_acct_not_in_keys r h atKeys ok a h_1
    simp_all only [marketAt]

theorem refreshCall_status {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) (none : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l) :
    ∀ k, MarketOf c pid dex k → (marketAt (refreshCall h).after k).status = (marketAt c k).status := by
  intro k
  intro _
  have mk : MarketOf (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key k :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have h_use :=
    call_status_preserved (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok none
  have fwd :
    (marketAt (Attempt.after (refreshCall h)) k).status = (marketAt (refreshCall h).c k).status :=
    h_use k mk
  simp_all only

theorem refreshCall_index {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) (none : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l) :
    ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s := by
  intro k
  intro _
  intro s
  have mk : MarketOf (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key k :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have h_use :=
    call_index_preserved (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok none
  have fwd :
    index (marketAt (Attempt.after (refreshCall h)) k) s = index (marketAt (refreshCall h).c k) s :=
    h_use k mk s
  simp_all only

theorem refreshCall_canPay {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) (none : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l)
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) :
    ∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt (refreshCall h).after k) := by
  intro k
  intro _
  intro _
  have mk : MarketOf (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key k :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid]
  have canK : CanPay (marketAt (refreshCall h).c k) :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have set :
    ∀ l ∈ sided (refreshCall h).c (refreshCall h).portfolio.key,
      l.entryK = index (marketAt (refreshCall h).c l.market) l.side :=
    by
    intro l
    intro _
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_c, refreshCall_portfolio]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have h_use :=
    call_canPay_preserved (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok none set
  have fwd : Positions.CanPay (marketAt (Attempt.after (refreshCall h)) k) := h_use k mk canK
  simp_all only

theorem settled_result_sum_zero {c : Chain} {p : Pubkey}
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) :
    ((positions c p).map (result c)).sum = 0 := by
  have z : ∀ l ∈ positions c p, result c l = 0 :=
    by
    intro l
    intro _
    rename_i a
    have fwd : result c l = 0 := settled_result_zero settled a
    simp_all only
  have h_use := Lent.sum_zero (result c) (positions c p)
  have fwd : (List.map (result c) (positions c p)).sum = 0 := h_use z
  simp_all only [implies_true]

theorem refreshCall_worth {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) (none : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l) :
    (money (refreshCall h).after p : Int) + ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum + ((positions c p).map (result c)).sum := by
  have sane_r : Sane (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key :=
    by
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid]
  have cw :
    (money (refreshCall h).after (refreshCall h).portfolio.key : Int) +
        ((positions (refreshCall h).after (refreshCall h).portfolio.key).map (·.posPnl.toNat)).sum =
      money (refreshCall h).c (refreshCall h).portfolio.key +
          ((positions (refreshCall h).c (refreshCall h).portfolio.key).map (·.posPnl.toNat)).sum +
        ((positions (refreshCall h).c (refreshCall h).portfolio.key).map
            (refreshCall h).result).sum :=
    by
    have fwd :
      HAdd.hAdd (α := Int) ↑(money (Attempt.after (refreshCall h)) (refreshCall h).portfolio.key)
          ↑(List.sum
              (List.map (fun (x : Rec.Leg) => x.posPnl.toNat)
                (positions (Attempt.after (refreshCall h)) (refreshCall h).portfolio.key))) =
        HAdd.hAdd (α := Int) ↑(money (refreshCall h).c (refreshCall h).portfolio.key)
            ↑(List.sum
                (List.map (fun (x : Rec.Leg) => x.posPnl.toNat)
                  (positions (refreshCall h).c (refreshCall h).portfolio.key))) +
          (List.map (refreshCall h).result
              (positions (refreshCall h).c (refreshCall h).portfolio.key)).sum :=
      call_worth (refreshCall h) sane_r ok none
    simp_all only [not_false_eq_true, implies_true, call_worth]
  have p_eq : (refreshCall h).portfolio.key = p :=
    by
    have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_portfolio]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  exact cw

theorem refreshCall_step {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) :
    ∀ m c'', Unsigned pid (refreshCall h).after m c'' → Unsigned pid c (m + 1) c'' := by
  intro m
  intro c''
  intro _
  have sg_eq : (refreshCall h).sg = [] := by simp_all only [refreshCall, Exit.Holder.call]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have pid_eq : (refreshCall h).pid = pid :=
    by
    have fwd : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_pid]
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      Unsigned (refreshCall h).pid (Attempt.after (refreshCall h)) x_0 x_1 →
        Unsigned (refreshCall h).pid (refreshCall h).c (x_0 + 1) x_1 :=
    Exit.of_call Percolator.Core.itself (refreshCall h) sg_eq ok
  simp_all only

theorem refresh_one {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (pays : PaysOwnLosses c p) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ Exit.Legs c' p ∧ UpToDate c' p ∧
      (∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c' pid dex k) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → (marketAt c' k).status = (marketAt c k).status) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
      (money c' p : Int) + ((positions c' p).map (·.posPnl.toNat)).sum =
        money c p + ((positions c p).map (·.posPnl.toNat)).sum + ((positions c p).map (result c)).sum := by
  have ok : (refreshCall h).ok :=
    by
    have fwd : Attempt.ok (refreshCall h) := refreshCall_ok h pays
    simp_all only
  have none : ∀ l ∈ (refreshCall h).mine, ¬(refreshCall h).Broke l :=
    by
    intro l
    intro _
    rename_i a
    apply Not.intro
    intro a_1
    have fwd : ¬(refreshCall h).Broke l := refreshCall_not_broke h pays l a
    simp_all only
  have happ : (refreshCall h).Happened :=
    by
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, Call.Happened, and_self]
  have mv :
    Exit.Ready (refreshCall h).after pid dex vault ∧
      Exit.Move c (refreshCall h).after pid dex p ∧ Exit.Legs (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 :
      List.map (fun (x : AttemptAccount Rec.Market) => x.key) (refreshCall h).markets =
        Exit.keysOf c p :=
      refreshCall_keys h
    have fwd_3 : (refreshCall h).pid = pid := refreshCall_pid h
    have fwd_4 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_5 : Exit.KeepsCounts := @Exit.keepsCounts
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_keys, refreshCall_pid,
      refreshCall_portfolio]
    (grind [Call.isRefresh, Exit.moved, Exit.keepsCounts, refreshCall_c, refreshCall_pid,
        refreshCall_dex, refreshCall_portfolio, refreshCall_keys, refreshCall_step])
  have up : UpToDate (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_1 : PortfolioText.UpToDateAfterwards := @PortfolioThen.upToDateAfterwards
    simp_all only [refreshCall_portfolio, PortfolioText.UpToDateAfterwards, Call.isRefresh]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [PortfolioText.UpToDateAfterwards, Call.isRefresh,
        Proofs.PortfolioThen.upToDateAfterwards, refreshCall_portfolio, refreshCall_step])
  have owes :
    ∀ k,
      LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes (refreshCall h).after pid dex k :=
    by
    intro k
    intro _
    intro _
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_pid]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [Call.isRefresh, Lent.portfolio_owes, refreshCall_c, refreshCall_pid, refreshCall_step])
  have idx :
    ∀ k,
      MarketOf c pid dex k →
        ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s :=
    by
    intro k
    intro _
    intro s
    simp_all only [not_false_eq_true, implies_true, refreshCall_index]
  have st :
    ∀ k, MarketOf c pid dex k → (marketAt (refreshCall h).after k).status = (marketAt c k).status :=
    by
    intro k
    intro _
    simp_all only [not_false_eq_true, implies_true, refreshCall_status]
  have stay1 :
    ∀ l ∈ sided c p,
      ∃ l' ∈ positions (refreshCall h).after p,
        l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro l
    intro _
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_c, refreshCall_portfolio]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [call_positions_stay_fwd, refreshCall_c, refreshCall_portfolio, refreshCall_step])
  have stay2 :
    ∀ l' ∈ positions (refreshCall h).after p,
      ∃ l ∈ positions c p,
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro l'
    intro _
    rename_i a
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      refreshCall_stay_bwd h happ l' a
    simp_all only
  have worth :
    (money (refreshCall h).after p : Int) +
        ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum +
        ((positions c p).map (result c)).sum :=
    by simp_all only [not_false_eq_true, implies_true, refreshCall_worth]
  obtain ⟨left, right⟩ := mv
  obtain ⟨left_1, right⟩ := right
  (grind [refreshCall_step])

theorem refresh_settled {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side)
    (can : ∀ l ∈ positions c p, CanPay (marketAt c l.market)) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ UpToDate c' p ∧
      (∀ l' ∈ positions c' p, l'.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt c' k)) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) := by
  have pays : PaysOwnLosses c p :=
    by
    have fwd : PaysOwnLosses c p := settled_paysOwnLosses settled
    simp_all only
  have ok : (refreshCall h).ok :=
    by
    have fwd : Attempt.ok (refreshCall h) := refreshCall_ok h pays
    simp_all only
  have none : ∀ l ∈ (refreshCall h).mine, ¬(refreshCall h).Broke l :=
    by
    intro l
    intro _
    rename_i a
    apply Not.intro
    intro a_1
    have fwd : ¬(refreshCall h).Broke l := refreshCall_not_broke h pays l a
    simp_all only
  have happ : (refreshCall h).Happened :=
    by
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, Call.Happened, and_self]
  have mv :
    Exit.Ready (refreshCall h).after pid dex vault ∧
      Exit.Move c (refreshCall h).after pid dex p ∧ Exit.Legs (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 :
      List.map (fun (x : AttemptAccount Rec.Market) => x.key) (refreshCall h).markets =
        Exit.keysOf c p :=
      refreshCall_keys h
    have fwd_3 : (refreshCall h).pid = pid := refreshCall_pid h
    have fwd_4 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_5 : Exit.KeepsCounts := @Exit.keepsCounts
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_keys, refreshCall_pid,
      refreshCall_portfolio]
    (grind [Call.isRefresh, Exit.moved, Exit.keepsCounts, refreshCall_c, refreshCall_pid,
        refreshCall_dex, refreshCall_portfolio, refreshCall_keys, refreshCall_step])
  have up : UpToDate (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_1 : PortfolioText.UpToDateAfterwards := @PortfolioThen.upToDateAfterwards
    simp_all only [refreshCall_portfolio, PortfolioText.UpToDateAfterwards, Call.isRefresh]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [PortfolioText.UpToDateAfterwards, Call.isRefresh,
        Proofs.PortfolioThen.upToDateAfterwards, refreshCall_portfolio, refreshCall_step])
  have zero : ∀ l' ∈ positions (refreshCall h).after p, l'.posPnl = 0 :=
    by
    intro l'
    intro _
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [call_mine, refreshCall_c, refreshCall_portfolio]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [call_posPnl_zero, call_mine, Call.m, refreshCall_c, refreshCall_portfolio,
        refreshCall_step])
  have w :
    (money (refreshCall h).after p : Int) +
        ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum +
        ((positions c p).map (result c)).sum :=
    by simp_all only [not_false_eq_true, implies_true, refreshCall_worth]
  have z1 : ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum = 0 := by
    simp_all only [UInt64.toNat_zero, implies_true, nat_sum_zero, Int.cast_ofNat_Int, Int.add_zero]
  have z2 : ((positions c p).map (result c)).sum = 0 :=
    by
    have fwd : (List.map (result c) (positions c p)).sum = 0 := settled_result_sum_zero settled
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, implies_true, settled_result_sum_zero]
  have moneyEq : (money (refreshCall h).after p : Int) = worthNow c p :=
    by
    have fwd :
      worthNow c p =
        HAdd.hAdd (α := Int) ↑(money c p)
          ↑(List.sum (List.map (fun (x : Rec.Leg) => x.posPnl.toNat) (positions c p))) :=
      settled_worthNow_eq settled
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, implies_true, settled_worthNow_eq]
  have idx :
    ∀ k,
      MarketOf c pid dex k →
        ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s :=
    by
    intro k
    intro _
    intro s
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, not_false_eq_true, implies_true,
      refreshCall_index]
  have canPres :
    ∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt (refreshCall h).after k) :=
    by
    intro k
    intro _
    intro _
    simp_all only [Int.cast_ofNat_Int, Int.add_zero]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [refreshCall_canPay, refreshCall_step])
  have stay1 :
    ∀ l ∈ sided c p,
      ∃ l' ∈ positions (refreshCall h).after p,
        l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro l
    intro _
    rename_i a
    have fwd : l.entryK = index (marketAt c l.market) l.side := settled l a
    have fwd_1 : (refreshCall h).c = c := refreshCall_c h
    have fwd_2 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, refreshCall_c, refreshCall_portfolio]
    have fwd : l.entryK = index (marketAt c l.market) l.side := settled l a
    simp_all only
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [call_positions_stay_fwd, refreshCall_c, refreshCall_portfolio, refreshCall_step])
  have stay2 :
    ∀ l' ∈ positions (refreshCall h).after p,
      ∃ l ∈ positions c p,
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro l'
    intro _
    rename_i a
    have fwd : l'.posPnl = 0 := zero l' a
    simp_all only [Int.cast_ofNat_Int, Int.add_zero]
    have fwd : l'.posPnl = 0 := zero l' a
    simp_all only
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      refreshCall_stay_bwd h happ l' a
    simp_all only
  simp_all only [Int.cast_ofNat_Int, Int.add_zero]
  obtain ⟨left, right⟩ := mv
  obtain ⟨left_1, right⟩ := right
  (grind [refreshCall_step])

end Percolator.Core.Proofs.CrossMarginFull
