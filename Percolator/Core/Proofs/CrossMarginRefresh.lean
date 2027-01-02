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
      l'.market = l.market ∧ l'.side = l.side ∧ l'.qty = l.qty ∧ l'.factor = l.factor := by
  intro l inside
  obtain ⟨position, side⟩ := List.mem_filter.mp inside
  have mem : l ∈ r.mine := by
    rw [call_mine]
    exact position
  have notDone : ¬ r.Done l := fun done => (of_decide_eq_true side) done.1
  obtain ⟨l', in', now⟩ := t.forth mem (refresh_not_goes r (none l mem)) notDone
  refine ⟨l', call_mine_after r ▸ in', ?_⟩
  rw [now.same]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem call_positions_stay_bwd_of (r : Call IxOp.refreshLeg)
    {L A : List Rec.Leg} (t : Proofs.PortfolioThen.Table r L A) :
    ∀ l' ∈ positions r.after r.portfolio.key, ∃ l ∈ positions r.c r.portfolio.key,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.qty = l'.qty ∧
      l.factor = l'.factor := by
  intro l' inside
  obtain ⟨l, mem, -, -, now⟩ := t.back (call_mine_after r ▸ inside : l' ∈ r.mine')
  refine ⟨l, call_mine r ▸ mem, ?_⟩
  rw [now.same]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem call_positions_stay_fwd (r : Call IxOp.refreshLeg) (happ : r.Happened) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    ∀ l ∈ sided r.c r.portfolio.key, ∃ l' ∈ positions r.after r.portfolio.key,
      l'.market = l.market ∧ l'.side = l.side ∧ l'.qty = l.qty ∧ l'.factor = l.factor := by
  obtain ⟨table, h⟩ := table_pair r happ
  exact call_positions_stay_fwd_of r none h

theorem call_positions_stay_bwd (r : Call IxOp.refreshLeg) (happ : r.Happened) :
    ∀ l' ∈ positions r.after r.portfolio.key, ∃ l ∈ positions r.c r.portfolio.key,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.qty = l'.qty ∧
      l.factor = l'.factor := by
  obtain ⟨table, h⟩ := table_pair r happ
  exact call_positions_stay_bwd_of r h

theorem call_result_eq {c : Chain} (r : Call IxOp.refreshLeg) (atC : r.c = c) (l : Rec.Leg) :
    r.result l = result c l := by
  subst atC
  simp_all only [Call.result, Call.m, result]

theorem settled_result_zero {c : Chain} {p : Pubkey}
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side)
    {l : Rec.Leg} (hl : l ∈ positions c p) : result c l = 0 := by
  unfold result PortfolioText.resultOf
  by_cases flat : l.side = SIDE_FLAT
  · rw [ite_eq_left flat]
  rw [ite_eq_right flat]
  have same := settled l (List.mem_filter.mpr ⟨hl, decide_eq_true flat⟩)
  have still : moved l (index (marketAt c l.market) l.side) = 0 := by
    unfold moved
    rw [← same, Int.sub_self, Int.zero_mul, Int.zero_ediv]
    rfl
  dsimp only
  rw [still, Int.mul_zero, Int.zero_ediv]
  omega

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

theorem funds_after_paid {m m' : Rec.Market} {paid : Nat}
    (le : paid ≤ funds m)
    (hpool : m'.realizedPool.toNat = m.realizedPool.toNat - paid)
    (hins : m'.crossMarginBuffer.toNat + (paid - m.realizedPool.toNat) = m.crossMarginBuffer.toNat)
    (hfront : m'.crossMarginLent.toNat = m.crossMarginLent.toNat + (paid - m.realizedPool.toNat))
    (hbps : m'.maxFrontBps = m.maxFrontBps) (young : m'.newMoney = m.newMoney) :
    funds m' = funds m - paid := by
  have hsum : m'.crossMarginBuffer.toNat + m'.crossMarginLent.toNat =
      m.crossMarginBuffer.toNat + m.crossMarginLent.toNat :=
    by
    simp_all only [funds, counted, inBuffer]
    (omega)
  simp_all only [funds, counted, inBuffer]
  (omega)

theorem onlyMoneyMoved_status_bps {m m' : Rec.Market} (h : OnlyMoneyMoved m m') :
    m'.status = m.status ∧ m'.maxFrontBps = m.maxFrontBps ∧ m'.newMoney = m.newMoney := by
  (grind [OnlyMoneyMoved])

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

/-! ### A refresh of settled positions pays gains only, and nobody else's gain becomes payable by it -/

/-- A market after `paid` was paid from it: its pool, what it owes and what it can pay are each that much less. -/
theorem payable_stays {m m' : Rec.Market} {paid gain other : Nat} (paid_is : paid = payable m m.totalPosPnl.toNat gain)
    (booked : gain ≤ m.totalPosPnl.toNat) (status : m'.status = m.status) (money : funds m' = funds m - paid)
    (pool : m'.realizedPool.toNat = m.realizedPool.toNat - paid)
    (owed : m'.totalPosPnl.toNat = m.totalPosPnl.toNat - paid)
    (nothing : payable m m.totalPosPnl.toNat other = 0) : payable m' m'.totalPosPnl.toNat other = 0 := by
  have held : m.realizedPool.toNat ≤ funds m := by
    unfold funds
    omega
  unfold payable at paid_is nothing ⊢
  rw [status]
  by_cases active : m.status = STATUS_ACTIVE
  rotate_left
  · rw [ite_eq_left active]
  rw [ite_eq_right (not_not_intro active)] at paid_is nothing ⊢
  have small : paid ≤ funds m := by
    split at paid_is <;> omega
  split at nothing
  · rw [ite_eq_left (by omega)]
    exact nothing
  · rw [ite_eq_right (by omega)]
    omega

/-- What a refresh of settled positions pays is what is payable of the booked gain. -/
theorem settled_paid (r : Call IxOp.refreshLeg) (happ : r.Happened) {l : Rec.Leg} (member : l ∈ r.mine)
    (none : r.result l = 0) :
    r.paid l = payable (r.m l) (r.m l).totalPosPnl.toNat l.posPnl.toNat ∧ r.gain l = l.posPnl.toNat ∧ r.loss l = 0 ∧
      l.posPnl.toNat ≤ (r.m l).totalPosPnl.toNat := by
  have owed : l.posPnl.toNat ≤ (r.m l).totalPosPnl.toNat :=
    (Proofs.PortfolioMoney.held happ.2 (Proofs.PortfolioThen.is_portfolio (.inl rfl) happ) member).1
  have gl := gain_loss_of_result_zero r l none
  refine ⟨?_, gl.1, gl.2, owed⟩
  change payable (r.m l) ((r.m l).totalPosPnl.toNat - l.posPnl.toNat + r.gain l) (r.gain l) = _
  rw [gl.1, Nat.sub_add_cancel owed]

/-- The market of a position that a refresh of settled positions settles. -/
theorem refresh_payable (r : Call IxOp.refreshLeg) (happ : r.Happened) {l : Rec.Leg} (member : l ∈ r.mine)
    (fine : ¬ r.Broke l) (none : r.result l = 0) {other : Nat}
    (nothing : payable (r.m l) (r.m l).totalPosPnl.toNat other = 0) :
    payable (marketAt r.after l.market) (marketAt r.after l.market).totalPosPnl.toNat other = 0 := by
  obtain ⟨paid, gain, loss, owed⟩ := settled_paid r happ member none
  have same_paid : Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) = r.paid l :=
    (Proofs.PortfolioMoney.same r happ.2 (Proofs.PortfolioThen.is_portfolio (.inl rfl) happ) member).paid
  have same_gain : Proofs.Portfolio.gainOf (Proofs.PortfolioMoney.at_ r l) = r.gain l :=
    Proofs.PortfolioMoney.gain_eq r l
  obtain ⟨pool, buffer, lent, sum⟩ := refresh_each_pool r happ member loss
  rw [same_paid] at pool buffer lent sum
  rw [same_gain, gain] at sum
  obtain ⟨status, bps, new⟩ := onlyMoneyMoved_status_bps
    (Proofs.PortfolioMoney.onlyMoneyMoves (.inl rfl) happ member (refresh_not_goes r fine))
  have small : r.paid l ≤ funds (r.m l) := by
    have held : (r.m l).realizedPool.toNat ≤ funds (r.m l) := by
      unfold funds
      omega
    rw [paid]
    unfold payable
    split
    · omega
    split <;> omega
  exact payable_stays paid owed status (funds_after_paid small pool buffer lent bps new) pool (by omega) nothing

theorem refreshCall_holder {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    Exit.Holder (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key vault (refreshCall h).portfolio.key := by
  have fwd : (refreshCall h).c = c := refreshCall_c h
  have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
  have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
  have fwd_3 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
  simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, refreshCall_portfolio]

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

theorem refreshCall_stay_bwd {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (happ : (refreshCall h).Happened) :
    ∀ l' ∈ positions (refreshCall h).after p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.qty = l'.qty ∧
      l.factor = l'.factor := by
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
        (marketAt (Attempt.after r) w.market).maxFrontBps = (marketAt r.c w.market).maxFrontBps ∧
        (marketAt (Attempt.after r) w.market).newMoney = (marketAt r.c w.market).newMoney :=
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

theorem int_sum_zero {α : Type} (f : α → Int) : ∀ ls : List α, (∀ a ∈ ls, f a = 0) → (ls.map f).sum = 0
  | [], _ => rfl
  | a :: ls, h => by
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      int_sum_zero f ls (fun x m => h x (List.mem_cons_of_mem _ m))]
    rfl

theorem settled_result_sum_zero {c : Chain} {p : Pubkey}
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) :
    ((positions c p).map (result c)).sum = 0 :=
  int_sum_zero _ _ fun _ a => settled_result_zero settled a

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

/-- **One refresh of a portfolio with every position settled.** It is up to date, its money and booked gains are what it
is worth, and in every market a gain that could not be paid still cannot. -/
theorem refresh_settled {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ UpToDate c' p ∧
      (money c' p + ((positions c' p).map (·.posPnl.toNat)).sum : Int) = worthNow c p ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c' k)) ∧
      (∀ k, MarketOf c pid dex k → ∀ other,
        payable (marketAt c k) (marketAt c k).totalPosPnl.toNat other = 0 →
        payable (marketAt c' k) (marketAt c' k).totalPosPnl.toNat other = 0) ∧
      (∀ k, LossesFit c pid dex k → ∀ w, Lent.Owes c pid dex k w → Lent.Owes c' pid dex k w) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.qty = l.qty ∧
        l'.factor = l.factor) ∧
      (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.qty = l'.qty ∧ l.factor = l'.factor) := by
  have pays : PaysOwnLosses c p := settled_paysOwnLosses settled
  have ok : (refreshCall h).ok := refreshCall_ok h pays
  have none : ∀ l ∈ (refreshCall h).mine, ¬(refreshCall h).Broke l := fun l m => refreshCall_not_broke h pays l m
  have happ : (refreshCall h).Happened := by
    refine ⟨ok, ?_⟩
    rw [refreshCall_c, refreshCall_pid, refreshCall_dex]
    exact h.ready.sane
  have mv := Exit.moved Exit.keepsCounts h (refreshCall h) (.inl rfl) ok (refreshCall_c h) (refreshCall_pid h)
    (refreshCall_dex h) (refreshCall_portfolio h) (refreshCall_keys h) (.inl rfl)
  have up : UpToDate (refreshCall h).after p := by
    have now := Proofs.PortfolioThen.upToDateAfterwards (refreshCall h) (.inl rfl) happ
    rwa [refreshCall_portfolio] at now
  have worth : (money (refreshCall h).after p + ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum : Int) =
      worthNow c p := by
    rw [refreshCall_worth h ok none, settled_result_sum_zero settled, settled_worthNow_eq settled, Int.add_zero]
  have money_only : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt (refreshCall h).after k) := by
    intro k market
    by_cases mine : ∃ l ∈ positions c p, l.market = k
    · obtain ⟨l, inside, rfl⟩ := mine
      have mem : l ∈ (refreshCall h).mine := by
        rw [call_mine, refreshCall_c, refreshCall_portfolio]
        exact inside
      have moved := call_onlyMoneyMoved_of_mem (refreshCall h) happ none mem
      rwa [refreshCall_c] at moved
    · have notKey : k ∉ Exit.keysOf c p := fun key => mine (h.mem_keys key)
      have unchanged : (refreshCall h).after.acctOrEmpty k = (refreshCall h).c.acctOrEmpty k :=
        call_acct_not_in_keys (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok
          (by rw [refreshCall_c, refreshCall_pid, refreshCall_dex]; exact market)
          (by rw [refreshCall_c, refreshCall_portfolio]; exact notKey)
      have sameMarket : marketAt (refreshCall h).after k = marketAt c k := by
        unfold marketAt
        rw [unchanged, refreshCall_c]
      rw [sameMarket]
      rfl
  refine ⟨_, refreshCall_step h ok, mv.1, mv.2.1, up, worth, refreshCall_index h ok none, money_only,
    fun k market other nothing => ?_, fun k fits w owes => ?_, ?_, refreshCall_stay_bwd h happ⟩
  · by_cases mine : ∃ l ∈ positions c p, l.market = k
    · obtain ⟨l, inside, rfl⟩ := mine
      have mem : l ∈ (refreshCall h).mine := by
        rw [call_mine, refreshCall_c, refreshCall_portfolio]
        exact inside
      have same : (refreshCall h).m l = marketAt c l.market := by
        unfold Call.m
        rw [refreshCall_c]
      have unbooked : (refreshCall h).result l = 0 := by
        rw [call_result_eq (refreshCall h) (refreshCall_c h)]
        exact settled_result_zero settled inside
      have := refresh_payable (refreshCall h) happ mem (none l mem) unbooked (other := other) (same ▸ nothing)
      exact this
    · have notKey : k ∉ Exit.keysOf c p := fun key => mine (h.mem_keys key)
      have unchanged : (refreshCall h).after.acctOrEmpty k = (refreshCall h).c.acctOrEmpty k :=
        call_acct_not_in_keys (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok
          (by rw [refreshCall_c, refreshCall_pid, refreshCall_dex]; exact market)
          (by rw [refreshCall_c, refreshCall_portfolio]; exact notKey)
      have sameMarket : marketAt (refreshCall h).after k = marketAt c k := by
        unfold marketAt
        rw [unchanged, refreshCall_c]
      rw [sameMarket]
      exact nothing
  · have := Lent.refresh_owes (refreshCall h) happ dex k (w := w)
      (by rw [refreshCall_c, refreshCall_pid]; exact h.ready.sane)
      (by rw [refreshCall_c, refreshCall_pid]; exact fits)
      (by rw [refreshCall_c, refreshCall_pid]; exact owes)
    rwa [refreshCall_pid] at this
  · have fine : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l := none
    have fwd := call_positions_stay_fwd (refreshCall h) happ fine
    rwa [refreshCall_c, refreshCall_portfolio] at fwd

end Percolator.Core.Proofs.CrossMarginFull
