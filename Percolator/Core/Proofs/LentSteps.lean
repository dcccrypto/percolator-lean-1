import Percolator.Core.Proofs.LentHandler
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.LentPrice
import Percolator.Core.Proofs.LentPortfolio

/-!
# `LentCrossMarginBufferComesBack` (4b of the headline page): every row of the table keeps the balance

Op 12 keeps it up to the debt that it leaves unpaid, so along a history the unpaid debts `X` of the page `BooksClose`
come on top of the ROUNDING WON. A debt ends the market, so 4b, about an active market, does without `X`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Books
open Percolator.Core.Proofs.Never (path_append quiet_other quiet_reap quiet_time Quiet)

theorem initDex_lent : LentOpStep IxOp.initDex :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes =>
    initDex_owes { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm } ok dex k owes

theorem createMarket_lent : LentOpStep IxOp.createMarket :=
  of_handler Percolator.Core.itself fun d ok dex k _ sane start _ _ owes =>
    createMarket_owes { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm } ok dex k
      (sane dex) start owes

theorem deposit_lent (kind : Audit.PayIn.Goal) :
    LentOpStep kind.op :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes =>
    payIn_owes (kind := kind) { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm } ok dex k owes

theorem potPayout_lent (pot : Audit.PotPayout.Pot) : LentOpStep pot.op :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes =>
    potPayout_owes (pot := pot) { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm } ok dex k
      owes

theorem withdraw_lent : LentOpStep IxOp.withdrawCollateral :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes =>
    withdraw_owes { d with enough := Proofs.Withdraw.atLeast d ok } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem newPfl_lent : LentOpStep IxOp.initPortfolio :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact newPfl_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem windDown_lent : LentOpStep IxOp.startWindDown :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact windDown_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem matcher_lent : LentOpStep IxOp.setPortfolioMatcher :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact matcher_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closePortfolio_lent : LentOpStep IxOp.closeAccount :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closePortfolio_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit in
theorem closeEmptied_lent : LentOpStep IxOp.closeEmptied :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeEmptied_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closeMarket_lent : LentOpStep IxOp.closeMarket :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeMarket_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem resolve_lent : LentOpStep IxOp.resolveMarket :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact resolve_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem claim_lent : LentOpStep IxOp.claimResolved :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact claim_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

theorem clear_lent : LentOpStep IxOp.clearDeadLeg :=
  of_handler Percolator.Core.itself fun d ok dex k _ sane _ _ _ owes =>
    clear_owes { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm } ⟨ok, sane _⟩ dex k owes

private theorem pos_of_sum : ∀ {L : List Nat}, 0 < L.sum → ∃ x ∈ L, 0 < x
  | [], more => absurd more (by decide)
  | a :: L, more => by
    rw [List.sum_cons] at more
    by_cases here : 0 < a
    · exact ⟨a, List.mem_cons_self, here⟩
    · obtain ⟨x, inside, pos⟩ := pos_of_sum (L := L) (by omega)
      exact ⟨x, List.mem_cons_of_mem _ inside, pos⟩

/-- Who owes a debt in market `k`. -/
theorem debtor {op : UInt8} (r : PortfolioText.Call op) {k : Pubkey} (some : 0 < debt r.c r.portfolio.key k) :
    ∃ l ∈ r.mine, l.market = k ∧ (r.m l).bankruptcyBuffer.toNat < r.missing l := by
  obtain ⟨n, inside, pos⟩ := pos_of_sum some
  obtain ⟨l, member, rfl⟩ := List.mem_map.mp inside
  obtain ⟨mine, at_⟩ := List.mem_filter.mp member
  obtain rfl : l.market = k := of_decide_eq_true at_
  change 0 < r.missing l - (r.m l).bankruptcyBuffer.toNat at pos
  exact ⟨l, mine, rfl, by omega⟩

/-- A refresh is refused when something would stay unpaid. -/
theorem refresh_owes (r : PortfolioText.Call IxOp.refreshLeg) (h : r.Happened) (dex k : Pubkey) {w : Rat}
    (sane : Sane r.c r.pid dex) (fits : LossesFit r.c r.pid dex k) (owes : Owes r.c r.pid dex k w) :
    Owes r.after r.pid dex k w := by
  have none : debt r.c r.portfolio.key k = 0 := Nat.eq_zero_of_not_pos fun some => by
    obtain ⟨l, mine, -, short⟩ := debtor r some
    exact PortfolioMoney.brokeIsRefused r rfl h l mine (Nat.lt_of_le_of_lt (Nat.zero_le _) short)
  have after := portfolio_owes r (.inl rfl) h dex k sane fits owes
  rw [none] at after
  exact after.more (by simp [Rat.add_zero])

theorem refresh_lent : LentOpStep IxOp.refreshLeg :=
  of_handler Percolator.Core.itself fun d ok dex k _ sane _ _ fits owes =>
    refresh_owes { d with enough := Proofs.PortfolioRan.refresh_count ok } ⟨ok, sane _⟩ dex k (sane dex) fits owes

/-- **Op 12** is the only one that leaves a debt. -/
theorem close_entry {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {metas sg data calls} {w : Rat}
    (entry : dep.entrypoint = Percolator.Core.program) (sane : ∀ x, Sane c dep.progId x)
    (sane' : ∀ x, Sane c' dep.progId x) (fits : LossesFit c dep.progId dex k)
    (byte : byteArrayRead data 0 = IxOp.liquidate) (step : EntryStep dep c (.ours metas sg data calls) c')
    (owes : Owes c dep.progId dex k w) :
    Owes c' dep.progId dex k (w + newDebt k c (.ours metas sg data calls)) ∧
    (MarketOf c' dep.progId dex k → newDebt k c (.ours metas sg data calls) ≠ 0 →
      (marketAt c' k).status = STATUS_WINDDOWN) := by
  refine Pays.of_call Percolator.Core.itself (Q := fun b => (∀ x, Sane b dep.progId x) →
    Owes b dep.progId dex k (w + newDebt k c (.ours metas sg data calls)) ∧
    (MarketOf b dep.progId dex k → newDebt k c (.ours metas sg data calls) ≠ 0 →
      (marketAt b k).status = STATUS_WINDDOWN)) entry byte step (fun d ok pid same passed _ saneAfter => ?_) sane'
  let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
  have pS : r.pid = dep.progId := pid
  have cS : r.c = c := same
  have h : r.Happened := ⟨ok, by rw [pS, cS]; exact sane _⟩
  have two : 2 ≤ r.metas.length := r.enough
  have key : metas[1]? = some (r.metas[1]'two) := by
    rw [← passed]
    exact List.getElem?_eq_getElem two
  have listed : newDebt k c (.ours metas sg data calls) = debt r.c r.portfolio.key k := by
    simp only [newDebt, byte, key, ↓reduceIte, Option.elim_some, cS]
    rfl
  rw [listed]
  have after : r.after = removeEmptied r.c r.committed := d.after_eq ok
  refine ⟨?_, fun is some => ?_⟩
  · have owed := portfolio_owes r (.inr rfl) h dex k (by rw [pS, cS]; exact sane _) (by rw [pS, cS]; exact fits)
      (by rw [pS, cS]; exact owes)
    rw [after, pS] at owed
    exact owes_committed (saneAfter dex) owed
  · obtain ⟨l, mine, rfl, short⟩ := debtor r (Nat.pos_of_ne_zero some)
    have broke : r.Broke l := Nat.lt_of_le_of_lt (Nat.zero_le _) short
    have spent : ¬ r.Spent l := fun s => by
      have := s.2.1.2.1
      omega
    have buffer := (PortfolioMoney.marketMoney r (.inr rfl) h l mine).2.2.2.1 spent
    have empty : (marketAt r.after l.market).bankruptcyBuffer = 0 := UInt64.toNat_inj.mp (by
      change _ = 0
      omega)
    have view : marketAt d.committed l.market = marketAt r.after l.market := by
      unfold marketAt
      rw [after]
      rw [show d.committed.acctOrEmpty l.market = _ from committed_acct (c := r.c) (saneAfter dex) (.inl is)]
      rfl
    rw [view]
    exact (PortfolioMoney.othersInTheMarket r rfl h l mine (.inl ⟨rfl, broke⟩)).2.2.2.2.1.mpr (.inr empty)

/-- One for each row of the table but the price update and Op 12. A new row makes this fail until it has its own. -/
theorem lentOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, op ≠ IxOp.updateOracle →
    op ≠ IxOp.liquidate → LentOpStep op := by
  intro op listed other another
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact initDex_lent
  · exact createMarket_lent
  · exact absurd rfl other
  · exact newPfl_lent
  · exact deposit_lent .portfolio
  · exact withdraw_lent
  · exact deposit_lent .crossMarginBuffer
  · exact potPayout_lent .crossMarginBuffer
  · exact refresh_lent
  · exact TradeSignedAttempts.laterRows.lent
  · exact absurd rfl another
  · exact clear_lent
  · exact windDown_lent
  · exact TakeoverAttempts.laterRows.lent
  · exact resolve_lent
  · exact claim_lent
  · exact closePortfolio_lent
  · exact potPayout_lent .reward
  · exact matcher_lent
  · exact TradeWithMatcherAttempts.laterRows.lent
  · exact deposit_lent .bankruptcyBuffer
  · exact potPayout_lent .bankruptcyBuffer
  · exact closeMarket_lent
  · exact closeEmptied_lent

/-! ## The history -/

/-- A price update adds to the ROUNDING WON what was won in it. -/
theorem price_entry {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {metas sg data calls} {ps : List Pubkey}
    {w : Rat} (entry : dep.entrypoint = Percolator.Core.program) (sane : ∀ x, Sane c dep.progId x)
    (sane' : ∀ x, Sane c' dep.progId x) (byte : byteArrayRead data 0 = IxOp.updateOracle)
    (step : EntryStep dep c (.ours metas sg data calls) c') (once : ps.Nodup)
    (covers : ∀ p, PortfolioOf c dep.progId dex p → (∃ l ∈ positions c p, l.market = k) → p ∈ ps)
    (owes : Owes c dep.progId dex k w) (market : MarketOf c' dep.progId dex k) :
    Owes c' dep.progId dex k (w + if UpdatesPrice k (.ours metas sg data calls) then
      gained c c' dep.progId dex k ps else 0) := by
  refine Pays.of_call (op := IxOp.updateOracle) (run := Percolator.Core.program) (fun _ _ _ _ _ _ _ _ _ _ => rfl) (Q := fun b => (∀ x, Sane b dep.progId x) →
    MarketOf b dep.progId dex k → Owes b dep.progId dex k (w + if UpdatesPrice k (.ours metas sg data calls) then
      gained c b dep.progId dex k ps else 0)) entry byte step (fun d ok pid same ms _ => ?_) sane' market
  intro saneAfter marketAfter
  obtain ⟨_, _, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Cranks.routes_price ok
  have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
  let call : Audit.Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have after : call.after = removeEmptied c d.committed := by
    rw [← same]
    exact d.after_eq ok
  have cS : call.c = c := same
  have pS : call.pid = dep.progId := pid
  have saneCall : Sane call.c call.pid dex := by
    rw [cS, pS]
    exact sane dex
  have coversCall : ∀ p, PortfolioOf call.c call.pid dex p → (∃ l ∈ positions call.c p, l.market = k) → p ∈ ps := by
    rw [cS, pS]
    exact covers
  have owesCall : Owes call.c call.pid dex k w := by
    rw [cS, pS]
    exact owes
  have first := price_owes call done dex k saneCall ps once coversCall owesCall
  rw [after, show call.pid = dep.progId from pid, show call.c = c from same] at first
  have now : gained c (removeEmptied c d.committed) dep.progId dex k ps = gained c d.committed dep.progId dex k ps := by
    unfold gained
    rw [funext (unrounded_committed (c := c) (saneAfter dex) marketAfter)]
  have counted : (if UpdatesPrice k (.ours metas sg data calls) then gained c d.committed dep.progId dex k ps else 0) =
      gained c d.committed dep.progId dex k ps := by
    split
    · rfl
    next no =>
    have named : ∃ m ∈ metas, m.key = call.mkt.key := by
      rw [← ms]
      exact ⟨_, List.getElem_mem _, rfl⟩
    have other : k ≠ call.mkt.key := fun e => no (by
      obtain ⟨m, inMetas, isKey⟩ := named
      exact decide_eq_true ⟨byte, m, inMetas, isKey.trans e.symm⟩)
    have zero := gained_other call done dex other ps
    rw [after, show call.pid = dep.progId from pid, show call.c = c from same, now] at zero
    exact zero.symm
  rw [counted]
  exact owes_committed (saneAfter dex) (now ▸ first)

/-- Nobody has units in a market that counts no open position or is resolved: nothing is left to book or to win. -/
theorem nobody {c : Chain} {pid dex k p : Pubkey} (sane : Sane c pid dex) (is : MarketOf c pid dex k)
    (over : (marketAt c k).activeLegs = 0 ∨ (marketAt c k).status = STATUS_RESOLVED) (isP : PortfolioOf c pid dex p) :
    due c p k = 0 ∧ unrounded c pid dex k p = 0 := by
  have zero : due c p k = 0 := due_settled fun l inside here => by
    obtain ⟨there, units_⟩ := List.mem_filter.mp inside
    have units_ : l.side ≠ SIDE_FLAT := of_decide_eq_true units_
    rcases over with none | ended
    · let one (l : Rec.Leg) : Nat := if l.side = SIDE_FLAT then 0 else 1
      have count : heldIn c [p] k one ≤ (marketAt c k).activeLegs.toNat :=
        (sane.1 [p] (by simp) (fun q m => List.mem_singleton.mp m ▸ isP) k is).2.2.2.2.2
      have mine : one l ≤ (((positions c p).filter (·.market = k)).map one).sum :=
        PortfolioMoney.le_sum (List.mem_filter.mpr ⟨there, decide_eq_true here⟩)
      have same : heldIn c [p] k one = (((positions c p).filter (·.market = k)).map one).sum + 0 := rfl
      have some : one l = 1 := ite_eq_right units_
      rw [same, none] at count
      have zero : (0 : UInt64).toNat = 0 := rfl
      omega
    · exact absurd (here ▸ ended) (((sane.2.1 p isP).2.2.2 l there).2.2.2.2.2.2.1 units_)
  exact ⟨zero, (unrounded_due k isP fun l member => ((sane.2.1 p isP).2.2.2 l member).2.2.2.2.1.1).trans zero⟩

/-- What a history with unpaid debts `X` and ROUNDING WON `w` keeps. Before the end the money of the market covers what
is not booked, up to both. Afterwards the ratio lacks at most both. -/
structure Kept (dep : Deployment) (dex k : Pubkey) (c : Chain) (w : Rat) (X : Nat) : Prop where
  reached : Reached Percolator.Core.program dep c
  zero : ¬ MarketOf c dep.progId dex k → w = 0 ∧ X = 0
  active : MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_ACTIVE → X = 0
  owes : Owes c dep.progId dex k (X + w)
  ratio : MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_RESOLVED →
    (marketAt c k).totalPosPnl ≤ (marketAt c k).resolvedDen ∧
    ((marketAt c k).resolvedDen.toNat : Rat) ≤ (marketAt c k).resolvedNum.toNat + max (X + w) 0

private theorem kept_quiet {dep : Deployment} {dex k : Pubkey} {a b : Chain} {w : Rat} {X : Nat}
    (quiet : Quiet dep.progId a b) (reached : Reached Percolator.Core.program dep b) (kept : Kept dep dex k a w X) :
    Kept dep dex k b w X := by
  have sane := (Never.reached_sane Never.opsStep kept.reached).2 dex
  refine ⟨reached, fun none => kept.zero fun is => none (quiet_market quiet sane is), fun is active => ?_,
    owes_quiet quiet sane kept.owes, fun is ended => ?_⟩
  · obtain ⟨was, same⟩ := quiet_back quiet is
    exact kept.active was (same ▸ active)
  · obtain ⟨was, same⟩ := quiet_back quiet is
    exact same ▸ kept.ratio was (same ▸ ended)

/-- The money of the balance when nobody has units any more: what the market lacks is lent or owed. -/
theorem nothing_open {c : Chain} {pid dex k : Pubkey} {w : Rat} (sane : Sane c pid dex) (is : MarketOf c pid dex k)
    (none : (marketAt c k).activeLegs = 0) (bal : Balanced c pid dex k w) :
    ((marketAt c k).crossMarginLent.toNat + (marketAt c k).totalPosPnl.toNat : Rat) ≤
      (marketAt c k).realizedPool.toNat + w := by
  obtain ⟨ps, -, all, -, le⟩ := bal
  rw [show dues c ps k = 0 from sum_zero _ _ fun p m => (nobody sane is (.inl none) (all p m)).1] at le
  unfold room at le
  rw [Rat.intCast_sub, Rat.intCast_sub] at le
  simp only [Rat.intCast_natCast] at le
  grind

private theorem kept_entry {dep : Deployment} {dex k : Pubkey} {a b : Chain} {e : TxEntry} {w : Rat} {X : Nat}
    {ps : List Pubkey} (once : ps.Nodup) (fits : LossesFit a dep.progId dex k) (one : EntryStep dep a e b)
    (covers : ∀ p, PortfolioOf a dep.progId dex p → (∃ l ∈ positions a p, l.market = k) → p ∈ ps)
    (kept : Kept dep dex k a w X) :
    Kept dep dex k b (if MarketOf b dep.progId dex k then w + (if UpdatesPrice k e then
      (ps.map (unrounded b dep.progId dex k)).sum - (ps.map (unrounded a dep.progId dex k)).sum else 0) else 0)
      (if MarketOf b dep.progId dex k then X + newDebt k a e else 0) := by
  obtain ⟨reached, zero, still, owes, ratio⟩ := kept
  have entry := reached.1
  have after : Reached Percolator.Core.program dep b := by
    obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := reached
    exact ⟨e1, ne1, c1, _, fresh1, path_append before (.entry one (.nil _))⟩
  by_cases market : MarketOf b dep.progId dex k
  rotate_left
  · rw [ite_eq_right market, ite_eq_right market]
    exact ⟨after, fun _ => ⟨rfl, rfl⟩, fun is => absurd is market, fun is => absurd is market,
      fun is => absurd is market⟩
  rw [ite_eq_left market, ite_eq_left market]
  have sane := (Never.reached_sane Never.opsStep reached).2
  have sane' := (Never.reached_sane Never.opsStep after).2
  have start : ¬ MarketOf a dep.progId dex k → (0 : Rat) ≤ X + w := fun none => by
    rw [(zero none).1, (zero none).2]
    decide +kernel
  have last := Never.marketsLast_entry MarketEach.marketOpSteps reached
    (Never.reached_statuses MarketEach.marketOpSteps reached) one
  have same : ∀ n : Nat, (((X + n : Nat) : Rat) + (w + 0)) = X + w + n := fun n => by
    rw [Rat.natCast_add]
    grind
  have step : (newDebt k a e ≠ 0 → (marketAt b k).status = STATUS_WINDDOWN) ∧
      Owes b dep.progId dex k ((X + newDebt k a e : Nat) + (w + if UpdatesPrice k e then
        (ps.map (unrounded b dep.progId dex k)).sum - (ps.map (unrounded a dep.progId dex k)).sum else 0)) := by
    cases e with
    | other p =>
      refine ⟨fun some => absurd rfl some, ?_⟩
      rw [show UpdatesPrice k (.other p) = false from rfl, ite_eq_right Bool.false_ne_true, same]
      exact (owes_quiet (quiet_other reached.2.1 one) (sane dex) owes).more (by simp [newDebt, Rat.add_zero])
    | ours metas sg data calls =>
      by_cases price : byteArrayRead data 0 = IxOp.updateOracle
      · have none : newDebt k a (.ours metas sg data calls) = 0 := by
          simp only [newDebt, price]
          rfl
        refine ⟨fun some => absurd none some, ?_⟩
        rw [none, Nat.add_zero, ← Rat.add_assoc]
        exact price_entry entry sane sane' price one once covers owes market
      have no : UpdatesPrice k (.ours metas sg data calls) = false := decide_eq_false fun h => price h.1
      rw [no, ite_eq_right Bool.false_ne_true, same]
      by_cases close : byteArrayRead data 0 = IxOp.liquidate
      · have both := close_entry entry sane sane' fits close one owes
        exact ⟨both.2 market, both.1⟩
      have none : newDebt k a (.ours metas sg data calls) = 0 := by simp only [newDebt, close, ↓reduceIte]
      refine ⟨fun some => absurd none some, ?_⟩
      obtain ⟨bounds, ran⟩ := one.ran
      rw [entry] at ran
      have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
      exact (lentOpSteps _ listed price close dep dex k a b metas sg data calls _ start entry sane sane'
        (Exact.reached_exact_of Never.opsStep reached dex) fits rfl one owes).more (by simp [none, Rat.add_zero])
  refine ⟨after, fun none => absurd market none, fun _ active => ?_, step.2, fun _ ended => ?_⟩
  · have none : newDebt k a e = 0 := Decidable.byContradiction fun some =>
      absurd (active.symm.trans (step.1 some)) (by decide)
    rw [none, Nat.add_zero]
    by_cases was : MarketOf a dep.progId dex k
    · refine still was ?_
      rcases last.stays dex k was with ⟨-, -, up, -⟩ | ⟨-, gone⟩
      · rw [active] at up
        exact UInt8.le_antisymm up UInt8.zero_le
      · exact absurd (gone.symm.trans market.2.1) (by decide)
    · exact (zero was).2
  · -- nobody has units when the market is resolved, so no price update won anything there
    have was : MarketOf a dep.progId dex k := (last.opens dex k market).resolve_right fun active =>
      absurd (active.symm.trans ended) (by decide)
    have won : ((marketAt a k).activeLegs = 0 ∨ (marketAt a k).status = STATUS_RESOLVED) →
        X + w ≤ ((X + newDebt k a e : Nat) : Rat) + (w + if UpdatesPrice k e then
          (ps.map (unrounded b dep.progId dex k)).sum - (ps.map (unrounded a dep.progId dex k)).sum else 0) := by
      intro over
      have flat : ∀ (c : Chain), (∀ p, PortfolioOf c dep.progId dex p → unrounded c dep.progId dex k p = 0) →
          (ps.map (unrounded c dep.progId dex k)).sum = 0 := fun c each => sum_zero _ _ fun p _ => by
        by_cases isP : PortfolioOf c dep.progId dex p
        · exact each p isP
        · exact ite_eq_left isP
      rw [flat a fun p isP => (nobody (sane dex) was over isP).2,
        flat b fun p isP => (nobody (sane' dex) market (.inr ended) isP).2, Rat.natCast_add]
      have : (0 : Rat) ≤ (newDebt k a e : Nat) := Rat.natCast_nonneg
      split <;> grind
    rcases last.dated dex k was market with ⟨status, -, num, den, less⟩ | ⟨-, winding, -⟩ |
      ⟨winding, -, -, none, num, den, owed⟩
    · have before := status.symm.trans ended
      have old := ratio was before
      have more := won (.inr before)
      rw [num, den]
      exact ⟨UInt64.le_trans (less before) old.1, by grind⟩
    · exact absurd (winding.symm.trans ended) (by decide)
    · have lacks := nothing_open (sane dex) was none (owes was (by rw [winding]; decide))
      have more := won (.inl none)
      refine ⟨by rw [owed, den]; exact UInt64.le_refl _, ?_⟩
      rw [num, den]
      have lent : (0 : Rat) ≤ (marketAt a k).crossMarginLent.toNat := Rat.natCast_nonneg
      by_cases le : (marketAt a k).realizedPool ≤ (marketAt a k).totalPosPnl
      · rw [show min (marketAt a k).realizedPool (marketAt a k).totalPosPnl = _ from ite_eq_left le]
        grind
      · rw [show min (marketAt a k).realizedPool (marketAt a k).totalPosPnl = _ from ite_eq_right le]
        grind

/-- **Every history with its debts keeps the balance.** -/
theorem kept_unpaid {dep : Deployment} {dex k : Pubkey} {c : Chain} {w : Rat} {cut : Bool} {X : Nat}
    (unpaid : Unpaid dep dex k c w cut X) : Kept dep dex k c w X := by
  obtain ⟨entry, ne, ps, c₀, es, way, once, fresh, debts⟩ := unpaid
  have walk : ∀ {c w cut es c' w' cut'} {way : CountedHistory dep dex k ps c w cut es c' w' cut'} {X X' : Nat},
      Debts dep dex k ps way X X' → Kept dep dex k c w X → Kept dep dex k c' w' X' := by
    intro c w cut es c' w' cut' way X X' debts
    induction debts with
    | nil => exact id
    | entry fits step all _ ih => exact fun kept => ih (kept_entry once fits step all kept)
    | reap _ ih =>
      refine fun kept => ih (kept_quiet (quiet_reap kept.reached.2.1) ?_ kept)
      obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := kept.reached
      exact ⟨e1, ne1, c1, _, fresh1, path_append before (.reap (.nil _))⟩
    | time slot accts _ ih =>
      refine fun kept => ih (kept_quiet (quiet_time accts) ?_ kept)
      obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := kept.reached
      exact ⟨e1, ne1, c1, _, fresh1, path_append before (.time slot accts (.nil _))⟩
  exact walk debts ⟨⟨entry, ne, c₀, [], fresh, .nil _⟩, fun _ => ⟨rfl, rfl⟩, fun is => absurd is.1 (fresh.unowned k),
    fun is => absurd is.1 (fresh.unowned k), fun is => absurd is.1 (fresh.unowned k)⟩

/-- Every history has its debts. -/
theorem unpaid_of_history {dep : Deployment} {dex k : Pubkey} {c : Chain} {w : Rat} {cut : Bool}
    (history : History dep dex k c w cut) : ∃ X, Unpaid dep dex k c w cut X := by
  obtain ⟨entry, ne, ps, c₀, es, once, fresh, way⟩ := history
  have all : ∀ {c w cut es c' w' cut'} (way : CountedHistory dep dex k ps c w cut es c' w' cut') (X : Nat),
      ∃ X', Debts dep dex k ps way X X' := by
    intro c w cut es c' w' cut' way
    induction way with
    | nil => exact fun X => ⟨X, .nil X⟩
    | entry fits step all _ ih => exact fun X => (ih _).imp fun _ rest => .entry fits step all rest
    | reap _ ih => exact fun X => (ih X).imp fun _ rest => .reap rest
    | time slot accts _ ih => exact fun X => (ih X).imp fun _ rest => .time slot accts rest
  exact (all way 0).imp fun X debts => ⟨entry, ne, ps, c₀, es, way, once, fresh, debts⟩

/-- **Every history keeps the balance**: the money of an active market covers what is not booked, up to the ROUNDING
    WON. -/
theorem owes_history {dep : Deployment} {dex k : Pubkey} {c : Chain} {w : Rat} {cut : Bool}
    (history : History dep dex k c w cut) : Reached Percolator.Core.program dep c ∧
      ((marketAt c k).status = STATUS_ACTIVE → Owes c dep.progId dex k w) := by
  obtain ⟨X, unpaid⟩ := unpaid_of_history history
  have kept := kept_unpaid unpaid
  refine ⟨kept.reached, fun active is live => ?_⟩
  have owes := kept.owes
  rw [kept.active is active] at owes
  exact owes.more (by simp [Rat.zero_add]) is live

/-- **4b of the headline page.** -/
theorem lentCrossMarginBufferComesBack_holds : LentCrossMarginBufferComesBack := by
  intro dep dex k c w cut history is active settled
  obtain ⟨reached, owes⟩ := owes_history history
  have lending := (((Never.reached_sane Never.opsStep reached).2 dex).2.2.1 k is).1
  exact ((owes active).active is active).covers (fun p isP => due_settled (settled p isP))
    lending.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end Percolator.Core.Proofs.Lent
