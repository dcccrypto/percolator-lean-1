import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.LockStep
import Percolator.Core.Proofs.PaysStep
import Percolator.Core.Proofs.ClearPositionPromises
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.WithdrawCollateral
import Percolator.Core.Proofs.PortfolioThen

/-!
# The operations that write no position

`SubOpStep`: every position that a portfolio holds on a side afterwards was there before. And for the refresh and
mode 0, where a position of the portfolio afterwards comes from.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lock

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- One for each `IxOp`. -/
def SubOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → PortfolioOf c dep.progId dex p → ∀ l' ∈ sided c' p, l' ∈ sided c p

theorem sub_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
      ∀ l' ∈ sided d.committed p, l' ∈ sided d.c p) :
    SubOpStep op := by
  intro dep dex p c c' metas sg data calls entry sane byte step is
  refine Pays.of_call routed (Q := fun b => ∀ l' ∈ sided b p, l' ∈ sided c p) entry byte step
    (fun d ok pid same _ _ => ?_)
  have := each d ok dex p (by rw [pid, same]; exact sane) (by rw [pid, same]; exact is)
  rwa [same] at this

theorem sub_of_positions {c c' : Chain} {p : Pubkey} (same : positions c' p = positions c p) :
    ∀ l' ∈ sided c' p, l' ∈ sided c p := fun l' mem => by
  unfold sided at mem ⊢
  rwa [same] at mem

theorem of_sub {op : UInt8} (sub : SubOpStep op) : LockOpStep op :=
  fun dep dex p c c' metas sg data calls entry sane byte step is =>
    of_subset sane is (sub dep dex p c c' metas sg data calls entry sane byte step is)

/-- An account that the instruction leaves with its data. -/
private theorem positions_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n}
    (ok : d.ok) {dex p : Pubkey} (is : PortfolioOf d.c d.pid dex p)
    (data : (d.after.acctOrEmpty p).data = (d.c.acctOrEmpty p).data) : positions d.committed p = positions d.c p := by
  have eq := Pays.committed_after ok (k := p) (by rw [data, is.2.1]; decide)
  unfold positions
  rw [eq, data]

open Percolator.Core.Audit.OwnerOps in
theorem matcher_sub : SubOpStep IxOp.setPortfolioMatcher :=
  sub_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, places, data, -, only⟩ := matcher_effect call done
    refine sub_of_positions ?_
    by_cases mine : p = call.pfl.key
    · subst mine
      have size : (d.after.acctOrEmpty call.pfl.key).data.size = 904 := data.2.2.trans old.2.2.1
      have eq := Pays.committed_after ok (k := call.pfl.key) (by rw [size]; decide)
      have held : positions d.after call.pfl.key = positions d.c call.pfl.key := by
        unfold positions
        exact congrArg _ (List.map_congr_left fun j mem => places j (List.mem_range.mp mem))
      unfold positions at held ⊢
      rw [eq]
      exact held
    · have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p := only p (by simpa using mine)
      unfold positions
      rw [eq]

open Percolator.Core.Audit.Withdraw in
theorem withdraw_sub : SubOpStep IxOp.withdrawCollateral :=
  sub_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have q := Proofs.Withdraw.did done
    obtain ⟨-, data, legs, -⟩ := Proofs.Withdraw.yourFreeMoneyPays call done
    refine sub_of_positions ?_
    by_cases mine : p = call.pfl.key
    · subst mine
      have size : (d.after.acctOrEmpty call.pfl.key).data.size = 904 := data.2.2.trans q.isPortfolio.2.2.1
      have eq := Pays.committed_after ok (k := call.pfl.key) (by rw [size]; decide)
      have held : positions d.after call.pfl.key = positions d.c call.pfl.key := by
        unfold positions
        exact congrArg _ (List.map_congr_left fun j mem => legs j (List.mem_range.mp mem))
      unfold positions at held ⊢
      rw [eq]
      exact held
    · by_cases tokens : p = call.dest.key ∨ p = call.vault.key
      · have size : (d.c.acctOrEmpty p).data.size = 165 := by
          rcases tokens with same | same <;> rw [same]
          · exact q.paid.destination.2.1
          · exact q.paid.source.2.1
        rw [is.2.1] at size
        exact absurd size (by decide)
      · have out : p ∉ [call.pfl.key, call.dest.key, call.vault.key] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨mine, fun e => tokens (.inl e), fun e => tokens (.inr e)⟩
        have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p := q.only p out
        unfold positions
        rw [eq]

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_sub : SubOpStep IxOp.closeAccount :=
  sub_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid, -, only⟩ := portfolio_closed call done
    intro l' mem
    by_cases mine : p = call.pfl.key
    · subst mine
      have size : (d.committed.acctOrEmpty call.pfl.key).data.size = 0 := closed.2.1
      have none : positions d.committed call.pfl.key = [] := by
        unfold positions
        refine List.filter_eq_nil_iff.mpr fun l has => ?_
        obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
        have zero : (d.committed.acctOrEmpty call.pfl.key).data = ByteArray.empty :=
          ByteArray.size_eq_zero_iff.mp size
        have empty : ∀ j < 8, positionIn ByteArray.empty j = noPosition := by decide
        rw [zero, empty j (List.mem_range.mp within)]
        decide
      unfold sided at mem
      rw [none] at mem
      exact absurd mem List.not_mem_nil
    · have same : positions d.committed p = positions d.c p := by
        by_cases owner : p = call.owner.key
        · subst owner
          exact positions_after ok is (congrArg (·.data) paid)
        · have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p :=
            only p (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨mine, owner⟩)
          unfold positions
          rw [eq]
      unfold sided at mem ⊢
      rwa [same] at mem

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied_sub : SubOpStep IxOp.closeEmptied :=
  sub_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid, -, only⟩ := CloseEmptiedText.closed call done
    intro l' mem
    by_cases mine : p = call.pfl.key
    · subst mine
      have size : (d.committed.acctOrEmpty call.pfl.key).data.size = 0 := closed.2.1
      have none : positions d.committed call.pfl.key = [] := by
        unfold positions
        refine List.filter_eq_nil_iff.mpr fun l has => ?_
        obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
        have zero : (d.committed.acctOrEmpty call.pfl.key).data = ByteArray.empty :=
          ByteArray.size_eq_zero_iff.mp size
        have empty : ∀ j < 8, positionIn ByteArray.empty j = noPosition := by decide
        rw [zero, empty j (List.mem_range.mp within)]
        decide
      unfold sided at mem
      rw [none] at mem
      exact absurd mem List.not_mem_nil
    · have same : positions d.committed p = positions d.c p := by
        by_cases owner : p = call.taker.key
        · subst owner
          exact positions_after ok is (congrArg (·.data) paid)
        · have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p :=
            only p (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨mine, owner⟩)
          unfold positions
          rw [eq]
      unfold sided at mem ⊢
      rwa [same] at mem

open Percolator.Core.Audit.Resolve in
theorem claim_sub : SubOpStep IxOp.claimResolved :=
  sub_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, oldP, -⟩ := claim_onlyIf call done
    obtain ⟨-, -, taken, others, -, -, mktRec, pflRec, only⟩ := claim_effect call done
    intro l' mem
    by_cases mine : p = call.pfl.key
    · subst mine
      have size : (d.after.acctOrEmpty call.pfl.key).data.size = 904 := pflRec.2.2.1
      have eq := Pays.committed_after ok (k := call.pfl.key) (by rw [size]; decide)
      unfold sided at mem ⊢
      obtain ⟨has, side⟩ := List.mem_filter.mp mem
      refine List.mem_filter.mpr ⟨?_, side⟩
      have held : l' ∈ positions d.after call.pfl.key := by
        unfold positions at has ⊢
        rwa [eq] at has
      unfold positions at held ⊢
      obtain ⟨has, active⟩ := List.mem_filter.mp held
      obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, within, ?_⟩, active⟩
      by_cases claimed : j = call.index
      · have empty : positionIn (d.after.acctOrEmpty call.pfl.key).data j = noPosition := claimed ▸ taken
        rw [empty] at active
        exact absurd active (by decide)
      · exact (others j (List.mem_range.mp within) claimed).symm
    · have other : p ≠ call.mkt.key := fun same => by
        have size : (d.c.acctOrEmpty call.mkt.key).data.size = Rec.Market.size.toNat :=
            (claim_onlyIf call done).2.2.2.2.2.1.2.2.1
        rw [← same, is.2.1] at size
        exact absurd size (by decide)
      have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p :=
        only p (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨other, mine⟩)
      unfold sided positions at mem ⊢
      rwa [eq] at mem

theorem clear_sub : SubOpStep IxOp.clearDeadLeg :=
  sub_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have isMkt := (Proofs.ClearPosition.onlyIf.1 r ok).2.2.2.1
    intro l' mem
    by_cases mine : p = r.pfl.key
    rotate_left
    · have other : p ≠ r.mkt.key := fun same => by
        have size : (d.c.acctOrEmpty r.mkt.key).data.size = Rec.Market.size.toNat := isMkt.2.2.1
        rw [← same, is.2.1] at size
        exact absurd size (by decide)
      have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p :=
        Proofs.ClearPosition.only r ok p (by simp [other, mine])
      unfold sided positions at mem ⊢
      rwa [eq] at mem
    rw [mine] at is mem ⊢
    have sameDex : r.dex = dex := is.2.2.2
    obtain ⟨i, l, n', f⟩ := Proofs.ClearPosition.facts r ⟨ok, sameDex ▸ sane⟩
    have now : d.committed.acctOrEmpty r.pfl.key = r.after.acctOrEmpty r.pfl.key :=
      Proofs.ClearPosition.committed_same r ok _
    unfold sided at mem ⊢
    obtain ⟨has, side⟩ := List.mem_filter.mp mem
    refine List.mem_filter.mpr ⟨?_, side⟩
    unfold positions at has ⊢
    rw [now] at has
    obtain ⟨has, active⟩ := List.mem_filter.mp has
    obtain ⟨j', within, rfl⟩ := List.mem_map.mp has
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j', within, ?_⟩, active⟩
    by_cases cleared : j' = i
    · subst cleared
      by_cases gain : l.posPnl = 0
      · have empty : positionIn (r.after.acctOrEmpty r.pfl.key).data j' = noPosition := f.places.2.2 gain
        rw [empty] at active
        exact absurd active (by decide)
      · have flat : positionIn (r.after.acctOrEmpty r.pfl.key).data j' = Proofs.ClearPosition.flatOf l :=
          f.places.2.1 gain
        rw [flat] at side
        exact absurd (of_decide_eq_true side) (fun h => h rfl)
    · exact (f.places.1 j' (List.mem_range.mp within) cleared).symm

/-! ### The refresh and mode 0 -/

/-- A position that `p` holds afterwards was there before, or it is one that the call wrote. -/
theorem portfolio_back {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (dex p : Pubkey) (sane : Sane r.c r.pid dex) (is : PortfolioOf r.c r.pid dex p)
    {l' : Rec.Leg} (has : l' ∈ positions r.committed p) :
    l' ∈ positions r.c p ∨
      (r.Happened ∧ ∃ l ∈ r.mine, l ∈ positions r.c p ∧ Proofs.PortfolioThen.Now r l l') := by
  obtain ⟨only, data, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have facts : PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
      ∀ a ∈ r.markets, (r.c.acctOrEmpty a.key).data.size = Rec.Market.size.toNat := by
    rcases which with h | h
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := (·.c)) (mk := fun _ next => next)
          Impl.PortfolioProgram.refresh.wellFormed r
        (Proofs.PortfolioRan.refresh_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.1⟩
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := fun _ => 0) (mk :=
          Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0)) Impl.PortfolioProgram.closeBroken.wellFormed r
        (Proofs.PortfolioRan.close_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.1⟩
  by_cases mine : p = r.portfolio.key
  rotate_left
  · have out : p ∉ r.portfolio.key :: r.markets.map (·.key) := fun m => by
      rcases List.mem_cons.mp m with same | listed
      · exact mine same
      · obtain ⟨a, inside, same⟩ := List.mem_map.mp listed
        have size := facts.2 a inside
        rw [same, is.2.1] at size
        exact absurd size (by decide)
    have eq : r.committed.acctOrEmpty p = r.c.acctOrEmpty p := only p out
    refine .inl ?_
    unfold positions at has ⊢
    rwa [eq] at has
  subst mine
  have same : r.dex.key = dex := facts.1.2.2.2.symm.trans is.2.2.2
  have happ : r.Happened := ⟨ok, same ▸ sane⟩
  have now : (r.after.acctOrEmpty r.portfolio.key).data.size = 904 := data.2.2.trans facts.1.2.1
  have eq := Pays.committed_after ok (k := r.portfolio.key) (by rw [now]; decide)
  have held : l' ∈ r.mine' := by
    unfold positions at has
    rw [eq] at has
    exact has
  obtain ⟨L, A, t⟩ := Proofs.PortfolioThen.table which happ
  obtain ⟨l, member, -, -, n⟩ := t.back held
  exact .inr ⟨happ, l, member, member, n⟩

end Percolator.Core.Proofs.Lock
