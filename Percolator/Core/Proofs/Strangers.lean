import Percolator.Core.Audit.Strangers
import Percolator.Core.Proofs.CoveredStays
import Percolator.Core.Proofs.OwnerOnlyRows
import Percolator.Core.Proofs.PortfolioTotals
import Percolator.Core.Proofs.QuietPrices
import Percolator.Core.Proofs.TakeoverAttempts
import Percolator.Core.Proofs.TakeoverSigned
import Percolator.Core.Proofs.TakeoverTaker
import Percolator.Core.Proofs.TradeSignedAttempts
import Percolator.Core.Proofs.TradeWithMatcherAttempts
import Percolator.Core.Proofs.ClearPositionPromises
import Percolator.Core.Proofs.ClearPositionSane
import Percolator.Core.Proofs.UntouchedRows

/-!
# All strangers together cost me at most one liquidation fee

Each row of the table shows `Fair` for one call, with my positions before and after at the prices before: what my worth
falls by is at most the fee on the units that I lose. Between two price updates the prices stay, so the steps add up.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Strangers

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Strangers
open Percolator.Core.Audit.Exit (rawResult)
open Percolator.Core.Proofs.TradeAttempts (entryOf)

/-! ### Sums over positions -/

theorem ten : (10 : Int) ^ 10 = 10000000000 := by decide
theorem ten_nat : (10 : Nat) ^ 10 = 10000000000 := by decide

/-- Every position on the left has its own on the right that counts at least as much, or counts nothing. -/
theorem sum_le_by (f g : Rec.Leg → Nat) : ∀ {L' L : List Rec.Leg}, (L'.map (·.marketId)).Nodup →
    (∀ x ∈ L', f x = 0 ∨ ∃ y ∈ L, y.marketId = x.marketId ∧ f x ≤ g y) → (L'.map f).sum ≤ (L.map g).sum
  | [], _, _, _ => Nat.zero_le _
  | x :: L', L, once, each => by
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.map_cons, List.sum_cons]
    rcases each x List.mem_cons_self with zero | ⟨y, mem, id_, le⟩
    · rw [zero, Nat.zero_add]
      exact sum_le_by f g once.2 fun z hz => each z (List.mem_cons_of_mem _ hz)
    · have rest := sum_le_by f g (L := L.erase y) once.2 fun z hz => by
        refine (each z (List.mem_cons_of_mem _ hz)).imp_right fun ⟨w, hw, idw, lew⟩ => ⟨w, ?_, idw, lew⟩
        refine (List.mem_erase_of_ne fun same => once.1 ?_).mpr hw
        exact List.mem_map.mpr ⟨z, hz, idw.symm.trans (same ▸ id_)⟩
      have whole := ((List.perm_cons_erase mem).map g).sum_nat
      rw [List.map_cons, List.sum_cons] at whole
      omega

/-- A signed sum is what is above zero, less what is below. -/
theorem sum_parts (f : Rec.Leg → Int) (L : List Rec.Leg) : (L.map f).sum =
    ((L.map fun l => (f l).toNat).sum : Int) - ((L.map fun l => (-(f l)).toNat).sum : Int) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]
    omega

theorem sum_le_each {f g : Rec.Leg → Int} : ∀ {L : List Rec.Leg}, (∀ x ∈ L, f x ≤ g x) →
    (L.map f).sum ≤ (L.map g).sum
  | [], _ => Int.le_refl _
  | x :: L, each => by
    have one := each x List.mem_cons_self
    have rest := sum_le_each (f := f) (g := g) (L := L) fun y hy => each y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_cast (f : Rec.Leg → Nat) (L : List Rec.Leg) : (L.map fun l => (f l : Int)).sum = ((L.map f).sum : Int) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]

theorem sum_add (f g : Rec.Leg → Int) (L : List Rec.Leg) :
    (L.map fun l => f l + g l).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-! ### One call -/

/-- What a position of `p` adds to its worth, at the prices of `c`. -/
def adds (c : Chain) (l : Rec.Leg) : Int := (l.posPnl.toNat : Int) + rawResult (marketAt c l.market) l
/-- The fee on its units, at the mark of `c`. -/
def fee (c : Chain) (l : Rec.Leg) : Nat :=
  l.rawBasis.toNat * (marketAt c l.market).markPrice.toNat * (marketAt c l.market).liqFeeBps.toNat

/-- What `p` is worth in `d`, and the fee on its units there, at the prices of `c`. -/
def worthAt (c d : Chain) (p : Pubkey) : Int := money d p + ((positions d p).map (adds c)).sum
def feeAt (c d : Chain) (p : Pubkey) : Nat := ((positions d p).map (fee c)).sum

/-- **What each call owes me.** No position is in a new market, and what my worth fell by is at most the fee. -/
structure Fair (c c' : Chain) (p : Pubkey) : Prop where
  still : ∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.market = l'.market
  cost : (worthAt c c p - worthAt c c' p) * 10 ^ 10 ≤ (feeAt c c p : Int) - feeAt c c' p

theorem Fair.left {c c' : Chain} {p : Pubkey} (left : Untouch.Left c c' p) : Fair c c' p := by
  obtain ⟨same, more⟩ := left
  refine ⟨fun l' mem => ⟨l', same ▸ mem, rfl⟩, ?_⟩
  unfold worthAt feeAt
  rw [same, ten]
  omega

theorem Fair.data {c mid c' : Chain} {p : Pubkey} (fair : Fair c mid p)
    (same : (c'.acctOrEmpty p).data = (mid.acctOrEmpty p).data) : Fair c c' p := by
  have held : positions c' p = positions mid p := by
    unfold positions
    rw [same]
  have paid : money c' p = money mid p := by
    unfold money portfolioAt
    rw [same]
  have worths : worthAt c c' p = worthAt c mid p := by
    unfold worthAt
    rw [held, paid]
  have fees : feeAt c c' p = feeAt c mid p := by
    unfold feeAt
    rw [held]
  refine ⟨fun l' mem => ?_, ?_⟩
  · rw [held] at mem
    exact fair.still l' mem
  · rw [worths, fees]
    exact fair.cost

/-- What `StepWithout` asks of my markets. -/
def Calm (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p,
  (marketAt c l.market).status ≠ STATUS_RESOLVED ∧ Exit.NoGainCut c l.market [p]

/-- One for each `IxOp`. -/
def FairOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → PortfolioOf c dep.progId dex p →
  ¬ Audit.Never.Consented c p (.ours metas sg data calls) → Calm c p → Fair c c' p

theorem unsigned {c : Chain} {p : Pubkey} {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (no : ¬ Audit.Never.Consented c p (.ours metas sg data calls)) :
    (portfolioAt c p).owner ∉ sg := fun signed => no ⟨metas, sg, data, calls, rfl, .inl signed⟩

/-- An operation that takes nothing from anybody's portfolio. -/
theorem of_same {op : UInt8} (same : Untouch.SameOpStep op) : FairOpStep op :=
  fun dep dex p c c' metas sg data calls reached byte step is _ _ =>
    .left (same dep dex p c c' metas sg data calls reached.1
      ((Never.reached_sane Never.opsStep reached).2 dex) byte step is)

/-- From one attempt of the handler. Both chains are sane, and the portfolio is still there. -/
theorem of_each {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → (∀ dex, Sane d.committed d.pid dex) →
      ∀ dex p, PortfolioOf d.c d.pid dex p → PortfolioOf d.committed d.pid dex p →
      ¬ Audit.Never.Consented d.c p (entryOf d) → Calm d.c p → Fair d.c d.committed p) : FairOpStep op := by
  intro dep dex p c c' metas sg data calls reached byte step is no calm
  have sane := (Never.reached_sane Never.opsStep reached).2
  have numbered := Never.reached_numbered Never.opsStep reached
  have after := (Never.opsStep dep c c' metas sg data calls reached numbered sane step).2
  have now := (Never.opsPortfolio dep c c' metas sg data calls reached numbered step dex p is
    ((sane dex).2.2.2 p (.inr (.inr is))) (unsigned no)).1
  refine Never.of_handler_calls routed (Q := fun a b => a = c → (∀ x, Sane b dep.progId x) →
    PortfolioOf b dep.progId dex p → Fair a b p) reached byte step (fun d ok pid _ entry same saneB nowB => ?_)
    rfl after now
  rw [← pid] at saneB nowB is
  rw [← same] at is no calm
  refine each d ok (fun x => ?_) saneB dex p is nowB ?_ calm
  · rw [pid, same]
    exact sane x
  · unfold TradeAttempts.entryOf
    rw [entry]
    exact no

/-! ### Rows for the owner alone -/

/-- A portfolio is not an account of another size. -/
private theorem not_sized {c : Chain} {pid dex p k : Pubkey} (is : PortfolioOf c pid dex p) (same : p = k) {n : Nat}
    (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ 904) : False := by
  rw [← same, is.2.1] at size
  exact other (size.symm.trans rfl)

/-- Only the accounts in `keys` change. -/
private theorem of_keys {c c' : Chain} {p : Pubkey} (keys : List Pubkey)
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) (each : p ∈ keys → Fair c c' p) : Fair c c' p := by
  by_cases mine : p ∈ keys
  · exact each mine
  · exact .left (Untouch.same_data (congrArg (·.data) (rest p mine)))

private theorem owner_signed {entry : Ptr → SolanaM Unit} {op : UInt8} {d : Attempt entry op 0} {p : Pubkey}
    (no : ¬ Audit.Never.Consented d.c p (entryOf d)) (signed : (portfolioAt d.c p).owner ∈ d.sg) : False :=
  no ⟨d.metas, d.sg, d.ix, d.calls, rfl, .inl signed⟩

open Percolator.Core.Audit.OwnerOps in
theorem matcher_fair : FairOpStep IxOp.setPortfolioMatcher :=
  of_each Percolator.Core.itself fun d ok _ _ dex p is _ no _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, signed, -, owner⟩ := matcher_onlyIf call done
    obtain ⟨-, -, -, -, only⟩ := matcher_effect call done
    refine of_keys [call.pfl.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have named : (portfolioAt d.c call.pfl.key).owner = call.owner.key := owner
    exact (owner_signed no (named ▸ signed)).elim

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_fair : FairOpStep IxOp.closeAccount :=
  of_each Percolator.Core.itself fun d ok _ _ dex p is _ no _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, signed, -, owner, -⟩ := portfolio_onlyIf call done
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call done
    refine of_keys [call.pfl.key, call.owner.key] only fun m => ?_
    rcases List.mem_cons.mp m with same | m
    · subst same
      have named : (portfolioAt d.c call.pfl.key).owner = call.owner.key := owner
      exact (owner_signed no (named ▸ signed)).elim
    · obtain rfl := List.mem_singleton.mp m
      have data : (d.after.acctOrEmpty call.owner.key).data = (d.c.acctOrEmpty call.owner.key).data :=
        congrArg (·.data) paid
      refine .left (Untouch.same_data ?_)
      rw [Pays.committed_after ok (by rw [data, is.2.1]; decide)]
      exact data

open Percolator.Core.Audit.Withdraw in
theorem withdraw_fair : FairOpStep IxOp.withdrawCollateral :=
  of_each Percolator.Core.itself fun d ok _ _ dex p is _ no _ => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have q := Proofs.Withdraw.did done
    refine of_keys [call.pfl.key, call.dest.key, call.vault.key] q.only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same | same
    · subst same
      have named : (portfolioAt d.c call.pfl.key).owner = call.owner.key := q.linked.ownerIs
      exact (owner_signed no (named ▸ q.signed)).elim
    · exact (not_sized is same q.paid.destination.2.1 (by decide)).elim
    · exact (not_sized is same q.paid.source.2.1 (by decide)).elim

/-- A claim is for a resolved market, and none of mine is. -/
theorem claim_fair : FairOpStep IxOp.claimResolved :=
  of_each Percolator.Core.itself fun d ok _ _ dex p is _ _ calm => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ :=
      d.ran_routed Percolator.Core.Audit.Resolve.routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Audit.Resolve.ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, isM, -, -, resolved, within, active, market, -⟩ := Audit.Resolve.claim_onlyIf call done
    obtain ⟨-, -, -, -, -, -, -, -, only⟩ := Audit.Resolve.claim_effect call done
    refine of_keys [call.mkt.key, call.pfl.key] only fun m => ?_
    rcases List.mem_cons.mp m with same | m
    · exact (not_sized is same isM.2.2.1 (by decide)).elim
    · obtain rfl := List.mem_singleton.mp m
      have held : call.leg ∈ positions d.c call.pfl.key :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨call.index, List.mem_range.mpr within, rfl⟩, decide_eq_true active⟩
      refine absurd ?_ (calm _ held).1
      rw [market]
      exact resolved

/-! ### Trades: only with consent -/

theorem of_trades {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (shows : ∀ d : Attempt run op 0, d.ok → TradeAttempts.Trades d) : FairOpStep op :=
  of_each routed fun d ok sane _ dex p is _ no _ => by
    obtain ⟨home, -, there⟩ := shows d ok
    obtain ⟨t, matcher, -, isTrade⟩ := there (sane home)
    obtain ⟨-, done, signed⟩ := isTrade.over ok
    exact .left (TradeDone.untouched done is (fun same => no (same ▸ signed.consent.1))
      fun same => no (same ▸ signed.consent.2))

/-! ### Clearing a position -/

/-- A sum over the used places of a portfolio. -/
theorem sum_places (g : Rec.Leg → Nat) (at_ : Nat → Rec.Leg) : ∀ js : List Nat,
    (((js.map at_).filter (·.active ≠ 0)).map g).sum = (js.map fun j => if (at_ j).active ≠ 0 then g (at_ j) else 0).sum
  | [] => rfl
  | j :: js => by
    have ih := sum_places g at_ js
    rw [List.map_cons, List.map_cons, List.sum_cons]
    by_cases used : (at_ j).active ≠ 0
    · rw [List.filter_cons_of_pos (by exact decide_eq_true used), List.map_cons, List.sum_cons, ih, ite_eq_left used]
    · rw [List.filter_cons_of_neg (by simpa using used), ih, ite_eq_right used, Nat.zero_add]

theorem flat_adds (c : Chain) (l : Rec.Leg) (flat : l.side = SIDE_FLAT) : adds c l = l.posPnl.toNat := by
  unfold adds rawResult
  rw [ite_eq_left flat, Int.add_zero]

/-- A settled position has no result that waits. -/
theorem settled_adds (c : Chain) (l : Rec.Leg)
    (settled : l.side ≠ SIDE_FLAT → l.entryK = index (marketAt c l.market) l.side) : adds c l = l.posPnl.toNat := by
  by_cases flat : l.side = SIDE_FLAT
  · exact flat_adds c l flat
  unfold adds rawResult
  rw [ite_eq_right flat, settled flat, Int.sub_self, Int.mul_zero, Int.zero_ediv, Int.add_zero]

/-- Eight places, of which one changes: any sum over the used ones changes by that one. -/
theorem places_sum {before after : Nat → Rec.Leg} {i : Nat} (small : i < 8)
    (others : ∀ j < 8, j ≠ i → after j = before j) (used : (before i).active ≠ 0) (g : Rec.Leg → Nat) :
    ((((List.range 8).map after).filter (·.active ≠ 0)).map g).sum + g (before i) =
      ((((List.range 8).map before).filter (·.active ≠ 0)).map g).sum +
        if (after i).active ≠ 0 then g (after i) else 0 := by
  rw [sum_places, sum_places]
  have h := Proofs.ClearPosition.sum_change_lt (a := fun j => if (before j).active ≠ 0 then g (before j) else 0)
    (b := fun j => if (after j).active ≠ 0 then g (after j) else 0) small fun j hj ne => by simp only [others j hj ne]
  simp only [ite_eq_left used] at h
  exact h

/-- Any sum over the positions: the cleared one leaves it, and its unpaid gain stays. -/
theorem cleared_sum {r : Audit.ClearPosition.Call} {i : Nat} {l : Rec.Leg} {n' : Proofs.ClearPosition.Numbers}
    (f : Proofs.ClearPosition.Facts r i l n') (g : Rec.Leg → Nat) :
    ((positions r.after r.pfl.key).map g).sum + g l =
      ((positions r.c r.pfl.key).map g).sum + if l.posPnl = 0 then 0 else g (ClearPosition.flatOf l) := by
  obtain ⟨others, stays, gone⟩ := f.places
  have h := places_sum f.small others (by rw [f.here]; exact f.used) g
  rw [f.here] at h
  by_cases none_ : l.posPnl = 0
  · rw [gone none_, ite_eq_right (show ¬ noPosition.active ≠ 0 from fun no => no rfl)] at h
    rw [ite_eq_left none_]
    exact h
  · rw [stays none_, ite_eq_left (show (ClearPosition.flatOf l).active ≠ 0 from f.used)] at h
    rw [ite_eq_right none_]
    exact h

theorem clear_fair : FairOpStep IxOp.clearDeadLeg :=
  of_each Percolator.Core.itself fun d ok sane _ dex p is now _ _ => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have isMkt := (Proofs.ClearPosition.onlyIf.1 r ok).2.2.2.1
    refine of_keys [r.mkt.key, r.pfl.key] (Proofs.ClearPosition.only r ok) fun m => ?_
    rcases List.mem_cons.mp m with same | m
    · exact (not_sized is same isMkt.2.2.1 (by decide)).elim
    obtain rfl := List.mem_singleton.mp m
    obtain ⟨i, l, n', f⟩ := Proofs.ClearPosition.facts r ⟨ok, sane _⟩
    have size : (r.after.acctOrEmpty r.pfl.key).data.size = 904 := by
      obtain ⟨data, long, -, eq⟩ := f.portfolioData
      rw [eq]
      exact long
    refine Fair.data (mid := r.after) ?_ (congrArg (·.data)
      (Pays.committed_after ok (k := r.pfl.key) (by rw [show d.after = r.after from rfl, size]; decide)))
    have change := cleared_sum f
    have at_ : marketAt r.c l.market = r.m := congrArg (marketAt r.c) f.market
    have here : adds r.c l = l.posPnl.toNat := settled_adds r.c l fun _ => by
      rw [at_]
      exact f.settled
    have flat : adds r.c (ClearPosition.flatOf l) = l.posPnl.toNat := flat_adds _ _ rfl
    have up := change fun x => (adds r.c x).toNat
    have down := change fun x => (-(adds r.c x)).toNat
    have fees := change (fee r.c)
    have none_ : fee r.c (ClearPosition.flatOf l) = 0 := by
      unfold fee
      change (0 : UInt64).toNat * _ * _ = 0
      rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_mul]
    rw [here, flat] at up down
    rw [none_, ite_self] at fees
    have paid : money r.after r.pfl.key = money r.c r.pfl.key := by
      have free := f.closed.free
      have locked := f.closed.locked
      unfold money
      rw [show portfolioAt r.after r.pfl.key = r.h' from rfl, show portfolioAt r.c r.pfl.key = r.h from rfl,
        Proofs.ClearPosition.header_eq f]
      simp only [Proofs.ClearPosition.numbersOf, Proofs.ClearPosition.mineOf] at free locked
      dsimp only
      omega
    have equal : worthAt r.c r.after r.pfl.key = worthAt r.c r.c r.pfl.key := by
      unfold worthAt
      rw [paid, sum_parts, sum_parts (adds r.c) (positions r.c r.pfl.key)]
      by_cases zero : l.posPnl = 0
      · rw [ite_eq_left zero] at up down
        have z : l.posPnl.toNat = 0 := congrArg UInt64.toNat zero
        omega
      · rw [ite_eq_right zero] at up down
        omega
    refine ⟨fun x mem => ?_, ?_⟩
    · rcases ((Proofs.ClearPosition.money_free f).2.2 x).mp mem with ⟨old, -⟩ | ⟨rfl, -⟩
      · exact ⟨x, old, rfl⟩
      · exact ⟨l, f.member, rfl⟩
    · have less : feeAt r.c r.after r.pfl.key ≤ feeAt r.c r.c r.pfl.key := by
        unfold feeAt
        omega
      change (worthAt r.c r.c r.pfl.key - worthAt r.c r.after r.pfl.key) * 10 ^ 10 ≤
        (feeAt r.c r.c r.pfl.key : Int) - feeAt r.c r.after r.pfl.key
      rw [equal, Int.sub_self, Int.zero_mul]
      omega

/-! ### The refresh and mode 0 -/

/-- A gain that is not cut is booked in full, and a loss is booked at most in full. -/
theorem raw_le_result (m : Rec.Market) (l : Rec.Leg) (own : l.posPnl.toNat ≤ m.totalPosPnl.toNat)
    (room : m.totalPosPnl.toNat + (rawResult m l).toNat ≤ most) :
    rawResult m l ≤ PortfolioText.resultOf m m.totalPosPnl.toNat l := by
  unfold rawResult at room ⊢
  unfold PortfolioText.resultOf
  by_cases flat : l.side = SIDE_FLAT
  · exact Int.le_of_eq (by rw [ite_eq_left flat, ite_eq_left flat])
  rw [ite_eq_right flat] at room ⊢
  rw [ite_eq_right flat]
  dsimp only
  generalize (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) =
    x at room ⊢
  omega

theorem portfolio_fair {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (sane : ∀ dex, Sane r.c r.pid dex) (after : ∀ dex, Sane r.committed r.pid dex) {dex p : Pubkey}
    (is : PortfolioOf r.c r.pid dex p) (now : PortfolioOf r.committed r.pid dex p) (calm : Calm r.c p) :
    Fair r.c r.committed p := by
  obtain ⟨only, data, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have happ : r.Happened := ⟨ok, sane _⟩
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  refine of_keys (r.portfolio.key :: r.markets.map (·.key)) (fun k out => only k out) fun m => ?_
  rcases List.mem_cons.mp m with rfl | listed
  rotate_left
  · obtain ⟨l, held, same⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
    have isM := (((sane _).2.1 _ whole.2.1).2.2.2 l held).1
    exact (not_sized is same.symm isM.2.1 (by decide)).elim
  have size : (r.after.acctOrEmpty r.portfolio.key).data.size = 904 := data.2.2.trans whole.2.1.2.1
  have eq := Pays.committed_after ok (k := r.portfolio.key) (by rw [size]; decide)
  have held : positions r.committed r.portfolio.key = r.mine' := by
    unfold PortfolioText.Call.mine' positions
    rw [eq]
  refine Fair.data (mid := r.after) ?_ (congrArg (·.data) eq)
  obtain ⟨L, A, t⟩ := Proofs.PortfolioThen.table which happ
  -- every position afterwards is settled at the market's index
  have zero : ∀ l' ∈ r.mine', adds r.c l' = (l'.posPnl.toNat : Int) := by
    intro l' mem
    obtain ⟨l, inside, fine, -, n⟩ := t.back mem
    refine settled_adds r.c l' fun side => ?_
    have settled := ((Proofs.PortfolioThen.upToDateAfterwards r which happ).1 l' mem side).1
    have moved := ((Proofs.PortfolioThen.positionsStay r which happ).1 l inside fine).1
    unfold OnlyMoneyMoved at moved
    rw [n.id.2.1] at moved
    rw [settled, moved, ← n.id.2.1]
    rfl
  refine ⟨fun l' mem => ?_, ?_⟩
  · obtain ⟨l, inside, -, -, n⟩ := t.back mem
    exact ⟨l, inside, n.id.2.1⟩
  have fees : feeAt r.c r.after r.portfolio.key ≤ feeAt r.c r.c r.portfolio.key := by
    refine sum_le_by _ _ ?_ fun l' mem => ?_
    · have once := ((after dex).2.1 _ now).2.2.1
      rw [held] at once
      exact once
    · obtain ⟨l, inside, -, -, n⟩ := t.back mem
      refine .inr ⟨l, inside, n.id.1, Nat.le_of_eq ?_⟩
      unfold fee
      rw [n.id.2.1, n.id.2.2.2]
  have books := Proofs.PortfolioThen.booksOnlyTheResults r which happ
  dsimp only at books
  have results : (r.mine.map fun l => rawResult (marketAt r.c l.market) l).sum ≤ (r.mine.map r.result).sum := by
    refine sum_le_each fun l mem => ?_
    refine raw_le_result _ l (PortfolioMoney.held (sane _) whole.2.1 mem).1 ?_
    have room := (calm l mem).2
    unfold Exit.NoGainCut at room
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at room
    have inside : l ∈ (positions r.c r.portfolio.key).filter (·.market = l.market) :=
      List.mem_filter.mpr ⟨mem, decide_eq_true rfl⟩
    have one := PortfolioMoney.le_sum (f := fun x => (rawResult (marketAt r.c l.market) x).toNat) inside
    exact Nat.le_trans (Nat.add_le_add_left one _) room
  have more : worthAt r.c r.c r.portfolio.key ≤ worthAt r.c r.after r.portfolio.key := by
    have before : ((positions r.c r.portfolio.key).map (adds r.c)).sum =
        (PortfolioText.Call.sum (·.posPnl.toNat) r.mine : Int) +
          (r.mine.map fun l => rawResult (marketAt r.c l.market) l).sum := by
      unfold adds PortfolioText.Call.sum
      rw [sum_add, sum_cast]
      rfl
    have later : ((positions r.after r.portfolio.key).map (adds r.c)).sum =
        (PortfolioText.Call.sum (·.posPnl.toNat) r.mine' : Int) := by
      unfold PortfolioText.Call.sum
      rw [← sum_cast]
      exact congrArg List.sum (List.map_congr_left zero)
    unfold worthAt
    rw [before, later]
    unfold money
    rw [show portfolioAt r.after r.portfolio.key = r.h' from rfl, show portfolioAt r.c r.portfolio.key = r.h from rfl]
    omega
  rw [ten]
  omega

theorem refresh_fair : FairOpStep IxOp.refreshLeg :=
  of_each Percolator.Core.itself fun d ok sane after dex p is now _ calm => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_fair r (.inl rfl) ok sane after is now calm

theorem liquidate_fair : FairOpStep IxOp.liquidate :=
  of_each Percolator.Core.itself fun d ok sane after dex p is now _ calm => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_fair r (.inr rfl) ok sane after is now calm

/-! ### A takeover -/

/-- The fee is at most the market's share of the value taken. -/
theorem fee_small (a rate : Nat) : a / 10 ^ 6 * rate / 10 ^ 4 * 10 ^ 10 ≤ a * rate := by
  have one := Nat.div_mul_le_self a (10 ^ 6)
  have two := Nat.div_mul_le_self (a / 10 ^ 6 * rate) (10 ^ 4)
  have both := Nat.mul_le_mul_right rate one
  rw [Nat.mul_right_comm] at both
  rw [show (10 : Nat) ^ 10 = 10 ^ 4 * 10 ^ 6 from rfl, ← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ two) both

open Percolator.Core.Audit.TakeoverText (positionAt) in
/-- A sum over the positions of one market is the position there. -/
theorem sum_at {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) (k : Pubkey)
    (g : Rec.Leg → Nat) (none_ : g noPosition = 0) :
    (((positions c p).filter (·.market = k)).map g).sum = g (positionAt c p k) := by
  change ((TradeText.legsIn c p k).map g).sum = _
  unfold positionAt
  rcases TradeDone.one_record (k := k) sane is with h | ⟨l, h, -, -⟩
  · rw [h]
    exact none_.symm
  · rw [h]
    simp

open Percolator.Core.Proofs.TakeoverDone Percolator.Core.Audit.TakeoverText in
theorem takeover_fair {h : Hit} (done : Done h) (sane : ∀ dex, Sane h.before h.pid dex)
    (after : ∀ dex, Sane h.after h.pid dex) (now : PortfolioOf h.after h.pid h.dex h.loser) :
    Fair h.before h.after h.loser := by
  have isL := done.records.1
  obtain ⟨-, -, -, -, gain, -, others⟩ := onlyThisPositionMoves done (sane _)
  have kept := others h.loser List.mem_cons_self
  obtain ⟨some, -⟩ := short_lock done (sane _)
  have paid := (theFee done (sane _)).1
  obtain ⟨gains, other, o, b, op⟩ := opened done (sane _)
  obtain ⟨-, -, -, s, s', took, added, see, -⟩ := seen done (sane _) op
  -- the position that is taken over is a record
  have record : h.x ∈ positions h.before h.loser ∧ h.x.market = h.market := by
    rcases TradeDone.one_record (k := h.market) (sane _) isL with e | ⟨r, e, mem, at_⟩
    · refine absurd ?_ some
      unfold Hit.x positionAt
      rw [e]
      rfl
    · have : h.x = r := by
        unfold Hit.x positionAt
        rw [e]
        rfl
      exact this ▸ ⟨mem, at_⟩
  have still : ∀ l' ∈ positions h.after h.loser, ∃ l ∈ positions h.before h.loser, l.market = l'.market := by
    intro l' mem
    by_cases here : l'.market = h.market
    · exact ⟨h.x, record.1, record.2.trans here.symm⟩
    · exact ⟨l', (kept l' here).mpr mem, rfl⟩
  -- both before and after, no result waits
  have before : ∀ l ∈ positions h.before h.loser, adds h.before l = (l.posPnl.toNat : Int) := fun l mem =>
    settled_adds _ l fun side => (done.upToDate.1.1 l mem side).1
  have later : ∀ l ∈ positions h.after h.loser, adds h.before l = (l.posPnl.toNat : Int) := by
    intro l mem
    refine settled_adds _ l fun side => ?_
    have settled := (settled_after done (sane _) h.loser List.mem_cons_self l mem side).1
    obtain ⟨old, inside, same⟩ := still l mem
    have was : MarketOf h.before h.pid h.dex l.market := same ▸ (((sane _).2.1 _ isL).2.2.2 old inside).1
    have is := (((after _).2.1 _ now).2.2.2 l mem).1
    obtain ⟨-, -, long, short⟩ := (Lend.takeover done was).2 is.2.1
    rw [settled]
    unfold index
    rw [long, short]
  have rest : ∀ k, k ∉ [h.market] → TradeText.legsIn h.after h.loser k = TradeText.legsIn h.before h.loser k := by
    obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, side, -, -⟩ := done.calculation
    exact fun k out => side.others k fun e => out (List.mem_singleton.mpr e)
  -- any sum: only the position in this market moves
  have split_ : ∀ g : Rec.Leg → Nat, g noPosition = 0 → ((positions h.after h.loser).map g).sum + g h.x =
      ((positions h.before h.loser).map g).sum + g h.x' := by
    intro g none_
    have a := TradeDone.sum_split g [h.market] (by simp) (positions h.after h.loser)
    have b := TradeDone.sum_split g [h.market] (by simp) (positions h.before h.loser)
    have same := TradeDone.untraded_sum rest g
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at a b
    rw [sum_at (after _) now h.market g none_] at a
    rw [sum_at (sane _) isL h.market g none_] at b
    change _ = g h.x' + _ at a
    change _ = g h.x + _ at b
    omega
  have gains_ := split_ (·.posPnl.toNat) rfl
  have fees := split_ (fee h.before) (by
    unfold fee
    change (0 : UInt64).toNat * _ * _ = 0
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_mul])
  rw [gain] at gains_
  have feeX : fee h.before h.x = h.x.rawBasis.toNat * h.m.markPrice.toNat * h.m.liqFeeBps.toNat := by
    unfold fee
    rw [record.2]
    rfl
  have feeX' : fee h.before h.x' = h.x'.rawBasis.toNat * h.m.markPrice.toNat * h.m.liqFeeBps.toNat := by
    rcases TradeDone.one_record (k := h.market) (after _) now with e | ⟨r, e, -, at_⟩
    · have : h.x' = noPosition := by
        unfold Hit.x' positionAt
        rw [e]
        rfl
      rw [this]
      unfold fee
      change (0 : UInt64).toNat * _ * _ = (0 : UInt64).toNat * _ * _
      rw [show (0 : UInt64).toNat = 0 from rfl]
      simp only [Nat.zero_mul]
    · have : h.x' = r := by
        unfold Hit.x' positionAt
        rw [e]
        rfl
      unfold fee
      rw [this, at_]
      rfl
  refine ⟨still, ?_⟩
  have worthB : worthAt h.before h.before h.loser =
      money h.before h.loser + (((positions h.before h.loser).map (·.posPnl.toNat)).sum : Nat) := by
    unfold worthAt
    rw [← sum_cast]
    exact congrArg (fun x => (money h.before h.loser : Int) + List.sum x) (List.map_congr_left before)
  have worthA : worthAt h.before h.after h.loser =
      money h.after h.loser + (((positions h.after h.loser).map (·.posPnl.toNat)).sum : Nat) := by
    unfold worthAt
    rw [← sum_cast]
    exact congrArg (fun x => (money h.after h.loser : Int) + List.sum x) (List.map_congr_left later)
  have cashB : money h.before h.loser = cash (portfolioAt h.before h.loser) := rfl
  have cashA : money h.after h.loser = cash (portfolioAt h.after h.loser) := rfl
  -- the fee is on the contracts taken, and at least as many units are gone
  have units : h.x'.rawBasis.toNat + h.qty ≤ h.x.rawBasis.toNat := by
    have := see.rawX
    have := see.few
    have := see.isQty
    omega
  have small := fee_small (h.qty * h.m.markPrice.toNat) h.m.liqFeeBps.toNat
  have value := Nat.mul_le_mul_right h.m.liqFeeBps.toNat (Nat.mul_le_mul_right h.m.markPrice.toNat units)
  rw [Nat.add_mul, Nat.add_mul, ← feeX, ← feeX'] at value
  have part := Nat.min_le_left (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
    (h.x.lockedMm.toNat * h.gone / h.x.rawBasis.toNat)
  rw [worthB, worthA, cashB, cashA]
  unfold feeAt
  generalize min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
    (h.x.lockedMm.toNat * h.gone / h.x.rawBasis.toNat) = taken at paid part
  generalize h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4 = share at small part
  generalize h.qty * h.m.markPrice.toNat * h.m.liqFeeBps.toNat = all at small value
  rw [ten_nat] at small
  rw [ten]
  omega

/-- What a takeover does to a portfolio whose owner did not sign it. -/
theorem taken {h : TakeoverText.Hit} {e : TxEntry} {dex p : Pubkey} (done : TakeoverDone.Done h)
    (signed : TakeoverDone.Signed h e) (sane : ∀ dex, Sane h.before h.pid dex) (after : ∀ dex, Sane h.after h.pid dex)
    (is : PortfolioOf h.before h.pid dex p) (now : PortfolioOf h.after h.pid dex p)
    (no : ¬ Audit.Never.Consented h.before p e) : Fair h.before h.after p := by
  have taker : p ≠ h.taker := fun same => no (same ▸ TakeoverDone.consented signed)
  by_cases loser : p = h.loser
  · subst loser
    have here : dex = h.dex := OtherDexes.one_dex (.inr is) (.inr done.records.1)
    subst here
    exact takeover_fair done sane after now
  · obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, rest⟩ := done.calculation
    refine .left (Untouch.same_data (congrArg (·.data) (rest p ?_)))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun same => not_sized is same done.records.2.2.2.1 (by decide), loser, taker⟩

theorem of_takes {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (shows : ∀ d : Attempt run op 0, d.ok → TradeAttempts.Takes d) : FairOpStep op :=
  of_each routed fun d ok sane after dex p is now no _ => by
    obtain ⟨home, -, there⟩ := shows d ok
    obtain ⟨h, -, isTakeover⟩ := there (sane home)
    obtain ⟨-, done, signed⟩ := isTakeover.over ok
    exact taken (h := TradeAttempts.hitOf d h) done signed sane after is now no

/-! ### Every row -/

/-- A new row of the table makes this fail until it has its own. -/
theorem fairSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, FairOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact of_same Untouch.initDex_same
    | exact of_same Untouch.createMarket_same
    | exact of_same Untouch.price_same
    | exact of_same Untouch.newPfl_same
    | exact of_same (Untouch.deposit_same .portfolio)
    | exact withdraw_fair
    | exact of_same (Untouch.deposit_same .insurance)
    | exact of_same (Untouch.potPayout_same .insurance)
    | exact refresh_fair
    | exact of_trades Percolator.Core.itself TradeSignedAttempts.trades
    | exact liquidate_fair
    | exact clear_fair
    | exact of_same Untouch.windDown_same
    | exact of_takes Percolator.Core.itself TakeoverAttempts.takes
    | exact of_same Untouch.resolve_same
    | exact claim_fair
    | exact closePortfolio_fair
    | exact of_same (Untouch.potPayout_same .reward)
    | exact matcher_fair
    | exact of_trades Percolator.Core.itself TradeWithMatcherAttempts.trades
    | exact of_same (Untouch.deposit_same .buffer)
    | exact of_same (Untouch.potPayout_same .buffer)
    | exact of_same Untouch.closeMarket_same

/-! ### Every history -/

/-- What a history without me does, at the prices of its own end: the steps add up. -/
structure Kept (p : Pubkey) (a b : Chain) : Prop where
  still : ∀ l' ∈ positions b p, ∃ l ∈ positions a p, l.market = l'.market ∧ l.marketId = l'.marketId ∧
    (marketAt b l'.market).markPrice = (marketAt a l'.market).markPrice ∧
    (marketAt b l'.market).liqFeeBps = (marketAt a l'.market).liqFeeBps
  cost : (worth a p - worth b p) * 10 ^ 10 ≤ (feeOnAll a p : Int) - feeOnAll b p

theorem Kept.refl (p : Pubkey) (a : Chain) : Kept p a a :=
  ⟨fun l mem => ⟨l, mem, rfl, rfl, rfl, rfl⟩, by simp⟩

theorem Kept.trans {p : Pubkey} {a b c : Chain} (one : Kept p a b) (two : Kept p b c) : Kept p a c := by
  refine ⟨fun l mem => ?_, ?_⟩
  · obtain ⟨m, hm, k, i, mark, rate⟩ := two.still l mem
    obtain ⟨n, hn, k', i', mark', rate'⟩ := one.still m hm
    rw [k] at mark' rate'
    exact ⟨n, hn, k'.trans k, i'.trans i, mark.trans mark', rate.trans rate'⟩
  · have first := one.cost
    have then_ := two.cost
    rw [ten] at first then_ ⊢
    omega

/-- The prices of my markets are the same after the step. -/
theorem Fair.kept {p : Pubkey} {a b : Chain} (fair : Fair a b p)
    (stay : ∀ l' ∈ positions b p, (marketAt b l'.market).markPrice = (marketAt a l'.market).markPrice ∧
      (marketAt b l'.market).liqFeeBps = (marketAt a l'.market).liqFeeBps ∧
      (marketAt b l'.market).kLong = (marketAt a l'.market).kLong ∧
      (marketAt b l'.market).kShort = (marketAt a l'.market).kShort)
    (ids : ∀ l' ∈ positions b p, ∀ l ∈ positions a p, l.market = l'.market → l.marketId = l'.marketId) :
    Kept p a b := by
  refine ⟨fun l mem => ?_, ?_⟩
  · obtain ⟨m, hm, k⟩ := fair.still l mem
    exact ⟨m, hm, k, ids l mem m hm k, (stay l mem).1, (stay l mem).2.1⟩
  · have worthB : worth b p = worthAt a b p := by
      unfold worth worthAt adds
      refine congrArg (fun x => (money b p : Int) + List.sum x) (List.map_congr_left fun l mem => ?_)
      obtain ⟨-, -, long, short⟩ := stay l mem
      unfold rawResult index
      rw [long, short]
    have feeB : feeOnAll b p = feeAt a b p := by
      unfold feeOnAll feeAt fee
      refine congrArg List.sum (List.map_congr_left fun l mem => ?_)
      rw [(stay l mem).1, (stay l mem).2.1]
    rw [worthB, feeB]
    exact fair.cost

/-- The data of my portfolio and of my markets stays. -/
theorem kept_quiet {pid dex p : Pubkey} {a b : Chain} (quiet : Never.Quiet pid a b) (sane : Sane a pid dex)
    (is : PortfolioOf a pid dex p) : PortfolioOf b pid dex p ∧ Kept p a b := by
  obtain ⟨owner, data, -⟩ := quiet.stays p is.1 (sane.2.2.2 p (.inr (.inr is)))
  have held : positions b p = positions a p := by
    unfold positions
    rw [data]
  refine ⟨⟨owner, ?_, ?_, ?_⟩, ?_⟩
  · rw [data]
    exact is.2.1
  · rw [data]
    exact is.2.2.1
  · unfold portfolioAt
    rw [data]
    exact is.2.2.2
  have once := (sane.2.1 p is).2.2.1
  refine (Fair.left (Untouch.same_data data)).kept (fun l mem => ?_) fun l mem m hm k => ?_
  · have market := ((sane.2.1 p is).2.2.2 l (held ▸ mem)).1
    have same := (quiet.stays l.market market.1 (sane.2.2.2 _ (.inr (.inl market)))).2.1
    have record : marketAt b l.market = marketAt a l.market := by
      unfold marketAt
      rw [same]
    rw [record]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [((sane.2.1 p is).2.2.2 m hm).2.1, ((sane.2.1 p is).2.2.2 l (held ▸ mem)).2.1, k]

/-- One step without me. -/
theorem kept_step {dep : Deployment} {dex p : Pubkey} {a b : Chain} {e : TxEntry}
    (reached : Reached Percolator.Core.program dep a) (is : PortfolioOf a dep.progId dex p)
    (step : StepWithout dep p a e b) : PortfolioOf b dep.progId dex p ∧ Kept p a b := by
  obtain ⟨one, no, mine⟩ := step
  have sane := (Never.reached_sane Never.opsStep reached).2
  have numbered := Never.reached_numbered Never.opsStep reached
  cases e with
  | other q => exact kept_quiet (Never.quiet_other reached.2.1 one) (sane dex) is
  | ours metas sg data calls =>
    have after := (Never.opsStep dep a b metas sg data calls reached numbered sane one).2 dex
    have now := (Never.opsPortfolio dep a b metas sg data calls reached numbered one dex p is
      ((sane dex).2.2.2 p (.inr (.inr is))) (unsigned no)).1
    have listed := by
      obtain ⟨bounds, ran⟩ := one.ran
      rw [reached.1] at ran
      exact (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    have fair := fairSteps _ listed dep dex p a b metas sg data calls reached rfl one is no
      fun l mem => (mine l mem).2
    have markets : ∀ l' ∈ positions b p, Lend.SamePrices (marketAt a l'.market) (marketAt b l'.market) ∧
        Audit.Never.OnlyMarketCounters (marketAt a l'.market) (marketAt b l'.market) := by
      intro l' mem
      obtain ⟨l, inside, same⟩ := fair.still l' mem
      have was := (((sane dex).2.1 p is).2.2.2 l inside).1
      rw [same] at was
      refine QuietPrices.stay ⟨reached, (numbered.markets dex _ was).1.1, one⟩ was
        ((after.2.1 p now).2.2.2 l' mem).1 ?_
      rw [← same]
      exact (mine l inside).1
    refine ⟨now, fair.kept (fun l' mem => ?_) fun l' mem l inside k => ?_⟩
    · obtain ⟨⟨mark, -, long, short⟩, rules⟩ := markets l' mem
      refine ⟨mark, ?_, long, short⟩
      unfold Audit.Never.OnlyMarketCounters at rules
      rw [rules]
    · obtain ⟨-, rules⟩ := markets l' mem
      rw [(((sane dex).2.1 p is).2.2.2 l inside).2.1, ((after.2.1 p now).2.2.2 l' mem).2.1, k]
      unfold Audit.Never.OnlyMarketCounters at rules
      rw [rules]

theorem kept {dep : Deployment} {dex p : Pubkey} {c c' : Chain} {es : List TxEntry}
    (reached : Reached Percolator.Core.program dep c) (is : PortfolioOf c dep.progId dex p)
    (path : HistoryPath (StepWithout dep p) c es c') : PortfolioOf c' dep.progId dex p ∧ Kept p c c' := by
  have next : ∀ {a b : Chain} {fs : List TxEntry}, Reached Percolator.Core.program dep a →
      HistoryPath (EntryStep dep) a fs b → Reached Percolator.Core.program dep b := by
    rintro a b fs ⟨entry, ne, c₀, history, fresh, old⟩ more
    exact ⟨entry, ne, c₀, _, fresh, Never.path_append old more⟩
  induction path with
  | nil c => exact ⟨is, .refl p c⟩
  | entry step _ ih =>
    obtain ⟨now, first⟩ := kept_step reached is step
    obtain ⟨end_, rest⟩ := ih (next reached (.entry step.1 (.nil _))) now
    exact ⟨end_, first.trans rest⟩
  | reap _ ih =>
    obtain ⟨now, first⟩ := kept_quiet (Never.quiet_reap reached.2.1)
      ((Never.reached_sane Never.opsStep reached).2 dex) is
    obtain ⟨end_, rest⟩ := ih (next reached (.reap (.nil _))) now
    exact ⟨end_, first.trans rest⟩
  | time slot accts _ ih =>
    obtain ⟨now, first⟩ := kept_quiet (Never.quiet_time accts)
      ((Never.reached_sane Never.opsStep reached).2 dex) is
    obtain ⟨end_, rest⟩ := ih (next reached (.time slot accts (.nil _))) now
    exact ⟨end_, first.trans rest⟩

/-- **Sentence 1.** -/
theorem atMostOneFee : AtMostOneFee :=
  fun _ _ _ _ _ _ reached is path => (kept reached is path).2.cost

/-- **Sentence 2.** -/
theorem allUnitsNoCost : AllUnitsNoCost := by
  intro dep dex p c c' es reached is path all
  obtain ⟨-, whole⟩ := kept reached is path
  have mine := ((Never.reached_sane Never.opsStep reached).2 dex).2.1 p is
  have fees : feeOnAll c p ≤ feeOnAll c' p := by
    refine sum_le_by _ _ mine.2.2.1 fun l mem => ?_
    by_cases flat : l.side = SIDE_FLAT
    · refine .inl ?_
      rw [(mine.2.2.2 l mem).2.2.2.2.1.mp flat, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_mul]
    · obtain ⟨l', now, id_, units⟩ := all l mem flat
      obtain ⟨m, inside, k, i, mark, rate⟩ := whole.still l' now
      obtain rfl : m = l := Covered.one_of mine.2.2.1 inside mem (i.trans id_)
      refine .inr ⟨l', now, id_, Nat.le_of_eq ?_⟩
      rw [units, mark, rate, k]
  have cost := whole.cost
  rw [ten] at cost
  omega

end Percolator.Core.Proofs.Strangers

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Strangers."
