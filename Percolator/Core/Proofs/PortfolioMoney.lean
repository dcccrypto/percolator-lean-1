import Percolator.Core.Proofs.PortfolioRan
import Percolator.Core.Proofs.PortfolioLegs
import Percolator.Core.Proofs.PortfolioClosed

/-! # Refresh and mode 0: where the money goes -/
namespace Percolator.Core.Proofs.PortfolioMoney
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit (sideContracts sideUnits marginNeeded)
open Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.PortfolioLegs
open Percolator.Core.Proofs.PortfolioBooked (mine)
open Percolator.Core.Proofs.PortfolioMarkets
open Percolator.Core.Proofs.PortfolioAttempt (facts)
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128
open Percolator.Core.Audit.PortfolioText.Call (sum)

variable {op : UInt8} (r : Call op)

abbrev at_ (l : Rec.Leg) : Position := positionOf l (r.m l) r.c.slot

theorem le_sum {α : Type} {f : α → Nat} : ∀ {l : List α} {a : α}, a ∈ l → f a ≤ (l.map f).sum
  | b :: l, a, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (le_sum h) (Nat.le_add_left ..)

/-- One position is a part of the sums of its market. -/
theorem held {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) {l : Rec.Leg}
    (member : l ∈ positions c p) : l.posPnl.toNat ≤ (marketAt c l.market).totalPosPnl.toNat ∧
      (l.rawBasis.toNat = 0 ∨ (sideUnits l (marketAt c l.market)).toNat ≠ 0) := by
  obtain ⟨isM, -, -, sides, flat, -⟩ := (sane.2.1 p isP).2.2.2 l member
  obtain ⟨long, short, owed, -⟩ := sane.1 [p] (by simp) (by simpa using isP) l.market isM
  have inside : l ∈ (positions c p).filter (·.market = l.market) := List.mem_filter.mpr ⟨member, by simp⟩
  simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at long short owed
  refine ⟨Nat.le_trans (le_sum (f := fun l : Rec.Leg => l.posPnl.toNat) inside) owed, ?_⟩
  have a := Nat.le_trans (le_sum (f := units SIDE_LONG) inside) long
  have b := Nat.le_trans (le_sum (f := units SIDE_SHORT) inside) short
  unfold units at a b
  unfold sideUnits
  rcases sides with s | s | s
  · left
    rw [flat.mp s]
    rfl
  · rw [s] at a ⊢
    simp only [↓reduceIte, beq_self_eq_true] at a ⊢
    omega
  · rw [s] at b ⊢
    simp only [↓reduceIte, show (SIDE_SHORT == SIDE_LONG) = false by decide, Bool.false_eq_true] at b ⊢
    omega

theorem gain_eq (l : Rec.Leg) : gainOf (at_ r l) = r.gain l := by
  unfold gainOf gain
  rw [booked_same]
  rfl
theorem loss_eq (l : Rec.Leg) : lossOf (at_ r l) = r.loss l := by
  unfold lossOf loss
  rw [booked_same]
  rfl
theorem debt_eq (l : Rec.Leg) : debtOf (at_ r l) = r.debt l := by
  unfold debtOf
  rw [loss_eq]
  rfl

structure Same (l : Rec.Leg) : Prop where
  need : needOf (at_ r l) = mm l (r.m l)
  openNeed : openOf (at_ r l) = im l (r.m l)
  kept : keptOf (at_ r l) = r.kept l
  paid : paidOf (at_ r l) = r.paid l
  lacks : lacksOf (at_ r l) = r.lacks l
  freed : freedOf (at_ r l) = r.left l - r.kept l + r.paid l

theorem same (h : Sane r.c r.pid r.dex.key) (isP : PortfolioOf r.c r.pid r.dex.key r.portfolio.key) {l : Rec.Leg}
    (member : l ∈ r.mine) : Same r l := by
  obtain ⟨owed, some⟩ := held h isP member
  have need : needOf (at_ r l) = mm l (r.m l) := margin_same some
  have kept : keptOf (at_ r l) = r.kept l := by
    unfold keptOf
    rw [need, loss_eq]
    rfl
  have paid : paidOf (at_ r l) = r.paid l := by
    unfold paidOf Call.paid Positions.payable
    rw [gain_eq, funds_same]
    have amount : (at_ r l).pool.owed.toNat + r.gain l - (at_ r l).trader.unpaid.toNat =
        (r.m l).totalPosPnl.toNat - l.posPnl.toNat + r.gain l := by
      change (r.m l).totalPosPnl.toNat + _ - l.posPnl.toNat = _
      change _ ≤ (r.m l).totalPosPnl.toNat at owed
      omega
    have active : (at_ r l).terms.active = true ↔ (r.m l).status = STATUS_ACTIVE := beq_iff_eq
    have pool : (at_ r l).pool.cash.toNat = (r.m l).realizedPool.toNat := rfl
    simp only [amount, active, pool, ne_eq]
    by_cases on : (r.m l).status = STATUS_ACTIVE
    · simp only [on, true_and, not_true_eq_false, ↓reduceIte]
    · simp only [on, false_and, not_false_eq_true, ↓reduceIte]
  refine ⟨need, margin_same some, kept, paid, ?_, ?_⟩
  · unfold lacksOf
    rw [need, kept]
    rfl
  · unfold freedOf
    rw [kept, paid, loss_eq]
    rfl

/-! ### The list of my positions, and the sums over it -/

/-- `L` are my positions in ascending market number; `ps` are the positions that the call computes with. -/
structure Listed (L : List Rec.Leg) (ps : List Position) : Prop where
  perm : L.Perm r.mine
  up : L.Pairwise (fun a b => a.marketId < b.marketId)
  list : ps = L.map (at_ r)

variable {r}

theorem Listed.sums {L : List Rec.Leg} {ps : List Position} (h : Listed r L ps) {f : Position → Nat} {g : Rec.Leg → Nat}
    (each : ∀ l ∈ r.mine, f (at_ r l) = g l) : total f ps = sum g r.mine := by
  unfold total sum
  rw [h.list, List.map_map]
  exact (congrArg List.sum (List.map_congr_left fun l m => each l (h.perm.mem_iff.mp m))).trans (h.perm.map g).sum_nat

theorem Listed.before {L : List Rec.Leg} {ps : List Position} (h : Listed r L ps) {f : Position → Nat} {g :
    Rec.Leg → Nat}
    (each : ∀ l ∈ r.mine, f (at_ r l) = g l) (i : Nat) (hi : i < L.length) :
    total f (ps.take i) = sum g (r.older L[i]) := by
  unfold total sum Call.older
  rw [h.list, ← List.map_take, List.map_map, older_sum h.perm h.up g i hi]
  exact congrArg List.sum (List.map_congr_left fun l m => each l (h.perm.mem_iff.mp (List.mem_of_mem_take m)))

theorem Listed.free {L : List Rec.Leg} {ps : List Position} (h : Listed r L ps) (sane : Sane r.c r.pid r.dex.key)
    (isP : PortfolioOf r.c r.pid r.dex.key r.portfolio.key) :
    freeOf (portfolioAt r.c r.portfolio.key).capital ps = r.free := by
  unfold freeOf Call.free
  rw [h.sums fun l m => (same r sane isP m).freed]
  rfl

theorem Listed.missing {L : List Rec.Leg} {ps : List Position} (h : Listed r L ps) (sane : Sane r.c r.pid r.dex.key)
    (isP : PortfolioOf r.c r.pid r.dex.key r.portfolio.key) (i : Nat) (hi : i < L.length) (hp : i < ps.length) :
    missingOf (portfolioAt r.c r.portfolio.key).capital ps i hp = r.missing L[i] := by
  have here : ps[i] = at_ r L[i] := by
    simp only [h.list, List.getElem_map]
  unfold missingOf Call.missing
  rw [h.free sane isP, h.before (fun l _ => debt_eq r l) i hi, here, debt_eq]

theorem Listed.at_ {L : List Rec.Leg} {ps : List Position} (h : Listed r L ps) {l : Rec.Leg} (member : l ∈ r.mine) :
    ∃ (i : Nat) (hi : i < L.length) (hp : i < ps.length), L[i] = l ∧ ps[i] = at_ r l := by
  obtain ⟨i, hi, is⟩ := List.mem_iff_getElem.mp (h.perm.mem_iff.mpr member)
  refine ⟨i, hi, by rw [h.list, List.length_map]; exact hi, is, ?_⟩
  simp only [h.list, List.getElem_map, is]

/-! ### What each call does to one position and its market -/

/-- The refresh: all debts are paid; `q` is the position afterwards. -/
theorem refresh_each {r : Call IxOp.refreshLeg} (h : r.Happened) :
    sum r.debt r.mine ≤ r.free ∧ ∀ l ∈ r.mine, r.missing l = 0 ∧ ∃ q : Position,
      marketAt r.after l.market = withPool (r.m l) q.pool ∧
      BookedTo (at_ r l) q (r.loss l) (r.kept l + min (r.lacks l) (r.spare - sum r.lacks (r.older l))) := by
  obtain ⟨ok, sane⟩ := h
  have ran := PortfolioRan.refresh_ran ok
  have isP := (facts Impl.PortfolioProgram.refresh.wellFormed r ran).1.pfl
  obtain ⟨list, perm, up, markets⟩ := mine_legs Impl.PortfolioProgram.refresh.wellFormed r ran sane
  obtain ⟨free, res, computed, length, each⟩ := refresh_markets Impl.PortfolioProgram.refresh.wellFormed r ran ok
  have listed : Listed r (legs r) (mine r) := ⟨perm, up, list⟩
  obtain ⟨enough, -, size, booked⟩ := refreshAll_exact computed
  have debts := listed.sums (f := debtOf) (fun l _ => debt_eq r l)
  have all : freeOf (portfolioAt r.c (r.key 1)).capital (mine r) = r.free := listed.free sane isP
  refine ⟨by rw [← debts, ← all]; exact enough, fun l member => ?_⟩
  obtain ⟨i, hi, hm, rfl, here⟩ := listed.at_ member
  have hr : i < res.length := size ▸ hm
  have hp : i < (r.passed Rec.Market.readBytes).length := length ▸ hr
  have key : (r.passed Rec.Market.readBytes)[i].key = (legs r)[i].market := by
    have := congrArg (fun l => l[i]?) markets
    simpa [hi, hp] using this.symm
  have s := same r sane isP member
  refine ⟨(listed.missing sane isP i hi hm).symm.trans (missing_none enough i hm), res[i], key ▸ each i hp hr, ?_⟩
  obtain ⟨-, b⟩ := booked i hm
  rw [here, loss_eq, s.kept, s.lacks, all, debts, listed.before (fun l m => (same r sane isP m).lacks) i hi] at b
  exact b

/-- Closing: `q` is the position after its debt was paid as far as possible, and `q'` after it was closed if a part is
    missing. -/
theorem close_each {r : Call IxOp.liquidate} (h : r.Happened) (_ : r.isClose) :
    r.free < sum r.debt r.mine ∧ ∀ l ∈ r.mine, ∃ q q' : Position, q.debt.toNat = r.missing l ∧
      BookedTo (at_ r l) q (r.loss l - r.missing l) (r.kept l) ∧ (closeIfBroke q).eval = .ok q' ∧
      Left (l.side == SIDE_LONG) (r.m l) q q' (marketAt r.after l.market) := by
  obtain ⟨ok, sane⟩ := h
  have ran := PortfolioRan.close_ran ok
  have isP := (facts Impl.PortfolioProgram.closeBroken.wellFormed r ran).1.pfl
  obtain ⟨list, perm, up, markets⟩ := mine_legs Impl.PortfolioProgram.closeBroken.wellFormed r ran sane
  obtain ⟨free, w, st, u, res, computed, settled, ⟨left, paid⟩, lengths, length, each⟩ :=
    close_markets Impl.PortfolioProgram.closeBroken.wellFormed r ran ok
  have listed : Listed r (legs r) (mine r) := ⟨perm, up, list⟩
  have short := (closeAll_exact computed).1
  obtain ⟨-, -, -, size, booked⟩ := paid_exact settled paid
  have debts := listed.sums (f := debtOf) (fun l _ => debt_eq r l)
  have all : freeOf (portfolioAt r.c (r.key 1)).capital (mine r) = r.free := listed.free sane isP
  refine ⟨by rw [← debts, ← all]; exact short, fun l member => ?_⟩
  obtain ⟨i, hi, hm, rfl, here⟩ := listed.at_ member
  have hu : i < u.length := size ▸ hm
  have hp : i < (r.passed Rec.Market.readBytes).length := lengths ▸ hu
  have hr : i < res.length := length ▸ hp
  have key : (r.passed Rec.Market.readBytes)[i].key = (legs r)[i].market := by
    have := congrArg (fun l => l[i]?) markets
    simpa [hi, hp] using this.symm
  have side : (Percolator.Core.Proofs.PortfolioBooked.placeAt (Percolator.Core.Proofs.PortfolioBooked.tableOf r)
      (Percolator.Core.Proofs.PortfolioBooked.recordOf (Percolator.Core.Proofs.PortfolioBooked.tableOf r)
        (r.passed Rec.Market.readBytes)[i].key)).side = (legs r)[i].side := by
    rw [placeAt_leg]
    simp only [legs, List.getElem_map]
  have s := same r sane isP member
  obtain ⟨debt, b⟩ := booked i hm
  have miss : missingOf (portfolioAt r.c (r.key 1)).capital (mine r) i hm = r.missing (legs r)[i] :=
    listed.missing sane isP i hi hm
  rw [miss] at debt b
  rw [here, loss_eq, s.kept] at b
  obtain ⟨last, leaves⟩ := each i hp hu hr
  rw [side, key] at leaves
  exact ⟨u[i], res[i], debt, b, last, leaves⟩

/-- The market's money is the money that the position holds afterwards. -/
theorem left_money {long : Bool} {m m' : Rec.Market} {q q' : Position} (h : Left long m q q' m') :
    q'.pool = ⟨m'.realizedPool, m'.insurance, m'.totalPosPnl, m'.insFronted⟩ ∧
    m'.buffer = q'.rest.buffer ∧ m'.activeLegs = q'.rest.openPositions := by
  have all : ∃ st, m' = withSides long m q' st := by
    unfold Left at h
    split at h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨st, rfl⟩ := all
  cases long <;> exact ⟨rfl, rfl, rfl⟩

/-- The two cases of the closing call. -/
theorem last_cases {q q' : Position} (h : (closeIfBroke q).eval = .ok q') :
    (q.debt = 0 ∧ q' = q) ∨ (q.debt ≠ 0 ∧ (close q).eval = .ok q') := by
  unfold closeIfBroke at h
  rw [Scalar.eval_ite] at h
  by_cases none : q.debt = 0
  · rw [decide_eq_true none] at h
    exact .inl ⟨none, (Except.ok.inj h).symm⟩
  · rw [decide_eq_false none] at h
    exact .inr ⟨none, h⟩

/-! ### Sentences -/

theorem brokeIsRefused : BrokeIsRefused := by
  intro op r isR h l member broke
  cases isR
  have := ((refresh_each h).2 l member).1
  unfold Call.Broke at broke
  omega

theorem marketMoney : MarketMoney := by
  intro op r which h l member
  rcases which with isR | isC
  · cases isR
    obtain ⟨none, q, after, b⟩ := (refresh_each h).2 l member
    have p := (same r h.2 (facts Impl.PortfolioProgram.refresh.wellFormed r (PortfolioRan.refresh_ran h.1)).1.pfl
      member).paid
    obtain ⟨⟨cash, insurance, lent⟩, owed, -⟩ := b
    rw [p] at cash insurance lent owed
    rw [gain_eq] at owed
    have small := p ▸ paid_le (at_ r l)
    rw [gain_eq] at small
    dsimp only
    rw [after, none, Nat.zero_min, Nat.sub_zero, Nat.add_zero]
    refine ⟨cash, insurance, lent, rfl, ?_⟩
    change q.pool.owed.toNat + l.posPnl.toNat + _ = (r.m l).totalPosPnl.toNat + _ at owed
    change q.pool.owed.toNat + _ = _
    omega
  · obtain ⟨rfl, -⟩ := id isC
    obtain ⟨q, q', debt, b, last, leaves⟩ := (close_each h isC).2 l member
    have p := (same r h.2 (facts Impl.PortfolioProgram.closeBroken.wellFormed r (PortfolioRan.close_ran h.1)).1.pfl
      member).paid
    obtain ⟨flows, owed, -, -, -, -, -, -, -, rest, -⟩ := b
    have small := paid_le (at_ r l)
    have excl := gain_or_loss (at_ r l)
    rw [p] at flows owed small
    rw [gain_eq] at owed small excl
    rw [loss_eq] at excl
    obtain ⟨money, buffer, -⟩ := left_money leaves
    have done : Flows (at_ r l).pool q'.pool (r.loss l - r.missing l + min (r.missing l) (r.m l).buffer.toNat)
          (r.paid l) ∧ q'.pool.owed = q.pool.owed ∧
        q'.rest.buffer.toNat + min (r.missing l) (r.m l).buffer.toNat = (r.m l).buffer.toNat := by
      have sameBuffer : q.rest.buffer = (r.m l).buffer := by rw [rest]; rfl
      rcases last_cases last with ⟨none, rfl⟩ | ⟨some, closes⟩
      · have none : r.missing l = 0 := by rw [← debt, none]; rfl
        rw [none, Nat.zero_min, Nat.add_zero, Nat.add_zero, sameBuffer]
        exact ⟨none ▸ flows, rfl, rfl⟩
      · obtain ⟨f, o, b1⟩ := close_exact closes
        rw [debt, sameBuffer] at f b1
        have positive : 0 < r.missing l := by
          rw [← debt]
          exact Nat.pos_of_ne_zero fun z => some (eq_zero z)
        have part : r.missing l ≤ r.loss l := Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)
        exact ⟨flows.trans f (.inr (by omega)), o, b1⟩
    obtain ⟨⟨cash, insurance, lent⟩, sameOwed, buffers⟩ := done
    rw [sameOwed.symm] at owed
    rw [money] at cash insurance lent owed
    dsimp only
    rw [buffer]
    refine ⟨cash, insurance, lent, buffers, ?_⟩
    change (marketAt r.after l.market).totalPosPnl.toNat + l.posPnl.toNat + _ = (r.m l).totalPosPnl.toNat + _ at owed
    omega

/-- The part of sentence 11 that is about the call: something is broke. -/
theorem somethingIsBroke {r : Call IxOp.liquidate} (h : r.Happened) (isC : r.isClose) : ∃ l ∈ r.mine, r.Broke l := by
  have short := (close_each h isC).1
  obtain ⟨ok, sane⟩ := h
  have ran := PortfolioRan.close_ran ok
  have isP := (facts Impl.PortfolioProgram.closeBroken.wellFormed r ran).1.pfl
  obtain ⟨list, perm, up, -⟩ := mine_legs Impl.PortfolioProgram.closeBroken.wellFormed r ran sane
  have listed : Listed r (legs r) (mine r) := ⟨perm, up, list⟩
  rw [← listed.sums (f := debtOf) (fun l _ => debt_eq r l), ← listed.free sane isP] at short
  obtain ⟨i, hi, some⟩ := missing_some short
  have hl : i < (legs r).length := by rwa [list, List.length_map] at hi
  exact ⟨(legs r)[i], perm.mem_iff.mp (List.getElem_mem hl), listed.missing sane isP i hl hi ▸ some⟩

theorem closedAtAYoungPrice : ClosedAtAYoungPrice := by
  intro op r isC h l member broke
  obtain ⟨rfl, -⟩ := id isC
  obtain ⟨q, q', debt, b, last, -⟩ := (close_each h isC).2 l member
  rcases last_cases last with ⟨none, -⟩ | ⟨-, closes⟩
  · rw [none] at debt
    exact absurd broke (by unfold Call.Broke; rw [← debt]; exact Nat.lt_irrefl 0)
  · simp only [close, Scalar.eval_ok_bind] at closes
    obtain ⟨_, may, -⟩ := closes
    have may := require_ok may
    rw [b.same.2.2.1] at may
    change ((r.m l).status == STATUS_WINDDOWN || ((r.m l).status == STATUS_ACTIVE &&
      young (r.m l).markPrice r.c.slot (r.m l).lastOracleSlot (r.m l).maxStaleness)) = true at may
    rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, young_iff] at may
    exact may

theorem withPool_moves (m : Rec.Market) (p : Pool) : OnlyMoneyMoved m (withPool m p) := rfl

/-- The first half of sentence 9: in the market of a position that is not broke only money moves. -/
theorem onlyMoneyMoves {r : Call op} (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (member :
    l ∈ r.mine)
    (fine : ¬ r.Broke l) : OnlyMoneyMoved (r.m l) (marketAt r.after l.market) := by
  rcases which with isR | isC
  · cases isR
    obtain ⟨-, q, after, -⟩ := (refresh_each h).2 l member
    exact after ▸ withPool_moves ..
  · obtain ⟨rfl, -⟩ := id isC
    obtain ⟨q, q', debt, b, last, leaves⟩ := (close_each h isC).2 l member
    have none : q.debt = 0 := eq_zero (by unfold Call.Broke at fine; omega)
    rcases last_cases last with ⟨-, rfl⟩ | ⟨some, -⟩
    · unfold Left at leaves
      rw [ite_eq_left none] at leaves
      obtain ⟨-, -, -, -, -, -, -, -, side, rest, -⟩ := b
      have eq : marketAt r.after l.market = withPool (r.m l) q'.pool := by
        rw [leaves]
        unfold withSides
        rw [side, rest]
        unfold at_ positionOf sideContracts sideUnits
        by_cases long : l.side = SIDE_LONG
        · simp only [long, beq_self_eq_true, ↓reduceIte]
          rfl
        · simp only [long, beq_eq_false_iff_ne.mpr long, Bool.false_eq_true, ↓reduceIte]
          rfl
      exact eq ▸ withPool_moves ..
    · exact absurd none some

private theorem nonzero (x : UInt64) : x ≠ 0 ↔ x.toNat ≠ 0 := not_congr UInt64.toNat_inj.symm

theorem othersInTheMarket : OthersInTheMarket := by
  intro op r isC h l member broke
  have age := closedAtAYoungPrice r isC h l member broke
  obtain ⟨rfl, -⟩ := id isC
  have isP := (facts Impl.PortfolioProgram.closeBroken.wellFormed r (PortfolioRan.close_ran h.1)).1.pfl
  have limits := (h.2.2.2.1 _ ((h.2.2.1 _ isP).2.2.2 l member).1).1
  obtain ⟨equal, oiL, oiS, -⟩ := limits
  obtain ⟨q, q', debt, b, last, leaves⟩ := (close_each h isC).2 l member
  have some : q.debt ≠ 0 := fun z => by
    rw [z] at debt
    unfold Call.Broke at broke
    rw [← debt] at broke
    exact Nat.lt_irrefl 0 broke
  obtain ⟨-, closes⟩ := (last_cases last).resolve_left fun z => some z.1
  have money := left_money leaves
  unfold Left at leaves
  rw [ite_eq_right some] at leaves
  have after := leaves
  obtain ⟨-, -, -, -, -, -, -, terms, side, rest, units⟩ := b
  have few : q.side.contracts.toNat < 2 ^ 50 := by
    rw [side]
    change (sideContracts l (r.m l)).toNat < _
    have a := UInt64.le_iff_toNat_le.mp oiL
    have b := UInt64.le_iff_toNat_le.mp oiS
    have c : MAX_OI.toNat = 10000000000000 := by decide
    unfold sideContracts
    split
    · exact Nat.lt_of_le_of_lt a (by omega)
    · exact Nat.lt_of_le_of_lt b (by omega)
  obtain ⟨-, -, -, buffer, -, -, -, -, le, contractsLeft, unitsLeft, -, openLeft, otherUnits, active, others⟩ :=
    close_ok few closes
  have gone : contractsDown q.side q.trader.units = contracts l (r.m l) := by
    rw [side, units]
    rfl
  rw [gone] at le contractsLeft
  rw [side] at le contractsLeft unitsLeft
  rw [units, show (at_ r l).trader.units = l.rawBasis from rfl] at unitsLeft
  rw [rest] at openLeft otherUnits others buffer contractsLeft
  rw [terms] at active
  have wasActive : (at_ r l).terms.active = true ↔ (r.m l).status = STATUS_ACTIVE := beq_iff_eq
  rw [wasActive] at active
  have one : ADL_ONE.toNat = 1000000000 := by decide
  have least : ADL_MIN.toNat = 1000000 := by decide
  have differ : STATUS_ACTIVE ≠ STATUS_WINDDOWN := by decide
  have zero : (marketAt r.after l.market).buffer = 0 ↔ q'.rest.buffer.toNat = 0 := by
    rw [money.2.1]
    exact UInt64.toNat_inj.symm
  have opens := money.2.2
  dsimp only
  rw [zero]
  have legsLeft : (marketAt r.after l.market).activeLegs.toNat + 1 = (r.m l).activeLegs.toNat := by
    rw [opens]
    exact openLeft
  -- the status afterwards
  have status : (marketAt r.after l.market).status = if q'.terms.active then STATUS_ACTIVE else STATUS_WINDDOWN := by
    rw [after]
    cases l.side == SIDE_LONG <;> rfl
  have stays : (marketAt r.after l.market).status = STATUS_ACTIVE ↔ q'.terms.active = true := by
    rw [status]
    cases q'.terms.active <;> simp [differ.symm]
  have ends : (marketAt r.after l.market).status = STATUS_WINDDOWN ↔ ¬ q'.terms.active = true := by
    rw [status]
    cases q'.terms.active <;> simp [differ]
  have either : (marketAt r.after l.market).status = (r.m l).status ∨
      (marketAt r.after l.market).status = STATUS_WINDDOWN := by
    by_cases a : q'.terms.active = true
    · exact .inl ((stays.mpr a).trans (active.mp a).1.symm)
    · exact .inr (ends.mpr a)
  have was : (r.m l).status = STATUS_WINDDOWN ↔ ¬ (r.m l).status = STATUS_ACTIVE :=
    ⟨fun h g => differ (g.symm.trans h), fun h => age.resolve_right fun g => h g.1⟩
  have cut (n own other : Nat) : CutTooFar n own other ↔ TooFar n own other := by
    unfold CutTooFar TooFar
    rw [one, least]
    omega
  have both (on : q'.terms.active = true) : (r.m l).oiShort = (r.m l).oiLong := (equal (active.mp on).1).symm
  have downs : ¬ q'.terms.active = true ↔ ¬ (r.m l).status = STATUS_ACTIVE ∨ q'.rest.buffer.toNat = 0 := by
    rw [active, Decidable.not_and_iff_not_or_not, Decidable.not_not]
  simp only [stays, ends, was, cut]
  refine ⟨?_, legsLeft, by rw [← ends]; exact either, downs, ?_⟩
  · rw [after]
    cases l.side == SIDE_LONG <;> rfl
  by_cases long : l.side = SIDE_LONG
  · have side : (l.side == SIDE_LONG) = true := beq_iff_eq.mpr long
    rw [side] at after
    have oi : (at_ r l).side.contracts = (r.m l).oiLong := by
      change sideContracts l (r.m l) = _
      unfold sideContracts
      rw [side]
      rfl
    have raw : (at_ r l).side.units = (r.m l).rawBasisLong := by
      change sideUnits l (r.m l) = _
      unfold sideUnits
      rw [side]
      rfl
    have oo : (at_ r l).rest.contracts = (r.m l).oiShort := ite_eq_left long
    have ou : (at_ r l).rest.units = (r.m l).rawBasisShort := ite_eq_left long
    rw [oi] at le contractsLeft
    rw [raw] at unitsLeft
    rw [oo] at others
    rw [ou] at contractsLeft otherUnits
    simp only [long, ↓reduceIte]
    rw [after]
    simp only [withSides, withPool, ↓reduceIte]
    refine ⟨by omega, rfl, fun on => ?_, fun off => ?_⟩
    · rw [ite_eq_left on] at others
      refine ⟨others, ?_⟩
      exact contractsLeft.trans (ite_congr (by simp only [nonzero, on, true_and]) (fun _ => rfl) fun _ => rfl)
    · rw [ite_eq_right off] at others
      rw [ite_eq_right fun c => off c.1] at contractsLeft
      exact ⟨contractsLeft, by rw [others]; rfl⟩
  · have side : (l.side == SIDE_LONG) = false := beq_eq_false_iff_ne.mpr long
    rw [side] at after
    have oi : (at_ r l).side.contracts = (r.m l).oiShort := by
      change sideContracts l (r.m l) = _
      unfold sideContracts
      rw [side]
      rfl
    have raw : (at_ r l).side.units = (r.m l).rawBasisShort := by
      change sideUnits l (r.m l) = _
      unfold sideUnits
      rw [side]
      rfl
    have oo : (at_ r l).rest.contracts = (r.m l).oiLong := ite_eq_right long
    have ou : (at_ r l).rest.units = (r.m l).rawBasisLong := ite_eq_right long
    rw [oi] at le contractsLeft
    rw [raw] at unitsLeft
    rw [oo] at others
    rw [ou] at contractsLeft otherUnits
    simp only [long, ↓reduceIte]
    rw [after]
    simp only [withSides, withPool, Bool.false_eq_true, ↓reduceIte]
    refine ⟨rfl, by omega, fun on => ?_, fun off => ?_⟩
    · rw [ite_eq_left on] at others
      rw [both on] at contractsLeft
      refine ⟨others.symm, ?_⟩
      rw [others]
      exact contractsLeft.trans (ite_congr (by simp only [nonzero, on, true_and]) (fun _ => rfl) fun _ => rfl)
    · rw [ite_eq_right off] at others
      rw [ite_eq_right fun c => off c.1] at contractsLeft
      exact ⟨by rw [others]; rfl, contractsLeft⟩

end Percolator.Core.Proofs.PortfolioMoney
