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
  have isP := (facts (cap := (·.c)) (mk := fun _ next => next) Impl.PortfolioProgram.refresh.wellFormed r ran).1.pfl
  obtain ⟨list, perm, up, markets⟩ := mine_legs (cap := (·.c)) (mk := fun _ next => next)
      Impl.PortfolioProgram.refresh.wellFormed r ran sane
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

/-! ### Which positions Op 12 closes -/

open Percolator.Core.Proofs.PortfolioBooked (placeAt recordOf tableOf seenAt)
open Percolator.Core.Proofs.PortfolioWritten (lastClose)
open Percolator.Core.Impl.PortfolioWalk (seen Seen Place spent)

/-- What the call reads of a market, as far as `spent` looks at it. -/
theorem seen_facts (l : Place) (d : ByteArray) :
    ((seen l).eval d).status = (Rec.Market.readBytes d).status ∧
    ((seen l).eval d).p.terms.mark = (Rec.Market.readBytes d).markPrice ∧
    ((seen l).eval d).last = (Rec.Market.readBytes d).lastOracleSlot ∧
    ((seen l).eval d).maxAge = (Rec.Market.readBytes d).maxStaleness ∧
    ((seen l).eval d).rate = least (Rec.Market.readBytes d).liqFeeBps (Rec.Market.readBytes d).maxMoveBps :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `thin` in whole numbers, for a value that fits. -/
theorem thin_iff {mark n rate lock : UInt64} {t : Bool} (h : (thin mark n rate lock).eval = .ok t)
    (fits : n.toNat * mark.toNat / POS_SCALE.toNat < 2 ^ 64) :
    t = true ↔ lock.toNat = 0 ∨
      lock.toNat < n.toNat * mark.toNat / POS_SCALE.toNat * rate.toNat / BPS_DEN.toNat := by
  simp only [thin, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨value, isValue, low, isLow, rfl⟩ := h
  have v := Percolator.Core.Proofs.Settle.shareDown_ok (by decide) isValue
  have w := (bpsFloor_exact isLow).2.1
  have small : value.toNat = n.toNat * mark.toNat / POS_SCALE.toNat := by omega
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, w, small,
    show BPS_DEN.toNat = 10000 from rfl]
  refine or_congr ⟨fun z => by rw [z]; rfl, fun z => UInt64.toNat_inj.mp z⟩ Iff.rfl

/-- A position's contracts are worth a number that fits, in a market within its limits. -/
theorem value_fits {l : Rec.Leg} {m : Rec.Market} {n : Nat} (lim : Limits m) (le : n ≤ (sideContracts l m).toNat) :
    n * m.markPrice.toNat / POS_SCALE.toNat < 2 ^ 64 := by
  have big := lim.2.2.2.2.2.2.2.1
  have side : (sideContracts l m).toNat ≤ max m.oiLong.toNat m.oiShort.toNat := by
    unfold sideContracts
    split <;> omega
  have := Nat.mul_le_mul_right m.markPrice.toNat (Nat.le_trans le side)
  have := Nat.div_le_div_right (c := POS_SCALE.toNat) (Nat.le_trans this big)
  rw [Nat.mul_div_cancel _ (by decide)] at this
  exact Nat.lt_of_le_of_lt this (by decide)

/-- A position stands for no more units than its side has, and for no more contracts. -/
theorem up_le {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) {l : Rec.Leg}
    (member : l ∈ positions c p) : contractsUp l (marketAt c l.market) ≤ (sideContracts l (marketAt c l.market)).toNat
    := by
  obtain ⟨isM, -, -, sides, flat, -⟩ := (sane.2.1 p isP).2.2.2 l member
  obtain ⟨long, short, -⟩ := sane.1 [p] (by simp) (by simpa using isP) l.market isM
  have inside : l ∈ (positions c p).filter (·.market = l.market) := List.mem_filter.mpr ⟨member, by simp⟩
  simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at long short
  have a := Nat.le_trans (le_sum (f := units SIDE_LONG) inside) long
  have b := Nat.le_trans (le_sum (f := units SIDE_SHORT) inside) short
  have raw : l.rawBasis.toNat ≤ (sideUnits l (marketAt c l.market)).toNat := by
    unfold units at a b
    unfold sideUnits
    rcases sides with s | s | s
    · rw [flat.mp s]
      exact Nat.zero_le _
    · rw [s] at a ⊢
      simpa using a
    · rw [s] at b ⊢
      simpa [show SIDE_SHORT ≠ SIDE_LONG by decide] using b
  unfold contractsUp
  dsimp only
  split
  · omega
  rename_i some
  split
  · omega
  · unfold divUp
    split
    · omega
    have le := Nat.mul_le_mul_right (sideContracts l (marketAt c l.market)).toNat raw
    have swap := Nat.mul_comm (sideContracts l (marketAt c l.market)).toNat
      (sideUnits l (marketAt c l.market)).toNat
    refine (Nat.div_le_iff_le_mul (by omega)).mpr ?_
    omega

theorem contracts_up {l : Rec.Leg} {m : Rec.Market} {slot : UInt64} {n : UInt64}
    (held : l.rawBasis.toNat = 0 ∨ (sideUnits l m).toNat ≠ 0)
    (h : (contractsOf (positionOf l m slot).side l.rawBasis).eval = .ok n) : n.toNat = contractsUp l m := by
  rw [Percolator.Core.Proofs.Settle.contractsOf_ok h]
  unfold Percolator.Core.Proofs.Settle.contractsNat contractsUp
  by_cases none : (sideUnits l m).toNat = 0
  · have raw : l.rawBasis.toNat = 0 := by
      rcases held with h | h
      · exact h
      · exact absurd none h
    rw [ite_eq_left none]
    change (if sideUnits l m ≤ sideContracts l m then _ else _) = _
    rw [ite_eq_left (show sideUnits l m ≤ sideContracts l m from
      UInt64.le_iff_toNat_le.mpr (by omega)), raw]
  rw [ite_eq_right none, ceil_same (Nat.pos_of_ne_zero none)]
  simp only [UInt64.le_iff_toNat_le]
  rfl

/-- **The market stays** (`Call.MarketStays`) exactly if closing a spent position leaves it active. -/
theorem stays_iff {r : Call IxOp.liquidate} {l : Rec.Leg} {q c : Position} (terms : q.terms = (at_ r l).terms)
    (_sideIs : q.side = (at_ r l).side) (rest : q.rest = (at_ r l).rest) (_units : q.trader.units = l.rawBasis)
    (lock : q.trader.cash.toNat = r.kept l) (none : q.debt.toNat = 0)
    (room : q.rest.bankruptcyBuffer.toNat + q.trader.cash.toNat < 2 ^ 64) (spent_ : r.Thin l)
    (few : q.side.contracts.toNat < 2 ^ 50)
    (closes : (close { q with rest := { q.rest with bankruptcyBuffer :=
        q.rest.bankruptcyBuffer + q.trader.cash } }).eval = .ok c) :
    r.MarketStays l ↔ c.terms.active = true := by
  obtain ⟨-, -, -, bankruptcyBuffer, -, -, -, -, -, -, -, -, -, -, active, -⟩ :=
    close_ok (q := { q with rest := { q.rest with bankruptcyBuffer :=
        q.rest.bankruptcyBuffer + q.trader.cash } }) few closes
  dsimp only at bankruptcyBuffer active
  have on : q.terms.active = true := by
    rw [terms]
    exact beq_iff_eq.mpr spent_.2.2.2.2.1
  have held : c.rest.bankruptcyBuffer.toNat = (r.m l).bankruptcyBuffer.toNat + r.kept l := by
    rw [bankruptcyBuffer, none, Nat.zero_min, Nat.sub_zero, UInt64.toNat_add, Nat.mod_eq_of_lt room, lock, rest]
    rfl
  rw [active, held]
  simp only [Call.MarketStays, on, true_and]

/-- **What Op 12 does with one position.** `q` is the position after its debt was paid as far as possible. It is closed
    exactly if the audit's `Goes` holds, with what is left of its lock in the bankruptcy buffer. -/
theorem goes_iff {r : Call IxOp.liquidate} (h : r.Happened) {l : Rec.Leg} (member : l ∈ r.mine)
    (isP : PortfolioOf r.c r.pid r.dex.key r.portfolio.key) (isC : r.isClose) {d : ByteArray} {place : Place}
    (isM : r.m l = Rec.Market.readBytes d) (side : place.side = l.side) {q q' : Position} {shut : Bool}
    (debt : q.debt.toNat = r.missing l) (b : BookedTo (at_ r l) q (r.loss l - r.missing l) (r.kept l))
    (done : (lastClose ⟨0, 0, 0, r.c.slot⟩ ((seen place).eval d) place q).eval = .ok (q', shut)) :
    (shut = true ∧ r.Goes l ∧ (close { q with rest := { q.rest with bankruptcyBuffer :=
      q.rest.bankruptcyBuffer + q.trader.cash } }).eval = .ok q' ∧
      q.rest.bankruptcyBuffer.toNat + q.trader.cash.toNat < 2 ^ 64) ∨ (shut = false ∧ ¬ r.Goes l ∧ q' = q) := by
  obtain ⟨-, sane⟩ := h
  have s := same r sane isP member
  obtain ⟨-, held1⟩ := held sane isP member
  obtain ⟨isMarket, -⟩ := (sane.2.1 _ isP).2.2.2 l member
  have lim : Limits (r.m l) := (sane.2.2.1 l.market isMarket).1
  have most := up_le sane isP member
  change contractsUp l (r.m l) ≤ (sideContracts l (r.m l)).toNat at most
  have unpaid : q.trader.unpaid.toNat = r.gain l - r.paid l := by
    have := b.unpaid
    rwa [gain_eq, s.paid] at this
  have paidLe : r.paid l ≤ r.gain l := by
    have := paid_le (at_ r l)
    rwa [gain_eq, s.paid] at this
  have lock : q.trader.cash.toNat = r.kept l := b.lock
  obtain ⟨terms, sideIs, rest, units⟩ := b.same
  change q.trader.units = l.rawBasis at units
  obtain ⟨status, mark, last, age, rate⟩ := seen_facts place d
  rw [← isM] at status mark last age rate
  have noDebt : (q.debt == 0) = true ↔ r.missing l = 0 := by
    rw [beq_iff_eq, ← debt]
    exact UInt64.toNat_inj.symm
  simp only [lastClose, spent, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at done
  obtain ⟨t, ⟨n, isN, isThin, thinIs, tIs⟩, done⟩ := done
  have count : n.toNat = contractsUp l (r.m l) := by
    rw [sideIs, units] at isN
    exact contracts_up held1 isN
  have markIs : q.terms.mark = (r.m l).markPrice := by rw [terms]; rfl
  rw [markIs, rate] at thinIs
  have thinNat := thin_iff thinIs (value_fits lim (count ▸ most))
  rw [count, lock, Percolator.Core.Proofs.Settle.least_toNat] at thinNat
  -- what `spent` says is the audit's `Thin`
  have thinSpent : t = true ↔ r.Thin l := by
    have young : Percolator.Core.Impl.Portfolio.young (r.m l).markPrice r.c.slot (r.m l).lastOracleSlot
        (r.m l).maxStaleness = true ↔ Young r.c (r.m l) := young_iff
    have active : (q.terms.active = true) ↔ (r.m l).status = STATUS_ACTIVE := by
      rw [terms]
      exact beq_iff_eq
    have gained : (q.trader.unpaid == 0) = true ↔ r.gain l = r.paid l := by
      rw [beq_iff_eq, show q.trader.unpaid = 0 ↔ q.trader.unpaid.toNat = 0 from UInt64.toNat_inj.symm, unpaid]
      omega
    rw [← tIs, status, mark, last, age, side]
    simp only [Bool.and_eq_true, beq_iff_eq (a := (r.m l).status), bne_iff_ne, young, gained, noDebt, thinNat]
    unfold Call.Thin Call.least leastOf
    constructor
    · rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩
      exact ⟨d, f, e, a, b, c⟩
    · rintro ⟨d, f, e, a, b, c⟩
      exact ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩
  have broke : r.Broke l ↔ ¬ (q.debt == 0) = true := by
    rw [noDebt]
    unfold Call.Broke
    omega
  rw [Scalar.eval_ite] at done
  by_cases keep : (q.debt == 0 && !t) = true
  · rw [ite_eq_left keep] at done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj done)
    rw [Bool.and_eq_true, Bool.not_eq_true'] at keep
    refine .inr ⟨rfl, fun goes => ?_, rfl⟩
    rcases goes with ⟨-, isBroke⟩ | ⟨-, isSpent, -⟩
    · exact broke.mp isBroke keep.1
    · rw [thinSpent.mpr isSpent] at keep
      exact absurd keep.2 (by decide)
  rw [ite_eq_right keep] at done
  simp only [Scalar.eval_ok_bind] at done
  obtain ⟨bankruptcyBuffer, added, c, closes, done⟩ := done
  obtain ⟨room, -, -⟩ := checkedAdd_exact added
  have isBankruptcyBuffer : bankruptcyBuffer = q.rest.bankruptcyBuffer + q.trader.cash := by
    obtain ⟨-, -, v⟩ := checkedAdd_exact added
    refine UInt64.toNat_inj.mp ?_
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt room, v]
  subst isBankruptcyBuffer
  have few : q.side.contracts.toNat < 2 ^ 50 := by
    have : (sideContracts l (r.m l)).toNat ≤ MAX_OI.toNat := by
      unfold sideContracts
      split
      · exact UInt64.le_iff_toNat_le.mp lim.2.1
      · exact UInt64.le_iff_toNat_le.mp lim.2.2.1
    rw [sideIs]
    exact Nat.lt_of_le_of_lt this (by decide)
  rw [Scalar.eval_ite] at done
  by_cases ends : (q.debt == 0 && !c.terms.active) = true
  · rw [ite_eq_left ends] at done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj done)
    rw [Bool.and_eq_true, Bool.not_eq_true'] at ends
    refine .inr ⟨rfl, fun goes => ?_, rfl⟩
    rcases goes with ⟨-, isBroke⟩ | ⟨-, isSpent, stays⟩
    · exact broke.mp isBroke ends.1
    · have := (stays_iff terms sideIs rest units lock (by rw [debt]; exact noDebt.mp ends.1) room isSpent few closes).mp
        stays
      rw [ends.2] at this
      exact absurd this (by decide)
  rw [ite_eq_right ends] at done
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj done)
  refine .inl ⟨rfl, ?_, closes, room⟩
  by_cases none : (q.debt == 0) = true
  · have isThinNow : t = true := by
      cases t
      · exact absurd (by rw [none]; rfl) keep
      · rfl
    have isSpent := thinSpent.mp isThinNow
    have active : c.terms.active = true := by
      cases is : c.terms.active
      · exact absurd (by rw [none, is]; rfl) ends
      · rfl
    exact .inr ⟨isC, isSpent, (stays_iff terms sideIs rest units lock (by rw [debt]; exact noDebt.mp none) room isSpent
      few closes).mpr active⟩
  · exact .inl ⟨isC, broke.mpr none⟩

/-- The position with what is left of its lock in the bankruptcy buffer: what Op 12 closes. -/
def lockIn (q : Position) : Position := { q with rest := { q.rest with bankruptcyBuffer :=
    q.rest.bankruptcyBuffer + q.trader.cash } }

/-- Closing: `q` is the position after its debt was paid as far as possible, and `q'` after Op 12. -/
theorem close_each {r : Call IxOp.liquidate} (h : r.Happened) (isC : r.isClose) :
    r.free ≤ sum r.debt r.mine ∧ ∀ l ∈ r.mine, ∃ q q' : Position, q.debt.toNat = r.missing l ∧
      BookedTo (at_ r l) q (r.loss l - r.missing l) (r.kept l) ∧
      (r.Goes l ∧ (close (lockIn q)).eval = .ok q' ∧ q.rest.bankruptcyBuffer.toNat + q.trader.cash.toNat < 2 ^ 64 ∧
          Left (l.side == SIDE_LONG) r.c.slot (r.m l) true q' (marketAt r.after l.market) ∨
        ¬ r.Goes l ∧ q' = q ∧ Left (l.side == SIDE_LONG) r.c.slot (r.m l) false q (marketAt r.after l.market)) := by
  have happened := h
  obtain ⟨ok, sane⟩ := h
  have ran := PortfolioRan.close_ran ok
  have isP := (facts (cap := fun _ => 0) (mk := Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0))
    Impl.PortfolioProgram.closeBroken.wellFormed r ran).1.pfl
  obtain ⟨list, perm, up, markets⟩ := mine_legs (cap := fun _ => 0)
    (mk := Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0))
    Impl.PortfolioProgram.closeBroken.wellFormed r ran sane
  obtain ⟨w, st, u, res, settled, short, ⟨left, paid⟩, lengths, length, each⟩ :=
    close_markets Impl.PortfolioProgram.closeBroken.wellFormed r ran ok
  have listed : Listed r (legs r) (mine r) := ⟨perm, up, list⟩
  obtain ⟨isFree, isDebt, -, size, booked⟩ := paid_exact settled paid
  have debts := listed.sums (f := debtOf) (fun l _ => debt_eq r l)
  have all : freeOf (portfolioAt r.c (r.key 1)).capital (mine r) = r.free := listed.free sane isP
  have few : w.free.toNat ≤ total debtOf (mine r) := by
    have sum := settleAll_debts settled
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, isDebt] at sum
    omega
  rw [isFree] at few
  refine ⟨by rw [← debts, ← all]; exact few, fun l member => ?_⟩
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
  obtain ⟨shut, done, leaves⟩ := each i hp hu hr
  have isM : r.m (legs r)[i] = Rec.Market.readBytes (r.passed Rec.Market.readBytes)[i].old.data := by
    obtain ⟨m, -, -, isAt⟩ := Percolator.Core.Proofs.PortfolioAttempt.mem_passed (List.getElem_mem hp)
    change marketAt r.c (legs r)[i].market = _
    rw [← key, isAt]
    rfl
  rw [side, key] at leaves
  refine ⟨u[i], res[i], debt, b, ?_⟩
  rcases goes_iff happened member isP isC isM side debt b done with ⟨rfl, goes, closes, room⟩ | ⟨rfl, stays, same_⟩
  · exact .inl ⟨goes, closes, room, leaves⟩
  · exact .inr ⟨stays, same_, same_ ▸ leaves⟩

/-- What the bankruptcy buffer holds when Op 12 closes a position, and how much of it the debt takes. -/
theorem lockIn_bankruptcyBuffer {r : Call IxOp.liquidate} {l : Rec.Leg} {q : Position} (debt : q.debt.toNat =
    r.missing l)
    (b : BookedTo (at_ r l) q (r.loss l - r.missing l) (r.kept l))
    (room : q.rest.bankruptcyBuffer.toNat + q.trader.cash.toNat < 2 ^ 64) :
    (lockIn q).rest.bankruptcyBuffer.toNat = (r.m l).bankruptcyBuffer.toNat + r.kept l ∧
    min (lockIn q).debt.toNat (lockIn q).rest.bankruptcyBuffer.toNat =
        min (r.missing l) (r.m l).bankruptcyBuffer.toNat ∧
    (0 < r.missing l → r.kept l = 0) := by
  have was : q.rest.bankruptcyBuffer = (r.m l).bankruptcyBuffer := by rw [b.same.2.2.1]; rfl
  have held : (lockIn q).rest.bankruptcyBuffer.toNat = (r.m l).bankruptcyBuffer.toNat + r.kept l := by
    change (q.rest.bankruptcyBuffer + q.trader.cash).toNat = _
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt room, was, b.lock]
  have broke : 0 < r.missing l → r.kept l = 0 := fun pos => by
    have lt : r.loss l > l.lockedMm.toNat := by
      unfold Call.missing Call.debt at pos
      omega
    unfold Call.kept Call.left
    omega
  refine ⟨held, ?_, broke⟩
  change min q.debt.toNat (lockIn q).rest.bankruptcyBuffer.toNat = _
  rw [debt, held]
  by_cases pos : 0 < r.missing l
  · rw [broke pos, Nat.add_zero]
  · rw [show r.missing l = 0 by omega, Nat.zero_min, Nat.zero_min]

/-- The market's money is the money that the position holds afterwards. -/
theorem left_money {long shut : Bool} {now : UInt64} {m m' : Rec.Market} {q' : Position}
    (h : Left long now m shut q' m') :
    q'.pool = ⟨m'.realizedPool, m'.crossMarginBuffer, m'.totalPosPnl, m'.crossMarginLent⟩ ∧
    m'.bankruptcyBuffer = q'.rest.bankruptcyBuffer ∧ m'.activeLegs = q'.rest.openPositions := by
  have all : ∃ st slot, m' = { withSides long m q' st with windDownSlot := slot } := by
    unfold Left at h
    split at h
    · refine ⟨m.status, m.windDownSlot, h.trans ?_⟩
      cases long <;> rfl
    · exact ⟨_, _, h⟩
  obtain ⟨st, slot, rfl⟩ := all
  cases long <;> exact ⟨rfl, rfl, rfl⟩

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
    have p := (same r h.2 (facts (cap := (·.c)) (mk := fun _ next => next) Impl.PortfolioProgram.refresh.wellFormed r
        (PortfolioRan.refresh_ran h.1)).1.pfl
      member).paid
    obtain ⟨⟨cash, crossMarginBuffer, lent⟩, owed, -⟩ := b
    rw [p] at cash crossMarginBuffer lent owed
    rw [gain_eq] at owed
    have small := p ▸ paid_le (at_ r l)
    rw [gain_eq] at small
    dsimp only
    rw [after, none, Nat.zero_min, Nat.sub_zero, Nat.add_zero]
    refine ⟨cash, crossMarginBuffer, lent, fun _ => rfl, fun spent_ => absurd spent_.1 ?_, ?_⟩
    · unfold Call.isClose
      decide
    change q.pool.owed.toNat + l.posPnl.toNat + _ = (r.m l).totalPosPnl.toNat + _ at owed
    change q.pool.owed.toNat + _ = _
    omega
  · obtain ⟨rfl, -⟩ := id isC
    obtain ⟨q, q', debt, b, cases⟩ := (close_each h isC).2 l member
    have p := (same r h.2 (facts (cap := fun _ => 0)
      (mk := Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0))
      Impl.PortfolioProgram.closeBroken.wellFormed r (PortfolioRan.close_ran h.1)).1.pfl member).paid
    have booked := b
    obtain ⟨flows, owed, -, -, -, -, -, -, -, rest, -⟩ := b
    have small := paid_le (at_ r l)
    have excl := gain_or_loss (at_ r l)
    rw [p] at flows owed small
    rw [gain_eq] at owed small excl
    rw [loss_eq] at excl
    have sameBankruptcyBuffer : q.rest.bankruptcyBuffer = (r.m l).bankruptcyBuffer := by rw [rest]; rfl
    have done : Flows (at_ r l).pool q'.pool (r.loss l - r.missing l + min (r.missing l) (r.m l).bankruptcyBuffer.toNat)
          (r.paid l) ∧ q'.pool.owed = q.pool.owed ∧
        (¬ r.Spent l → q'.rest.bankruptcyBuffer.toNat + min (r.missing l) (r.m l).bankruptcyBuffer.toNat =
            (r.m l).bankruptcyBuffer.toNat) ∧
        (r.Spent l → q'.rest.bankruptcyBuffer.toNat = (r.m l).bankruptcyBuffer.toNat + r.kept l) := by
      rcases cases with ⟨goes, closes, room, -⟩ | ⟨stays, rfl, -⟩
      · obtain ⟨held, taken, none⟩ := lockIn_bankruptcyBuffer debt booked room
        obtain ⟨f, o, b1⟩ := close_exact closes
        rw [taken] at f b1
        rw [held] at b1
        change q'.rest.bankruptcyBuffer.toNat + min (r.missing l) (r.m l).bankruptcyBuffer.toNat =
            (r.m l).bankruptcyBuffer.toNat + r.kept l at b1
        have part : r.missing l ≤ r.loss l := Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)
        have flows' : Flows (at_ r l).pool q'.pool
            (r.loss l - r.missing l + min (r.missing l) (r.m l).bankruptcyBuffer.toNat) (r.paid l) := by
          exact flows.trans f (by
            rcases excl with none | none
            · exact .inr (by omega)
            · exact .inl (by omega))
        refine ⟨flows', o, fun notSpent => ?_, fun spent_ => ?_⟩
        · have broke : 0 < r.missing l := by
            rcases goes with ⟨-, broke⟩ | spent_
            · exact broke
            · exact absurd spent_ notSpent
          have := none broke
          omega
        · have zero : r.missing l = 0 := spent_.2.1.2.1
          rw [zero, Nat.zero_min] at b1
          omega
      · have none : r.missing l = 0 := by
          by_cases zero : r.missing l = 0
          · exact zero
          · exact absurd (Or.inl ⟨isC, show r.Broke l from Nat.pos_of_ne_zero zero⟩) stays
        rw [none, Nat.zero_min, Nat.add_zero, Nat.add_zero, sameBankruptcyBuffer]
        exact ⟨none ▸ flows, rfl, fun _ => rfl, fun spent_ => absurd (Or.inr spent_) stays⟩
    obtain ⟨⟨cash, crossMarginBuffer, lent⟩, sameOwed, notSpent, isSpent⟩ := done
    have money : q'.pool = ⟨(marketAt r.after l.market).realizedPool, (marketAt r.after l.market).crossMarginBuffer,
          (marketAt r.after l.market).totalPosPnl, (marketAt r.after l.market).crossMarginLent⟩ ∧
        (marketAt r.after l.market).bankruptcyBuffer = q'.rest.bankruptcyBuffer := by
      rcases cases with ⟨-, -, -, leaves⟩ | ⟨-, is, leaves⟩
      · exact ⟨(left_money leaves).1, (left_money leaves).2.1⟩
      · rw [is]
        exact ⟨(left_money leaves).1, (left_money leaves).2.1⟩
    rw [sameOwed.symm] at owed
    rw [money.1] at cash crossMarginBuffer lent owed
    dsimp only
    rw [money.2]
    refine ⟨cash, crossMarginBuffer, lent, notSpent, isSpent, ?_⟩
    change (marketAt r.after l.market).totalPosPnl.toNat + l.posPnl.toNat + _ = (r.m l).totalPosPnl.toNat + _ at owed
    omega

theorem closedAtAYoungPrice : ClosedAtAYoungPrice := by
  intro op r isC h l member broke
  obtain ⟨rfl, -⟩ := id isC
  obtain ⟨q, q', debt, b, cases⟩ := (close_each h isC).2 l member
  rcases cases with ⟨-, closes, -⟩ | ⟨stays, -⟩
  · simp only [close, lockIn, Scalar.eval_ok_bind] at closes
    obtain ⟨_, may, -⟩ := closes
    have may := require_ok may
    change q.rest.mayClose = true at may
    rw [b.same.2.2.1] at may
    change ((r.m l).status == STATUS_WINDDOWN || ((r.m l).status == STATUS_ACTIVE &&
      young (r.m l).markPrice r.c.slot (r.m l).lastOracleSlot (r.m l).maxStaleness)) = true at may
    rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, young_iff] at may
    exact may
  · exact absurd (Or.inl ⟨isC, broke⟩) stays

theorem withPool_moves (m : Rec.Market) (p : Pool) : OnlyMoneyMoved m (withPool m p) := rfl

/-- The first half of sentence 9: in the market of a position that is not broke only money moves. -/
theorem onlyMoneyMoves {r : Call op} (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (member :
    l ∈ r.mine)
    (fine : ¬ r.Goes l) : OnlyMoneyMoved (r.m l) (marketAt r.after l.market) := by
  rcases which with isR | isC
  · cases isR
    obtain ⟨-, q, after, -⟩ := (refresh_each h).2 l member
    exact after ▸ withPool_moves ..
  · obtain ⟨rfl, -⟩ := id isC
    obtain ⟨q, q', debt, b, cases⟩ := (close_each h isC).2 l member
    rcases cases with ⟨goes, -⟩ | ⟨-, -, leaves⟩
    · exact absurd goes fine
    unfold Left at leaves
    rw [ite_eq_left rfl] at leaves
    obtain ⟨-, -, -, -, -, -, -, -, side, rest, -⟩ := b
    have eq : marketAt r.after l.market = withPool (r.m l) q.pool := by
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

theorem not_both {n : Nat} {P : Prop} : ¬ (n ≠ 0 ∧ ¬ P) ↔ n = 0 ∨ P := by
  by_cases z : n = 0 <;> by_cases p : P <;> simp [z, p]

private theorem nonzero (x : UInt64) : x ≠ 0 ↔ x.toNat ≠ 0 := not_congr UInt64.toNat_inj.symm

theorem othersInTheMarket : OthersInTheMarket := by
  intro op r isC h l member goes
  have age : (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l)) := by
    rcases goes with ⟨-, broke⟩ | ⟨-, thin, -⟩
    · exact closedAtAYoungPrice r isC h l member broke
    · exact .inr thin.2.2.2.2
  obtain ⟨rfl, -⟩ := id isC
  have isP := (facts (cap := fun _ => 0) (mk := Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0))
      Impl.PortfolioProgram.closeBroken.wellFormed r (PortfolioRan.close_ran h.1)).1.pfl
  have limits := (h.2.2.2.1 _ ((h.2.2.1 _ isP).2.2.2 l member).1).1
  obtain ⟨equal, oiL, oiS, -⟩ := limits
  obtain ⟨q, q', debt, b, cases⟩ := (close_each h isC).2 l member
  obtain ⟨-, closes, -, leaves⟩ := cases.resolve_right fun stays => stays.1 goes
  have money := left_money leaves
  unfold Left at leaves
  rw [ite_eq_right (by decide)] at leaves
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
  obtain ⟨-, -, -, bankruptcyBuffer, -, -, -, -, le, contractsLeft, unitsLeft, -, openLeft, otherUnits, active,
      others⟩ :=
    close_ok (q := lockIn q) few closes
  dsimp only [lockIn] at bankruptcyBuffer le contractsLeft unitsLeft openLeft otherUnits active others
  have gone : contractsDown q.side q.trader.units = contracts l (r.m l) := by
    rw [side, units]
    rfl
  rw [gone] at le contractsLeft others
  rw [side] at le contractsLeft unitsLeft others
  rw [units, show (at_ r l).trader.units = l.rawBasis from rfl] at unitsLeft
  rw [rest] at openLeft otherUnits contractsLeft others bankruptcyBuffer
  rw [terms] at active
  have wasActive : (at_ r l).terms.active = true ↔ (r.m l).status = STATUS_ACTIVE := beq_iff_eq
  rw [wasActive] at active
  have differ : STATUS_ACTIVE ≠ STATUS_WINDDOWN := by decide
  have zero : (marketAt r.after l.market).bankruptcyBuffer = 0 ↔ q'.rest.bankruptcyBuffer.toNat = 0 := by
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
  have dated : (marketAt r.after l.market).windDownSlot =
      if (r.m l).status = STATUS_ACTIVE ∧ ¬ q'.terms.active = true then r.c.slot else (r.m l).windDownSlot := by
    have kept : (marketAt r.after l.market).windDownSlot = Proofs.PortfolioMarkets.since r.c.slot (r.m l) q' := by
      rw [after]
    rw [kept]
    unfold Proofs.PortfolioMarkets.since
    cases q'.terms.active <;> simp
  have status_ : (marketAt r.after l.market).status = STATUS_WINDDOWN ↔
      (r.m l).status = STATUS_WINDDOWN ∨ q'.rest.bankruptcyBuffer.toNat = 0 := by
    rw [ends, active, was]
    by_cases a : (r.m l).status = STATUS_ACTIVE <;> simp [a]
  simp only [stays]
  refine ⟨?_, legsLeft, either, by rw [dated]; simp only [ends], status_, ?_⟩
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
    rw [oi] at contractsLeft others
    rw [raw] at unitsLeft
    rw [oo] at others
    rw [ou] at contractsLeft others otherUnits
    simp only [long, ↓reduceIte]
    rw [ends]
    simp only [after, withSides, withPool, ↓reduceIte]
    refine ⟨by omega, by omega, fun on => ?_, fun off => ?_⟩
    · rw [ite_eq_left on] at contractsLeft others
      unfold bothKeep at contractsLeft others
      unfold Percolator.Core.Audit.Positions.UNITS_PER_CONTRACT
      exact ⟨contractsLeft, others⟩
    · rw [ite_eq_right off] at contractsLeft others
      exact ⟨contractsLeft, UInt64.toNat_inj.mp others⟩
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
    rw [oi] at contractsLeft others
    rw [raw] at unitsLeft
    rw [oo] at others
    rw [ou] at contractsLeft others otherUnits
    simp only [long, ↓reduceIte]
    rw [ends]
    simp only [after, withSides, withPool, Bool.false_eq_true, ↓reduceIte]
    refine ⟨rfl, by omega, fun on => ?_, fun off => ?_⟩
    · rw [ite_eq_left on] at contractsLeft others
      unfold bothKeep at contractsLeft others
      unfold Percolator.Core.Audit.Positions.UNITS_PER_CONTRACT
      exact ⟨others, contractsLeft⟩
    · rw [ite_eq_right off] at contractsLeft others
      exact ⟨contractsLeft, UInt64.toNat_inj.mp others⟩

end Percolator.Core.Proofs.PortfolioMoney
