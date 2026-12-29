import Percolator.Core.Proofs.TakeoverSeen
import Percolator.Core.Proofs.TakeoverRuns

/-! # The sentences about a takeover, proved from `Done` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit positionAt lacks)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith positionOf read purseOf Stored)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps steps_iff)
open Percolator.Core.Proofs.TradeSides (Moved worth)

attribute [local irreducible] TradeDone.read TradeDone.purseOf positionAt marketAt portfolioAt

/-- Either everything goes, or at least the smallest piece goes and more than that is left. -/
theorem amount_rule {h : Hit} {gains other : UInt64} {o : Output} {b : Between} (op : Opened h gains other o b)
    (am : Amounts h b) : h.qty ≤ h.held ∧ 1 ≤ h.smallest ∧ (h.qty = h.needed ∨ (h.smallest ≤ h.qty ∧
      h.smallest ≤ (h.needed - h.qty) / 2)) ∧
      (h.qty = h.held ∨ (h.smallest ≤ h.qty ∧ h.smallest + h.qty < h.held)) := by
  have le := UInt64.le_iff_toNat_le.mp op.facts.qty.2.1
  have s := TakeoverRuns.smallest_some op.steps.smallest
  obtain ⟨-, which⟩ := TakeoverPiece.taken_ok op.steps.qty
  have need := TakeoverPiece.needed_ok op.steps.need
  have most_ : b.need.toNat ≤ b.held.toNat := by
    rcases need with e | ⟨_, -, -, -, k⟩
    · exact Nat.le_of_eq (congrArg UInt64.toNat e)
    · omega
  have part := op.facts.qty.1
  have sub := Settle.sub_toNat (a := b.need) (b := b.qty) (by omega)
  rw [am.qty, am.held, am.smallest, am.needed]
  refine ⟨le, s, ?_, ?_⟩
  · rcases which with e | ⟨a, c⟩
    · exact .inl (by rw [e])
    · exact .inr ⟨a, by rwa [sub] at c⟩
  · rcases which with e | ⟨a, c⟩
    · rcases need with f | ⟨_, -, -, a, c⟩
      · exact .inl (by rw [e, f])
      · rw [e]
        exact .inr ⟨a, c⟩
    · rw [sub] at c
      exact .inr ⟨a, by omega⟩

/-- 3. -/
theorem takesWhatIsNeeded {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) : h.qty ≤ h.held ∧
    h.held ≤ contracts h.x' h.m' + h.qty + 1 ∧ contracts h.x' h.m' + h.qty ≤ h.held + 1 ∧
    (h.x'.side = SIDE_FLAT ↔ h.qty = h.held) := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, -, am, s, s', took, added, see, -⟩ := seen done sane op
  obtain ⟨le, one, -, rule⟩ := amount_rule op am
  obtain ⟨r1, r2, -⟩ := see.moved.remover
  rw [see.isQty] at r1 r2
  have left := see.left
  have held := see.held
  refine ⟨le, by omega, by omega, ?_⟩
  rw [see.tidyX.empty]
  constructor
  · intro z
    have all : h.x.rawBasis.toNat - took.toNat = 0 := by
      have := see.rawX
      rw [z, show (0 : UInt64).toNat = 0 from rfl] at this
      omega
    have none_ : worth s'.units.toNat s'.contracts.toNat (h.x.rawBasis.toNat - took.toNat) = 0 := by
      rw [all, TakeoverPiece.worth_zero]
    omega
  · intro e
    have all := see.moved.all (by rw [see.isQty, e, held])
    have := see.rawX
    rw [all] at this
    exact UInt64.toNat_inj.mp (by
      rw [show (0 : UInt64).toNat = 0 from rfl]
      omega)

/-- 4. -/
theorem everyPieceHelps {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) : h.x'.side = SIDE_FLAT ∨
    (lacks h.x' < lacks h.x ∧ (h.needed ≤ h.asks.toNat → h.x'.lockedMm = h.x'.cachedMm)) := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨nx, -, am, s, s', took, added, see, -⟩ := seen done sane op
  have fine := op.fine
  have run := steps_iff.mpr ⟨b, op.steps⟩
  have helps := TakeoverPiece.takeOver_helps fine.limits fine.mark op.facts.one fine.loser.part fine.loser.now
    fine.taker.now.quiet run
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  rcases helps with gone | ⟨-, less, full⟩
  · exact .inl (see.tidyX.empty.mpr (nx.numbers.1.trans gone))
  · right
    obtain ⟨-, -, mm, -, lock⟩ := nx.numbers
    unfold lacks
    rw [mm, lock]
    rw [ex] at less
    refine ⟨less, fun all => ?_⟩
    exact (full _ _ _ op.steps.held.1 op.steps.smallest op.steps.need).1 (by
      rw [am.needed] at all
      exact UInt64.le_iff_toNat_le.mpr all)

/-- 5. -/
theorem noTinyPieces {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (rest : h.x'.side ≠ SIDE_FLAT) :
    h.smallest ≤ h.qty ∧ h.smallest ≤ contracts h.x' h.m' := by
  obtain ⟨-, low, -, flat⟩ := takesWhatIsNeeded done sane
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, -, am, -⟩ := seen done sane op
  obtain ⟨-, -, -, rule⟩ := amount_rule op am
  rcases rule with e | ⟨a, c⟩
  · exact absurd (flat.mpr e) rest
  · exact ⟨a, by omega⟩

/-- What the call did to the cash of both, and to the lock of the loser if it is still short. -/
theorem fee_paid {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    let fee := min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
      (h.x.lockedMm.toNat * h.gone / h.x.rawBasis.toNat)
    TakeoverText.cash (portfolioAt h.after h.loser) + fee = TakeoverText.cash (portfolioAt h.before h.loser) ∧
    TakeoverText.cash (portfolioAt h.after h.taker) = TakeoverText.cash (portfolioAt h.before h.taker) + fee ∧
    (h.x'.lockedMm < h.x'.cachedMm → h.x'.lockedMm.toNat + fee = h.x.lockedMm.toNat) := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨nx, -, am, s, s', took, added, see, fee⟩ := seen done sane op
  have gone : h.gone = took.toNat := by
    have := see.rawX
    unfold Hit.gone
    omega
  intro f
  have ef : f = b.fee.toNat := by
    rw [fee, ← gone]
  rw [ef]
  have p0 : ((inputOf h gains other).p.free = (portfolioAt h.before h.loser).capital ∧
      (inputOf h gains other).p.locked = (portfolioAt h.before h.loser).totalLockedMm) ∧
      (inputOf h gains other).q.free = (portfolioAt h.before h.taker).capital ∧
      (inputOf h gains other).q.locked = (portfolioAt h.before h.taker).totalLockedMm := by
    unfold inputOf TradeDone.purseOf
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨⟨p1, p2⟩, q1, q2⟩ := p0
  have l := op.facts.loser
  have t := op.facts.taker
  have cl := l.cash
  have ct := t.cash
  rw [p1, p2] at cl
  rw [q1, q2] at ct
  have hl := op.loser.header
  have ht := op.taker.header
  unfold TakeoverText.cash
  rw [hl, ht]
  refine ⟨by dsimp only; omega, by dsimp only; omega, fun short => ?_⟩
  -- a lock that is short before and after: there is no free money
  obtain ⟨-, -, mm, -, lock⟩ := nx.numbers
  rw [mm, lock, UInt64.lt_iff_toNat_lt] at short
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  have ezero : o.p.free = 0 := by
    have same := congrArg (·.mm) l.same
    dsimp only at same
    rcases l.lock.2.2 with e | e
    · rw [e, same] at short
      exact absurd short (Nat.lt_irrefl _)
    · exact e
  have none_ : (portfolioAt h.before h.loser).capital = 0 := by
    have lack := op.steps.allowed
    simp only [Impl.Takeover.allowed, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure] at lack
    obtain ⟨_, -, _, -, _, -, can⟩ := lack
    rw [Bool.and_eq_true, decide_eq_true_eq, ex] at can
    refine done.upToDate.1.2.2.resolve_right fun all => ?_
    have mem : h.x ∈ positions h.before h.loser := by
      have : h.x = positionAt h.before h.loser h.market := rfl
      rw [this]
      unfold positionAt
      rcases TradeDone.one_record (k := h.market) sane done.records.1 with e | ⟨r, e, mem, -⟩
      · refine absurd ?_ see.some
        rw [this]
        unfold positionAt
        rw [e]
        rfl
      · rw [e]
        exact mem
    have full := all _ mem
    have lt : h.x.lockedMm < h.x.cachedMm := can.1
    rw [full] at lt
    exact absurd lt (UInt64.lt_irrefl _)
  have locked := l.locked
  rw [p2, ex] at locked
  have xl : (positionOf h.x).lock = h.x.lockedMm := rfl
  rw [xl] at locked
  rw [ezero, none_, show (0 : UInt64).toNat = 0 from rfl] at cl
  rw [lock]
  omega

/-- 6. -/
theorem theFee {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    let fee := min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
      (h.x.lockedMm.toNat * h.gone / h.x.rawBasis.toNat)
    TakeoverText.cash (portfolioAt h.after h.loser) + fee = TakeoverText.cash (portfolioAt h.before h.loser) ∧
    TakeoverText.cash (portfolioAt h.after h.taker) = TakeoverText.cash (portfolioAt h.before h.taker) + fee :=
  ⟨(fee_paid done sane).1, (fee_paid done sane).2.1⟩

/-- Who is taken over: the lock is short, and the position has units. -/
theorem short_lock {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    h.x.side ≠ SIDE_FLAT ∧ h.x.lockedMm < h.x.cachedMm := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, -, -, s, s', took, added, see, -⟩ := seen done sane op
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  have lack := op.steps.allowed
  simp only [Impl.Takeover.allowed, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure] at lack
  obtain ⟨_, -, _, -, _, -, can⟩ := lack
  rw [Bool.and_eq_true, decide_eq_true_eq, ex] at can
  exact ⟨see.some, can.1⟩

/-- 7. -/
theorem piecesCostNoMore {h g : Hit} (first : Done h) (second : Done g) (sane : Sane h.before h.pid h.dex)
    (sane' : Sane g.before g.pid g.dex) (next : g.before = h.after) (market : g.market = h.market)
    (loser : g.loser = h.loser) :
    let fees := TakeoverText.cash (portfolioAt h.before h.loser) - TakeoverText.cash (portfolioAt g.after g.loser)
    fees ≤ (h.qty + g.qty) * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4 ∧
    fees * h.x.rawBasis.toNat ≤ h.x.lockedMm.toNat * (h.gone + g.gone) := by
  intro fees
  obtain ⟨a1, -, a2⟩ := fee_paid first sane
  obtain ⟨b1, -, -⟩ := fee_paid second sane'
  have start : g.x = h.x' := by
    change positionAt g.before g.loser g.market = positionAt h.after h.loser h.market
    rw [next, market, loser]
  obtain ⟨some, short⟩ := short_lock second sane'
  rw [start] at short some
  have lock := a2 short
  obtain ⟨gains, other, o, b, op⟩ := opened first sane
  obtain ⟨-, -, -, s, s', took, added, see, -⟩ := seen first sane op
  obtain ⟨_, _, _, _, op'⟩ := opened second sane'
  obtain ⟨-, -, -, _, _, took', _, see', -⟩ := seen second sane' op'
  have gone : h.gone = took.toNat := by
    have := see.rawX
    unfold Hit.gone
    omega
  have gone' : g.gone = took'.toNat := by
    have := see'.rawX
    unfold Hit.gone
    omega
  have rules : g.m.markPrice = h.m.markPrice ∧ g.m.liqFeeBps = h.m.liqFeeBps := by
    have e : g.m = marketWith h.m o.m := by
      change marketAt g.before g.market = _
      rw [next, market]
      exact op.market.2
    rw [e]
    exact ⟨rfl, rfl⟩
  have r1 := see.rawX
  have r2 := see'.rawX
  rw [start] at r2 b1
  rw [rules.1, rules.2, next, loser] at b1
  have left : h.x'.rawBasis.toNat ≠ 0 := fun e => some (see.tidyX.empty.mpr (UInt64.toNat_inj.mp e))
  have pieces : Takeover.Taken h.m.markPrice.toNat h.m.liqFeeBps.toNat h.x.lockedMm.toNat h.x.rawBasis.toNat
      [⟨h.qty, h.gone, min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
          (h.x.lockedMm.toNat * h.gone / h.x.rawBasis.toNat)⟩,
        ⟨g.qty, g.gone, min (g.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
          (h.x'.lockedMm.toNat * g.gone / h.x'.rawBasis.toNat)⟩] := by
    refine ⟨by omega, by dsimp only; omega, Nat.min_le_left _ _, Nat.min_le_right _ _, by dsimp only; omega,
      by dsimp only; omega, Nat.min_le_left _ _, ?_, trivial⟩
    have e1 : h.x.lockedMm.toNat - min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
        (h.x.lockedMm.toNat * h.gone / h.x.rawBasis.toNat) = h.x'.lockedMm.toNat := by omega
    have e2 : h.x.rawBasis.toNat - h.gone = h.x'.rawBasis.toNat := by omega
    dsimp only
    rw [e1, e2]
    exact Nat.min_le_right _ _
  have all := Takeover.pieces_cost_no_more pieces
  simp only [Takeover.total, Takeover.valueFee, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] at all
  have sum : fees = min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
      (h.x.lockedMm.toNat * h.gone / h.x.rawBasis.toNat) +
      min (g.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
      (h.x'.lockedMm.toNat * g.gone / h.x'.rawBasis.toNat) := by
    change TakeoverText.cash _ - TakeoverText.cash (portfolioAt g.after g.loser) = _
    rw [loser]
    generalize min (h.qty * _ / _ * _ / _) _ = f1 at a1 ⊢
    generalize min (g.qty * _ / _ * _ / _) _ = f2 at b1 ⊢
    clear a2 lock pieces all
    omega
  rw [sum]
  exact all

/-- 8. -/
theorem onlyThisPositionMoves {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    h.y'.side = h.x.side ∧ h.y'.rawBasis.toNat ≤ h.y.rawBasis.toNat + h.gone ∧
    contracts h.y' h.m' ≤ contracts h.y h.m + h.qty + 1 ∧ contracts h.y h.m + h.qty ≤ contracts h.y' h.m' + 1 ∧
    h.x'.posPnl = h.x.posPnl ∧ h.y'.posPnl = h.y.posPnl ∧
    ∀ p ∈ [h.loser, h.taker], ∀ l, l.market ≠ h.market → (l ∈ positions h.before p ↔ l ∈ positions h.after p) := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨nx, ny, -, s, s', took, added, see, -⟩ := seen done sane op
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  have ey : (inputOf h gains other).y = positionOf h.y := read_is _ _ _
  have gone : h.gone = took.toNat := by
    have := see.rawX
    unfold Hit.gone
    omega
  have r := see.rawY
  have few := see.few
  obtain ⟨a1, a2⟩ := see.moved.adder _ see.both
  rw [see.isQty] at a1 a2
  have had := see.had
  have got := see.got
  obtain ⟨_, _, _, hand, -⟩ := op.facts.hand
  refine ⟨see.sideY, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have e := congrArg (·.unpaid) op.facts.loser.same
    dsimp only at e
    rw [nx.numbers.2.1, e, hand.loser.unpaid, ex]
    rfl
  · have e := congrArg (·.unpaid) op.facts.taker.same
    dsimp only at e
    rw [ny.numbers.2.1, e, hand.taker.unpaid, ey]
    rfl
  · intro p hp l other_
    have same : legsIn h.after p l.market = legsIn h.before p l.market := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact op.loser.others _ other_
      · rw [List.mem_singleton.mp hp]
        exact op.taker.others _ other_
    have is (c : Chain) : l ∈ positions c p ↔ l ∈ legsIn c p l.market := by
      unfold legsIn
      rw [List.mem_filter]
      simp
    rw [is, is, same]

end Percolator.Core.Proofs.TakeoverDone
