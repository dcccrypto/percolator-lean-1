import Percolator.Core.Proofs.TakeoverSentences
import Percolator.Core.Proofs.TakeoverKept

/-! # Takeover sentence 7b: pieces take no more than one takeover, but for the rounding -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverPieces

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TakeoverHelps

/-! ### The numbers

The contracts `n` that are enough for some money come from a value `v`, rounded up twice. -/

theorem enough_low {t : Impl.TradeStep.Terms} {feeBps short n : UInt64} {s : Side} (hm : 0 < t.mark.toNat)
    (hm' : t.mark.toNat ≤ 10 ^ 12) (more : feeBps.toNat < t.mmBps.toNat)
    (h : (enoughFor t feeBps s short).eval = .ok n) (few : n.toNat ≤ 11 * 10 ^ 12) : ∃ v,
    (short.toNat + roundingNat t.mark.toNat (decide (s.contracts < s.units))) * 10 ^ 4 ≤
      v * (t.mmBps.toNat - feeBps.toNat) ∧ v * 10 ^ 6 ≤ n.toNat * t.mark.toNat := by
  simp only [enoughFor, Scalar.eval_ok_bind] at h
  obtain ⟨money, h1, value, h2, h3⟩ := h
  have e := (checkedAdd_exact h1).2.2
  rw [rounding_eq] at e
  have gap := excess_toNat t.mmBps feeBps
  have pos : 0 < (excess t.mmBps feeBps).toNat := by omega
  have e1 := shareUp_ok pos h2
  have e2 := shareUp_ok hm h3
  rw [show BPS_DEN.toNat = 10 ^ 4 from rfl] at e1
  rw [show POS_SCALE.toNat = 10 ^ 6 from rfl] at e2
  have b1 := (ceil_bounds (money.toNat * 10 ^ 4) pos).1
  have b2 := (ceil_bounds (value.toNat * 10 ^ 6) hm).1
  have most_ := mark_bound few hm'
  rw [show ceilDiv (value.toNat * 10 ^ 6) t.mark.toNat = n.toNat by omega] at b2
  rw [show ceilDiv (money.toNat * 10 ^ 4) (excess t.mmBps feeBps).toNat = value.toNat by omega] at b1
  rw [e, gap] at b1
  exact ⟨_, b1, b2⟩

theorem enough_high {t : Impl.TradeStep.Terms} {feeBps short n : UInt64} {s : Side} (hm : 0 < t.mark.toNat)
    (more : feeBps.toNat < t.mmBps.toNat) (h : (enoughFor t feeBps s short).eval = .ok n) : ∃ v,
    v * (t.mmBps.toNat - feeBps.toNat) <
      (short.toNat + roundingNat t.mark.toNat (decide (s.contracts < s.units))) * 10 ^ 4 +
        (t.mmBps.toNat - feeBps.toNat) ∧ n.toNat * t.mark.toNat < v * 10 ^ 6 + t.mark.toNat := by
  simp only [enoughFor, Scalar.eval_ok_bind] at h
  obtain ⟨money, h1, value, h2, h3⟩ := h
  have e := (checkedAdd_exact h1).2.2
  rw [rounding_eq] at e
  have gap := excess_toNat t.mmBps feeBps
  have pos : 0 < (excess t.mmBps feeBps).toNat := by omega
  have e1 := shareUp_ok pos h2
  have e2 := shareUp_ok hm h3
  rw [show BPS_DEN.toNat = 10 ^ 4 from rfl] at e1
  rw [show POS_SCALE.toNat = 10 ^ 6 from rfl] at e2
  have b1 := (ceil_bounds (money.toNat * 10 ^ 4) pos).2
  have b2 := (ceil_bounds (value.toNat * 10 ^ 6) hm).2
  have d1 : value.toNat ≤ ceilDiv (money.toNat * 10 ^ 4) (excess t.mmBps feeBps).toNat := by omega
  have d2 : n.toNat ≤ ceilDiv (value.toNat * 10 ^ 6) t.mark.toNat := by omega
  have a := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ d1) b1
  rw [e, gap] at a
  exact ⟨_, a, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ d2) b2⟩

/-- A side that was not cut is not cut later, and rounding costs no more. -/
theorem rounding_less {mark : Nat} {cut cut' : Bool} (h : cut' = true → cut = true) :
    roundingNat mark cut' ≤ roundingNat mark cut := by
  unfold roundingNat
  cases cut <;> cases cut' <;> simp at h ⊢

/-- What a piece of value `V` brings, if it brings all that is worth more than the rounding `R`. -/
theorem brings_all {l l' R P : Nat} (some : R * 10 ^ 4 ≤ P)
    (h : ∀ more, (more + R) * 10 ^ 4 ≤ P → l' + more < l) : l' * 10 ^ 4 + P < (l + R) * 10 ^ 4 := by
  have low := Nat.div_mul_le_self P (10 ^ 4)
  have high := Nat.lt_div_mul_add (a := P) (b := 10 ^ 4) (by decide)
  generalize P / 10 ^ 4 = k at low high
  have up : k - R + R = k := by omega
  have := h (k - R) (up.symm ▸ low)
  omega

/-- The sum: `l` and `l'` are what the lock lacks before and after a piece of `q` contracts with value `V`. -/
theorem sum_of_two {mark gap l l' R R' q V n n' z v v' w : Nat}
    (a : (l + R) * 10 ^ 4 ≤ v * gap) (b : v * 10 ^ 6 ≤ n * mark)
    (a0 : R * 10 ^ 4 ≤ w * gap) (b0 : w * 10 ^ 6 ≤ z * mark)
    (a' : v' * gap < (l' + R') * 10 ^ 4 + gap) (b' : n' * mark < v' * 10 ^ 6 + mark) (less : R' ≤ R)
    (falls : l' * 10 ^ 4 + V * gap < (l + R) * 10 ^ 4) (value : q * mark ≤ V * 10 ^ 6) : q + n' ≤ n + z := by
  have x : (v' + V) * gap < (v + w + 1) * gap := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have x := Nat.lt_of_mul_lt_mul_right x
  have y : (q + n') * mark < (n + z + 1) * mark := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have y := Nat.lt_of_mul_lt_mul_right y
  omega

/-- The same rounding or less, so no more contracts to pay for it. -/
theorem spare_less {mark gap R R' z z' v w : Nat} (a : R * 10 ^ 4 ≤ w * gap) (b : w * 10 ^ 6 ≤ z * mark)
    (a' : v * gap < R' * 10 ^ 4 + gap) (b' : z' * mark < v * 10 ^ 6 + mark) (less : R' ≤ R) : z' ≤ z := by
  have x : v * gap < (w + 1) * gap := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have x := Nat.lt_of_mul_lt_mul_right x
  have y : z' * mark < (z + 1) * mark := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have y := Nat.lt_of_mul_lt_mul_right y
  omega

/-- The smallest piece is at least what pays for the rounding; its other part depends on the market only. -/
theorem smallest_is {t : Impl.TradeStep.Terms} {feeBps smallest z : UInt64} {s : Side}
    (h : (smallestPiece t feeBps s).eval = .ok smallest) (h0 : (enoughFor t feeBps s 0).eval = .ok z)
    (more : feeBps.toNat < t.mmBps.toNat) : ∃ value priced, (shareUp t.minMargin BPS_DEN t.mmBps).eval = .ok value ∧
      (contractsFor t.mark value).eval = .ok priced ∧ smallest.toNat = max 1 (max priced.toNat z.toNat) := by
  simp only [smallestPiece, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨value, h1, priced, h2, helps, h3, h⟩ := h
  obtain rfl := Except.ok.inj (h3.symm.trans h0)
  rw [ite_eq_right (by rw [UInt64.le_iff_toNat_le]; omega)] at h
  refine ⟨value, priced, h1, h2, ?_⟩
  rw [← h, greatest_toNat, greatest_toNat]
  rfl

end Percolator.Core.Proofs.TakeoverPieces

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit positionAt lacks)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf positionOf read)
open Percolator.Core.Proofs.TakeoverHelps (valueUp roundingNat)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)
open Percolator.Core.Proofs.TakeoverPieces

attribute [local irreducible] TradeDone.read TradeDone.purseOf positionAt marketAt portfolioAt

/-- The calculation behind the words of one takeover. -/
structure Calculated (h : Hit) (enough spare smallest : UInt64) : Prop where
  isEnough : (Impl.Takeover.enoughFor (termsOf h.m) h.m.liqFeeBps h.side (h.x.cachedMm - h.x.lockedMm)).eval = .ok enough
  isSpare : (Impl.Takeover.enoughFor (termsOf h.m) h.m.liqFeeBps h.side 0).eval = .ok spare
  isSmallest : (Impl.Takeover.smallestPiece (termsOf h.m) h.m.liqFeeBps h.side).eval = .ok smallest
  words : h.enough = enough.toNat ∧ h.spare = spare.toNat ∧ h.smallest = smallest.toNat
  mark : 0 < h.m.markPrice.toNat ∧ h.m.markPrice.toNat ≤ 10 ^ 12
  few : h.held ≤ 10 ^ 13

theorem calculated {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    (∃ enough spare smallest, Calculated h enough spare smallest) ∧
    (h.x'.side ≠ SIDE_FLAT → h.x'.lockedMm < h.x'.cachedMm → ∀ more,
      (more + roundingNat h.m.markPrice.toNat (decide (h.side.contracts < h.side.units))) * 10 ^ 4 ≤
        valueUp h.m.markPrice.toNat h.qty * (h.m.mmBps.toNat - h.m.liqFeeBps.toNat) →
      lacks h.x' + more < lacks h.x) := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨nx, -, am, s, s', took, added, see, -⟩ := seen done sane op
  have tx : Tidy h.x := tidy sane done.records.1 _
  have fine := op.fine
  have run := TakeoverSteps.steps_iff.mpr ⟨b, op.steps⟩
  have helps := TakeoverPiece.takeOver_helps fine.limits fine.mark op.facts.one fine.loser.part fine.loser.now
    fine.taker.now.quiet run
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  obtain ⟨sc, su⟩ := side_of tx see.some h.m
  have side : (inputOf h gains other).side = h.side := by
    unfold TakeoverSteps.Input.side
    rw [ex]
    change (⟨0, (sideAt (bookOf h.m) (positionOf h.x)).contracts,
      (sideAt (bookOf h.m) (positionOf h.x)).units⟩ : Impl.Settle.Side) = _
    rw [sc, su]
    rfl
  constructor
  · have need := op.steps.need
    have smallest := op.steps.smallest
    rw [side] at need smallest
    rw [ex] at need
    simp only [Impl.Takeover.needed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at need
    obtain ⟨enough, h1, -⟩ := need
    have h3 := smallest
    simp only [Impl.Takeover.smallestPiece, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h3
    obtain ⟨_, -, _, -, spare, h2, -⟩ := h3
    refine ⟨enough, spare, b.smallest, h1, h2, smallest, ⟨number_ok h1, number_ok h2, am.smallest⟩,
      ⟨UInt64.lt_iff_toNat_lt.mp fine.mark, fine.limits.mark⟩, ?_⟩
    have part := UInt64.le_iff_toNat_le.mp fine.loser.part
    have limit : (sideAt (inputOf h gains other).m (inputOf h gains other).x).contracts.toNat ≤ 10 ^ 13 := by
      unfold sideAt
      split
      · exact fine.limits.long.2.2.1
      · exact fine.limits.short.2.2.1
    rw [am.held, TradeFill.worth_ok op.steps.held.1]
    refine Nat.le_trans ?_ limit
    change TradeSides.worth (sideAt _ _).units.toNat (sideAt _ _).contracts.toNat _ ≤ _
    unfold TradeSides.worth
    split
    · exact Nat.le_trans part (by assumption)
    · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ part)
  · intro rest short more big
    rcases helps with gone | ⟨-, -, full⟩
    · exact absurd (see.tidyX.empty.mpr (nx.numbers.1.trans gone)) rest
    · obtain ⟨-, -, mm, -, lock⟩ := nx.numbers
      rw [am.qty, ← side] at big
      rw [mm, lock] at short
      have := (full _ _ _ op.steps.held.1 op.steps.smallest op.steps.need).2 short _ more op.steps.qty big
      rw [ex] at this
      unfold lacks
      rw [mm, lock]
      exact this

/-- 7b. -/
theorem piecesTakeNoMore {h g : Hit} (first : Done h) (second : Done g) (sane : Sane h.before h.pid h.dex)
    (sane' : Sane g.before g.pid g.dex) (next : g.before = h.after) (market : g.market = h.market)
    (loser : g.loser = h.loser) :
    h.qty + g.needed ≤ h.needed + h.spare ∨ h.held ≤ h.needed + h.smallest + h.spare + 1 := by
  have start : g.x = h.x' := by
    change positionAt g.before g.loser g.market = positionAt h.after h.loser h.market
    rw [next, market, loser]
  have now : g.m = h.m' := by
    change marketAt g.before g.market = marketAt h.after h.market
    rw [next, market]
  obtain ⟨some, short⟩ := short_lock second sane'
  rw [start] at some short
  obtain ⟨-, low, high, -⟩ := takesWhatIsNeeded first sane
  have most_ : h.qty ≤ h.needed := Nat.min_le_right _ _
  -- the first call did not take all that was needed: the lock is still short
  have part : h.qty ≠ h.needed := fun e => by
    rcases everyPieceHelps first sane with flat | ⟨-, full⟩
    · exact some flat
    · have all : h.qty ≤ h.asks.toNat := Nat.min_le_left _ _
      rw [full (by omega)] at short
      exact absurd short (UInt64.lt_irrefl _)
  have rule : 1 ≤ h.smallest ∧ h.qty ≤ h.held ∧ h.smallest ≤ h.qty ∧ h.smallest ≤ (h.needed - h.qty) / 2 := by
    obtain ⟨_, _, _, _, op⟩ := opened first sane
    obtain ⟨-, -, am, -⟩ := seen first sane op
    obtain ⟨le, one, rule, -⟩ := amount_rule op am
    exact ⟨one, le, rule.resolve_left part⟩
  obtain ⟨one, le, rule⟩ := rule
  obtain ⟨⟨e, z, s, c⟩, brings⟩ := calculated first sane
  obtain ⟨⟨e', z', s', c'⟩, -⟩ := calculated second sane'
  obtain ⟨we, wz, ws⟩ := c.words
  obtain ⟨we', wz', ws'⟩ := c'.words
  have few := c.few
  obtain ⟨m0, m1⟩ := c.mark
  have more := (TakeoverHelps.smallestPiece_ok (t := termsOf h.m) m0 m1 c.isSmallest (by omega)).more
  obtain ⟨value, priced, p1, p2, p3⟩ := smallest_is c.isSmallest c.isSpare more
  have helps := (TakeoverHelps.smallestPiece_ok (t := termsOf h.m) m0 m1 c.isSmallest (by omega)).helps h.qty
    (by omega) (by omega)
  obtain ⟨w, a0, b0⟩ := enough_low (t := termsOf h.m) m0 m1 more c.isSpare (by omega)
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at a0
  have oneSpare : 1 ≤ h.spare := by
    rw [wz]
    refine Nat.pos_of_ne_zero fun none_ => ?_
    rw [none_, Nat.zero_mul] at b0
    have : w = 0 := by omega
    rw [this, Nat.zero_mul] at a0
    have six : 6 ≤ roundingNat (termsOf h.m).mark.toNat (decide (h.side.contracts < h.side.units)) :=
      Nat.le_add_right _ _
    omega
  -- the market of the second call: the same rules, the same contracts, no more units
  obtain ⟨form, long, short_, -⟩ := marketStays first sane
  have terms : termsOf g.m = termsOf h.m ∧ g.m.liqFeeBps = h.m.liqFeeBps := by
    rw [now, form]
    exact ⟨rfl, rfl⟩
  have less : roundingNat h.m.markPrice.toNat (decide (g.side.contracts < g.side.units)) ≤
      roundingNat h.m.markPrice.toNat (decide (h.side.contracts < h.side.units)) := by
    refine rounding_less fun cut => ?_
    rw [decide_eq_true_eq] at cut ⊢
    obtain ⟨_, _, _, _, op⟩ := opened first sane
    obtain ⟨-, -, -, _, _, _, _, see, -⟩ := seen first sane op
    have same : h.x'.side = h.x.side := by
      rw [see.sideX, ite_eq_right (fun e : h.x'.rawBasis = 0 => some (see.tidyX.empty.mpr e))]
    have contracts_ : g.side.contracts = h.side.contracts := by
      change sideContracts g.x g.m = sideContracts h.x h.m
      have oi : h.m'.oiLong = h.m.oiLong ∧ h.m'.oiShort = h.m.oiShort :=
        ⟨(congrArg Rec.Market.oiLong form).trans rfl, (congrArg Rec.Market.oiShort form).trans rfl⟩
      unfold sideContracts
      rw [start, now, same, oi.1, oi.2]
    have units : g.side.units ≤ h.side.units := by
      change sideUnits g.x g.m ≤ sideUnits h.x h.m
      unfold sideUnits
      rw [start, now, same]
      split
      · exact long
      · exact short_
    rw [contracts_] at cut
    exact UInt64.lt_of_lt_of_le cut units
  -- its numbers
  have enough' := c'.isEnough
  have spare' := c'.isSpare
  have smallest' := c'.isSmallest
  rw [terms.1, terms.2] at enough' spare' smallest'
  obtain ⟨_, _, q1, q2, q3⟩ := smallest_is smallest' spare' more
  obtain rfl := Except.ok.inj (p1.symm.trans q1)
  obtain rfl := Except.ok.inj (p2.symm.trans q2)
  obtain ⟨_, a1, b1⟩ := enough_high (t := termsOf h.m) m0 more spare'
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at a1
  have spares := spare_less a0 b0 a1 b1 less
  have held' : g.held = contracts h.x' h.m' := by
    change contracts g.x g.m = _
    rw [start, now]
  have n : h.needed = if h.held - max h.smallest h.enough ≤ h.smallest then h.held
    else max h.smallest h.enough := rfl
  have n' : g.needed = if g.held - max g.smallest g.enough ≤ g.smallest then g.held
    else max g.smallest g.enough := rfl
  by_cases all : h.held - max h.smallest h.enough ≤ h.smallest
  · rw [ite_eq_left all] at n
    left
    have : g.needed ≤ g.held := by
      rw [n']
      split <;> omega
    omega
  rw [ite_eq_right all] at n
  obtain ⟨_, a, b⟩ := enough_low (t := termsOf h.m) m0 m1 more c.isEnough (by omega)
  obtain ⟨_, a', b'⟩ := enough_high (t := termsOf h.m) m0 more enough'
  have lack : (h.x.cachedMm - h.x.lockedMm).toNat = lacks h.x :=
    Settle.sub_toNat (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (short_lock first sane).2))
  have lack' : (g.x.cachedMm - g.x.lockedMm).toNat = lacks h.x' := by
    rw [start]
    exact Settle.sub_toNat (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp short))
  rw [lack] at a
  rw [lack'] at a'
  have sum := sum_of_two a b a0 b0 a' b' less (brings_all helps (brings some short))
    (TakeoverHelps.ceil_bounds (h.qty * h.m.markPrice.toNat) (d := 10 ^ 6) (by decide)).1
  by_cases all' : g.held - max g.smallest g.enough ≤ g.smallest
  · rw [ite_eq_left all'] at n'
    right
    omega
  · rw [ite_eq_right all'] at n'
    left
    omega

end Percolator.Core.Proofs.TakeoverDone
