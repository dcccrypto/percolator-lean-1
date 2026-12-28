import Percolator.Core.Proofs.LockStep
import Percolator.Core.Proofs.TradeSentences
import Percolator.Core.Proofs.TradeCounts

/-!
# `LockStaysWithUnits` for the trades, from `TradeDone.Done`
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.Never Percolator.Core.Audit.Headline
open Percolator.Core.Impl.TradeFill

/-- What a fill leaves locked for one trader, `a` before and `a'` after: at least what the loss leaves, up to the
    maintenance margin. A trader whose units grew needs full locks. -/
def LockKept (k : UInt64) (p : Impl.Settle.Pool) (a a' : Position) (n : Tally) : Prop :=
  min (a.lock.toNat - Proofs.TradeWorks.lossOf k p (Proofs.TradeReduces.asTrader a)) a'.mm.toNat ≤ a'.lock.toNat ∧
  (a.long.toNat + a.short.toNat < a'.long.toNat + a'.short.toNat → n.needsInitial = true)

/-- Adding nothing gives no units. -/
private theorem nothing_added {s s' : Impl.Settle.Side} {had held removes adds taken added : UInt64}
    (h : (Impl.TradeSides.move s had held removes adds).eval = .ok (s', taken, added)) (none : adds = 0) :
    added = 0 := by
  subst none
  simp only [Impl.TradeSides.move, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨x, hx, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  simpa [Scalar.eval_ite, Scalar.pure] using hx.symm

theorem fill_lock {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Proofs.TradeEffects.Sound m a b) :
    LockKept (Proofs.TradeEffects.indexOf m a) m.pool a a' ta ∧
    LockKept (Proofs.TradeEffects.indexOf m b) m.pool b b' tb := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, h10, mvL, mvS, -, -,
    -, -, pa, pb, -, -, na, -, -, nb⟩ := (Proofs.TradeFill.fill_ok h).parts
  change (Impl.TradeBook.bookBoth t.toTerms (Proofs.TradeEffects.indexOf m a) (Proofs.TradeEffects.indexOf m b) m.pool
    (Proofs.TradeReduces.asTrader a) (Proofs.TradeReduces.asTrader b)).eval = .ok (m'.pool, x, y, ta.debt, tb.debt)
    at h10
  obtain ⟨p1, p2, a1, b1, h1, h2, paid⟩ := Proofs.TradeGains.bookBoth_gains h10
  have ka := (Proofs.TradeGains.book_trader h1).2
  have kb := (Proofs.TradeGains.book_trader h2).2
  have cash : a1.cash.toNat ≤ x.cash.toNat ∧ b1.cash.toNat ≤ y.cash.toNat := by
    rcases paid with ⟨u, v, c, d⟩ | ⟨rfl, rfl, -⟩
    · have ux : x.unpaid.toNat = 0 := by rw [u]; rfl
      have vy : y.unpaid.toNat = 0 := by rw [v]; rfl
      omega
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have any : Proofs.TradeWorks.lossOf (Proofs.TradeEffects.indexOf m b) p1 (Proofs.TradeReduces.asTrader b) =
      Proofs.TradeWorks.lossOf (Proofs.TradeEffects.indexOf m b) m.pool (Proofs.TradeReduces.asTrader b) :=
    Proofs.TradeWorks.loss_any _ _ _ (Proofs.TradeReduces.asTrader b) b.lock
  rw [any] at kb
  have ca : (Proofs.TradeReduces.asTrader a).cash = a.lock := rfl
  have cb : (Proofs.TradeReduces.asTrader b).cash = b.lock := rfl
  rw [ca] at ka
  rw [cb] at kb
  -- the sides
  have bt := Proofs.TradeEffects.split_parts o.qty heldShort heldLong true
  have bf := Proofs.TradeEffects.split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have movedL := Proofs.TradeSides.move_ok sound.cut.1
    (UInt64.le_iff_toNat_le.mpr (by have := sound.within.1; omega)) hl (UInt64.le_iff_toNat_le.mpr bf.2.1) mvL
  have movedS := Proofs.TradeSides.move_ok sound.cut.2
    (UInt64.le_iff_toNat_le.mpr (by have := sound.within.2; omega)) hs (UInt64.le_iff_toNat_le.mpr bt.2.1) mvS
  refine ⟨⟨?_, fun grew => ?_⟩, ?_, fun grew => ?_⟩
  · have := pa.lock
    omega
  · by_cases none : (Impl.TradeMoney.split o.qty heldShort heldLong).charged true = 0
    · have zero := nothing_added mvL none
      have units := pa.units
      have out := movedS.enough
      rw [units.1, units.2, zero, UInt64.add_zero, UInt64.toNat_sub_of_le _ _
        (UInt64.le_iff_toNat_le.mpr out)] at grew
      omega
    · rw [na, Bool.or_eq_true]
      exact .inl (bne_iff_ne.mpr none)
  · have := pb.lock
    omega
  · by_cases none : (Impl.TradeMoney.split o.qty heldShort heldLong).charged false = 0
    · have zero := nothing_added mvS none
      have units := pb.units
      have out := movedL.enough
      rw [units.1, units.2, zero, UInt64.add_zero, UInt64.toNat_sub_of_le _ _
        (UInt64.le_iff_toNat_le.mpr out)] at grew
      omega
    · rw [nb, Bool.or_eq_true]
      exact .inl (bne_iff_ne.mpr none)

/-- **4c for a trade.** -/
theorem lockStaysWithUnits {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {p : Pubkey}
    (sane : Sane d.before d.pid d.dex) (one : p = d.a ∨ p = d.b) : Lock.Holds d.before d.after p := by
  intro l first l' second market same
  have was := (trader done one).1
  have is := (trader done one).2.1
  have inBefore := (List.mem_filter.mp first).1
  by_cases traded : l.market ∈ d.fills.map (·.market)
  rotate_left
  · have legs := (trader done one).2.2 l.market traded
    have held : l' ∈ positions d.before p := by
      have : l' ∈ legsIn d.after p l.market :=
        List.mem_filter.mpr ⟨(List.mem_filter.mp second).1, decide_eq_true market⟩
      rw [legs] at this
      exact (List.mem_filter.mp this).1
    have eq := Lock.one_per_market sane was inBefore held market
    subst eq
    refine Nat.le_trans (Nat.min_le_left _ _) (Nat.div_le_of_le_mul ?_)
    rw [Nat.mul_comm l'.rawBasis.toNat]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  obtain ⟨f, mem, at_⟩ := List.mem_map.mp traded
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have so := Proofs.TradeDone.sound done sane mem
  obtain ⟨ka, kb⟩ := fill_lock fd.run so
  have sides := Proofs.TradeEffects.one_side_after fd.run so
  have words := cost_in_words done sane mem fd.run
  -- the record before
  have legOne : legsIn d.before p f.market = [l] := by
    rcases one_record (k := f.market) sane was with none | ⟨q, one_, q_mem, q_market⟩
    · have : l ∈ legsIn d.before p f.market := List.mem_filter.mpr ⟨inBefore, decide_eq_true at_.symm⟩
      rw [none] at this
      exact absurd this List.not_mem_nil
    · rw [one_, Lock.one_per_market sane was inBefore q_mem (q_market.trans at_)]
  have readIs : read d.before p f.market = positionOf l := by
    unfold read
    rw [legOne]
  have inAfter : l' ∈ legsIn d.after p f.market :=
    List.mem_filter.mpr ⟨(List.mem_filter.mp second).1, decide_eq_true (market.trans at_.symm)⟩
  have finish : ∀ (y : Position) (lock : UInt64) (n : Tally),
      Stored d.after p f.market (f.m d.before).marketId { y with lock } →
      (y.long = 0 ∨ y.short = 0) → y.lock ≤ lock →
      LockKept (Proofs.TradeEffects.indexOf (bookOf (f.m d.before)) (positionOf l)) (bookOf (f.m d.before)).pool
        (positionOf l) y n →
      (n.needsInitial = true → NeedsInitial d.before p d.fills) →
      min ((l.lockedMm.toNat - (-(booked d.before l)).toNat) * l'.rawBasis.toNat / l.rawBasis.toNat)
        l'.cachedMm.toNat ≤ l'.lockedMm.toNat := by
    intro y lock n stored oneSide up kept needs
    unfold Stored at stored
    split at stored
    · rw [stored] at inAfter
      exact absurd inAfter List.not_mem_nil
    obtain ⟨q, q_is, holds⟩ := stored
    rw [q_is, List.mem_singleton] at inAfter
    subst inAfter
    obtain ⟨raw, -, -, cmm, -, locked⟩ := holds.numbers
    have raw : l'.rawBasis = y.long + y.short := raw
    have cmm : l'.cachedMm = y.mm := cmm
    have locked : l'.lockedMm = lock := locked
    have units : l'.rawBasis.toNat = y.long.toNat + y.short.toNat := by
      rw [raw]
      rcases oneSide with z | z <;> rw [z]
      · rw [UInt64.zero_add]
        exact (Nat.zero_add _).symm
      · rw [UInt64.add_zero]
        rfl
    have sideNow : l.side ≠ SIDE_FLAT := of_decide_eq_true (List.mem_filter.mp first).2
    have shape := (sane.2.1 p was).2.2.2 l inBefore
    have oldUnits : (positionOf l).long.toNat + (positionOf l).short.toNat = l.rawBasis.toNat := by
      have d' : SIDE_LONG ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG := by decide
      rcases shape.2.2.2.1 with flat | long | short
      · exact absurd flat sideNow
      · simp [positionOf, long, d'.1]
      · simp [positionOf, short, d'.2]
    have loss : Proofs.TradeWorks.lossOf (Proofs.TradeEffects.indexOf (bookOf (f.m d.before)) (positionOf l))
        (bookOf (f.m d.before)).pool (Proofs.TradeReduces.asTrader (positionOf l)) = (-(booked d.before l)).toNat := by
      have words := (loss_in_words (k := f.market) sane was (bookOf (f.m d.before)).pool (f.m d.before) rfl
        (positionOf l) readIs.symm).1
      rw [legOne] at words
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at words
      unfold Proofs.TradeWorks.lossOf
      rw [words]
      unfold booked Headline.result
      have m : marketAt d.before l.market = f.m d.before := by rw [← at_]; rfl
      rw [m]
      rfl
    have low := kept.1
    rw [loss] at low
    have old : (positionOf l).lock.toNat = l.lockedMm.toNat := rfl
    rw [old] at low
    have le := UInt64.le_iff_toNat_le.mp up
    rw [show l'.cachedMm.toNat = y.mm.toNat by rw [cmm], show l'.lockedMm.toNat = lock.toNat by rw [locked]]
    by_cases grew : l.rawBasis.toNat < l'.rawBasis.toNat
    · -- more units: the locks are full
      have full := ((moreNeedsAll done sane p (by rcases one with h | h <;> simp [h])).1
        (.inl (needs (kept.2 (by omega))))).2.2 l' (List.mem_filter.mp second).1
      have := UInt64.le_iff_toNat_le.mp full
      rw [cmm, locked] at this
      exact Nat.le_trans (Nat.min_le_right _ _) this
    · have scaled : (l.lockedMm.toNat - (-(booked d.before l)).toNat) * l'.rawBasis.toNat / l.rawBasis.toNat ≤
          l.lockedMm.toNat - (-(booked d.before l)).toNat := by
        refine Nat.div_le_of_le_mul ?_
        rw [Nat.mul_comm l.rawBasis.toNat]
        exact Nat.mul_le_mul_left _ (Nat.le_of_not_lt grew)
      omega
  have needsOf : ∀ (n : Tally), (n.needsInitial = true ↔
      0 < f.adds d.before p ∨ f.Outside d.before ∧ 0 < f.cost d.before p) →
      n.needsInitial = true → NeedsInitial d.before p d.fills :=
    fun n iff h => ⟨f, mem, iff.mp h⟩
  have who : p = f.buyer ∨ p = f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases one with h | h
    · exact .inl (h.trans h1.symm)
    · exact .inr (h.trans h2.symm)
    · exact .inr (h.trans h2.symm)
    · exact .inl (h.trans h1.symm)
  rcases who with buyer | seller
  · rw [← buyer, readIs] at ka
    exact finish a' lockB ta (buyer ▸ fd.buyer) sides.1 fd.locks.1 ka (needsOf ta (buyer ▸ words.2.2.2.1))
  · rw [← seller, readIs] at kb
    exact finish b' lockS tb (seller ▸ fd.seller) sides.2 fd.locks.2.2.1 kb (needsOf tb (seller ▸ words.2.2.2.2))

end Percolator.Core.Proofs.TradeDone
