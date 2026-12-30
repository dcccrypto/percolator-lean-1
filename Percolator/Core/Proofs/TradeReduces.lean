import Percolator.Core.Proofs.CreditSafe
import Percolator.Core.Proofs.TradePurse
import Percolator.Core.Proofs.TradeWorks

/-! # Two traders who reduce are never refused (trade sentence 23b)

`reduces`: a fill works if both hold the quantity and can pay their losses. At the mark price that is all,
whatever the margins are and however old the prices are. At any other price, the one who pays the difference must have
young prices and be able to afford it. -/
namespace Percolator.Core.Proofs.TradeReduces

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle (Side Pool settle excess setMargins)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split split Split.charged Split.takenOff pay Money)
open Percolator.Core.Impl.TradeBook (bookBoth)
open Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeStep (gap gap_eq feeOf priceDiff)
open Percolator.Core.Proofs.TradeMoney (split_ok pay_ok)
open Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeFill

/-- Booking both works, if there is so much money. -/
theorem bookBoth_works {t : Terms} {kA kB : UInt64} {p : Pool} {a b : Impl.Settle.Trader}
    (bps : t.lendBps.toNat ≤ 10000) (owed : a.unpaid.toNat + b.unpaid.toNat ≤ p.owed.toNat)
    (money : p.insurance.toNat + p.cash.toNat + a.cash.toNat + (lossOf kA p a - a.cash.toNat) + b.cash.toNat +
      (lossOf kB p b - b.cash.toNat) < 2 ^ 64) :
    ∃ p' a' b' debtA debtB, (bookBoth t.toTerms kA kB p a b).eval = .ok (p', a', b', debtA, debtB) ∧
      debtA.toNat = lossOf kA p a - a.cash.toNat ∧ debtB.toNat = lossOf kB p b - b.cash.toNat ∧
      p'.insurance.toNat + p'.cash.toNat + a'.cash.toNat + b'.cash.toNat = p.insurance.toNat + p.cash.toNat +
        a.cash.toNat + debtA.toNat + b.cash.toNat + debtB.toNat ∧
      a.cash.toNat ≤ a'.cash.toNat + lossOf kA p a ∧ b.cash.toNat ≤ b'.cash.toNat + lossOf kB p b := by
  obtain ⟨p1, a1, debtA, h1, dA, cA, e1, o1⟩ := book_works (k := kA) (p := p) (x := a) (by omega) (by omega)
  have same : lossOf kB p b = lossOf kB p1 b := loss_any kB p p1 b b.cash
  obtain ⟨p2, b1, debtB, h2, dB, cB, e2, o2⟩ := book_works (k := kB) (p := p1) (x := b) (by omega)
    (by rw [← same]; omega)
  rw [← same] at dB cB
  obtain ⟨⟨p', a', b'⟩, h3⟩ := payBoth_works (t := t.toTerms) (p := p2) (a := a1) (b := b1) bps (by omega) (by omega)
  obtain ⟨p3, h4, h5⟩ := TradeBook.payBoth_eq h3
  have e4 := (payGains_ok h4).1.money
  have e5 := (payGains_ok h5).1.money
  have a4 := (payGains_ok h4).1.worth
  have a5 := (payGains_ok h4).1.claims
  have b4 := (payGains_ok h5).1.worth
  have b5 := (payGains_ok h5).1.claims
  unfold Settle.worth at a4 b4
  refine ⟨p', a', b', debtA, debtB, ?_, dA, dB, by omega, by omega, by omega⟩
  simp only [bookBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, h1, _, h2, _, h3, rfl⟩

/-- If both hold the quantity, both only close. -/
theorem split_closes {qty short long : UInt64} (h1 : qty ≤ short) (h2 : qty ≤ long) :
    let s := split qty short long
    s.closes = qty ∧ s.opens = 0 ∧ s.over = 0 ∧ ∀ buyer, s.charged buyer = 0 ∧ s.takenOff buyer = qty := by
  obtain ⟨c, -, w⟩ := split_ok qty short long
  dsimp only at c w ⊢
  generalize split qty short long = s at *
  rw [UInt64.le_iff_toNat_le] at h1 h2
  have e1 : s.closes = qty := UInt64.toNat_inj.mp (by omega)
  have e2 : s.opens = 0 := UInt64.toNat_inj.mp (show s.opens.toNat = 0 by omega)
  have e3 : s.over = 0 := UInt64.toNat_inj.mp (show s.over.toNat = 0 by omega)
  refine ⟨e1, e2, e3, fun buyer => ⟨?_, ?_⟩⟩
  · unfold Split.charged
    split <;> simp [e2, e3]
  · unfold Split.takenOff
    split <;> simp [e1, e3]

/-- What a position is worth can always be computed. -/
theorem worth_works {s : Side} {units : UInt64} (hu : units.toNat ≤ s.units.toNat) :
    ∃ held, (Impl.TradeFill.worth s units).eval = .ok held := by
  unfold Impl.TradeFill.worth
  rw [Scalar.eval_ite]
  split
  · exact ⟨_, rfl⟩
  · rename_i c
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le] at c
    refine floor_works (by omega) (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) s.contracts.toNat_lt)
    exact Nat.mul_le_mul_right _ hu

/-- A trade in which nobody opens costs only the price difference, and its money part always works. -/
theorem pay_works {t : Terms} {s : Split} {qty price contracts fees premium : UInt64}
    (whole : s.closes.toNat + s.over.toNat + s.opens.toNat = qty.toNat)
    (free : s.charged true = 0 ∧ s.charged false = 0) (small : gap t qty price < 2 ^ 64) :
    ∃ z, (pay t s qty price contracts fees premium).eval = .ok z ∧ let d := priceDiff t qty price
      z.buyerPays.toNat = d.toNat ∧ z.buyerGets.toNat = (-d).toNat ∧ z.sellerPays.toNat = (-d).toNat ∧
      z.sellerGets.toNat = d.toNat := by
  have z : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨diff, h1⟩ := ceil_works (a := qty) (b := excess price t.mark + excess t.mark price) (d := POS_SCALE)
    (by decide) (by rw [gap_eq]; exact small)
  have e1 := (mulDivCeil_exact h1).2.2.1
  rw [gap_eq] at e1
  have eD : diff.toNat = gap t qty price := by rw [e1, gap, Proofs.Settle.ceilDiv_eq]
  have h2 : (Impl.Settle.shareOfValue t.mark 0 t.feeBps).eval = .ok 0 := by
    simp only [Impl.Settle.shareOfValue, Scalar.eval_ok_bind]
    refine ⟨0, (mulDivCeil_eval_ok_iff ..).mpr ⟨by decide, ?_, ?_, ?_⟩,
      (mulDivCeil_eval_ok_iff ..).mpr ⟨by decide, ?_, ?_, ?_⟩⟩ <;> rw [z, Nat.zero_mul] <;> decide
  have a0 (x : UInt64) (e : UInt64) : (checkedAdd x 0 e).eval = .ok x := by
    have := add_works (a := x) (b := 0) (by have := x.toNat_lt; omega) e
    rwa [UInt64.add_zero] at this
  suffices ∃ z, (pay t s qty price contracts fees premium).eval = .ok z ∧ (z.buyerGets.toNat = 0 ∨
      z.buyerPays.toNat = 0) ∧ (z.sellerGets.toNat = 0 ∨ z.sellerPays.toNat = 0) by
    obtain ⟨y, h, o1, o2⟩ := this
    have p := pay_ok whole h
    have f : feeOf t 0 = 0 := (shareOfValue_ok h2).symm
    have b := p.buyer
    have c := p.seller
    rw [free.1, f] at b
    rw [free.2, f] at c
    exact ⟨y, h, by omega, by omega, by omega, by omega⟩
  simp only [pay, free.1, free.2, Scalar.eval_ok_bind]
  by_cases up : t.mark ≤ price
  · simp only [up, ite_true, UInt64.sub_self]
    exact ⟨_, ⟨diff, h1, 0, h2, 0, h2, _, a0 _ _, _, a0 _ _, 0, a0 _ _, fees, a0 _ _, rfl⟩, .inl rfl, .inr rfl⟩
  · simp only [up, ite_false, UInt64.sub_zero]
    exact ⟨_, ⟨diff, h1, 0, h2, 0, h2, _, a0 _ _, _, a0 _ _, 0, a0 _ _, fees, a0 _ _, rfl⟩, .inr rfl, .inl rfl⟩

/-- The limits of the program for the numbers that a trade reads (`Limits`). -/
structure InLimits (t : Terms) (m : Book) : Prop where
  bps : t.mmBps.toNat ≤ 10000 ∧ t.imBps.toNat ≤ 10000 ∧ t.lendBps.toNat ≤ 10000
  order : t.mmBps ≤ t.imBps
  minimum : t.minMargin.toNat ≤ 10 ^ 17
  mark : t.mark.toNat ≤ 10 ^ 12
  long : m.long.contracts.toNat ≤ m.long.units.toNat ∧ m.long.units ≤ MAX_RAW ∧ m.long.contracts.toNat ≤ 10 ^ 13 ∧
    m.long.contracts.toNat * t.mark.toNat ≤ 10 ^ 23
  short : m.short.contracts.toNat ≤ m.short.units.toNat ∧ m.short.units ≤ MAX_RAW ∧
    m.short.contracts.toNat ≤ 10 ^ 13 ∧ m.short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23

/-- Setting the margins of a position always works. -/
theorem place_works {t : Terms} {m : Book} {lock money unpaid long short : UInt64}
    (bps : t.mmBps.toNat ≤ 10000 ∧ t.imBps.toNat ≤ 10000) (minimum : t.minMargin.toNat ≤ 10 ^ 17)
    (side : (sideOf m long short).contracts.toNat ≤ 10 ^ 13 ∧
      (sideOf m long short).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 ∧
      (long + short).toNat ≤ (sideOf m long short).units.toNat) :
    ∃ x freed, (place t m lock money unpaid long short).eval = .ok (x, freed) ∧
      Placed t m lock money unpaid long short x freed ∧ x.mm.toNat ≤ 2 ^ 57 ∧ x.im.toNat ≤ 2 ^ 57 := by
  obtain ⟨y, h1, b1, b2⟩ := setMargins_works (t := t.toTerms) (s := sideOf m long short)
    (x := ⟨0, long + short, 0, 0, 0, 0⟩) bps minimum side.1 side.2.1 side.2.2
  have h : (place t m lock money unpaid long short).eval = .ok (⟨long, short, (sideOf m long short).k, unpaid, y.mm,
      y.im, Impl.Settle.least (Impl.Settle.least lock money) y.mm⟩,
      money - Impl.Settle.least (Impl.Settle.least lock money) y.mm) := by
    simp only [place, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨y, h1, rfl⟩
  exact ⟨_, _, h, place_ok h, b1, b2⟩

/-- What the purse of a trader needs to contain. -/
structure Contains (p : Purse) (x : Position) : Prop where
  parts : x.lock.toNat ≤ p.locked.toNat ∧ x.mm.toNat ≤ p.allMm.toNat ∧ x.im.toNat ≤ p.allIm.toNat
  sums : p.allMm.toNat ≤ 2 ^ 62 ∧ p.allIm.toNat ≤ 2 ^ 62
  fresh : p.sum = ⟨0, 0, 0, 0, false⟩

/-- A position as the booking reads it. -/
def asTrader (x : Position) : Impl.Settle.Trader := ⟨x.lock, x.long + x.short, x.entryK, x.unpaid, 0, 0⟩

/-- After his loss and `cost`, the trader has the maintenance margins of all his positions as they are before the fill,
    and the initial margins too if the price is `wide` (outside the band). Gains do not count.
    `s` is the side of this position. -/
structure Affords (t : Terms) (wide : Bool) (s : Side) (m : Pool) (p : Purse) (x : Position) (cost : Nat) : Prop where
  /-- The locks of the other positions are full. -/
  others : p.allMm.toNat + x.lock.toNat = p.locked.toNat + x.mm.toNat
  mm : lossOf s.k m (asTrader x) + cost + marginNat t.toTerms s (x.long + x.short) t.mmBps ≤
    p.free.toNat + x.lock.toNat
  im : wide = true →
    lossOf s.k m (asTrader x) + cost + marginNat t.toTerms s (x.long + x.short) t.imBps + p.allIm.toNat ≤
      p.free.toNat + p.locked.toNat + x.im.toNat

/-- What a fill does to a trader who only reduces. `cost` is the price difference that he pays, or gets if it is
    negative. `s` is his side before the fill. -/
structure Reduced (t : Terms) (wide : Bool) (s : Side) (m : Pool) (x y : Position) (n : Tally) (cost : Int) : Prop where
  mm : y.mm.toNat ≤ marginNat t.toTerms s (x.long + x.short) t.mmBps ∧ y.mm.toNat ≤ 2 ^ 57
  im : y.im.toNat ≤ marginNat t.toTerms s (x.long + x.short) t.imBps ∧ y.im.toNat ≤ 2 ^ 57
  lock : y.lock.toNat ≤ x.lock.toNat ∧ y.lock.toNat ≤ y.mm.toNat
  debt : n.debt.toNat = lossOf s.k m (asTrader x) - x.lock.toNat
  freed : x.lock.toNat ≤ n.freed.toNat + y.lock.toNat + lossOf s.k m (asTrader x)
  money : n.gets.toNat = (-cost).toNat ∧ n.pays.toNat = cost.toNat
  need : n.needsInitial = (wide && decide (0 < cost))

/-- After such a fill the purse can be settled, and passes the check: always if it cost nothing, and otherwise if the
    trader's prices are young and he can afford it. -/
theorem purse_works {t : Terms} {wide : Bool} {s : Side} {m : Pool} {p : Purse} {x y : Position} {n : Tally}
    {cost : Int}
    {young : Bool} {credit : UInt64} (c : Contains p x) (r : Reduced t wide s m x y n cost)
    (can : lossOf s.k m (asTrader x) ≤ p.free.toNat + x.lock.toNat)
    (money : p.free.toNat + p.locked.toNat + n.freed.toNat + y.lock.toNat + n.gets.toNat <
      2 ^ 64 + n.debt.toNat + x.lock.toNat)
    (pays : 0 < cost → young = true ∧ Affords t wide s m p x cost.toNat) :
    ∃ p1 p2, (p.add x y n).eval = .ok p1 ∧ p1.settled.eval = .ok p2 ∧
      ((topUp p2 y).1.check young credit).eval = .ok () := by
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, c6⟩ := c
  obtain ⟨⟨m1, m2⟩, ⟨i1, i2⟩, ⟨l1, l2⟩, debt, freed, ⟨gets, paid⟩, need⟩ := r
  have z : (0 : UInt64).toNat = 0 := rfl
  have b1 := n.debt.toNat_lt
  have b2 := n.freed.toNat_lt
  have b3 := n.gets.toNat_lt
  have b4 := n.pays.toNat_lt
  have w : TradePurse.Within p [⟨x, y, n⟩] := by
    refine ⟨?_, ?_, ?_, fun x hx => List.mem_singleton.mp hx ▸ l1, ?_, ?_⟩ <;>
      simp only [TradePurse.total_cons, TradePurse.total_nil] <;> omega
  obtain ⟨p1, h1⟩ : ∃ p1, (p.add x y n).eval = .ok p1 := by
    have s1 := sub_toNat c1
    have s2 := sub_toNat c2
    have s3 := sub_toNat c3
    simp only [Purse.add, Scalar.eval_ok_bind, Scalar.eval_ok_pure, c6]
    exact ⟨_, _, add_works (by omega) _, _, add_works (by omega) _, _, add_works (by omega) _, _,
      add_works (by omega) _, _, add_works (by omega) _, _, add_works (by omega) _, _, add_works (by omega) _, rfl⟩
  obtain ⟨f, k1, k2, k3, k4, k5, k6, k7, k8⟩ := (TradePurse.add_iff (x := ⟨x, y, n⟩) w).mp h1
  simp only [TradePurse.total_cons, TradePurse.total_nil, Nat.add_zero, List.mem_singleton, exists_eq_left, c6, z,
    Nat.zero_add, need, Bool.false_eq_true, false_or] at k1 k2 k3 k4 k5 k6 k7 k8
  have f' := congrArg UInt64.toNat f
  have enough : p1.sum.pays.toNat ≤ p1.free.toNat - p1.sum.debt.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
    by_cases more : 0 < cost
    · have := (pays more).2.mm
      omega
    · omega
  obtain ⟨p2, h2, e2, h3⟩ : ∃ p2, p1.settled.eval = .ok p2 ∧ p2 = { p1 with free := p2.free } ∧
      p2.free.toNat + p1.sum.debt.toNat + p1.sum.pays.toNat =
        p1.free.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
    have s1 := sub_toNat (a := p1.free) (b := p1.sum.debt) (by omega)
    have s2 := add_toNat (a := p1.free - p1.sum.debt) (b := p1.sum.freed) (by omega)
    have s3 := add_toNat (a := p1.free - p1.sum.debt + p1.sum.freed) (b := p1.sum.gets) (by omega)
    have s4 := sub_toNat (a := p1.free - p1.sum.debt + p1.sum.freed + p1.sum.gets) (b := p1.sum.pays) (by omega)
    have e : ({ p1 with free := p1.free - p1.sum.debt + p1.sum.freed + p1.sum.gets - p1.sum.pays } : Purse).free.toNat +
        p1.sum.debt.toNat + p1.sum.pays.toNat = p1.free.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
      dsimp only
      omega
    exact ⟨_, TradePurse.settled_iff.mpr ⟨by omega, by omega, enough, rfl, e⟩, rfl, e⟩
  refine ⟨p1, p2, h1, h2, ?_⟩
  have q1 : p2.locked = p1.locked := by rw [e2]
  have q2 : p2.allMm = p1.allMm := by rw [e2]
  have q3 : p2.allIm = p1.allIm := by rw [e2]
  have q4 : p2.sum = p1.sum := by rw [e2]
  have o1 := sub_toNat l2
  have o2 := least_toNat (y.mm - y.lock) p2.free
  have o3 := sub_toNat (a := p2.free) (b := Impl.Settle.least (y.mm - y.lock) p2.free) (by omega)
  have b5 := p1.locked.toNat_lt
  have o4 := add_toNat (a := p1.locked) (b := Impl.Settle.least (y.mm - y.lock) p2.free) (by omega)
  refine TradePurse.check_iff.mpr ⟨by dsimp only [topUp]; rw [q1]; omega, fun more => ?_⟩
  dsimp only [topUp] at more
  rw [q4] at more
  have both : p1.sum.needsInitial = true → wide = true ∧ 0 < cost := fun a => by
    have := k8.mp a
    rwa [Bool.and_eq_true, decide_eq_true_eq] at this
  have more : 0 < cost := by
    rcases more with a | a
    · exact (both a).2
    · omega
  obtain ⟨yes, ⟨a1, a2, a3⟩⟩ := pays more
  refine ⟨yes, ?_, fun needs => ?_⟩
  · dsimp only [topUp]
    rw [q1, q2]
    exact UInt64.toNat_inj.mp (by omega)
  · dsimp only [topUp] at needs
    rw [q4] at needs
    have a3 := a3 (both needs).1
    dsimp only [topUp]
    rw [q1, q3]
    omega

/-- A fill in which both only close always works, whatever the traders have in other markets. -/
theorem fill_reduces {t : Terms} {o : Order} {slot : UInt64} {m : Book} {a b : Position} (limits : InLimits t m)
    (some : 0 < o.qty) (high : o.price.toNat ≤ 10 ^ 12)
    (sides : a.long = 0 ∧ b.short = 0) (units : a.short ≤ m.short.units ∧ b.long ≤ m.long.units)
    (holdA : o.qty.toNat ≤ TradeSides.worth m.short.units.toNat m.short.contracts.toNat a.short.toNat)
    (holdB : o.qty.toNat ≤ TradeSides.worth m.long.units.toNat m.long.contracts.toNat b.long.toNat)
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat) (legs : 2 ≤ m.openLegs.toNat)
    (money : m.pool.insurance.toNat + m.pool.cash.toNat + a.lock.toNat +
      (lossOf m.short.k m.pool (asTrader a) - a.lock.toNat) + b.lock.toNat +
      (lossOf m.long.k m.pool (asTrader b) - b.lock.toNat) < 2 ^ 64) :
    ∃ m' a' ta b' tb, (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb)) ∧
      Reduced t (decide (Proofs.TradeFill.Far t (pick o.price o.price t.mark))) m.short m.pool a a' ta
        (priceDiff t o.qty (pick o.price o.price t.mark)) ∧
      Reduced t (decide (Proofs.TradeFill.Far t (pick o.price o.price t.mark))) m.long m.pool b b' tb
        (-priceDiff t o.qty (pick o.price o.price t.mark)) ∧
      -- no money appears from nowhere
      ta.freed.toNat + a'.lock.toNat + tb.freed.toNat + b'.lock.toNat ≤ m.pool.insurance.toNat +
        m.pool.cash.toNat + a.lock.toNat + ta.debt.toNat + b.lock.toNat + tb.debt.toNat := by
  obtain ⟨bps, order, minimum, mark, ⟨l1, l2, l3, l4⟩, ⟨s1, s2, s3, s4⟩⟩ := limits
  obtain ⟨sideA, sideB⟩ := sides
  obtain ⟨unitsA, unitsB⟩ := units
  rw [UInt64.le_iff_toNat_le] at unitsA unitsB
  have z : (0 : UInt64).toNat = 0 := rfl
  have price : (pick o.price o.price t.mark).toNat ≤ 10 ^ 12 := by
    rw [pick_eq]
    split
    · exact mark
    · exact high
  generalize hP : pick o.price o.price t.mark = price' at *
  have q0 : 0 < o.qty.toNat := UInt64.lt_iff_toNat_lt.mp some
  -- what both hold, in contracts
  obtain ⟨heldShort, h1⟩ := worth_works unitsA
  obtain ⟨heldLong, h2⟩ := worth_works unitsB
  have eS := worth_ok h1
  have eL := worth_ok h2
  have geS : o.qty ≤ heldShort := UInt64.le_iff_toNat_le.mpr (by omega)
  have geL : o.qty ≤ heldLong := UInt64.le_iff_toNat_le.mpr (by omega)
  obtain ⟨closes, opens, over, both⟩ := split_closes geS geL
  -- booking
  obtain ⟨pool, x, y, debtA, debtB, h3, dA, dB, kept, lossA, lossB⟩ := bookBoth_works (t := t) (kA := m.short.k)
    (kB := m.long.k) (p := m.pool) (a := asTrader a) (b := asTrader b) bps.2.2 owed money
  dsimp only [asTrader] at kept dA dB lossA lossB
  -- the sides
  obtain ⟨long, sold, h4⟩ := move_works l1 l2 unitsB eL geL
  obtain ⟨short, covered, h5⟩ := move_works s1 s2 unitsA eS geS
  have mL := TradeSides.move_ok (UInt64.le_iff_toNat_le.mpr l1) (UInt64.le_iff_toNat_le.mpr unitsB) eL geL h4
  have mS := TradeSides.move_ok (UInt64.le_iff_toNat_le.mpr s1) (UInt64.le_iff_toNat_le.mpr unitsA) eS geS h5
  have uL := mL.units
  have uS := mS.units
  have kL := mL.contracts
  have kS := mS.contracts
  have nL := mL.enough
  have nS := mS.enough
  have vL := Nat.mul_le_mul_right t.mark.toNat (show long.contracts.toNat ≤ m.long.contracts.toNat by omega)
  have vS := Nat.mul_le_mul_right t.mark.toNat (show short.contracts.toNat ≤ m.short.contracts.toNat by omega)
  have gC := greatest_toNat long.contracts short.contracts
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  obtain ⟨value, h6⟩ := ceil_works (a := Impl.Settle.greatest long.contracts short.contracts) (b := t.mark)
    (d := POS_SCALE) (by decide) (by
      have : max long.contracts.toNat short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
        rcases Nat.le_total long.contracts.toNat short.contracts.toNat with h | h
        · rw [Nat.max_eq_right h]; omega
        · rw [Nat.max_eq_left h]; omega
      rw [gC, e6]
      simp only [Proofs.Settle.ceilDiv_eq]
      omega)
  -- the money: at most the price difference is paid
  have small : gap t o.qty price' < 2 ^ 64 := by
    have q1 : o.qty.toNat ≤ 10 ^ 13 := by
      rw [UInt64.le_iff_toNat_le] at geL
      have := mL.contracts
      have := move_few l1 unitsB eL
      omega
    have := Nat.mul_le_mul q1 (show price'.toNat - t.mark.toNat + (t.mark.toNat - price'.toNat) ≤ 10 ^ 12 by omega)
    unfold gap
    simp only [Proofs.Settle.ceilDiv_eq]
    rw [e6]
    omega
  generalize hD : priceDiff t o.qty price' = d at *
  obtain ⟨money', h7, zA, zA', zB, zB'⟩ := pay_works (t := t) (s := split o.qty heldShort heldLong) (qty := o.qty)
    (price := price') (contracts := Impl.Settle.greatest long.contracts short.contracts) (fees := m.fees)
    (premium := Proofs.TradeFill.start t slot m (split o.qty heldShort heldLong).opens
      (Impl.Settle.greatest long.contracts short.contracts)) (split_ok ..).2.2 ⟨(both true).1, (both false).1⟩ small
  rw [hD] at zA zA' zB zB'
  -- the three words of the premium
  let change : UInt64 := if (split o.qty heldShort heldLong).over + (split o.qty heldShort heldLong).opens != 0 &&
    t.feeBps != 0 then 1 else 0
  let premium : UInt64 := pick change money'.premium m.premium
  let since : UInt64 := pick change slot m.premiumSlot
  let owed' : UInt64 := pick change (pick (m.long.units ||| m.short.units)
    (Impl.Funding.owedAt t.premSpeed m.premium m.premiumSlot m.fundingOwed t.lastSlot slot) PREM_ZERO) m.fundingOwed
  have rA := sub_toNat nS
  have rB := sub_toNat nL
  -- the count of positions
  have count (u : UInt64) : (if u = 0 then (0 : UInt64) else 1).toNat ≤ 1 := by split <;> decide
  have two (u v : UInt64) : ((if u = 0 then (0 : UInt64) else 1) + if v = 0 then 0 else 1).toNat ≤ 2 := by
    have := count u
    have := count v
    rw [add_toNat (by omega)]
    omega
  have posA : a.long + a.short ≠ 0 := fun h => by
    rw [sideA, UInt64.zero_add] at h
    rw [h] at holdA
    simp only [z, TradeSides.worth, Nat.zero_mul, Nat.zero_div, ite_self] at holdA
    omega
  have posB : b.long + b.short ≠ 0 := fun h => by
    rw [sideB, UInt64.add_zero] at h
    rw [h] at holdB
    simp only [z, TradeSides.worth, Nat.zero_mul, Nat.zero_div, ite_self] at holdB
    omega
  have h8 := sub_works (a := m.openLegs) (b := (1 : UInt64) + 1) legs
  have fewer := sub_toNat (a := m.openLegs) (b := (1 : UInt64) + 1) legs
  have b8 := m.openLegs.toNat_lt
  have h9 := add_works (a := m.openLegs - (1 + 1)) (b := (if a.long + 0 + (a.short - covered) = 0 then 0 else 1) +
      if b.long - sold + (b.short + 0) = 0 then 0 else 1) (by
    have := two (a.long + 0 + (a.short - covered)) (b.long - sold + (b.short + 0))
    have : ((1 : UInt64) + 1).toNat = 2 := rfl
    omega)
  -- both traders
  generalize hN : m.openLegs - (1 + 1) + ((if a.long + 0 + (a.short - covered) = 0 then 0 else 1) +
      if b.long - sold + (b.short + 0) = 0 then 0 else 1) = openCount at h9
  have fallS (bps : UInt64) := margin_falls (t := t.toTerms) (bps := bps) s1 unitsA q0 h5 mS
  have fallL (bps : UInt64) := margin_falls (t := t.toTerms) (bps := bps) l1 unitsB q0 h4 mL
  obtain ⟨a', freedA, h10, pA, mA, iA⟩ := place_works (t := t)
    (m := ⟨long, short, pool, openCount, money'.fees, premium, since, owed'⟩) (lock := a.lock) (money := x.cash)
    (unpaid := x.unpaid) (long := a.long + 0) (short := a.short - covered) ⟨bps.1, bps.2.1⟩ minimum (by
      rw [sideA, UInt64.add_zero]
      simp only [sideOf, pick_eq, ite_true, UInt64.zero_add, rA]
      omega)
  obtain ⟨b', freedB, h11, pB, mB, iB⟩ := place_works (t := t)
    (m := ⟨long, short, pool, openCount, money'.fees, premium, since, owed'⟩) (lock := b.lock) (money := y.cash)
    (unpaid := y.unpaid) (long := b.long - sold) (short := b.short + 0) ⟨bps.1, bps.2.1⟩ minimum (by
      rw [sideB, UInt64.add_zero]
      simp only [sideOf, pick_eq, UInt64.add_zero]
      split
      · rename_i h
        rw [h, z]
        omega
      · rw [rB]
        omega)
  have eA (bps : UInt64) : marginNat t.toTerms (sideOf ⟨long, short, pool, openCount, money'.fees, premium, since,
      owed'⟩
      (a.long + 0) (a.short - covered)) (a.long + 0 + (a.short - covered)) bps =
      marginNat t.toTerms short (a.short - covered) bps := by
    rw [sideA, UInt64.add_zero, UInt64.zero_add]
    rfl
  have eB (bps : UInt64) : marginNat t.toTerms (sideOf ⟨long, short, pool, openCount, money'.fees, premium, since,
      owed'⟩
      (b.long - sold) (b.short + 0)) (b.long - sold + (b.short + 0)) bps =
      marginNat t.toTerms long (b.long - sold) bps := by
    rw [sideB, UInt64.add_zero, UInt64.add_zero]
    by_cases gone : b.long - sold = 0
    · simp only [marginNat, gone, ite_true]
    · simp only [marginNat, contractsNat, sideOf, pick_eq, gone, ite_false]
  obtain ⟨maxGap, h12⟩ : ∃ g, (bpsFloor t.mark (t.imBps - t.mmBps)).eval = .ok g := by
    refine floor_works (by decide) ?_
    rw [UInt64.le_iff_toNat_le] at order
    have := sub_toNat order
    have := Nat.mul_le_mul mark (show (t.imBps - t.mmBps).toNat ≤ 10000 by omega)
    rw [scale, show BPS_DEN.toNat = 10000 from rfl]
    omega
  have farIs : decide (maxGap < Impl.Settle.excess (price') t.mark +
      Impl.Settle.excess t.mark (price')) =
      decide (Proofs.TradeFill.Far t (price')) := by
    refine decide_eq_decide.mpr ?_
    rw [UInt64.lt_iff_toNat_lt, Proofs.TradeStep.gap_eq, (bpsFloor_exact h12).2.1]
    rfl
  have needs (gets pays : UInt64) (c : Int) (g : gets.toNat = (-c).toNat) (q : pays.toNat = c.toNat) :
      (decide (maxGap < Impl.Settle.excess (price') t.mark +
        Impl.Settle.excess t.mark (price')) && decide (gets < pays)) =
      (decide (Proofs.TradeFill.Far t (price')) && decide (0 < c)) := by
    rw [farIs]
    exact congrArg _ (decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt, g, q]; omega))
  have redA : Reduced t (decide (Proofs.TradeFill.Far t (price'))) m.short m.pool a a'
      ⟨debtA, freedA, money'.buyerGets, money'.buyerPays, (decide (maxGap < Impl.Settle.excess (price') t.mark +
      Impl.Settle.excess t.mark (price')) && decide (money'.buyerGets < money'.buyerPays))⟩ d := by
    have g1 := pA.mm
    have g2 := pA.im
    have g3 := pA.lock
    have g4 := pA.freed
    rw [eA] at g1 g2
    have g5 := fallS t.mmBps
    have g6 := fallS t.imBps
    refine ⟨⟨?_, mA⟩, ⟨?_, iA⟩, ⟨by omega, by omega⟩, dA, ?_, ⟨zA', zA⟩, needs _ _ _ zA' zA⟩
    · rw [sideA, UInt64.zero_add]
      omega
    · rw [sideA, UInt64.zero_add]
      omega
    · dsimp only [asTrader]
      omega
  have redB : Reduced t (decide (Proofs.TradeFill.Far t (price'))) m.long m.pool b b'
      ⟨debtB, freedB, money'.sellerGets, money'.sellerPays, (decide (maxGap < Impl.Settle.excess (price') t.mark +
      Impl.Settle.excess t.mark (price')) && decide (money'.sellerGets < money'.sellerPays))⟩
      (-d) := by
    have g1 := pB.mm
    have g2 := pB.im
    have g3 := pB.lock
    have g4 := pB.freed
    rw [eB] at g1 g2
    have g5 := fallL t.mmBps
    have g6 := fallL t.imBps
    refine ⟨⟨?_, mB⟩, ⟨?_, iB⟩, ⟨by omega, by omega⟩, dB, ?_, ⟨by dsimp only; omega, zB⟩, needs _ _ _ (by omega) zB⟩
    · rw [sideB, UInt64.add_zero]
      omega
    · rw [sideB, UInt64.add_zero]
      omega
    · dsimp only [asTrader]
      omega
  have roomA := pA.freed
  have roomB := pB.freed
  -- everything in the form of `fill`
  have longB : b.long ≠ 0 := fun h => posB (by rw [h, sideB]; rfl)
  have g3 : (bookBoth t.toTerms (pick a.long m.long.k m.short.k) (pick b.long m.long.k m.short.k) m.pool
      ⟨a.lock, a.long + a.short, a.entryK, a.unpaid, 0, 0⟩
      ⟨b.lock, b.long + b.short, b.entryK, b.unpaid, 0, 0⟩).eval =
      .ok (pool, x, y, debtA, debtB) := by
    rw [pick_eq, pick_eq, ite_eq_left sideA, ite_eq_right longB]
    exact h3
  have g4 : (Impl.TradeSides.move m.long b.long heldLong ((split o.qty heldShort heldLong).takenOff false)
      ((split o.qty heldShort heldLong).charged true)).eval = .ok (long, sold, 0) := by
    rw [(both false).2, (both true).1]
    exact h4
  have g5 : (Impl.TradeSides.move m.short a.short heldShort ((split o.qty heldShort heldLong).takenOff true)
      ((split o.qty heldShort heldLong).charged false)).eval = .ok (short, covered, 0) := by
    rw [(both true).2, (both false).1]
    exact h5
  have g8 (e : UInt64) : (checkedSub m.openLegs ((if a.long + a.short = 0 then 0 else 1) +
      if b.long + b.short = 0 then 0 else 1) e).eval = .ok (m.openLegs - (1 + 1)) := by
    rw [ite_eq_right posA, ite_eq_right posB]
    exact h8 e
  have c1 : decide (0 < o.qty) = true := decide_eq_true some
  refine ⟨⟨long, short, pool, openCount, money'.fees, premium, since, owed'⟩, a',
    ⟨debtA, freedA, money'.buyerGets, money'.buyerPays, (decide (maxGap < Impl.Settle.excess (price') t.mark +
      Impl.Settle.excess t.mark (price')) && decide (money'.buyerGets < money'.buyerPays))⟩, b',
    ⟨debtB, freedB, money'.sellerGets, money'.sellerPays, (decide (maxGap < Impl.Settle.excess (price') t.mark +
      Impl.Settle.excess t.mark (price')) && decide (money'.sellerGets < money'.sellerPays))⟩,
    ?_, redA, redB, by dsimp only; omega⟩
  simp only [fill, near_eq, dear_eq, Scalar.eval_ok_bind, Scalar.eval_ok_require]
  rw [hP]
  exact ⟨heldShort, h1, heldLong, h2, (), c1, maxGap, h12, (), by rw [decide_eq_true closes]; rfl,
    (), by rw [decide_eq_true opens]; rfl, _, g3, _, g4, _, g5, value, h6, (),
    by rw [decide_eq_true opens]; rfl, money', h7, _, g8 _, _, h9 _, _, h10, _, h11,
    by rw [(both true).1, (both false).1]; rfl⟩

/-- **Reducing works** (23b). At the mark always: the ages of the prices and the margins do not matter. At any other
    price if all prices of the one who pays are young and he can afford it: maintenance margins, and initial margins
    only outside the band. -/
theorem reduces {t : Terms} {youngA youngB : Bool} {otherA otherB : UInt64} {o : Order} {slot : UInt64} {m : Book}
    {a b : Position}
    {p q : Purse}
    (limits : InLimits t m) (some : 0 < o.qty) (high : o.price.toNat ≤ 10 ^ 12)
    -- both hold the quantity, on the right side
    (sides : a.long = 0 ∧ b.short = 0) (units : a.short ≤ m.short.units ∧ b.long ≤ m.long.units)
    (holdA : o.qty.toNat ≤ TradeSides.worth m.short.units.toNat m.short.contracts.toNat a.short.toNat)
    (holdB : o.qty.toNat ≤ TradeSides.worth m.long.units.toNat m.long.contracts.toNat b.long.toNat)
    -- the sums of the market and of both portfolios contain these two positions, and all money is in one vault
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat) (legs : 2 ≤ m.openLegs.toNat)
    (partsA : Contains p a) (partsB : Contains q b)
    (money : m.pool.insurance.toNat + m.pool.cash.toNat + p.free.toNat + p.locked.toNat + q.free.toNat +
      q.locked.toNat < 2 ^ 64)
    -- both can pay their losses (2b)
    (canA : lossOf m.short.k m.pool (asTrader a) ≤ p.free.toNat + a.lock.toNat)
    (canB : lossOf m.long.k m.pool (asTrader b) ≤ q.free.toNat + b.lock.toNat)
    -- the one who pays a price difference
    (payA : let d := priceDiff t o.qty (pick o.price o.price t.mark)
      0 < d → youngA = true ∧
        Affords t (decide (Proofs.TradeFill.Far t (pick o.price o.price t.mark))) m.short m.pool p a d.toNat)
    (payB : let d := priceDiff t o.qty (pick o.price o.price t.mark)
      0 < -d → youngB = true ∧
        Affords t (decide (Proofs.TradeFill.Far t (pick o.price o.price t.mark))) m.long m.pool q b (-d).toNat) :
    ∃ r, (single t youngA youngB otherA otherB o slot m a b p q).eval = .ok r := by
  have lA := partsA.parts.1
  have lB := partsB.parts.1
  dsimp only at payA payB
  -- whoever gets the price difference gets no more than the other one has after his loss
  have most : let d := priceDiff t o.qty (pick o.price o.price t.mark)
      lossOf m.short.k m.pool (asTrader a) + d.toNat ≤ p.free.toNat + a.lock.toNat ∧
      lossOf m.long.k m.pool (asTrader b) + (-d).toNat ≤ q.free.toNat + b.lock.toNat := by
    dsimp only
    constructor
    · by_cases h : 0 < priceDiff t o.qty (pick o.price o.price t.mark)
      · have := (payA h).2.mm
        omega
      · omega
    · by_cases h : 0 < -priceDiff t o.qty (pick o.price o.price t.mark)
      · have := (payB h).2.mm
        omega
      · omega
  dsimp only at most
  obtain ⟨m', a', ta, b', tb, whole, redA, redB, room⟩ := fill_reduces (slot :=
      slot) limits some high sides units holdA holdB
    owed legs (by omega)
  have dA := redA.debt
  have dB := redB.debt
  have fA := redA.freed
  have fB := redB.freed
  have gA := redA.money.1
  have gB := redB.money.1
  -- the credit can be computed: the pool's money stays countable
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, book, -⟩ := (Proofs.TradeFill.fill_ok whole).parts
  have lockA := partsA.parts.1
  have lockB := partsB.parts.1
  have most' : ta.debt.toNat ≤ p.free.toNat ∧ tb.debt.toNat ≤ q.free.toNat := by omega
  have counted := CreditSafe.credit_after book (by dsimp only; omega)
  obtain ⟨ca, hca, -⟩ := counted a'.unpaid
  obtain ⟨cb, hcb, -⟩ := counted b'.unpaid
  obtain ⟨p1, p2, j1, j2, j3⟩ := purse_works (credit := Impl.Settle.plus otherA ca) partsA redA canA (by omega) payA
  obtain ⟨q1, q2, j4, j5, j6⟩ := purse_works (credit := Impl.Settle.plus otherB cb) partsB redB canB (by omega) payB
  simp only [single, Scalar.eval_ok_bind]
  exact ⟨_, _, whole, p1, j1, q1, j4, p2, j2, q2, j5, ca, hca, cb, hcb, (), j3, (), j6, rfl⟩

end Percolator.Core.Proofs.TradeReduces
