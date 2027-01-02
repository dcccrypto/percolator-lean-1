import Percolator.Core.Proofs.LentPortfolio
import Percolator.Core.Proofs.LentArith
import Percolator.Core.Proofs.TradeCounts
import Percolator.Core.Proofs.TradeKeeps
import Percolator.Core.Proofs.TradeSentences

/-!
# The trades keep the books, from `TradeDone.Done`

A fill books for each trader at most what had accrued, and the market's room changes by exactly what is booked. Both
traders are settled everywhere afterwards.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.Headline
open Percolator.Core.Impl (Settle.Side Settle.Pool TradeStep.Terms)
open Percolator.Core.Impl.TradeFill Percolator.Core.Impl.Settle
open Percolator.Core.Proofs.Lent
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TradeCredit (gainOf book_trader)
open Percolator.Core.Proofs.TradeWorks (lossOf)
open Percolator.Core.Proofs.TradeEffects (Conserved indexOf)

private theorem book_pots {k : UInt64} {p p' : Pool} {x x' : Impl.Settle.Trader} {debt : UInt64}
    (h : (Impl.TradeBook.book k p x).eval = .ok (p', x', debt)) :
    p'.crossMarginBuffer.toNat + p'.lent.toNat = p.crossMarginBuffer.toNat + p.lent.toNat := by
  simp only [Impl.TradeBook.book, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, -, -, -, -, -, h4, rfl, rfl⟩ := Proofs.Settle.settle_split h1
  obtain ⟨c1, -⟩ := Proofs.Portfolio.collect_flows h4
  obtain ⟨c2, -⟩ := Proofs.Portfolio.collect_flows h2
  have q1 := c1.crossMarginBuffer
  have q2 := c1.lent
  have q3 := c2.crossMarginBuffer
  have q4 := c2.lent
  dsimp only at q1 q2 q3 q4 ⊢
  omega

private theorem pay_pots {inPart : Bool} {t : Impl.Settle.Terms} {p p' : Pool} {x x' : Impl.Settle.Trader}
    (h : (payGains inPart t p x).eval = .ok (p', x')) :
    p'.crossMarginBuffer.toNat + p'.lent.toNat = p.crossMarginBuffer.toNat + p.lent.toNat := by
  have e := Proofs.Portfolio.payGains_exact h
  dsimp only at e
  obtain ⟨-, -, -, flows, -⟩ := e
  have ins := flows.crossMarginBuffer
  have front := flows.lent
  omega

/-- Lent cross-margin buffer only moves between the two pots that it names. -/
private theorem pots_kept {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally} (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    m'.pool.crossMarginBuffer.toNat + m'.pool.lent.toNat = m.pool.crossMarginBuffer.toNat + m.pool.lent.toNat := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, -, -, -, -, -, -, h10, -⟩ :=
    (Proofs.TradeFill.fill_ok h).parts
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  obtain ⟨p1, p2, p3, a1, b1, h1, h2, h3, h4⟩ := Proofs.TradeBook.bookBoth_ok h10
  rw [pay_pots h4, pay_pots h3, book_pots h2, book_pots h1]

/-- What a fill's two bookings book is at most what had accrued, and the market's room changes by exactly that. -/
theorem fill_room {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally} (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    ∃ p1 : Pool,
      ((m'.pool.cash.toNat : Int) - m'.pool.lent.toNat - m'.pool.owed.toNat) =
        (m.pool.cash.toNat : Int) - m.pool.lent.toNat - m.pool.owed.toNat -
          Proofs.Settle.booked (indexOf m a) m.pool (asTrader a) -
          Proofs.Settle.booked (indexOf m b) p1 (asTrader b) := by
  obtain ⟨p1, x, debt, -, ka, kb⟩ := Proofs.TradeEffects.fill_money h
  obtain ⟨p1', x', debt', h1, -, gains⟩ := Proofs.TradeEffects.fill_gains h
  obtain ⟨s, -, costA, costB, fees⟩ := Proofs.TradeEffects.fill_cost h
  have money := Proofs.TradeEffects.fill_conserves h
  have pots := pots_kept h
  refine ⟨p1, ?_⟩
  unfold Conserved at money
  unfold Proofs.TradeEffects.Kept at ka kb
  unfold gainOf lossOf at ka kb
  have ua : (asTrader a).unpaid = a.unpaid := rfl
  have ub : (asTrader b).unpaid = b.unpaid := rfl
  rw [ua] at ka
  rw [ub] at kb
  have owed := gains
  omega

/-- A booking of a loss that fits takes at most what had accrued. -/
private theorem booked_accrued {k : UInt64} {pool : Pool} {x : Impl.Settle.Trader} {d : Int}
    (accrued : Proofs.Settle.accrued k x * ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) ≤ d)
    (fits : -(2 ^ 64 - 1 : Int) ≤ Proofs.Settle.accrued k x) :
    ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) * Proofs.Settle.booked k pool x ≤ d := by
  have le : Proofs.Settle.booked k pool x ≤ Proofs.Settle.accrued k x :=
    Int.max_le.mpr ⟨fits, Int.min_le_left _ _⟩
  rw [Int.mul_comm]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right le (Int.natCast_nonneg _)) accrued

/-- A trader with no units has nothing to book. -/
private theorem booked_nothing (k : UInt64) (pool : Pool) (x : Impl.Settle.Trader) (none : x.units = 0) :
    Proofs.Settle.booked k pool x = 0 := by
  have zero : Proofs.Settle.accrued k x = 0 := by
    unfold Proofs.Settle.accrued
    rw [none]
    simp
  unfold Proofs.Settle.booked
  rw [zero]
  have := pool.owed.toNat_lt
  have := x.unpaid.toNat_lt
  omega

/-- What one position has not booked is at least what a booking of it takes. -/
theorem read_due {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (fits : LossesFit c pid dex k) (m : Book) (kl : m.long.k = (marketAt c k).kLong)
    (ks : m.short.k = (marketAt c k).kShort) (pool : Pool) :
    ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) *
      Proofs.Settle.booked (indexOf m (read c p k)) pool (asTrader (read c p k)) ≤ due c p k := by
  unfold read
  split
  rotate_left
  · rename_i empty
    rw [booked_nothing _ _ _ (by rfl), Int.mul_zero]
    have nothing : due c p k = 0 := due_none fun l inside at_ => by
      have there : l ∈ legsIn c p k := List.mem_filter.mpr ⟨inside, decide_eq_true at_⟩
      rw [empty] at there
      exact List.not_mem_nil there
    omega
  rename_i l _ legs
  have there : l ∈ legsIn c p k := legs ▸ List.mem_cons_self
  obtain ⟨inside, at_⟩ := List.mem_filter.mp there
  have at_ : l.market = k := of_decide_eq_true at_
  have clause := (sane.2.1 p is).2.2.2 l inside
  have sides := clause.2.2.2.1
  have flat := clause.2.2.2.2.1
  have long_ : SIDE_FLAT ≠ SIDE_LONG := by decide
  have short_ : SIDE_FLAT ≠ SIDE_SHORT := by decide
  have two : SIDE_SHORT ≠ SIDE_LONG := by decide
  rw [due_one sane is inside at_]
  by_cases isFlat : l.side = SIDE_FLAT
  · rw [ite_eq_left isFlat, booked_nothing]
    · omega
    unfold asTrader positionOf
    dsimp only
    rw [isFlat, ite_eq_right long_, ite_eq_right short_]
    rfl
  rw [ite_eq_right isFlat]
  have raw : l.rawBasis ≠ 0 := fun none => isFlat (flat.mpr none)
  have fit := fits p is l (List.mem_filter.mpr ⟨inside, decide_eq_true isFlat⟩) at_
  have scale : ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) = (POS_SCALE.toNat : Int) * K_SCALE.toNat :=
    Int.natCast_mul _ _
  have positive : (0 : Int) < (POS_SCALE.toNat : Int) * K_SCALE.toNat := by decide
  have shape : (asTrader (positionOf l)).units = l.rawBasis ∧ (asTrader (positionOf l)).entryK = l.entryK ∧
      indexOf m (positionOf l) = index (marketAt c k) l.side := by
    unfold asTrader positionOf indexOf index pick
    dsimp only
    rcases sides with h | h | h
    · exact absurd h isFlat
    · have other : SIDE_LONG ≠ SIDE_SHORT := two.symm
      simp [h, other, raw, kl]
    · simp [h, two, ks]
  have value : Proofs.Settle.accrued (indexOf m (positionOf l)) (asTrader (positionOf l)) =
      open_ (marketAt c k) l / ((POS_SCALE.toNat : Int) * K_SCALE.toNat) := by
    unfold Proofs.Settle.accrued open_
    rw [shape.1, shape.2.1, shape.2.2]
  refine booked_accrued ?_ ?_
  · rw [value, scale]
    exact booking_rounds _ _ positive
  · rw [value]
    exact fit

/-- **A trade keeps the books.** -/
theorem keepsBooks {X : Nat} {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {dex k : Pubkey} (fits : LossesFit d.before d.pid dex k)
    (owes : Books X d.before d.pid dex k) : Books X d.after d.pid dex k := by
  refine owes.of_same (Nat.le_refl X) ?_
  intro is
  have was := was_market done is
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  obtain ⟨_, _, _, _, _, -, -, -, written⟩ := done.calculation
  have notPortfolio : ∀ p, PortfolioOf d.before d.pid d.dex p → k ≠ p := fun p before e =>
    apart (before.2.1.symm.trans (e ▸ was.2.1))
  have others : (∀ s, index (marketAt d.after k) s = index (marketAt d.before k) s) → ∀ q,
      dex ≠ d.dex ∨ (q ≠ d.a ∧ q ≠ d.b) →
      (PortfolioOf d.before d.pid dex q ↔ PortfolioOf d.after d.pid dex q) ∧
      (PortfolioOf d.before d.pid dex q → due d.after q k = due d.before q k) := by
    intro same q which
    have notOne : ∀ p, p = d.a ∨ p = d.b → dex ≠ d.dex →
        ¬ PortfolioOf d.before d.pid dex p ∧ ¬ PortfolioOf d.after d.pid dex p := by
      intro p one ne
      obtain ⟨before, after, -⟩ := trader done one
      exact ⟨fun h => ne (OtherDexes.one_dex (.inr h) (.inr before)), fun h => ne (OtherDexes.one_dex (.inr h) (.inr after))⟩
    by_cases mine : q = d.a ∨ q = d.b
    · have ne : dex ≠ d.dex := which.resolve_right fun h => mine.elim h.1 h.2
      obtain ⟨before, after⟩ := notOne q mine ne
      exact ⟨⟨fun h => absurd h before, fun h => absurd h after⟩, fun h => absurd h before⟩
    by_cases traded : q ∈ d.fills.map (·.market)
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      have market := (done.markets f mem).1
      have size := (market_after done mem).1.2.2.1.trans market.2.1
      have before : ¬ PortfolioOf d.before d.pid dex f.market := fun h => apart (h.2.1.symm.trans market.2.1)
      exact ⟨⟨fun h => absurd h before, fun h => absurd (h.2.1.symm.trans size) apart⟩, fun h => absurd h before⟩
    by_cases theirs : q ∈ matcher
    · obtain ⟨before, after⟩ := written.stranger q theirs
      exact ⟨⟨fun h => absurd h.1 before, fun h => absurd h (not_record_of_answer after _ _).2⟩,
        fun h => absurd h.1 before⟩
    have eq : d.after.acctOrEmpty q = d.before.acctOrEmpty q := by
      refine written.only q fun has => ?_
      simp only [List.cons_append, List.mem_cons, List.mem_append] at has
      rcases has with h | h | h | h
      · exact mine (.inl h)
      · exact mine (.inr h)
      · exact theirs h
      · exact traded h
    have iff : PortfolioOf d.before d.pid dex q ↔ PortfolioOf d.after d.pid dex q := by
      unfold PortfolioOf portfolioAt
      rw [eq]
    refine ⟨iff, fun _ => due_of ?_ same⟩
    unfold positions
    rw [eq]
  have untraded : k ∉ d.fills.map (·.market) → marketAt d.after k = marketAt d.before k := fun no => by
    have eq := kept done (.inl was.1) (notPortfolio _ done.records.1) (notPortfolio _ done.records.2) no
    unfold marketAt
    rw [eq]
  by_cases here : dex = d.dex
  rotate_left
  · have no : k ∉ d.fills.map (·.market) := fun traded => by
      obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      exact here (OtherDexes.one_dex (.inl was) (.inl (done.markets f mem).1))
    have market := untraded no
    refine ⟨was, by rw [market], by rw [market], by rw [market],
      fun _ => by rw [market]; exact Nat.le_refl _, fun live => (owes.live was live).booked [] List.nodup_nil
      (fun _ m => absurd m List.not_mem_nil)
      (fun _ m => absurd m List.not_mem_nil) (fun _ m => absurd m List.not_mem_nil) ?_
      fun q _ => others (fun s => by rw [market]) q (.inl here)⟩
    rw [market]
    exact Int.le_of_eq (by simp [dues])
  subst here
  have traders : ∀ p ∈ [d.a, d.b], PortfolioOf d.before d.pid d.dex p ∧ PortfolioOf d.after d.pid d.dex p ∧
      due d.after p k = 0 := by
    intro p member
    have one : p = d.a ∨ p = d.b :=
      (List.mem_cons.mp member).imp id List.mem_singleton.mp
    obtain ⟨before, after, -⟩ := trader done one
    refine ⟨before, after, ?_⟩
    have settled := settled_after done sane p member
    refine sum_zero _ _ fun l inside => ?_
    have two : l ∈ sided d.after p ∧ decide (l.market = k) = true := List.mem_filter.mp inside
    have three : l ∈ positions d.after p ∧ decide (l.side ≠ SIDE_FLAT) = true := List.mem_filter.mp two.1
    have now := (settled l three.1 (of_decide_eq_true three.2)).1
    rw [of_decide_eq_true two.2] at now
    unfold open_
    rw [now, Int.sub_self, Int.mul_zero]
  have pair : [d.a, d.b].Nodup := by simp [done.two]
  have both : dues d.before [d.a, d.b] k = due d.before d.a k + due d.before d.b k := by simp [dues]
  have outside : ∀ q, q ∉ [d.a, d.b] → q ≠ d.a ∧ q ≠ d.b := fun q out => by simpa using out
  suffices index_ : (∀ s, index (marketAt d.after k) s = index (marketAt d.before k) s) ∧
      ((marketAt d.after k).status = (marketAt d.before k).status ∧
        (marketAt d.after k).resolvedNum = (marketAt d.before k).resolvedNum ∧
        (marketAt d.after k).resolvedDen = (marketAt d.before k).resolvedDen ∧
        ((marketAt d.before k).status = STATUS_RESOLVED →
          (marketAt d.after k).totalPosPnl.toNat ≤ (marketAt d.before k).totalPosPnl.toNat)) ∧
      room (marketAt d.before k) - dues d.before [d.a, d.b] k ≤ room (marketAt d.after k) by
    exact ⟨was, index_.2.1.1, index_.2.1.2.1, index_.2.1.2.2.1, index_.2.1.2.2.2, fun live => (owes.live was live).booked [d.a, d.b] pair
      (fun p m => (traders p m).1) (fun p m => (traders p m).2.1)
      (fun p m => (traders p m).2.2) (by have := index_.2.2; omega)
      fun q out => others index_.1 q (.inr (outside q out))⟩
  by_cases traded : k ∈ d.fills.map (·.market)
  rotate_left
  · have market := untraded traded
    have nothing : ∀ p ∈ [d.a, d.b], due d.before p k = 0 := by
      intro p member
      have one : p = d.a ∨ p = d.b :=
        (List.mem_cons.mp member).imp id List.mem_singleton.mp
      have legs : (positions d.after p).filter (·.market = k) = (positions d.before p).filter (·.market = k) :=
        (trader done one).2.2 k traded
      have swap : ∀ L : List Rec.Leg, (L.filter (·.side ≠ SIDE_FLAT)).filter (·.market = k) =
          (L.filter (·.market = k)).filter (·.side ≠ SIDE_FLAT) := fun L => by
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun _ _ => Bool.and_comm _ _
      have same : due d.after p k = due d.before p k := by
        unfold due held sided
        rw [swap, swap, legs, market]
      rw [← same]
      exact (traders p member).2.2
    refine ⟨fun s => by rw [market], by rw [market]; exact ⟨rfl, rfl, rfl, fun _ => Nat.le_refl _⟩, ?_⟩
    rw [both, nothing _ List.mem_cons_self, nothing _ (List.mem_cons_of_mem _ List.mem_cons_self), market]
    omega
  obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have market : marketAt d.after f.market = marketWith (marketAt d.before f.market) m' := fd.market
  refine ⟨fun s => by rw [market]; rfl, ?_, ?_⟩
  · have open_' : (marketAt d.before f.market).status ≠ STATUS_RESOLVED := by
      rcases (done.header f mem).market.2 with e | e <;> (rw [show (marketAt d.before f.market).status = _ from e]; decide)
    exact ⟨by rw [market]; rfl, by rw [market]; rfl, by rw [market]; rfl, fun e => absurd e open_'⟩
  have buyer : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller ∧
      dues d.before [d.a, d.b] f.market = due d.before f.buyer f.market + due d.before f.seller f.market := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact ⟨done.records.1, done.records.2, both⟩
    · rw [h1, h2]
      exact ⟨done.records.2, done.records.1, by rw [both, Int.add_comm]⟩
  obtain ⟨p1, change⟩ := fill_room fd.run
  change ((m'.pool.cash.toNat : Int) - m'.pool.lent.toNat - m'.pool.owed.toNat) =
    ((bookOf (marketAt d.before f.market)).pool.cash.toNat : Int) -
      (bookOf (marketAt d.before f.market)).pool.lent.toNat -
      (bookOf (marketAt d.before f.market)).pool.owed.toNat -
      Proofs.Settle.booked (indexOf (bookOf (marketAt d.before f.market)) (read d.before f.buyer f.market))
        (bookOf (marketAt d.before f.market)).pool (asTrader (read d.before f.buyer f.market)) -
      Proofs.Settle.booked (indexOf (bookOf (marketAt d.before f.market)) (read d.before f.seller f.market)) p1
        (asTrader (read d.before f.seller f.market)) at change
  have first := read_due sane buyer.1 fits (bookOf (marketAt d.before f.market)) rfl rfl
    (bookOf (marketAt d.before f.market)).pool
  have second := read_due sane buyer.2.1 fits (bookOf (marketAt d.before f.market)) rfl rfl p1
  have after : room (marketAt d.after f.market) = ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) *
      ((m'.pool.cash.toNat : Int) - m'.pool.lent.toNat - m'.pool.owed.toNat) -
      (((marketAt d.before f.market).remLong.toNat : Int) + (marketAt d.before f.market).remShort.toNat) := by
    rw [market]
    rfl
  have before : room (marketAt d.before f.market) = ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) *
      (((bookOf (marketAt d.before f.market)).pool.cash.toNat : Int) -
        (bookOf (marketAt d.before f.market)).pool.lent.toNat -
        (bookOf (marketAt d.before f.market)).pool.owed.toNat) -
      (((marketAt d.before f.market).remLong.toNat : Int) + (marketAt d.before f.market).remShort.toNat) := rfl
  have spread : ∀ S x y z : Int, S * (x - y - z) = S * x - S * y - S * z := fun S x y z => by
    rw [Int.mul_sub, Int.mul_sub]
  rw [after, before, buyer.2.2, change, spread _ _ (Proofs.Settle.booked _ _ _)]
  omega

end Percolator.Core.Proofs.TradeDone
