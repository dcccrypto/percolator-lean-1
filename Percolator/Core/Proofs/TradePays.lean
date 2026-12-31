import Percolator.Core.Proofs.PaysRows
import Percolator.Core.Proofs.UntouchedStep
import Percolator.Core.Proofs.TradeCounts
import Percolator.Core.Proofs.TradeEffects

/-!
# `PaysOnlyItsOwn` for the trades, from `TradeDone.Done`

A market's money falls in a trade only if one of the two traders had a position in it before.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.Never Percolator.Core.Audit.Headline
open Percolator.Core.Impl.TradeFill

/-- A trader with no position and no money in the market gains and loses nothing by its price. -/
private theorem nothing (k : UInt64) (p : Impl.Settle.Pool) :
    Proofs.TradeCredit.gainOf k p (Proofs.TradeReduces.asTrader ⟨0, 0, 0, 0, 0, 0, 0⟩) = 0 ∧
    Proofs.TradeWorks.lossOf k p (Proofs.TradeReduces.asTrader ⟨0, 0, 0, 0, 0, 0, 0⟩) = 0 := by
  have units : ((0 : UInt64) + 0).toNat = 0 := rfl
  have unpaid : (0 : UInt64).toNat = 0 := rfl
  unfold Proofs.TradeCredit.gainOf Proofs.TradeWorks.lossOf Proofs.Settle.booked Proofs.Settle.accrued
  simp only [Proofs.TradeReduces.asTrader, units, unpaid, Int.natCast_zero, Int.zero_mul, Int.zero_ediv]
  have := p.owed.toNat_lt
  omega

/-- A fill between two traders with nothing in the market takes no money out of it. -/
private theorem fill_adds {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally} (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb)))
    (za : a = ⟨0, 0, 0, 0, 0, 0, 0⟩) (zb : b = ⟨0, 0, 0, 0, 0, 0, 0⟩) :
    m.pool.cash.toNat + m.pool.crossMarginBuffer.toNat + m.fees.toNat ≤
      m'.pool.cash.toNat + m'.pool.crossMarginBuffer.toNat + m'.fees.toNat := by
  obtain ⟨p1, x, debt, -, ka, kb⟩ := Proofs.TradeEffects.fill_money h
  obtain ⟨p2, x2, debt2, -, da, db, -⟩ := Proofs.TradeEffects.fill_settled h
  obtain ⟨s, -, costA, costB, fees⟩ := Proofs.TradeEffects.fill_cost h
  have money := Proofs.TradeEffects.fill_conserves h
  unfold Proofs.TradeEffects.Conserved at money
  unfold Proofs.TradeEffects.Kept at ka kb
  subst za zb
  rw [(nothing _ _).2] at da db
  rw [(nothing _ _).1, (nothing _ _).2] at ka kb
  have zero : (0 : UInt64).toNat = 0 := rfl
  dsimp only at ka kb da db money
  omega

/-- **2b for a trade.** -/
theorem paysOnlyItsOwn {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {dex k : Pubkey}
    (is : MarketOf d.before d.pid dex k)
    (falls : owedBy d.after d.pid dex k < owedBy d.before d.pid dex k) :
    ∃ p ∈ [d.a, d.b], PortfolioOf d.before d.pid dex p ∧ k ∈ marketKeys d.before p := by
  have notPortfolio : ∀ p, PortfolioOf d.before d.pid d.dex p → k ≠ p := fun p was e => by
    have long := was.2.1
    rw [← e, is.2.1] at long
    exact absurd long (by decide)
  have traded : k ∈ d.fills.map (·.market) := Classical.byContradiction fun no => by
    have same := kept done (.inl is.1) (notPortfolio _ done.records.1) (notPortfolio _ done.records.2) no
    exact absurd falls (Nat.not_lt_of_le (Nat.le_of_eq
      (Pays.owed_same (c := d.before) (by rw [same]) (by rw [same])).symm))
  obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
  have was := (done.markets f mem).1
  have dexIs : dex = d.dex := is.2.2.2.symm.trans was.2.2.2
  rw [dexIs]
  rw [dexIs] at is falls
  have held : ∀ p, legsIn d.before p f.market ≠ [] → f.market ∈ marketKeys d.before p := fun p some => by
    obtain ⟨l, inside⟩ := List.exists_mem_of_ne_nil _ some
    obtain ⟨mine, at_⟩ := List.mem_filter.mp inside
    exact List.mem_map.mpr ⟨l, mine, of_decide_eq_true at_⟩
  by_cases ha : legsIn d.before d.a f.market = []
  rotate_left
  · exact ⟨d.a, List.mem_cons_self, done.records.1, held _ ha⟩
  by_cases hb : legsIn d.before d.b f.market = []
  rotate_left
  · exact ⟨d.b, List.mem_cons_of_mem _ List.mem_cons_self, done.records.2, held _ hb⟩
  exfalso
  have none : ∀ p, p = d.a ∨ p = d.b → read d.before p f.market = ⟨0, 0, 0, 0, 0, 0, 0⟩ := fun p one => by
    have empty : legsIn d.before p f.market = [] := by
      rcases one with rfl | rfl
      · exact ha
      · exact hb
    unfold read
    rw [empty]
  have sides := (done.markets f mem).2
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have more := fill_adds fd.run (none f.buyer (by rcases sides with h | h <;> simp [h.1]))
    (none f.seller (by rcases sides with h | h <;> simp [h.2]))
  obtain ⟨account, -⟩ := market_after done mem
  have now : marketAt d.after f.market = marketWith (marketAt d.before f.market) m' := fd.market
  refine absurd falls (Nat.not_lt_of_le (Pays.owed_le is (account.1.trans is.1) (account.2.2.1.trans is.2.1)
    (account.2.2.2.trans is.2.2.1) (by rw [now]; rfl) ?_))
  unfold Pays.pots
  rw [now]
  change _ ≤ m'.pool.cash.toNat + m'.pool.crossMarginBuffer.toNat + m'.fees.toNat +
    (marketAt d.before f.market).bankruptcyBuffer.toNat
  exact Nat.add_le_add_right more _

/-- **2a for a trade:** whoever is neither of the two traders is left as before. -/
theorem untouched {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {dex p : Pubkey}
    (is : PortfolioOf d.before d.pid dex p) (a : p ≠ d.a) (b : p ≠ d.b) : Untouch.Left d.before d.after p := by
  have out : p ∉ d.fills.map (·.market) := fun traded => by
    obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    have long := (done.markets f mem).1.2.1
    rw [is.2.1] at long
    exact absurd long (by decide)
  exact Untouch.same_data (by rw [kept done (.inl is.1) a b out])

end Percolator.Core.Proofs.TradeDone
