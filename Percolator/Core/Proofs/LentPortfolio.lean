import Percolator.Core.Audit.BooksClose
import Percolator.Core.Proofs.HeldMembers
import Percolator.Core.Proofs.LentRows
import Percolator.Core.Proofs.PortfolioSteps
import Percolator.Core.Proofs.PortfolioThen
import Percolator.Core.Proofs.PortfolioTotals
import Percolator.Core.Proofs.PortfolioMoney

/-!
# A refresh and a close (Op 12) keep the balance of `LentCrossMarginBufferComesBack`, up to the unpaid debt

Each market of the portfolio gets at least what the position booked, but for the part of a loss that nobody pays,
neither the trader nor the bankruptcy buffer (`Books.debt`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.PortfolioText Percolator.Core.Audit.Books

/-- What the position in market `k` has not booked, if the portfolio has one there. -/
theorem due_one {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (inside : l ∈ positions c p) (there : l.market = k) :
    due c p k = if l.side = SIDE_FLAT then 0 else open_ (marketAt c k) l := by
  have clause := (sane.2.1 p is).2.2
  have both : ∀ x ∈ held c p k, x ∈ positions c p ∧ x.side ≠ SIDE_FLAT ∧ x.market = k := by
    intro x member
    have two : x ∈ sided c p ∧ decide (x.market = k) = true := List.mem_filter.mp member
    have three : x ∈ positions c p ∧ decide (x.side ≠ SIDE_FLAT) = true := List.mem_filter.mp two.1
    exact ⟨three.1, of_decide_eq_true three.2, of_decide_eq_true two.2⟩
  have all : ∀ x ∈ held c p k, x = l := by
    intro x member
    obtain ⟨x_in, -, at_⟩ := both x member
    refine same_id (fun y : Rec.Leg => y.marketId) clause.1 x x_in l inside ?_
    change x.marketId = l.marketId
    rw [(clause.2 x x_in).2.1, (clause.2 l inside).2.1, there, at_]
  by_cases flat : l.side = SIDE_FLAT
  · rw [ite_eq_left flat]
    have none : held c p k = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun x member => ?_
      have open' := (both x member).2.1
      rw [all x member] at open'
      exact open' flat
    unfold due
    rw [none]
    rfl
  · rw [ite_eq_right flat]
    have base : (positions c p).Nodup := nodup_of_map (fun y : Rec.Leg => y.marketId) clause.1
    have once : (held c p k).Nodup := by
      unfold held sided
      exact (base.filter _).filter _
    have mine : l ∈ held c p k := by
      unfold held sided
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inside, decide_eq_true flat⟩, decide_eq_true there⟩
    have one : held c p k = [l] := only_one once all mine
    unfold due
    rw [one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]

/-- The money of one market, from `MarketMoney`. -/
private theorem room_grows (pool lent owed pool' lent' owed' paidIn paid posPnl gain loss missing fromBankruptcyBuffer
    left : Nat) (result : Int) (due : Rat) (cash : pool' = pool + (paidIn - min paidIn lent) - paid)
    (front : lent' + min paidIn lent = lent + (paid - (pool + (paidIn - min paidIn lent))))
    (books : owed' + posPnl = owed + (gain - paid)) (some : paid ≤ gain)
    (split : (gain : Int) - loss = posPnl + result)
    (came : paidIn = loss - missing + fromBankruptcyBuffer) (within : missing ≤ loss)
    (covered : missing ≤ fromBankruptcyBuffer + left) (rounded : (result : Rat) ≤ due) :
    (((pool : Int) - lent - owed : Int) : Rat) - due ≤ (((pool' : Int) - lent' - owed' : Int) : Rat) + left := by
  have change : (pool : Int) - lent - owed - result ≤ (pool' : Int) - lent' - owed' + left := by omega
  have cast := Rat.intCast_le_intCast.mpr change
  rw [Rat.intCast_sub ((pool : Int) - lent - owed) result, Rat.intCast_add _ (left : Int), Rat.intCast_natCast] at cast
  grind

/-- The call computes what is missing as the page `BooksClose` does. -/
private theorem missing_same {op : UInt8} (r : PortfolioText.Call op) (l : Rec.Leg) :
    missing r.c r.portfolio.key l = r.missing l := by
  have short : Headline.shortBy r.c = r.debt := rfl
  have free_ : freed r.c = fun l => r.left l - r.kept l + r.paid l := rfl
  have money : (portfolioAt r.c r.portfolio.key).capital.toNat = r.h.capital.toNat := rfl
  unfold Books.missing Call.missing Call.free
  rw [short, free_, money]
  rfl

/-- **A refresh or Op 12**: what the portfolio leaves unpaid in market `k` comes on top. -/
theorem portfolio_owes {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (dex k : Pubkey) {w : Rat} (sane : Sane r.c r.pid dex)
    (fits : LossesFit r.c r.pid dex k) (owes : Owes r.c r.pid dex k w) :
    Owes r.after r.pid dex k (w + debt r.c r.portfolio.key k) := by
  have grown : w ≤ w + debt r.c r.portfolio.key k := by
    have : (0 : Rat) ≤ (debt r.c r.portfolio.key k : Nat) := Rat.natCast_nonneg
    grind
  have only := PortfolioRan.onlyTheseAccounts r which h.1
  have rest : ∀ a ∉ r.portfolio.key :: r.markets.map (·.key), r.after.acctOrEmpty a = r.c.acctOrEmpty a :=
    fun a out => r.after_of_onlyChanges h.1 only.1 out
  have records := Never.portfolio_records r which h
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  by_cases here : dex = r.dex.key
  rotate_left
  · have other : ∀ a ∈ r.portfolio.key :: r.markets.map (·.key),
        ¬ MarketOf r.after r.pid dex a ∧ ¬ PortfolioOf r.after r.pid dex a ∧ ¬ PortfolioOf r.c r.pid dex a := by
      intro a mine
      obtain ⟨before, after⟩ := records a mine
      exact ⟨fun is => here (OtherDexes.one_dex (.inl is) after), fun is => here (OtherDexes.one_dex (.inr is) after),
        fun is => here (OtherDexes.one_dex (.inr is) before)⟩
    refine of_accounts (owes.more grown) _ rest ?_ fun _ a mine => ?_
    · by_cases mine : k ∈ r.portfolio.key :: r.markets.map (·.key)
      · exact fun is => absurd is (other k mine).1
      exact .out (rest k mine)
    exact ⟨fun is => absurd is (other a mine).2.2, fun is => absurd is (other a mine).2.1⟩
  subst here
  have whole := PortfolioRan.wholePortfolio r which h
  have isP : PortfolioOf r.c r.pid r.dex.key r.portfolio.key := whole.2.1
  have isP' : PortfolioOf r.after r.pid r.dex.key r.portfolio.key := by
    rcases (records _ List.mem_cons_self).2 with market | pfl
    · have size : (r.after.acctOrEmpty r.portfolio.key).data.size = Rec.Portfolio.accountSize.toNat :=
        only.2.1.2.2.trans isP.2.1
      exact absurd (size.symm.trans market.2.1) apart
    · exact pfl
  have keys : ∀ a, a ∈ r.markets.map (·.key) ↔ ∃ l ∈ r.mine, l.market = a := fun a => by
    rw [whole.2.2.1.mem_iff, List.mem_map]
  have gone : due r.after r.portfolio.key k = 0 := by
    have settled := (PortfolioThen.upToDateAfterwards r which h).1
    have terms : ∀ l ∈ held r.after r.portfolio.key k, open_ (marketAt r.after k) l = 0 := by
      intro l member
      obtain ⟨side, at_⟩ := List.mem_filter.mp member
      obtain ⟨inside, open'⟩ := List.mem_filter.mp side
      have now := (settled l inside (of_decide_eq_true open')).1
      rw [of_decide_eq_true at_] at now
      unfold open_
      rw [now, Int.sub_self]
      grind
    exact sum_zero _ _ terms
  intro is active
  have others : (∀ s, index (marketAt r.after k) s = index (marketAt r.c k) s) → ∀ a, a ≠ r.portfolio.key →
      (PortfolioOf r.c r.pid r.dex.key a ↔ PortfolioOf r.after r.pid r.dex.key a) ∧
      (PortfolioOf r.c r.pid r.dex.key a → due r.after a k = due r.c a k) := by
    intro same_ a ne
    by_cases mine : a ∈ r.markets.map (·.key)
    · have both := records a (List.mem_cons_of_mem _ mine)
      obtain ⟨l, inside, at_⟩ := (keys a).mp mine
      have market := ((sane.2.1 _ isP).2.2.2 l inside).1
      rw [at_] at market
      have after : (r.after.acctOrEmpty a).data.size ≠ Rec.Portfolio.accountSize.toNat := by
        obtain ⟨m, member, key⟩ := List.mem_map.mp mine
        subst key
        have new : m.new = r.after.acctOrEmpty m.key ∧ m.old = r.c.acctOrEmpty m.key := by
          obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
          exact ⟨rfl, rfl⟩
        have size := (only.2.2 m member).2.2
        rw [new.1, new.2] at size
        rw [size, market.2.1]
        exact apart.symm
      exact ⟨⟨fun p => absurd (p.2.1.symm.trans market.2.1) apart, fun p => absurd p.2.1 after⟩,
        fun p => absurd (p.2.1.symm.trans market.2.1) apart⟩
    have eq := rest a (by simp [ne, mine])
    have iff : PortfolioOf r.c r.pid r.dex.key a ↔ PortfolioOf r.after r.pid r.dex.key a := by
      unfold PortfolioOf portfolioAt
      rw [eq]
    refine ⟨iff, fun _ => due_of ?_ same_⟩
    unfold positions
    rw [eq]
  by_cases mine : k ∈ r.markets.map (·.key)
  rotate_left
  · have ne : k ≠ r.portfolio.key := fun e =>
      apart (isP'.2.1.symm.trans (e ▸ is.2.1))
    have eq := rest k (by simp [ne, mine])
    have market : marketAt r.after k = marketAt r.c k := by
      unfold marketAt
      rw [eq]
    have was : MarketOf r.c r.pid r.dex.key k := by
      unfold MarketOf at is ⊢
      rwa [eq, market] at is
    have nothing : due r.c r.portfolio.key k = 0 :=
      due_none fun l inside at_ => mine ((keys k).mpr ⟨l, inside, at_⟩)
    refine ((owes.more grown) was (market ▸ active)).booked [r.portfolio.key] (by simp) (by simpa using isP)
      (by simpa using isP') (by simpa using gone) ?_ fun a out => others (fun s => by rw [market]) a
      (by simpa using out)
    rw [market, show dues r.c [r.portfolio.key] k = 0 by simp [dues, nothing, Rat.add_zero]]
    grind
  obtain ⟨l, inside, rfl⟩ := (keys k).mp mine
  have clause := (sane.2.1 _ isP).2.2.2 l inside
  have was : MarketOf r.c r.pid r.dex.key l.market := clause.1
  obtain ⟨cash, ins, front, bankruptcyBuffer, -, books⟩ := PortfolioMoney.marketMoney r which h l inside
  have stays : ((r.m l).status = STATUS_RESOLVED → (marketAt r.after l.market).status = STATUS_RESOLVED) ∧
      (marketAt r.after l.market).kLong = (r.m l).kLong ∧ (marketAt r.after l.market).kShort = (r.m l).kShort := by
    by_cases goes : r.Goes l
    rotate_left
    · have broke : ¬ r.Broke l := fun broke => goes (.inl ⟨which.resolve_left fun refresh =>
        PortfolioMoney.brokeIsRefused r refresh h l inside broke, broke⟩)
      have kept := ((PortfolioThen.positionsStay r which h).1 l inside broke fun s => goes (.inr s)).1
      unfold OnlyMoneyMoved at kept
      rw [kept]
      exact ⟨id, rfl, rfl⟩
    have others_ := PortfolioMoney.othersInTheMarket r (goes.elim And.left And.left) h l inside goes
    dsimp only at others_
    obtain ⟨moved, -⟩ := others_
    unfold OnlyMoneyAndSides at moved
    refine ⟨fun ended => ?_, by rw [moved], by rw [moved]⟩
    -- a position that goes has units, and nobody has units in a resolved market
    have units_ : l.side ≠ SIDE_FLAT := by
      rcases goes with ⟨-, broke⟩ | spent
      · intro flat
        have none : r.loss l = 0 := by
          unfold Call.loss Call.result resultOf
          rw [ite_eq_left flat]
          omega
        unfold Call.Broke Call.missing Call.debt at broke
        omega
      · exact spent.2.1.1
    exact absurd ended (clause.2.2.2.2.2.2.1 units_)
  obtain ⟨status, long, short⟩ := stays
  have live : (marketAt r.c l.market).status ≠ STATUS_RESOLVED := mt status active
  have index_ : ∀ s, index (marketAt r.after l.market) s = index (marketAt r.c l.market) s := fun s => by
    unfold index
    rw [long, short]
    rfl
  have rounded : (r.result l : Rat) ≤ due r.c r.portfolio.key l.market := by
    rw [due_one sane isP inside rfl]
    unfold Call.result
    split
    · next flat =>
      unfold resultOf
      rw [ite_eq_left flat]
      exact Rat.le_refl
    rename_i open'
    exact result_due _ _ _ open' (fits _ isP l (List.mem_filter.mpr ⟨inside, decide_eq_true open'⟩) rfl)
  refine (owes was live).left [r.portfolio.key] (by simp) (by simpa using isP) (by simpa using isP')
    (by simpa using gone) ?_ fun a out => others index_ a (by simpa using out)
  rw [show dues r.c [r.portfolio.key] l.market = due r.c r.portfolio.key l.market by simp [dues, Rat.add_zero]]
  have paidAll : r.paid l ≤ r.gain l := by
    unfold Call.paid Positions.payable funds
    dsimp only
    split
    · omega
    split <;> omega
  have split_ : (r.gain l : Int) - r.loss l = l.posPnl.toNat + r.result l := by
    unfold Call.gain Call.loss
    omega
  have within : r.missing l ≤ r.loss l := by
    unfold Call.missing Call.debt
    omega
  have mine_ : r.missing l - (r.m l).bankruptcyBuffer.toNat ≤ debt r.c r.portfolio.key l.market := by
    have one := Proofs.SaneStep.le_sum (fun a => missing r.c r.portfolio.key a -
      (marketAt r.c l.market).bankruptcyBuffer.toNat) (List.mem_filter.mpr ⟨inside, decide_eq_true rfl⟩ :
        l ∈ (positions r.c r.portfolio.key).filter (·.market = l.market))
    rw [missing_same] at one
    exact one
  have covered_ : r.missing l ≤ min (r.missing l) (r.m l).bankruptcyBuffer.toNat +
      debt r.c r.portfolio.key l.market := by omega
  suffices money : room (r.m l) - due r.c r.portfolio.key l.market ≤
      room (marketAt r.after l.market) + debt r.c r.portfolio.key l.market by
    change room (r.m l) + w - _ ≤ _
    grind
  unfold room
  generalize r.m l = m at cash front books covered_ ⊢
  generalize marketAt r.after l.market = m' at cash front books ⊢
  generalize due r.c r.portfolio.key l.market = d at rounded ⊢
  generalize debt r.c r.portfolio.key l.market = u at covered_ ⊢
  generalize r.paid l = paid at cash front books paidAll
  generalize r.gain l = gain at books paidAll split_
  generalize r.loss l = loss at cash front within split_
  generalize r.missing l = missing at cash front within covered_
  generalize r.result l = result at split_ rounded
  have grown := room_grows m.realizedPool.toNat m.crossMarginLent.toNat m.totalPosPnl.toNat m'.realizedPool.toNat
    m'.crossMarginLent.toNat m'.totalPosPnl.toNat _ paid l.posPnl.toNat gain loss missing
    (min missing m.bankruptcyBuffer.toNat) u result d cash front books paidAll split_ rfl within covered_ rounded
  exact grown

end Percolator.Core.Proofs.Lent
