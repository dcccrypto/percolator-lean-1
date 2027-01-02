import Percolator.Core.Proofs.LentRows
import Percolator.Core.Proofs.LentArith
import Percolator.Core.Proofs.PortfolioSteps
import Percolator.Core.Proofs.PortfolioThen
import Percolator.Core.Proofs.PortfolioTotals
import Percolator.Core.Proofs.PortfolioMoney

/-!
# A refresh and a mode 0 liquidation keep the books

Each market of the portfolio gets at least what the position booked, less the part of a loss that nobody pays, neither
the trader nor the bankruptcy buffer: the unpaid debt.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Books Percolator.Core.Audit.PortfolioText

/-- A list without repeats whose entries are all `x` is empty or `[x]`. -/
private theorem only_one {α : Type} {x : α} : ∀ {L : List α}, L.Nodup → (∀ y ∈ L, y = x) → x ∈ L → L = [x]
  | [], _, _, inside => absurd inside List.not_mem_nil
  | [a], _, all, _ => by rw [all a List.mem_cons_self]
  | a :: b :: L, once, all, _ => by
    have first := all a List.mem_cons_self
    have second := all b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact absurd (List.mem_cons.mpr (.inl (first.trans second.symm))) (List.nodup_cons.mp once).1

private theorem nodup_of_map {α β : Type} (f : α → β) : ∀ {L : List α}, (L.map f).Nodup → L.Nodup
  | [], _ => List.nodup_nil
  | a :: L, once => by
    rw [List.map_cons, List.nodup_cons] at once
    exact List.nodup_cons.mpr ⟨fun inside => once.1 (List.mem_map_of_mem inside), nodup_of_map f once.2⟩

private theorem same_id {α β : Type} (f : α → β) : ∀ {L : List α}, (L.map f).Nodup →
    ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y
  | [], _, x, inside, _, _, _ => absurd inside List.not_mem_nil
  | a :: L, once, x, hx, y, hy, eq => by
    rw [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (eq ▸ List.mem_map_of_mem hy') once.1
    · exact absurd (eq ▸ List.mem_map_of_mem hx') once.1
    · exact same_id f once.2 x hx' y hy' eq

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
    rw [one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]

theorem due_none {c : Chain} {p k : Pubkey} (none : ∀ l ∈ positions c p, l.market ≠ k) : due c p k = 0 := by
  have empty : held c p k = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun x member => ?_
    obtain ⟨side, at_⟩ := List.mem_filter.mp member
    exact none x (List.mem_filter.mp side).1 (of_decide_eq_true at_)
  unfold due
  rw [empty]
  rfl

/-- The money of one market, with the part `x` of the loss that nobody pays. -/
theorem room_with_debt (pool lent owed pool' lent' owed' paidIn paid posPnl gain loss x u : Nat) (result due S : Int)
    (pos : 0 ≤ S) (cash : pool' = pool + (paidIn - min paidIn lent) - paid)
    (front : lent' + min paidIn lent = lent + (paid - (pool + (paidIn - min paidIn lent))))
    (books : owed' + posPnl = owed + (gain - paid)) (some : paid ≤ gain)
    (split : (gain : Int) - loss = posPnl + result) (short : paidIn + x = loss) (known : x ≤ u) (rounded : S * result ≤ due) :
    S * ((pool : Int) - lent - owed) - due ≤ S * ((pool' : Int) - lent' - owed') + S * u := by
  have change : (pool' : Int) - lent' - owed' + x = (pool : Int) - lent - owed - result := by omega
  have spread := Int.mul_sub S ((pool : Int) - lent - owed) result
  have joined := Int.mul_add S ((pool' : Int) - lent' - owed') x
  have more : S * (x : Int) ≤ S * (u : Int) := Int.mul_le_mul_of_nonneg_left (by omega) pos
  rw [← change] at spread
  omega

/-- **A refresh or Op 12**: `X` grows by what the portfolio leaves unpaid in market `k`. -/
theorem portfolio_books {X : Nat} {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (dex k : Pubkey) (sane : Sane r.c r.pid dex) (fits : LossesFit r.c r.pid dex k)
    (owes : Books X r.c r.pid dex k) : Books (X + debt r.c r.portfolio.key k) r.after r.pid dex k := by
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
    refine Books.more (Nat.le_add_right X _) ?_
    refine of_accounts owes _ rest ?_ fun _ a mine => ?_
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
      rw [now, Int.sub_self, Int.mul_zero]
    exact sum_zero _ _ terms
  intro is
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
    refine owes.of_same (Nat.le_add_right X (debt r.c r.portfolio.key k)) (fun _ => ⟨was, by rw [market], by rw [market], by rw [market],
      fun _ => by rw [market]; exact Nat.le_refl _,
      fun live => (owes.live was live).booked [r.portfolio.key] (by simp) (by simpa using isP)
        (by simpa using isP') (by simpa using gone) ?_ fun a out => others (fun s => by rw [market]) a
        (by simpa using out)⟩) is
    have more := S_mul_le (Nat.le_add_right X (debt r.c r.portfolio.key k))
    rw [market, show dues r.c [r.portfolio.key] k = 0 by simp [dues, nothing]]
    omega
  obtain ⟨l, inside, rfl⟩ := (keys k).mp mine
  have clause := (sane.2.1 _ isP).2.2.2 l inside
  have was : MarketOf r.c r.pid r.dex.key l.market := clause.1
  obtain ⟨cash, ins, front, bankruptcyBuffer, -, books⟩ := PortfolioMoney.marketMoney r which h l inside
  have stays : ((r.m l).status = STATUS_RESOLVED → (marketAt r.after l.market).status = STATUS_RESOLVED) ∧
      ((marketAt r.after l.market).status = STATUS_RESOLVED → (r.m l).status = STATUS_RESOLVED) ∧
      (marketAt r.after l.market).kLong = (r.m l).kLong ∧ (marketAt r.after l.market).kShort = (r.m l).kShort ∧
      (marketAt r.after l.market).remLong = (r.m l).remLong ∧
      (marketAt r.after l.market).remShort = (r.m l).remShort ∧
      (marketAt r.after l.market).resolvedNum = (r.m l).resolvedNum ∧
      (marketAt r.after l.market).resolvedDen = (r.m l).resolvedDen := by
    by_cases goes : r.Goes l
    rotate_left
    · have broke : ¬ r.Broke l := fun broke => goes (.inl ⟨which.resolve_left fun refresh =>
        PortfolioMoney.brokeIsRefused r refresh h l inside broke, broke⟩)
      have kept := ((PortfolioThen.positionsStay r which h).1 l inside broke fun s => goes (.inr s)).1
      unfold OnlyMoneyMoved at kept
      rw [kept]
      exact ⟨id, id, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have close : r.isClose := goes.elim And.left And.left
    have others_ := PortfolioMoney.othersInTheMarket r close h l inside goes
    dsimp only at others_
    obtain ⟨moved, -, status, -, -, -⟩ := others_
    unfold OnlyMoneyAndSides at moved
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
    have open_' : (r.m l).status ≠ STATUS_RESOLVED := clause.2.2.2.2.2.1 units_
    refine ⟨fun e => absurd e open_', fun e => ?_, by rw [moved], by rw [moved], by rw [moved], by rw [moved],
      by rw [moved], by rw [moved]⟩
    rcases status with same | wound
    · exact same ▸ e
    · rw [wound] at e
      exact absurd e (by decide)
  obtain ⟨statusUp, statusDown, long, short, leftLong, leftShort, num, den⟩ := stays
  refine ⟨fun active => ?_, fun ended => ?_⟩
  rotate_left
  · have := (owes was).2 (statusDown ended)
    have flat : l.side = SIDE_FLAT := Decidable.byContradiction fun units_ =>
      clause.2.2.2.2.2.1 units_ (statusDown ended)
    have same : r.gain l = l.posPnl.toNat := by
      unfold Call.gain Call.result resultOf
      rw [ite_eq_left flat]
      omega
    rw [num, den]
    change (r.m l).totalPosPnl.toNat ≤ (r.m l).resolvedDen.toNat ∧
      (r.m l).resolvedDen.toNat ≤ (r.m l).resolvedNum.toNat + X at this
    omega
  have live : (marketAt r.c l.market).status ≠ STATUS_RESOLVED := fun e => active (statusUp e)
  have index_ : ∀ s, index (marketAt r.after l.market) s = index (marketAt r.c l.market) s := fun s => by
    unfold index
    rw [long, short]
    rfl
  have rounded : ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) * r.result l ≤ due r.c r.portfolio.key l.market := by
    rw [due_one sane isP inside rfl]
    unfold Call.result resultOf
    split
    · simp
    rename_i open'
    have fit := fits _ isP l (List.mem_filter.mpr ⟨inside, decide_eq_true open'⟩) rfl
    have scale : ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) = (POS_SCALE.toNat : Int) * K_SCALE.toNat :=
      Int.natCast_mul _ _
    rw [scale]
    have positive : (0 : Int) < (POS_SCALE.toNat : Int) * K_SCALE.toNat := by decide
    have down := booking_rounds (open_ (marketAt r.c l.market) l) _ positive
    rw [Int.mul_comm]
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_right ?_ (Int.le_of_lt positive)) down
    change max _ (min _ _) ≤ _
    exact Int.max_le.mpr ⟨fit, Int.min_le_left _ _⟩
  refine (owes.live was live).booked [r.portfolio.key] (by simp) (by simpa using isP) (by simpa using isP')
    (by simpa using gone) ?_ fun a out => others index_ a (by simpa using out)
  rw [show dues r.c [r.portfolio.key] l.market = due r.c r.portfolio.key l.market by simp [dues]]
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
  have mine_ : r.missing l - (r.m l).bankruptcyBuffer.toNat ≤ debt r.c r.portfolio.key l.market :=
    le_sum (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨inside, decide_eq_true rfl⟩, rfl⟩)
  change room (r.m l) + S * X - due r.c r.portfolio.key l.market ≤
    room (marketAt r.after l.market) + S * ((X + debt r.c r.portfolio.key l.market : Nat) : Int)
  unfold room S
  rw [leftLong, leftShort]
  generalize r.m l = m at cash front books mine_ ⊢
  generalize marketAt r.after l.market = m' at cash front books ⊢
  generalize due r.c r.portfolio.key l.market = d at rounded ⊢
  generalize debt r.c r.portfolio.key l.market = u at mine_ ⊢
  generalize r.paid l = paid at cash front books paidAll
  generalize r.gain l = gain at books paidAll split_
  generalize r.loss l = loss at cash front within split_
  generalize r.missing l = missing at cash front within mine_
  generalize r.result l = result at split_ rounded
  have grown := room_with_debt m.realizedPool.toNat m.crossMarginLent.toNat m.totalPosPnl.toNat m'.realizedPool.toNat
    m'.crossMarginLent.toNat m'.totalPosPnl.toNat _ paid l.posPnl.toNat gain loss (missing - m.bankruptcyBuffer.toNat) u
    result d _ (Int.natCast_nonneg _) cash front books paidAll split_ (by omega) mine_ rounded
  rw [Int.natCast_add, Int.mul_add]
  omega

end Percolator.Core.Proofs.Lent
