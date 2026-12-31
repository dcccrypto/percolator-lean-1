import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.PortfolioTotals

/-! # Refresh and Op 12: a second refresh, and what up to date means -/
namespace Percolator.Core.Proofs.PortfolioAgain
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit (positionIn sideContracts sideUnits marginNeeded)
open Percolator.Core.Proofs.Portfolio
open Percolator.Core.Proofs.PortfolioLegs Percolator.Core.Proofs.PortfolioMarkets
open Percolator.Core.Proofs.PortfolioAttempt (facts)
open Percolator.Core.Audit.PortfolioText.Call (sum)
open Percolator.Core.Proofs.PortfolioMoney Percolator.Core.Proofs.PortfolioThen

/-! ### Sentence 1a: a refresh of a portfolio that is up to date -/

/-- The numbers of a position that is up to date. -/
structure Quiet {op : UInt8} (r : Call op) (l : Rec.Leg) : Prop where
  loss : r.loss l = 0
  gain : r.gain l = l.posPnl.toNat
  paid : r.paid l = 0
  mm : mm l (r.m l) = l.cachedMm.toNat
  im : im l (r.m l) = l.cachedIm.toNat
  kept : r.kept l = l.lockedMm.toNat
  index : (at_ r l).side.k = l.entryK

theorem quiet {op : UInt8} {r : Call op} (h : Sane r.c r.pid r.dex.key)
    (isP : PortfolioOf r.c r.pid r.dex.key r.portfolio.key) (up : UpToDate r.c r.portfolio.key) {l : Rec.Leg}
    (member : l ∈ r.mine) : Quiet r l := by
  obtain ⟨settled, each, -⟩ := up
  obtain ⟨waits, small⟩ := each l member
  have small := UInt64.le_iff_toNat_le.mp small
  have flatZero : l.side = SIDE_FLAT → l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0 := by
    intro flat
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
    exact (h.2.1 _ isP).1.2.2.2 j (List.mem_range.mp inside) (.inr flat)
  have empty := ((h.2.1 _ isP).2.2.2 l member).2.2.2.2.1
  have owes := (held h isP member).1
  have now : (at_ r l).side.k = l.entryK ∧ mm l (r.m l) = l.cachedMm.toNat ∧ im l (r.m l) = l.cachedIm.toNat := by
    rw [index_side]
    by_cases flat : l.side = SIDE_FLAT
    · obtain ⟨-, b, c⟩ := flatZero flat
      rw [ite_eq_left flat, b, c]
      exact ⟨rfl, flat_mm (empty.mp flat) _, flat_mm (empty.mp flat) _⟩
    · obtain ⟨a, b, c⟩ := settled l member flat
      rw [ite_eq_right flat]
      exact ⟨a.symm, b.symm, c.symm⟩
  obtain ⟨index_, mm_, im_⟩ := now
  have result : r.result l = 0 := by
    unfold Call.result resultOf
    by_cases flat : l.side = SIDE_FLAT
    · exact ite_eq_left flat
    · rw [index_side, ite_eq_right flat] at index_
      rw [ite_eq_right flat, index_, Int.sub_self, Int.mul_zero, Int.zero_ediv]
      dsimp only
      omega
  have loss : r.loss l = 0 := by
    unfold Call.loss
    rw [result]
    omega
  have gain : r.gain l = l.posPnl.toNat := by
    unfold Call.gain
    rw [result]
    omega
  refine ⟨loss, gain, ?_, mm_, im_, ?_, index_⟩
  · unfold Call.paid
    dsimp only
    change _ ≤ (r.m l).totalPosPnl.toNat at owes
    rw [gain, Nat.sub_add_cancel owes]
    exact waits
  · unfold Call.kept Call.left
    rw [loss, mm_]
    omega

theorem same_data {r : Call IxOp.refreshLeg} (h : r.Happened) (up : UpToDate r.c r.portfolio.key) :
    (r.after.acctOrEmpty r.portfolio.key).data = (r.c.acctOrEmpty r.portfolio.key).data := by
  have which : r.isRefresh ∨ r.isClose := .inl rfl
  have isP := is_portfolio which h
  obtain ⟨L, A, t⟩ := table which h
  have q (l) (m : l ∈ r.mine) := quiet h.2 isP up m
  have debt (l) (m : l ∈ r.mine) : r.debt l = 0 := by
    unfold Call.debt
    rw [(q l m).loss, Nat.zero_sub]
  have debts : sum r.debt r.mine = 0 := by
    rw [sum_same (g := fun _ => 0) debt]
    unfold sum
    induction r.mine with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih]
  have free : r.spare = r.h.capital.toNat := by
    have : sum (fun l => r.left l - r.kept l + r.paid l) r.mine = 0 := by
      rw [sum_same (g := r.debt) fun l m => ?_]
      · exact debts
      · rw [debt l m, (q l m).paid, (q l m).kept]
        unfold Call.left
        rw [(q l m).loss]
        omega
    unfold Call.spare Call.free
    rw [this, debts]
    rfl
  have fine (l) (m : l ∈ r.mine) : ¬ r.Broke l := by
    unfold Call.Broke Call.missing
    rw [debt l m, Nat.zero_sub]
    exact Nat.lt_irrefl 0
  have some (l) (m : l ∈ r.mine) : ¬ r.Done l := fun ⟨flat, all⟩ => by
    rw [(q l m).gain, (q l m).paid] at all
    have := ((h.2.2.1 _ isP).2.2.2 l m).2.2.1.resolve_left fun no => no flat
    have := UInt64.lt_iff_toNat_lt.mp this
    rw [all] at this
    exact Nat.lt_irrefl _ this
  have full : r.h.capital.toNat = 0 ∨ ∀ l ∈ r.mine, r.lacks l = 0 := by
    refine up.2.2.imp (congrArg UInt64.toNat) fun all l m => ?_
    unfold Call.lacks
    rw [(q l m).mm, (q l m).kept, all l m, Nat.sub_self]
  have lock (l) (m : l ∈ r.mine) : lockOf r l = l.lockedMm.toNat := by
    unfold lockOf
    rw [(q l m).kept, free]
    rcases full with none | all
    · rw [none, Nat.zero_sub, Nat.min_zero, Nat.add_zero]
    · rw [all l m, Nat.zero_min, Nat.add_zero]
  have same (l) (m : l ∈ r.mine) (l' : Rec.Leg) (n : Now r l l') : l' = l := by
    have a := n.index.trans (q l m).index
    have b := UInt64.toNat_inj.mp (n.unpaid.trans (by rw [(q l m).gain, (q l m).paid, Nat.sub_zero]))
    have c := UInt64.toNat_inj.mp (n.lock.trans (lock l m))
    have d := UInt64.toNat_inj.mp (n.mm.trans (q l m).mm)
    have e := UInt64.toNat_inj.mp (n.im.trans (q l m).im)
    rw [n.same, a, b, c, d, e]
  have sums {f : Rec.Leg → Nat} (zero : f noPosition = 0) : sum f r.mine' = sum f r.mine :=
    t.sum_now zero (fun l m g => (g.elim (refresh_goes l) (some l m)).elim) fun l m _ l' n => by rw [same l m l' n]
  obtain ⟨a, b, c, -⟩ := (h.2.2.1 _ isP).1
  rw [active_sum] at a b c
  refine t.still ?_ fun j small => ?_
  · have capital : r.h'.capital = r.h.capital := UInt64.toNat_inj.mp (by
      rw [t.capital, free]
      rcases full with none | all
      · rw [none, Nat.zero_sub]
      · rw [sum_same (g := r.debt) fun l m => (all l m).trans (debt l m).symm, debts, Nat.sub_zero])
    have locked : r.h'.totalLockedMm = r.h.totalLockedMm :=
      UInt64.toNat_inj.mp (t.sums.1.trans ((sums rfl).trans a.symm))
    have margin : r.h'.totalMm = r.h.totalMm := UInt64.toNat_inj.mp (t.sums.2.1.trans ((sums rfl).trans b.symm))
    have opens : r.h'.totalIm = r.h.totalIm := UInt64.toNat_inj.mp (t.sums.2.2.trans ((sums rfl).trans c.symm))
    have mark : r.h'.bankrupt = r.h.bankrupt := t.mark.2 fun l _ => refresh_goes l
    rw [show r.h' = { r.h' with bankrupt := r.h.bankrupt } from by rw [← mark], t.header, capital, locked, margin,
      opens]
  · by_cases none : (positionIn (r.c.acctOrEmpty r.portfolio.key).data j).active = 0
    · exact t.free j small none
    · obtain ⟨i, hi, ha, was, now⟩ := t.records j small none
      have m : L[i] ∈ r.mine := t.perm.mem_iff.mp (List.getElem_mem hi)
      rw [← was, ← now]
      exact same _ m _ (t.stays i hi ha (refresh_goes _) (some _ m))

/-- In the markets nothing moves either. -/
theorem same_market {r : Call IxOp.refreshLeg} (h : r.Happened) (up : UpToDate r.c r.portfolio.key) {l : Rec.Leg}
    (member : l ∈ r.mine) : marketAt r.after l.market = r.m l := by
  have isP := is_portfolio (.inl rfl) h
  have q := quiet h.2 isP up member
  have moved := onlyMoneyMoves (.inl rfl) h member (refresh_goes l)
  have money := marketMoney r (.inl rfl) h l member
  have missing := ((refresh_each h).2 l member).1
  have owes := (held h.2 isP member).1
  dsimp only at money
  rw [q.loss, missing, q.paid, q.gain] at money
  simp only [Nat.zero_min, Nat.zero_sub, Nat.add_zero, Nat.sub_zero] at money
  obtain ⟨pool, crossMarginBuffer, lent, -, owed⟩ := money
  have owed : (marketAt r.after l.market).totalPosPnl.toNat = (r.m l).totalPosPnl.toNat := by omega
  rw [moved, UInt64.toNat_inj.mp pool, UInt64.toNat_inj.mp crossMarginBuffer, UInt64.toNat_inj.mp lent,
    UInt64.toNat_inj.mp owed]

theorem acct_same {a b : ChainAcct} (only : b = { a with data := b.data }) (data : b.data = a.data) : b = a := by
  rw [only, data]

theorem nothing_to_do {r : Call IxOp.refreshLeg} (h : r.Happened) (up : UpToDate r.c r.portfolio.key) :
    SameAccounts r.after r.c := by
  obtain ⟨only, mine_, markets⟩ := PortfolioRan.onlyTheseAccounts r (.inl rfl) h.1
  obtain ⟨-, isP, perm, -⟩ := PortfolioRan.wholePortfolio r (.inl rfl) h
  intro k
  by_cases isMine : k = r.portfolio.key
  · rw [isMine]
    exact acct_same mine_.2.1 (same_data h up)
  by_cases listed : k ∈ r.markets.map (·.key)
  · obtain ⟨a, member, rfl⟩ := List.mem_map.mp listed
    obtain ⟨l, inMine, is⟩ := List.mem_map.mp (perm.mem_iff.mp listed)
    have same := same_market h up inMine
    have ran := PortfolioRan.refresh_ran h.1
    have wf := Impl.PortfolioProgram.refresh.wellFormed
    obtain ⟨v, new, -⟩ := Percolator.Core.Impl.PortfolioWalk.refresh.attempt_passed wf r ran h.1 Rec.Market.readBytes
      member
    have size := ((facts (cap := (·.c)) (mk := fun _ next => next) wf r ran).1.market a member).1.2.1
    obtain ⟨m, -, -, isAt⟩ := Percolator.Core.Proofs.PortfolioAttempt.mem_passed member
    have old : r.c.acctOrEmpty a.key = a.old := by rw [isAt]; rfl
    have now : r.after.acctOrEmpty a.key = a.new := by rw [isAt]; rfl
    rw [is] at same
    unfold Call.m at same
    rw [is] at same
    unfold marketAt at same
    rw [old] at same size
    rw [old, now]
    rw [now, new] at same
    dsimp only at same
    rw [Percolator.Core.Proofs.Words.afterWrites_eq] at same
    refine acct_same (by rw [new]) ?_
    rw [new]
    dsimp only
    rw [Percolator.Core.Proofs.Words.afterWrites_eq]
    exact market_still size same
  · exact r.after_of_onlyChanges h.1 only (by
      rw [List.mem_cons]
      exact fun g => g.elim isMine listed)

theorem upToDate_same {c c' : Chain} (same : SameAccounts c' c) {p : Pubkey} (h : UpToDate c' p) : UpToDate c p := by
  have a : positions c p = positions c' p := by unfold positions; rw [same]
  have b (k : Pubkey) : marketAt c k = marketAt c' k := by unfold marketAt; rw [same]
  have d : portfolioAt c p = portfolioAt c' p := by unfold portfolioAt; rw [same]
  unfold Positions.UpToDate Positions.Settled at h ⊢
  simp only [a, b, d]
  exact h

theorem upToDateMeansNothingToDo : UpToDateMeansNothingToDo := by
  intro op r which h
  cases which
  exact ⟨nothing_to_do h, fun same => upToDate_same same (upToDateAfterwards r (.inl rfl) h)⟩

/-! ### The money that the DEX owes stays in its vault -/

theorem only_sides {op : UInt8} {r : Call op} (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg}
    (member : l ∈ r.mine) : OnlyMoneyAndSides (r.m l) (marketAt r.after l.market) := by
  by_cases goes : r.Goes l
  · rcases which with isR | isC
    · cases isR
      exact absurd goes (refresh_goes l)
    · exact (othersInTheMarket r isC h l member goes).1
  · have moved := onlyMoneyMoves which h member goes
    unfold OnlyMoneyAndSides
    rw [moved]

/-- The portfolio and every passed market are still marked as what they are. -/
theorem markers {op : UInt8} {r : Call op} (which : r.isRefresh ∨ r.isClose) (h : r.Happened) :
    byteArrayReadU32 (r.after.acctOrEmpty r.portfolio.key).data 0 =
      byteArrayReadU32 (r.c.acctOrEmpty r.portfolio.key).data 0 ∧
    ∀ a ∈ r.markets, byteArrayReadU32 a.new.data 0 = Rec.Market.marker := by
  rcases which with isR | isC
  · cases isR
    have wf := Impl.PortfolioProgram.refresh.wellFormed
    have ran := PortfolioRan.refresh_ran h.1
    obtain ⟨_, _, _, _, _, _, did, -⟩ := PortfolioKeeps.refresh_did wf r ran h.1 h.2
    exact ⟨did.marker, PortfolioKeeps.refresh_marker wf r ran h.1 h.2⟩
  · obtain ⟨rfl, -⟩ := id isC
    have wf := Impl.PortfolioProgram.closeBroken.wellFormed
    have ran := PortfolioRan.close_ran h.1
    obtain ⟨_, _, _, _, _, _, did, -⟩ := PortfolioKeeps.close_did wf r ran h.1 h.2
    exact ⟨did.marker, PortfolioKeeps.close_marker wf r ran h.1 h.2⟩

/-- What the market of a position records together with its trading fees. -/
def held_ (m : Rec.Market) : Nat := m.realizedPool.toNat + m.crossMarginBuffer.toNat + m.rewardAccrued.toNat +
    m.bankruptcyBuffer.toNat

theorem market_balance {op : UInt8} {r : Call op} (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg}
    (member : l ∈ r.mine) :
    held_ (marketAt r.after l.market) + (r.paid l + r.missing l) = held_ (r.m l) + r.loss l + r.forfeit l := by
  have money := marketMoney r which h l member
  have fees : (marketAt r.after l.market).rewardAccrued = (r.m l).rewardAccrued := by rw [only_sides which h member]
  have part : r.missing l ≤ r.loss l := Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)
  dsimp only at money
  obtain ⟨pool, crossMarginBuffer, -, bankruptcyBuffer, thinBankruptcyBuffer, -⟩ := money
  unfold held_ Call.forfeit
  rw [fees]
  split
  · next spent =>
    have none : r.missing l = 0 := spent.2.1.2.1
    have := thinBankruptcyBuffer spent
    omega
  · next kept =>
    have := bankruptcyBuffer kept
    omega

theorem sum_of_keys {f : Pubkey → Nat} {ks : List Pubkey} {ls : List Rec.Leg} (perm : ks.Perm (ls.map (·.market))) :
    (ks.map f).sum = sum (fun l => f l.market) ls := by
  rw [(perm.map f).sum_nat, List.map_map]
  rfl

/-- What my portfolio and my markets record together stays the same, no tokens move, and nothing else that the program
    records changes. -/
theorem moneyIsThere {op : UInt8} (r : Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (dex vault : Pubkey)
    (apart : vault ∉ r.portfolio.key :: r.markets.map (·.key)) :
    MoneyBooked r.pid dex vault (r.portfolio.key :: r.markets.map (·.key)) r.c r.after := by
  obtain ⟨only, mine_, markets⟩ := PortfolioRan.onlyTheseAccounts r which h.1
  obtain ⟨-, isP, perm, -⟩ := PortfolioRan.wholePortfolio r which h
  obtain ⟨L, A, t⟩ := table which h
  have other (k : Pubkey) (no : k ∉ r.portfolio.key :: r.markets.map (·.key)) :
      r.after.acctOrEmpty k = r.c.acctOrEmpty k := r.after_of_onlyChanges h.1 only no
  have tokens_ : tokens r.after vault = tokens r.c vault := by
    unfold tokens
    rw [other vault apart]
  refine ⟨?_, fun k no => ?_⟩
  · rw [tokens_]
    refine congrArg (· + _) ?_
    unfold owedByAll
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, sum_of_keys perm, sum_of_keys perm]
    -- the portfolio
    have size' : (r.after.acctOrEmpty r.portfolio.key).data.size = Rec.Portfolio.accountSize.toNat := mine_.2.2.trans
      isP.2.1
    have owner' : (r.after.acctOrEmpty r.portfolio.key).owner = r.pid :=
      (congrArg ChainAcct.owner mine_.2.1).trans isP.1
    have header : portfolioAt r.after r.portfolio.key = r.h' := rfl
    have isP' : PortfolioOf r.after r.pid r.dex.key r.portfolio.key := by
      refine ⟨owner', size', (markers which h).1.trans isP.2.2.1, ?_⟩
      · rw [header]
        exact (congrArg Rec.Portfolio.dex t.header).trans isP.2.2.2
    have pfl {c : Chain} (is : PortfolioOf c r.pid r.dex.key r.portfolio.key) :
        owedBy c r.pid dex r.portfolio.key = if dex = r.dex.key then
          (portfolioAt c r.portfolio.key).capital.toNat + (portfolioAt c r.portfolio.key).totalLockedMm.toNat
          else 0 := by
      have no : ¬ MarketOf c r.pid dex r.portfolio.key := fun m =>
        absurd (is.2.1.symm.trans m.2.1) (by decide)
      unfold owedBy
      dsimp only
      rw [ite_eq_right no]
      by_cases same : dex = r.dex.key
      · rw [ite_eq_left same, same, ite_eq_left is]
      · rw [ite_eq_right same, ite_eq_right fun x => same (x.2.2.2.symm.trans is.2.2.2)]
    -- the markets
    have mkt {c : Chain} {k : Pubkey} (is : MarketOf c r.pid r.dex.key k) :
        owedBy c r.pid dex k = if dex = r.dex.key then held_ (marketAt c k) else 0 := by
      unfold owedBy
      dsimp only
      by_cases same : dex = r.dex.key
      · rw [ite_eq_left same, same, ite_eq_left is]
        rfl
      · have noP : ¬ PortfolioOf c r.pid dex k := fun p => absurd (is.2.1.symm.trans p.2.1) (by decide)
        rw [ite_eq_right same, ite_eq_right fun x => same (x.2.2.2.symm.trans is.2.2.2), ite_eq_right noP]
    have each (l : Rec.Leg) (m : l ∈ r.mine) : MarketOf r.c r.pid r.dex.key l.market ∧
        MarketOf r.after r.pid r.dex.key l.market := by
      have before := ((h.2.2.1 _ isP).2.2.2 l m).1
      obtain ⟨a, member, is⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map.mpr ⟨l, m, rfl⟩))
      obtain ⟨-, data, size⟩ := markets a member
      obtain ⟨_, -, -, isAt⟩ := Percolator.Core.Proofs.PortfolioAttempt.mem_passed member
      have old : r.c.acctOrEmpty l.market = a.old := by rw [← is, isAt]; rfl
      have now : r.after.acctOrEmpty l.market = a.new := by rw [← is, isAt]; rfl
      have moved := only_sides which h m
      refine ⟨before, ?_, ?_, ?_, ?_⟩
      · rw [now, data, ← old]
        exact before.1
      · rw [now, size, ← old]
        exact before.2.1
      · rw [now]
        exact (markers which h).2 a member
      · rw [moved]
        exact before.2.2.2
    rw [pfl isP, pfl isP', sum_same fun l m => mkt (each l m).1, sum_same fun l m => mkt (each l m).2]
    by_cases same : dex = r.dex.key
    · simp only [ite_eq_left same]
      obtain ⟨-, -, money⟩ := t.money which h
      have all : sum (fun l => held_ (marketAt r.after l.market)) r.mine + (sum r.paid r.mine + sum r.missing r.mine) =
          sum (fun l => held_ (marketAt r.c l.market)) r.mine + sum r.loss r.mine + sum r.forfeit r.mine := by
        rw [← sum_add, ← sum_add, ← sum_add, ← sum_add]
        exact sum_same fun l m => market_balance which h m
      change r.h'.capital.toNat + r.h'.totalLockedMm.toNat + _ = r.h.capital.toNat + r.h.totalLockedMm.toNat + _
      omega
    · simp only [ite_eq_right same]
  · have e := other k no
    have m : MarketOf r.after r.pid dex k = MarketOf r.c r.pid dex k := by unfold MarketOf marketAt; rw [e]
    have p : PortfolioOf r.after r.pid dex k = PortfolioOf r.c r.pid dex k := by
      unfold PortfolioOf portfolioAt
      rw [e]
    unfold owedBy
    simp only [marketAt, portfolioAt, e, m, p]

end Percolator.Core.Proofs.PortfolioAgain
