import Percolator.Core.Proofs.GainsRows
import Percolator.Core.Proofs.GainsBacked
import Percolator.Core.Proofs.SettlesRows

/-!
# The money behind gains: the refresh and mode 0

In each market of the portfolio, exactly one position of one trader is booked. The market can still pay every other
trader what it owes them, and it paid this one what it takes from the money behind.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NoRug

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.NoRugText
open Percolator.Core.Audit.TradeText (legsIn)

/-! ### When only one trader of a market is touched -/

theorem one_party {a b : Chain} {pid dex k q : Pubkey} {ps : List Pubkey} (sane : Sane a pid dex)
    (market : MarketOf a pid dex k) (once : ps.Nodup) (are : ∀ p ∈ ps, PortfolioOf a pid dex p)
    (isQ : PortfolioOf a pid dex q) (others : ∀ p ∈ ps, p ≠ q → unpaidIn b k p = unpaidIn a k p)
    (safe : ∀ rest, rest + unpaidIn a k q ≤ (marketAt a k).totalPosPnl.toNat →
      min (funds (marketAt a k)) rest ≤ funds (marketAt b k))
    (own : q ∈ ps → ∀ rest, rest + unpaidIn a k q ≤ (marketAt a k).totalPosPnl.toNat →
      min (funds (marketAt a k)) (rest + unpaidIn a k q) ≤
        min (funds (marketAt b k)) (rest + unpaidIn b k q) + (paid a b k q + lost a b k q)) :
    backed a k ps ≤ backed b k ps + (ps.map fun p => paid a b k p + lost a b k p).sum := by
  have same (l : List Pubkey) (sub : ∀ p ∈ l, p ∈ ps ∧ p ≠ q) :
      (l.map (unpaidIn b k)).sum = (l.map (unpaidIn a k)).sum :=
    congrArg List.sum (List.map_congr_left fun p inside => others p (sub p inside).1 (sub p inside).2)
  unfold backed
  by_cases inside : q ∈ ps
  · have perm := List.perm_cons_erase inside
    have rest := same (ps.erase q) fun p m => ⟨List.mem_of_mem_erase m, (once.mem_erase_iff.mp m).1⟩
    have owed := owed_covers sane market once are
    rw [(perm.map (unpaidIn a k)).sum_nat] at owed ⊢
    rw [(perm.map (unpaidIn b k)).sum_nat, (perm.map fun p => paid a b k p + lost a b k p).sum_nat]
    simp only [List.map_cons, List.sum_cons] at owed ⊢
    have mine := own inside ((ps.erase q).map (unpaidIn a k)).sum (by omega)
    rw [Nat.add_comm (unpaidIn a k q), Nat.add_comm (unpaidIn b k q), rest]
    omega
  · have owed := owed_covers sane market (List.nodup_cons.mpr ⟨inside, once⟩)
      (fun p m => by
        rcases List.mem_cons.mp m with h | h
        · exact h ▸ isQ
        · exact are p h)
    simp only [List.map_cons, List.sum_cons] at owed
    rw [same ps fun p m => ⟨m, fun e => inside (e ▸ m)⟩]
    have mine := safe (ps.map (unpaidIn a k)).sum (by omega)
    omega

/-! ### The money of one market -/

theorem funds_is (m : Rec.Market) : funds m =
    Proofs.Portfolio.fundsOf ⟨0, 0, 0, 0, m.maxFrontBps.toUInt64, false⟩
      ⟨m.realizedPool, m.crossMarginBuffer, m.totalPosPnl, m.crossMarginLent⟩ := by
  unfold funds Proofs.Portfolio.fundsOf
  rfl

/-- What came in gave back lent cross-margin buffer first, and what went out is a gain that the market may pay. Then the
    market
can still pay the others what it owes them. -/
theorem market_step {m m' : Rec.Market} {paidIn out gain U : Nat} (limit : m'.maxFrontBps = m.maxFrontBps)
    (cash : m'.realizedPool.toNat = m.realizedPool.toNat + (paidIn - min paidIn m.crossMarginLent.toNat) - out)
    (held : m'.crossMarginBuffer.toNat + (out - (m.realizedPool.toNat + (paidIn - min paidIn m.crossMarginLent.toNat)))
        =
      m.crossMarginBuffer.toNat + min paidIn m.crossMarginLent.toNat)
    (lent : m'.crossMarginLent.toNat + min paidIn m.crossMarginLent.toNat =
      m.crossMarginLent.toNat + (out - (m.realizedPool.toNat + (paidIn - min paidIn m.crossMarginLent.toNat))))
    (apart : out = 0 ∨ paidIn = 0) (is : out = payable m (m.totalPosPnl.toNat - U + gain) gain) :
    funds m ≤ funds m' + out ∧ (out = 0 → funds m ≤ funds m') ∧
      min (funds m) (m.totalPosPnl.toNat - U) ≤ funds m' := by
  have flows : Proofs.Portfolio.Flows ⟨m.realizedPool, m.crossMarginBuffer, m.totalPosPnl, m.crossMarginLent⟩
      ⟨m'.realizedPool, m'.crossMarginBuffer, m'.totalPosPnl, m'.crossMarginLent⟩ paidIn out := ⟨cash, held, lent⟩
  have before := funds_is m
  have after := funds_is m'
  rw [limit] at after
  have pool : m'.realizedPool.toNat ≤ funds m' := by
    unfold funds
    omega
  have came (z : out = 0) : funds m ≤ funds m' := by
    rw [before, after]
    exact Proofs.GainsBacked.in_keeps (z ▸ flows)
  have went (z : paidIn = 0) : funds m ≤ funds m' + out := by
    rw [before, after]
    exact Proofs.GainsBacked.out_takes (z ▸ flows)
  have takes : funds m ≤ funds m' + out := by
    rcases apart with z | z
    · have := came z
      omega
    · exact went z
  refine ⟨takes, came, ?_⟩
  by_cases none : out = 0
  · have := came none
    omega
  have z := apart.resolve_left none
  rw [z, Nat.zero_min, Nat.zero_sub, Nat.add_zero] at cash
  unfold payable at is
  split at is
  · omega
  split at is <;> omega

/-! ### The refresh and mode 0 -/

theorem portfolio_gains {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (dex k : Pubkey) (ps : List Pubkey) (sane : ∀ x, Sane r.c r.pid x) (market : MarketOf r.c r.pid dex k)
    (once : ps.Nodup) (are : ∀ p ∈ ps, PortfolioOf r.c r.pid dex p)
    (live : StillLive r.pid dex k ps r.c r.committed) (saneB : Sane r.committed r.pid dex) :
    backed r.c k ps ≤ backed r.committed k ps + (ps.map fun p => paid r.c r.committed k p +
      lost r.c r.committed k p).sum := by
  obtain ⟨only, data, mdata⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  obtain ⟨happ0, whole⟩ : r.Happened ∧ (PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
      (∀ a ∈ r.markets, (r.c.acctOrEmpty a.key).data.size = Rec.Market.size.toNat) ∧
      (r.mine.map (·.market)).Perm (r.markets.map (·.key))) := by
    have happ : r.Happened := ⟨ok, sane _⟩
    have w := Proofs.PortfolioRan.wholePortfolio r which happ
    refine ⟨happ, w.2.1, ?_, w.2.2.1.symm⟩
    rcases which with h | h
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := (·.c)) (mk := fun _ next => next)
          Impl.PortfolioProgram.refresh.wellFormed r
        (Proofs.PortfolioRan.refresh_ran ok)
      exact fun a m => (f.market a m).1.2.1
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := fun _ => 0) (mk :=
          Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0)) Impl.PortfolioProgram.closeBroken.wellFormed r
        (Proofs.PortfolioRan.close_ran ok)
      exact fun a m => (f.market a m).1.2.1
  obtain ⟨isQ, sizes, listed⟩ := whole
  have different : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have notQ : k ≠ r.portfolio.key := fun e => different (isQ.2.1.symm.trans (e ▸ market.2.1))
  by_cases traded : ∃ l ∈ r.mine, l.market = k
  rotate_left
  · have out : k ∉ r.portfolio.key :: r.markets.map (·.key) := fun m => by
      rcases List.mem_cons.mp m with h | h
      · exact notQ h
      · obtain ⟨l, inside, here⟩ := List.mem_map.mp (listed.mem_iff.mpr h)
        exact traded ⟨l, inside, here⟩
    have same : r.committed.acctOrEmpty k = r.c.acctOrEmpty k := only k out
    refine backed_of_funds (sane dex) market once are ?_
    unfold marketAt
    rw [same]
    exact Nat.min_le_right _ _
  obtain ⟨l, inside, here⟩ := traded
  have home : r.dex.key = dex := by
    have of_leg := ((sane r.dex.key).2.1 _ isQ).2.2.2 l inside
    rw [here] at of_leg
    exact of_leg.1.2.2.2.symm.trans market.2.2.2
  have happ : r.Happened := happ0
  have money := Proofs.PortfolioMoney.marketMoney r which happ l inside
  have limit : (marketAt r.after l.market).maxFrontBps = (r.m l).maxFrontBps := by
    by_cases goes : r.Goes l
    · have close : r.isClose := goes.elim And.left And.left
      obtain ⟨moved, -⟩ := Proofs.PortfolioMoney.othersInTheMarket r close happ l inside goes
      unfold OnlyMoneyAndSides at moved
      rw [moved]
    · have broke : ¬ r.Broke l := fun broke => goes (.inl ⟨which.resolve_left fun refresh =>
        Proofs.PortfolioMoney.brokeIsRefused r refresh happ l inside broke, broke⟩)
      have moved := ((Proofs.PortfolioThen.positionsStay r which happ).1 l inside broke fun s => goes (.inr s)).1
      unfold OnlyMoneyMoved at moved
      rw [moved]
  have size : (r.after.acctOrEmpty k).data.size = Rec.Market.size.toNat := by
    obtain ⟨a, mem, key⟩ := List.mem_map.mp (listed.mem_iff.mp (List.mem_map.mpr ⟨l, inside, here⟩))
    have old := sizes a mem
    have kept := (mdata a mem).2.2
    obtain ⟨tx, -, rfl⟩ := List.mem_map.mp mem
    rw [← key]
    exact kept.trans old
  have eq := Pays.committed_after ok (k := k) (by rw [size]; decide)
  have view : marketAt r.committed k = marketAt r.after l.market := by
    unfold marketAt
    rw [eq, here]
  have before : marketAt r.c k = r.m l := by rw [← here]; rfl
  have saneA : Sane r.c r.pid dex := sane dex
  have isQd : PortfolioOf r.c r.pid dex r.portfolio.key := home ▸ isQ
  have mineA : legsIn r.c r.portfolio.key k = [l] := legs_one saneA isQd inside here
  have unpaidA : unpaidIn r.c k r.portfolio.key = l.posPnl.toNat := by
    unfold unpaidIn
    rw [mineA]
    exact Nat.add_zero _
  have gainIs : r.gain l = (l.posPnl.toNat + r.result l).toNat := rfl
  have lossIs : r.loss l = (-(l.posPnl.toNat + r.result l)).toNat := rfl
  have paidLe : r.paid l ≤ r.gain l := Proofs.PortfolioThen.paid_le_gain r l
  have missingLe : r.missing l ≤ r.loss l := Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)
  have owed : l.posPnl.toNat ≤ (r.m l).totalPosPnl.toNat := by
    have covers := owed_covers saneA market (List.nodup_cons.mpr ⟨List.not_mem_nil (a := r.portfolio.key),
      List.nodup_nil⟩)
      (fun p m => List.mem_singleton.mp m ▸ isQd)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at covers
    rwa [unpaidA, before] at covers
  have apart : r.paid l = 0 ∨
      r.loss l - r.missing l + min (r.missing l) (r.m l).bankruptcyBuffer.toNat = 0 := by
    by_cases none : r.paid l = 0
    · exact .inl none
    · refine .inr ?_
      have no : r.loss l = 0 := by omega
      have : r.missing l = 0 := by omega
      rw [no, this, Nat.zero_min]
  obtain ⟨cash, held, lent, -, -⟩ := money
  obtain ⟨takes, came, others⟩ := market_step (m := r.m l) (m' := marketAt r.after l.market) (U := l.posPnl.toNat)
    (gain := r.gain l) limit cash held lent apart rfl
  refine one_party saneA market once are isQd (fun p inside' ne => ?_) (fun rest le => ?_) (fun mine rest le => ?_)
  · have isP := are p inside'
    have out : p ∉ r.portfolio.key :: r.markets.map (·.key) := fun m => by
      rcases List.mem_cons.mp m with h | h
      · exact ne h
      · obtain ⟨a, mem, key⟩ := List.mem_map.mp h
        have old := sizes a mem
        rw [key, isP.2.1] at old
        exact different old
    have same : r.committed.acctOrEmpty p = r.c.acctOrEmpty p := only p out
    unfold unpaidIn TradeText.legsIn positions
    rw [same]
  · rw [before, view]
    rw [unpaidA, before] at le
    omega
  · have isB : PortfolioOf r.committed r.pid dex r.portfolio.key := live.2.2.2 _ mine
    have long : (r.after.acctOrEmpty r.portfolio.key).data.size = 904 := data.2.2.trans isQ.2.1
    have eqQ := Pays.committed_after ok (k := r.portfolio.key) (by rw [long]; decide)
    have held' : positions r.committed r.portfolio.key = r.mine' := by
      unfold positions PortfolioText.Call.mine' positions
      rw [eqQ]
    obtain ⟨L, A, t⟩ := Proofs.PortfolioThen.table which happ
    have after : unpaidIn r.committed k r.portfolio.key = r.gain l - r.paid l := by
      by_cases gone : r.Goes l ∨ r.Done l
      · have none : legsIn r.committed r.portfolio.key k = [] := by
          refine List.filter_eq_nil_iff.mpr fun l' has at_ => ?_
          rw [held'] at has
          obtain ⟨l₀, member, fine, stays, n⟩ := t.back has
          have : l₀ = l := Proofs.Lock.one_per_market saneA isQd inside member
            (n.id.2.1.trans ((of_decide_eq_true at_).trans here.symm))
          subst this
          exact gone.elim fine stays
        have zero : r.gain l - r.paid l = 0 := by
          rcases gone with (⟨-, broke⟩ | spent) | done
          · have : 0 < r.loss l := Nat.lt_of_lt_of_le broke missingLe
            omega
          · have := spent.2.1.2.2.1
            omega
          · have := done.2
            omega
        unfold unpaidIn
        rw [none, zero]
        rfl
      · have ⟨fine, stays⟩ := not_or.mp gone
        obtain ⟨l', member, n⟩ := t.forth inside fine stays
        have one : legsIn r.committed r.portfolio.key k = [l'] :=
          legs_one saneB isB (held' ▸ member) (n.id.2.1.symm.trans here)
        unfold unpaidIn
        rw [one]
        exact (Nat.add_zero _).trans n.unpaid
    have booked_ : r.gain l ≤ bookedIn r.c r.committed k r.portfolio.key := by
      unfold bookedIn
      rw [mineA]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, bookedBy]
      split
      · rename_i same
        obtain ⟨l', has, market', entry⟩ := same
        rw [held'] at has
        obtain ⟨l₀, member, -, -, n⟩ := t.back has
        have : l₀ = l := Proofs.Lock.one_per_market saneA isQd inside member (n.id.2.1.trans market')
        subst this
        have nothing : r.result l₀ = 0 := by
          unfold PortfolioText.Call.result PortfolioText.resultOf
          split
          · rfl
          · rename_i open_
            have index_ : l'.entryK = index (r.m l₀) l₀.side := by
              rw [n.index]
              simp only [Proofs.PortfolioMoney.at_, Proofs.PortfolioLegs.positionOf, ite_eq_right open_]
            rw [← index_, entry, Int.sub_self, Int.mul_zero, Int.zero_ediv]
            dsimp only
            omega
        rw [gainIs, nothing]
        omega
      · exact Nat.le_of_eq rfl
    rw [before, view, unpaidA, after]
    rw [unpaidA, before] at le
    unfold paid lost
    rw [unpaidA, after]
    rcases apart with none | -
    · have := came none
      omega
    · omega

theorem of_portfolio_gains {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → ∀ dex k ps, (∀ x, Sane d.c d.pid x) → MarketOf d.c d.pid dex k → ps.Nodup →
      (∀ p ∈ ps, PortfolioOf d.c d.pid dex p) → StillLive d.pid dex k ps d.c d.committed →
      Sane d.committed d.pid dex →
      backed d.c k ps ≤ backed d.committed k ps + (ps.map fun p => paid d.c d.committed k p +
        lost d.c d.committed k p).sum) :
    GainsOpStep op := by
  intro dep dex k ps c c' metas sg data calls entry sane byte step market open_ once are live saneB
  refine Pays.of_call routed (Q := fun b => StillLive dep.progId dex k ps c b → Sane b dep.progId dex →
    backed c k ps ≤ backed b k ps + (ps.map fun p => paid c b k p + lost c b k p).sum) entry byte step
    (fun d ok pid same _ _ kept saneC => ?_) live saneB
  subst same
  rw [← pid] at kept saneC sane market are
  exact each d ok dex k ps sane market once are kept saneC

theorem refresh_gains : GainsOpStep IxOp.refreshLeg :=
  of_portfolio_gains Percolator.Core.itself fun d ok dex k ps sane market once are live saneB => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_gains r (.inl rfl) ok dex k ps sane market once are live saneB

theorem liquidate_gains : GainsOpStep IxOp.liquidate :=
  of_portfolio_gains Percolator.Core.itself fun d ok dex k ps sane market once are live saneB => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_gains r (.inr rfl) ok dex k ps sane market once are live saneB

end Percolator.Core.Proofs.NoRug
