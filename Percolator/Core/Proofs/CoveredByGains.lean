import Percolator.Core.Audit.Headline
import Percolator.Core.Proofs.CoveredRows
import Percolator.Core.Proofs.CrossMarginRefresh
import Percolator.Core.Proofs.TakeoverSentences
import Percolator.Core.Proofs.PortfolioThen
import Percolator.Core.Proofs.StoryShown
import Percolator.Core.Proofs.ThinLock

/-! # Headline 1b: unpaid gains protect my positions too

`coveredByGains` proves `Audit.Headline.CoveredByGains`, row by row of the table; `premises` shows its premises met.
A takeover asks for a portfolio that is up to date, and there its rule is the three fifths. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CoveredByGains
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Never Percolator.Core.Proofs.Covered

/-! ### The premises are met on a chain that the program reached

Ann in the history, in the call in which Cleo takes over a part of Bob's position. -/
theorem premises : ∃ dep dex p c c' metas sg, Reached Percolator.Core.program dep c ∧
    CallWithout dep dex p c metas sg c' ∧ PortfolioOf c dep.progId dex p ∧
    (marginNow c p : Int) ≤ money c p + resultsThatCount c p ∧
    ∃ l ∈ sided c p, (marketAt c l.market).status = STATUS_ACTIVE ∧ contracts l (marketAt c l.market) ≠ 0 := by
  open Percolator.Core.Proofs.Story in
  have mine : positions (chain bobFresh) ann = [annSettled] := by
    rw [bobFresh_ann]
  open Percolator.Core.Proofs.Story in
  obtain ⟨entry, sane, data, calls, step⟩ := shown4c.1
  open Percolator.Core.Proofs.Story in
  refine ⟨_, _, ann, _, _, _, _, reached_from way_bobFresh,
    ⟨entry, sane, by decide +kernel, data, calls, step, fun _ => by decide +kernel⟩, by decide +kernel,
    ?_, annSettled, ?_, ?_, by decide +kernel⟩
  · have gain : 0 ≤ booked (chain bobFresh) annSettled := by
      unfold booked result
      rw [show annSettled.market = market by decide +kernel, bobFresh_market]
      decide +kernel
    have covered : marginNow (chain bobFresh) ann ≤ money (chain bobFresh) ann := by
      unfold marginNow sided
      rw [mine]
      decide +kernel
    have zero : 0 ≤ resultsThatCount (chain bobFresh) ann := by
      unfold resultsThatCount
      rw [mine]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      split <;> omega
    omega
  · unfold sided
    rw [mine]
    decide +kernel
  · rw [show annSettled.market = market by decide +kernel, bobFresh_market]
    decide +kernel

/-! ### A broke position has nothing left that pays for it -/

private theorem broke_debts {op : UInt8} (r : PortfolioText.Call op) (l : Rec.Leg) (broke : r.Broke l) :
    0 < r.debt l ∧ r.free < r.debt l + PortfolioText.Call.sum r.debt (r.older l) := by
  unfold PortfolioText.Call.Broke PortfolioText.Call.missing at broke
  omega

private theorem booked_of_short (c : Chain) (l : Rec.Leg) (h : 0 < shortBy c l) :
    booked c l = -((l.lockedMm.toNat : Int) + (shortBy c l : Int)) := by
  unfold shortBy at h ⊢
  omega

/-- What the refresh and mode 0 call broke has no money of its own, whatever gains there are elsewhere. -/
private theorem broke_has_nothing {op : UInt8} (r : PortfolioText.Call op) (l : Rec.Leg) (member : l ∈ r.mine)
    (broke : r.Broke l) : ownMoney r.c r.portfolio.key l < 0 := by
  obtain ⟨positive, over⟩ := broke_debts r l broke
  have both := with_one r.debt (fun x => decide (x.marketId < l.marketId)) (x := l)
    (decide_eq_false (UInt64.lt_irrefl _)) member
  have same : ∀ x, r.debt x = shortBy r.c x := fun _ => rfl
  have all : r.mine.map r.debt = (positions r.c r.portfolio.key).map (shortBy r.c) :=
    List.map_congr_left fun x _ => same x
  rw [all] at both
  unfold PortfolioText.Call.sum PortfolioText.Call.older at over
  have capital : (portfolioAt r.c r.portfolio.key).capital.toNat ≤ r.free := Nat.le_add_right _ _
  have one : shortBy r.c l ≤ ((positions r.c r.portfolio.key).map (shortBy r.c)).sum :=
    PortfolioMoney.le_sum (f := shortBy r.c) member
  rw [same] at positive over both
  have own := booked_of_short r.c l positive
  unfold ownMoney
  omega

/-- A spent position has less than three fifths of its margin: what Op 12 finds left of its lock is below one price
step, and nothing else of mine can pay for it. -/
private theorem spent_below {op : UInt8} (r : PortfolioText.Call op) (h : r.Happened)
    (isP : PortfolioOf r.c r.pid r.dex.key r.portfolio.key) (l : Rec.Leg) (member : l ∈ r.mine) (spent : r.Spent l) :
    ownMoney r.c r.portfolio.key l * 5 < mm l (marketAt r.c l.market) * 3 := by
  obtain ⟨close, ⟨live, -, gainPaid, thin, -, -⟩, -⟩ := spent
  have short : r.free ≤ PortfolioText.Call.sum r.debt r.mine := by
    have is : op = IxOp.liquidate := close
    subst is
    exact (Proofs.PortfolioMoney.close_each h close).1
  have facts := (h.2.2.1 _ isP).2.2.2 l member
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, -, least, rule⟩, -⟩ := (h.2.2.2.1 l.market facts.1).1
  have low := Proofs.Thin.thin_is_below_three_fifths (marketAt r.c l.market) l (r.kept l) rule
    (UInt64.lt_iff_toNat_lt.mp least) (fun none => live (facts.2.2.2.2.1.mpr none)) thin
  change r.kept l * 5 < mm l (marketAt r.c l.market) * 3 at low
  have kept : r.kept l ≤ r.left l := Nat.min_le_left _ _
  have mine : r.left l - r.kept l + r.paid l ≤
      PortfolioText.Call.sum (fun x => r.left x - r.kept x + r.paid x) r.mine :=
    PortfolioMoney.le_sum (f := fun x => r.left x - r.kept x + r.paid x) member
  have one : shortBy r.c l ≤ ((positions r.c r.portfolio.key).map (shortBy r.c)).sum :=
    PortfolioMoney.le_sum (f := shortBy r.c) member
  have all : PortfolioText.Call.sum r.debt r.mine = ((positions r.c r.portfolio.key).map (shortBy r.c)).sum := rfl
  have free : r.free = (portfolioAt r.c r.portfolio.key).capital.toNat +
      PortfolioText.Call.sum (fun x => r.left x - r.kept x + r.paid x) r.mine := rfl
  have debt : shortBy r.c l = (-(booked r.c l)).toNat - l.lockedMm.toNat := rfl
  have left : r.left l = l.lockedMm.toNat - (-(booked r.c l)).toNat := rfl
  have gain : r.gain l = (booked r.c l).toNat := rfl
  unfold ownMoney
  omega

/-! ### What a takeover takes is below three fifths -/

private theorem booked_eq {c : Chain} {p : Pubkey} (settled : Positions.Settled c p) (l : Rec.Leg)
    (member : l ∈ positions c p) : booked c l = (l.posPnl.toNat : Int) := by
  have none_ : result c l = 0 := CrossMarginFull.settled_result_zero
    (fun x m => (settled x (List.mem_filter.mp m).1 (of_decide_eq_true (List.mem_filter.mp m).2)).1) member
  rw [booked, none_, Int.add_zero]

private theorem counted_eq_gains {h : TakeoverText.Hit} {p : Pubkey} (settled : Positions.Settled h.before p) :
    resultsThatCount h.before p = (h.gains p : Int) := by
  have all : ∀ l ∈ positions h.before p, booked h.before l = (l.posPnl.toNat : Int) := fun l m =>
    booked_eq settled l m
  unfold resultsThatCount TakeoverText.Hit.gains
  revert all
  generalize positions h.before p = L
  intro all
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ha := all a List.mem_cons_self
    have nn : ¬ booked h.before a < 0 := by rw [ha]; omega
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    rw [ih fun l m => all l (List.mem_cons_of_mem _ m)]
    congr 1
    simp only [nn, false_or]
    split
    · exact ha
    · rfl

private theorem ownMoney_eq {c : Chain} {p : Pubkey} (settled : Positions.Settled c p) (l : Rec.Leg)
    (member : l ∈ positions c p) :
    ownMoney c p l = (portfolioAt c p).capital.toNat + l.lockedMm.toNat + l.posPnl.toNat := by
  have zero : ∀ x ∈ positions c p, shortBy c x = 0 := by
    intro x m
    unfold shortBy
    rw [booked_eq settled x m]
    omega
  have sum : ∀ L : List Rec.Leg, (∀ x ∈ L, shortBy c x = 0) → (L.map (shortBy c)).sum = 0 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a t ih =>
      intro all
      rw [List.map_cons, List.sum_cons, all a List.mem_cons_self, ih fun x m => all x (List.mem_cons_of_mem _ m)]
  unfold ownMoney
  rw [sum _ zero, zero l member, booked_eq settled l member]
  omega

private theorem x_market {h : TakeoverText.Hit} (mem : h.x ∈ positions h.before h.loser) : h.x.market = h.market := by
  unfold TakeoverText.Hit.x TakeoverText.positionAt at mem ⊢
  cases e : TradeText.legsIn h.before h.loser h.market with
  | nil =>
    rw [e] at mem
    exact absurd (List.mem_filter.mp mem).2 (by decide)
  | cons a t =>
    have : a ∈ TradeText.legsIn h.before h.loser h.market := by rw [e]; exact List.mem_cons_self
    simpa using (List.mem_filter.mp this).2

private theorem mm_eq {h : TakeoverText.Hit} (done : TakeoverDone.Done h) (sane : Sane h.before h.pid h.dex)
    (mem : h.x ∈ positions h.before h.loser) : mm h.x h.m = h.x.cachedMm.toNat := by
  have side := (TakeoverDone.onlyIf done sane).2.2.2.1.1
  have settled := (done.upToDate.1.1 h.x mem side).2.1
  rw [x_market mem] at settled
  exact settled.symm

private theorem below_three_fifths {h : TakeoverText.Hit} (done : TakeoverDone.Done h)
    (sane : Sane h.before h.pid h.dex)
    (is : PortfolioOf h.before h.pid h.dex h.loser)
    (covered : (marginNow h.before h.loser : Int) ≤ money h.before h.loser + resultsThatCount h.before h.loser) :
    (portfolioAt h.before h.loser).capital.toNat + h.x.lockedMm.toNat + h.x.posPnl.toNat
      < h.x.cachedMm.toNat * 3 / 5 := by
  have all := (TakeoverDone.onlyIf done sane).2.2.2.1.2.2
  have total := (CrossMargin.totals_up_to_date sane is done.upToDate.1).2.2
  have gains := counted_eq_gains (h := h) (p := h.loser) done.upToDate.1.1
  rcases all with short | low
  · unfold money at covered
    unfold TakeoverText.cash at short
    omega
  · exact low

private theorem taken_is_below {h : TakeoverText.Hit} (done : TakeoverDone.Done h) (sane : Sane h.before h.pid h.dex)
    (is : PortfolioOf h.before h.pid h.dex h.loser)
    (covered : (marginNow h.before h.loser : Int) ≤ money h.before h.loser + resultsThatCount h.before h.loser)
    (mem : h.x ∈ positions h.before h.loser) :
    ownMoney h.before h.loser h.x * 5 < mm h.x h.m * 3 := by
  have low := below_three_fifths done sane is covered
  rw [ownMoney_eq done.upToDate.1.1 h.x mem, mm_eq done sane mem]
  omega

/-! ### Every row -/

private def Held (c c' : Chain) (p : Pubkey) : Prop :=
  ∀ l ∈ sided c p, (marketAt c l.market).status = STATUS_ACTIVE → contracts l (marketAt c l.market) ≠ 0 →
    (∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∨
    ownMoney c p l * 5 < mm l (marketAt c l.market) * 3

private def Keeps {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop :=
  ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
    (portfolioAt d.c p).owner ∉ d.sg → (op = IxOp.tradeWithMatcher → (portfolioAt d.c p).matcherCtx = Pubkey.zero) →
    (marginNow d.c p : Int) ≤ money d.c p + resultsThatCount d.c p → Held d.c d.after p

private def GoodStep (op : UInt8) : Prop := ∃ run : Ptr → SolanaM Unit,
  Attempt.Routes Percolator.Core.program op run ∧ ∀ d : Attempt run op 0, d.ok → Keeps d

private theorem held_of_stays {c c' : Chain} {p : Pubkey} (s : Stays c c' p) : Held c c' p :=
  fun l m a b => .inl (s l m a b)

section Portfolio
open Percolator.Core.Audit.PortfolioText

private theorem portfolio_keeps {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    {dex p : Pubkey} (sane : Sane r.c r.pid dex) (is : PortfolioOf r.c r.pid dex p) : Held r.c r.after p := by
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have checked : PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
      ∀ a ∈ r.markets, MarketOf r.c r.pid r.dex.key a.key := by
    rcases which with h | h
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := (·.c)) (mk := fun _ next => next)
          Impl.PortfolioProgram.refresh.wellFormed r
        (Proofs.PortfolioRan.refresh_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1⟩
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := fun _ => 0) (mk :=
          Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0)) Impl.PortfolioProgram.closeBroken.wellFormed r
        (Proofs.PortfolioRan.close_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1⟩
  by_cases mine : p = r.portfolio.key
  · have here : dex = r.dex.key := by
      rw [mine] at is
      exact is.2.2.2.symm.trans checked.1.2.2.2
    subst mine here
    have h : r.Happened := ⟨ok, sane⟩
    intro l listed _ _
    obtain ⟨member, side⟩ := List.mem_filter.mp listed
    by_cases broke : r.Broke l
    · refine .inr ?_
      have low := broke_has_nothing r l member broke
      have nonneg : (0 : Int) ≤ (mm l (marketAt r.c l.market) : Int) * 3 :=
        Int.mul_nonneg (Int.natCast_nonneg _) (by decide)
      omega
    by_cases spent : r.Spent l
    · exact .inr (spent_below r h checked.1 l member spent)
    · have stays := (Proofs.PortfolioThen.positionsStay r which h).1 l member broke spent
      obtain ⟨l', now, eq⟩ := stays.2 fun done => by
        simp only [done.1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true] at side
      refine .inl ⟨l', now, ?_, ?_, ?_⟩ <;> rw [eq]
  · refine held_of_stays (of_keys (r.portfolio.key :: r.markets.map (·.key))
      (fun k out => r.after_of_onlyChanges ok only out) fun m => ?_)
    rcases List.mem_cons.mp m with first | listed
    · exact absurd first mine
    obtain ⟨market, member, key⟩ := List.mem_map.mp listed
    exact absurd key.symm (not_size is (checked.2 market member).2.1 sizes.2.1)

end Portfolio

private theorem refresh_good : GoodStep IxOp.refreshLeg :=
  ⟨_, Percolator.Core.itself, fun d ok dex p sane is _ _ _ => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_keeps r (.inl rfl) ok sane is⟩

private theorem liquidate_good : GoodStep IxOp.liquidate :=
  ⟨_, Percolator.Core.itself, fun d ok dex p sane is _ _ _ => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_keeps r (.inr rfl) ok sane is⟩

private theorem trades_good {op : UInt8} (routed : Attempt.Routes Percolator.Core.program op Percolator.Core.program)
    (shows : ∀ d : Attempt Percolator.Core.program op 0, d.ok → TradeAttempts.Trades d)
    (silent : ∀ d : Attempt Percolator.Core.program op 0, d.ok → op ≠ IxOp.tradeWithMatcher → d.calls = []) :
    GoodStep op :=
  ⟨_, routed, fun d ok dex p sane is unsigned alone _ =>
    held_of_stays (TradeAttempts.trade_quiet shows d ok dex p sane is unsigned alone (silent d ok))⟩

private theorem takeover_good : GoodStep IxOp.takeover := by
  refine ⟨_, Percolator.Core.itself, fun d ok dex p sane isP unsigned alone covered => ?_⟩
  obtain ⟨home, others, there⟩ := TakeoverAttempts.takes d ok
  by_cases here : dex = home
  rotate_left
  · exact held_of_stays (.account (others dex p here (.inl (.inr (.inl isP)))))
  subst here
  obtain ⟨h, same, is⟩ := there sane
  have signed : (portfolioAt h.before h.taker).owner ∈ d.sg := by
    obtain ⟨metas, sg, data, calls, same', who, -⟩ := is.signed.named
    cases same'
    exact who
  have done := is.done
  rw [← is.before] at sane isP unsigned alone covered ⊢
  rw [← is.pid] at sane isP
  rw [← is.after]
  subst same
  have notTaker : p ≠ h.taker := fun e => unsigned (e ▸ signed)
  by_cases mine : p = h.loser
  rotate_left
  · obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, rest⟩ := done.calculation
    refine held_of_stays (.account (rest p ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨not_size isP done.records.2.2.2.1 sizes.2.1, mine, notTaker⟩
  subst mine
  intro l listed active live
  obtain ⟨member, -⟩ := List.mem_filter.mp listed
  by_cases market : l.market = h.market
  rotate_left
  · have keep := (TakeoverDone.onlyThisPositionMoves done sane).2.2.2.2.2.2 h.loser List.mem_cons_self l market
    exact .inl ⟨l, keep.mp member, rfl, rfl, rfl⟩
  -- the position of this market is the one that is taken
  have x : h.x = l := by
    unfold TakeoverText.Hit.x TakeoverText.positionAt
    rcases TradeDone.one_record (k := h.market) sane isP with none_ | ⟨l₁, one, _, _⟩
    · have : l ∈ TradeText.legsIn h.before h.loser h.market :=
        List.mem_filter.mpr ⟨member, by simpa using market⟩
      rw [none_] at this
      exact absurd this List.not_mem_nil
    · have : l ∈ TradeText.legsIn h.before h.loser h.market :=
        List.mem_filter.mpr ⟨member, by simpa using market⟩
      rw [one] at this ⊢
      exact (List.mem_singleton.mp this).symm
  have low := taken_is_below done sane isP covered (x ▸ member)
  have m : h.m = marketAt h.before l.market := by
    rw [market]
    rfl
  rw [x, m] at low
  exact .inr low

private theorem goodSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, GoodStep op := by
  intro op listed
  by_cases a : op = IxOp.refreshLeg
  · exact a ▸ refresh_good
  by_cases b : op = IxOp.liquidate
  · exact b ▸ liquidate_good
  by_cases c : op = IxOp.trade
  · exact c ▸ trades_good Percolator.Core.itself TradeSignedAttempts.trades fun d ok _ =>
      TradeSignedAttempts.silent d ok
  by_cases d : op = IxOp.tradeWithMatcher
  · exact d ▸ trades_good Percolator.Core.itself TradeWithMatcherAttempts.trades fun _ _ other => absurd rfl other
  by_cases e : op = IxOp.takeover
  · exact e ▸ takeover_good
  obtain ⟨run, routed, each⟩ := Covered.quietSteps op listed a b c d e
  exact ⟨run, routed, fun x ok dex p sane is unsigned alone _ =>
    held_of_stays (each x ok dex p sane is unsigned)⟩

/-- **Headline 1b**, for the table as it is. -/
theorem coveredByGains : Audit.Headline.CoveredByGains := by
  intro dep dex p c c' metas sg ⟨entry, sane, unsigned, data, calls, step, alone⟩ is covered
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  obtain ⟨long, listed⟩ := Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran
  obtain ⟨run, routed, each⟩ := goodSteps _ listed
  cases step with
  | ours policy signed _ unlinked done recorded accepted =>
    rename_i cpi linked returns post _
    let d : Attempt run (byteArrayRead data 0) 0 :=
      ⟨c, dep.progId, sg, data, metas, cpi, linked, returns, Nat.zero_le _, bounds, ⟨long, rfl⟩, policy, unlinked⟩
    have ok : d.ok := ⟨post, (routed _ _ _ _ _ d.start d.fits rfl long rfl).symm.trans (entry ▸ done), accepted⟩
    have after : d.committed = commitIx c metas sg post := by
      unfold Attempt.committed
      rw [d.result_of_run ((routed _ _ _ _ _ d.start d.fits rfl long rfl).symm.trans (entry ▸ done))
        accepted]
    have held := each d ok dex p sane is unsigned alone covered
    intro l listed_ active live
    refine (held l listed_ active live).imp_left fun ⟨l', now, same⟩ => ?_
    -- the transaction removes no account that still holds a position
    have eq : d.after.acctOrEmpty p = d.committed.acctOrEmpty p := by
      rcases InitDex.emptied d.c d.committed p with e | empty
      · rw [d.after_eq ok]
        exact e
      · rw [← d.after_eq ok] at empty
        rw [positions_empty empty] at now
        exact absurd now List.not_mem_nil
    refine ⟨l', ?_, same⟩
    rw [← after]
    unfold positions at now ⊢
    rw [← eq]
    exact now

end Percolator.Core.Proofs.CoveredByGains
