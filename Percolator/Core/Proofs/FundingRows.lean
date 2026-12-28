import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.LendRows
import Percolator.Core.Proofs.TakeoverAttempts
import Percolator.Core.Proofs.TradeSentence8
import Percolator.Core.Proofs.TradeSignedAttempts
import Percolator.Core.Proofs.TradeWithMatcherAttempts

/-!
# Only a price update and a trade touch the premium and what is owed, for every row of the table

A trade may write down what the old premium added up to: then nothing more is owed than before. Every other row leaves
the three words. The price row is apart (`FundingCeiling.lean`). A new row of the program makes `steps` fail until it
has its own.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.FundingRows

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never
open Percolator.Core.Proofs.Lend (not_size)

/-- The premium, its slot and what is written down as owed are the same. -/
def Same (m m' : Rec.Market) : Prop :=
  m'.premiumEwma = m.premiumEwma ∧ m'.premiumSlot = m.premiumSlot ∧ m'.fundingOwed = m.fundingOwed
/-- What was owed was written down, or dropped, and the premium counts from now on. -/
def WrittenDown (slot : UInt64) (m m' : Rec.Market) : Prop :=
  m'.premiumSlot = slot ∧ (Funding.owed m').natAbs ≤ (Funding.owedAt m slot.toNat).natAbs
/-- What a market that is still there has afterwards. -/
def Within (c c' : Chain) (k : Pubkey) : Prop :=
  (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat →
    Same (marketAt c k) (marketAt c' k) ∨ WrittenDown c.slot (marketAt c k) (marketAt c' k)

/-- What one attempt shows about every market. -/
def Keeps {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop :=
  (∀ dex, Sane d.c d.pid dex) → ∀ dex k, MarketOf d.c d.pid dex k → Within d.c d.after k ∨ op = IxOp.updateOracle

def FundingStep (op : UInt8) : Prop := ∃ run : Ptr → SolanaM Unit,
  Attempt.Routes Percolator.Core.program op run ∧ ∀ d : Attempt run op 0, d.ok → Keeps d

theorem Within.data {c c' : Chain} {k : Pubkey} (same : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    Within c c' k := by
  have view : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [same]
  exact fun _ => .inl (view ▸ ⟨rfl, rfl, rfl⟩)

theorem Within.account {c c' : Chain} {k : Pubkey} (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Within c c' k :=
  .data (congrArg (·.data) same)

theorem of_keys {c c' : Chain} {k : Pubkey} (keys : List Pubkey)
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) (each : k ∈ keys → Within c c' k) : Within c c' k := by
  by_cases mine : k ∈ keys
  · exact each mine
  · exact .account (rest k mine)

/-- The market's record afterwards has the three words. -/
theorem of_record {c c' : Chain} {k x : Pubkey} {a b : Rec.Market} (before : marketAt c x = a)
    (after : marketAt c' x = b) (same : Same a b) (here : k = x) : Within c c' k := by
  intro _
  rw [here, before, after]
  exact .inl same

private theorem sizes : (165 : Nat) ≠ Rec.Market.size.toNat ∧
    Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat ∧ Rec.Dex.size.toNat ≠ Rec.Market.size.toNat := by decide

theorem of_within {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → ∀ dex k, MarketOf d.c d.pid dex k →
      Within d.c d.after k) : FundingStep op :=
  ⟨run, routed, fun d ok sane dex k is => .inl (each d ok sane dex k is)⟩

/-! ### Rows that change no market -/

theorem initDex_funding : FundingStep IxOp.initDex :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done k with same | ⟨before, -⟩
    · exact .account same
    · exact absurd is.2.1 before.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_funding : FundingStep IxOp.createMarket :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, isDex, -, blank, -⟩ := (Proofs.CreateMarket.works call).mp done
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine of_keys [call.dex.key, call.market.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here
    · exact absurd here (not_size is isDex.2.2.1 sizes.2.2)
    · have marker := is.2.2.1
      rw [here] at marker
      have zero : (0 : UInt32) = Rec.Market.marker := blank.2.2.2.symm.trans marker
      exact absurd zero (by decide)

open Percolator.Core.Audit.Cranks in
theorem newPfl_funding : FundingStep IxOp.initPortfolio :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, size, -⟩ := (init_works call).mp done
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine of_keys [call.pfl.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is size sizes.2.1)

open Percolator.Core.Audit.OwnerOps in
theorem matcher_funding : FundingStep IxOp.setPortfolioMatcher :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, -, -, -, only⟩ := matcher_effect call done
    refine of_keys [call.pfl.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is old.2.2.1 sizes.2.1)

open Percolator.Core.Audit.Withdraw in
theorem withdraw_funding : FundingStep IxOp.withdrawCollateral :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have q := Proofs.Withdraw.did done
    refine of_keys [call.pfl.key, call.dest.key, call.vault.key]
      (fun x out => call.after_of_onlyChanges done q.only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · exact absurd here (not_size is q.isPortfolio.2.2.1 sizes.2.1)
    · exact absurd here (not_size is q.paid.destination.2.1 sizes.1)
    · exact absurd here (not_size is q.paid.source.2.1 sizes.1)

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_funding : FundingStep IxOp.closeAccount :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (portfolio_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call done
    refine of_keys [call.pfl.key, call.owner.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · exact absurd here (not_size is old.2.2.1 sizes.2.1)
    · rw [List.mem_singleton.mp m]
      exact .data (congrArg (·.data) paid)

/-! ### Rows that change one market -/

theorem price_funding : FundingStep IxOp.updateOracle :=
  ⟨_, Percolator.Core.itself, fun _ _ _ _ _ _ => .inr rfl⟩

open Percolator.Core.Audit.Cranks in
theorem windDown_funding : FundingStep IxOp.startWindDown :=
  of_within Percolator.Core.itself fun d ok _ dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, -, only⟩ := windDown_effect call done
    refine of_keys [call.mkt.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    refine of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl ?_ (List.mem_singleton.mp m)
    rw [now]
    exact ⟨rfl, rfl, rfl⟩

open Percolator.Core.Audit.Resolve in
theorem settled_same (m : Rec.Market) : Same m (settled m) := by
  unfold settled Percolator.Core.Audit.Resolve.handOn
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

open Percolator.Core.Audit.Resolve in
theorem resolve_funding : FundingStep IxOp.resolveMarket :=
  of_within Percolator.Core.itself fun d ok _ dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, -, only⟩ := resolve_effect call done
    refine of_keys [call.mkt.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    refine of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl ?_ (List.mem_singleton.mp m)
    rw [now]
    exact settled_same call.resolved

open Percolator.Core.Audit.Resolve in
theorem claim_funding : FundingStep IxOp.claimResolved :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (claim_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨-, now, -, -, -, -, -, -, only⟩ := claim_effect call done
    refine of_keys [call.mkt.key, call.pfl.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · refine of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl ?_ here
      rw [now]
      exact settled_same call.paid
    · exact absurd (List.mem_singleton.mp m) (not_size is old.2.2.1 sizes.2.1)

theorem deposit_funding (kind : Audit.PayIn.Goal) :
    FundingStep kind.op :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨got, -⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    have moves := Audit.PayIn.tokensArrive kind call done
    refine of_keys [call.goal.key, call.source.key, call.vault.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · cases kind with
      | portfolio => exact absurd here (not_size is takes.1.2.2.1 sizes.2.1)
      | insurance =>
        have gained : marketAt call.after call.goal.key = { marketAt call.c call.goal.key with
            insurance := (marketAt call.c call.goal.key).insurance + call.amount } := got
        exact of_record rfl gained ⟨rfl, rfl, rfl⟩ here
      | buffer =>
        have gained : marketAt call.after call.goal.key = { marketAt call.c call.goal.key with
            buffer := (marketAt call.c call.goal.key).buffer + call.amount } := got
        exact of_record rfl gained ⟨rfl, rfl, rfl⟩ here
    · exact absurd here (not_size is moves.source.2.1 sizes.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)

open Percolator.Core.Audit.PotPayout in
theorem potPayout_funding (pot : Audit.PotPayout.Pot) : FundingStep pot.op :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨now, -⟩ := Audit.PotPayout.onlyThisPotPays pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := Audit.PotPayout.tokensArrive pot call done
    refine of_keys [call.mkt.key, call.dest.key, call.vault.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · have moved : marketAt call.after call.mkt.key = pot.take (marketAt call.c call.mkt.key) call.amount := now
      refine of_record rfl moved ?_ here
      cases pot <;> exact ⟨rfl, rfl, rfl⟩
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_funding : FundingStep IxOp.closeMarket :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid, -, only⟩ := market_closed call done
    refine of_keys [call.mkt.key, call.dest.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · have size := (gone call done _ closed.2.1 closed.2.2).1
      intro still
      change (call.after.acctOrEmpty k).data.size = _ at still
      rw [here] at still
      exact absurd (size.symm.trans still) (by decide)
    · rw [List.mem_singleton.mp m]
      exact .data (congrArg (·.data) paid)

/-! ### Clearing a dead position -/

theorem clear_funding : FundingStep IxOp.clearDeadLeg :=
  of_within Percolator.Core.itself fun d ok sane dex k is => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have happened : r.Happened := ⟨ok, sane _⟩
    have isPfl := Proofs.ClearPosition.is_portfolio r ok
    obtain ⟨⟨l, -, -, theirs⟩, market, -, -, -, rest, -⟩ := Proofs.ClearPosition.closesOnePosition r happened
    by_cases mine : k ∈ [r.mkt.key, r.pfl.key]
    · rcases List.mem_cons.mp mine with first | second
      · refine of_record (a := r.m) (b := r.m') rfl rfl ?_ first
        rw [theirs.1]
        exact ⟨rfl, rfl, rfl⟩
      · exact absurd (List.mem_singleton.mp second) (not_size is isPfl.2.1 sizes.2.1)
    · exact .account (r.after_of_onlyChanges ok rest mine)

/-! ### The refresh and mode 0 -/

theorem portfolio_within {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (sane : ∀ dex, Sane r.c r.pid dex) {dex k : Pubkey} (is : MarketOf r.c r.pid dex k) : Within r.c r.after k := by
  have happ : r.Happened := ⟨ok, sane _⟩
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  refine of_keys (r.portfolio.key :: r.markets.map (·.key))
    (fun x out => r.after_of_onlyChanges ok only out) fun m => ?_
  rcases List.mem_cons.mp m with first | listed
  · exact absurd first (not_size is whole.2.1.2.1 sizes.2.1)
  obtain ⟨l, inside, here⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
  have shape : Same (r.m l) (marketAt r.after l.market) := by
    by_cases broke : r.Broke l
    · have close : r.isClose := which.resolve_left fun refresh =>
        Proofs.PortfolioMoney.brokeIsRefused r refresh happ l inside broke
      obtain ⟨moved, -⟩ := Proofs.PortfolioMoney.othersInTheMarket r close happ l inside broke
      unfold OnlyMoneyAndSides at moved
      rw [moved]
      exact ⟨rfl, rfl, rfl⟩
    · have moved := ((Proofs.PortfolioThen.positionsStay r which happ).1 l inside broke).1
      unfold OnlyMoneyMoved at moved
      rw [moved]
      exact ⟨rfl, rfl, rfl⟩
  rw [← here]
  exact fun _ => .inl shape

theorem refresh_funding : FundingStep IxOp.refreshLeg :=
  of_within Percolator.Core.itself fun d ok sane dex k is => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_within r (.inl rfl) ok sane is

theorem liquidate_funding : FundingStep IxOp.liquidate :=
  of_within Percolator.Core.itself fun d ok sane dex k is => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_within r (.inr rfl) ok sane is

/-! ### Trades and takeovers -/

open Percolator.Core.Proofs.TradeDone in
/-- **Op 11 and 23.** -/
theorem trade {d : TradeText.Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {dex k : Pubkey} (is : MarketOf d.before d.pid dex k) : Within d.before d.after k := by
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    intro _
    have moves := TradeDone.premiumMoves done sane f mem
    dsimp only at moves
    split at moves
    · exact .inl moves
    · obtain ⟨-, slot, owed⟩ := moves
      refine .inr ⟨slot, ?_⟩
      change (Funding.owed (f.m d.after)).natAbs ≤ (Funding.owedAt (f.m d.before) d.before.slot.toNat).natAbs
      rw [owed]
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
  · have notOne : ∀ p, PortfolioOf d.before d.pid d.dex p → k ≠ p := fun p was e =>
      absurd (was.2.1.symm.trans (e ▸ is.2.1)) (by decide)
    exact .account (kept done (.inl is.1) (notOne _ done.records.1) (notOne _ done.records.2) traded)

open Percolator.Core.Proofs.TakeoverDone Percolator.Core.Proofs.TradeDone in
/-- **Op 15.** The hand-over is no trade: it is at the mark, so it moves no premium. -/
theorem takeover {h : TakeoverText.Hit} (done : TakeoverDone.Done h) (sane : Sane h.before h.pid h.dex)
    {dex k : Pubkey} (is : MarketOf h.before h.pid dex k) : Within h.before h.after k := by
  by_cases here : k = h.market
  · subst here
    obtain ⟨gains, other, o, b, f⟩ := TakeoverDone.filled done sane
    refine of_record rfl f.market.2 ?_ rfl
    rw [marketWith_kept (market_kept done sane f)]
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨gains, other, m', x', y', p', q', -, -, -, -, -, -, -, rest⟩ := done.calculation
    have notOne : ∀ p, PortfolioOf h.before h.pid h.dex p → k ≠ p := fun p was e =>
      absurd (was.2.1.symm.trans (e ▸ is.2.1)) (by decide)
    refine .account (rest k ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨here, notOne _ done.records.1, notOne _ done.records.2.1⟩

theorem of_trades {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (shows : ∀ d : Attempt run op 0, d.ok → TradeAttempts.Trades d) : FundingStep op :=
  of_within routed fun d ok sane dex k is => by
    obtain ⟨home, -, there⟩ := shows d ok
    obtain ⟨t, matcher, same, isTrade⟩ := there (sane home)
    obtain ⟨still, done, -⟩ := isTrade.over ok
    rw [still.1]
    exact trade done (sane _) is

theorem of_takes {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (shows : ∀ d : Attempt run op 0, d.ok → TradeAttempts.Takes d) : FundingStep op :=
  of_within routed fun d ok sane dex k is => by
    obtain ⟨home, -, there⟩ := shows d ok
    obtain ⟨h, same, isTakeover⟩ := there (sane home)
    obtain ⟨still, done, -⟩ := isTakeover.over ok
    rw [still.1]
    exact takeover done (sane _) is

/-- A new row of the table makes this fail until it has its own. -/
theorem steps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, FundingStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_funding
    | exact createMarket_funding
    | exact price_funding
    | exact newPfl_funding
    | exact deposit_funding .portfolio
    | exact withdraw_funding
    | exact deposit_funding .insurance
    | exact potPayout_funding .insurance
    | exact refresh_funding
    | exact of_trades Percolator.Core.itself TradeSignedAttempts.trades
    | exact liquidate_funding
    | exact clear_funding
    | exact windDown_funding
    | exact of_takes Percolator.Core.itself TakeoverAttempts.takes
    | exact resolve_funding
    | exact claim_funding
    | exact closePortfolio_funding
    | exact potPayout_funding .reward
    | exact matcher_funding
    | exact of_trades Percolator.Core.itself TradeWithMatcherAttempts.trades
    | exact deposit_funding .buffer
    | exact potPayout_funding .buffer
    | exact closeMarket_funding

/-- One step of the program. Only a price update can do anything else. -/
theorem step {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {e : TxEntry} (next : Next dep dex c e c')
    (is : MarketOf c dep.progId dex k) (now : MarketOf c' dep.progId dex k) :
    Within c c' k ∨ ∃ metas sg data calls, e = .ours metas sg data calls ∧
      byteArrayRead data 0 = IxOp.updateOracle := by
  obtain ⟨reached, -, one⟩ := next
  have sane := (reached_sane opsStep reached).2
  have numbered := reached_numbered opsStep reached
  cases e with
  | other p => exact .inl (.data ((quiet_other reached.2.1 one).data k is.1 now.1))
  | ours metas sg data calls =>
    have saneAfter := (opsStep dep c c' metas sg data calls reached numbered sane one).2 dex
    have entry : dep.entrypoint = Percolator.Core.program := reached.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    obtain ⟨run, routed, each⟩ := steps _ listed
    have all := Pays.of_call routed (Q := fun b => b = c' → Within c b k ∨
        byteArrayRead data 0 = IxOp.updateOracle) entry rfl one
      (fun d ok pid start _ _ done => by
        have within := each d ok (fun x => pid ▸ start ▸ sane x) dex k (pid ▸ start ▸ is)
        -- a market keeps its SOL, so the end of the transaction keeps it
        have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
          refine d.after_acct ok (.inl ?_)
          rw [done]
          exact saneAfter.2.2.2 k (.inr (.inl now))
        unfold Within marketAt at within ⊢
        rw [← eq, ← start]
        exact within) rfl
    exact all.imp_right fun price => ⟨metas, sg, data, calls, rfl, price⟩

end Percolator.Core.Proofs.FundingRows

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.FundingRows."
