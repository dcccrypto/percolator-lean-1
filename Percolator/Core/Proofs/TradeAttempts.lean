import Percolator.Core.Proofs.ApartTrade
import Percolator.Core.Proofs.BankruptcyBufferStep
import Percolator.Core.Proofs.CoveredTrade
import Percolator.Core.Proofs.GainsTrade
import Percolator.Core.Proofs.CrossMarginTotalStep
import Percolator.Core.Proofs.LendTrade
import Percolator.Core.Proofs.LentTrade
import Percolator.Core.Proofs.MarketTrade
import Percolator.Core.Proofs.OwnerOnlyStep
import Percolator.Core.Proofs.SettlesStep
import Percolator.Core.Proofs.TakeoverHeadline
import Percolator.Core.Proofs.TakeoverLent
import Percolator.Core.Proofs.TradeLock
import Percolator.Core.Proofs.TradePays
import Percolator.Core.Proofs.TradeShows

/-!
# The rows of Op 11, 23 and 15, from `Trades` and `Takes`

`LaterRows` has one field for each table after the first three (those are `FirstRows` in `TradeShows.lean`). A handler
that shows `Trades` or `Takes` for every accepted call has all of them.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline (LossesFit)
open Percolator.Core.Audit.NoRugText (backed paid lost)
open Percolator.Core.Proofs.Never (GrowthAllowed GrowthOpStep Statuses)
open Percolator.Core.Proofs.OtherDexes (OthersStay)

variable {run : Ptr → SolanaM Unit} {op : UInt8}

/-- A trader consented, so is not `p`: `p`'s owner did not sign, and no matcher speaks for `p`. Op 11 calls no
program, so there a matcher cannot consent. -/
private theorem not_trader {d : Attempt run op 0} {p q : Pubkey} (unsigned : (portfolioAt d.c p).owner ∉ d.sg)
    (alone : op = IxOp.tradeWithMatcher → (portfolioAt d.c p).matcherCtx = Pubkey.zero)
    (silent : op ≠ IxOp.tradeWithMatcher → d.calls = [])
    (consent : Audit.Never.Consented d.c q (entryOf d)) : p ≠ q := by
  rintro rfl
  obtain ⟨metas, sg, data, calls, same, who⟩ := consent
  cases same
  rcases who with signed | ⟨has, call, made, -⟩
  · exact unsigned signed
  · by_cases matched : op = IxOp.tradeWithMatcher
    · exact has (alone matched)
    · rw [silent matched] at made
      cases made

/-! ### Rows that know a sane DEX only of the records they speak of -/

/-- What such a call does to the records of one DEX. -/
structure Inside (d : Attempt run op 0) (dex : Pubkey) : Prop where
  bankruptcyBuffer : ∀ k metas, MarketOf d.c d.pid dex k → BankruptcyBuffer.Falls d.c d.committed d.pid dex k metas
  crossMarginTotal : ∀ k, MarketOf d.c d.pid dex k → CrossMarginTotal.Stays d.sg d.c d.committed k
  pays : ∀ k, MarketOf d.c d.pid dex k → owedBy d.committed d.pid dex k < owedBy d.c d.pid dex k →
    Pays.Payee d.c d.pid dex k d.metas d.sg
  mine : ∀ p, PortfolioOf d.c d.pid dex p → OwnerOnly.Mine d.pid dex p d.c d.committed
  lock : ∀ p, PortfolioOf d.c d.pid dex p → Lock.Holds d.c d.committed p
  settles : ∀ p, PortfolioOf d.c d.pid dex p → NoRug.Settles d.c d.committed p
  gains : ∀ k ps, MarketOf d.c d.pid dex k → ps.Nodup → (∀ p ∈ ps, PortfolioOf d.c d.pid dex p) →
    Audit.NoRugText.backed d.c k ps ≤ Audit.NoRugText.backed d.committed k ps +
      (ps.map fun p => Audit.NoRugText.paid d.c d.committed k p + Audit.NoRugText.lost d.c d.committed k p).sum
  left : ∀ p, PortfolioOf d.c d.pid dex p → Untouch.Stranger op d.c p d.metas d.sg → Untouch.Left d.c d.committed p

/-- In every other DEX nothing changes. -/
private theorem other {d : Attempt run op 0} (ok : d.ok) {home dex : Pubkey} (others : OthersStay d.c d.after d.pid home)
    (ne : dex ≠ home) (sane : Sane d.c d.pid dex) : Inside d dex := by
  have same : ∀ k, MarketOf d.c d.pid dex k ∨ PortfolioOf d.c d.pid dex k →
      d.committed.acctOrEmpty k = d.c.acctOrEmpty k := fun k is => by
    have eq := others dex k ne (.inl (is.imp id .inl))
    refine (Pays.committed_after ok ?_).trans eq
    rw [eq]
    rcases is with h | h
    · rw [h.2.1]
      decide
    · rw [h.2.1]
      decide
  refine ⟨fun k _ is => ?_, fun k is => ?_, fun k is falls => ?_, fun p is => ?_, fun p is => ?_, fun p is => ?_,
    fun k ps market once are => ?_, fun p is _ => ?_⟩
  · exact .data (congrArg (·.data) (same k (.inl is)))
  · exact .data (congrArg (·.data) (same k (.inl is)))
  · have eq := same k (.inl is)
    rw [Pays.owed_same (congrArg (·.data) eq) (congrArg (·.owner) eq)] at falls
    exact absurd falls (Nat.lt_irrefl _)
  · exact .account is (same p (.inr is))
  · refine Lock.of_positions sane is ?_
    unfold positions
    rw [same p (.inr is)]
  · refine NoRug.settles_of_positions sane is ?_
    unfold positions
    rw [same p (.inr is)]
  · refine NoRug.backed_of_funds sane market once are ?_
    unfold marketAt
    rw [same k (.inl market)]
    exact Nat.min_le_right _ _
  · exact Untouch.same_data (congrArg (·.data) (same p (.inr is)))

theorem Trades.inside {d : Attempt run op 0} (shows : Trades d) (ok : d.ok)
    (silent : op ≠ IxOp.tradeWithMatcher → d.calls = []) (dex : Pubkey)
    (sane : Sane d.c d.pid dex) : Inside d dex := by
  obtain ⟨home, others, there⟩ := shows
  by_cases here : dex = home
  rotate_left
  · exact other ok others here sane
  subst here
  obtain ⟨t, matcher, same, is⟩ := there sane
  subst same
  obtain ⟨-, done, signed⟩ := is.over ok
  have strange : ∀ p, Untouch.Stranger op d.c p d.metas d.sg → p ≠ t.a ∧ p ≠ t.b := fun p stranger =>
    ⟨not_trader stranger.1 stranger.2.1 silent signed.consent.1,
      not_trader stranger.1 stranger.2.1 silent signed.consent.2⟩
  refine ⟨fun k _ is => BankruptcyBuffer.trade done is, fun k is => CrossMarginTotal.trade done is,
      fun k is falls => ?_,
    fun p is => OwnerOnly.trade done is, fun p is => ?_, fun p is => NoRug.trade_settles done sane is,
    fun k ps market once are => NoRug.trade_gains done sane market once are, fun p is stranger => ?_⟩
  · obtain ⟨p, one, isP, held⟩ := TradeDone.paysOnlyItsOwn done is falls
    obtain ⟨metas, sg, data, calls, entry, a, b⟩ := signed.named
    cases entry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · obtain ⟨m, mem, key⟩ := a
      exact .inl ⟨m, mem, key ▸ isP, key ▸ held⟩
    · obtain ⟨m, mem, key⟩ := b
      exact .inl ⟨m, mem, key ▸ isP, key ▸ held⟩
  · by_cases one : p = t.a ∨ p = t.b
    · exact TradeDone.lockStaysWithUnits done sane one
    · exact Lock.of_positions sane is
        (TradeDone.untouched done is (fun e => one (.inl e)) fun e => one (.inr e)).1
  · exact TradeDone.untouched done is (strange p stranger).1 (strange p stranger).2

theorem Takes.inside {d : Attempt run op 0} (shows : Takes d) (ok : d.ok) (dex : Pubkey)
    (sane : Sane d.c d.pid dex) : Inside d dex := by
  obtain ⟨home, others, there⟩ := shows
  by_cases here : dex = home
  rotate_left
  · exact other ok others here sane
  subst here
  obtain ⟨h, same, is⟩ := there sane
  obtain ⟨-, done, signed⟩ := is.over ok
  have pays := fun k => TakeoverDone.paysOnlyItsOwn (dex := dex) (k := k) done sane
  have lock := fun p => TakeoverDone.lockStaysWithUnits (dex := dex) (p := p) done sane
  have left := fun p => TakeoverDone.untouched_signed (dex := dex) (p := p) done signed sane
  exact {
    bankruptcyBuffer := fun k _ is => BankruptcyBuffer.takeover done is
    crossMarginTotal := fun k is => CrossMarginTotal.takeover done is
    pays := fun k is falls => (pays k is falls).elim
    mine := fun p is => OwnerOnly.takeover done is
    lock := lock
    settles := fun p is => NoRug.takeover_settles done sane is
    gains := fun k ps market once are => NoRug.takeover_gains done sane market once are
    left := fun p is stranger => left p is stranger.1 stranger.2.2 }

/-! ### Rows that know every DEX to be sane -/

/-- What such a call does as a whole. -/
structure Whole (d : Attempt run op 0) : Prop where
  still : d.after = d.committed
  lend : ∀ dex k, MarketOf d.c d.pid dex k → Lend.Within d.c d.committed k
  market : Statuses d.c d.pid → ∀ k, MarketEach.Last d.c d.committed d.pid k
  apart : Apart.OneDex d.pid d.c d.committed ∧ Apart.TokensStay d.c d.committed
  lent : ∀ dex k, LossesFit d.c d.pid dex k → Lent.Owes d.c d.pid dex k → Lent.Owes d.committed d.pid dex k
  growth : GrowthAllowed d.pid d.c d.committed (entryOf d)

theorem Trades.whole {d : Attempt run op 0} (shows : Trades d) (ok : d.ok) (sane : ∀ x, Sane d.c d.pid x) :
    Whole d := by
  obtain ⟨dex, -, there⟩ := shows
  obtain ⟨t, matcher, -, is⟩ := there (sane dex)
  obtain ⟨still, done, signed⟩ := is.over ok
  exact ⟨still.1, fun x k is => Lend.trade done (sane _) is, fun statuses k => MarketEach.trade done statuses k,
    Apart.trade done, fun x k fits owes => TradeDone.lentCrossMarginBufferComesBack done (sane _) fits owes,
    TradeDone.growth done signed.consent.1 signed.consent.2⟩

theorem Takes.whole {d : Attempt run op 0} (shows : Takes d) (ok : d.ok) (sane : ∀ x, Sane d.c d.pid x) :
    Whole d := by
  obtain ⟨dex, -, there⟩ := shows
  obtain ⟨h, -, is⟩ := there (sane dex)
  obtain ⟨still, done, signed⟩ := is.over ok
  exact ⟨still.1, fun x k is => Lend.takeover done is, fun statuses k => MarketEach.takeover done statuses k,
    Apart.takeover done, fun x k fits owes => TakeoverDone.lentCrossMarginBufferComesBack done (sane _) fits owes,
    TakeoverDone.growth done (sane _) (TakeoverDone.consented signed)⟩

/-! ### Headline 1a: nobody takes what is covered -/

/-- **Op 11 and 23**, whatever is covered. -/
theorem trade_quiet (shows : ∀ d : Attempt run op 0, d.ok → Trades d) (d : Attempt run op 0) (ok : d.ok)
    (dex p : Pubkey) (sane : Sane d.c d.pid dex) (isP : PortfolioOf d.c d.pid dex p)
    (unsigned : (portfolioAt d.c p).owner ∉ d.sg)
    (alone : op = IxOp.tradeWithMatcher → (portfolioAt d.c p).matcherCtx = Pubkey.zero)
    (silent : op ≠ IxOp.tradeWithMatcher → d.calls = []) : Covered.Stays d.c d.after p := by
  obtain ⟨home, others, there⟩ := shows d ok
  by_cases here : dex = home
  · subst here
    obtain ⟨t, matcher, -, is⟩ := there sane
    have consent := is.signed.consent
    rw [is.before] at consent
    have notA := not_trader unsigned alone silent consent.1
    have notB := not_trader unsigned alone silent consent.2
    rw [← is.before] at isP ⊢
    rw [← is.pid] at isP
    rw [← is.after]
    exact Covered.trade is.done isP notA notB
  · exact .account (others dex p here (.inl (.inr (.inl isP))))

/-- **Op 15.** -/
theorem takeover_covered (shows : ∀ d : Attempt run op 0, d.ok → Takes d) (d : Attempt run op 0) (ok : d.ok) :
    Covered.Keeps d :=
  fun dex p sane isP alone free covered => by
    obtain ⟨home, others, there⟩ := shows d ok
    by_cases here : dex = home
    · subst here
      obtain ⟨h, -, is⟩ := there sane
      have signed : (portfolioAt h.before h.taker).owner ∈ d.sg := by
        obtain ⟨metas, sg, data, calls, same, who, -⟩ := is.signed.named
        cases same
        exact who
      rw [← is.before] at sane isP alone free covered ⊢
      rw [← is.pid] at sane isP
      rw [← is.after]
      exact Covered.takeover is.done signed sane isP alone.1 free covered
    · exact .account (others dex p here (.inl (.inr (.inl isP))))

/-! ### All rows -/

/-- One field for each table that comes after the first three. Two tables want `⟨run, routed, rows.covered⟩` and
    `⟨run, routed, rows.lend⟩`. -/
structure LaterRows (run : Ptr → SolanaM Unit) (op : UInt8) : Prop where
  apart : Apart.ApartOpStep op
  bankruptcyBuffer : BankruptcyBuffer.BankruptcyBufferOpStep op
  covered : ∀ d : Attempt run op 0, d.ok → Covered.Keeps d
  growth : GrowthOpStep op
  crossMarginTotal : CrossMarginTotal.CrossMarginTotalOpStep op
  lend : ∀ d : Attempt run op 0, d.ok → Lend.Keeps d
  lent : Lent.LentOpStep op
  lock : Lock.LockOpStep op
  market : Never.MarketOpStep op
  ownerOnly : OwnerOnly.OwnerOnlyOpStep op
  pays : Pays.PaysOpStep op
  untouched : Untouch.UntouchedOpStep op
  settles : NoRug.SettlesOpStep op
  gains : NoRug.GainsOpStep op

private theorem later (routed : Attempt.Routes Percolator.Core.program op run)
    (inside : ∀ d : Attempt run op 0, d.ok → ∀ dex, Sane d.c d.pid dex → Inside d dex)
    (whole : ∀ d : Attempt run op 0, d.ok → (∀ x, Sane d.c d.pid x) → Whole d)
    (covered : ∀ d : Attempt run op 0, d.ok → Covered.Keeps d) : LaterRows run op where
  apart := Apart.of_each routed fun d ok sane => (whole d ok sane).still ▸ (whole d ok sane).apart
  bankruptcyBuffer := BankruptcyBuffer.of_handler routed fun d ok dex k sane is _ => (inside d ok dex
      sane).bankruptcyBuffer k _ is
  covered := covered
  growth := fun _ _ _ _ _ _ _ reached _ sane byte step dex p =>
    Never.of_handler_calls routed (Q := fun a b => GrowthAllowed _ a b _) reached byte step
      (fun d ok pid same entry => by
        have grows := (whole d ok fun x => pid ▸ same ▸ sane x).growth
        unfold entryOf at grows
        rwa [entry, pid] at grows) dex p
  crossMarginTotal := CrossMarginTotal.of_handler routed fun d ok dex k sane is => (inside d ok dex
      sane).crossMarginTotal k is
  lend := fun d ok sane dex k is => .inl ((whole d ok sane).still ▸ (whole d ok sane).lend dex k is)
  lent := Lent.of_handler routed fun d ok dex k sane _ fits owes =>
    (whole d ok sane).still ▸ (whole d ok sane).lent dex k fits owes
  lock := Lock.of_handler routed fun d ok dex p sane is => (inside d ok dex sane).lock p is
  market := MarketEach.of_each routed fun d ok sane statuses k =>
    (whole d ok sane).still ▸ (whole d ok sane).market statuses k
  ownerOnly := OwnerOnly.of_handler routed fun d ok dex p sane is _ => (inside d ok dex sane).mine p is
  pays := Pays.of_handler routed fun d ok dex k sane is falls => (inside d ok dex sane).pays k is falls
  settles := NoRug.settles_of_handler routed fun d ok dex p sane is => (inside d ok dex sane).settles p is
  gains := fun dep dex k ps c c' metas sg data calls entry sane byte step market open_ once are live _ => by
    refine Pays.of_call routed (Q := fun b => backed c k ps ≤ backed b k ps +
      (ps.map fun p => paid c b k p + lost c b k p).sum) entry byte step (fun d ok pid same _ _ => ?_)
    subst same
    rw [← pid] at market are sane
    exact (inside d ok dex (sane dex)).gains k ps market once are
  untouched := Untouch.of_handler routed fun d ok dex p sane is stranger => (inside d ok dex sane).left p is stranger

/-- **Op 11 and 23.** -/
theorem LaterRows.trades (routed : Attempt.Routes Percolator.Core.program op run)
    (shows : ∀ d : Attempt run op 0, d.ok → Trades d)
    (silent : ∀ d : Attempt run op 0, d.ok → op ≠ IxOp.tradeWithMatcher → d.calls = []) : LaterRows run op :=
  later routed (fun d ok => (shows d ok).inside ok (silent d ok)) (fun d ok => (shows d ok).whole ok)
    fun d ok dex p sane isP alone _ _ => trade_quiet shows d ok dex p sane isP alone.1 alone.2 (silent d ok)

/-- **Op 15.** -/
theorem LaterRows.takes (routed : Attempt.Routes Percolator.Core.program op run)
    (shows : ∀ d : Attempt run op 0, d.ok → Takes d) : LaterRows run op :=
  later routed (fun d ok => (shows d ok).inside ok) (fun d ok => (shows d ok).whole ok) (takeover_covered shows)

end Percolator.Core.Proofs.TradeAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeAttempts."
