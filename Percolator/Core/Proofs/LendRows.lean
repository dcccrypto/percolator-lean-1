import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.MarketRows
import Percolator.Core.Proofs.CoveredStays
import Percolator.Core.Proofs.PaysStep

/-!
# Never 7 and 8, for every row of the table: a market lends only up to its limit, and its prices move only in Op 4

Only the refresh and mode 0 lend: they pay a gain only when the market's funds, which count no more of the cross-margin
buffer than the limit leaves, cover all gains. Every other row leaves what is lent or repays it. Only the price row
changes the price, its slot or an index (`PricesStay`). The table and the sentences are in `RowTables.lean`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lend

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

/-- What a market has lent. -/
def lent (c : Chain) (k : Pubkey) : Nat := (marketAt c k).crossMarginLent.toNat
def limitOf (m : Rec.Market) : Nat :=
  min (m.crossMarginBuffer.toNat + m.crossMarginLent.toNat) Positions.most * m.maxFrontBps.toNat / BPS_DEN.toNat
/-- What is lent did not grow, or is within the limit. -/
def Lends (c c' : Chain) (k : Pubkey) : Prop := lent c k < lent c' k → lent c' k ≤ limitOf (marketAt c' k)

/-- The price, its slot and both indices are the same. -/
def SamePrices (m m' : Rec.Market) : Prop :=
  m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.kLong = m.kLong ∧ m'.kShort = m.kShort
/-- The three words of the premium are as before. -/
def SamePremium (m m' : Rec.Market) : Prop :=
  m'.premiumEwma = m.premiumEwma ∧ m'.premiumSlot = m.premiumSlot ∧ m'.fundingOwed = m.fundingOwed
/-- The premium is as before, or it was set in the slot `slot`, and what was owed until then was written down (or
    dropped). -/
def Stamped (m m' : Rec.Market) (slot : Nat) : Prop := SamePremium m m' ∨
  (m'.premiumSlot.toNat = slot ∧
    (Audit.Funding.owed m' = 0 ∨ Audit.Funding.owed m' = Audit.Funding.owedAt m slot))
/-- A market that is still there has the same prices, and its premium is stamped. -/
def PricesStay (c c' : Chain) (k : Pubkey) : Prop := (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat →
  SamePrices (marketAt c k) (marketAt c' k) ∧ Stamped (marketAt c k) (marketAt c' k) c.slot.toNat
def Within (c c' : Chain) (k : Pubkey) : Prop := Lends c c' k ∧ PricesStay c c' k
/-- What only a price update may do. -/
def Signed (op : UInt8) (sg : List Pubkey) (m : Rec.Market) : Prop :=
  op = IxOp.updateOracle ∧ m.oracleAuth ∈ sg ∧ m.status = STATUS_ACTIVE

/-- What one attempt shows about every market. -/
def Keeps {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop :=
  (∀ dex, Sane d.c d.pid dex) → ∀ dex k, MarketOf d.c d.pid dex k →
    Within d.c d.after k ∨ (Lends d.c d.after k ∧ Signed op d.sg (marketAt d.c k))

def LendStep (op : UInt8) : Prop := ∃ run : Ptr → SolanaM Unit,
  Attempt.Routes Percolator.Core.program op run ∧ ∀ d : Attempt run op 0, d.ok → Keeps d

theorem Lends.le {c c' : Chain} {k : Pubkey} (le : lent c' k ≤ lent c k) : Lends c c' k :=
  fun grew => absurd grew (Nat.not_lt.mpr le)

theorem Within.data {c c' : Chain} {k : Pubkey} (same : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    Within c c' k := by
  have view : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [same]
  exact ⟨.le (Nat.le_of_eq (by unfold lent; rw [view])), fun _ => view ▸ ⟨⟨rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, rfl, rfl⟩⟩⟩

theorem Within.account {c c' : Chain} {k : Pubkey} (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Within c c' k :=
  .data (congrArg (·.data) same)

theorem of_keys {c c' : Chain} {k : Pubkey} (keys : List Pubkey)
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) (each : k ∈ keys → Within c c' k) : Within c c' k := by
  by_cases mine : k ∈ keys
  · exact each mine
  · exact .account (rest k mine)

/-- A market is no account of another size. -/
theorem not_size {c : Chain} {pid dex k x : Pubkey} {n : Nat} (was : MarketOf c pid dex k)
    (size : (c.acctOrEmpty x).data.size = n) (other : n ≠ Rec.Market.size.toNat) : k ≠ x := fun same =>
  other (size.symm.trans (same ▸ was.2.1))

private theorem sizes : (165 : Nat) ≠ Rec.Market.size.toNat ∧
    Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat ∧ Rec.Dex.size.toNat ≠ Rec.Market.size.toNat := by decide

theorem of_within {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → ∀ dex k, MarketOf d.c d.pid dex k →
      Within d.c d.after k) : LendStep op :=
  ⟨run, routed, fun d ok sane dex k is => .inl (each d ok sane dex k is)⟩

/-! ### Rows that change no market -/

theorem initDex_lend : LendStep IxOp.initDex :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done k with same | ⟨before, -⟩
    · exact .account same
    · exact absurd is.2.1 before.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_lend : LendStep IxOp.createMarket :=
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
theorem newPfl_lend : LendStep IxOp.initPortfolio :=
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
theorem matcher_lend : LendStep IxOp.setPortfolioMatcher :=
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
theorem withdraw_lend : LendStep IxOp.withdrawCollateral :=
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
theorem closePortfolio_lend : LendStep IxOp.closeAccount :=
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

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied_lend : LendStep IxOp.closeEmptied :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (CloseEmptiedText.onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := CloseEmptiedText.closed call done
    refine of_keys [call.pfl.key, call.taker.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · exact absurd here (not_size is old.2.2.1 sizes.2.1)
    · rw [List.mem_singleton.mp m]
      exact .data (congrArg (·.data) paid)

/-! ### Rows that change one market -/

/-- The market's record afterwards lends no more. -/
theorem of_record {c c' : Chain} {k x : Pubkey} {a b : Rec.Market} (before : marketAt c x = a)
    (after : marketAt c' x = b) (le : b.crossMarginLent.toNat ≤ a.crossMarginLent.toNat) (prices : SamePrices a b)
    (premium : SamePremium a b) (here : k = x) : Within c c' k := by
  refine ⟨.le ?_, fun _ => ?_⟩
  · unfold lent
    rw [here, before, after]
    exact le
  · rw [here, before, after]
    exact ⟨prices, .inl premium⟩

open Percolator.Core.Audit.Cranks in
theorem price_lend : LendStep IxOp.updateOracle :=
  ⟨_, Percolator.Core.itself, fun d ok _ dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, signs, -, active, key⟩ := price_checks call done
    obtain ⟨_, -, now, -, -, only⟩ := price_written call done
    by_cases here : k = call.mkt.key
    · refine .inr ⟨.le (Nat.le_of_eq ?_), rfl, ?_, ?_⟩
      · change (marketAt call.after k).crossMarginLent.toNat = (marketAt call.c k).crossMarginLent.toNat
        rw [here, show marketAt call.after call.mkt.key = call.mkt.after from rfl, now]
        rfl
      · change (marketAt call.c k).oracleAuth ∈ call.sg
        rw [here, show marketAt call.c call.mkt.key = call.mkt.before from rfl, key]
        exact signs
      · change (marketAt call.c k).status = STATUS_ACTIVE
        rw [here]
        exact active
    · exact .inl (.account (call.after_of_onlyChanges done only fun m => here (List.mem_singleton.mp m)))⟩

open Percolator.Core.Audit.Cranks in
theorem windDown_lend : LendStep IxOp.startWindDown :=
  of_within Percolator.Core.itself fun d ok _ dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, -, only⟩ := windDown_effect call done
    refine of_keys [call.mkt.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    refine of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl ?_ ?_ ?_ (List.mem_singleton.mp m)
    · rw [now]
      exact Nat.le_refl _
    · rw [now]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [now]
      exact ⟨rfl, rfl, rfl⟩

open Percolator.Core.Audit.Resolve in
theorem settled_premium (m : Rec.Market) : SamePremium m (settled m) := by
  unfold settled Percolator.Core.Audit.Resolve.handOn SamePremium
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

open Percolator.Core.Audit.Resolve in
theorem settled_lent (m : Rec.Market) : (settled m).crossMarginLent = m.crossMarginLent ∧ SamePrices m (settled m) := by
  unfold settled Percolator.Core.Audit.Resolve.handOn
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open Percolator.Core.Audit.Resolve in
theorem resolve_lend : LendStep IxOp.resolveMarket :=
  of_within Percolator.Core.itself fun d ok _ dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, -, only⟩ := resolve_effect call done
    refine of_keys [call.mkt.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    refine of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl ?_ ?_ ?_ (List.mem_singleton.mp m)
    · rw [now, (settled_lent _).1]
      exact Nat.zero_le _
    · rw [now]
      exact (settled_lent call.resolved).2
    · rw [now]
      exact settled_premium call.resolved

open Percolator.Core.Audit.Resolve in
theorem claim_lend : LendStep IxOp.claimResolved :=
  of_within Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (claim_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨-, now, -, -, -, -, -, -, only⟩ := claim_effect call done
    refine of_keys [call.mkt.key, call.pfl.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · refine of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl ?_ ?_ ?_ here
      · rw [now, (settled_lent _).1]
        exact Nat.le_refl _
      · rw [now]
        exact (settled_lent call.paid).2
      · rw [now]
        exact settled_premium call.paid
    · exact absurd (List.mem_singleton.mp m) (not_size is old.2.2.1 sizes.2.1)

theorem deposit_lend (kind : Audit.PayIn.Goal) :
    LendStep kind.op :=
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
      | crossMarginBuffer =>
        have gained : marketAt call.after call.goal.key = { marketAt call.c call.goal.key with
            crossMarginBuffer := (marketAt call.c call.goal.key).crossMarginBuffer + call.amount } := got
        exact of_record rfl gained (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ here
      | bankruptcyBuffer =>
        have gained : marketAt call.after call.goal.key = { marketAt call.c call.goal.key with
            bankruptcyBuffer := (marketAt call.c call.goal.key).bankruptcyBuffer + call.amount } := got
        exact of_record rfl gained (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ here
    · exact absurd here (not_size is moves.source.2.1 sizes.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)

open Percolator.Core.Audit.PotPayout in
theorem potPayout_lend (pot : Audit.PotPayout.Pot) : LendStep pot.op :=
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
      refine of_record rfl moved ?_ ?_ ?_ here
      · cases pot <;> exact Nat.le_refl _
      · cases pot <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · cases pot <;> exact ⟨rfl, rfl, rfl⟩
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_lend : LendStep IxOp.closeMarket :=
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
      refine ⟨.le ?_, fun still => ?_⟩
      rotate_left
      · rw [here] at still
        exact absurd (size.symm.trans still) (by decide)
      have empty : (call.after.acctOrEmpty call.mkt.key).data = ByteArray.empty := ByteArray.size_eq_zero_iff.mp size
      have zero : lent call.after call.mkt.key = 0 := by
        unfold lent marketAt
        rw [empty]
        rfl
      change lent call.after k ≤ lent call.c k
      rw [here, zero]
      exact Nat.zero_le _
    · rw [List.mem_singleton.mp m]
      exact .data (congrArg (·.data) paid)

/-! ### Clearing a dead position -/

theorem clear_lend : LendStep IxOp.clearDeadLeg :=
  of_within Percolator.Core.itself fun d ok sane dex k is => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have happened : r.Happened := ⟨ok, sane _⟩
    have isPfl := Proofs.ClearPosition.is_portfolio r ok
    obtain ⟨⟨l, -, -, theirs⟩, market, -, -, -, rest, -⟩ := Proofs.ClearPosition.closesOnePosition r happened
    by_cases mine : k ∈ [r.mkt.key, r.pfl.key]
    · rcases List.mem_cons.mp mine with first | second
      · refine of_record (a := r.m) (b := r.m') rfl rfl ?_ ?_ ?_ first
        · rw [theirs.1]
          exact Nat.le_refl _
        · rw [theirs.1]
          exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [theirs.1]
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
  have money := Proofs.PortfolioMoney.marketMoney r which happ l inside
  have shape : (marketAt r.after l.market).maxFrontBps = (r.m l).maxFrontBps ∧
      SamePrices (r.m l) (marketAt r.after l.market) ∧ SamePremium (r.m l) (marketAt r.after l.market) := by
    by_cases goes : r.Goes l
    · have close : r.isClose := goes.elim And.left And.left
      obtain ⟨moved, -⟩ := Proofs.PortfolioMoney.othersInTheMarket r close happ l inside goes
      unfold OnlyMoneyAndSides at moved
      rw [moved]
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · have broke : ¬ r.Broke l := fun broke => goes (.inl ⟨which.resolve_left fun refresh =>
        Proofs.PortfolioMoney.brokeIsRefused r refresh happ l inside broke, broke⟩)
      have moved := ((Proofs.PortfolioThen.positionsStay r which happ).1 l inside broke fun s => goes (.inr s)).1
      unfold OnlyMoneyMoved at moved
      rw [moved]
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  rw [← here]
  obtain ⟨-, crossMarginBuffer, loan, -⟩ := money
  refine ⟨fun grew => ?_, fun _ => ⟨shape.2.1, .inl shape.2.2⟩⟩
  have before : lent r.c l.market = (r.m l).crossMarginLent.toNat := rfl
  have after : lent r.after l.market = (marketAt r.after l.market).crossMarginLent.toNat := rfl
  have view : marketAt r.after l.market = marketAt r.after l.market := rfl
  rw [before, after] at grew
  rw [after, view]
  -- a gain is paid only when the funds cover every gain
  have paid : r.paid l = 0 ∨ r.paid l ≤ funds (r.m l) := by
    unfold PortfolioText.Call.paid Positions.payable funds
    dsimp only
    split
    · exact .inl rfl
    split
    · exact .inr (by omega)
    · exact .inr (by omega)
  have crossMarginBacked : (marketAt r.after l.market).crossMarginBuffer.toNat + (marketAt r.after
      l.market).crossMarginLent.toNat =
      (r.m l).crossMarginBuffer.toNat + (r.m l).crossMarginLent.toNat := by omega
  unfold funds at paid
  unfold limitOf
  rw [shape.1, crossMarginBacked, show BPS_DEN.toNat = 10000 from rfl] at *
  omega

theorem refresh_lend : LendStep IxOp.refreshLeg :=
  of_within Percolator.Core.itself fun d ok sane dex k is => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_within r (.inl rfl) ok sane is

theorem liquidate_lend : LendStep IxOp.liquidate :=
  of_within Percolator.Core.itself fun d ok sane dex k is => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_within r (.inr rfl) ok sane is

end Percolator.Core.Proofs.Lend
