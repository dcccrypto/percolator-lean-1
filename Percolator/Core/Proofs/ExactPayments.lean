import Percolator.Core.Proofs.ExactSteps
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.WithdrawCollateral
import Percolator.Core.Proofs.CreateMarket
import Percolator.Core.Proofs.InitDex

/-! # Payments, creating a DEX and creating a market keep `ExactCounts` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exact
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Resolve (Covered)

/-- An account that was no portfolio with a position and is no record afterwards. -/
theorem Keeps.other {c c' : Chain} {pid dex k : Pubkey} {n : Nat} (before : (c.acctOrEmpty k).data.size = n)
    (small : n ≠ Rec.Portfolio.accountSize.toNat)
    (market : (c'.acctOrEmpty k).data.size ≠ Rec.Market.size.toNat)
    (pfl : (c'.acctOrEmpty k).data.size ≠ Rec.Portfolio.accountSize.toNat) : Keeps c c' pid dex k :=
  .gone (fun is => absurd (before.symm.trans is.2.1) small) market pfl

/-- A token account of a payment: after the transaction it is one still, or it is removed. -/
theorem Keeps.token {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {pid dex k : Pubkey} (before : (d.c.acctOrEmpty k).data.size = 165)
    (now : (d.committed.acctOrEmpty k).data.size = 165) : Keeps d.c d.after pid dex k := by
  have size : (d.after.acctOrEmpty k).data.size = 165 ∨ (d.after.acctOrEmpty k).data.size = 0 := by
    rw [d.after_eq ok]
    exact (InitDex.emptied d.c d.committed k).imp_left fun eq => by rw [eq]; exact now
  refine .other before (by decide) ?_ ?_ <;> rcases size with h | h <;> rw [h] <;> decide

/-- A market whose money changes: the counts and the status stay, and so does what `Covered` reads. -/
theorem Keeps.money {c c' : Chain} {pid dex k : Pubkey} (was : ExactCounts c pid dex) {size : UInt64}
    (old : IsRecord (c.acctOrEmpty k) pid size Rec.Market.marker)
    (new : IsRecord (c'.acctOrEmpty k) pid size Rec.Market.marker) (is : size = Rec.Market.size)
    {crossMarginBuffer bankruptcyBuffer reward : UInt64}
    (now : marketAt c' k = { marketAt c k with
        crossMarginBuffer := crossMarginBuffer, bankruptcyBuffer := bankruptcyBuffer, rewardAccrued := reward }) :
    Keeps c c' pid dex k := by
  subst is
  refine .sameCounts old.2.1 old.2.2.1 old.2.2.2 new.2.2.1 (by rw [now]) (by rw [now]) (by rw [now])
    (by rw [now]) (by rw [now]) fun isM resolved => ?_
  rw [now] at resolved ⊢
  exact was.2 _ isM resolved

open Percolator.Core.Audit.PayIn in
theorem payIn_keeps {kind : Goal} (d : Audit.PayIn.Call kind) (ok : d.ok) (dex : Pubkey)
    (sane : Sane d.c d.pid dex) (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have allowed := Audit.PayIn.onlyIf.1 kind d ok
  obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := allowed
  obtain ⟨got, data, after, legs⟩ := Audit.PayIn.goalGetsIt kind d ok
  obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind d ok
  have moves := Audit.PayIn.tokensArrive kind d ok
  refine of_accounts was sane [d.goal.key, d.source.key, d.vault.key]
    (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · cases kind with
    | portfolio =>
      have gained : Rec.Portfolio.readBytes d.goal.new.data = { Rec.Portfolio.readBytes d.goal.old.data with
          bankrupt := 0,
          capital := (Rec.Portfolio.readBytes d.goal.old.data).capital + d.amount } := got
      have places : ∀ j < 8, positionIn (d.after.acctOrEmpty d.goal.key).data j =
          positionIn (d.c.acctOrEmpty d.goal.key).data j := fun j within => legs rfl j within
      have same : positions d.after d.goal.key = positions d.c d.goal.key := by
        unfold positions
        exact congrArg _ (List.map_congr_left fun j within => places j (List.mem_range.mp within))
      have dex' : (portfolioAt d.after d.goal.key).dex = (portfolioAt d.c d.goal.key).dex := by
        change (Rec.Portfolio.readBytes d.goal.new.data).dex = (Rec.Portfolio.readBytes d.goal.old.data).dex
        rw [gained]
      have old := takes.1
      have shares : ∀ q, SameShares d.c d.after d.goal.key q := fun q f _ => by
        unfold share
        rw [same]
      have full : positions d.after d.goal.key ≠ [] → positions d.c d.goal.key ≠ [] := fun has => same ▸ has
      exact .samePositions old.2.1 old.2.2.1 old.2.2.2 after.1.2.1 after.1.2.2.1 after.1.2.2.2 dex' shares full
    | crossMarginBuffer =>
      have gained : marketAt d.after d.goal.key = { marketAt d.c d.goal.key with
          crossMarginBuffer := (marketAt d.c d.goal.key).crossMarginBuffer + d.amount } := got
      exact .money was takes.1 after.1 rfl gained
    | bankruptcyBuffer =>
      have gained : marketAt d.after d.goal.key = { marketAt d.c d.goal.key with
          bankruptcyBuffer := (marketAt d.c d.goal.key).bankruptcyBuffer + d.amount } := got
      exact .money was takes.1 after.1 rfl gained
  · exact .token ok moves.source.2.1 (moves.sourceBytes.2.1.trans moves.source.2.1)
  · exact .token ok moves.destination.2.1 (moves.destinationBytes.2.1.trans moves.destination.2.1)

open Percolator.Core.Audit.PotPayout in
theorem potPayout_keeps {pot : Pot} (d : Audit.PotPayout.Call pot) (ok : d.ok) (dex : Pubkey)
    (sane : Sane d.c d.pid dex) (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  obtain ⟨-, -, -, -, -, -, -, isMkt, -⟩ := Audit.PotPayout.onlyIf.1 pot d ok
  obtain ⟨now, -, after⟩ := Audit.PotPayout.onlyThisPotPays pot d ok
  obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot d ok
  have moves := Audit.PotPayout.tokensArrive pot d ok
  refine of_accounts was sane [d.mkt.key, d.dest.key, d.vault.key]
    (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · have moved : marketAt d.after d.mkt.key = pot.take (marketAt d.c d.mkt.key) d.amount := now
    cases pot
    all_goals exact .money was isMkt after rfl moved
  · exact .token ok moves.destination.2.1 (moves.destinationBytes.2.1.trans moves.destination.2.1)
  · exact .token ok moves.source.2.1 (moves.sourceBytes.2.1.trans moves.source.2.1)

open Percolator.Core.Audit.Withdraw in
theorem withdraw_keeps (d : Audit.Withdraw.Call) (ok : d.ok) (dex : Pubkey)
    (sane : Sane d.c d.pid dex) (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have p := Withdraw.did ok
  have old := p.isPortfolio
  have new := p.pflAfter ok
  obtain ⟨now, -, legs, -⟩ := Withdraw.yourFreeMoneyPays d ok
  refine of_accounts was sane [d.pfl.key, d.dest.key, d.vault.key]
    (fun k out => d.after_of_onlyChanges ok p.only out) fun k m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · have places : ∀ j < 8, positionIn (d.after.acctOrEmpty d.pfl.key).data j =
        positionIn (d.c.acctOrEmpty d.pfl.key).data j := fun j within => legs j within
    have same : positions d.after d.pfl.key = positions d.c d.pfl.key := by
      unfold positions
      exact congrArg _ (List.map_congr_left fun j within => places j (List.mem_range.mp within))
    have dex' : (portfolioAt d.after d.pfl.key).dex = (portfolioAt d.c d.pfl.key).dex := by
      change d.pfl.after.dex = d.pfl.before.dex
      rw [now]
    have owner : d.pfl.new.owner = d.pid := by
      rw [new]
      exact old.2.1
    have size : d.pfl.new.data.size = Rec.Portfolio.accountSize.toNat := by
      rw [new]
      exact (Words.put_size _ _).trans old.2.2.1
    have shares : ∀ q, SameShares d.c d.after d.pfl.key q := fun q f _ => by
      unfold share
      rw [same]
    have full : positions d.after d.pfl.key ≠ [] → positions d.c d.pfl.key ≠ [] := fun has => same ▸ has
    exact .samePositions old.2.1 old.2.2.1 old.2.2.2 owner size (Withdraw.capital_marker new old.2.2.1) dex' shares
      full
  · exact .token ok p.paid.destination.2.1 (p.paid.destinationBytes.2.1.trans p.paid.destination.2.1)
  · exact .token ok p.paid.source.2.1 (p.paid.sourceBytes.2.1.trans p.paid.source.2.1)

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_keeps (d : Audit.CreateMarket.Call) (ok : d.ok) (dex : Pubkey)
    (sane : Sane d.c d.pid dex) (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have allowed := (Proofs.CreateMarket.works d).mp ok
  obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := allowed
  obtain ⟨-, record, now⟩ := Proofs.CreateMarket.exactlyAsAsked d ok
  obtain ⟨only, -, dexData, -⟩ := Proofs.CreateMarket.nothingElseChanges d ok
  refine of_accounts was sane [d.dex.key, d.market.key] (fun k out => d.after_of_onlyChanges ok only out)
    fun k m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · have size : (d.after.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat :=
      dexData.2.2.trans isDex.2.2.1
    refine .other isDex.2.2.1 (by decide) ?_ ?_ <;> rw [size] <;> decide
  · have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
    have after : (d.after.acctOrEmpty d.market.key).data.size = Rec.Market.size.toNat := record.2.2.1
    refine ⟨fun is => absurd (unused.2.2.1.symm.trans is.2.1) apart, fun is => absurd (after.symm.trans is.2.1) apart,
      fun _ => .inr ?_⟩
    have market : marketAt d.after d.market.key = d.market.after := rfl
    rw [market, now]
    refine ⟨fun is => ?_, rfl, rfl, rfl, rfl, by change STATUS_ACTIVE ≠ STATUS_RESOLVED; decide⟩
    have zero : (0 : UInt32) = Rec.Market.marker := unused.2.2.2.symm.trans is.2.2.1
    exact absurd zero (by decide)

open Percolator.Core.Audit.InitDex in
theorem initDex_keeps (d : Audit.InitDex.Call) (ok : d.ok) (dex : Pubkey)
    (sane : Sane d.c d.pid dex) (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have each : ∀ k, Keeps d.c d.after d.pid dex k := by
    intro k
    rcases InitDex.untouched d ok k with same | ⟨before, now⟩
    · exact .lamports was (n := (d.c.acctOrEmpty k).lamports) same
    · exact .other rfl before.not_record.2 now.not_record.1 now.not_record.2
  exact of_shares was sane (fun p => (each p).holder) (fun p => (each p).noNew) (fun k => (each k).market)

end Percolator.Core.Proofs.Exact
