import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.NoRug
import Percolator.Core.Proofs.LendRows
import Percolator.Core.Proofs.PaysStep

/-!
# The money behind gains, for the operations that pay no gain

For these it is enough to look at the market: what it can pay toward all the gains it owes does not fall. The
positions play no role, because what a position loses of its unpaid gain counts as `lost`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NoRug

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.NoRugText

/-! ### From the market to the traders -/

/-- A set of traders is owed no more than the market owes. -/
theorem owed_covers {c : Chain} {pid dex k : Pubkey} {ps : List Pubkey} (sane : Sane c pid dex)
    (market : MarketOf c pid dex k) (once : ps.Nodup) (are : ∀ p ∈ ps, PortfolioOf c pid dex p) :
    (ps.map (unpaidIn c k)).sum ≤ (marketAt c k).totalPosPnl.toNat :=
  (sane.1 ps once are k market).2.2.1

theorem gone_covers (a b : Chain) (k : Pubkey) : ∀ ps : List Pubkey,
    (ps.map (unpaidIn a k)).sum ≤
      (ps.map (unpaidIn b k)).sum + (ps.map fun p => paid a b k p + lost a b k p).sum
  | [] => Nat.le_refl _
  | p :: rest => by
    have ih := gone_covers a b k rest
    have one : unpaidIn a k p ≤ unpaidIn b k p + (paid a b k p + lost a b k p) := by
      unfold paid lost
      omega
    simp only [List.map_cons, List.sum_cons]
    omega

theorem backed_of_funds {a b : Chain} {pid dex k : Pubkey} {ps : List Pubkey} (sane : Sane a pid dex)
    (market : MarketOf a pid dex k) (once : ps.Nodup) (are : ∀ p ∈ ps, PortfolioOf a pid dex p)
    (stays : min (marketAt a k).totalPosPnl.toNat (funds (marketAt a k)) ≤ funds (marketAt b k)) :
    backed a k ps ≤ backed b k ps + (ps.map fun p => paid a b k p + lost a b k p).sum := by
  have owed := owed_covers sane market once are
  have gone := gone_covers a b k ps
  unfold backed
  omega

/-- What one call must show for the set `ps` in the market `k`. -/
def GainsOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (ps : List Pubkey) (c c' : Chain)
    metas sg data calls, dep.entrypoint = Percolator.Core.program → (∀ x, Sane c dep.progId x) →
  byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' → MarketOf c dep.progId dex k →
  (marketAt c k).status ≠ STATUS_RESOLVED → ps.Nodup → (∀ p ∈ ps, PortfolioOf c dep.progId dex p) →
  StillLive dep.progId dex k ps c c' → Sane c' dep.progId dex →
  backed c k ps ≤ backed c' k ps + (ps.map fun p => paid c c' k p + lost c c' k p).sum

/-! ### Operations that pay no gain -/

/-- The market is still there, and until it is resolved it can pay toward what it owes no less than before. -/
def Funds (c c' : Chain) (k : Pubkey) : Prop :=
  (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat ∧ ((marketAt c' k).status ≠ STATUS_RESOLVED →
    min (marketAt c k).totalPosPnl.toNat (funds (marketAt c k)) ≤ funds (marketAt c' k))

/-- What one attempt shows about every market that is still there. -/
def FundsKept {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop :=
  (∀ dex, Sane d.c d.pid dex) → ∀ dex k, MarketOf d.c d.pid dex k →
    (d.committed.acctOrEmpty k).data.size = Rec.Market.size.toNat → Funds d.c d.after k

theorem gains_of_funds {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → FundsKept d) : GainsOpStep op := by
  intro dep dex k ps c c' metas sg data calls entry sane byte step market open_ once are live _
  refine Pays.of_call routed (Q := fun b => StillLive dep.progId dex k ps c b →
    backed c k ps ≤ backed b k ps + (ps.map fun p => paid c b k p + lost c b k p).sum) entry byte step
    (fun d ok pid same _ _ kept => ?_) live
  subst same
  have size := kept.1.2.1
  have now := each d ok (fun x => pid ▸ sane x) dex k (pid ▸ market) size
  have eq := Pays.committed_after ok (k := k) (by rw [now.1]; decide)
  have view : marketAt d.committed k = marketAt d.after k := by
    unfold marketAt
    rw [eq]
  refine backed_of_funds (sane dex) market once are ?_
  rw [view]
  exact now.2 (view ▸ kept.2.2.1)

theorem Funds.of_record {c c' : Chain} {k x : Pubkey} {a b : Rec.Market} (before : marketAt c x = a)
    (after : marketAt c' x = b) (size : (c'.acctOrEmpty x).data.size = Rec.Market.size.toNat)
    (stays : b.status ≠ STATUS_RESOLVED → min a.totalPosPnl.toNat (funds a) ≤ funds b) (here : k = x) :
    Funds c c' k := by
  subst here before after
  exact ⟨size, stays⟩

theorem Funds.data {c c' : Chain} {pid dex k : Pubkey} (was : MarketOf c pid dex k)
    (same : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : Funds c c' k := by
  have view : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [same]
  exact ⟨by rw [same]; exact was.2.1, fun _ => view ▸ Nat.min_le_right _ _⟩

theorem Funds.of_keys {c c' : Chain} {pid dex k : Pubkey} (was : MarketOf c pid dex k) (keys : List Pubkey)
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) (each : k ∈ keys → Funds c c' k) : Funds c c' k := by
  by_cases mine : k ∈ keys
  · exact each mine
  · exact .data was (congrArg (·.data) (rest k mine))

private theorem sizes : (165 : Nat) ≠ Rec.Market.size.toNat ∧
    Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat ∧ Rec.Dex.size.toNat ≠ Rec.Market.size.toNat := by decide

open Percolator.Core.Proofs.Lend (not_size)

theorem initDex_funds : GainsOpStep IxOp.initDex :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done k with same | ⟨before, -⟩
    · exact .data is (congrArg (·.data) same)
    · exact absurd is.2.1 before.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_funds : GainsOpStep IxOp.createMarket :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, isDex, -, blank, -⟩ := (Proofs.CreateMarket.works call).mp done
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine .of_keys is [call.dex.key, call.market.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here
    · exact absurd here (not_size is isDex.2.2.1 sizes.2.2)
    · have marker := is.2.2.1
      rw [here] at marker
      have zero : (0 : UInt32) = Rec.Market.marker := blank.2.2.2.symm.trans marker
      exact absurd zero (by decide)

open Percolator.Core.Audit.Cranks in
theorem newPfl_funds : GainsOpStep IxOp.initPortfolio :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, size, -⟩ := (init_works call).mp done
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine .of_keys is [call.pfl.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is size sizes.2.1)

open Percolator.Core.Audit.OwnerOps in
theorem matcher_funds : GainsOpStep IxOp.setPortfolioMatcher :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, -, -, -, only⟩ := matcher_effect call done
    refine .of_keys is [call.pfl.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is old.2.2.1 sizes.2.1)

open Percolator.Core.Audit.Withdraw in
theorem withdraw_funds : GainsOpStep IxOp.withdrawCollateral :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have q := Proofs.Withdraw.did done
    refine .of_keys is [call.pfl.key, call.dest.key, call.vault.key]
      (fun x out => call.after_of_onlyChanges done q.only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · exact absurd here (not_size is q.isPortfolio.2.2.1 sizes.2.1)
    · exact absurd here (not_size is q.paid.destination.2.1 sizes.1)
    · exact absurd here (not_size is q.paid.source.2.1 sizes.1)

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_funds : GainsOpStep IxOp.closeAccount :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (portfolio_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨-, paid_, -, only⟩ := portfolio_closed call done
    refine .of_keys is [call.pfl.key, call.owner.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · exact absurd here (not_size is old.2.2.1 sizes.2.1)
    · rw [List.mem_singleton.mp m] at is ⊢
      exact .data is (congrArg (·.data) paid_)

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied_funds : GainsOpStep IxOp.closeEmptied :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (CloseEmptiedText.onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, paid_, -, only⟩ := CloseEmptiedText.closed call done
    refine .of_keys is [call.pfl.key, call.taker.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · exact absurd here (not_size is old.2.2.1 sizes.2.1)
    · rw [List.mem_singleton.mp m] at is ⊢
      exact .data is (congrArg (·.data) paid_)

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_funds : GainsOpStep IxOp.closeMarket :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is size => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid_, -, only⟩ := market_closed call done
    refine .of_keys is [call.mkt.key, call.dest.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · rw [here] at size
      exact absurd (closed.2.1.symm.trans size) (by decide)
    · rw [List.mem_singleton.mp m] at is ⊢
      exact .data is (congrArg (·.data) paid_)

/-! ### Operations that change the market's record and pay no gain -/

open Percolator.Core.Audit.Cranks in
theorem price_funds : GainsOpStep IxOp.updateOracle :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have record := (price_checks call done).2.2.2.2.2.1
    obtain ⟨_, -, now, data, -, only⟩ := price_written call done
    refine .of_keys is [call.mkt.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    refine .of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl (data.2.2.trans record.2.2.1) (fun _ => ?_)
      (List.mem_singleton.mp m)
    rw [now]
    exact Nat.min_le_right _ _

open Percolator.Core.Audit.Cranks in
theorem windDown_funds : GainsOpStep IxOp.startWindDown :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, data, -, only⟩ := windDown_effect call done
    refine .of_keys is [call.mkt.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    have was := List.mem_singleton.mp m
    refine .of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl
      (data.2.2.trans
        (show (call.c.acctOrEmpty call.mkt.key).data.size = _ by
          rw [← was]; exact is.2.1))
      (fun _ => ?_) was
    rw [now]
    exact Nat.min_le_right _ _

open Percolator.Core.Audit.Resolve in
theorem resolve_funds : GainsOpStep IxOp.resolveMarket :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, data, -, only⟩ := resolve_effect call done
    refine .of_keys is [call.mkt.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    have was := List.mem_singleton.mp m
    refine .of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl
      (data.2.2.trans
        (show (call.c.acctOrEmpty call.mkt.key).data.size = _ by
          rw [← was]; exact is.2.1))
      (fun open_ => ?_) was
    refine absurd ?_ open_
    rw [now]
    unfold settled Percolator.Core.Audit.Resolve.handOn
    split
    · split <;> rfl
    · rfl

open Percolator.Core.Audit.Resolve in
theorem claim_funds : GainsOpStep IxOp.claimResolved :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (claim_onlyIf call done).2.2.2.2.2.2.1
    have resolved := (claim_onlyIf call done).2.2.2.2.2.2.2
    obtain ⟨-, now, -, -, -, -, mktRec, -, only⟩ := claim_effect call done
    refine .of_keys is [call.mkt.key, call.pfl.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · refine .of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl mktRec.2.2.1
        (fun open_ => ?_) here
      refine absurd ?_ open_
      rw [now]
      unfold settled Percolator.Core.Audit.Resolve.handOn
      split
      · split <;> exact resolved.2.1
      · exact resolved.2.1
    · exact absurd (List.mem_singleton.mp m) (not_size is old.2.2.1 sizes.2.1)

theorem deposit_funds (kind : Audit.PayIn.Goal) : GainsOpStep kind.op :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    have allowed := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := allowed
    obtain ⟨got, data, -⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    have moves := Audit.PayIn.tokensArrive kind call done
    refine .of_keys is [call.goal.key, call.source.key, call.vault.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · cases kind with
      | portfolio => exact absurd here (not_size is takes.1.2.2.1 sizes.2.1)
      | crossMarginBuffer =>
        have gained : marketAt call.after call.goal.key = { marketAt call.c call.goal.key with
            crossMarginBuffer := (marketAt call.c call.goal.key).crossMarginBuffer + call.amount } := got
        refine .of_record rfl gained
          (data.2.2.trans
            (show (call.c.acctOrEmpty call.goal.key).data.size = _ by
              rw [← here]; exact is.2.1))
          (fun _ => ?_) here
        have fits : (marketAt call.c call.goal.key).crossMarginBuffer.toNat + call.amount.toNat < 2 ^ 64 :=
          (Audit.PayIn.onlyIf.1 _ call done).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        refine Nat.le_trans (Nat.min_le_right _ _) ?_
        have sum := Proofs.Settle.add_toNat fits
        change funds (marketAt call.c call.goal.key) ≤ funds _
        unfold funds
        dsimp only
        rw [sum]
        have : min ((marketAt call.c call.goal.key).crossMarginBuffer.toNat +
              (marketAt call.c call.goal.key).crossMarginLent.toNat) most * (marketAt call.c
                  call.goal.key).maxFrontBps.toNat
              / BPS_DEN.toNat ≤
            min ((marketAt call.c call.goal.key).crossMarginBuffer.toNat + call.amount.toNat +
              (marketAt call.c call.goal.key).crossMarginLent.toNat) most * (marketAt call.c
                  call.goal.key).maxFrontBps.toNat
              / BPS_DEN.toNat :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
        omega
      | bankruptcyBuffer =>
        have gained : marketAt call.after call.goal.key = { marketAt call.c call.goal.key with
            bankruptcyBuffer := (marketAt call.c call.goal.key).bankruptcyBuffer + call.amount } := got
        exact .of_record rfl gained (data.2.2.trans (show (call.c.acctOrEmpty call.goal.key).data.size = _ by
          rw [← here]; exact is.2.1)) (fun _ => Nat.min_le_right _ _) here
    · exact absurd here (not_size is moves.source.2.1 sizes.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)

open Percolator.Core.Audit.PotPayout in
theorem potPayout_funds (pot : Audit.PotPayout.Pot) : GainsOpStep pot.op :=
  gains_of_funds Percolator.Core.itself fun d ok _ dex k is _ => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨now, data, -⟩ := Audit.PotPayout.onlyThisPotPays pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := Audit.PotPayout.tokensArrive pot call done
    have stays := (Audit.PotPayout.onlyIf.1 pot call done).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine .of_keys is [call.mkt.key, call.dest.key, call.vault.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · have moved : marketAt call.after call.mkt.key = pot.take (marketAt call.c call.mkt.key) call.amount := now
      refine .of_record rfl moved
        (data.2.2.trans
          (show (call.c.acctOrEmpty call.mkt.key).data.size = _ by
            rw [← here]; exact is.2.1))
        (fun open_ => ?_) here
      have was : (marketAt call.c call.mkt.key).status ≠ STATUS_RESOLVED := by
        cases pot <;> exact open_
      exact stays was
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)

/-! ### Clearing a dead position -/

theorem clear_funds : GainsOpStep IxOp.clearDeadLeg :=
  gains_of_funds Percolator.Core.itself fun d ok sane dex k is _ => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have happened : r.Happened := ⟨ok, sane _⟩
    have isPfl := Proofs.ClearPosition.is_portfolio r ok
    have isMkt := (Proofs.ClearPosition.onlyIf.1 r ok).2.2.2.1
    obtain ⟨⟨l, -, -, theirs⟩, market, -, -, -, rest, -⟩ := Proofs.ClearPosition.closesOnePosition r happened
    by_cases mine : k ∈ [r.mkt.key, r.pfl.key]
    · rcases List.mem_cons.mp mine with first | second
      · refine .of_record (a := r.m) (b := r.m') rfl rfl (market.2.1) (fun _ => ?_) first
        rw [theirs.1]
        exact Nat.min_le_right _ _
      · exact absurd (List.mem_singleton.mp second) (not_size is isPfl.2.1 sizes.2.1)
    · exact .data is (congrArg (·.data) (r.after_of_onlyChanges ok rest mine))

end Percolator.Core.Proofs.NoRug
