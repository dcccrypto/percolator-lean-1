import Percolator.Core.Audit.NoRug
import Percolator.Core.Audit.PotPayout
import Percolator.Core.Proofs.BankruptcyBufferRows
import Percolator.Core.Proofs.NoRug
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.DeadSide

/-! # The bankruptcy buffer over whole histories: No rug 4, and sentence 6 of `PotPayout`

A call takes from a bankruptcy buffer in three ways: Op 12 pays for a broke position, which is then gone; Op 25 leaves
at least what the open positions ask; a resolved market sends a bankruptcy buffer without a key home. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.BankruptcyBufferStays
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.NoRugText Percolator.Core.Proofs.Never
open Percolator.Core.Proofs.NoRug (between_kept reached_next)

variable {dep : Deployment} {dex k : Pubkey} {a b : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
  {data : ByteArray} {calls : List CpiCall}

/-- At the end of the transaction an account that still has SOL is as the call left it. -/
private theorem at_end {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    (funded : (d.committed.acctOrEmpty k).lamports ≠ 0) : marketAt d.committed k = marketAt d.after k := by
  have kept : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
    rw [d.after_eq ok]
    cases get : d.committed.accts k with
    | none => simp only [Chain.acctOrEmpty, removeEmptied, get]
    | some x =>
      have some_ : x.lamports ≠ 0 := by
        simpa only [Chain.acctOrEmpty, get] using funded
      simp only [Chain.acctOrEmpty, removeEmptied, get, some_, false_and, ↓reduceIte]
  unfold marketAt
  rw [kept]

/-- Op 25 leaves what the open positions ask. -/
private theorem withdrawn (entry : dep.entrypoint = Percolator.Core.program)
    (byte : byteArrayRead data 0 = IxOp.withdrawBankruptcyBuffer) (step : EntryStep dep a (.ours metas sg data calls) b)
    (is : MarketOf a dep.progId dex k) (funded : (b.acctOrEmpty k).lamports ≠ 0) :
    (marketAt a k).bankruptcyBuffer ≤ (marketAt b k).bankruptcyBuffer ∨
        bankruptcyBufferAsks (marketAt a k) ≤ (marketAt b k).bankruptcyBuffer.toNat := by
  refine Pays.of_call Percolator.Core.itself (Q := fun x => (x.acctOrEmpty k).lamports ≠ 0 →
    (marketAt a k).bankruptcyBuffer ≤ (marketAt x k).bankruptcyBuffer ∨
        bankruptcyBufferAsks (marketAt a k) ≤ (marketAt x k).bankruptcyBuffer.toNat)
    entry byte step (fun d ok pid same _ _ funded' => ?_) funded
  let call : Audit.PotPayout.Call .bankruptcyBuffer :=
    { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount .bankruptcyBuffer d ok).symm }
  have done : call.ok := ok
  have allowed := Audit.PotPayout.onlyIf.1 .bankruptcyBuffer call done
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, held, -, -, floor⟩ := allowed
  obtain ⟨moneyAfter, -, -⟩ := Audit.PotPayout.onlyThisPotPays .bankruptcyBuffer call done
  obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges .bankruptcyBuffer call done
  have moves := Audit.PotPayout.tokensArrive .bankruptcyBuffer call done
  have size : (d.c.acctOrEmpty k).data.size = Rec.Market.size.toNat := by
    rw [same]
    exact is.2.1
  have other {n : Nat} (sized : (d.c.acctOrEmpty k).data.size = n) (not : n ≠ Rec.Market.size.toNat) : False :=
    not (sized.symm.trans size)
  by_cases mine : k ∈ [call.mkt.key, call.dest.key, call.vault.key]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with first | dest | vault
    · refine .inr ?_
      have now : marketAt d.after k = Audit.PotPayout.Pot.bankruptcyBuffer.take (marketAt a k) call.amount := by
        rw [first]
        have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
        have before : call.mkt.before = marketAt a call.mkt.key := by
          rw [← same]
          rfl
        rw [eq, moneyAfter, before]
      have was : call.mkt.before = marketAt a k := by
        rw [first, ← same]
        rfl
      rw [at_end (d := d) ok funded', now]
      have enough : call.amount.toNat ≤ (marketAt a k).bankruptcyBuffer.toNat := by
        rw [← was]
        exact UInt64.le_iff_toNat_le.mp held
      have asked := (floor rfl).1
      rw [was] at asked
      change _ ≤ ((marketAt a k).bankruptcyBuffer - call.amount).toNat
      rw [Settle.sub_toNat enough]
      exact asked
    · rw [dest] at other
      exact (other moves.destination.2.1 (by decide)).elim
    · rw [vault] at other
      exact (other moves.source.2.1 (by decide)).elim
  · refine .inl ?_
    have keeps : marketAt d.committed k = marketAt a k := by
      have kept : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := only k mine
      unfold marketAt
      rw [kept, same]
    rw [keeps]
    exact UInt64.le_refl _

/-- Op 12 takes from a bankruptcy buffer only for a position that it closes. -/
private theorem closed (entry : dep.entrypoint = Percolator.Core.program) (sane : Sane a dep.progId dex)
    (byte : byteArrayRead data 0 = IxOp.liquidate) (step : EntryStep dep a (.ours metas sg data calls) b)
    (is : MarketOf a dep.progId dex k) (funded : (b.acctOrEmpty k).lamports ≠ 0) :
    (marketAt a k).bankruptcyBuffer.toNat ≤ (marketAt b k).bankruptcyBuffer.toNat + paidForBroke k a b := by
  refine Pays.of_call Percolator.Core.itself (Q := fun x => (x.acctOrEmpty k).lamports ≠ 0 →
    (marketAt a k).bankruptcyBuffer.toNat ≤ (marketAt x k).bankruptcyBuffer.toNat + paidForBroke k a x)
    entry byte step (fun d ok pid same _ _ funded' => ?_) funded
  let r : PortfolioText.Call IxOp.liquidate := { d with enough := PortfolioRan.close_count ok }
  have done : r.ok := ok
  have which : r.isRefresh ∨ r.isClose := .inr rfl
  have start : r.c = a := same
  obtain ⟨only, -, -⟩ := PortfolioRan.onlyTheseAccounts r which done
  obtain ⟨f, -⟩ := PortfolioAttempt.facts (cap := fun _ => 0) (mk := Percolator.Core.Proofs.PortfolioAttempt.markIf
      (·.c != 0)) Impl.PortfolioProgram.closeBroken.wellFormed r (PortfolioRan.close_ran done)
  have market : MarketOf r.c r.pid dex k := by
    rw [start, show r.pid = dep.progId from pid]
    exact is
  have unchanged (keeps : marketAt r.committed k = marketAt r.c k) :
      (marketAt a k).bankruptcyBuffer.toNat ≤ (marketAt d.committed k).bankruptcyBuffer.toNat + paidForBroke k a
          d.committed := by
    rw [show marketAt d.committed k = marketAt r.committed k from rfl, keeps, start]
    omega
  by_cases mine : k ∈ r.portfolio.key :: r.markets.map (·.key)
  · rcases List.mem_cons.mp mine with first | listed
    · rw [first] at market
      exact absurd (f.pfl.2.1.symm.trans market.2.1) (by decide)
    obtain ⟨x, inside, same_⟩ := List.mem_map.mp listed
    have dexIs : r.dex.key = dex := ((f.market x inside).1.2.2.2).symm.trans (same_ ▸ market.2.2.2)
    have saneR : Sane r.c r.pid r.dex.key := by
      rw [start, show r.pid = dep.progId from pid, dexIs]
      exact sane
    have happ : r.Happened := ⟨done, saneR⟩
    have whole := PortfolioRan.wholePortfolio r which happ
    obtain ⟨l, member, at_⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
    have money := PortfolioMoney.marketMoney r which happ l member
    have now : marketAt d.committed k = marketAt r.after k := at_end (d := d) ok funded'
    have was : marketAt r.c k = marketAt a k := by rw [start]
    rw [now]
    by_cases spent : r.Spent l
    · have more := money.2.2.2.2.1 spent
      simp only [PortfolioText.Call.m, at_] at more
      rw [was] at more
      omega
    replace money := money.2.2.2.1 spent
    simp only [PortfolioText.Call.m, at_] at money
    rw [was] at money
    by_cases broke : 0 < r.missing l
    · have fewer := (PortfolioMoney.othersInTheMarket r rfl happ l member (.inl ⟨rfl, broke⟩)).2.1
      simp only [PortfolioText.Call.m, at_] at fewer
      rw [was] at fewer
      have less : (marketAt d.committed k).activeLegs < (marketAt a k).activeLegs := by
        rw [now, UInt64.lt_iff_toNat_lt]
        omega
      unfold paidForBroke
      dsimp only
      rw [ite_eq_left less, now]
      omega
    · omega
  · refine unchanged ?_
    have kept : r.committed.acctOrEmpty k = r.c.acctOrEmpty k := only k mine
    unfold marketAt
    rw [kept]

/-- One instruction of the program keeps the floor, up to what it paid for broke positions. -/
theorem bankruptcyBuffer_call (entry : dep.entrypoint = Percolator.Core.program) (sane : Sane a dep.progId dex)
    (step : EntryStep dep a (.ours metas sg data calls) b) (is : MarketOf a dep.progId dex k)
    (funded : (b.acctOrEmpty k).lamports ≠ 0) (live : (marketAt b k).status ≠ STATUS_RESOLVED) (floor : Nat)
    (asked : floor ≤ bankruptcyBufferAsks (marketAt a k)) :
    min (marketAt a k).bankruptcyBuffer.toNat floor ≤ (marketAt b k).bankruptcyBuffer.toNat + paidForBroke k a b := by
  by_cases out : byteArrayRead data 0 = IxOp.withdrawBankruptcyBuffer
  · rcases withdrawn entry out step is funded with le | le
    · have := UInt64.le_iff_toNat_le.mp le
      omega
    · omega
  by_cases close : byteArrayRead data 0 = IxOp.liquidate
  · have := closed entry sane close step is funded
    omega
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  have falls := (BankruptcyBuffer.bankruptcyBufferOpStep_all _ listed dep dex k a b metas sg data calls entry sane rfl
      step is
    (.inr out)).1 fun resolved => absurd resolved live
  unfold BankruptcyBuffer.payers at falls
  rw [ite_eq_right close] at falls
  have : (marketAt a k).bankruptcyBuffer.toNat - (marketAt b k).bankruptcyBuffer.toNat = 0 := Nat.le_zero.mp falls
  omega

/-- **No rug, 4.** -/
theorem bankruptcyBufferStays_holds : BankruptcyBufferStays := by
  intro dep dex k floor c c' gone reached market open_ asked history
  have ops : OpsStep := opsStep
  induction history with
  | done c => omega
  | @entry a b c' e n step kept rest ih =>
    have later := reached_next reached (.entry step (.nil _))
    obtain ⟨marketB, -, liveB, askedB⟩ := id kept
    have ours : dep.progId ≠ Pubkey.zero := reached.2.1
    have one : min (marketAt a k).bankruptcyBuffer.toNat floor ≤ (marketAt b k).bankruptcyBuffer.toNat + paidForBroke k
        a b := by
      cases e with
      | ours metas sg data calls =>
        exact bankruptcyBuffer_call reached.1 ((reached_sane ops reached).2 dex) step market
          (((reached_sane ops later).2 dex).2.2.2 k (.inr (.inl marketB))) liveB floor asked
      | other _ =>
        have live := (reached_sane ops reached).2 dex
        have record := (quiet_other ours step).stays k market.1 (live.2.2.2 k (.inr (.inl market)))
        have same : marketAt b k = marketAt a k := by
          unfold marketAt
          rw [record.2.1]
        rw [same]
        omega
    have rest_ := ih later marketB liveB askedB
    exact floor_chain one rest_
  | @between a b c' n time rest ih =>
    have later := reached_next reached time
    have live := (reached_sane ops reached).2 dex
    have kept := between_kept reached.2.1 time rfl
    have m := kept k market.1 (live.2.2.2 k (.inr (.inl market)))
    have same : marketAt b k = marketAt a k := by
      unfold marketAt
      rw [m.2.1]
    have marketB : MarketOf b dep.progId dex k := by
      unfold MarketOf marketAt
      rw [m.2.1]
      exact ⟨m.1, market.2⟩
    rw [← same]
    exact ih later marketB (by rwa [same]) (by rwa [same])

end Percolator.Core.Proofs.BankruptcyBufferStays

namespace Percolator.Core.Audit.PotPayout
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit.Positions

theorem nothingAskedWithoutPositions : NothingAskedWithoutPositions := fun _ dex _ _ reached is closed =>
  Proofs.BankruptcyBufferStays.nothing_asked ((Proofs.Never.reached_sane Proofs.Never.opsStep reached).2 dex)
    (Proofs.Exact.reached_exact_of Proofs.Never.opsStep reached dex) is closed

theorem promises : Promises :=
  ⟨onlyIf, works, onlyThisPotPays, nothingElseChanges, tokensArrive, nothingAskedWithoutPositions⟩

end Percolator.Core.Audit.PotPayout

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.BankruptcyBufferStays."
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Audit.PotPayout.promises"
