import Percolator.Core.Proofs.PaysRows
import Percolator.Core.Proofs.PortfolioMoney
import Percolator.Core.Proofs.TradeCounts
import Percolator.Core.Proofs.TakeoverDone
import Percolator.Core.Proofs.TakeoverSteps

/-!
# 4a of the headline page: a bankruptcy buffer pays only price risk

What each operation owes to 4a (`BankruptcyBufferOpStep`), 4a from it, the refresh and mode 0 (the only calls that pay
from a bankruptcy buffer), and a trade and a takeover.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.BankruptcyBuffer

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.TakeoverText (Hit)

/-- The conclusion of 4a for the market at `k`. -/
def Falls (c c' : Chain) (pid dex k : Pubkey) (metas : List TxAccMeta) : Prop :=
  (((marketAt c' k).status = STATUS_RESOLVED → (marketAt c k).bankruptcyBufferAuth ≠ Pubkey.zero) →
    (marketAt c k).bankruptcyBuffer.toNat - (marketAt c' k).bankruptcyBuffer.toNat ≤
      ((metas.map (·.key)).eraseDups.map fun p => if PortfolioOf c pid dex p then shortIn c k p else 0).sum) ∧
  ((marketAt c k).status = STATUS_RESOLVED → (marketAt c k).bankruptcyBufferAuth ≠ Pubkey.zero →
    (marketAt c k).bankruptcyBuffer ≤ (marketAt c' k).bankruptcyBuffer)

/-- The accounts whose losses a bankruptcy buffer may pay in a call: those of Op 12, and none in any other operation. -/
def payers (op : UInt8) (metas : List TxAccMeta) : List TxAccMeta := if op = IxOp.liquidate then metas else []

/-- One for each `IxOp`. -/
def BankruptcyBufferOpStep (op : UInt8) : Prop :=
    ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → MarketOf c dep.progId dex k →
  ((marketAt c k).bankruptcyBufferAuth ∉ sg ∨ op ≠ IxOp.withdrawBankruptcyBuffer) →
      Falls c c' dep.progId dex k (payers op metas)

/-- The bankruptcy buffer did not fall. -/
theorem Falls.of_le {c c' : Chain} {pid dex k : Pubkey} {metas : List TxAccMeta}
    (le : (marketAt c k).bankruptcyBuffer.toNat ≤ (marketAt c' k).bankruptcyBuffer.toNat) : Falls c c' pid dex k metas
        :=
  ⟨fun _ => by omega, fun _ _ => UInt64.le_iff_toNat_le.mpr le⟩

theorem Falls.weaken {c c' : Chain} {pid dex k : Pubkey} {op : UInt8} {metas : List TxAccMeta}
    (falls : Falls c c' pid dex k (payers op metas)) : Falls c c' pid dex k metas := by
  unfold payers at falls
  split at falls
  · exact falls
  · exact ⟨fun premise => Nat.le_trans (falls.1 premise) (Nat.zero_le _), falls.2⟩

theorem Falls.data {c c' : Chain} {pid dex k : Pubkey} {metas : List TxAccMeta}
    (same : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : Falls c c' pid dex k metas := by
  have m : marketAt c' k = marketAt c k := congrArg Rec.Market.readBytes same
  exact .of_le (by rw [m]; exact Nat.le_refl _)

/-- A resolved market whose bankruptcy buffer has no key sends it home. -/
theorem Falls.home {c c' : Chain} {pid dex k : Pubkey} {metas : List TxAccMeta}
    (resolved : (marketAt c' k).status = STATUS_RESOLVED) (noKey : (marketAt c k).bankruptcyBufferAuth = Pubkey.zero) :
    Falls c c' pid dex k metas :=
  ⟨fun premise => absurd noKey (premise resolved), fun _ key => absurd noKey key⟩

/-- At the end of the transaction: Solana may have removed the account. Then nothing was in the bankruptcy buffer. -/
theorem Falls.committed {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {pid dex k : Pubkey} {metas : List TxAccMeta} (falls : Falls d.c d.after pid dex k metas) :
    Falls d.c d.committed pid dex k metas := by
  by_cases gone : (d.after.acctOrEmpty k).data.size = 0
  · have none_ : marketAt d.after k = Rec.Market.readBytes ByteArray.empty := by
      unfold marketAt
      rw [ByteArray.size_eq_zero_iff.mp gone]
    have zero : (Rec.Market.readBytes ByteArray.empty).bankruptcyBuffer = 0 := by decide
    have live : (Rec.Market.readBytes ByteArray.empty).status ≠ STATUS_RESOLVED := by decide
    refine ⟨fun _ => ?_, fun was key => ?_⟩
    · have one := falls.1 fun now => absurd (none_ ▸ now) live
      rw [none_, zero, UInt64.toNat_zero, Nat.sub_zero] at one
      exact Nat.le_trans (Nat.sub_le ..) one
    · have two := falls.2 was key
      rw [none_, zero] at two
      exact UInt64.le_trans two UInt64.zero_le
  · have eq : marketAt d.committed k = marketAt d.after k := by
      unfold marketAt
      rw [Pays.committed_after ok gone]
    unfold Falls at falls ⊢
    rwa [eq]

/-- Only the accounts in `keys` change. -/
theorem Falls.of_keys {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {pid dex k : Pubkey}
    {metas : List TxAccMeta} (keys : List Pubkey) (rest : d.OnlyChanges keys)
    (each : k ∈ keys → Falls d.c d.committed pid dex k metas) : Falls d.c d.committed pid dex k metas := by
  by_cases mine : k ∈ keys
  · exact each mine
  · exact .data (by rw [rest k mine])

theorem of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex k, Sane d.c d.pid dex → MarketOf d.c d.pid dex k →
      ((marketAt d.c k).bankruptcyBufferAuth ∉ d.sg ∨ op ≠ IxOp.withdrawBankruptcyBuffer) →
          Falls d.c d.committed d.pid dex k (payers op d.metas)) :
    BankruptcyBufferOpStep op := by
  intro dep dex k c c' metas sg data calls entry sane byte step is unsigned
  refine Pays.of_call routed (Q := fun b => Falls c b dep.progId dex k (payers op metas)) entry byte step
    (fun d ok pid same ms sgs => ?_)
  have := each d ok dex k (by rwa [pid, same]) (by rwa [pid, same]) (by rwa [same, sgs])
  rwa [same, pid, ms] at this

/-- **4a of the headline page.** -/
theorem bankruptcyBufferPaysOnlyPriceRisk (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, BankruptcyBufferOpStep op) :
    BankruptcyBufferPaysOnlyPriceRisk := by
  intro dep dex k c c' metas sg ⟨entry, sane, data, calls, step⟩ is unsigned
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  exact (each _ listed dep dex k c c' metas sg data calls entry sane rfl step is (.inl unsigned)).weaken

/-- In every operation but Op 12 a bankruptcy buffer whose key does not sign keeps its money. A bankruptcy buffer
    without a key goes home when its market is resolved. -/
theorem onlyOp12Pays (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, BankruptcyBufferOpStep op) {dep : Deployment}
    {dex k : Pubkey} {c c' : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (entry : dep.entrypoint = Percolator.Core.program) (sane : Sane c dep.progId dex)
    (step : EntryStep dep c (.ours metas sg data calls) c') (is : MarketOf c dep.progId dex k)
    (unsigned : (marketAt c k).bankruptcyBufferAuth ∉ sg) (key : (marketAt c k).bankruptcyBufferAuth ≠ Pubkey.zero)
    (other : byteArrayRead data 0 ≠ IxOp.liquidate) : (marketAt c k).bankruptcyBuffer ≤ (marketAt c' k).bankruptcyBuffer
        := by
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  have falls := (each _ listed dep dex k c c' metas sg data calls entry sane rfl step is (.inl unsigned)).1 fun _ => key
  unfold payers at falls
  rw [ite_eq_right other] at falls
  exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_sub_eq_zero (Nat.le_zero.mp falls))

/-! ### The refresh and mode 0: what a bankruptcy buffer pays is for a loss of the portfolio in the call -/

open Percolator.Core.Proofs.PortfolioMoney in
/-- A position in a resolved market is never broke: mode 0 does not close there, and a refresh refuses the broke. -/
theorem resolved_not_broke {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (l : Rec.Leg) (member : l ∈ r.mine) (resolved : (r.m l).status = STATUS_RESOLVED) : r.missing l = 0 := by
  rcases which with isR | isC
  · cases isR
    exact ((refresh_each h).2 l member).1
  · refine Nat.eq_zero_of_not_pos fun broke => ?_
    rcases closedAtAYoungPrice r isC h l member broke with winding | ⟨active, -⟩
    · rw [resolved] at winding
      exact absurd winding (by decide)
    · rw [resolved] at active
      exact absurd active (by decide)

theorem portfolio {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    {dex k : Pubkey} (sane : Sane r.c r.pid dex) (is : MarketOf r.c r.pid dex k) {metas : List TxAccMeta}
    (paying : r.isRefresh ∨ metas = r.metas) : Falls r.c r.committed r.pid dex k metas := by
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have facts : PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
      ∀ a ∈ r.markets, (marketAt r.c a.key).dex = r.dex.key := by
    rcases which with h | h
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := (·.c)) (mk := fun _ next => next)
          Impl.PortfolioProgram.refresh.wellFormed r
        (Proofs.PortfolioRan.refresh_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.2.2⟩
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := fun _ => 0) (mk :=
          Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0)) Impl.PortfolioProgram.closeBroken.wellFormed r
        (Proofs.PortfolioRan.close_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.2.2⟩
  refine .of_keys (d := r) (r.portfolio.key :: r.markets.map (·.key)) only fun m => ?_
  rcases List.mem_cons.mp m with first | listed
  · rw [first] at is
    exact absurd (facts.1.2.1.symm.trans is.2.1) (by decide)
  obtain ⟨a, inside, same_⟩ := List.mem_map.mp listed
  have same : r.dex.key = dex := (facts.2 a inside).symm.trans (same_ ▸ is.2.2.2)
  have happ : r.Happened := ⟨ok, same ▸ sane⟩
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  obtain ⟨l, member, market⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
  have money := Proofs.PortfolioMoney.marketMoney r which happ l member
  have paid : (marketAt r.c k).bankruptcyBuffer.toNat ≤
      (marketAt r.after k).bankruptcyBuffer.toNat + min (r.missing l) (marketAt r.c k).bankruptcyBuffer.toNat := by
    by_cases spent : r.Spent l
    · have := money.2.2.2.2.1 spent
      simp only [PortfolioText.Call.m, market] at this
      omega
    · have := money.2.2.2.1 spent
      simp only [PortfolioText.Call.m, market] at this
      omega
  refine .committed ok ⟨fun _ => ?_, fun resolved _ => ?_⟩
  · rcases paying with isR | rfl
    · cases isR
      have none_ : r.missing l = 0 := ((PortfolioMoney.refresh_each happ).2 l member).1
      omega
    · have long : 1 < r.metas.length :=
        Nat.lt_of_lt_of_le (show 1 < PortfolioText.Accounts.count by decide) r.enough
      have named : r.portfolio.key ∈ (r.metas.map (·.key)).eraseDups :=
        List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r.metas[1], List.getElem_mem long, rfl⟩)
      have counted : shortIn r.c k r.portfolio.key ≤ ((r.metas.map (·.key)).eraseDups.map fun p =>
          if PortfolioOf r.c r.pid dex p then shortIn r.c k p else 0).sum := by
        have := Proofs.PortfolioMoney.le_sum
          (f := fun p => if PortfolioOf r.c r.pid dex p then shortIn r.c k p else 0) named
        rwa [ite_eq_left (same ▸ facts.1)] at this
      have mine : shortBy r.c l ≤ shortIn r.c k r.portfolio.key :=
        Proofs.PortfolioMoney.le_sum (List.mem_filter.mpr ⟨member, decide_eq_true market⟩)
      have short : r.missing l ≤ shortBy r.c l := Nat.sub_le ..
      omega
  · have was : (r.m l).status = STATUS_RESOLVED := by
      unfold PortfolioText.Call.m
      rw [market]
      exact resolved
    rw [resolved_not_broke r which happ l member was, Nat.zero_min, Nat.add_zero] at paid
    exact UInt64.le_iff_toNat_le.mpr paid

/-! ### A trade and a takeover leave every bankruptcy buffer -/

open Percolator.Core.Proofs.TradeDone in
/-- **Ops 11 and 23.** -/
theorem trade {d : TradeText.Deal} {matcher : List Pubkey} (done : Done d matcher) {metas : List TxAccMeta}
    {dex k : Pubkey} (is : MarketOf d.before d.pid dex k) : Falls d.before d.after d.pid dex k metas := by
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
    exact .of_le (by rw [fd.market]; exact Nat.le_refl _)
  · have notOne : ∀ p, PortfolioOf d.before d.pid d.dex p → k ≠ p := fun p was e =>
      absurd (was.2.1.symm.trans (e ▸ is.2.1)) (by decide)
    exact .data (by rw [kept done (.inl is.1) (notOne _ done.records.1) (notOne _ done.records.2) traded])

open Percolator.Core.Proofs.TakeoverDone Percolator.Core.Proofs.TradeDone in
/-- **Op 15.** -/
theorem takeover {h : Hit} (done : TakeoverDone.Done h) {metas : List TxAccMeta} {dex k : Pubkey}
    (is : MarketOf h.before h.pid dex k) : Falls h.before h.after h.pid dex k metas := by
  obtain ⟨gains, other, m', x', y', p', q', -, -, -, -, market, -, -, rest⟩ := done.calculation
  by_cases here : k = h.market
  · subst here
    exact .of_le (by rw [market]; exact Nat.le_refl _)
  · have notOne : ∀ p, PortfolioOf h.before h.pid h.dex p → k ≠ p := fun p was e =>
      absurd (was.2.1.symm.trans (e ▸ is.2.1)) (by decide)
    refine .data (congrArg (·.data) (rest k ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨here, notOne _ done.records.1, notOne _ done.records.2.1⟩

end Percolator.Core.Proofs.BankruptcyBuffer

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.BankruptcyBuffer."
