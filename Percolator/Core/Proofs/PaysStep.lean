import Percolator.Core.Proofs.History
import Percolator.Core.Proofs.InitDex

/-!
# A market pays only its own

What each operation owes to 2b of the headline page (`PaysOpStep`), and 2b from it (`paysOnlyItsOwn`). 2b assumes
only a sane DEX, so this does too.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Pays

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- What a fall of a market's money is for. -/
def Payee (c : Chain) (pid dex k : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey) : Prop :=
  (∃ m ∈ metas, PortfolioOf c pid dex m.key ∧ k ∈ marketKeys c m.key) ∨
  (marketAt c k).crossMarginBufferAuth ∈ sg ∨ (marketAt c k).bankruptcyBufferAuth ∈ sg ∨
      (marketAt c k).rewardRecipient ∈ sg

/-- One for each `IxOp`. -/
def PaysOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → MarketOf c dep.progId dex k →
  owedBy c' dep.progId dex k < owedBy c dep.progId dex k → Payee c dep.progId dex k metas sg

/-- A successful call with first byte `op` is an attempt of the handler of that row. -/
theorem of_call {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    {dep : Deployment} {c c' : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} {Q : Chain → Prop} (entry : dep.entrypoint = Percolator.Core.program)
    (byte : byteArrayRead data 0 = op) (step : EntryStep dep c (.ours metas sg data calls) c')
    (each : ∀ d : Attempt run op 0, d.ok → d.pid = dep.progId → d.c = c → d.metas = metas → d.sg = sg →
      Q d.committed) : Q c' := by
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have long := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).1
  cases step with
  | ours policy signed _ unlinked done recorded accepted =>
    rename_i cpi linked returns post _
    let d : Attempt run op 0 :=
      ⟨c, dep.progId, sg, data, metas, cpi, linked, returns, Nat.zero_le _, bounds, ⟨long, byte⟩, policy, unlinked⟩
    have ok : d.ok := ⟨post, (routed _ _ _ _ _ d.start d.fits rfl long byte).symm.trans (entry ▸ done), accepted⟩
    have after : d.committed = commitIx c metas sg post := by
      unfold Attempt.committed
      rw [d.result_of_run ((routed _ _ _ _ _ d.start d.fits rfl long byte).symm.trans (entry ▸ done))
        accepted]
    have result := each d ok rfl rfl rfl rfl
    rwa [after] at result

theorem of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex k, Sane d.c d.pid dex → MarketOf d.c d.pid dex k →
      owedBy d.committed d.pid dex k < owedBy d.c d.pid dex k → Payee d.c d.pid dex k d.metas d.sg) :
    PaysOpStep op := by
  intro dep dex k c c' metas sg data calls entry sane byte step is falls
  refine of_call routed (Q := fun b => owedBy b dep.progId dex k < owedBy c dep.progId dex k →
    Payee c dep.progId dex k metas sg) entry byte step (fun d ok pid same ms sgs less => ?_) falls
  have := each d ok dex k (by rw [pid, same]; exact sane) (by rw [pid, same]; exact is) (by rw [pid, same]; exact less)
  rwa [pid, same, ms, sgs] at this

/-- **2b of the headline page.** -/
theorem paysOnlyItsOwn (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, PaysOpStep op) : PaysOnlyItsOwn := by
  intro dep dex k c c' metas sg ⟨entry, sane, data, calls, step⟩ is falls
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  exact each _ listed dep dex k c c' metas sg data calls entry sane rfl step is falls

/-- An account that still has data is not removed. -/
theorem committed_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {k : Pubkey} (long : (d.after.acctOrEmpty k).data.size ≠ 0) :
    d.committed.acctOrEmpty k = d.after.acctOrEmpty k := by
  rw [d.after_eq ok] at long ⊢
  rcases InitDex.emptied d.c d.committed k with same | gone
  · exact same.symm
  · exact absurd gone long

end Percolator.Core.Proofs.Pays
