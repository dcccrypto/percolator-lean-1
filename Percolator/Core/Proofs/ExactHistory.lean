import Percolator.Core.Proofs.HistoryRun
import Percolator.Core.Proofs.ExactPayments

/-! # `ExactCounts` in every history -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exact
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact
open Percolator.Core.Proofs.Never (OpsStep Quiet Numbered of_handler along reached_sane)

/-- A step without a call of this program. -/
theorem exact_quiet {pid dex : Pubkey} {c c' : Chain} (quiet : Quiet pid c c') (sane : Sane c pid dex)
    (was : ExactCounts c pid dex) : ExactCounts c' pid dex := by
  have funded : ∀ k, MarketOf c pid dex k ∨ PortfolioOf c pid dex k → (c.acctOrEmpty k).lamports ≠ 0 :=
    fun k is => sane.2.2.2 k (.inr is)
  have same : ∀ k, MarketOf c pid dex k ∨ PortfolioOf c pid dex k ∨ MarketOf c' pid dex k ∨ PortfolioOf c' pid dex k →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    intro k is
    have new : MarketOf c' pid dex k ∨ PortfolioOf c' pid dex k →
        (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
      intro after
      have owned : (c'.acctOrEmpty k).owner = pid := after.elim (·.1) (·.1)
      have owner := quiet.records dex k (after.imp id .inl)
      exact ⟨owner, quiet.data k (owner ▸ owned) owned⟩
    have old : MarketOf c pid dex k ∨ PortfolioOf c pid dex k →
        (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
      intro before
      have owner : (c.acctOrEmpty k).owner = pid := before.elim (·.1) (·.1)
      obtain ⟨owned, data, -⟩ := quiet.stays k owner (funded k before)
      exact ⟨owned.trans owner.symm, data⟩
    rcases is with h | h | h | h
    · exact old (.inl h)
    · exact old (.inr h)
    · exact new (.inl h)
    · exact new (.inr h)
  refine of_records was (fun k => ⟨fun h => ?_, fun h => ?_⟩) (fun k => ⟨fun h => ?_, fun h => ?_⟩)
    fun k is => (same k (is.imp id .inl)).2
  · obtain ⟨owner, data⟩ := same k (.inr (.inr (.inl h)))
    unfold MarketOf marketAt at h ⊢
    rwa [owner, data] at h
  · obtain ⟨owner, data⟩ := same k (.inl h)
    unfold MarketOf marketAt at h ⊢
    rwa [owner, data]
  · obtain ⟨owner, data⟩ := same k (.inr (.inr (.inr h)))
    unfold PortfolioOf portfolioAt at h ⊢
    rwa [owner, data] at h
  · obtain ⟨owner, data⟩ := same k (.inr (.inl h))
    unfold PortfolioOf portfolioAt at h ⊢
    rwa [owner, data]

/-- The end of a transaction removes accounts without SOL; `Sane` says no record is one. -/
theorem exact_committed {c c' : Chain} {pid dex : Pubkey} (sane : Sane c' pid dex)
    (was : ExactCounts (removeEmptied c c') pid dex) : ExactCounts c' pid dex := by
  have each : ∀ k, (removeEmptied c c').acctOrEmpty k = c'.acctOrEmpty k ∨
      ((removeEmptied c c').acctOrEmpty k).data.size = 0 ∧ (c'.acctOrEmpty k).lamports = 0 := by
    intro k
    cases get : c'.accts k with
    | none => exact .inl (by simp only [Chain.acctOrEmpty, removeEmptied, get])
    | some a =>
      by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty k) (c.acctOrEmpty k)
      · have removed : (removeEmptied c c').accts k = none := by
          simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
        refine .inr ⟨by simp only [Chain.acctOrEmpty, removed]; rfl, ?_⟩
        have now : c'.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [now]
        exact gone.1
      · have found : (removeEmptied c c').accts k = some a := by
          simp only [removeEmptied, get, gone, ↓reduceIte]
        exact .inl (by simp only [Chain.acctOrEmpty, found, get])
  have same : ∀ k, MarketOf c' pid dex k ∨ PortfolioOf c' pid dex k ∨ MarketOf (removeEmptied c c') pid dex k ∨
      PortfolioOf (removeEmptied c c') pid dex k → c'.acctOrEmpty k = (removeEmptied c c').acctOrEmpty k := by
    intro k is
    rcases each k with eq | ⟨empty, broke⟩
    · exact eq.symm
    have none : ∀ n : Nat, ((removeEmptied c c').acctOrEmpty k).data.size = n → n = 0 := fun n h => h.symm.trans empty
    rcases is with h | h | h | h
    · exact absurd broke (sane.2.2.2 k (.inr (.inl h)))
    · exact absurd broke (sane.2.2.2 k (.inr (.inr h)))
    · exact absurd (none _ h.2.1) (by decide)
    · exact absurd (none _ h.2.1) (by decide)
  refine of_records was (fun k => ⟨fun h => ?_, fun h => ?_⟩) (fun k => ⟨fun h => ?_, fun h => ?_⟩)
    fun k is => congrArg (·.data) (same k (.inr (.inr is)))
  · have eq := same k (.inl h)
    unfold MarketOf marketAt at h ⊢
    rwa [eq] at h
  · have eq := same k (.inr (.inr (.inl h)))
    unfold MarketOf marketAt at h ⊢
    rwa [eq]
  · have eq := same k (.inr (.inl h))
    unfold PortfolioOf portfolioAt at h ⊢
    rwa [eq] at h
  · have eq := same k (.inr (.inr (.inr h)))
    unfold PortfolioOf portfolioAt at h ⊢
    rwa [eq]

/-- What one operation must show for `ExactCounts` to hold in every history. -/
def ExactStep (op : UInt8) : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
  (∀ dex, Sane c dep.progId dex) → (∀ dex, Sane c' dep.progId dex) → (∀ dex, ExactCounts c dep.progId dex) →
  ∀ dex, ExactCounts c' dep.progId dex

theorem exactStep_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → (∀ dex, ExactCounts d.c d.pid dex) →
      ∀ dex, ExactCounts d.after d.pid dex) : ExactStep op :=
  fun dep c c' _ _ _ _ reached byte step sane sane' was =>
    of_handler routed (Q := fun a b => a = c → (∀ dex, Sane b dep.progId dex) → ∀ dex, ExactCounts b dep.progId dex)
      reached byte step (fun d ok pid _ same saneAfter dex => by
        have after := each d ok (fun x => by rw [pid, same]; exact sane x) (fun x => by rw [pid, same]; exact was x) dex
        rw [d.after_eq ok, pid] at after
        exact exact_committed (saneAfter dex) after) rfl sane'

theorem exactStep_of_committed {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → (∀ dex, ExactCounts d.c d.pid dex) →
      ∀ dex, ExactCounts d.committed d.pid dex) : ExactStep op :=
  fun dep c c' _ _ _ _ reached byte step sane _ was =>
    of_handler routed (Q := fun a b => a = c → ∀ dex, ExactCounts b dep.progId dex)
      reached byte step (fun d ok pid _ same dex => by
        have now := each d ok (fun x => by rw [pid, same]; exact sane x) (fun x => by rw [pid, same]; exact was x) dex
        rwa [pid] at now) rfl

/-- **In every history of the program, every DEX counts exactly**, if each operation of the table does its part. -/
theorem reached_exact (ops : OpsStep) (each : ∀ op ∈ rows.map Prod.fst, ExactStep op) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) : ∀ dex, ExactCounts c dep.progId dex := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  have start : Reached Percolator.Core.program dep c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  have numbered : Numbered c₀ dep.progId :=
    ⟨fun d is => absurd is.1 (fresh.unowned d), fun _ k is => absurd is.1 (fresh.unowned k), fun _ k is => absurd is.1 (fresh.unowned k)⟩
  have empty : ∀ dex, ExactCounts c₀ dep.progId dex := fun dex =>
    ⟨⟨[], List.nodup_nil, fun p m => absurd m List.not_mem_nil, fun p is => absurd is.1 (fresh.unowned p),
      fun k is => absurd is.1 (fresh.unowned k)⟩, fun k is => absurd is.1 (fresh.unowned k)⟩
  refine (along ops (Inv := fun a => ∀ dex, ExactCounts a dep.progId dex) path start numbered empty
    fun a b r n _ what was => ?_).2
  have sane := (reached_sane ops r).2
  rcases what with quiet | ⟨metas, sg, data, calls, -, one⟩
  · exact fun dex => exact_quiet quiet (sane dex) (was dex)
  have listed : byteArrayRead data 0 ∈ rows.map Prod.fst := by
    obtain ⟨bounds, ran⟩ := one.ran
    rw [r.1] at ran
    exact (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  have after := (ops dep a b metas sg data calls r n sane one).2
  exact each _ listed dep a b metas sg data calls r rfl one sane after was

end Percolator.Core.Proofs.Exact
