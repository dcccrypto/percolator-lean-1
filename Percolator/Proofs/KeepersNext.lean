import Percolator.Proofs.KeepersRun

/-! # The step: one more refresh keeps the invariant -/
set_option autoImplicit false

namespace Percolator.Proofs.Keepers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions Percolator.Audit.Keepers
open Percolator.Core.Audit.PortfolioText (Call resultOf)
open Percolator.Core.Proofs.Words Percolator.Core.Proofs.PortfolioThen

attribute [local irreducible] positionIn

theorem lacks_below_all (c : Chain) (p : Pubkey) :
    lacksBelow c p (2 ^ 64) = lacksAll c p := by
  unfold lacksBelow lacksAll all below
  refine over_congr fun i _ => ?_
  have lt : number c p i < 2 ^ 64 := (slot c p i).marketId.toNat_lt
  simp only [lt, decide_true, ↓reduceIte]

/-- What a call does to the accounts: only the data of the portfolio and of its markets, and in a market only the
money words. -/
theorem refresh_frame {r : Call IxOp.refreshLeg} (h : r.Happened) :
    (∀ k, { r.after.acctOrEmpty k with data := (r.c.acctOrEmpty k).data } = r.c.acctOrEmpty k) ∧
    (∀ k, k ≠ r.portfolio.key → (∀ l ∈ r.mine, l.market ≠ k) → r.after.acctOrEmpty k = r.c.acctOrEmpty k) ∧
    (∀ l ∈ r.mine, l.market ≠ r.portfolio.key ∧
      (r.after.acctOrEmpty l.market).data.size = (r.c.acctOrEmpty l.market).data.size ∧
      ∀ i, Off i → byteArrayRead (r.after.acctOrEmpty l.market).data i =
        byteArrayRead (r.c.acctOrEmpty l.market).data i) := by
  obtain ⟨only, mine_, markets⟩ := Percolator.Core.Proofs.PortfolioRan.onlyTheseAccounts r (.inl rfl) h.1
  obtain ⟨-, isP, perm, -, each⟩ := Percolator.Core.Proofs.PortfolioRan.wholePortfolio r (.inl rfl) h
  have ran := Percolator.Core.Proofs.PortfolioRan.refresh_ran h.1
  have wf := Percolator.Core.Impl.PortfolioProgram.refresh.wellFormed
  have outside (k : Pubkey) (a : k ≠ r.portfolio.key) (b : k ∉ r.markets.map (·.key)) :
      r.after.acctOrEmpty k = r.c.acctOrEmpty k :=
    r.after_of_onlyChanges h.1 only (by
      rw [List.mem_cons]
      exact fun g => g.elim a b)
  have market (k : Pubkey) (listed : k ∈ r.markets.map (·.key)) :
      k ≠ r.portfolio.key ∧
      (r.after.acctOrEmpty k) = { r.c.acctOrEmpty k with data := (r.after.acctOrEmpty k).data } ∧
      (r.after.acctOrEmpty k).data.size = (r.c.acctOrEmpty k).data.size ∧
      ∀ i, Off i → byteArrayRead (r.after.acctOrEmpty k).data i = byteArrayRead (r.c.acctOrEmpty k).data i := by
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp listed
    obtain ⟨v, new, -⟩ := Percolator.Core.Impl.PortfolioWalk.refresh.attempt_passed wf r ran h.1 Rec.Market.readBytes
      member
    obtain ⟨m, -, -, isAt⟩ := Percolator.Core.Proofs.PortfolioAttempt.mem_passed member
    have old : r.c.acctOrEmpty a.key = a.old := by rw [isAt]; rfl
    have now : r.after.acctOrEmpty a.key = a.new := by rw [isAt]; rfl
    refine ⟨fun same => ?_, ?_, ?_, fun i off => ?_⟩
    · have x := (each a member).1
      have market := (Percolator.Core.Proofs.PortfolioAttempt.facts (cap := (·.c)) (mk := fun _ next => next) wf r
          ran).1.market a member
      have size := market.1.2.1
      rw [same, isP.2.1] at size
      exact absurd size (by decide)
    · rw [old, now, new]
    · rw [old, now, new]
      dsimp only
      rw [afterWrites_eq, put_size]
    · rw [old, now, new]
      dsimp only
      rw [afterWrites_eq]
      refine byte_other (fun w m => ?_) _
      change w ∈ [(Rec.Market.realizedPoolOff, v.cash), (Rec.Market.crossMarginBufferOff, v.crossMarginBuffer),
        (Rec.Market.totalPosPnlOff, v.owed), (Rec.Market.crossMarginLentOff, v.lent)] at m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      unfold Off at off
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at off
      rcases m with rfl | rfl | rfl | rfl
      · exact off.1
      · exact off.2.1
      · exact off.2.2.1
      · exact off.2.2.2
  refine ⟨fun k => ?_, fun k a b => outside k a fun listed => ?_, fun l member => ?_⟩
  · by_cases isMine : k = r.portfolio.key
    · subst isMine
      have := mine_.2.1
      change r.after.acctOrEmpty r.portfolio.key =
        { r.c.acctOrEmpty r.portfolio.key with data := (r.after.acctOrEmpty r.portfolio.key).data } at this
      rw [this]
    by_cases listed : k ∈ r.markets.map (·.key)
    · rw [(market k listed).2.1]
    rw [outside k isMine listed]
  · obtain ⟨l, inMine, is⟩ := List.mem_map.mp (perm.mem_iff.mp listed)
    exact b l inMine is
  · have listed : l.market ∈ r.markets.map (·.key) := perm.mem_iff.mpr (List.mem_map.mpr ⟨l, member, rfl⟩)
    obtain ⟨a, -, b, c⟩ := market _ listed
    exact ⟨a, b, c⟩

end Percolator.Proofs.Keepers
