import Percolator.Core.Proofs.TakeoverCalls
import Percolator.Core.Proofs.TakeoverCallWorks
import Percolator.Core.Proofs.TakeoverExamples
open Percolator Percolator.Core.Audit.TakeoverText Percolator.Core.Proofs

theorem bundle_a : Promises ∧ PromisesNV :=
  ⟨⟨TakeoverCalls.onlyIf, TakeoverCalls.works, TakeoverCalls.takesWhatIsNeeded, TakeoverCalls.everyPieceHelps,
    TakeoverCalls.noTinyPieces, TakeoverCalls.theFee, TakeoverCalls.piecesCostNoMore,
    TakeoverCalls.onlyThisPositionMoves, TakeoverCalls.marketStays, TakeoverCalls.othersKeepTheirs,
    TakeoverCalls.takerCanCarryIt, TakeoverCalls.onlyTheseAccounts⟩, promisesNV⟩
#print axioms bundle_a

open Percolator.Core.Impl Percolator.Core.Impl.Takeover LeanSVM.Verify.Query in
theorem lemma_e (t : TradeStep.Terms) (feeBps short n : UInt64) (s : Settle.Side)
    (big : 1000000 < t.minMargin) (hs : short ≠ 0) (h : (enoughFor t feeBps s short).eval = .ok n) :
    n = Settle.most := by
  simp only [enoughFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  rw [if_pos ⟨big, hs⟩] at h
  exact h.symm
#print axioms lemma_e

open Percolator.Core.Impl Percolator.Core.Impl.Takeover LeanSVM.Verify.Query in
theorem lemma_n (h : Hit) (big : 1000000 < h.m.minMm) (hs : h.x.cachedMm - h.x.lockedMm ≠ 0)
    (fits : h.held ≤ 2 ^ 64 - 1) : h.needed = h.held := by
  have e : h.enough = 2 ^ 64 - 1 := by
    unfold Hit.enough Hit.number
    split
    · rename_i n hn
      rw [lemma_e h.terms h.m.liqFeeBps _ n h.side big hs hn]; rfl
    · rfl
  have : h.held - max h.smallest h.enough ≤ h.smallest := by omega
  unfold Hit.needed
  simp only [this, if_true]
#print axioms lemma_n
