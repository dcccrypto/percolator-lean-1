import Percolator.Core.Proofs.TakeoverCalls
import Percolator.Core.Proofs.TakeoverCallWorks
import Percolator.Core.Proofs.TakeoverExamples
open Percolator Percolator.Core.Audit.TakeoverText Percolator.Core.Proofs

theorem all_takeover_promises : Promises ∧ PromisesNV :=
  ⟨⟨TakeoverCalls.onlyIf, TakeoverCalls.works, TakeoverCalls.takesWhatIsNeeded, TakeoverCalls.everyPieceHelps,
    TakeoverCalls.noTinyPieces, TakeoverCalls.theFee, TakeoverCalls.piecesCostNoMore,
    TakeoverCalls.onlyThisPositionMoves, TakeoverCalls.marketStays, TakeoverCalls.othersKeepTheirs,
    TakeoverCalls.takerCanCarryIt, TakeoverCalls.onlyTheseAccounts⟩, promisesNV⟩
#print axioms all_takeover_promises

-- the lie is really there: in a keyed market the only thing ever needed is everything
open Percolator.Core.Impl Percolator.Core.Impl.Takeover LeanSVM.Verify.Query in
theorem liar_enough (t : TradeStep.Terms) (feeBps short n : UInt64) (s : Settle.Side)
    (big : 1000000 < t.minMargin) (hs : short ≠ 0) (h : (enoughFor t feeBps s short).eval = .ok n) :
    n = Settle.most := by
  simp only [enoughFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  rw [if_pos ⟨big, hs⟩] at h
  exact h.symm
#print axioms liar_enough

-- on the page's own words: in a keyed market everything is "needed" from a lock that lacks anything
open Percolator.Core.Impl Percolator.Core.Impl.Takeover LeanSVM.Verify.Query in
theorem liar_needs_all (h : Hit) (big : 1000000 < h.m.minMm) (hs : h.x.cachedMm - h.x.lockedMm ≠ 0)
    (fits : h.held ≤ 2 ^ 64 - 1) : h.needed = h.held := by
  have e : h.enough = 2 ^ 64 - 1 := by
    unfold Hit.enough Hit.number
    split
    · rename_i n hn
      rw [liar_enough h.terms h.m.liqFeeBps _ n h.side big hs hn]; rfl
    · rfl
  have : h.held - max h.smallest h.enough ≤ h.smallest := by omega
  unfold Hit.needed
  simp only [this, if_true]
#print axioms liar_needs_all

-- the same numbers as the page's example markets (price 100, mm 5%, fee 1%), minMm = 2 dollars,
-- a position of 1000 dollars that lacks 1 dollar of its 50 dollar lock
def tm : Percolator.Core.Impl.TradeStep.Terms :=
  { mark := 100000000, imBps := 1000, mmBps := 500, minMargin := 2000000, lendBps := 0, active := true,
    feeBps := 0, maxContracts := 0, premTop := 0, premSpeed := 0, lastSlot := 0, premium := false }
#eval match (Percolator.Core.Impl.Takeover.smallestPiece tm 100 ⟨0, 10000000, 10000000⟩).eval with
  | .ok s => (match (Percolator.Core.Impl.Takeover.needed tm 100 ⟨0, 10000000, 10000000⟩ 10000000 1000000 s).eval with
    | .ok n => s!"smallest {s} needed {n} of 10000000" | _ => "err") | _ => "err"
