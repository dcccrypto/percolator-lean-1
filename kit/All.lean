import Percolator.Core.Proofs.TakeoverCalls
import Percolator.Core.Proofs.TakeoverCallWorks
import Percolator.Core.Proofs.TakeoverExamples
open Percolator.Core.Audit.TakeoverText Percolator.Core.Proofs
theorem all_twelve : Promises ∧ PromisesNV :=
  ⟨⟨TakeoverCalls.onlyIf, TakeoverCalls.works, TakeoverCalls.takesWhatIsNeeded, TakeoverCalls.everyPieceHelps,
    TakeoverCalls.noTinyPieces, TakeoverCalls.theFee, TakeoverCalls.piecesCostNoMore,
    TakeoverCalls.onlyThisPositionMoves, TakeoverCalls.marketStays, TakeoverCalls.othersKeepTheirs,
    TakeoverCalls.takerCanCarryIt, TakeoverCalls.onlyTheseAccounts⟩, promisesNV⟩
#print axioms all_twelve
