import Percolator.Core.Proofs.CloseEmptied
import Percolator.Audit.ChecksInside
import Percolator.Core.Proofs.InitDex
import Percolator.Core.Proofs.CreateMarket
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.WithdrawCollateral
import Percolator.Core.Proofs.WithdrawRead
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.ClearPosition
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.PortfolioRan
import Percolator.Core.Proofs.TradeWithMatcher
import Percolator.Core.Proofs.TradeSigned
import Percolator.Core.Proofs.TakeoverDirect

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator.Core Percolator.Core.Impl
open LeanSVM.Verify.VerifiedHandler

/-- A row that is a declared handler for `n` accounts. -/
private theorem row {k n : Nat} {len : UInt64} {α β : Type} {run : Ptr → SolanaM Unit}
    (h : UInt64 → Handler k (Fin n) len α β) (dupErr tooMany : UInt64)
    (is : run = exactly n (Handler.entry h getClockSlot dupErr) tooMany)
    (bounded : ∀ slot, (h slot).toUpdateN.Bounded) : ChecksInside run :=
  is ▸ .exactly _ _ (.handler h dupErr bounded)

/-- `entry_eq` for a row that checks the number of accounts. -/
private theorem unrolled {n : Nat} {tooMany : UInt64} {a b : Ptr → SolanaM Unit} (same : ∀ i, a i = b i) :
    exactly n a tooMany = exactly n b tooMany :=
  congrArg (fun e => exactly n e tooMany) (funext same)

section Offers
open LeanSVM.Verify.OfferCall

variable {n : Nat} {len : UInt64} {la lr lm ll room : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ] (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
  {ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit}
  {askWork work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit}

/-- A batch of trades with a quoter. -/
private theorem quoted {call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit} {reserve : UInt64}
    (is : Join.Compiled h ask step top call room reserve askWork work) :
    ChecksInside (main h ask step top call room getClockSlot) :=
  .offers h ask step top _ room is.readBounded is.fits.answerBounded

/-- A batch of trades without. -/
private theorem direct (is : Join.Direct h ask step top room askWork work) :
    ChecksInside (mainDirect h ask step top room getClockSlot) :=
  .offers h ask step top _ room is.readBounded is.fits.answerBounded

end Offers

theorem coreChecksInside : CoreChecksInside := by
  have table : Core.program = dispatchRows Core.rows Err.invalidInstructionData := rfl
  unfold CoreChecksInside
  rw [table]
  refine .table _ _ fun r member => ?_
  simp only [Core.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have is : initDexEntry = exactly InitDexAcc.count initDexBody Err.invalidArgument := rfl
    rw [is, Core.Proofs.InitDex.body_eq]
    exact .exactly _ _ (.signed _ _ _ _ fun signer now => Core.Proofs.InitDex.bounded signer now)
  · exact row _ _ _ Core.Proofs.CreateMarket.entryIs Core.Proofs.CreateMarket.bounded
  · exact row _ _ _ Core.Audit.Cranks.priceEntry_eq Core.Audit.Cranks.price_bounded
  · exact row _ _ _ Core.Audit.Cranks.initEntry_eq Core.Audit.Cranks.init_bounded
  · exact row _ _ _ (unrolled fun _ => DslEvent.verifiedBody_eq ..) (Core.Audit.PayIn.bounded .portfolio)
  · have is : Withdraw.withdrawEntry = Handler.entry Withdraw.withdraw getClockSlot PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq ..
    rw [is]
    exact .handler _ _ Core.Proofs.Withdraw.bounded
  · exact row _ _ _ (unrolled fun _ => DslEvent.verifiedBody_eq ..) (Core.Audit.PayIn.bounded .crossMarginBuffer)
  · exact row _ _ _ Core.Audit.PotPayout.crossMarginBufferEntry_eq (Core.Audit.PotPayout.bounded .crossMarginBuffer)
  · rw [PortfolioProgram.refresh.entry_eq]
    exact .walk _ PortfolioProgram.refresh.wellFormed.bounded
  · rw [Trade.entry_is]
    exact direct _ Trade.direct
  · rw [PortfolioProgram.closeBroken.entry_eq]
    exact .walk _ PortfolioProgram.closeBroken.wellFormed.bounded
  · exact row _ _ _ Core.Proofs.ClearPosition.entry_eq Core.Proofs.ClearPosition.bounded
  · exact row _ _ _ Core.Audit.Cranks.windDownEntry_eq Core.Audit.Cranks.windDown_bounded
  · rw [TakeoverProgram.entry_is]
    exact direct _ TakeoverProgram.direct
  · exact row _ _ _ Core.Audit.Resolve.resolveEntry_eq Core.Audit.Resolve.resolve_bounded
  · exact row _ _ _ Core.Audit.Resolve.claimEntry_eq Core.Audit.Resolve.claim_bounded
  · exact row _ _ _ Core.Audit.OwnerOps.portfolioEntry_eq Core.Audit.OwnerOps.portfolio_bounded
  · exact row _ _ _ Core.Audit.PotPayout.claimEntry_eq (Core.Audit.PotPayout.bounded .reward)
  · exact row _ _ _ Core.Audit.OwnerOps.matcherEntry_eq Core.Audit.OwnerOps.matcher_bounded
  · rw [TradeWithMatcher.entry_is]
    exact quoted _ TradeWithMatcher.compiled
  · exact row _ _ _ (unrolled fun _ => DslEvent.verifiedBody_eq ..) (Core.Audit.PayIn.bounded .bankruptcyBuffer)
  · exact row _ _ _ Core.Audit.PotPayout.bankruptcyBufferEntry_eq (Core.Audit.PotPayout.bounded .bankruptcyBuffer)
  · exact row _ _ _ Core.Audit.OwnerOps.marketEntry_eq Core.Audit.OwnerOps.market_bounded
  · exact row _ _ _ Core.Audit.CloseEmptiedText.entry_eq Core.Audit.CloseEmptiedText.bounded

end Percolator
