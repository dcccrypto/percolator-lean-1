import Percolator.Audit.Keepers
import Percolator.Core.Proofs.PortfolioRan
import Percolator.Core.Proofs.PortfolioTotals
import Percolator.Core.Proofs.PortfolioAgain
import Percolator.Core.Proofs.ClearPositionFacts
import Percolator.Core.Proofs.ClearPositionWorks
import Percolator.Core.Proofs.ClearPositionSane
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.TakeoverCallWorks
import Percolator.Core.Proofs.PayIn
import Percolator.Reward.Proofs.SettleEpochWorks
import Percolator.Reward.Proofs.StartEpochWorks
import Percolator.Oracles.Proofs.AdapterRecordPromises
import Percolator.Oracles.Proofs.AdapterCrankPromises
import Percolator.Oracles.Proofs.EwmaCrankPromises
import Percolator.BufferPools.Proofs.InitPoolPromises

/-! # Proofs of the sentences of `Audit/Keepers` that other pages have, and of one price in a slot -/
set_option autoImplicit false

namespace Percolator.Proofs.Keepers
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Audit.Keepers

theorem nobodyIsNamed : NobodyIsNamed :=
  ⟨Core.Proofs.PortfolioRan.onlyTheStateDecides, Core.Proofs.ClearPosition.onlyIf,
    Core.Proofs.ClearPosition.itWorks, Cranks.windDown_works, Resolve.resolve_works, Resolve.claim_works,
    OwnerOps.market_works, Core.Proofs.TakeoverCalls.works, PayIn.works,
    Reward.Proofs.SettleEpoch.works, Reward.Proofs.StartEpoch.works,
    Oracles.Proofs.AdapterRecordPromises.whoCan, Oracles.Proofs.AdapterCrankPromises.whoCan,
    Oracles.Proofs.EwmaCrankPromises.whoCan, BufferPools.Proofs.InitPoolPromises.onlyAndAlways⟩

theorem onlyTheirAccounts : OnlyTheirAccounts :=
  ⟨Core.Proofs.PortfolioRan.onlyTheseAccounts, Core.Proofs.ClearPosition.closesOnePosition, Cranks.windDown_effect,
    Resolve.resolve_effect, Resolve.claim_effect, OwnerOps.market_effect,
    Core.Proofs.TakeoverCalls.onlyTheseAccounts,
    Reward.Proofs.SettleEpoch.nothingElseChanges, Reward.Proofs.StartEpoch.nothingElseChanges,
    Oracles.Proofs.AdapterRecordPromises.nothingElse, Oracles.Proofs.AdapterCrankPromises.nothingElse,
    Oracles.Proofs.EwmaCrankPromises.nothingElse, PayIn.goalGetsIt, BufferPools.Proofs.InitPoolPromises.payerPays⟩

theorem onePriceInASlot : OnePriceInASlot := by
  intro d e limits ok same limits' slot second
  have first := ((Cranks.price_works d limits).mp ok)
  have after := Cranks.price_effect d limits ok
  have allowed := (Cranks.price_works e limits').mp second
  have later : e.mkt.before.lastOracleSlot < e.c.slot := allowed.2.2.2.2.2.2.2.2.1
  rw [same, after.1, slot] at later
  exact absurd later (UInt64.lt_irrefl _)

end Percolator.Proofs.Keepers
