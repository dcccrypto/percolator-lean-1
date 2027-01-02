import Percolator.Core.Proofs.History

/-!
# A market stays one until it has ended

The second thing each operation owes to the histories, beside `SaneOpStep` (`MarketOpStep`). A market stays a market of
the same DEX with the same number, rules and keys, and its status only moves forward: active, winding down, resolved.
It goes only when it has ended.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never

/-- What one step does with the date of the wind-down and the payout ratio: the status, the date and the ratio stay, and
a resolved market owes no more than before; or the wind-down starts and is dated with the slot of the step; or the
market is resolved in a later slot than the date, with the ratio of Op 16. -/
def Dated (now : UInt64) (a b : Rec.Market) : Prop :=
  (b.status = a.status ∧ b.windDownSlot = a.windDownSlot ∧ b.resolvedNum = a.resolvedNum ∧
    b.resolvedDen = a.resolvedDen ∧ (a.status = STATUS_RESOLVED → b.totalPosPnl ≤ a.totalPosPnl)) ∨
  (a.status = STATUS_ACTIVE ∧ b.status = STATUS_WINDDOWN ∧ b.windDownSlot = now) ∨
  (a.status = STATUS_WINDDOWN ∧ b.status = STATUS_RESOLVED ∧ a.windDownSlot < now ∧ a.activeLegs = 0 ∧
    b.resolvedNum = min a.realizedPool a.totalPosPnl ∧ b.resolvedDen = a.totalPosPnl ∧ b.totalPosPnl = a.totalPosPnl)

structure MarketsLast (pid : Pubkey) (c c' : Chain) : Prop where
  stays : ∀ dex k, MarketOf c pid dex k →
    (MarketOf c' pid dex k ∧ OnlyMarketCounters (marketAt c k) (marketAt c' k) ∧
      (marketAt c k).status ≤ (marketAt c' k).status ∧ (marketAt c' k).status ≤ STATUS_RESOLVED) ∨
    (Ended (marketAt c k) ∧ (c'.acctOrEmpty k).data.size = 0)
  /-- A new market is active. -/
  opens : ∀ dex k, MarketOf c' pid dex k → MarketOf c pid dex k ∨ (marketAt c' k).status = STATUS_ACTIVE
  dated : ∀ dex k, MarketOf c pid dex k → MarketOf c' pid dex k → Dated c.slot (marketAt c k) (marketAt c' k)

/-- Every market has one of the three statuses. -/
def Statuses (c : Chain) (pid : Pubkey) : Prop :=
  ∀ dex k, MarketOf c pid dex k → (marketAt c k).status ≤ STATUS_RESOLVED

/-- One for each `IxOp`. -/
def MarketOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId → (∀ dex, Positions.Sane c dep.progId dex) →
  Statuses c dep.progId → byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
  MarketsLast dep.progId c c'

/-- About the handler's own attempts, as `opStep_of_handler`. -/
theorem marketOpStep_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (dep : Deployment) (d : Attempt run op 0), d.ok → d.pid = dep.progId →
      Reached Percolator.Core.program dep d.c → Numbered d.c d.pid → (∀ dex, Positions.Sane d.c d.pid dex) →
      Statuses d.c d.pid → MarketsLast d.pid d.c d.committed) : MarketOpStep op :=
  fun dep _ _ _ _ _ _ reached numbered sane statuses byte step =>
    of_handler routed (Q := MarketsLast dep.progId) reached byte step fun d ok pid same =>
      pid ▸ each dep d ok pid (same ▸ reached) (pid ▸ same ▸ numbered) (pid ▸ same ▸ sane) (pid ▸ same ▸ statuses)

end Percolator.Core.Proofs.Never
