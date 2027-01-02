import Percolator.Core.Audit.Resolve

/-!
# The markets count exactly what the portfolios hold

`Positions.Sane` says that a number of a market is AT LEAST the sum over the positions. Resolving needs the number to be
0 when the last position is gone, so here it says EQUAL. This stands next to `Sane`: an operation that needs neither
does not have to prove it.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Exact
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Resolve (Covered)

/-- One market counts its positions, long units, short units, open positions and unpaid gains, as these portfolios hold
    them. -/
def Counted (c : Chain) (ps : List Pubkey) (k : Pubkey) : Prop :=
  let m := marketAt c k
  heldIn c ps k (units SIDE_LONG) = m.rawBasisLong.toNat ∧
  heldIn c ps k (units SIDE_SHORT) = m.rawBasisShort.toNat ∧
  heldIn c ps k (fun l => if l.side = SIDE_FLAT then 0 else 1) = m.activeLegs.toNat ∧
  heldIn c ps k (·.posPnl.toNat) = m.totalPosPnl.toNat

/-- `ps` names each portfolio of the DEX that has a position, once, and every market of the DEX counts exactly what
    they hold. A resolved market can pay every gain at its ratio. -/
def ExactCounts (c : Chain) (pid dex : Pubkey) : Prop :=
  (∃ ps : List Pubkey, ps.Nodup ∧ (∀ p ∈ ps, PortfolioOf c pid dex p) ∧
    (∀ p, PortfolioOf c pid dex p → positions c p ≠ [] → p ∈ ps) ∧
    ∀ k, MarketOf c pid dex k → Counted c ps k) ∧
  ∀ k, MarketOf c pid dex k → (marketAt c k).status = STATUS_RESOLVED → Covered (marketAt c k)

end Percolator.Core.Audit.Exact
