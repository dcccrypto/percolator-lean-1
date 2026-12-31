import Percolator.Core.Audit.Positions
import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.PortfolioUpToDate
import Percolator.Core.Impl.PortfolioWalk

/-! # The money of a DEX fits in one field

All of it is in one vault, and a vault holds less than 2^64 tokens. So sums over different accounts cannot overflow. -/
set_option autoImplicit false
namespace Percolator.Core.Proofs.MoneyFits

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Impl.PortfolioWalk (Place seen)

variable {c : Chain} {pid dex vault : Pubkey}

theorem tokens_lt (k : Pubkey) : tokens c k < 2 ^ 64 := by
  unfold tokens
  dsimp only
  split
  · exact UInt64.toNat_lt _
  · decide

/-- What different accounts record fits in one field together. -/
theorem recorded_fits (b : VaultCovers c pid dex vault) {ks : List Pubkey} (once : ks.Nodup) :
    owedByAll c pid dex ks < 2 ^ 64 := Nat.lt_of_le_of_lt (b ks once) (tokens_lt vault)

/-- The pool and the cross-margin buffer of one market fit in one field together. -/
theorem market_fits (b : VaultCovers c pid dex vault) {k : Pubkey} (h : MarketOf c pid dex k) :
    (marketAt c k).realizedPool.toNat + (marketAt c k).crossMarginBuffer.toNat < 2 ^ 64 := by
  have := recorded_fits b (ks := [k]) (by simp)
  simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Booked.owedBy_market h,
    ite_true] at this
  omega

/-- **Every position that the refresh reads fits**, which is the only condition of `upToDate_iff`. -/
theorem position_fits (b : VaultCovers c pid dex vault) {k : Pubkey} (h : MarketOf c pid dex k)
    (limits : Limits (marketAt c k)) (l : Place) :
    Portfolio.Fits ((seen l).eval (c.acctOrEmpty k).data).p := by
  refine ⟨market_fits b h, ?_⟩
  have := limits.2.2.2.2.2.2.2.2.2.2.2.1
  change (marketAt c k).maxFrontBps.toUInt64.toNat ≤ 10000
  rw [UInt16.toNat_toUInt64]
  exact this

end Percolator.Core.Proofs.MoneyFits
