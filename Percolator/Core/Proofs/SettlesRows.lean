import Percolator.Core.Proofs.SettlesStep
import Percolator.Core.Proofs.SidedRows
import Percolator.Core.Proofs.UntouchedStep

/-!
# Settles what it touches, row by row

The trades and the takeover have theirs in `TradeAttempts.lean`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NoRug

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lock

theorem settles_of_sub {op : UInt8} (sub : SubOpStep op) : SettlesOpStep op :=
  fun dep dex p c c' metas sg data calls entry sane byte step is =>
    settles_of_subset sane is (sub dep dex p c c' metas sg data calls entry sane byte step is)

theorem settles_of_same {op : UInt8} (same : Untouch.SameOpStep op) : SettlesOpStep op :=
  fun dep dex p c c' metas sg data calls entry sane byte step is =>
    settles_of_positions sane is (same dep dex p c c' metas sg data calls entry sane byte step is).1

theorem portfolio_settles {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (dex p : Pubkey) (sane : Sane r.c r.pid dex) (is : PortfolioOf r.c r.pid dex p) : Settles r.c r.committed p := by
  intro l first l' second market side
  obtain ⟨has, open_⟩ := List.mem_filter.mp second
  rcases portfolio_back r which ok dex p sane is has with held | ⟨-, l₀, -, member, n⟩
  · exact .inl (one_per_market sane is (List.mem_filter.mp first).1 held market)
  have before : l₀ = l := one_per_market sane is (List.mem_filter.mp first).1 member (n.id.2.1.trans market)
  subst before
  have open₀ : l₀.side ≠ SIDE_FLAT := of_decide_eq_true (List.mem_filter.mp first).2
  refine .inr (n.index.trans ?_)
  simp only [Proofs.PortfolioMoney.at_, Proofs.PortfolioLegs.positionOf, ite_eq_right open₀]
  rfl

theorem refresh_settles : SettlesOpStep IxOp.refreshLeg :=
  settles_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_settles r (.inl rfl) ok dex p sane is

theorem liquidate_settles : SettlesOpStep IxOp.liquidate :=
  settles_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_settles r (.inr rfl) ok dex p sane is

theorem matcher_settles : SettlesOpStep IxOp.setPortfolioMatcher := settles_of_sub matcher_sub
theorem withdraw_settles : SettlesOpStep IxOp.withdrawCollateral := settles_of_sub withdraw_sub
theorem closePortfolio_settles : SettlesOpStep IxOp.closeAccount := settles_of_sub closePortfolio_sub
theorem closeEmptied_settles : SettlesOpStep IxOp.closeEmptied := settles_of_sub closeEmptied_sub
theorem claim_settles : SettlesOpStep IxOp.claimResolved := settles_of_sub claim_sub
theorem clear_settles : SettlesOpStep IxOp.clearDeadLeg := settles_of_sub clear_sub

end Percolator.Core.Proofs.NoRug
