import Percolator.Core.Proofs.PortfolioExamples
import Percolator.Core.Proofs.PortfolioMoney
import Percolator.Core.Proofs.ResolveExamples
import Percolator.Core.Proofs.StoryWorld

/-!
# Two sentences whose premises hold together

`OthersInTheMarket` (page `Portfolio`, 13) where the broke position is short: the market stays active, or winds down.
`BankruptcyBufferPaysOnlyPriceRisk` (page `Headline`, 4a) in a resolved market whose bankruptcy buffer has a key: a gain
is paid there, and nobody signs.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.PremisesHold

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText
open Percolator.Core.Proofs.PortfolioExamples

/-! ### A short position is closed -/

/-- The only position of a portfolio without free money is broke and short: anybody closes it. -/
theorem closes {s : Spec} (h : Holds ⟨0, [s]⟩) (active : s.status = STATUS_ACTIVE)
    (young : 100 ≤ s.last.toNat + 10) (broke : 0 < missing ⟨0, [s]⟩ s)
    (fits : AgaveTxBounds (chain ⟨0, [s]⟩) (metas ⟨0, [s]⟩) [] ⟨#[IxOp.liquidate]⟩) :
    ∃ r : Call IxOp.liquidate, r.isClose ∧ r.Happened ∧ legOf s ∈ r.mine ∧ r.Broke (legOf s) ∧
      r.m (legOf s) = marketOf s ∧ r.missing (legOf s) = missing ⟨0, [s]⟩ s := by
  have mem : s ∈ (⟨0, [s]⟩ : World).specs := List.mem_cons_self
  refine ⟨_, rfl, close_happens h fits ⟨s, mem, broke⟩ (fun x m => ?_), in_mine h mem, ?_, m_eq h mem,
    missing_eq h mem⟩
  · obtain rfl := List.mem_singleton.mp m
    exact .inr ⟨active, by decide, young⟩
  · unfold Call.Broke
    rw [missing_eq h mem]
    exact broke

/-- The bankruptcy buffer pays, and the market goes on. -/
theorem short_stays_active : ∃ r : Call IxOp.liquidate, r.isClose ∧ r.Happened ∧ ∃ l ∈ r.mine, r.Broke l ∧
    l.side = SIDE_SHORT ∧ (marketAt r.after l.market).status = STATUS_ACTIVE := by
  obtain ⟨r, close, happened, mine, broke, m, missing⟩ := closes shortSide_ rfl (by decide)
    (by decide +kernel) (by decide +kernel)
  have lost : r.missing (legOf shortSide) = 4 := missing.trans (by decide +kernel)
  have bankruptcyBuffer := (PortfolioMoney.marketMoney r (.inr close) happened _ mine).2.2.2.1 fun spent => by
    have none := spent.2.1.2.1
    unfold Call.Broke at broke
    omega
  obtain ⟨-, -, status, -, ends, -⟩ := PortfolioMoney.othersInTheMarket r close happened _ mine (.inl ⟨close,
      broke⟩)
  rw [m, lost] at bankruptcyBuffer
  rw [m] at status ends
  refine ⟨r, close, happened, _, mine, broke, rfl, status.resolve_right fun down => ?_⟩
  rcases ends.mp down with was | empty
  · exact absurd was (by decide)
  · rw [empty] at bankruptcyBuffer
    exact absurd bankruptcyBuffer (by decide)

/-- There is no bankruptcy buffer, and the market winds down. -/
theorem short_winds_down : ∃ r : Call IxOp.liquidate, r.isClose ∧ r.Happened ∧ ∃ l ∈ r.mine, r.Broke l ∧
    l.side = SIDE_SHORT ∧ (r.m l).status = STATUS_ACTIVE ∧
    (marketAt r.after l.market).status = STATUS_WINDDOWN := by
  obtain ⟨r, close, happened, mine, broke, m, -⟩ := closes shortNoBankruptcyBuffer_ rfl (by decide)
    (by decide +kernel) (by decide +kernel)
  have bankruptcyBuffer := (PortfolioMoney.marketMoney r (.inr close) happened _ mine).2.2.2.1 fun spent => by
    have none := spent.2.1.2.1
    unfold Call.Broke at broke
    omega
  have ends := (PortfolioMoney.othersInTheMarket r close happened _ mine (.inl ⟨close, broke⟩)).2.2.2.2.1
  rw [m] at bankruptcyBuffer
  refine ⟨r, close, happened, _, mine, broke, rfl, (congrArg Rec.Market.status m).trans rfl,
    ends.mpr (.inr (UInt64.toNat_inj.mp ?_))⟩
  exact (Nat.add_eq_zero_iff.mp (bankruptcyBuffer.trans rfl)).1

/-! ### A claim in a resolved market whose bankruptcy buffer has a key -/

def world : World := ⟨0, [keyed]⟩
def claimed : Resolve.ClaimCall where
  c := chain world
  pid := key 1
  sg := []
  ix := ⟨#[IxOp.claimResolved, 0]⟩
  metas := [⟨place keyed, true⟩, ⟨key 12, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem holds : Holds world := keyed_

theorem claimed_ok : claimed.ok ∧ claimed.pay = 4 := by
  have mem : keyed ∈ world.specs := List.mem_cons_self
  have m : claimed.mkt.before = marketOf keyed := market_rec holds mem
  have p : claimed.pfl.before = headerOf world := portfolio_rec holds
  have l : claimed.leg = legOf keyed := by
    change positionIn ((chain world).acctOrEmpty (key 12)).data 0 = _
    rw [portfolio_acct holds]
    exact holds.legs 0 (by decide)
  have pays : claimed.pay = 4 := by
    unfold Resolve.ClaimCall.pay
    rw [m, l]
    decide
  have apart : claimed.Distinct := by
    unfold Attempt.Distinct
    decide +kernel
  have isM := is_market holds mem
  have isP := is_portfolio holds
  have alive : claimed.mkt.old.lamports ≠ 0 ∧ claimed.pfl.old.lamports ≠ 0 := by
    change ((chain world).acctOrEmpty (place keyed)).lamports ≠ 0 ∧ ((chain world).acctOrEmpty (key 12)).lamports ≠ 0
    rw [market_acct holds mem, portfolio_acct holds]
    exact ⟨show (1 : UInt64) ≠ 0 by decide, show (1 : UInt64) ≠ 0 by decide⟩
  refine ⟨ResolveExamples.canClaim claimed rfl apart rfl ⟨rfl, rfl⟩
    ⟨⟨alive.1, isM.1, isM.2.1, isM.2.2.1⟩, alive.2, isP.1, isP.2.1, isP.2.2.1⟩ ?_ ?_ ?_, pays⟩
  · rw [m, p, l, pays]
    decide +kernel
  · rw [p, pays]
    unfold Audit.Fits
    decide +kernel
  · unfold Resolve.ClaimCall.paid Resolve.Room Audit.Fits
    rw [m, l, pays]
    decide +kernel

/-- **4a**, last part. Nobody signs. A gain of 4 is paid in a resolved market that has 10 in its bankruptcy buffer and a
    key for
it. The DEX is `Sane` and holds a portfolio and a market, so this also meets what `Headline.KeepsSane` assumes. -/
theorem resolved_with_a_key : ∃ dep dex k c c' metas, Headline.Call dep dex c metas [] c' ∧
    MarketOf c dep.progId dex k ∧ (marketAt c k).bankruptcyBufferAuth ∉ ([] : List Pubkey) ∧
    (marketAt c k).status = STATUS_RESOLVED ∧ (marketAt c k).bankruptcyBufferAuth ≠ Pubkey.zero ∧
    0 < (marketAt c k).bankruptcyBuffer ∧ ∃ d : Resolve.ClaimCall, d.ok ∧ d.c = c ∧ d.committed = c' ∧ 0 < d.pay := by
  have mem : keyed ∈ world.specs := List.mem_cons_self
  have m : marketAt claimed.c (place keyed) = marketOf keyed := market_rec holds mem
  refine ⟨.anyone (key 1) Percolator.Core.program (fun _ => False) fun _ => False, key 10, place keyed,
    claimed.c, claimed.committed, claimed.metas,
    ⟨rfl, sane holds, _, _, Story.step_alone claimed claimed_ok.1⟩, is_market holds mem, List.not_mem_nil, ?_, ?_, ?_,
    claimed, claimed_ok.1, rfl, rfl, claimed_ok.2 ▸ by decide⟩
  · rw [m]
    rfl
  · rw [m]
    decide
  · rw [m]
    decide

end Percolator.Core.Proofs.PremisesHold

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.PremisesHold."
