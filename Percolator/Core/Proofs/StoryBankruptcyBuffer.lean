import Percolator.Core.Proofs.PortfolioExamples
import Percolator.Core.Proofs.PortfolioMoney
import Percolator.Core.Proofs.PaysRows
import Percolator.Core.Proofs.StoryShown

/-!
# A bankruptcy buffer pays

Sentence 4a of the page `Headline` in the case where a bankruptcy buffer pays. One portfolio has lost 9 and has 5.
Nobody signs the call that closes its position, and the bankruptcy buffer pays the other 4.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Proofs
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.PortfolioText
open Percolator.Core.Proofs.PortfolioExamples (bankruptcyBufferPays bankruptcyBufferPays_ missing_eq m_eq in_mine
    close_happens)

/-- In a call that closes the position `l`, a market with a bankruptcy buffer pays what is missing. -/
theorem pays_of {op : UInt8} (d : PortfolioText.Call op) (close : d.isClose) (nobody : d.sg = [])
    (happened : d.Happened) {l : Rec.Leg} (member : l ∈ d.mine) {n : Nat} (missing : d.missing l = n) (some_ : 0 < n)
    (enough : n < (d.m l).bankruptcyBuffer.toNat) (active : (d.m l).status = STATUS_ACTIVE)
    (is : MarketOf d.c d.pid d.dex.key l.market) :
    ∃ dep dex k c c' metas, Headline.Call dep dex c metas [] c' ∧ MarketOf c dep.progId dex k ∧
      (marketAt c k).bankruptcyBufferAuth ∉ ([] : List Pubkey) ∧ (marketAt c' k).status ≠ STATUS_RESOLVED ∧
      (marketAt c' k).bankruptcyBuffer.toNat + n = (marketAt c k).bankruptcyBuffer.toNat := by
  subst missing
  have money : (marketAt d.after l.market).bankruptcyBuffer.toNat + min (d.missing l) (d.m l).bankruptcyBuffer.toNat =
      (d.m l).bankruptcyBuffer.toNat := (PortfolioMoney.marketMoney d (.inr close) happened l member).2.2.2.1
    fun spent => by
      have := spent.2.1.2.1
      omega
  rw [Nat.min_eq_left (Nat.le_of_lt enough)] at money
  have status : (marketAt d.after l.market).status = (d.m l).status ∨
      (marketAt d.after l.market).status = STATUS_WINDDOWN :=
    (PortfolioMoney.othersInTheMarket d close happened l member (.inl ⟨close, some_⟩)).2.2.1
  have here := Pays.committed_after (k := l.market) happened.1 (by
    intro gone
    have none : (marketAt d.after l.market).bankruptcyBuffer.toNat = 0 := by
      unfold marketAt
      rw [ByteArray.size_eq_zero_iff.mp gone]
      rfl
    omega)
  have same : marketAt d.committed l.market = marketAt d.after l.market :=
    congrArg (fun a : ChainAcct => Rec.Market.readBytes a.data) here
  refine ⟨_, _, l.market, d.c, d.committed, d.metas, ⟨rfl, happened.2, _, _, nobody ▸ step_alone d happened.1⟩, is,
    List.not_mem_nil, ?_, ?_⟩
  · rw [same]
    rcases status with stays | down
    · rw [stays, active]
      decide
    · rw [down]
      decide
  · rw [same]
    exact money

/-- **4a**, and the bankruptcy buffer pays 4. -/
theorem shown4a_pays : ∃ dep dex k c c' metas, Headline.Call dep dex c metas [] c' ∧ MarketOf c dep.progId dex k ∧
    (marketAt c k).bankruptcyBufferAuth ∉ ([] : List Pubkey) ∧ (marketAt c' k).status ≠ STATUS_RESOLVED ∧
    (marketAt c' k).bankruptcyBuffer.toNat + 4 = (marketAt c k).bankruptcyBuffer.toNat := by
  have mem : PortfolioExamples.short ∈ bankruptcyBufferPays.specs := List.mem_cons_self
  have fits : AgaveTxBounds (PortfolioExamples.chain bankruptcyBufferPays) (PortfolioExamples.metas
      bankruptcyBufferPays) []
    ⟨#[IxOp.liquidate]⟩ := by decide +kernel
  have before := m_eq bankruptcyBufferPays_ (opcode := by decide) (fits := fits) (op := IxOp.liquidate) mem
  exact pays_of _ rfl rfl (close_happens bankruptcyBufferPays_ fits (by decide +kernel) (by decide +kernel))
    (in_mine bankruptcyBufferPays_ mem) ((missing_eq bankruptcyBufferPays_ mem).trans (by decide +kernel)) (by decide)
    (before ▸ (by decide : 4 < (PortfolioExamples.marketOf PortfolioExamples.short).bankruptcyBuffer.toNat))
    ((congrArg Rec.Market.status before).trans rfl) (PortfolioExamples.is_market bankruptcyBufferPays_ mem)

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
