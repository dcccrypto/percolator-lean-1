import Percolator.Core.Audit.TakeoverNumbers
import Percolator.Core.Proofs.TakeoverExample

/-! Alice is long for $1,000. Her margin is $50 and her lock has $49. Bob asks for everything that is needed. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Alice
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut Percolator.Core.Proofs.KernelRecords

/-- Margins of 10% and 5%, a takeover fee of 1%. -/
def coin : ChainAcct :=
  ⟨key 11, key 1, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, 0, 0, 0, 0] ++ u64 1 ++ pk 10 ++ blank 32 ++ pk 32 ++ blank 96 ++
    u64 1000 ++ u64 500 ++ u64 100 ++ u64 10 ++ u64 75 ++ u64 1000000000000 ++ u64 2000000 ++ u64 200 ++ u64 0 ++
    u64 100000000 ++ u64 1 ++ u64 PREM_ZERO ++ u64 K_ZERO ++ u64 K_ZERO ++ u64 10000000 ++ u64 10000000 ++ u64 10000000 ++
    u64 10000000 ++ u64 2 ++ u64 0 ++ u64 0 ++ u64 0 ++ blank 56 ++ u64 0 ++ u64 PREM_ZERO ++ blank 16⟩⟩, false⟩

def accounts : List ChainAcct :=
  [dex,
    portfolio 20 30 0 49000000 50000000 100000000 (leg SIDE_LONG 1 11 10000000 0 50000000 100000000 49000000),
    portfolio 21 31 200000000 0 0 0 [],
    portfolio 22 32 100000000 50000000 50000000 100000000
      (leg SIDE_SHORT 1 11 10000000 0 50000000 100000000 50000000),
    coin]

abbrev chain : Chain := chainOf accounts
def passed : List Pubkey := [key 11]
def asked : UInt64 := 18446744073709551615

theorem isMarket : ∀ a ∈ accounts, MarketOf chain (key 1) (key 10) a.key → a.key ∈ passed := by
  kernel_facts
theorem isPortfolio : ∀ a ∈ accounts, PortfolioOf chain (key 1) (key 10) a.key → a.key ∈ portfolios := by
  kernel_facts
theorem sums : ∀ k ∈ passed, let m := marketAt chain k
    heldIn chain portfolios k (Positions.units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
    heldIn chain portfolios k (Positions.units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
    heldIn chain portfolios k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn chain portfolios k (fun p => if p.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  kernel_facts
theorem totals : ∀ p ∈ portfolios, SumsExact (chain.acctOrEmpty p).data := by
  kernel_facts
theorem free : ∀ p ∈ portfolios, ∀ j < 8, (positionIn (chain.acctOrEmpty p).data j).active = 0 →
    positionIn (chain.acctOrEmpty p).data j = noPosition := by
  kernel_facts
theorem once : ∀ p ∈ portfolios, ((positions chain p).map (·.marketId)).Nodup := by
  kernel_facts
theorem real : ∀ p ∈ portfolios, ∀ q ∈ positions chain p,
    MarketOf chain (key 1) (key 10) q.market ∧ q.marketId = (marketAt chain q.market).marketId ∧
    (q.side ≠ SIDE_FLAT ∨ 0 < q.posPnl) ∧ (q.side = SIDE_FLAT ∨ q.side = SIDE_LONG ∨ q.side = SIDE_SHORT) ∧
    (q.side = SIDE_FLAT ↔ q.rawBasis = 0) ∧
    (q.side ≠ SIDE_FLAT → (marketAt chain q.market).status ≠ STATUS_RESOLVED) ∧
    q.cachedMm.toNat ≤ 2 ^ 57 ∧ q.cachedIm.toNat ≤ 2 ^ 57 := by
  kernel_facts
theorem limits : ∀ k ∈ passed,
    Limits (marketAt chain k) ∧ (marketAt chain k).premiumSlot.toNat ≤ chain.slot.toNat := by
  kernel_facts [Limits]
theorem held : ∀ k ∈ passed ++ portfolios ++ [key 10], (chain.acctOrEmpty k).lamports ≠ 0 := by
  decide +kernel
theorem sane : Sane chain (key 1) (key 10) :=
  Fine.sane (l := accounts) (markets := passed) ⟨isMarket, isPortfolio, sums, totals, free, once, real, limits, held⟩

theorem fits : AgaveTxBounds chain (metas passed) signers (data asked passed) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩

theorem checked : (written chain asked passed).any (fun o => decide (heldBy chain o)) = true := by
  decide +kernel

def call_ : TakeoverText.Call := callOf chain asked passed fits

theorem happened : call_.Happened := by
  obtain ⟨o, is, checks⟩ := of_any checked
  exact ⟨(shown fits is (of_decide_eq_true checks)).1, sane⟩

/-- $1 is missing of $50. -/
theorem state : lacks call_.hit.x = 1000000 ∧ call_.hit.held = 10000000 ∧ call_.hit.m.markPrice = 100000000 ∧
    call_.hit.m.minMm = 2000000 ∧ call_.hit.m.liqFeeBps = 100 ∧ call_.hit.m.mmBps = 500 := by
  decide +kernel

theorem takes : call_.hit.qty = call_.hit.held := by decide +kernel
/-- All of it goes for one dollar. -/
theorem everything : ∃ r : TakeoverText.Call, r.Happened ∧ lacks r.hit.x = 1000000 ∧ r.hit.held = 10000000 ∧
    r.hit.x'.side = SIDE_FLAT :=
  ⟨call_, happened, state.1, state.2.1, (TakeoverCalls.takesWhatIsNeeded call_ happened).2.2.2.mpr takes⟩
/-- So the two new sentences are false here. -/
theorem refused : ¬ NeededInNumbers := fun p =>
  absurd (p call_ happened (by decide +kernel)) (by decide +kernel)
theorem refused' : ¬ NoMoreThanNeeded := fun p =>
  absurd (p call_ happened (by decide +kernel)) (by decide +kernel)
#print axioms everything
#print axioms refused
#print axioms refused'

end Percolator.Core.Proofs.TakeoverExample.Alice
