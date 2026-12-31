import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Never
import Percolator.Core.Audit.Resolve

/-!
# What any operation may do to the records

`Changed` says what can happen to one account. `Kept pid dex sg c c'` says it of every account: the operation worked
for `dex`, signed by `sg`. Sentences 2a, 2b, 2c and 4 of the page of what never happens, and 4e of the headline page,
follow from `Kept` alone, so a later operation only adds its lemma (in `NeverStep.lean`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit.Never Percolator.Core.Audit.Resolve
open Percolator.Core.Audit (MarketOf Fits PortfolioAt MarketAt dexAt marketAt portfolioAt)

/-- `s` owns the token account, or its owner gave `s` an allowance. -/
def MaySpend (a : ChainAcct) (s : Pubkey) : Prop := a.splOwner = s ∨ (a.splDelegateOpt = 1 ∧ a.splDelegateKey = s)

/-- The cross-margin buffer does not fall, and what is lent stays. -/
theorem crossMarginBuffer_more {sg : List Pubkey} {m m' : Rec.Market} (more : m.crossMarginBuffer.toNat ≤
    m'.crossMarginBuffer.toNat)
    (lent : m'.crossMarginLent = m.crossMarginLent) : Audit.Headline.CrossMarginBufferStays sg m m' :=
  fun _ => ⟨fun _ => Nat.add_le_add more (Nat.le_of_eq (congrArg UInt64.toNat lent.symm)), fun _ _ => more⟩

/-- The market is not resolved afterwards, and its cross-margin buffer with what it has lent does not fall. -/
theorem crossMarginBuffer_open {sg : List Pubkey} {m m' : Rec.Market}
    (sum : Audit.Headline.crossMarginTotal m ≤ Audit.Headline.crossMarginTotal m') (status : m'.status ≠
        STATUS_RESOLVED) :
    Audit.Headline.CrossMarginBufferStays sg m m' :=
  fun _ => ⟨fun _ => sum, fun resolved => absurd resolved status⟩

inductive Changed (pid dex : Pubkey) (sg : List Pubkey) (vault k : Pubkey) (a a' : ChainAcct) : Prop where
  | same (eq : a' = a)
  /-- Lamports arrived, as the rent of a closed account does. -/
  | paid (eq : a' = { a with lamports := a'.lamports }) (more : a.lamports.toNat ≤ a'.lamports.toNat)
  /-- A record of the DEX is closed: no data is left. -/
  | closedMarket (was : MarketAt a pid) (mine : (Rec.Market.readBytes a.data).dex = dex) (gone : a'.data.size = 0)
      (money : Audit.Headline.CrossMarginBufferStays sg (Rec.Market.readBytes a.data)
        (Rec.Market.readBytes a'.data))
  | closedPortfolio (was : PortfolioAt a pid) (mine : (Rec.Portfolio.readBytes a.data).dex = dex)
      (gone : a'.data.size = 0)
  /-- Without lamports: removed. -/
  | removed (empty : a.lamports = 0) (gone : a'.data.size = 0)
  | market (was : MarketAt a pid) (now : MarketAt a' pid) (mine : (Rec.Market.readBytes a.data).dex = dex)
      (rules : OnlyMarketCounters (Rec.Market.readBytes a.data) (Rec.Market.readBytes a'.data))
      (money : Audit.Headline.CrossMarginBufferStays sg (Rec.Market.readBytes a.data)
        (Rec.Market.readBytes a'.data))
  | portfolio (was : PortfolioAt a pid) (now : PortfolioAt a' pid) (mine : (Rec.Portfolio.readBytes a.data).dex = dex)
      (stays : (Rec.Portfolio.readBytes a'.data).dex = dex)
  /-- An unused account of the program becomes a portfolio. -/
  | opened (owned : a.owner = pid) (size : a.data.size = Rec.Portfolio.accountSize.toNat)
      (unused : byteArrayReadU32 a.data 0 = 0)
      (now : PortfolioAt a' pid) (mine : (Rec.Portfolio.readBytes a'.data).dex = dex)
  /-- The DEX of the operation: only sums that the new record does not have. -/
  | dex (was : a.owner = pid ∧ a.data.size = Rec.Dex.size.toNat)
      (now : a'.owner = pid ∧ a'.data.size = Rec.Dex.size.toNat)
      (mine : k = dex) (stays : Rec.Dex.readBytes a'.data = Rec.Dex.readBytes a.data)
      (marker : byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0) (funded : a'.lamports ≠ 0)
  /-- A token account. It gives tokens only if it is the vault of the DEX, or a signer may spend from it. -/
  | token (was : a.owner = splTokenProgId ∧ a.data.size = 165)
      (now : a'.owner = splTokenProgId ∧ a'.data.size = 165)
      (spent : a'.splAmount.toNat < a.splAmount.toNat → k = vault ∨ ∃ s ∈ sg, MaySpend a s)

def Kept (pid dex : Pubkey) (sg : List Pubkey) (c c' : Chain) : Prop :=
  ∀ k, Changed pid dex sg (dexAt c dex).vaultPda k (c.acctOrEmpty k) (c'.acctOrEmpty k)

/-! ### What follows for any such operation -/

variable {pid dex : Pubkey} {sg : List Pubkey} {c c' : Chain} {k : Pubkey}

private theorem sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat ∧
    Rec.Dex.size.toNat ≠ Rec.Market.size.toNat ∧
    Rec.Dex.size.toNat ≠ Rec.Portfolio.accountSize.toNat ∧ Rec.Market.size.toNat ≠ 0 := by decide

private theorem token_size : 165 ≠ Rec.Market.size.toNat ∧
    165 ≠ Rec.Portfolio.accountSize.toNat ∧ 165 ≠ Rec.Dex.size.toNat := by
  decide

/-- 2a: a market keeps its rules. -/
theorem Kept.rules (h : Kept pid dex sg c c') (was : MarketAt (c.acctOrEmpty k) pid)
    (is : MarketAt (c'.acctOrEmpty k) pid) :
    OnlyMarketCounters (Rec.Market.readBytes (c.acctOrEmpty k).data)
      (Rec.Market.readBytes (c'.acctOrEmpty k).data) := by
  cases h k with
  | same eq =>
    rw [eq]
    rfl
  | paid eq _ =>
    rw [eq]
    rfl
  | closedMarket _ _ gone _ => exact absurd (is.2.2.1.symm.trans gone) sizes.2.2.2
  | closedPortfolio p _ _ => exact absurd (p.2.2.1.symm.trans was.2.2.1) sizes.1
  | removed empty _ => exact absurd empty was.1
  | market _ _ _ rules _ => exact rules
  | portfolio p _ _ _ => exact absurd (p.2.2.1.symm.trans was.2.2.1) sizes.1
  | opened _ size _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.1
  | dex pre _ _ _ _ _ => exact absurd (pre.2.symm.trans was.2.2.1) sizes.2.1
  | token pre _ _ => exact absurd (pre.2.symm.trans was.2.2.1) token_size.1

/-- 2c: no market appears. -/
theorem Kept.no_new_market (h : Kept pid dex sg c c') (is : MarketAt (c'.acctOrEmpty k) pid)
    (bare : (c.acctOrEmpty k).lamports = 0 → (c.acctOrEmpty k).data.size = 0) : MarketAt (c.acctOrEmpty k) pid := by
  cases h k with
  | same eq => rwa [eq] at is
  | paid eq more =>
    obtain ⟨live, owner, size, marker⟩ := is
    rw [eq] at owner size marker
    refine ⟨?_, owner, size, marker⟩
    intro none
    rw [bare none] at size
    exact sizes.2.2.2 size.symm
  | closedMarket was _ _ _ => exact was
  | closedPortfolio _ _ gone => exact absurd (is.2.2.1.symm.trans gone) sizes.2.2.2
  | removed _ gone => exact absurd (is.2.2.1.symm.trans gone) sizes.2.2.2
  | market was _ _ _ _ => exact was
  | portfolio _ p _ _ => exact absurd (p.2.2.1.symm.trans is.2.2.1) sizes.1
  | opened _ _ _ p _ => exact absurd (p.2.2.1.symm.trans is.2.2.1) sizes.1
  | dex _ post _ _ _ _ => exact absurd (post.2.symm.trans is.2.2.1) sizes.2.1
  | token _ post _ => exact absurd (post.2.symm.trans is.2.2.1) token_size.1

/-- 2b: a DEX stays what it is. -/
theorem Kept.dex_stays (h : Kept pid dex sg c c') (size : (c.acctOrEmpty k).data.size = Rec.Dex.size.toNat)
    (funded : (c.acctOrEmpty k).lamports ≠ 0) :
    Rec.Dex.readBytes (c'.acctOrEmpty k).data = Rec.Dex.readBytes (c.acctOrEmpty k).data := by
  cases h k with
  | same eq => rw [eq]
  | paid eq _ => rw [eq]
  | closedMarket was _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.2.1
  | closedPortfolio was _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.2.2.1
  | removed empty _ => exact absurd empty funded
  | market was _ _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.2.1
  | portfolio was _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.2.2.1
  | opened _ pfl _ _ _ => exact absurd (size.symm.trans pfl) sizes.2.2.1
  | dex _ _ _ stays _ _ => exact stays
  | token pre _ _ => exact absurd (pre.2.symm.trans size) token_size.2.2

/-- 4, the DEX of somebody else is not touched at all. -/
theorem Kept.other_dex (h : Kept pid dex sg c c') (size : (c.acctOrEmpty k).data.size = Rec.Dex.size.toNat)
    (funded : (c.acctOrEmpty k).lamports ≠ 0) (other : k ≠ dex) : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  cases h k with
  | same eq => rw [eq]
  | paid eq _ => rw [eq]
  | closedMarket was _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.2.1
  | closedPortfolio was _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.2.2.1
  | removed empty _ => exact absurd empty funded
  | market was _ _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.2.1
  | portfolio was _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.2.2.1
  | opened _ pfl _ _ _ => exact absurd (size.symm.trans pfl) sizes.2.2.1
  | dex _ _ mine _ _ _ => exact absurd mine other
  | token pre _ _ => exact absurd (pre.2.symm.trans size) token_size.2.2

/-- 4, token accounts: one gives tokens only as the vault of this DEX, or to a signer who may spend from it. -/
theorem Kept.spent (h : Kept pid dex sg c c') (token : (c.acctOrEmpty k).data.size = 165)
    (funded : (c.acctOrEmpty k).lamports ≠ 0)
    (fell : (c'.acctOrEmpty k).splAmount.toNat < (c.acctOrEmpty k).splAmount.toNat) :
    k = (dexAt c dex).vaultPda ∨ ∃ s ∈ sg, MaySpend (c.acctOrEmpty k) s := by
  cases h k with
  | same eq =>
    rw [eq] at fell
    exact absurd fell (Nat.lt_irrefl _)
  | paid eq _ =>
    rw [eq] at fell
    exact absurd fell (Nat.lt_irrefl _)
  | closedMarket was _ _ _ => exact absurd (token.symm.trans was.2.2.1) token_size.1
  | closedPortfolio was _ _ => exact absurd (token.symm.trans was.2.2.1) token_size.2.1
  | removed empty _ => exact absurd empty funded
  | market was _ _ _ _ => exact absurd (token.symm.trans was.2.2.1) token_size.1
  | portfolio was _ _ _ => exact absurd (token.symm.trans was.2.2.1) token_size.2.1
  | opened _ pfl _ _ _ => exact absurd (token.symm.trans pfl) token_size.2.1
  | dex pre _ _ _ _ _ => exact absurd (token.symm.trans pre.2) token_size.2.2
  | token _ _ spent => exact spent fell

/-- 4, records: a market of another DEX is not touched. -/
theorem Kept.other_market (h : Kept pid dex sg c c') (was : MarketAt (c.acctOrEmpty k) pid)
    (other : (Rec.Market.readBytes (c.acctOrEmpty k).data).dex ≠ dex) :
    (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  cases h k with
  | same eq => rw [eq]
  | paid eq _ => rw [eq]
  | closedMarket _ mine _ _ => exact absurd mine other
  | closedPortfolio p _ _ => exact absurd (p.2.2.1.symm.trans was.2.2.1) sizes.1
  | removed empty _ => exact absurd empty was.1
  | market _ _ mine _ _ => exact absurd mine other
  | portfolio p _ _ _ => exact absurd (p.2.2.1.symm.trans was.2.2.1) sizes.1
  | opened _ size _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.1
  | dex pre _ _ _ _ _ => exact absurd (pre.2.symm.trans was.2.2.1) sizes.2.1
  | token pre _ _ => exact absurd (pre.2.symm.trans was.2.2.1) token_size.1

/-- 4, records: a portfolio of another DEX is not touched. -/
theorem Kept.other_portfolio (h : Kept pid dex sg c c') (was : PortfolioAt (c.acctOrEmpty k) pid)
    (other : (Rec.Portfolio.readBytes (c.acctOrEmpty k).data).dex ≠ dex) :
    (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  cases h k with
  | same eq => rw [eq]
  | paid eq _ => rw [eq]
  | closedMarket m _ _ _ => exact absurd (was.2.2.1.symm.trans m.2.2.1) sizes.1
  | closedPortfolio _ mine _ => exact absurd mine other
  | removed empty _ => exact absurd empty was.1
  | market m _ _ _ _ => exact absurd (was.2.2.1.symm.trans m.2.2.1) sizes.1
  | portfolio _ _ mine _ => exact absurd mine other
  | opened _ _ unused _ _ =>
    have marker : Rec.Portfolio.marker ≠ 0 := by decide
    exact absurd (was.2.2.2.symm.trans unused) marker
  | dex pre _ _ _ _ _ => exact absurd (pre.2.symm.trans was.2.2.1) sizes.2.2.1
  | token pre _ _ => exact absurd (pre.2.symm.trans was.2.2.1) token_size.2.1

/-- 4e: without the cross-margin buffer key, or without one at all, a market's cross-margin buffer stays. -/
theorem Kept.crossMarginBuffer (h : Kept pid dex sg c c') (was : MarketAt (c.acctOrEmpty k) pid) :
    Audit.Headline.CrossMarginBufferStays sg (Audit.marketAt c k) (Audit.marketAt c' k) := by
  cases h k with
  | same eq =>
    have same : Audit.marketAt c' k = Audit.marketAt c k := by
      unfold Audit.marketAt
      rw [eq]
    rw [same]
    exact crossMarginBuffer_more (Nat.le_refl _) rfl
  | paid eq _ =>
    have same : Audit.marketAt c' k = Audit.marketAt c k := by
      unfold Audit.marketAt
      rw [eq]
    rw [same]
    exact crossMarginBuffer_more (Nat.le_refl _) rfl
  | closedMarket _ _ _ money => exact money
  | closedPortfolio p _ _ => exact absurd (p.2.2.1.symm.trans was.2.2.1) sizes.1
  | removed empty _ => exact absurd empty was.1
  | market _ _ _ _ money => exact money
  | portfolio p _ _ _ => exact absurd (p.2.2.1.symm.trans was.2.2.1) sizes.1
  | opened _ size _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.1
  | dex pre _ _ _ _ _ => exact absurd (pre.2.symm.trans was.2.2.1) sizes.2.1
  | token pre _ _ => exact absurd (pre.2.symm.trans was.2.2.1) token_size.1

end Percolator.Core.Proofs.Never
