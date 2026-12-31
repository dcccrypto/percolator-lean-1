import LeanSVM.Verify.PromiseWords
import Percolator.Records
import Percolator.Core.Audit.Plain

/-!
# The accounts in the promises of Core

Which account is a DEX, a market or a portfolio, what a portfolio holds, and the money that is owed.

`VaultCovers` is the promise about money: sentence 0 of `Headline`, after any calls. The pages of the single operations
do not repeat it.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core

/-! ### Accounts -/

def dexAt (c : Chain) (k : Pubkey) : Rec.Dex := Rec.Dex.readBytes (c.acctOrEmpty k).data
def marketAt (c : Chain) (k : Pubkey) : Rec.Market := Rec.Market.readBytes (c.acctOrEmpty k).data
def portfolioAt (c : Chain) (k : Pubkey) : Rec.Portfolio := Rec.Portfolio.readBytes (c.acctOrEmpty k).data

/-- A DEX of this program. -/
def DexOf (c : Chain) (pid k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size = Rec.Dex.size.toNat ∧
  byteArrayReadU32 (c.acctOrEmpty k).data 0 = Rec.Dex.marker

/-- A market of this program, belonging to this DEX. -/
def MarketOf (c : Chain) (pid dex k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size = Rec.Market.size.toNat ∧
  byteArrayReadU32 (c.acctOrEmpty k).data 0 = Rec.Market.marker ∧ (marketAt c k).dex = dex

/-- A portfolio of this program, belonging to this DEX. -/
def PortfolioOf (c : Chain) (pid dex k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat ∧
  byteArrayReadU32 (c.acctOrEmpty k).data 0 = Rec.Portfolio.marker ∧ (portfolioAt c k).dex = dex

instance {c : Chain} {pid dex k : Pubkey} : Decidable (MarketOf c pid dex k) := by unfold MarketOf; infer_instance
instance {c : Chain} {pid dex k : Pubkey} : Decidable (PortfolioOf c pid dex k) := by unfold PortfolioOf; infer_instance

/-- The number fits in 64 bits, like every amount in a record. -/
def Fits (n : Nat) : Prop := n < 2 ^ 64
def PortfolioAt (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid Rec.Portfolio.accountSize Rec.Portfolio.marker
def MarketAt (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid Rec.Market.size Rec.Market.marker

/-! ### Positions -/

/-- What stands in place `j` of a portfolio with this data. -/
def positionIn (data : ByteArray) (j : Nat) : Rec.Leg :=
  Rec.Leg.readBytes (sliceBytes data (Rec.Portfolio.size.toNat + j * Rec.Leg.size.toNat) Rec.Leg.size.toNat)

/-- An empty place. Opening a position there may rely on the zeros. -/
def noPosition : Rec.Leg := ⟨0, 0, 0, 0, 0, Pubkey.zero, 0, 0, 0, 0, 0, 0⟩

/-- The contracts, and the units, that the market counts on the side of this position. -/
def sideContracts (l : Rec.Leg) (m : Rec.Market) : UInt64 := if l.side == SIDE_LONG then m.oiLong else m.oiShort
def sideUnits (l : Rec.Leg) (m : Rec.Market) : UInt64 :=
  if l.side == SIDE_LONG then m.rawBasisLong else m.rawBasisShort

/-- `a / d`, rounded up. -/
def divUp (a d : Nat) : Nat := if a = 0 ∨ d = 0 then 0 else (a + d - 1) / d

/-- Contracts that the units of a position stand for, rounded up. -/
def contractsUp (l : Rec.Leg) (m : Rec.Market) : Nat :=
  let all := (sideContracts l m).toNat; let units := (sideUnits l m).toNat
  if units = 0 then 0 else if units ≤ all then l.rawBasis.toNat else divUp (l.rawBasis.toNat * all) units

/-- The margin that a position needs at the market's price: `bps` of its value, rounded up, and at least the market's
    `minMm`. On a side that was cut, one more for every started 2,000,000 contracts (2 coins), for the
    rounding. -/
def marginNeeded (l : Rec.Leg) (m : Rec.Market) (bps : UInt64) : Nat :=
  let n := contractsUp l m
  let cushion := if sideUnits l m ≤ sideContracts l m then 0 else divUp n 2_000_000
  let byValue := divUp (divUp (n * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat
  if l.rawBasis = 0 then 0 else max (byValue + cushion) m.minMm.toNat

/-- Sum of a number over the taken places of a portfolio. -/
def sumOf (f : Rec.Leg → UInt64) (data : ByteArray) : Nat :=
  ((List.range MAX_LEGS.toNat).map fun j =>
    let l := positionIn data j; if l.active = 0 then 0 else (f l).toNat).sum

/-- The header of a portfolio holds the sums over its positions. A place without a position, or with a flat one, holds
    no margin. -/
def SumsExact (data : ByteArray) : Prop :=
  let h := Rec.Portfolio.readBytes data
  h.totalLockedMm.toNat = sumOf Rec.Leg.lockedMm data ∧ h.totalMm.toNat = sumOf Rec.Leg.cachedMm data ∧
  h.totalIm.toNat = sumOf Rec.Leg.cachedIm data ∧
  ∀ j < MAX_LEGS.toNat, let l := positionIn data j
    (l.active = 0 ∨ l.side = SIDE_FLAT) → l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0

/-! ### Money -/

/-- The money that one account records for this DEX. A market: pool, cross-margin buffer, trading fees and bankruptcy
    buffer. A portfolio: free and locked money. Anything else records none. Unpaid gains are not money yet, so they do
    not count. -/
def owedBy (c : Chain) (pid dex k : Pubkey) : Nat :=
  let m := marketAt c k; let p := portfolioAt c k
  if MarketOf c pid dex k then m.realizedPool.toNat + m.crossMarginBuffer.toNat + m.rewardAccrued.toNat +
      m.bankruptcyBuffer.toNat
  else if PortfolioOf c pid dex k then p.capital.toNat + p.totalLockedMm.toNat else 0

def owedByAll (c : Chain) (pid dex : Pubkey) (ks : List Pubkey) : Nat := (ks.map (owedBy c pid dex)).sum

/-- **The promise.** Whatever accounts you pick, each once: the money they record for this DEX is in its vault. -/
def VaultCovers (c : Chain) (pid dex vault : Pubkey) : Prop :=
  ∀ ks : List Pubkey, ks.Nodup → owedByAll c pid dex ks ≤ tokens c vault

end Percolator.Core.Audit
