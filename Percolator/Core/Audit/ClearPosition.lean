import LeanSVM.Verify.PromiseSyntax
import Percolator.Core.Audit.Positions
import Percolator.Core.Program

/-!
# ClearDeadLeg (Op 13)

It closes one position without a counterparty: one that is worth no contract any more, or any position in a market that
winds down. Anybody may call it for anybody. Accounts: market, portfolio, both writable, and no others. Data: `[13]`.
-/
namespace Percolator.Core.Audit.ClearPosition
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit.Positions
open Percolator.Core.Impl.ClearPosition

svm_call Call accounts Clear entry Core.program opcode IxOp.clearDeadLeg records mkt : Rec.Market, pfl : Rec.Portfolio

namespace Call
variable (r : Call)
def m : Rec.Market := r.mkt.before
def m' : Rec.Market := r.mkt.after
def h : Rec.Portfolio := r.pfl.before
def h' : Rec.Portfolio := r.pfl.after
def dex : Pubkey := r.h.dex
/-- A call that succeeded, in a sane DEX. -/
def Happened : Prop := r.ok ∧ Sane r.c r.pid r.dex
end Call

/-- 1. Which position can be closed: mine in this market, if it is worth no contract at all, or if the market winds
    down. What the price did must be booked already. Otherwise refresh first, in the same transaction. If I am broke,
    only closing broke and spent positions (Op 12) ends it. My other positions do not matter.
    WARNING: a stranger may choose the moment at which my position ends. That costs me nothing in this market: its price
    does not move any more, or my position is worth no contract. But the money locked here becomes free, and free money
    pays my losses in other markets. While it was locked here, it did not. -/
def OnlyDeadOrWindingDown (r : Call) (l : Rec.Leg) : Prop :=
  r.ix.size = 1 ∧ MarketOf r.c r.pid r.dex r.mkt.key ∧
  l ∈ positions r.c r.pfl.key ∧ l.market = r.mkt.key ∧ l.side ≠ SIDE_FLAT ∧ l.entryK = index r.m l.side ∧
  (r.m.status = STATUS_WINDDOWN ∨ (r.m.status = STATUS_ACTIVE ∧ contracts l r.m = 0))

/-- 2. What I have afterwards: the money locked for the position is free. A gain that was not paid yet stays booked for
    me. Without one, nothing is left of the position, and its place is free. My other positions stay as they are.
    The freed money does not go into my other locks by itself. If one of them is not full, I need a refresh before I can
    withdraw or trade. -/
def MyMoneyIsFree (r : Call) (l : Rec.Leg) : Prop :=
  r.h'.capital.toNat = r.h.capital.toNat + l.lockedMm.toNat ∧ OnlySums r.h r.h' ∧
  let flat := { l with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 }
  ∀ x, x ∈ positions r.after r.pfl.key ↔
    (x ∈ positions r.c r.pfl.key ∧ x.marketId ≠ l.marketId) ∨ (x = flat ∧ 0 < l.posPnl)

/-- 3. What the others in the market notice: my side has fewer units, by mine. In an active market it keeps all its
    contracts, so the units of the others there become worth slightly more. In a market that winds down it has
    fewer, by those that I held. The other side, all money, the price, the rules and the status stay. -/
def OthersKeepTheirs (r : Call) (l : Rec.Leg) : Prop :=
  let m := r.m
  let m' := r.m'
  let long := l.side = SIDE_LONG
  let gone := if m.status = STATUS_WINDDOWN then contracts l m else 0
  m' = { m with oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                rawBasisShort := m'.rawBasisShort, activeLegs := m'.activeLegs } ∧
  m'.activeLegs.toNat + 1 = m.activeLegs.toNat ∧
  (if long then m'.oiLong.toNat + gone = m.oiLong.toNat ∧
      m'.rawBasisLong.toNat + l.rawBasis.toNat = m.rawBasisLong.toNat ∧
      m'.oiShort = m.oiShort ∧ m'.rawBasisShort = m.rawBasisShort
    else m'.oiShort.toNat + gone = m.oiShort.toNat ∧ m'.rawBasisShort.toNat + l.rawBasis.toNat = m.rawBasisShort.toNat ∧
      m'.oiLong = m.oiLong ∧ m'.rawBasisLong = m.rawBasisLong)

/-- **What a call that succeeded did**: sentences 1 to 3 about one position. 4. The two accounts are still a market
    and a portfolio of this DEX, only their data changes, no other account changes, no tokens move, and the DEX is still
    sane. That its vault holds what it owes is said in `Headline` (0). -/
def ClosesOnePosition : Prop := ∀ r : Call, r.Happened →
  (∃ l, OnlyDeadOrWindingDown r l ∧ MyMoneyIsFree r l ∧ OthersKeepTheirs r l) ∧
  MarketOf r.after r.pid r.dex r.mkt.key ∧ PortfolioOf r.after r.pid r.dex r.pfl.key ∧
  r.mkt.OnlyDataChanges ∧ r.pfl.OnlyDataChanges ∧ r.OnlyChanges [r.mkt.key, r.pfl.key] ∧ Sane r.after r.pid r.dex

/-- 5. Refused is every call with fewer or more than two accounts, with a market that is neither active nor winding
    down, or where the accounts are not a market and a portfolio of this program. -/
def OnlyIf : Prop := (∀ r : Call, r.ok → r.Distinct ∧ r.mkt.writable ∧ r.pfl.writable ∧
  IsRecord r.mkt.old r.pid Rec.Market.size Rec.Market.marker ∧
  IsRecord r.pfl.old r.pid Rec.Portfolio.accountSize Rec.Portfolio.marker ∧
  (r.m.status = STATUS_ACTIVE ∨ r.m.status = STATUS_WINDDOWN)) ∧ Call.ExactlyThisManyAccounts

/-- 6. It works for every position that sentence 1 allows, for anybody, whoever signs or does not. So nobody can keep a
    market from being resolved by staying in it. It needs that the DEX's vault holds the money that the DEX owes, which
    every instruction keeps true. -/
def ItWorks : Prop := ∀ (r : Call) (l : Rec.Leg) (vault : Pubkey),
  r.metas.length = 2 → r.mkt.writable → r.pfl.writable →
  Sane r.c r.pid r.dex → VaultCovers r.c r.pid r.dex vault → PortfolioOf r.c r.pid r.dex r.pfl.key →
  OnlyDeadOrWindingDown r l → r.ok

/-- 7. Examples that must exist: a dead position in an active market; the winding-down market with a gain that stays,
    and without one. -/
def Examples : Prop :=
  (∃ r : Call, r.Happened ∧ r.sg = [] ∧ r.m.status = STATUS_ACTIVE) ∧
  (∃ r : Call, r.Happened ∧ r.sg = [] ∧ r.m.status = STATUS_WINDDOWN ∧ positions r.after r.pfl.key ≠ []) ∧
  (∃ r : Call, r.Happened ∧ r.sg = [] ∧ r.m.status = STATUS_WINDDOWN ∧ positions r.after r.pfl.key = [])

end Percolator.Core.Audit.ClearPosition
