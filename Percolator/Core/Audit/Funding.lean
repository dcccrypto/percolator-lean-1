import Percolator.Records

/-!
# Funding

Core computes funding itself; the price key sends only the price. The **premium** of a market says how far people
trade from the mark: above it longs pay, below it shorts pay. Every trade that opens or hands over contracts moves it
(`Trade` sentence 8), and a price update charges it (`Cranks`, Op 4). A premium of the whole market for eight hours is
charged as such: 1% of premium is 1% of the mark in eight hours, and in proportion for a shorter time. Example: the
premium is 0.1%, as when people keep trading 0.1% above the mark. Then somebody who is long $10,000 pays $10 in eight
hours to the shorts.

So who sends price updates, and how often, does not change what is owed: what a premium adds up to is counted from the
slot of its trade, slot by slot, and an update only writes down what it charged.

Two numbers of the market are in the second half of `fundingCfg`: the funding cap, in basis points per eight hours, and
the fade, in slots. The premium loses the same amount in every slot: the largest premium is gone after the fade. With a
fade of 0 it never ends: the last trade sets the rate until the next one.

A market without a funding cap, or without a trading fee, has no funding.

A market that winds down gets no price update any more: what is not charged yet is dropped, for both sides.

WARNING: the price is paid by who holds the position when the update comes, not by who held it while the premium
stood. Who opens shortly before a late update pays for the whole wait; who closes before it pays nothing.

WARNING: somebody can move the premium by trading with themself. Only the trading fee deters it, and whoever receives
the fees pays nothing. Contracts that open later take their share of it away (`Trade` sentence 8b), except the part
that their own price confirms: a fill on the same side and at least as far from the mark takes nothing away. What the
premium added up to before, they still pay (the warning above). Look at who receives the fees, at the cap and at the
fade (`CreateMarket`, "Before you use somebody's market").
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Funding
open LeanSVM Percolator

/-- A premium and what is owed are stored above `PREM_ZERO`. -/
def premium (m : Rec.Market) : Int := (m.premiumEwma.toNat : Int) - PREM_ZERO.toNat
/-- Owed and not yet charged, in premium-slots: one part of `PREM_FULL` for one slot. Above 0 the longs pay. -/
def owed (m : Rec.Market) : Int := (m.fundingOwed.toNat : Int) - PREM_ZERO.toNat
def capBps (m : Rec.Market) : Nat := ((m.fundingCfg >>> 32) &&& 0xFFFF).toNat
def fadeSlots (m : Rec.Market) : Nat := ((m.fundingCfg >>> 48) &&& 0xFFFF).toNat
/-- The largest premium of a market: its `maxMoveBps` or its funding cap, whichever is less. -/
def top (m : Rec.Market) : Nat := min m.maxMoveBps.toNat (capBps m) * (PREM_FULL.toNat / 10000)
/-- What the premium loses in a slot. -/
def speed (m : Rec.Market) : Nat := if fadeSlots m = 0 then 0 else top m / fadeSlots m
/-- The size of the premium `i` slots after the trade that set it. -/
def size (m : Rec.Market) (i : Nat) : Nat := (premium m).natAbs - speed m * i
/-- The premium as it is at `slot`. -/
def premiumAt (m : Rec.Market) (slot : Nat) : Int := (premium m).sign * size m (slot - m.premiumSlot.toNat)
/-- What is left of the premium `p` when `opens` of `all` open contracts are new and trade at the premium `own`. The part
    that `own` confirms stays: the middle one of 0, `p` and `own`. The new contracts take their share of the rest away. A
    trade takes up to a quarter of it anyway (`Trade` sentence 8), so this is only what is above that. -/
def thinned (p own : Int) (opens all : Nat) : Int :=
  let confirmed := max (min p own) (min 0 (max p own))
  p - ((p - confirmed) * (min (opens * 1000000 / all - 250000) 750000 : Nat)).tdiv 750000
/-- A price update counts at most ten times eight hours since the last one. -/
def counted (m : Rec.Market) (slot : Nat) : Nat :=
  m.lastOracleSlot.toNat + min (slot - m.lastOracleSlot.toNat) (SLOTS_PER_8H.toNat * 10)
/-- What is owed at `slot`: what was written down, and the premium of every slot since then. "Then" is the later of the
    last price update and the trade that set the premium. -/
def owedAt (m : Rec.Market) (slot : Nat) : Int :=
  let from' := max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat
  let to := counted m slot - m.premiumSlot.toNat
  owed m + (premium m).sign * ((List.range' from' (to - from')).map (size m)).sum

end Percolator.Core.Audit.Funding
