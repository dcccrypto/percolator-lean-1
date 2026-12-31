import Percolator.BufferPools.Audit.ShareValue
import Percolator.Oracles.Audit.AdapterHistory

/-!
# A market with the oracle adapter gets its price from the feed only

A market whose price key is the address of an oracle adapter gets a new price only when that adapter is cranked, and the
new mark price is what the adapter decides from its feed. As long as the market is there and keeps its number, no
instruction of Core, of the adapter or of anybody else moves the price in any other way, and none of them ties the
market to another feed or changes the adapter's settings.

What this does not say:
* when anybody cranks: the price can be as old as the market's own limit on age allows;
* that the feed is right: the adapter trusts what its feed account holds, within the limits set at `Init`;
* anything about funding.

ASSUMED: no other adapter record has the same signing address (`Fed.own`; it would be a SHA-256 collision).

Proofs in `Proofs/PriceFromTheFeed.lean`. That the premises hold together, also for a step in which the price moves, is
shown in `Proofs/PriceFromTheFeedExample*.lean`.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.PriceFromTheFeed
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt Percolator Percolator.Oracles.Audit
open Percolator.Core.Audit Percolator.Oracles.Audit.AdapterHistory Percolator.Oracles.Audit.AdapterCrank
open Percolator.BufferPools.Audit.ShareValue (Step)

/-- The market `mkt` of the real Core gets its price from the adapter `a`: they name each other, and the market's price
key is the address that only the adapter signs for. -/
structure Fed (ada core : Deployment) (c : Chain) (dex mkt a : Pubkey) : Prop where
  programs : Reached Percolator.Oracle.Adapter.dispatch ada c ∧ Reached Percolator.Core.program core c ∧
    ada.progId ≠ core.progId
  market : MarketOf c core.progId dex mkt
  adapter : IsAdapter c ada.progId a
  names : (adapterAt c a).percProg = core.progId ∧ (adapterAt c a).market = mkt ∧ (adapterAt c a).dex = dex ∧
    (adapterAt c a).marketId = (marketAt c mkt).marketId
  key : IsProgramAddress (AdapterInit.seeds a) (adapterAt c a).pdaBump ada.progId (marketAt c mkt).oracleAuth
  alone : OnlyItSigns ada (marketAt c mkt).oracleAuth
  /-- ASSUMED: no other adapter signs for the same address (that would be a SHA-256 collision). -/
  own : ∀ b bump, IsProgramAddress (AdapterInit.seeds b) bump ada.progId (marketAt c mkt).oracleAuth → b = a

/-- In any step, the market's price (mark, its slot, and the two indexes that it moves) stays, or the adapter was
cranked
and the new mark is what it decided, at the current slot. -/
def ThePriceIsTheFeeds : Prop := ∀ (ada core : Deployment) (c c' : Chain) (dex mkt a : Pubkey) (e : TxEntry) runs,
  Fed ada core c dex mkt a → Step ada core c e runs c' → MarketOf c' core.progId dex mkt →
  (marketAt c' mkt).marketId = (marketAt c mkt).marketId →
  let m := marketAt c mkt; let m' := marketAt c' mkt
  (m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.kLong = m.kLong ∧ m'.kShort = m.kShort) ∨
  ∃ (d : Crank) (u : UInt64), Ran d ada c e c' ∧ d.adapter.key = a ∧ d.market.key = mkt ∧
    d.facts.decides = .ok u ∧ m'.markPrice = u ∧ m'.lastOracleSlot = c.slot

/-- After any step the market still gets its price from the adapter. -/
def ItStaysFed : Prop := ∀ (ada core : Deployment) (c c' : Chain) (dex mkt a : Pubkey) (e : TxEntry) runs,
  Fed ada core c dex mkt a → Step ada core c e runs c' → MarketOf c' core.progId dex mkt →
  (marketAt c' mkt).marketId = (marketAt c mkt).marketId → Fed ada core c' dex mkt a

end Percolator.Oracles.Audit.PriceFromTheFeed
