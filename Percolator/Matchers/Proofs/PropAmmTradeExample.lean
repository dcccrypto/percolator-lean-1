import Percolator.Matchers.Audit.PropAmmTrade
import Percolator.Matchers.Proofs.MatcherTrade
import Percolator.Core.Proofs.MakerIsSafeExample
import Percolator.Core.Proofs.TradeWithMatcherPage

/-!
# A trade that meets everything the PropAMM's promise asks

The trade of `MakerIsSafeExample`: the taker buys 2 of one market and 1 of another at 101, against a PropAMM with a
noted price of 100.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.MakerIsSafe.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (Call)
open Percolator.Core.Audit.TradeOp23.Example (accountsWith passed)
open Percolator.Core.Proofs.TradeExamples (key)
open Percolator.Core.Proofs.KernelRecords
open Percolator.Matchers.Audit.MatcherTrade

/-- What the PropAMM's quotes make of the two orders. -/
def fills : List Fill := TradeOp23.fillsAt (key 50) (key 51) orders ⟨⟨quotes⟩⟩

/-! ### Both can afford it -/

theorem fits : ∀ f ∈ fills, f.Fits chain := by
  kernel_facts [Fill.Fits, Young, Fill.m, position, legsIn, Fill.mark, Fill.far, Fill.bothClose,
    Fill.bothOpen, Fill.handedOver]

theorem ready : ∀ p ∈ [key 50, key 51], Ready chain p fills := by
  kernel_facts [Ready, Fresh, Fill.debt, Fill.loss, Fill.result, Fill.m, unpaid, legsIn, index, mm, im,
    marginNeeded]

theorem priced : ∀ p ∈ [key 50, key 51], Priced chain p := by
  kernel_facts [Priced, Young]

/-! What each of the two pays and needs. One fact for each trader and sum: the kernel reads every account anew. -/

def others (p : Pubkey) : List Rec.Leg := (positions chain p).filter (·.market ∉ fills.map (·.market))
def here (p : Pubkey) : List Rec.Leg := (positions chain p).filter (·.market ∈ fills.map (·.market))
def lost (p : Pubkey) : Int := (fills.map (·.loss chain p)).sum + (fills.map (·.cost chain p)).sum
def margins (p : Pubkey) (bps : Rec.Market → UInt64) : Int :=
  (fills.map fun f => marginOf (f.m chain) (f.sizeAfter chain p) (bps (f.m chain))).sum
def otherCredit (p : Pubkey) : Nat := ((others p).map fun l =>
  share (marketAt chain l.market) l.posPnl.toNat (marketAt chain l.market).totalPosPnl.toNat).sum
def tradedCredit (p : Pubkey) : Nat := (fills.map fun f => share (f.m chain) (f.gain chain p)
  ((f.m chain).totalPosPnl.toNat - unpaid chain (key 50) f.market - unpaid chain (key 51) f.market +
    f.gain chain (key 50) + f.gain chain (key 51)).toNat).sum

theorem locks : ∀ p ∈ [key 50, key 51], ∀ l ∈ others p, l.lockedMm = l.cachedMm := by
  kernel_facts [lost, others, here, margins, otherCredit, tradedCredit, cash, share, unpaid, position, legsIn,
    marginOf, cushion, im, Fill.m, Fill.loss, Fill.gain, Fill.result, Fill.cost, Fill.fee, Fill.adds, Fill.priceDiff,
    Fill.bothClose, Fill.handedOver, Fill.bothOpen, Fill.mark, Fill.far, Fill.sizeAfter]

theorem initial_taker : lost (key 50) + ((others (key 50)).map fun l => im l (marketAt chain l.market)).sum +
    margins (key 50) (·.imBps) ≤ cash chain (key 50) + otherCredit (key 50) + tradedCredit (key 50) := by
  kernel_facts [lost, others, here, margins, otherCredit, tradedCredit, cash, share, unpaid, position, legsIn,
    marginOf, cushion, im, Fill.m, Fill.loss, Fill.gain, Fill.result, Fill.cost, Fill.fee, Fill.adds, Fill.priceDiff,
    Fill.bothClose, Fill.handedOver, Fill.bothOpen, Fill.mark, Fill.far, Fill.sizeAfter]

theorem initial_maker : lost (key 51) + ((others (key 51)).map fun l => im l (marketAt chain l.market)).sum +
    margins (key 51) (·.imBps) ≤ cash chain (key 51) + otherCredit (key 51) + tradedCredit (key 51) := by
  kernel_facts [lost, others, here, margins, otherCredit, tradedCredit, cash, share, unpaid, position, legsIn,
    marginOf, cushion, im, Fill.m, Fill.loss, Fill.gain, Fill.result, Fill.cost, Fill.fee, Fill.adds, Fill.priceDiff,
    Fill.bothClose, Fill.handedOver, Fill.bothOpen, Fill.mark, Fill.far, Fill.sizeAfter]

theorem maintenance_taker : lost (key 50) + margins (key 50) (·.mmBps) ≤
    (portfolioAt chain (key 50)).capital.toNat + ((here (key 50)).map (·.lockedMm.toNat)).sum := by
  kernel_facts [lost, others, here, margins, otherCredit, tradedCredit, cash, share, unpaid, position, legsIn,
    marginOf, cushion, im, Fill.m, Fill.loss, Fill.gain, Fill.result, Fill.cost, Fill.fee, Fill.adds, Fill.priceDiff,
    Fill.bothClose, Fill.handedOver, Fill.bothOpen, Fill.mark, Fill.far, Fill.sizeAfter]

theorem maintenance_maker : lost (key 51) + margins (key 51) (·.mmBps) ≤
    (portfolioAt chain (key 51)).capital.toNat + ((here (key 51)).map (·.lockedMm.toNat)).sum := by
  kernel_facts [lost, others, here, margins, otherCredit, tradedCredit, cash, share, unpaid, position, legsIn,
    marginOf, cushion, im, Fill.m, Fill.loss, Fill.gain, Fill.result, Fill.cost, Fill.fee, Fill.adds, Fill.priceDiff,
    Fill.bothClose, Fill.handedOver, Fill.bothOpen, Fill.mark, Fill.far, Fill.sizeAfter]

theorem affords : ∀ p ∈ [key 50, key 51], Affords chain (key 50) (key 51) p fills := by
  intro p mem _
  refine ⟨priced p mem, locks p mem, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨fun _ => initial_taker, maintenance_taker⟩
  · exact ⟨fun _ => initial_maker, maintenance_maker⟩

theorem canTrade : CanTrade chain (key 50) (key 51) fills :=
  ⟨fits, by
    kernel_facts [cash, Fill.m, Fill.priceDiff, Fill.fee, Fill.adds, Fill.bothClose, Fill.handedOver, Fill.bothOpen,
      position, legsIn, Fill.mark, Fill.far], by kernel_facts [Fill.m], fun p mem => ⟨ready p mem, affords p mem, by
    revert p
    kernel_facts⟩⟩

/-! ### The vault, the transaction and the accounts -/

theorem covers : VaultCovers chain (key 1) (key 10) (key 60) := fun ks once_ => by
  have other : (chain.acctOrEmpty (key 41)).owner ≠ key 1 := by
    rw [ctx_is.1]
    decide
  have before : (TradeOp23.Example.chain.acctOrEmpty (key 41)).owner ≠ key 1 := by
    rw [TradeOp23.Example.ctx_before.1]
    decide
  have each : ∀ k, owedBy chain (key 1) (key 10) k = owedBy TradeOp23.Example.chain (key 1) (key 10) k := by
    intro k
    by_cases is : k = key 41
    · subst is
      have none_ : ∀ c : Chain, (c.acctOrEmpty (key 41)).owner ≠ key 1 → owedBy c (key 1) (key 10) (key 41) = 0 := by
        intro c foreign
        unfold owedBy
        dsimp only
        rw [ite_eq_right fun is => foreign is.1, ite_eq_right fun is => foreign is.1]
      rw [none_ _ other, none_ _ before]
    · simp only [owedBy, MarketOf, PortfolioOf, marketAt, portfolioAt, same_accounts is]
      rfl
  have vault : tokens chain (key 60) = tokens TradeOp23.Example.chain (key 60) := by
    unfold tokens
    rw [same_accounts (show key 60 ≠ key 41 by decide)]
  rw [vault]
  refine Nat.le_trans (Nat.le_of_eq ?_) (TradeOp23.Example.covers ks once_)
  exact congrArg List.sum (List.map_congr_left fun k _ => each k)

theorem setup : LocalTxSetup trade.c trade.metas trade.sg trade.ix trade.pid :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem wired : Wired PropAmm.entry trade (key 60) :=
  ⟨deployed, sane, covers, setup, by
    change (chain.acctOrEmpty (key 41)).executable = false
    decide +kernel⟩

theorem answersIfRuns : MatcherAnswersIfRuns PropAmm.entry trade := fun _ _ => by
  have sent : (TradeOp23.request trade.c trade.maker.key trade.ctx.key trade.orders).bytes = bytes := by
    rw [orders_are]
    exact congrArg MatcherRequest.bytes request_is
  rw [sent]
  exact real.accepts (fun _ _ => rfl) rfl

/-! ### The quotes -/

def offers : List Offer := [⟨101000000, 2000000⟩, ⟨101000000, 1000000⟩]

theorem asks : PropAmm.Audit.Trade.Asks trade quote := by
  refine ⟨rfl, show key 40 = trade.matcher.key by decide +kernel, rfl, ?_,
    show metasOf passed = metasOf (TradeOp23.given trade.ctx.key trade.maker.key trade.instructions.key) by
      decide +kernel⟩
  change (⟨bytes.toArray⟩ : ByteArray) = _
  rw [orders_are]
  exact congrArg (fun r : MatcherRequest => (⟨r.bytes.toArray⟩ : ByteArray)) request_is.symm

theorem contextQuotes : PropAmm.Audit.Trade.ContextQuotes trade offers := by
  refine ⟨quote, asks, quote_allowed, by decide +kernel, fun j q at_ => ?_⟩
  have small : j < 2 := (List.getElem?_eq_some_iff.mp at_).1
  have each : ∀ j < 2, ∀ q, offers[j]? = some q → q.qty = quote.filled (quote.ask j) ∧
      q.price.toNat = quote.price (quote.ask j) 100000000 0 := by
    have both : ∀ j < 2, (offers[j]?.getD ⟨0, 0⟩).qty = quote.filled (quote.ask j) ∧
        (offers[j]?.getD ⟨0, 0⟩).price.toNat = quote.price (quote.ask j) 100000000 0 := by
      decide +kernel
    intro j small q at_
    have := both j small
    rwa [at_] at this
  obtain ⟨qty, price⟩ := each j small q at_
  exact ⟨qty, 100000000, 0, noted j small, price⟩

theorem limitsAllow : LimitsAllow trade offers := by
  unfold LimitsAllow
  rw [orders_are, orders_two]
  decide

theorem fills_are : fillsOf trade offers = fills := by
  have taker : trade.taker.key = key 50 := by decide +kernel
  have maker : trade.maker.key = key 51 := by decide +kernel
  have two : offers.length = trade.orders.length := by
    rw [orders_are, orders_two]
    rfl
  have read : ∀ j q, offers[j]? = some q →
      byteArrayReadU64 ⟨⟨quotes⟩⟩ (MatcherAnswerAt.price j) = q.price ∧
      byteArrayReadU64 ⟨⟨quotes⟩⟩ (MatcherAnswerAt.qty j) = q.qty := by
    have both : ∀ j < 2, byteArrayReadU64 ⟨⟨quotes⟩⟩ (MatcherAnswerAt.price j) = (offers[j]?.getD ⟨0, 0⟩).price ∧
        byteArrayReadU64 ⟨⟨quotes⟩⟩ (MatcherAnswerAt.qty j) = (offers[j]?.getD ⟨0, 0⟩).qty := by
      decide +kernel
    intro j q at_
    have := both j (List.getElem?_eq_some_iff.mp at_).1
    rwa [at_] at this
  unfold fills
  rw [← orders_are, ← taker, ← maker]
  exact (Percolator.Matchers.Proofs.fills_are trade offers _ two read).symm

theorem canTradeTrade : CanTrade trade.c trade.taker.key trade.maker.key (fillsOf trade offers) := by
  rw [fills_are]
  exact canTrade

end Percolator.Core.Proofs.MakerIsSafe.Example

namespace Percolator.PropAmm.Audit.Trade
open Percolator.Core.Proofs.MakerIsSafe.Example

theorem tradeGoesThroughNV : TradeGoesThroughNV :=
  ⟨trade, _, offers, Percolator.Core.Proofs.TradeWithMatcherPage.onlyIf trade happened, wired, answersIfRuns,
    contextQuotes, limitsAllow, canTradeTrade⟩

end Percolator.PropAmm.Audit.Trade

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MakerIsSafe.Example."
