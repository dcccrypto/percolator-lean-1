import Percolator.Core.Proofs.TradeWithMatcherAnswers
import Percolator.Core.Proofs.TradeWithMatcherAsked
import Percolator.Core.Proofs.TradeWithMatcherBefore
import Percolator.Core.Proofs.TradeWithMatcherRunsOk
import Percolator.Core.Proofs.TradeWithMatcherWorks
import Percolator.Core.Proofs.TradeSucceeds

/-!
# Op 23 works if the matcher answers well

`answeredTradesWork` is sentence 18 of `Audit/TradeOp23`: `TradeWithMatcherBefore` before the call,
`TradeWithMatcherAnswers` for what the matcher left, `TradeSucceeds` after it.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherCallWorks

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (Call)
open Percolator.Core.Impl.TradeWithMatcher (call)
open Percolator.Core.Proofs.TradeAccepted (fillsOf)
open Percolator.Core.Proofs.TradeWithMatcherDone (fill fills_are)
open Percolator.Core.Proofs.TradeWithMatcherRun (seen orders_are rest_keys lineOf)

variable {t : Call}

theorem order_markets (t : Call) (count : 7 ≤ t.metas.length) :
    t.orders.map (·.market) = TradeSide.tradedKeys (seen t count).rest (call.traded (seen t count)) := by
  rw [orders_are t count, List.map_map]
  rfl

theorem fills_names (t : Call) (answer : ByteArray) :
    (TradeOp23.fillsAt t.taker.key t.maker.key t.orders answer).map (·.market) = t.orders.map (·.market) := by
  unfold TradeOp23.fillsAt
  rw [List.map_map]
  exact TradeAfter.map_zipIdx (fun o : OrderLine => o.market) t.orders 0

/-- The traded markets are passed, each once. -/
theorem orders_passed (t : Call) (count : 7 ≤ t.metas.length) : (t.orders.map (·.market)).Sublist t.keys := by
  rw [order_markets t count, ← rest_keys t count]
  refine List.Sublist.trans (List.filter_sublist.map _) ?_
  rw [TradeAfter.map_zipIdx (fun e : TrailEntry => e.key)]
  exact List.Sublist.refl _

open Classical in
/-- **What the matcher answered passes everything that the program checks after the call.** -/
theorem passes {vault : Pubkey} (g : TradeWithMatcherBefore.Ready23 t vault) (count : 7 ≤ t.metas.length)
    {answer : ByteArray}
    (can : CanTrade t.c t.taker.key t.maker.key (TradeOp23.fillsAt t.taker.key t.maker.key t.orders answer)) :
    TradeCalls.Passes t.c t.pid t.dex.key t.taker.key t.maker.key
      (TradeOp23.fillsAt t.taker.key t.maker.key t.orders answer) true := by
  obtain ⟨two, -, -, -, -, -, -, -, isA, isB, -, -, -, -, -, -, -, -, -, -, -, -, passed⟩ := g.accounts
  obtain ⟨-, markets, ascending, all⟩ := passed
  have names := fills_names t answer
  have inside := orders_passed t count
  have nodup : t.keys.Nodup := (List.pairwise_map.mp ascending).imp fun lt e => by
    rw [e] at lt
    exact Nat.lt_irrefl _ lt
  refine TradeCalls.passes_of_canTrade g.sane g.backed isA isB two (fun f hf => ⟨?_, ?_⟩)
    (names ▸ nodup.sublist inside) ?_ (fun _ => g.maker) can
  · have : f.market ∈ t.orders.map (·.market) := names ▸ List.mem_map_of_mem hf
    exact (markets _ (inside.subset this)).1
  · obtain ⟨⟨o, j⟩, -, rfl⟩ := List.mem_map.mp hf
    by_cases buys : o.flag2 = true
    · exact .inl ⟨ite_eq_left buys, ite_eq_left buys⟩
    · exact .inr ⟨ite_eq_right buys, ite_eq_right buys⟩
  · refine ⟨t.keys.filter fun k => decide (k ∈ t.orders.map (·.market) ∨
      ∃ p ∈ [t.taker.key, t.maker.key], ∃ l ∈ positions t.c p, l.market = k), fun k hk => ?_, ?_, fun k => ?_⟩
    · exact (markets k (List.mem_filter.mp hk).1).1
    · exact List.Pairwise.sublist (List.filter_sublist.map _) ascending
    · rw [List.mem_filter, decide_eq_true_eq, names]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases h with h | ⟨p, hp, l, hl, rfl⟩
      · exact inside.subset h
      · exact all p hp l hl

/-- The quote for one order is what `good_fill` asks. -/
theorem quote_fits {x y : Query.Inputs (Fin 7)} {e : TrailEntry} {i j : Nat}
    (quote : TradeWithMatcherDone.QuoteOk (y.acct 5).data (lineOf x (e, i)) j) :
    let o := call.legOf x i
    let q := TradeAfter.answerAt call y j
    (0 < q.size ∧ q.size ≤ o.qty) ∧ (0 < q.price ∧ q.price ≤ MAX_PRICE) ∧
      if o.buys ≠ 0 then q.price ≤ o.limit else o.limit ≤ q.price := by
  dsimp only
  obtain ⟨p0, pMax, q0, qMax, within⟩ := quote
  rw [TradeWithMatcherDone.quote_of]
  refine ⟨⟨q0, qMax⟩, ⟨p0, pMax⟩, ?_⟩
  by_cases buys : (call.legOf x i).buys = 0
  · rw [ite_eq_right fun h => h buys]
    exact (ite_eq_right (by simp [lineOf, buys])).mp within
  · rw [ite_eq_left buys]
    exact (ite_eq_left (by simp [lineOf, buys])).mp within

/-- Each quote gives a good fill, if the calculation accepts it. -/
theorem well {count : 7 ≤ t.metas.length} {asked : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}
    (s : TradeWithMatcherRun.Seen t (seen t count) asked) (sane : Sane t.c t.pid t.dex.key)
    (two : t.taker.key ≠ t.maker.key) {must must' : Nat → Bool}
    (sa : TradeSide.Side t.c t.pid t.dex.key t.taker.key (seen t count).rest must)
    (sb : TradeSide.Side t.c t.pid t.dex.key t.maker.key (seen t count).rest must') {y : Query.Inputs (Fin 7)}
    (quotes : ∀ p ∈ t.orders.zipIdx, TradeWithMatcherDone.QuoteOk (y.acct 5).data p.1 p.2)
    (headers : ∀ f ∈ fillsOf call (fill t.taker.key t.maker.key) (seen t count) y, TradeDone.Header t.c f) :
    ∀ z ∈ (AfterWorks.tradedOf call (seen t count)).zipIdx, ∀ v,
      (AfterWorks.offerFor call (TradeWithMatcherAfter.offer t.c.slot) (seen t count) y ((seen t count).acct 1).data
        ((seen t count).acct 3).data z).run.eval = .ok (TradeSums.resultOf v) →
      TradeWithMatcherAfter.Good t.c.slot (call.legOf (seen t count) z.1.2) (TradeAfter.answerAt call y z.2)
        (Impl.TradeRecords.market.eval z.1.1.acct.data)
        (TradeRows.held ((seen t count).acct 1).data (TradeFolds.idAt z.1.1))
        (TradeRows.held ((seen t count).acct 3).data (TradeFolds.idAt z.1.1)) v := by
  have at1 : (seen t count).acct 1 = t.c.acctOrEmpty t.taker.key := s.from_.acct 1
  have at3 : (seen t count).acct 3 = t.c.acctOrEmpty t.maker.key := s.from_.acct 3
  have order (z : (TrailEntry × Nat) × Nat) (mem : z ∈ (AfterWorks.tradedOf call (seen t count)).zipIdx) :
      TradeWithMatcherDone.QuoteOk (y.acct 5).data (lineOf (seen t count) z.1) z.2 := by
    refine quotes (_, z.2) ?_
    rw [orders_are t count, List.zipIdx_map]
    exact List.mem_map_of_mem (f := Prod.map (lineOf (seen t count)) id) mem
  have header (z : (TrailEntry × Nat) × Nat) (mem : z ∈ (AfterWorks.tradedOf call (seen t count)).zipIdx) :=
    headers _ (List.mem_map_of_mem mem)
  have markets := s.markets
  have rest := s.from_.rest
  rw [at1, at3]
  clear quotes headers at1 at3 s
  generalize seen t count = x at *
  intro z mem v run
  have inRest : z.1.1 ∈ x.rest := List.fst_mem_of_mem_zipIdx (List.mem_filter.mp (List.fst_mem_of_mem_zipIdx mem)).1
  have market : Rec.Market.readBytes z.1.1.acct.data = marketAt t.c z.1.1.key := by
    unfold marketAt
    rw [← rest _ inRest]
  unfold AfterWorks.offerFor at run
  rw [sa.held_is inRest, sb.held_is inRest] at run ⊢
  obtain ⟨size, price, within⟩ := quote_fits (order z mem)
  exact TradeWithMatcherAnswers.good_fill sane ⟨sa.portfolio, sb.portfolio⟩ two (markets _ inRest).2.2 market
    (header z mem) size price within run

/-- **18. A call succeeds if the matcher answers well.** -/
theorem answeredTradesWork : TradeOp23.AnsweredTradesWork := by
  intro t vault ⟨accounts, few, orders, taker, maker, eightA, eightB⟩ sane backed setup ⟨still, accepts, answers⟩
  have count : 7 ≤ t.metas.length := t.enough
  have g : TradeWithMatcherBefore.Ready23 t vault :=
    ⟨accounts, sane, backed, setup.keys, taker, maker, fun o ho => (orders o ho).1, few⟩
  obtain ⟨asked, before⟩ := TradeWithMatcherBefore.before_ok g count
  have s := TradeWithMatcherRun.seen_of t sane count before
  have data := TradeWithMatcherAsked.data_is t sane count before
  have number : asked.read.seq + 1 = TradeOp23.number t.c t.ctx.key := by
    rw [s.read.number, s.from_.acct 5]
    rfl
  have caps : asked.read.capT = (portfolioAt t.c t.taker.key).capital ∧
      asked.read.capM = (portfolioAt t.c t.maker.key).capital := by
    rw [s.read.capital.1, s.read.capital.2, s.from_.acct 1, s.from_.acct 3]
    exact ⟨rfl, rfl⟩
  have keys : (seen t count).key 0 = t.dex.key ∧ (seen t count).key 1 = t.taker.key ∧
      (seen t count).key 3 = t.maker.key := ⟨rfl, rfl, rfl⟩
  obtain ⟨two, -, -, -, written, -, -, -, -, -, -, -, -, -, -, owner, -, -, other, -⟩ := accounts
  have unique : ((t.metas.take 7).map TxAccMeta.key).Nodup :=
    setup.keys.sublist ((List.take_sublist 7 t.metas).map _)
  refine TradeWithMatcherRuns.attempt_ok t count unique before other (fun a mem yes => ?_) ?_ fun c₂ left => ?_
  · change a ∈ [((5 : Fin 7), true), (3, false), (6, false)] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨written, still⟩
    · cases yes
    · cases yes
  · rw [data]
    exact accepts
  rw [data] at left
  obtain ⟨live, good, limits, can⟩ := answers c₂ left
  have small := TradeWithMatcherAnswers.size_fits owner (fun c₂ left => (answers c₂ left).1) left
  intro y
  have ctx : y.acct 5 = c₂.acctOrEmpty t.ctx.key := rfl
  have good' := good
  unfold TradeOp23.Answered at good'
  rw [← number] at good'
  have fine := TradeWithMatcherAnswers.answer_works (y := y) (a := asked.read) live written small good'
  refine ⟨fine.1, fine.2, ?_⟩
  have pass := passes g count can
  have quotes := TradeWithMatcherAnswers.quotes_ok good limits
  have eight : EightPlaces t.c t.taker.key ((TradeOp23.fillsAt t.taker.key t.maker.key t.orders
        (y.acct 5).data).map (·.market)) ∧
      EightPlaces t.c t.maker.key ((TradeOp23.fillsAt t.taker.key t.maker.key t.orders
        (y.acct 5).data).map (·.market)) := by
    rw [fills_names]
    exact ⟨eightA, eightB⟩
  rw [← ctx] at pass quotes
  rw [fills_are t count y] at pass eight
  obtain ⟨sa, sb⟩ := TradeSucceeds.sides_of sane s.records TradeWithMatcherDone.trades s.from_ rfl keys before caps
  refine TradeSucceeds.after_passes (h := call) (fill := fill t.taker.key t.maker.key) sane backed
    TradeWithMatcherDone.trades (TradeWithMatcherDone.means two) TradeWithMatcherWorks.step s.from_ rfl keys before caps
    pass eight (well s sane two sa sb quotes pass.header)

end Percolator.Core.Proofs.TradeWithMatcherCallWorks

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherCallWorks."
