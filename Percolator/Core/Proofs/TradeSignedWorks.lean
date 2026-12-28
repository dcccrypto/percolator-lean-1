import Percolator.Core.Proofs.TradeSucceeds
import Percolator.Core.Proofs.TradeSignedBefore
import Percolator.Core.Proofs.TradeSigned
import Percolator.Core.Proofs.TradeRunsOk
import Percolator.Core.Proofs.TradePage
import Percolator.Core.Proofs.TradeReduces
import Percolator.Core.Proofs.TradeWithMatcherStep
import Percolator.Core.Proofs.TradeWithMatcherDone
import Percolator.Core.Proofs.PortfolioFresh

/-!
# Op 11 works

The other half of `Audit/TradeOp11`: sentences 16 (`ReducingAtTheMarkWorks`) and 17 (`TradingWorks`), and with them all
of `Promises`. An allowed call that passes what the program checks of its fills succeeds (`allowed_succeeds`); 16 and 17
are two ways to pass.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedWorks

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp11 (Call)
open Percolator.Core.Impl.Trade (call fillCalc stepCalc Order)
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Impl.TradeRecords (Filled St)
open Percolator.Core.Proofs.TradeAccepted (Means fillsOf Trades)
open Percolator.Core.Proofs.TradeBatch (Offer)
open Percolator.Core.Proofs.TradeCalls (Passes Listed)
open Percolator.Core.Proofs.TradeDone (Header read bookOf)
open Percolator.Core.Proofs.TradeSignedFill (FilledWell offerOf)
open Percolator.Core.Proofs.TradeSignedAfter (Good offer)
open Percolator.Core.Proofs.TradeSignedDone (seen fillOf fills_are rest_keys)
open Percolator.Core.Proofs.TradeSignedRead (read_ok)
open Percolator.Core.Proofs.TradeSignedBefore (Ready11 before_ok)
open Percolator.Core.Proofs.PassWorks (Fits)

/-! ### One traded market -/

theorem fillCalc_works {buyerOnly sellerOnly size price slot : UInt64} {w : Impl.TradeRecords.Market} {x y : Position}
    {v : Filled} (h : FilledWell buyerOnly sellerOnly size price slot w x y v) :
    (fillCalc buyerOnly sellerOnly size price slot w x y).eval = .ok v := by
  obtain ⟨market, price_le, ⟨short, worthShort, onlyBuyer⟩, ⟨long, worthLong, onlySeller⟩, run⟩ := h
  simp only [offerOf, Offer.run, TradeFill.fillTaker_eq, ite_true, Scalar.eval_ok_bind,
    Scalar.eval_ok_pure] at run
  obtain ⟨_, ⟨⟨m, ⟨a, n⟩, b, k⟩, filled, rfl⟩, is⟩ := run
  obtain ⟨m', a', b', n', k'⟩ := v
  simp only [TradeSums.resultOf, TradeBatch.Result.mk.injEq] at is
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := is
  simp only [fillCalc, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
  exact ⟨(), market, (), price_le, short, worthShort, long, worthLong, (), onlyBuyer, (), onlySeller, _, filled,
    rfl⟩

/-- A good fill whose sums fit is done. -/
theorem step (s : St) (g : Unit) (o : Order) (q : Unit) (w : Impl.TradeRecords.Market) (x y : Position) (v : Filled)
    (good : Good s.slot o q w x y v)
    (fits : Fits s [v]) : ∃ r, (call.perAnswer.step s g o q w x y).eval = .ok r := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := fits
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at a1 a2 a3 a4 a5 a6 a7
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at a8 a9
  have word : ((if v.n.needsInitial then (1 : UInt64) else 0) + (if v.k.needsInitial then 65536 else 0)).toNat =
      TradeSums.ofBool v.n.needsInitial + 65536 * TradeSums.ofBool v.k.needsInitial := by
    cases v.n.needsInitial <;> cases v.k.needsInitial <;> rfl
  have room : Percolator.Core.Impl.TradeWithMatcher.Room s v :=
    ⟨a1, a2, a3, a4, by rw [word]; omega, a6, a7, a8, a9⟩
  refine ⟨⟨v, Impl.TradeWithMatcher.summed s v⟩, ?_⟩
  change (stepCalc s o w x y).eval = _
  simp only [stepCalc, Scalar.eval_ok_bind]
  exact ⟨v, fillCalc_works good, (Percolator.Core.Impl.TradeWithMatcher.tally_eval s v).1 room⟩

/-! ### The fills, as `after_passes` reads them -/

/-- The fill that the order `o` makes in the market `k`. -/
def fill (a b : Pubkey) (o : Order) (_ : Unit) (k : Pubkey) : Fill :=
  { market := k, buyer := a, seller := b, qty := o.qty.toNat, price := o.price.toNat,
    buyerOnlyReduces := decide (o.buyerOnly ≠ 0), sellerOnlyReduces := decide (o.sellerOnly ≠ 0) }

theorem means (a b : Pubkey) : Means Good offer a b (fill a b) where
  market _ _ _ := rfl
  sides _ _ _ := .inl ⟨rfl, rfl⟩
  offer _ o _ _ w x y := by
    unfold TradeSignedAfter.offer TradeSignedFill.offerOf fill
    dsimp only
    rw [UInt64.ofNat_toNat, UInt64.ofNat_toNat, decide_eq_true rfl]
  good _ o q k d x y v good := by
    obtain ⟨⟨mark, status⟩, price_le, ⟨short, worthShort, onlyBuyer⟩, ⟨long, worthLong, onlySeller⟩, -⟩ := good
    have book := TradeViews.book_eval d
    have status : (Rec.Market.readBytes d).status = STATUS_ACTIVE ∨
        (Rec.Market.readBytes d).status = STATUS_WINDDOWN := by
      refine (TradeWithMatcherDone.low_status _).mp ?_
      have byte := TradeViews.byte4_of d 0
      exact byte ▸ status
    have reduces {some : UInt8} {had : UInt64} (yes : decide (some ≠ 0) = true)
        (h : some.toUInt64 = 0 ∨ o.qty ≤ had) : o.qty.toNat ≤ had.toNat :=
      UInt64.le_iff_toNat_le.mp (h.resolve_left fun z => of_decide_eq_true yes (TradeWithMatcherDone.wide.mp z))
    have isA : (fill a b o q k).buyer = a := rfl
    rw [ite_eq_left isA, ite_eq_left isA]
    rw [book] at worthShort worthLong
    exact ⟨⟨o.qty.toNat_lt, UInt64.le_iff_toNat_le.mp price_le⟩, ⟨mark, status⟩,
      fun only => ⟨short, worthShort, reduces only onlyBuyer⟩,
      fun only => ⟨long, worthLong, reduces only onlySeller⟩⟩

theorem trades : Trades call 0 1 2 false Good offer :=
  ⟨TradeSignedAfter.isTrade, TradeSignedAfter.isLook, TradeSignedAfter.runs, ⟨rfl, rfl⟩, TradeSignedAfter.atEnd,
    ⟨rfl, rfl⟩⟩

theorem fills_are_read (t : Call) (count : 5 ≤ t.metas.length) :
    t.fills = fillsOf call (fill t.buyer.key t.seller.key) (seen t count) (seen t count) := by
  rw [fills_are t count]
  exact (TradeAfter.map_zipIdx (fillOf (seen t count)) _ 0).symm

/-- A fill that passes the header checks and that the calculation accepts is good. -/
theorem good_fill {c : Chain} {pid dex p q k : Pubkey} (sane : Sane c pid dex)
    (records : PortfolioOf c pid dex p ∧ PortfolioOf c pid dex q) (two : p ≠ q) (isM : MarketOf c pid dex k)
    {o : Order} {a : Unit} {d : ByteArray} (market : Rec.Market.readBytes d = marketAt c k)
    (header : Header c (fill p q o a k)) {v : Filled} {slot : UInt64}
    (run : (offer slot o a (Impl.TradeRecords.market.eval d) (read c p k) (read c q k)).run.eval =
      .ok (TradeSums.resultOf v)) :
    Good slot o a (Impl.TradeRecords.market.eval d) (read c p k) (read c q k) v := by
  have sound := TradeDone.sound_of sane records.1 records.2 two isM
  have mineA := TradeDone.position_before (k := k) sane records.1
  have mineB := TradeDone.position_before (k := k) sane records.2
  unfold TradeEffects.position at mineA mineB
  have book : Impl.TradeRecords.bookOf (Impl.TradeRecords.market.eval d) = bookOf (marketAt c k) := by
    rw [TradeViews.book_eval, market]
  have inL := sound.within.1
  have inS := sound.within.2
  have m : (fill p q o a k).m c = Rec.Market.readBytes d := market.symm
  have price := header.market.1
  have status := header.market.2
  have onlyB := header.reduces.1
  have onlyS := header.reduces.2
  rw [m] at price status
  obtain ⟨short, worthShort⟩ := TradeReduces.worth_works (s := (bookOf (marketAt c k)).short)
    (units := (read c p k).short) (by omega)
  obtain ⟨long, worthLong⟩ := TradeReduces.worth_works (s := (bookOf (marketAt c k)).long)
    (units := (read c q k).long) (by omega)
  refine ⟨⟨(UInt64.pos_iff_ne_zero.mp price :), ?_⟩, UInt64.le_iff_toNat_le.mpr header.sizes.2,
    ⟨short, book ▸ worthShort, ?_⟩, ⟨long, book ▸ worthLong, ?_⟩, run⟩
  · have byte := TradeViews.byte4_of d 0
    exact byte ▸ (TradeWithMatcherDone.low_status _).mpr status
  · by_cases only : o.buyerOnly = 0
    · exact .inl (TradeWithMatcherDone.wide.mpr only)
    right
    have le : position c p k ≤ -(o.qty.toNat : Int) := onlyB (decide_eq_true only)
    have is : short.toNat = TradeEffects.heldOf (bookOf (marketAt c k)).short (read c p k).short :=
      TradeFill.worth_ok worthShort
    rw [mineA] at le
    rw [UInt64.le_iff_toNat_le]
    omega
  · by_cases only : o.sellerOnly = 0
    · exact .inl (TradeWithMatcherDone.wide.mpr only)
    right
    have le : (o.qty.toNat : Int) ≤ position c q k := onlyS (decide_eq_true only)
    have is : long.toNat = TradeEffects.heldOf (bookOf (marketAt c k)).long (read c q k).long :=
      TradeFill.worth_ok worthLong
    rw [mineB] at le
    rw [UInt64.le_iff_toNat_le]
    omega

/-! ### All of it -/

/-- **An allowed call succeeds if its fills pass what the program checks after the first pass.** -/
theorem allowed_succeeds (t : Call) (vault : Pubkey) (allowed : t.Allowed) (sane : Sane t.c t.pid t.dex.key)
    (backed : VaultCovers t.c t.pid t.dex.key vault) (setup : LocalTxSetup t.c t.metas t.sg t.ix t.pid)
    (passes : Passes t.c t.pid t.dex.key t.buyer.key t.seller.key t.fills false) : t.ok := by
  obtain ⟨accounts, few, -, each⟩ := allowed
  have count : 5 ≤ t.metas.length := t.enough
  have g : Ready11 t vault :=
    ⟨accounts, sane, backed, setup.keys, fun p hp => (each p hp).1.1, few⟩
  obtain ⟨asked, before⟩ := before_ok g count
  have from_ : TradeChain.FromChain t.c (seen t count) := TradeChain.from_inputs t.pid t.fits count
  have keys : (seen t count).key 0 = t.dex.key ∧ (seen t count).key 1 = t.buyer.key ∧
      (seen t count).key 2 = t.seller.key := ⟨rfl, rfl, rfl⟩
  have at1 : (seen t count).acct 1 = t.c.acctOrEmpty t.buyer.key := from_.acct 1
  have at2 : (seen t count).acct 2 = t.c.acctOrEmpty t.seller.key := from_.acct 2
  have goodA := TradeBridge.good_of sane passes.records.1
  have goodB := TradeBridge.good_of sane passes.records.2
  have checked := TradeBefore.before_ok trades.look trades.all (at1 ▸ goodA) (at2 ▸ goodB) before
  have r := read_ok checked.read
  have caps : asked.read.capT = (portfolioAt t.c t.buyer.key).capital ∧
      asked.read.capM = (portfolioAt t.c t.seller.key).capital := by
    rw [r.capital.1, r.capital.2, at1, at2]
    exact ⟨rfl, rfl⟩
  have size : 1 + 18 * t.markets.length ≤ t.ix.size := by
    obtain ⟨-, -, -, -, -, -, size, -⟩ := accounts
    exact size
  have long : (1 : UInt64).toNat ≤ t.ix.size := by
    change 1 ≤ t.ix.size
    omega
  have unique : ((t.metas.take 5).map TxAccMeta.key).Nodup :=
    setup.keys.sublist ((List.take_sublist 5 t.metas).map _)
  suffices done : ∃ out, call.after (seen t count) (seen t count) asked () = .ok out by
    obtain ⟨out, after⟩ := done
    exact TradeRuns.attempt_ok t count unique long before after
  rw [fills_are_read t count] at passes
  have eight : EightPlaces t.c t.buyer.key ((fillsOf call (fill t.buyer.key t.seller.key) (seen t count)
        (seen t count)).map (·.market)) ∧
      EightPlaces t.c t.seller.key ((fillsOf call (fill t.buyer.key t.seller.key) (seen t count)
        (seen t count)).map (·.market)) := by
    rw [← fills_are_read t count]
    exact ⟨(each _ List.mem_cons_self).2.1, (each _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.1⟩
  obtain ⟨sa, sb⟩ := TradeSucceeds.sides_of sane passes.records trades from_ rfl keys before caps
  have two := passes.two
  refine TradeSucceeds.after_passes (h := call) (fill := fill t.buyer.key t.seller.key) sane backed trades
    (means _ _) step from_ rfl keys before caps passes eight fun z mem v run => ?_
  have inRest : z.1.1 ∈ (seen t count).rest :=
    List.fst_mem_of_mem_zipIdx (List.mem_filter.mp (List.fst_mem_of_mem_zipIdx mem)).1
  have market : Rec.Market.readBytes z.1.1.acct.data = marketAt t.c z.1.1.key := by
    unfold marketAt
    rw [← sa.passed.acct _ inRest]
  have header := passes.header _ (List.mem_map_of_mem mem)
  unfold AfterWorks.offerFor at run
  rw [at1, at2, sa.held_is inRest, sb.held_is inRest] at run ⊢
  exact good_fill sane passes.records two (sa.passed.market _ inRest) market header run

/-- The traded markets are passed, each once. -/
theorem fills_passed (t : Call) (count : 5 ≤ t.metas.length) : (t.fills.map (·.market)).Sublist t.keys := by
  rw [fills_are t count, ← rest_keys t count, List.map_map]
  refine List.Sublist.trans (List.filter_sublist.map _) ?_
  change (((seen t count).rest.zipIdx).map fun p => p.1.key).Sublist _
  rw [TradeAfter.map_zipIdx (fun e : TrailEntry => e.key)]
  exact List.Sublist.refl _

open Classical in
/-- What `TradeCalls` asks of an allowed call, whatever its prices. -/
theorem asked_of (t : Call) (allowed : t.Allowed) :
    PortfolioOf t.c t.pid t.dex.key t.buyer.key ∧ PortfolioOf t.c t.pid t.dex.key t.seller.key ∧
    t.buyer.key ≠ t.seller.key ∧
    (∀ f ∈ t.fills, MarketOf t.c t.pid t.dex.key f.market ∧
      (f.buyer = t.buyer.key ∧ f.seller = t.seller.key ∨ f.buyer = t.seller.key ∧ f.seller = t.buyer.key)) ∧
    (t.fills.map (·.market)).Nodup ∧ Listed t.c t.pid t.dex.key t.buyer.key t.seller.key t.fills := by
  have count : 5 ≤ t.metas.length := t.enough
  obtain ⟨two, -, -, -, -, -, -, -, isA, isB, -, -, -, -, passed⟩ := allowed.1
  obtain ⟨-, markets, ascending, all⟩ := passed
  have inside := fills_passed t count
  have nodup : t.keys.Nodup := (List.pairwise_map.mp ascending).imp fun lt e => by
    rw [e] at lt
    exact Nat.lt_irrefl _ lt
  refine ⟨isA, isB, two, fun f hf => ⟨(markets _ (inside.subset (List.mem_map_of_mem hf))).1, ?_⟩,
    nodup.sublist inside, t.keys.filter fun k => decide (k ∈ t.fills.map (·.market) ∨
      ∃ p ∈ [t.buyer.key, t.seller.key], ∃ l ∈ positions t.c p, l.market = k), fun k hk => ?_, ?_, fun k => ?_⟩
  · obtain ⟨o, -, rfl⟩ := List.mem_map.mp hf
    exact .inl ⟨rfl, rfl⟩
  · exact (markets k (List.mem_filter.mp hk).1).1
  · exact List.Pairwise.sublist (List.filter_sublist.map _) ascending
  · rw [List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with h | ⟨p, hp, l, hl, rfl⟩
    · exact inside.subset h
    · exact all p hp l hl

/-- **16. Two owners who only reduce at the mark always can.** -/
theorem reducingAtTheMarkWorks : TradeOp11.ReducingAtTheMarkWorks := by
  intro t vault allowed sane backed setup only
  obtain ⟨isA, isB, two, markets, once, listed⟩ := asked_of t allowed
  have ready (p : Pubkey) (hp : p ∈ [t.buyer.key, t.seller.key]) : Ready t.c p t.fills := (allowed.2.2.2 p hp).1
  refine allowed_succeeds t vault allowed sane backed setup <|
    TradeCalls.reducing_passes sane backed isA isB two markets once listed (fun f hf => ?_)
      (ready _ List.mem_cons_self) (ready _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨some, -, priced, status, -⟩ := allowed.2.2.1 f hf
  obtain ⟨zero, buys, sells⟩ := only f hf
  exact ⟨some, zero, priced, status, buys, sells⟩

/-- **17. Every other trade works too**, with the money it needs (`CanTrade`). -/
theorem tradingWorks : TradeOp11.TradingWorks := by
  intro t vault allowed sane backed setup can
  obtain ⟨isA, isB, two, markets, once, listed⟩ := asked_of t allowed
  exact allowed_succeeds t vault allowed sane backed setup <|
    TradeCalls.passes_of_canTrade sane backed isA isB two markets once listed nofun can

/-- "Refresh first", for 17: after UpdatePortfolio a portfolio is `Fresh` as any trade asks it. -/
theorem refreshed_for (r : Percolator.Core.Audit.PortfolioText.Call IxOp.refreshLeg) (h : r.Happened)
    (fills : List Fill) : Fresh r.after r.portfolio.key (fills.map (·.market)) :=
  fun l mine _ => Portfolio.refreshed_is_fresh r h l mine List.not_mem_nil

/-- **Everything that `Audit/TradeOp11` promises of Op 11.** -/
theorem promises : TradeOp11.Promises :=
  ⟨TradeSignedDone.onlyIf, TradeSignedDone.whatItDoes, reducingAtTheMarkWorks, tradingWorks⟩

end Percolator.Core.Proofs.TradeSignedWorks

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeSignedWorks."
