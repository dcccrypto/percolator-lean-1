import Percolator.Core.Proofs.TradeWithMatcherRun

/-!
# An accepted Op 23 is `Done`

`means`: how Op 23 reads its fills. `fills_are`: the fills of `Audit/TradeOp23` are those. `done`: together with
`TradeAccepted.done`. The program writes nothing to the matcher's account, so after the transaction it holds what the
matcher left.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (Call)
open Percolator.Core.Impl.TradeWithMatcher (call Order Quote)
open Percolator.Core.Proofs.TradeAfter (answerAt)
open Percolator.Core.Proofs.TradeAccepted (Means Trades Accepted Ended fillsOf)
open Percolator.Core.Proofs.TradeHeader (Checks)
open Percolator.Core.Proofs.TradeWithMatcherAfter (Good offer)
open Percolator.Core.Proofs.TradeWithMatcherRun (seen ran seen_of orders_are lineOf)

/-! ### The fills -/

/-- The fill of one order with the matcher's quote for it. -/
def fill (taker maker : Pubkey) (o : Order) (q : Quote) (k : Pubkey) : Fill :=
  { market := k, buyer := if o.buys ≠ 0 then taker else maker, seller := if o.buys ≠ 0 then maker else taker,
    qty := q.size.toNat, price := q.price.toNat,
    buyerOnlyReduces := decide (o.buys ≠ 0) && decide (o.onlyReduce ≠ 0),
    sellerOnlyReduces := !decide (o.buys ≠ 0) && decide (o.onlyReduce ≠ 0) }

theorem wide {b : UInt8} : b.toUInt64 = 0 ↔ b = 0 := by
  revert b
  decide

theorem low_status (s : UInt8) : s.toUInt64 ≤ 1 ↔ s = STATUS_ACTIVE ∨ s = STATUS_WINDDOWN := by
  revert s
  decide

theorem means {a b : Pubkey} (two : a ≠ b) : Means Good offer a b (fill a b) where
  market _ _ _ := rfl
  sides o q k := by
    by_cases buys : o.buys = 0
    · exact .inr ⟨ite_eq_right fun h => h buys, ite_eq_right fun h => h buys⟩
    · exact .inl ⟨ite_eq_left buys, ite_eq_left buys⟩
  offer sl o q k w x y := by
    have side : (o.buys.toUInt64 != 0) = decide ((if o.buys ≠ 0 then a else b) = a) := by
      by_cases buys : o.buys = 0
      · rw [ite_eq_right fun h => h buys, wide.mpr buys, decide_eq_false two.symm]
        rfl
      · rw [ite_eq_left buys, decide_eq_true rfl, bne_iff_ne]
        exact fun h => buys (wide.mp h)
    unfold offer TradeWithMatcherFill.offerOf fill
    dsimp only
    rw [UInt64.ofNat_toNat, UInt64.ofNat_toNat, side]
  good sl o q k d x y v good := by
    obtain ⟨⟨mark, status⟩, ⟨had, worth, accepted⟩, -⟩ := good
    have book := TradeViews.book_eval d
    have status : (Rec.Market.readBytes d).status = STATUS_ACTIVE ∨
        (Rec.Market.readBytes d).status = STATUS_WINDDOWN := by
      refine (low_status _).mp ?_
      have byte := TradeViews.byte4_of d 0
      exact byte ▸ status
    have reduces : o.onlyReduce ≠ 0 → q.size.toNat ≤ had.toNat := fun some =>
      UInt64.le_iff_toNat_le.mp (accepted.reduces.resolve_left fun h => some (wide.mp h))
    refine ⟨⟨q.size.toNat_lt, UInt64.le_iff_toNat_le.mp accepted.real.2⟩, ⟨mark, status⟩, fun only => ?_,
      fun only => ?_⟩
    · obtain ⟨buys, some⟩ := Bool.and_eq_true_iff.mp only
      have buys := of_decide_eq_true buys
      have isA : (fill a b o q k).buyer = a := ite_eq_left buys
      have wideBuys : o.buys.toUInt64 ≠ 0 := fun h => buys (wide.mp h)
      simp only [TradeFill.pick_eq, wideBuys, ite_false] at worth
      rw [ite_eq_left isA, ← book]
      exact ⟨had, worth, reduces (of_decide_eq_true some)⟩
    · obtain ⟨sells, some⟩ := Bool.and_eq_true_iff.mp only
      have sells : o.buys = 0 := by simpa using sells
      have notA : ¬ (fill a b o q k).buyer = a := by
        rw [show (fill a b o q k).buyer = b from ite_eq_right fun h => h sells]
        exact two.symm
      simp only [TradeFill.pick_eq, wide.mpr sells, ite_true] at worth
      rw [ite_eq_right notA, ← book]
      exact ⟨had, worth, reduces (of_decide_eq_true some)⟩

theorem trades : Trades call 0 1 3 true Good offer :=
  ⟨TradeWithMatcherAfter.isTrade, TradeWithMatcherAfter.isLook, TradeWithMatcherAfter.runs,
    TradeWithMatcherRun.markets, TradeWithMatcherAfter.atEnd, ⟨rfl, rfl⟩⟩

theorem quote_of (y : Query.Inputs (Fin 7)) (j : Nat) : answerAt call y j =
    ⟨byteArrayReadU64 (y.acct 5).data (MatcherAnswerAt.price j),
      byteArrayReadU64 (y.acct 5).data (MatcherAnswerAt.qty j)⟩ := by
  have at_ : 16 + j * 16 = 16 + 16 * j := by rw [Nat.mul_comm]
  change Quote.mk (byteArrayReadU64 ((y.acct 5).data.extract (16 + j * 16) (16 + j * 16 + 16)) 0)
    (byteArrayReadU64 ((y.acct 5).data.extract (16 + j * 16) (16 + j * 16 + 16)) 8) = _
  rw [PortfolioLegs.extract_u64 (by omega), PortfolioLegs.extract_u64 (by omega), at_, Nat.add_zero,
    show 16 + 16 * j + 8 = MatcherAnswerAt.qty j by
      change _ = 24 + 16 * j
      omega]

theorem fills_are (t : Call) (count : 7 ≤ t.metas.length) (y : Query.Inputs (Fin 7)) :
    TradeOp23.fillsAt t.taker.key t.maker.key t.orders (y.acct 5).data =
      fillsOf call (fill t.taker.key t.maker.key) (seen t count) y := by
  unfold TradeOp23.fillsAt fillsOf
  rw [orders_are t count, List.zipIdx_map, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  rw [quote_of]
  simp only [Function.comp, Prod.map, lineOf, fill, id, decide_eq_true_eq]

/-! ### All of it -/

theorem ended (t : Call) (ok : t.ok) : Ended t.c t.committed t.after where
  found k a found alive := by
    rw [t.after_eq ok]
    simp only [removeEmptied, found]
    exact ite_eq_right fun no => alive no.1
  same _ stays := t.after_acct ok stays
  slot := by
    rw [t.after_eq ok]
    rfl

/-- The matcher's account is the only one passed to it writable. -/
theorem quiet {t : Call} {count : 7 ≤ t.metas.length} {cpi : VerifyCpiHandler} {program : Pubkey} {data : List UInt8}
    {c₂ : Chain} (after : AfterCall cpi program data (call.callAccounts (seen t count)) t.c c₂) :
    ∀ k, k ∉ [t.ctx.key] → c₂.acctOrEmpty k = t.c.acctOrEmpty k := by
  obtain ⟨_, _, _, -, -, others, -⟩ := after
  intro k no
  refine others k fun signer mem => no ?_
  change (k, true, signer) ∈ [(t.ctx.key, true, false), (t.maker.key, false, false),
    (t.instructions.key, false, false)] at mem
  rw [List.mem_singleton]
  simp only [List.mem_cons, Prod.mk.injEq, true_and, false_and, and_false, List.not_mem_nil, or_false,
    Bool.true_eq_false] at mem
  exact mem.1

/-- What the program asked of quote `j` in the matcher's account, for the order `o`. -/
def QuoteOk (answer : ByteArray) (o : OrderLine) (j : Nat) : Prop :=
  let price := byteArrayReadU64 answer (MatcherAnswerAt.price j)
  let qty := byteArrayReadU64 answer (MatcherAnswerAt.qty j)
  0 < price ∧ price ≤ MAX_PRICE ∧ 0 < qty ∧ qty ≤ o.qty ∧ if o.flag2 then price ≤ o.price else o.price ≤ price

/-- **An accepted call is `Done`**, and after the transaction the matcher's account holds an answer to this call, as
the program read it. `c₂` is the chain that the matcher left: the program writes nothing to the matcher's account. -/
theorem done_call (t : Call) (ok : t.ok) (sane : Sane t.c t.pid t.dex.key) :
    ∃ count : 7 ≤ t.metas.length, ∃ b c₂, call.before (seen t count) t.c.slot = .ok b ∧
    AfterCall t.start.cpiHandler ((seen t count).key 4) (call.callData b t.c.slot).data.toList
      (call.callAccounts (seen t count)) t.c c₂ ∧
    t.ctx.new.data = (c₂.acctOrEmpty t.ctx.key).data ∧
    TradeDone.Done t.deal [t.ctx.key] ∧ MatcherAnswerAt.size ≤ t.ctx.new.data.size ∧
      byteArrayReadU64 t.ctx.new.data 0 = MAGIC_MRET.toUInt64 ∧
      byteArrayReadU64 t.ctx.new.data MatcherAnswerAt.number = TradeOp23.number t.c t.ctx.key ∧
      ∀ p ∈ t.orders.zipIdx, QuoteOk t.ctx.new.data p.1 p.2 := by
  obtain ⟨count, b, c₂, out, before, other, -, after, size, sat, answer, written, replied⟩ := ran t ok
  have s := seen_of t sane count before
  have r := s.read
  obtain ⟨live, mret, number⟩ := TradeWithMatcherRead.answer_ok answer
  have owner : (t.c.acctOrEmpty t.ctx.key).owner = (seen t count).key 4 := r.matcher.2.2.1
  let y := trailingInputs c₂ t.metas t.sg t.ix t.pid (prefixIndex 7 count) 7
  have ctx : y.acct 5 = c₂.acctOrEmpty t.ctx.key := rfl
  let d : Deal := { t.deal with fills := fillsOf call (fill t.taker.key t.maker.key) (seen t count) y }
  have marker : byteArrayReadU32 (c₂.acctOrEmpty t.ctx.key).data 0 = MAGIC_MRET := by
    rw [byteArrayReadU32_eq_u64_toUInt32, ← ctx, mret]
    rfl
  have acc : Accepted call 0 1 3 d [t.ctx.key] (seen t count) y c₂ :=
    { chain := s.from_
      pid := rfl
      keys := ⟨rfl, rfl, rfl⟩
      two := r.apart
      records := s.records
      ran := ⟨b, out, before, r.capital.1, r.capital.2, written, t.committed, replied, ended t ok⟩
      quiet := quiet after
      matcher := fun k mem => by
        rw [List.mem_singleton.mp mem]
        refine ⟨?_, ?_, ?_, marker, live, size _ owner⟩
        · exact owner ▸ other
        · exact owner ▸ r.notToken.1
        · exact owner ▸ r.notToken.2 }
  obtain ⟨done_, answers, quotes⟩ := TradeAccepted.done sane trades (means r.apart) acc rfl fun _ => rfl
  have new : t.ctx.new.data = (y.acct 5).data := congrArg ChainAcct.data (answers _ List.mem_cons_self)
  have deal : t.deal = d := by
    have fills : t.fills = fillsOf call (fill t.taker.key t.maker.key) (seen t count) y := by
      rw [← fills_are t count y, ← new]
      rfl
    change Deal.mk t.c t.after t.pid t.dex.key t.taker.key t.maker.key t.fills = _
    rw [fills]
    rfl
  refine ⟨count, b, c₂, before, after, new, deal ▸ done_, ?_, by rw [new]; exact mret, ?_, fun p hp => ?_⟩
  · rw [new]
    exact (sat _ List.mem_cons_self).minSize_le
  · rw [new, number, r.number]
    rfl
  · rw [orders_are t count, List.zipIdx_map] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, _, _, good⟩ := quotes q hq
    obtain ⟨-, ⟨_, -, accepted⟩, -⟩ := good
    rw [quote_of, ← new] at accepted
    refine ⟨accepted.real.1, accepted.real.2, accepted.some.1, accepted.some.2, ?_⟩
    have within := accepted.within
    by_cases buys : (call.legOf (seen t count) q.1.2).buys = 0
    · rw [ite_eq_right fun h => h (wide.mpr buys)] at within
      exact (ite_eq_right (by simp [lineOf, buys])).mpr within
    · rw [ite_eq_left fun h => buys (wide.mp h)] at within
      exact (ite_eq_left (by simp [lineOf, buys])).mpr within

/-- `done_call` without the chain in between. -/
theorem done (t : Call) (ok : t.ok) (sane : Sane t.c t.pid t.dex.key) :
    TradeDone.Done t.deal [t.ctx.key] ∧ MatcherAnswerAt.size ≤ t.ctx.new.data.size ∧
      byteArrayReadU64 t.ctx.new.data 0 = MAGIC_MRET.toUInt64 ∧
      byteArrayReadU64 t.ctx.new.data MatcherAnswerAt.number = TradeOp23.number t.c t.ctx.key ∧
      ∀ p ∈ t.orders.zipIdx, QuoteOk t.ctx.new.data p.1 p.2 := by
  obtain ⟨_, _, _, -, -, -, rest⟩ := done_call t ok sane
  exact rest

end Percolator.Core.Proofs.TradeWithMatcherDone

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherDone."
