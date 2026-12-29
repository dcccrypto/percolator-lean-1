import LeanSVM.Verify.CalleeWrites
import Percolator.Core.Proofs.TradeWithMatcherPage
import Percolator.Core.Proofs.TradeReduces

/-!
# A good answer passes the checks of Op 23

The other direction of `TradeWithMatcherPage.good_answer` and `TradeWithMatcherDone.means`: from what a matcher promises
(`MatcherAnswers`) to what the program checks of its account and of each quote.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherAnswers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (given request number)
open Percolator.Core.Impl.TradeWithMatcher (call Order Quote)
open Percolator.Core.Proofs.TradeDone (Header read bookOf)
open Percolator.Core.Proofs.TradeEffects (heldOf)
open Percolator.Core.Proofs.TradeWithMatcherDone (QuoteOk fill wide low_status)

/-! ### The account -/

/-- The chain without the account `k`. -/
def without (c : Chain) (k : Pubkey) : Chain :=
  { c with
    accts := fun j => if j = k then none else c.accts j
    keysConsistent := fun j a found => by
      split at found
      · cases found
      · exact c.keysConsistent j a found }

theorem without_self (c : Chain) (k : Pubkey) : ((without c k).acctOrEmpty k).lamports = 0 := by
  have gone : (without c k).accts k = none := ite_eq_left rfl
  unfold Chain.acctOrEmpty
  rw [gone]

theorem without_other (c : Chain) {k j : Pubkey} (ne : j ≠ k) : (without c k).acctOrEmpty j = c.acctOrEmpty j := by
  have same : (without c k).accts j = c.accts j := ite_eq_right ne
  unfold Chain.acctOrEmpty
  rw [same]

/-- The matcher's account has a possible size after the call. If the matcher keeps its length, the call shows that. If
not, nothing is known of the account, also not that it has lamports: then this matcher does not answer well. -/
theorem size_fits {cpi : VerifyCpiHandler} {program ctx maker instructions : Pubkey} {data : List UInt8} {c c₂ : Chain}
    (owner : (c.acctOrEmpty ctx).owner = program)
    (live : ∀ c₂, AfterCall cpi program data (given ctx maker instructions) c c₂ → (c₂.acctOrEmpty ctx).lamports ≠ 0)
    (left : AfterCall cpi program data (given ctx maker instructions) c c₂) :
    (c₂.acctOrEmpty ctx).data.size < 2 ^ 64 := by
  obtain ⟨mem, inv, mem', shown, ran, others, answered⟩ := left
  by_cases kept : ∃ info, inv.infos[0]? = some info ∧ memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen
  · obtain ⟨info, first, length⟩ := kept
    have is := congrArg (fun s => s.data.length) (answered 0 (ctx, true, false) info rfl first rfl owner length)
    change (c₂.acctOrEmpty ctx).data.data.toList.length =
      (memReadBytes mem' info.dataPtr info.dataLen.toNat).length at is
    rw [Overwrite.length_bytes, Array.length_toList] at is
    change (c₂.acctOrEmpty ctx).data.data.size < _
    rw [is]
    exact info.dataLen.toNat_lt
  · refine absurd (without_self c₂ ctx) (live _ ⟨mem, inv, mem', shown, ran, fun key no => ?_, ?_⟩)
    · have ne : key ≠ ctx := fun e => no false (e ▸ List.mem_cons_self)
      rw [without_other c₂ ne]
      exact others key no
    · intro i a info at_ found writable _ length
      match i, at_ with
      | 0, _ => exact absurd ⟨info, found, length⟩ kept
      | 1, at_ =>
        cases at_
        cases writable
      | 2, at_ =>
        cases at_
        cases writable
      | i + 3, at_ => cases at_

/-- The marker and status 0 are the first word. -/
theorem first_word {d : ByteArray} (mark : byteArrayReadU32 d 0 = MAGIC_MRET)
    (status : byteArrayReadU32 d MatcherAnswerAt.status = 0) : byteArrayReadU64 d 0 = MAGIC_MRET.toUInt64 := by
  change (byteArrayReadU32 d 0).toUInt64 ||| (byteArrayReadU32 d (0 + 4)).toUInt64 <<< 32 = _
  rw [mark, show byteArrayReadU32 d (0 + 4) = 0 from status]
  rfl

/-- **The program accepts the account**, after the call. -/
theorem answer_works {y : Query.Inputs (Fin 7)} {a : Impl.TradeRecords.Read} {rows : Nat}
    {row : Nat → MatcherRow} (live : (y.acct 5).lamports ≠ 0) (written : y.writable 5 = true)
    (small : (y.acct 5).data.size < 2 ^ 64)
    (good : MatcherRequest.GoodAnswer (y.acct 5).data (a.seq + 1) rows row) :
    (∀ p ∈ call.asks.answerSpecs, p.2.Sat y p.1) ∧ (call.asks.answer a).eval y = .ok () := by
  obtain ⟨size, mark, status, number_, -⟩ := good
  constructor
  · intro p mem
    change p ∈ [((5 : Fin 7), ({ writable := true, minSize := UInt64.ofNat MatcherAnswerAt.size } :
      AccountSpec (Fin 7)))] at mem
    rw [List.mem_singleton.mp mem]
    refine ⟨fun _ => written, nofun, trivial, fun _ => ?_, nofun, nofun, nofun, nofun⟩
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' small]
    exact size
  · change (Impl.TradeWithMatcher.asks.answer a).eval y = .ok ()
    unfold Impl.TradeWithMatcher.asks
    dsimp only
    refine query_bind.mpr ⟨(), (Query.requireLamports_eval_ok_iff ..).mpr live, ?_⟩
    refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), ?_, query_bind.mpr ⟨_, rfl, ?_⟩⟩⟩
    · exact ite_eq_left (beq_iff_eq.mpr (first_word mark status))
    · exact ite_eq_left (beq_iff_eq.mpr number_)

/-! ### The quotes -/

/-- Each quote is what the program asks of it. -/
theorem quotes_ok {c : Chain} {maker ctx : Pubkey} {os : List OrderLine} {answer : ByteArray}
    (good : TradeOp23.Answered c maker ctx os answer) (limits : TradeOp23.WithinLimits os answer) :
    ∀ p ∈ os.zipIdx, QuoteOk answer p.1 p.2 := by
  intro ⟨o, j⟩ mem
  obtain ⟨lt, is⟩ := List.mem_zipIdx' mem
  obtain ⟨p0, pMax, q0, qMax⟩ := good.2.2.2.2 j lt
  have here : j < (request c maker ctx os).asks.length := by
    change j < (os.map _).length
    rwa [List.length_map]
  have row_ : MatcherRequest.row ⟨(request c maker ctx os).bytes.toArray⟩ j =
      (TradeOp23.row c maker os[j]).asRow := by
    rw [MatcherRequest.row_bytes _ j here]
    exact congrArg MatcherAsk.asRow (List.getElem_map ..)
  rw [row_, ← is] at qMax
  exact ⟨p0, pMax, q0, qMax, limits _ mem⟩

/-- **A quote that is allowed is a good fill**, if the calculation accepts it. -/
theorem good_fill {c : Chain} {pid dex p q k : Pubkey} (sane : Sane c pid dex)
    (records : PortfolioOf c pid dex p ∧ PortfolioOf c pid dex q) (two : p ≠ q) (isM : MarketOf c pid dex k)
    {o : Order} {a : Quote} {d : ByteArray} {slot : UInt64} (market : Rec.Market.readBytes d = marketAt c k)
    (header : Header c (fill p q o a k)) (some : 0 < a.size ∧ a.size ≤ o.qty) (real : 0 < a.price ∧ a.price ≤ MAX_PRICE)
    (within : if o.buys ≠ 0 then a.price ≤ o.limit else o.limit ≤ a.price) {v : Impl.TradeRecords.Filled}
    (run : (TradeWithMatcherAfter.offer slot o a (Impl.TradeRecords.market.eval d) (read c p k) (read c q k)).run.eval =
      .ok (TradeSums.resultOf v)) :
    TradeWithMatcherAfter.Good slot o a (Impl.TradeRecords.market.eval d) (read c p k) (read c q k) v := by
  have sound := TradeDone.sound_of sane records.1 records.2 two isM
  have mine := TradeDone.position_before (k := k) sane records.1
  unfold TradeEffects.position at mine
  have book : Impl.TradeRecords.bookOf (Impl.TradeRecords.market.eval d) = bookOf (marketAt c k) := by
    rw [TradeViews.book_eval, market]
  have one := sound.oneSide.1
  have inL := sound.within.1
  have inS := sound.within.2
  have m : (fill p q o a k).m c = Rec.Market.readBytes d := market.symm
  have price := header.market.1
  have status := header.market.2
  have onlyB := header.reduces.1
  have onlyS := header.reduces.2
  rw [m] at price status
  refine ⟨⟨(UInt64.pos_iff_ne_zero.mp price :), ?_⟩, ?_, run⟩
  · have byte := TradeViews.byte4_of d 0
    exact byte ▸ (low_status _).mpr status
  -- what the taker has on the other side
  suffices h : ∃ had, (Impl.TradeFill.worth (if o.buys.toUInt64 = 0 then (bookOf (marketAt c k)).long else
      (bookOf (marketAt c k)).short) (if o.buys.toUInt64 = 0 then (read c p k).long else (read c p k).short)).eval =
        .ok had ∧ (o.onlyReduce.toUInt64 = 0 ∨ a.size ≤ had) by
    obtain ⟨had, worth, reduces⟩ := h
    refine ⟨had, ?_, some, real, ?_, reduces⟩
    · rw [← book] at worth
      by_cases buys : o.buys.toUInt64 = 0
      · simp only [TradeFill.pick_eq, buys, ite_true] at worth ⊢
        exact worth
      · simp only [TradeFill.pick_eq, buys, ite_false] at worth ⊢
        exact worth
    · by_cases buys : o.buys = 0
      · rw [ite_eq_right fun h => h buys] at within
        rw [ite_eq_right fun h => h (wide.mpr buys)]
        exact within
      · rw [ite_eq_left buys] at within
        rw [ite_eq_left fun h => buys (wide.mp h)]
        exact within
  by_cases buys : o.buys = 0
  · rw [ite_eq_left (wide.mpr buys), ite_eq_left (wide.mpr buys)]
    obtain ⟨had, ok⟩ := TradeReduces.worth_works (s := (bookOf (marketAt c k)).long) (units := (read c p k).long)
      (by omega)
    refine ⟨had, ok, ?_⟩
    by_cases only : o.onlyReduce = 0
    · exact .inl (wide.mpr only)
    right
    have le := onlyS (by simp [fill, buys, only])
    have seller : (fill p q o a k).seller = p := ite_eq_right fun h => h buys
    rw [seller] at le
    change (a.size.toNat : Int) ≤ position c p k at le
    have is : had.toNat = heldOf (bookOf (marketAt c k)).long (read c p k).long := TradeFill.worth_ok ok
    rw [mine] at le
    rw [UInt64.le_iff_toNat_le]
    omega
  · have some_ : ¬ o.buys.toUInt64 = 0 := fun h => buys (wide.mp h)
    rw [ite_eq_right some_, ite_eq_right some_]
    obtain ⟨had, ok⟩ := TradeReduces.worth_works (s := (bookOf (marketAt c k)).short) (units := (read c p k).short)
      (by omega)
    refine ⟨had, ok, ?_⟩
    by_cases only : o.onlyReduce = 0
    · exact .inl (wide.mpr only)
    right
    have le := onlyB (by simp [fill, buys, only])
    have buyer : (fill p q o a k).buyer = p := ite_eq_left buys
    rw [buyer] at le
    change position c p k ≤ -(a.size.toNat : Int) at le
    have is : had.toNat = heldOf (bookOf (marketAt c k)).short (read c p k).short := TradeFill.worth_ok ok
    rw [mine] at le
    rw [UInt64.le_iff_toNat_le]
    omega

end Percolator.Core.Proofs.TradeWithMatcherAnswers

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherAnswers."
