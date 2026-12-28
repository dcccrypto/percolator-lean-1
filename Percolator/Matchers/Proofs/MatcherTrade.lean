import Percolator.Matchers.Audit.MatcherTrade
import Percolator.Matchers.Proofs.CalleeRan
import Percolator.Core.Proofs.TradeWithMatcherCallWorks

/-!
# A matcher whose answer fits gives Core's `MatcherAnswers`

`goesThrough`: what is common to the trades with our matchers. A matcher supplies two things: its instruction on
Core's request would succeed (`Runs`), and whatever run of it Solana made left `quotes` in its account.
-/
set_option autoImplicit false

namespace Percolator.Matchers.Proofs
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText Percolator.Core.Audit.TradeOp23
open Percolator.Matchers.Audit.MatcherTrade

/-- The account `left` by the matcher holds `quotes` as a good answer to the request of `t`. -/
structure Holds (t : TradeOp23.Call) (quotes : List Offer) (left : ChainAcct) : Prop where
  funded : left.lamports ≠ 0
  size : left.data.size = (t.c.acctOrEmpty t.ctx.key).data.size
  answered : Answered t.c t.maker.key t.ctx.key t.orders left.data
  offered : ∀ j q, quotes[j]? = some q →
    byteArrayReadU64 left.data (MatcherAnswerAt.price j) = q.price ∧
    byteArrayReadU64 left.data (MatcherAnswerAt.qty j) = q.qty

private theorem at_order {t : TradeOp23.Call} {quotes : List Offer} (length : quotes.length = t.orders.length)
    {o : OrderLine} {j : Nat} (member : (o, j) ∈ t.orders.zipIdx) :
    ∃ q, quotes[j]? = some q ∧ (o, q) ∈ t.orders.zip quotes := by
  have at_ : t.orders[j]? = some o := List.mem_zipIdx_iff_getElem?.mp member
  obtain ⟨small, -⟩ := List.getElem?_eq_some_iff.mp at_
  have there : j < quotes.length := length ▸ small
  refine ⟨quotes[j], List.getElem?_eq_getElem there, List.mem_of_getElem? (i := j) ?_⟩
  rw [List.getElem?_zip_eq_some]
  exact ⟨at_, List.getElem?_eq_getElem there⟩

/-- What Core reads from the answer are the fills of the offers that it holds. -/
theorem fills_are (t : TradeOp23.Call) (quotes : List Offer) (answer : ByteArray)
    (length : quotes.length = t.orders.length)
    (offered : ∀ j q, quotes[j]? = some q → byteArrayReadU64 answer (MatcherAnswerAt.price j) = q.price ∧
      byteArrayReadU64 answer (MatcherAnswerAt.qty j) = q.qty) :
    fillsAt t.taker.key t.maker.key t.orders answer = fillsOf t quotes := by
  unfold fillsAt fillsOf
  refine List.ext_getElem (by simp only [List.length_map, List.length_zipIdx, List.length_zip]; omega)
    fun j first second => ?_
  have small : j < t.orders.length := by simpa only [List.length_map, List.length_zipIdx] using first
  have there : j < quotes.length := length ▸ small
  obtain ⟨price, qty⟩ := offered j quotes[j] (List.getElem?_eq_getElem there)
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add, price, qty]

/-- **The trade goes through** if the matcher's instruction would succeed and every run of it leaves `quotes`. -/
theorem goesThrough {entry : Ptr → SolanaM Unit} {t : TradeOp23.Call} {vault : Pubkey}
    (wired : Wired entry t vault) (answers : MatcherAnswersIfRuns entry t) (allowed : t.Allowed)
    (quotes : List Offer) (length : quotes.length = t.orders.length) (limits : LimitsAllow t quotes)
    (can : CanTrade t.c t.taker.key t.maker.key (fillsOf t quotes))
    (small : (t.c.acctOrEmpty t.ctx.key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (runs : Runs t.pid t.matcher.key entry (request t.c t.maker.key t.ctx.key t.orders).bytes
      (given t.ctx.key t.maker.key t.instructions.key) t.c)
    (run : ∀ c₀ after : Chain,
      SameContents (given t.ctx.key t.maker.key t.instructions.key) c₀ t.c → c₀.sysvars = t.c.sysvars →
      CalleeRan t.matcher.key entry (request t.c t.maker.key t.ctx.key t.orders).bytes
        (given t.ctx.key t.maker.key t.instructions.key) c₀ after →
      Holds t quotes (after.acctOrEmpty t.ctx.key)) : t.ok := by
  have accounts := allowed.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, owner, -, -, other, -⟩ := accounts
  refine Percolator.Core.Proofs.TradeWithMatcherCallWorks.answeredTradesWork t vault allowed wired.sane wired.covers
    wired.setup ⟨wired.data, ?_, fun c₂ called => ?_⟩
  · exact answers other runs
  obtain ⟨c₀, after, contents, clock, ran, held⟩ := deployed_ran wired.deployed called
  have holds := run c₀ after contents clock ran
  have listed : (t.ctx.key, true, false) ∈ given t.ctx.key t.maker.key t.instructions.key := List.mem_cons_self
  have same := held _ false listed owner holds.size small
  have data : (c₂.acctOrEmpty t.ctx.key).data = (after.acctOrEmpty t.ctx.key).data := by
    have list := congrArg (·.data) same
    simp only [CpiAccountSnapshot.of] at list
    exact ByteArray.ext (Array.toList_inj.mp list)
  have lamports : (c₂.acctOrEmpty t.ctx.key).lamports = (after.acctOrEmpty t.ctx.key).lamports := by
    simpa only [CpiAccountSnapshot.of] using congrArg (·.lamports) same
  dsimp only
  rw [data, lamports]
  refine ⟨holds.funded, holds.answered, fun o member => ?_, ?_⟩
  · obtain ⟨q, at_, pair⟩ := at_order length (o := o.1) (j := o.2) member
    dsimp only
    rw [(holds.offered o.2 q at_).1]
    exact limits _ pair
  · rw [fills_are t quotes _ length holds.offered]
    exact can

end Percolator.Matchers.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers.Proofs."
