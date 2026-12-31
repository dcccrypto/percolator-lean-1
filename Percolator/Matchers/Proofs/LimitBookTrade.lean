import LeanSVM.Verify.StepHandlerAnswers
import Percolator.Matchers.Audit.LimitBookTrade
import Percolator.Matchers.Proofs.Declared
import Percolator.Matchers.Proofs.LimitForCore
import Percolator.Matchers.Proofs.MatcherTrade

/-!
# A trade with our limit book goes through
-/
set_option autoImplicit false

namespace Percolator.LimitBook.Audit.Trade
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.LimitBook
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 Percolator.Matchers.Audit.MatcherTrade

/-- The book's orders are safe for its arithmetic on every chain that the program can be on. -/
theorem safe_of_reached {dep : Deployment} {c : Chain} (reached : Reached LimitBook.entry dep c) (k : Pubkey)
    (book : IsBook (c.acctOrEmpty k) dep.progId) :
    Percolator.LimitBook.Proofs.SafeOrders (view (c.acctOrEmpty k).data).order := by
  obtain ⟨live, owned, -, -⟩ := book
  cases get : c.accts k with
  | none => exact absurd (by simp [Chain.acctOrEmpty, get]) live
  | some a =>
    have is : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
    rw [is] at owned ⊢
    exact Percolator.LimitBook.Proofs.kept_reached Percolator.LimitBook.Proofs.safe_zeros
      Percolator.LimitBook.Proofs.safe_call dep c reached _ a get owned

/-- The promise names one answer to the rows. -/
theorem answers_one (slot time : UInt64) : ∀ (rows : List MatcherRow) (s : Orders) (p q : List LimitBook.Quote)
    (s₁ s₂ : Orders), Answers slot time s rows p s₁ → Answers slot time s rows q s₂ → p = q
  | [], _, [], [], _, _, _, _ => rfl
  | a :: rows, s, x :: p, y :: q, s₁, s₂, ⟨m, one, more⟩, ⟨n, two, more'⟩ => by
    obtain ⟨rfl, rfl⟩ := Percolator.LimitBook.Proofs.answer_one slot time s a x y m n one two
    rw [answers_one slot time rows m p q s₁ s₂ more more']
  | [], _, _ :: _, _, _, _, no, _ => no.elim
  | [], _, [], _ :: _, _, _, _, no => no.elim
  | _ :: _, _, [], _, _, _, no, _ => no.elim
  | _ :: _, _, _ :: _, [], _, _, _, no => no.elim

/-- One run of the book, as the history of the book's page says it. -/
theorem quote_attempt {program ctx maker instructions : Pubkey} {r : MatcherRequest} {c₀ after : Chain}
    (ran : CalleeRan program LimitBook.entry r.bytes (given ctx maker instructions) c₀ after) :
    ∃ d : Quoting, d.ok ∧ d.c = c₀ ∧ d.pid = program ∧ d.ix = ⟨r.bytes.toArray⟩ ∧ d.book.key = ctx ∧
      d.committed = after := by
  obtain ⟨inner, linked, returns, signers, ix, post, policy, unlinked, sent, -, bounds, run, accepted, done⟩ := ran
  have bytes : ix = ⟨r.bytes.toArray⟩ := ByteArray.ext (Array.toList_inj.mp sent)
  have opcode : 0 < ix.size ∧ byteArrayRead ix 0 = 2 := by
    subst bytes
    exact ⟨Nat.succ_pos _, rfl⟩
  let d : Quoting := ⟨c₀, program, signers, ix, metasOf (given ctx maker instructions), inner, linked, returns,
    Nat.le_refl _, bounds, opcode, policy, unlinked⟩
  have ran : LimitBook.entry ACC_MEM_LO d.start = .ok () post := run
  refine ⟨d, ⟨post, ran, accepted⟩, rfl, rfl, bytes, rfl, ?_⟩
  unfold Attempt.committed
  rw [d.result_of_run ran accepted]
  exact done.symm

/-- With three accounts and opcode 2, the program is the handler of the quote. -/
theorem routed (d : Quoting) (three : d.metas.length = 3) (unique : ((d.metas.take 3).map TxAccMeta.key).Nodup) :
    LimitBook.entry ACC_MEM_LO d.start =
      Handler.entry (quoteSteps d.c.unixTimestamp) getClockSlot PErr.aliasedAccounts ACC_MEM_LO d.start := by
  have route : LimitBook.entry ACC_MEM_LO d.start = CheckedDispatch.exactly 3
      (Handler.entryTimed (fun now => quoteSteps now.unixTime now.slot) Handler.getClockNow PErr.aliasedAccounts)
      Err.invalidArgument ACC_MEM_LO d.start :=
    (congrFun (congrFun Percolator.LimitBook.Proofs.table ACC_MEM_LO) d.start).trans
      (Handler.dispatchRows_run d.fits d.opcode.1 (by rw [d.opcode.2]; exact Percolator.LimitBook.Proofs.quote_row)
        Percolator.LimitBook.Proofs.unique)
  rw [route, CheckedDispatch.exactly_run (st := d.start) d.fits rfl (by decide), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact Handler.entryTimed_start (fun now => quoteSteps now.unixTime now.slot) PErr.aliasedAccounts d.cpi d.linked
    d.returns d.fits d.enough unique

/-! ### The request and the quote of this trade -/

section
variable {dep : Deployment} {t : TradeOp23.Call} {vault : Pubkey}

/-- The accounts of the matcher's call are three different ones, small enough, and its data is short. -/
theorem callee_setup (allowed : t.Allowed) (setup : LocalTxSetup t.c t.metas t.sg t.ix t.pid)
    (rows : t.orders.length ≤ 8) :
    LocalTxSetup t.c (metasOf (given t.ctx.key t.maker.key t.instructions.key)) []
      ⟨(request t.c t.maker.key t.ctx.key t.orders).bytes.toArray⟩ t.matcher.key := by
  have accounts := allowed.1
  obtain ⟨-, -, -, -, -, -, -, -, -, port, -, -, -, -, -, owner, -, -, other, -⟩ := accounts
  have bound : 7 ≤ t.metas.length := t.enough
  have apart : ∀ (i j : Nat) (hi : i < t.metas.length) (hj : j < t.metas.length), i < j →
      (t.metas[i]).key ≠ (t.metas[j]).key := by
    intro i j hi hj less
    have := List.pairwise_iff_getElem.mp setup.keys i j (by rwa [List.length_map]) (by rwa [List.length_map]) less
    simpa only [List.getElem_map] using this
  have ctx_maker : t.ctx.key ≠ t.maker.key := by
    intro same
    have foreign : (t.c.acctOrEmpty t.ctx.key).owner = t.matcher.key := owner
    have ours : (t.c.acctOrEmpty t.maker.key).owner = t.pid := port.1
    exact other (foreign.symm.trans (same ▸ ours))
  have ctx_instructions : t.ctx.key ≠ t.instructions.key := apart 5 6 (by omega) (by omega) (by omega)
  have maker_instructions : t.maker.key ≠ t.instructions.key := apart 3 6 (by omega) (by omega) (by omega)
  refine ⟨fun m member => ?_, by change 3 ≤ MAX_TX_ACCOUNTS; decide, ?_, ?_⟩
  · have listed : ∀ (i : Nat) (h : i < t.metas.length),
        (t.c.acctOrEmpty (t.metas[i]).key).data.size ≤ MAX_PERMITTED_DATA_LENGTH :=
      fun i h => setup.sizes _ (List.getElem_mem h)
    simp only [metasOf, given, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact listed 5 (by omega)
    · exact listed 3 (by omega)
    · exact listed 6 (by omega)
  · rw [MatcherRequest.size_bytes]
    have : (request t.c t.maker.key t.ctx.key t.orders).asks.length = t.orders.length := List.length_map ..
    rw [this]
    unfold PACKET_DATA_SIZE
    omega
  · simp only [metasOf, given, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨ctx_maker, ctx_instructions⟩, maker_instructions⟩

/-- Every band that Core writes is at most 100%. -/
theorem bands (allowed : t.Allowed) (sane : Sane t.c t.pid t.dex.key) :
    ∀ a ∈ t.orders.map (fun o => (TradeOp23.row t.c t.maker.key o).asRow), a.bandBps ≤ BPS_DEN := by
  intro a member
  obtain ⟨o, listed, rfl⟩ := List.mem_map.mp member
  have accounts := allowed.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, passed⟩ := accounts
  have inside : o.market ∈ t.keys := by
    have all : o ∈ TradeText.orders t.keys t.ix := (List.mem_filter.mp listed).1
    obtain ⟨⟨k, i⟩, here, rfl⟩ := List.mem_map.mp all
    exact List.fst_mem_of_mem_zipIdx here
  have market := (passed.2.1 o.market inside).1
  obtain ⟨-, -, limits, -⟩ := sane
  obtain ⟨⟨-, -, -, -, -, -, -, -, ⟨-, mm, -⟩, im, -⟩, -⟩ := limits o.market market
  change (marketAt t.c o.market).imBps - (marketAt t.c o.market).mmBps ≤ BPS_DEN
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ mm]
  have := UInt64.le_iff_toNat_le.mp im
  omega

/-- The quote that Core's request asks of the book. -/
def quoting (t : TradeOp23.Call) (inner : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) (signers : List Pubkey)
    (ix : ByteArray) (bounds : AgaveTxBounds t.c (metasOf (given t.ctx.key t.maker.key t.instructions.key)) signers ix)
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = 2) (policy : CpiPolicyNested t.matcher.key inner)
    (unlinked : PinnedUnlinked linked) : Quoting :=
  ⟨t.c, t.matcher.key, signers, ix, metasOf (given t.ctx.key t.maker.key t.instructions.key), inner, linked, returns,
    Nat.le_refl _, bounds, opcode, policy, unlinked⟩

/-- What the book's page asks of that quote holds. -/
theorem quote_allowed (allowed : t.Allowed) (wired : BookWired dep t vault) (lists : ListsThisCall t)
    (makers : MakersBook dep t) {quotes : List LimitBook.Quote} (answer : OrdersAnswer t quotes)
    (d : Quoting) (chain : d.c = t.c) (program : d.pid = t.matcher.key)
    (metas : d.metas = metasOf (given t.ctx.key t.maker.key t.instructions.key))
    (data : d.ix = ⟨(request t.c t.maker.key t.ctx.key t.orders).bytes.toArray⟩)
    (apart : ((given t.ctx.key t.maker.key t.instructions.key).map (·.1)).Nodup) : d.Allowed := by
  have accounts := allowed.1
  have few : t.orders.length ≤ 8 := allowed.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, port, -, -, -, names, -, -, -, -, -, -, -, sysvar, -⟩ := accounts
  obtain ⟨book, prog, dex, owner⟩ := makers
  have key0 : d.book.key = t.ctx.key := by
    change (d.metas[0]'_).key = _
    simp only [metas, metasOf, given, List.map_cons, List.getElem_cons_zero]
  have key1 : d.portfolio.key = t.maker.key := by
    change (d.metas[1]'_).key = _
    simp only [metas, metasOf, given, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero]
  have key2 : d.sysvar.key = t.instructions.key := by
    change (d.metas[2]'_).key = _
    simp only [metas, metasOf, given, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero]
  have old0 : d.book.old = t.c.acctOrEmpty t.ctx.key := by
    change d.c.acctOrEmpty d.book.key = _
    rw [chain, key0]
  have old1 : d.portfolio.old = t.c.acctOrEmpty t.maker.key := by
    change d.c.acctOrEmpty d.portfolio.key = _
    rw [chain, key1]
  have old2 : d.sysvar.old = t.c.acctOrEmpty t.instructions.key := by
    change d.c.acctOrEmpty d.sysvar.key = _
    rw [chain, key2]
  have asked : (request t.c t.maker.key t.ctx.key t.orders).asks.length = t.orders.length := List.length_map ..
  have count : d.count = t.orders.length := by
    unfold Audit.Quoting.count
    rw [data, (request t.c t.maker.key t.ctx.key t.orders).count_bytes, asked,
      UInt8.toNat_ofNat_of_lt' (show t.orders.length < UInt8.size by change _ < 256; omega)]
  have asRows : d.rows = rows t := by
    unfold Audit.Quoting.rows Audit.Trade.rows
    rw [count, data]
  obtain ⟨nonempty, after, answers⟩ := answer
  have some_ : 1 ≤ t.orders.length := by
    refine Nat.one_le_iff_ne_zero.mpr fun none => nonempty ?_
    have length := Percolator.LimitBook.Proofs.answers_length _ _ _ _ _ _ answers
    rw [Audit.Trade.rows, List.length_map, List.length_range, none] at length
    exact List.eq_nil_of_length_eq_zero length
  have three : d.metas.length = 3 := by rw [metas]; rfl
  have distinct : d.Distinct := by
    unfold Attempt.Distinct
    rw [metas, metasOf, List.map_map]
    exact apart
  have isBook : IsBook d.book.old d.pid := by rw [old0, program, wired.matcher]; exact book
  have portfolio : IsRecord d.portfolio.old (view d.book.old.data).head.percolatorProg
      Rec.Portfolio.accountSize Rec.Portfolio.marker := by
    rw [old0, old1, prog]
    have funded := wired.sane.2.2.2 t.maker.key (.inr (.inr port))
    exact ⟨funded, port.1, port.2.1, port.2.2.1⟩
  refine ⟨three, distinct, count ▸ some_, count ▸ few, ?_, ?_, isBook, ?_, quotes, after, ?_⟩
  · rw [data, MatcherRequest.size_bytes, asked, count]
    omega
  · change metaIsWritable d.metas d.book.key = true
    rw [key0, metas]
    simp [metaIsWritable, metasOf, given]
  · unfold Audit.Quoting.FromPercolator
    refine ⟨portfolio, ?_, ?_, ?_, ?_, ?_⟩
    · rw [old0, old1, dex]
      exact port.2.2.2
    · rw [old0, old1, owner]
      rfl
    · rw [old1, key0]
      exact names
    · rw [key2, sysvar]
      decide
    · rw [old0, old2, key0, key1, prog, dex]
      exact lists
  · rw [chain, old0, asRows]
    exact answers

end

/-! ### The trade -/

theorem tradeGoesThrough : TradeGoesThrough := by
  intro dep t vault quotes allowed wired lists answers makers answer limits can
  have few : t.orders.length ≤ 8 := allowed.2.1
  have setup := callee_setup allowed wired.setup few
  have apart : ((given t.ctx.key t.maker.key t.instructions.key).map (·.1)).Nodup := by
    have keys := setup.keys
    rwa [metasOf, List.map_map] at keys
  have isBook : IsBook (t.c.acctOrEmpty t.ctx.key) dep.progId := makers.1
  have safe := safe_of_reached wired.reached t.ctx.key isBook
  have asked : (request t.c t.maker.key t.ctx.key t.orders).asks.length = t.orders.length := List.length_map ..
  have asRows : rows t = t.orders.map (fun o => (TradeOp23.row t.c t.maker.key o).asRow) := by
    have read := (request t.c t.maker.key t.ctx.key t.orders).rows_bytes
    rw [asked] at read
    exact read.trans List.map_map
  have length : quotes.length = t.orders.length := by
    obtain ⟨-, after, promised⟩ := answer
    have := Percolator.LimitBook.Proofs.answers_length _ _ _ _ _ _ promised
    rwa [rows, List.length_map, List.length_range] at this
  have small : (t.c.acctOrEmpty t.ctx.key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
    rw [isBook.2.2.1]
    decide
  have signs : ∀ key, key ∈ ([] : List Pubkey) ↔ ∃ w, (key, w, true) ∈
      given t.ctx.key t.maker.key t.instructions.key := fun key =>
    ⟨(nomatch ·), fun ⟨w, member⟩ => by
      simp only [given, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, and_false, List.not_mem_nil, or_false]
        at member⟩
  have runs : Runs t.pid t.matcher.key LimitBook.entry (request t.c t.maker.key t.ctx.key t.orders).bytes
      (given t.ctx.key t.maker.key t.instructions.key) t.c := by
    have first : (((metasOf (given t.ctx.key t.maker.key t.instructions.key)).take 3).map TxAccMeta.key).Nodup :=
      setup.keys
    have whole : Runs t.pid t.matcher.key (Handler.entry (quoteSteps t.c.unixTimestamp) getClockSlot
        PErr.aliasedAccounts)
        (request t.c t.maker.key t.ctx.key t.orders).bytes (given t.ctx.key t.maker.key t.instructions.key) t.c :=
      StepHandler.runs_of_loop (fun slot => quoteHandler slot t.c.unixTimestamp)
        (quoteLoop (0 : Fin 3) Batch.slot Batch.time Batch.count)
        (fun _ => Percolator.LimitBook.Proofs.quote_safe _ _) (fun _ => Percolator.LimitBook.Proofs.quote_bounded _ _)
        (quote_refines (0 : Fin 3) Batch.slot Batch.time Batch.count) (Percolator.LimitBook.Proofs.quote_checked _)
        (ix := ⟨(request t.c t.maker.key t.ctx.key t.orders).bytes.toArray⟩) (sg := []) (pid := t.matcher.key) rfl
        t.pid (List.toList_toArray ..) signs apart setup.bounds
        (fun inner linked returns policy unlinked => by
          let d := quoting t inner linked returns [] ⟨(request t.c t.maker.key t.ctx.key t.orders).bytes.toArray⟩
            setup.bounds ⟨Nat.succ_pos _, rfl⟩ policy unlinked
          have ok : d.ok := Percolator.LimitBook.Proofs.quoteWorks dep d wired.reached wired.matcher
            (by
              have : d.rows = rows t := by
                have count : d.count = t.orders.length := by
                  change (byteArrayRead ⟨(request t.c t.maker.key t.ctx.key t.orders).bytes.toArray⟩
                    MatcherHead.count.toNat).toNat = _
                  rw [(request t.c t.maker.key t.ctx.key t.orders).count_bytes, asked,
                    UInt8.toNat_ofNat_of_lt' (show t.orders.length < UInt8.size by change _ < 256; omega)]
                unfold Audit.Quoting.rows Audit.Trade.rows
                rw [count]
                rfl
              rw [this, asRows]
              exact bands allowed wired.sane)
            (quote_allowed allowed wired lists makers answer d rfl rfl rfl rfl apart)
          obtain ⟨post, run, -⟩ := ok
          exact ⟨post, (routed d rfl first).symm.trans run⟩)
    obtain ⟨sg, ix, data, signs_, keys, bounds, ran⟩ := whole
    refine ⟨sg, ix, data, signs_, keys, bounds, fun inner linked returns policy unlinked => ?_⟩
    obtain ⟨post, run, rest⟩ := ran inner linked returns policy unlinked
    refine ⟨post, ?_, rest⟩
    have same : ix = ⟨(request t.c t.maker.key t.ctx.key t.orders).bytes.toArray⟩ :=
      ByteArray.ext (Array.toList_inj.mp (data.trans (List.toList_toArray ..).symm))
    have opcode : 0 < ix.size ∧ byteArrayRead ix 0 = 2 := by
      rw [same]
      exact ⟨Nat.succ_pos _, rfl⟩
    exact (routed (quoting t inner linked returns sg ix bounds opcode policy unlinked) rfl first).trans run
  refine Percolator.Matchers.Proofs.goesThrough wired.toWired answers allowed (offers quotes)
    ((List.length_map ..).trans length) limits can small runs fun c₀ after contents clock ran => ?_
  obtain ⟨e, ok, ec, -, eix, ekey, eafter⟩ := quote_attempt ran
  obtain ⟨-, effect, changed, -⟩ := Percolator.LimitBook.Proofs.quote_both e ok
  obtain ⟨quotes', s', promised, -, -, -, told, -⟩ := effect
  have listed : (t.ctx.key, true, false) ∈ given t.ctx.key t.maker.key t.instructions.key := List.mem_cons_self
  have old : e.book.old.data = (t.c.acctOrEmpty t.ctx.key).data := by
    have list := congrArg (·.data) (contents _ listed)
    simp only [CpiAccountSnapshot.of] at list
    change (e.c.acctOrEmpty e.book.key).data = _
    rw [ec, ekey]
    exact ByteArray.ext (Array.toList_inj.mp list)
  have now : e.c.slot = t.c.slot := by
    rw [ec]
    exact congrArg (·.1) clock
  have time : e.c.unixTimestamp = t.c.unixTimestamp := by
    rw [ec]
    exact congrArg (·.2.1) clock
  have count : e.count = t.orders.length := by
    unfold Audit.Quoting.count
    rw [eix, (request t.c t.maker.key t.ctx.key t.orders).count_bytes, asked,
      UInt8.toNat_ofNat_of_lt' (show t.orders.length < UInt8.size by change _ < 256; omega)]
  have asked_rows : e.rows = rows t := by
    unfold Audit.Quoting.rows Audit.Trade.rows
    rw [count, eix]
  have number : e.number = (request t.c t.maker.key t.ctx.key t.orders).number := by
    unfold Audit.Quoting.number
    rw [eix, (request t.c t.maker.key t.ctx.key t.orders).number_bytes]
  obtain rfl : quotes' = quotes := by
    obtain ⟨-, after', given'⟩ := answer
    rw [now, time, old, asked_rows] at promised
    exact answers_one _ _ _ _ _ _ _ _ promised given'
  obtain ⟨live, eq, size⟩ := changed
  have new : e.book.new = after.acctOrEmpty t.ctx.key := by
    have stays : (e.after.acctOrEmpty e.book.key).lamports ≠ 0 := by
      change e.book.new.lamports ≠ 0
      rw [eq]
      exact live
    rw [ekey] at stays
    rw [← eafter, ← Percolator.Declared.committed_after e ok _ stays, ← ekey]
    rfl
  have good := Percolator.LimitBook.Proofs.quoteGoodAnswer e ok
  rw [new, number, count, eix] at good
  refine ⟨?_, ?_, good, fun j q at_ => ?_⟩
  · rw [← new, eq]
    exact live
  · rw [← new, size, old]
  · rw [offers, List.getElem?_map, Option.map_eq_some_iff] at at_
    obtain ⟨q₀, here, rfl⟩ := at_
    have inside : j < e.count := by
      rw [count, ← length]
      exact (List.getElem?_eq_some_iff.mp here).1
    obtain rfl : q₀ = (view e.book.new.data).quote j := Option.some.inj (here.symm.trans (told j inside))
    have lt : j < 8 := by omega
    have at8 : ∀ j < 8, (16 + 16 * UInt64.ofNat j : UInt64).toNat = 16 + 16 * j ∧
        (16 + 16 * UInt64.ofNat j + 8 : UInt64).toNat = 24 + 16 * j := by decide
    rw [← new]
    exact ⟨(congrArg (byteArrayReadU64 e.book.new.data) (at8 j lt).1).symm,
      (congrArg (byteArrayReadU64 e.book.new.data) (at8 j lt).2).symm⟩

end Percolator.LimitBook.Audit.Trade

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.LimitBook.Audit.Trade."
