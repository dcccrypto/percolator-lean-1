import LeanSVM.Verify.StepHandlerAnswers
import Percolator.Matchers.Audit.PropAmmTrade
import Percolator.Matchers.Proofs.MatcherTrade
import Percolator.Core.Proofs.MakerIsSafe

/-!
# A trade with our PropAMM goes through
-/
set_option autoImplicit false

namespace Percolator.PropAmm.Audit.Trade
open LeanSVM LeanSVM.Verify Percolator Percolator.PropAmm
open Percolator.Core.Audit Percolator.Core.Audit.TradeOp23 Percolator.Matchers.Audit.MatcherTrade
open LeanSVM.Verify.Handler (ClockNow getClockNow)

/-- The quote would succeed, as a called program is asked to. -/
theorem runs {t : TradeOp23.Call} {d : PropAmm.Audit.Quote} (asks : Asks t d)
    (allowed : d.Allowed) :
    Runs t.pid t.matcher.key PropAmm.entry (request t.c t.maker.key t.ctx.key t.orders).bytes
      (given t.ctx.key t.maker.key t.instructions.key) t.c := by
  obtain ⟨chain, program, signers, data, listed⟩ := asks
  have three : d.metas.length = 3 := allowed.1
  have unique_ : ((d.metas.take 3).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq three)]
    exact allowed.2.1
  have long : 64 ≤ d.ix.size := allowed.2.2.1
  have keys : ((given t.ctx.key t.maker.key t.instructions.key).map (·.1)).Nodup := by
    have : (d.metas.map TxAccMeta.key).Nodup := allowed.2.1
    rw [listed, metasOf, List.map_map] at this
    exact this
  have bytes : d.ix.data.toList = (request t.c t.maker.key t.ctx.key t.orders).bytes := by
    rw [data]
  have bounds : AgaveTxBounds t.c (metasOf (given t.ctx.key t.maker.key t.instructions.key)) [] d.ix := by
    rw [← chain, ← signers, ← listed]
    exact d.fits
  have signs : ∀ key, key ∈ ([] : List Pubkey) ↔ ∃ w, (key, w, true) ∈
      given t.ctx.key t.maker.key t.instructions.key := fun key =>
    ⟨(nomatch ·), fun ⟨w, member⟩ => by
      simp only [given, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, and_false, List.not_mem_nil, or_false]
        at member⟩
  have whole : Runs t.pid t.matcher.key
      (Handler.entry (quoteSteps t.c.unixTimestamp) getClockSlot PErr.aliasedAccounts)
      (request t.c t.maker.key t.ctx.key t.orders).bytes (given t.ctx.key t.maker.key t.instructions.key) t.c :=
    StepHandler.runs_of_loop (fun slot => quoteHandler ⟨slot, t.c.unixTimestamp⟩)
      (quoteLoop (0 : Fin 3) Quoting.count Quoting.now) (fun _ => Steps.quote_safe _)
      (fun _ => Steps.quote_bounded _) (Percolator.PropAmm.refines (0 : Fin 3) Quoting.count Quoting.now)
      (Steps.quote_checked _) (ix := d.ix) (sg := []) (pid := t.matcher.key) rfl t.pid bytes signs keys bounds
      (fun inner linked returns ruled pinned => by
        let d' : PropAmm.Audit.Quote :=
          { d with
            cpi := inner
            linked := linked
            returns := returns
            policy := program ▸ ruled
            unlinked := pinned }
        have ok : d'.ok := (Proofs.quoteExactlyWhenAllowed.2 d').mpr allowed
        obtain ⟨post, ran, -⟩ := ok
        refine ⟨post, ?_⟩
        have routed : PropAmm.entry ACC_MEM_LO d'.start = CheckedDispatch.exactly 3
            (Handler.entryTimed (fun now => quoteSteps now.unixTime now.slot) getClockNow PErr.aliasedAccounts)
            Err.invalidArgument ACC_MEM_LO d'.start :=
          (congrFun (congrFun Proofs.table ACC_MEM_LO) d'.start).trans
            (Handler.dispatchRows_run d'.fits d'.opcode.1 (by rw [d'.opcode.2]; exact Proofs.quote_row)
              Proofs.unique)
        rw [routed, CheckedDispatch.exactly_run (st := d'.start) d'.fits rfl (by decide),
          ite_eq_right (show ¬d'.metas.length < 3 by change ¬d.metas.length < 3; omega),
          ite_eq_right (show ¬3 < d'.metas.length by change ¬3 < d.metas.length; omega)] at ran
        have timed := (Handler.entryTimed_start (fun now => quoteSteps now.unixTime now.slot)
          PErr.aliasedAccounts d'.cpi d'.linked d'.returns d'.fits d'.enough unique_).symm.trans ran
        rw [← chain, ← listed, ← signers, ← program]
        exact timed)
  obtain ⟨sg, ix, data_, signs_, keys_, bounds_, ran⟩ := whole
  refine ⟨sg, ix, data_, signs_, keys_, bounds_, fun inner linked returns ruled pinned => ?_⟩
  obtain ⟨post, run, rest⟩ := ran inner linked returns ruled pinned
  refine ⟨post, ?_, rest⟩
  have same : ix = d.ix := by
    have := congrArg List.toArray (data_.trans bytes.symm)
    rw [Array.toArray_toList, Array.toArray_toList] at this
    exact ByteArray.ext this
  have only : sg = [] := List.eq_nil_iff_forall_not_mem.mpr fun key member =>
    nomatch (signs key).mpr ((signs_ key).mp member)
  subst same only
  let d' : PropAmm.Audit.Quote :=
    { d with
      cpi := inner
      linked := linked
      returns := returns
      policy := program ▸ ruled
      unlinked := pinned }
  have routed : PropAmm.entry ACC_MEM_LO d'.start = CheckedDispatch.exactly 3
      (Handler.entryTimed (fun now => quoteSteps now.unixTime now.slot) getClockNow PErr.aliasedAccounts)
      Err.invalidArgument ACC_MEM_LO d'.start :=
    (congrFun (congrFun Proofs.table ACC_MEM_LO) d'.start).trans
      (Handler.dispatchRows_run d'.fits d'.opcode.1 (by rw [d'.opcode.2]; exact Proofs.quote_row) Proofs.unique)
  rw [← chain, ← listed, ← program, ← signers]
  refine routed.trans ?_
  rw [CheckedDispatch.exactly_run (st := d'.start) d'.fits rfl (by decide),
    ite_eq_right (show ¬d'.metas.length < 3 by change ¬d.metas.length < 3; omega),
    ite_eq_right (show ¬3 < d'.metas.length by change ¬3 < d.metas.length; omega)]
  refine (Handler.entryTimed_start (fun now => quoteSteps now.unixTime now.slot) PErr.aliasedAccounts d'.cpi
    d'.linked d'.returns d'.fits d'.enough unique_).trans ?_
  rw [← chain, ← listed, ← signers, ← program] at run
  exact run

/-- A market has one noted price at a time. -/
private theorem noted_once {table : ByteArray} {now : Oracle.Now} {market real real' : UInt64} {old old' : Nat}
    (first : PropAmm.Audit.Noted table now market real old)
    (second : PropAmm.Audit.Noted table now market real' old') : real = real' ∧ old = old' := by
  obtain ⟨i, at_, price, -, -, aged⟩ := first
  obtain ⟨j, at_', price', -, -, aged'⟩ := second
  obtain rfl : i = j := Option.some.inj (at_.symm.trans at_')
  exact ⟨price.symm.trans price', aged.trans aged'.symm⟩

theorem tradeGoesThrough : TradeGoesThrough := by
  intro t vault quotes allowed wired answers ⟨d, asks, quotable, count, each⟩ limits can
  have asks_ := asks
  obtain ⟨chain, program, signers, data, listed⟩ := asks_
  have record : PropAmm.Audit.IsContext d.context.old d.pid := quotable.2.2.2.2.1
  have key : d.context.key = t.ctx.key := by
    change (d.metas[0]'_).key = _
    simp only [listed, metasOf, given, List.map_cons, List.getElem_cons_zero]
  have old : d.context.old.data = (t.c.acctOrEmpty t.ctx.key).data := by
    change (d.c.acctOrEmpty d.context.key).data = _
    rw [chain, key]
  have size : (t.c.acctOrEmpty t.ctx.key).data.size = 776 := by
    rw [← old]
    exact record.2.2.1
  have eight : d.count ≤ 8 := quotable.2.2.2.2.2.2.2.1
  have few : t.orders.length ≤ 8 := allowed.2.1
  have number : d.number = (request t.c t.maker.key t.ctx.key t.orders).number := by
    unfold PropAmm.Audit.Quote.number
    rw [data, (request t.c t.maker.key t.ctx.key t.orders).number_bytes]
  have asked : (request t.c t.maker.key t.ctx.key t.orders).asks.length = t.orders.length :=
    List.length_map ..
  have rows : d.count = t.orders.length := by
    unfold PropAmm.Audit.Quote.count
    rw [data, (request t.c t.maker.key t.ctx.key t.orders).count_bytes, asked,
      UInt8.toNat_ofNat_of_lt' (show t.orders.length < UInt8.size by change _ < 256; omega)]
  refine Percolator.Matchers.Proofs.goesThrough wired answers allowed quotes (count.trans rows) limits can
    (by rw [size]; decide) (runs asks quotable) fun c₀ after contents clock ran => ?_
  obtain ⟨e, ok, ec, epid, eix, ekey, eafter⟩ :=
    Percolator.Core.Proofs.MakerIsSafe.quote_attempt ran
  have member : (t.ctx.key, true, false) ∈ given t.ctx.key t.maker.key t.instructions.key := List.mem_cons_self
  have before : c₀.acctOrEmpty t.ctx.key = c₀.acctOrEmpty e.context.key := by rw [ekey]
  have edata : e.context.old.data = d.context.old.data := by
    have list := congrArg (·.data) (contents _ member)
    simp only [CpiAccountSnapshot.of] at list
    change (e.c.acctOrEmpty e.context.key).data = _
    rw [ec, ekey, old]
    exact ByteArray.ext (Array.toList_inj.mp list)
  have same_ix : e.ix = d.ix := eix.trans data.symm
  have now : e.now = d.now := by
    change (⟨e.c.slot, e.c.unixTimestamp⟩ : Oracle.Now) = ⟨d.c.slot, d.c.unixTimestamp⟩
    rw [ec, chain, show c₀.slot = t.c.slot from congrArg (·.1) clock,
      show c₀.unixTimestamp = t.c.unixTimestamp from congrArg (·.2.1) clock]
  have settings : e.settings = d.settings := by
    unfold PropAmm.Audit.Quote.settings
    rw [edata]
  have ask : e.ask = d.ask := by
    funext j
    unfold PropAmm.Audit.Quote.ask
    rw [same_ix]
  have countE : e.count = d.count := by
    unfold PropAmm.Audit.Quote.count
    rw [same_ix]
  have filled : ∀ a, e.filled a = d.filled a := fun a => by
    unfold PropAmm.Audit.Quote.filled
    rw [settings]
  have price : ∀ a real age, e.price a real age = d.price a real age := fun a real age => by
    unfold PropAmm.Audit.Quote.price PropAmm.Audit.Quote.distance PropAmm.Audit.Quote.half
      PropAmm.Audit.Quote.impact PropAmm.Audit.Quote.value
    simp only [filled, settings, countE, ask]
  obtain ⟨account, sameSize⟩ := Percolator.Core.Proofs.MakerIsSafe.quote_context e ok
  rw [eafter, ekey] at account
  have live : e.context.new.lamports ≠ 0 := by
    obtain ⟨-, ⟨funded, stays, -⟩, -⟩ := (PropAmm.Proofs.quote_both e ok).2
    rw [stays]
    exact funded
  obtain ⟨⟨-, -, -, quoted, -⟩, -⟩ := PropAmm.Proofs.quoteEffect e ok
  have good := PropAmm.Proofs.quoteGoodAnswer e ok
  have enumber : e.number = d.number := by
    unfold PropAmm.Audit.Quote.number
    rw [same_ix]
  refine ⟨account ▸ live, ?_, ?_, fun j q at_ => ?_⟩
  · rw [account, sameSize, edata, old]
  · rw [account]
    unfold TradeOp23.Answered
    rw [enumber, number, countE, rows, ask] at good
    have row : d.ask = MatcherRequest.row ⟨(request t.c t.maker.key t.ctx.key t.orders).bytes.toArray⟩ := by
      funext j
      unfold PropAmm.Audit.Quote.ask
      rw [data]
    exact row ▸ good
  · have inside : j < d.count := by
      obtain ⟨small, -⟩ := List.getElem?_eq_some_iff.mp at_
      exact count ▸ small
    obtain ⟨qty, real, age, noted, worth⟩ := each j q at_
    obtain ⟨⟨real', age', noted', worth'⟩, qty'⟩ := quoted j (countE ▸ inside)
    rw [edata, now, ask] at noted'
    obtain ⟨rfl, rfl⟩ := noted_once noted noted'
    rw [account]
    refine ⟨UInt64.toNat_inj.mp ?_, ?_⟩
    · change (PropAmm.Audit.quotePrice e.context.new.data j).toNat = q.price.toNat
      rw [worth', ask, price, worth]
    · change PropAmm.Audit.quoteQty e.context.new.data j = q.qty
      rw [qty', ask, filled, qty]

end Percolator.PropAmm.Audit.Trade

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Audit.Trade."
