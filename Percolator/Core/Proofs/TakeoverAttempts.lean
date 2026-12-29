import Percolator.Core.Proofs.TakeoverCalls
import Percolator.Core.Proofs.TradeKeys
import Percolator.Core.Proofs.TradeShows

/-!
# What the handler of Op 15 shows the table

`takes`: an accepted takeover is a `Done` with the right signature, and it changes no record of another DEX. The second
part assumes nothing about any DEX: it follows from the checks on the accounts and from which accounts are written.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverAttempts

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open Percolator.Core.Impl.TakeoverProgram
open Percolator.Core.Proofs.TakeoverRan (inp)

theorem plain : TradeKeys.Plain call 2 1 where
  taker := rfl
  maker := rfl
  market _ := ⟨_, rfl⟩
  position _ := ⟨⟨_, rfl⟩, _, rfl⟩
  top _ is _ := .inr (by
    cases is
    rfl)
  head v := ⟨⟨⟨v.capT, v.lockT, v.mmT, v.imT, ⟨0, 0, 0, 0, false⟩⟩, rfl⟩,
    ⟨v.capL, v.lockL, v.mmL, v.imL, ⟨0, 0, 0, 0, false⟩⟩, rfl⟩

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What the checks say of the two portfolios: both belong to the DEX of the call. -/
theorem portfolios (bounds : AgaveTxBounds c ms sg ix) (count : 4 ≤ ms.length) {b : OfferCall.Asked Read St}
    (did : call.before (inp c ms sg ix pid count) c.slot = .ok b) :
    let x := inp c ms sg ix pid count
    PortfolioOf c pid (x.key 0) (x.key 1) ∧ PortfolioOf c pid (x.key 0) (x.key 2) := by
  obtain ⟨a, pre, -⟩ := (Join.before_iff call _ _ _).mp did
  unfold OfferCall.Rep.preEval at pre
  split at pre
  · cases pre
  split at pre
  · cases pre
  obtain ⟨specs, -, read⟩ := (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ _ _).mp pre
  obtain ⟨-, dexL, dexT, -⟩ := TakeoverRan.read_eval count read
  have one (i : Fin 4) (mem : (i, Impl.TradeRecords.portfolioSpec) ∈ call.reads.specs)
      (dex : byteArrayReadPubkey ((inp c ms sg ix pid count).acct i).data Rec.Portfolio.dexOff.toNat =
        (inp c ms sg ix pid count).key 0) :
      PortfolioOf c pid ((inp c ms sg ix pid count).key 0) ((inp c ms sg ix pid count).key i) := by
    have sat := specs _ mem
    exact ⟨sat.owner, PortfolioAttempt.size_eq (PortfolioAttempt.small bounds (List.getElem_mem (prefixIndex 4 count
      i).isLt)) (sat.exactSize _ rfl), sat.tag 0 _ rfl, dex⟩
  exact ⟨one 1 (by simp [call, reads]) dexL, one 2 (by simp [call, reads]) dexT⟩

theorem takes (d : Attempt Percolator.Core.program IxOp.takeover 0) (ok : d.ok) : TradeAttempts.Takes d := by
  have ran_ := d.ran_routed Percolator.Core.routes_takeover ok
  obtain ⟨st, post, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked, run, done_,
    made⟩ := ran_
  obtain ⟨count, b, out, did, noCalls, after, replied⟩ := Percolator.Core.Impl.TakeoverProgram.ran d.c d.committed
    d.metas d.sg d.ix d.pid d.calls st.cpiHandler d.fits (by decide)
    ⟨st, post, rfl, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked, run, done_,
      made⟩
  let r : Call := { d with enough := count }
  obtain ⟨_, -, admits, -⟩ := (Join.before_iff call _ _ _).mp did
  obtain ⟨isL, isT⟩ := portfolios d.fits count did
  refine ⟨(inp d.c d.metas d.sg d.ix d.pid count).key 0, TradeKeys.others (quiet := []) replied (fun p mem => ?_)
    (fun _ _ => rfl) (fun _ no => nomatch no) (OtherDexes.after_or_gone d ok) (fun k same => by
      rw [d.after_eq ok]
      exact TradeKeys.stays same), fun sane => ?_⟩
  · rcases TradeKeys.written plain isT.2.1 isL.2.1 after p mem with
      ⟨is, names⟩ | ⟨is, names⟩ | ⟨q, hq, -, is, names⟩
    · rw [is]
      exact ⟨.inr isT, names⟩
    · rw [is]
      exact ⟨.inr isL, names⟩
    · have he := List.fst_mem_of_mem_zipIdx hq
      obtain ⟨acct, -, market⟩ := TakeoverRan.entry_ok count d.fits he (admits _ he)
      rw [← is, ← acct]
      exact ⟨.inl market, names⟩
  · have does := TakeoverCalls.does r ⟨ok, sane⟩
    refine ⟨r.hit, rfl, ⟨rfl, rfl, rfl, does.done, ?_, fun k out_ => ?_⟩⟩
    · unfold TradeAttempts.entryOf
      rw [noCalls]
      exact does.signed
    · obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, rest⟩ := does.done.calculation
      have now : d.after = d.committed := does.now
      rw [← now]
      exact rest k out_

/-- **Op 15 in the first three tables.** -/
theorem firstRows : TradeAttempts.FirstRows IxOp.takeover :=
  .takes Percolator.Core.itself takes

end Percolator.Core.Proofs.TakeoverAttempts
