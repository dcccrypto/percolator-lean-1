import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.StoryNever

/-!
# A market that ends

Sentence 2d of the page `Never` in the case where the market goes. This is another end of the history: it leaves it
where the second market is new (`withSecond`). Nobody gives that market a price. After 100 slots anybody starts to wind
it down, then resolves it, and then closes it. Its lamports go to the account that paid for it.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.StoryClose

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Cranks Percolator.Core.Audit.Resolve
open Percolator.Core.Audit.OwnerOps Percolator.Core.Proofs.Story
open Percolator.Core.Audit.Never (Next Ended)

/-! ### The stages -/

/-- The second market with this status, winding down since slot 1200. Everything else is as it was made. -/
def unusedMarket (status : UInt8) : Body := marketWith 2 status.toNat
  [(288, 1010), (296, 4611686018427387904), (304, 4611686018427387904), (312, 4611686018427387904), (456, 1200)]

/-- Time passes, and the second market never got a price. -/
def waited : World := { withSecond with slot := 1200 }

/-- Op 14. -/
def winding : World := { waited with second := unusedMarket STATUS_WINDDOWN }

/-- One slot later. A market is not resolved in the slot in which it started to wind down. -/
def dayAfter : World := { winding with slot := 1201 }

/-- Op 16. -/
def resolved : World := { dayAfter with second := unusedMarket STATUS_RESOLVED }

/-- Op 26: the market is gone, and the payer has its lamports. -/
def closed : World := { resolved with
    second := ⟨systemProgId, 0, ByteArray.empty⟩
    payer := ⟨systemProgId, withSecond.payer.lamports + 10000000, ByteArray.empty⟩ }

theorem small_waited : Small waited := small_of (by decide +kernel)
theorem small_winding : Small winding := small_of (by decide +kernel)
theorem small_dayAfter : Small dayAfter := small_of (by decide +kernel)
theorem small_resolved : Small resolved := small_of (by decide +kernel)

macro "record_of" : tactic => `(tactic| (
  simp only [waited, winding, dayAfter, resolved, withSecond, marketOf, unusedMarket, marketWith, poolWords]
  rw [market_read, market_read]
  exact of_numbers (by decide +kernel)))

instance fits (n : Nat) : Decidable (Audit.Fits n) := inferInstanceAs (Decidable (n < 2 ^ 64))
instance fitsToo (n : Nat) : Decidable (Audit.Fits n) := inferInstanceAs (Decidable (n < 2 ^ 64))
instance room (m : Rec.Market) : Decidable (Room m) := by
  unfold Room
  infer_instance

/-! ### Ops 14 and 16 -/

/-- A call on the second market alone, which nobody signs. -/
def alone {w : World} (small : Small w) (op : UInt8) : Attempt Percolator.Core.program op 1 :=
  call w [⟨second, true⟩] [] ⟨⟨[op]⟩⟩ (Nat.le_refl 1) ⟨show 0 < 1 by decide, rfl⟩
    (setup small (show 1 ≤ MAX_TX_ACCOUNTS by decide) (show 1 ≤ _ by decide) (by decide +kernel))

/-- Such a call that changes only the data of the market. -/
theorem alone_step {w : World} (small : Small w) (op : UInt8) (b : Body)
    (will : IsBody b Rec.Market.size Rec.Market.marker)
    (like : b.owner = w.second.owner ∧ b.lamports = w.second.lamports ∧ b.lamports ≠ 0) (ok : (alone small op).ok)
    (is : IsRecord ((alone small op).after.acctOrEmpty second) Story.program Rec.Market.size Rec.Market.marker)
    (only : (alone small op).after.acctOrEmpty second = { (alone small op).c.acctOrEmpty second with
      data := ((alone small op).after.acctOrEmpty second).data })
    (others_ : (alone small op).OnlyChanges [second])
    (record : Rec.Market.readBytes ((alone small op).after.acctOrEmpty second).data = Rec.Market.readBytes b.data) :
    Leads w [⟨second, true⟩] [] ⟨⟨[op]⟩⟩ (w.setMkt .two b) := by
  refine leads [b.at_ second] ok others_ (setMkt_slot .two b) (by decide +kernel)
    (fun _ no => absurd no List.not_mem_nil) (setMkt_others .two b) fun a member => ?_
  obtain rfl := List.mem_singleton.mp member
  exact ⟨setMkt_in .two b, data_now (o := w.second) ok (holds (mkt_in .two)) only like (market_is is will record)⟩

def downCall : WindDown := alone small_waited IxOp.startWindDown
def resolveCall : ResolveCall := alone small_dayAfter IxOp.resolveMarket

theorem down_ok : downCall.ok := by
  refine (windDown_works _).mpr ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals decided

theorem down_record : { Rec.Market.readBytes waited.second.data with
      status := STATUS_WINDDOWN, windDownSlot := 1200 } =
    Rec.Market.readBytes winding.second.data := by record_of

theorem seen {w : World} : Rec.Market.readBytes ((chain w).acctOrEmpty second).data =
    Rec.Market.readBytes w.second.data :=
  congrArg (fun a : ChainAcct => Rec.Market.readBytes a.data) (holds (mkt_in .two))

theorem to_winding : Leads waited [⟨second, true⟩] [] ⟨⟨[IxOp.startWindDown]⟩⟩ winding := by
  obtain ⟨record, data, isM, others_⟩ := windDown_effect _ down_ok
  refine alone_step small_waited IxOp.startWindDown winding.second ⟨by decide +kernel, by decide +kernel⟩
    ⟨rfl, rfl, by decide⟩ down_ok isM data.2.1 others_ (record.trans ?_)
  exact (congrArg (fun m : Rec.Market => { m with status := STATUS_WINDDOWN, windDownSlot := 1200 })
    seen).trans down_record

theorem resolve_ok : resolveCall.ok := by
  refine Resolve.resolve_works _ ⟨rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

/-- What a resolving makes of a market. -/
def resolvedOf (m : Rec.Market) : Rec.Market := settled { m with
  status := STATUS_RESOLVED, crossMarginLent := 0, resolvedNum := min m.realizedPool m.totalPosPnl
  resolvedDen := m.totalPosPnl }

theorem resolve_record : resolvedOf (Rec.Market.readBytes winding.second.data) =
    Rec.Market.readBytes resolved.second.data := by record_of

theorem to_resolved : Leads dayAfter [⟨second, true⟩] [] ⟨⟨[IxOp.resolveMarket]⟩⟩ resolved := by
  obtain ⟨record, data, isM, others_⟩ := Resolve.resolve_effect _ resolve_ok
  refine alone_step small_dayAfter IxOp.resolveMarket resolved.second ⟨by decide +kernel, by decide +kernel⟩
    ⟨rfl, rfl, by decide⟩ resolve_ok isM data.2.1 others_ (record.trans ?_)
  exact (congrArg resolvedOf seen).trans resolve_record

/-! ### Op 26 -/

def closeMetas : List TxAccMeta := [⟨second, true⟩, ⟨payer, true⟩]

def closeCall : CloseMkt :=
  call resolved closeMetas [] ⟨⟨[IxOp.closeMarket]⟩⟩ (Nat.le_refl 2) ⟨show 0 < 1 by decide, rfl⟩
    (setup small_resolved (show 2 ≤ MAX_TX_ACCOUNTS by decide) (show 1 ≤ _ by decide) (by decide +kernel))

theorem close_ok : closeCall.ok := by
  refine market_works _ ⟨rfl, ?_, rfl, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

theorem put_closed (w : World) (b p : Body) : Puts w { w with second := b, payer := p }
    [b.at_ second, p.at_ payer] := by puts2

theorem gone : closeCall.committed.acctOrEmpty second = closed.second.at_ second := by
  obtain ⟨⟨lamports, size, owner⟩, -⟩ := market_closed _ close_ok
  have same := Committed.shell closeCall second
  rw [show closeCall.c.acctOrEmpty second = resolved.second.at_ second from holds (mkt_in .two)] at same
  exact same_account same.1 owner lamports (ByteArray.size_eq_zero_iff.mp size) same.2

theorem paid : closeCall.committed.acctOrEmpty payer = closed.payer.at_ payer := by
  obtain ⟨-, only, sum, -⟩ := market_closed _ close_ok
  have was : closeCall.c.acctOrEmpty payer = resolved.payer.at_ payer := holds payer_in
  have it : closeCall.c.acctOrEmpty second = resolved.second.at_ second := holds (mkt_in .two)
  change closeCall.after.acctOrEmpty payer = { closeCall.c.acctOrEmpty payer with
    lamports := (closeCall.after.acctOrEmpty payer).lamports } at only
  change (closeCall.after.acctOrEmpty payer).lamports.toNat = (closeCall.c.acctOrEmpty payer).lamports.toNat +
    (closeCall.c.acctOrEmpty second).lamports.toNat at sum
  rw [was, it] at sum
  have now : (closeCall.after.acctOrEmpty payer).lamports = closed.payer.lamports :=
    UInt64.toNat_inj.mp (sum.trans (by decide +kernel))
  rw [now, was] at only
  refine (committed_of_new _ close_ok payer ?_).trans only
  rw [now]
  decide +kernel

theorem to_closed : Leads resolved closeMetas [] ⟨⟨[IxOp.closeMarket]⟩⟩ closed := by
  obtain ⟨-, -, -, only⟩ := market_closed _ close_ok
  have p := put_closed resolved closed.second closed.payer
  exact leads [closed.second.at_ second, closed.payer.at_ payer] close_ok only rfl (by decide +kernel)
    (fun _ no => absurd no List.not_mem_nil) p.1 fun a member => ⟨p.2 a member, by
      rcases List.mem_cons.mp member with h | h
      · rw [h]
        exact gone
      · rw [List.mem_singleton.mp h]
        exact paid⟩

/-! ### The way -/

theorem way_waited : Way withMarket waited := way_withSecond.wait (by decide) rfl
theorem way_winding : Way withMarket winding :=
  way_waited.step (fits_as_out (by decide +kernel) rfl rfl rfl rfl) to_winding
theorem way_dayAfter : Way withMarket dayAfter := way_winding.wait (by decide) rfl
theorem way_resolved : Way withMarket resolved :=
  way_dayAfter.step (fits_as_out (by decide +kernel) rfl rfl rfl rfl) to_resolved

/-- **2d**, where the market has ended and goes. -/
theorem shown2d : ∃ e, Next dep dex (chain resolved) e (chain closed) ∧
    MarketOf (chain resolved) Story.program dex second ∧ Ended (marketAt (chain resolved) second) ∧
    ((chain closed).acctOrEmpty second).data.size = 0 ∧ ¬ MarketOf (chain closed) Story.program dex second := by
  obtain ⟨calls, next⟩ := next_at (way_withMarket.trans way_resolved) (by decide +kernel) to_closed
  refine ⟨_, next, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  unfold Ended
  decide +kernel

end Percolator.Core.Proofs.StoryClose

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.StoryClose."
