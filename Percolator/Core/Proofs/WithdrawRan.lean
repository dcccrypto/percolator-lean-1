import Percolator.Core.Audit.WithdrawCollateral
import Percolator.Core.Proofs.WithdrawRead
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.TransactionHandlerTransfer
import Percolator.Core.Proofs.Program

/-! What one successful Core Op 7 did to the chain. -/
namespace Percolator.Core.Proofs.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CallRecord LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.Withdraw
open Percolator.Core.Impl.Withdraw.Withdraw
open Percolator.Core.Audit.Withdraw (Call)

/-- The accounts of the call as the handler sees them. -/
abbrev seenBy (d : Call) : Inputs (Fin 7) :=
  trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 d.enough) 7

private theorem entry_eq : withdrawEntry = Handler.entry withdraw getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq ..

/-- A call of this operation runs its handler. -/
theorem routed : Attempt.Routes Percolator.Core.program IxOp.withdrawCollateral
    (Handler.entry withdraw getClockSlot PErr.aliasedAccounts) :=
  entry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

/-- The two words that are written: the free money of the portfolio, and its first word, which clears the mark. -/
def writes (x : Inputs (Fin 7)) : List (Pubkey × HandlerContract.Contract.Words) :=
  [(x.key pfl, [(104, (seen x).free - (seen x).amount), (0, Rec.Portfolio.cleanWord)])]

/-- One successful withdrawal. -/
structure Did (d : Call) : Prop where
  unique : ((d.metas.take 7).map (·.key)).Nodup
  signed : d.owner.signed
  dexIs : (Rec.Dex.account {} : AccountSpec (Fin 7)).Sat (seenBy d) dex
  pflIs : pflSpec.Sat (seenBy d) pfl
  linked : Linked (seenBy d)
  ready : ∀ j < MAX_LEGS.toNat, isOpen (Audit.positionIn (seenBy d |>.acct pfl).data j) = true →
    HasReadyMarket d.c.slot d.pid (seenBy d).rest (Audit.positionIn (seenBy d |>.acct pfl).data j)
  sums : (left (seen (seenBy d))).eval = .ok ((seen (seenBy d)).free - (seen (seenBy d)).amount)
  classic : d.token.key = splTokenProgId
  called : ∃ made, d.calls = [made] ∧ made.Is splTokenProgId
    [(d.vault.key, true, false), (d.mint.key, false, false), (d.dest.key, true, false), (d.vault.key, false, true)]
    (transferCheckedData (seen (seenBy d)).amount (seen (seenBy d)).decimals)
  paid : Transferred d.c d.committed d.mint.key d.vault.key d.dest.key d.vault.key (seen (seenBy d)).amount
  wrote : WroteBut d.c d.committed d.pid (writes (seenBy d)) [d.vault.key, d.dest.key]

theorem did {d : Call} (ok : d.ok) : Did d := by
  have run := d.ran_routed routed ok
  have unique : ((d.metas.take 7).map (·.key)).Nodup := by
    obtain ⟨_, _, same, _, _, _, _, _, _, _, _, _, _, success, _, _⟩ := run
    obtain ⟨_, parsed⟩ := HandlerContract.StrictInput.Prefix.of_ok _ d.fits same (by decide) success
    exact parsed.unique
  obtain ⟨count, v, new, saw, sat, read, computed, -, done⟩ := Handler.ran_transfer
    withdraw (safe _) (bounded _)
    (spl := payment) (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl) d.fits run (by decide)
    (fun _ => ⟨show pfl ≠ vault by decide, show pfl ≠ dest by decide⟩)
  obtain ⟨rfl, linked, ready⟩ := read_iff.mp read
  obtain ⟨rfl, -⟩ := left_iff.mp computed
  obtain ⟨allowed, called, token⟩ := done
  have classic : d.token.key = splTokenProgId := beq_iff_eq.mp allowed
  obtain ⟨-, paid, wrote⟩ := token classic
  have signed := (sat (owner, { signer := true }) (.tail _ (.tail _ (.head _)))).signer rfl
  rw [saw.signer] at signed
  have signed := of_decide_eq_true signed
  refine ⟨unique, signed, sat _ (.head _), sat _ (.tail _ (.head _)), linked, ready, computed,
    classic, ?_, paid, wrote⟩
  rw [← classic]
  exact called

end Percolator.Core.Proofs.Withdraw
