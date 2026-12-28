import Percolator.Matchers.Proofs.LimitPromises
import Percolator.Verify.HandlerExternalWrote

/-! # For every other program, a transaction of the Limit book is an external step

It writes only the data of a book of its own, whatever the programs it might call do: it calls none. -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open Percolator Percolator.LimitBook Percolator.LimitBook.Audit Percolator.Verify.HandlerExternal
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CheckedDispatch

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- An instruction that changed only the data of one account of its own program is an external step for every other
program. -/
theorem external_of_changes {post : SvmState} {key : Pubkey} {data : ByteArray}
    (changes : StepHandler.Changes c (commitIx c ms sg post) key data) (owned : (c.acctOrEmpty key).owner = pid)
    (notSpl : pid ≠ splTokenProgId) (live : ExistingFunded c ms) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) :
    AgaveExternalIxStep pid isOffCurve isProgPda allowedSigners c (commitTx c ms sg post) := by
  obtain ⟨written, others, -⟩ := changes
  refine ⟨Nat.le_refl _, fun k a get other => ⟨a.lamports, Nat.le_refl _, ?_⟩, ?_, fun h => absurd h notSpl⟩
  · have old : c.acctOrEmpty k = a := by unfold Chain.acctOrEmpty; rw [get]
    have ne : k ≠ key := fun h => other (by rw [← old, h]; exact owned)
    cases writable : metaIsWritable ms k with
    | false => exact (commitTx_readOnly_eq c ms sg post writable).trans get
    | true =>
      obtain ⟨b, step, tx⟩ := commit_writable (c := c) (sg := sg) post writable
      have : b = a := by
        have same := others k ne
        rw [old] at same
        unfold Chain.acctOrEmpty at same
        rwa [step] at same
      subst this
      rw [tx, beq_false_of_ne (live k writable b get)]
      rfl
  · intro target k a' ne pre after own i small
    cases writable : metaIsWritable ms k with
    | false =>
      rw [commitTx_readOnly_eq c ms sg post writable] at after
      rcases pre with none | ⟨a, get, other⟩
      · cases none.symm.trans after
      · cases get.symm.trans after
        exact absurd own other
    | true =>
      obtain ⟨b, step, tx⟩ := commit_writable (c := c) (sg := sg) post writable
      rw [tx] at after
      split at after
      · cases after
      cases after
      have read : (commitIx c ms sg post).acctOrEmpty k = a' := by unfold Chain.acctOrEmpty; rw [step]
      by_cases here : k = key
      · subst here
        rw [read] at written
        have : a'.owner = pid := by rw [written]; exact owned
        exact absurd (own.symm.trans this) ne
      · have same := others k here
        rw [read] at same
        rcases pre with none | ⟨a, get, other⟩
        · simp only [Chain.acctOrEmpty, none] at same
          subst same
          exact absurd small (Nat.not_lt_zero _)
        · simp only [Chain.acctOrEmpty, get] at same
          subst same
          exact absurd own other

private theorem refused (notSpl : pid ≠ splTokenProgId) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) :
    AgaveExternalIxStep pid isOffCurve isProgPda allowedSigners c c :=
  ⟨Nat.le_refl _, fun _ a get _ => ⟨a.lamports, Nat.le_refl _, get⟩, fun target _ a' _ pre after own => by
    rcases pre with none | ⟨a, get, other⟩
    · cases none.symm.trans after
    · cases get.symm.trans after
      exact absurd own other, fun h => absurd h notSpl⟩

/-- Every funded account that exists before the transaction and is owned by another program is unchanged. -/
def ForeignKept (progId : Pubkey) (c c' : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.owner ≠ progId → a.lamports ≠ 0 → c'.accts k = some a

/-- What the instruction left as it was, the transaction leaves as it was. -/
private theorem foreign_kept (post : SvmState)
    (kept : ∀ k a, c.accts k = some a → a.owner ≠ pid → a.lamports ≠ 0 → (commitIx c ms sg post).accts k = some a) :
    ForeignKept pid c (commitTx c ms sg post) := by
  intro k a get other funded
  cases writable : metaIsWritable ms k with
  | false => exact (commitTx_readOnly_eq c ms sg post writable).trans get
  | true =>
    obtain ⟨b, step, tx⟩ := commit_writable (c := c) (sg := sg) post writable
    cases step.symm.trans (kept k a get other funded)
    rw [tx, beq_false_of_ne funded]
    rfl

private theorem both (notSystem : pid ≠ Pubkey.zero) (notSpl : pid ≠ splTokenProgId)
    (bounds : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) {hCpi : VerifyCpiHandler} :
    AgaveExternalIxStep pid isOffCurve isProgPda allowedSigners c
        (executeChainTxnWithCpi c pid entry ms sg ix hCpi) ∧
      (ForeignKept pid c (executeChainTxnWithCpi c pid entry ms sg ix hCpi)) := by
  refine executeChainTxnWithCpi_preserves
    (Inv := fun c' => AgaveExternalIxStep pid isOffCurve isProgPda allowedSigners c c' ∧ ForeignKept pid c c')
    ⟨refused notSpl _ _ _, fun _ _ get _ _ => get⟩ fun post run => ?_
  have same : (serializeTxWithCpi c ms sg ix pid hCpi).mem = (serializeTx c ms sg ix pid).mem := rfl
  change CheckedDispatch.dispatchRows rows PErr.invalidInstruction ACC_MEM_LO
    (serializeTxWithCpi c ms sg ix pid hCpi) = .ok () post at run
  obtain ⟨-, handler, member, done⟩ := dispatchRows_row bounds same run unique
  have five : ∀ {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
      (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
      (quiet : ∀ v new p, (h c.slot).after v c.slot new p = Pure.pure ()) (tooMany : UInt64), n < 2 ^ 64 →
      CheckedDispatch.exactly n (Handler.entry h getClockSlot PErr.aliasedAccounts) tooMany ACC_MEM_LO
        (serializeTxWithCpi c ms sg ix pid hCpi) = .ok () post →
      AgaveExternalIxStep pid isOffCurve isProgPda allowedSigners c (commitTx c ms sg post) ∧
        ForeignKept pid c (commitTx c ms sg post) := by
    intro k n len α β h safe bound quiet tooMany fits ran
    obtain ⟨-, ran⟩ := exactly_ok bounds same ran fits
    obtain ⟨_, _, _, _, _, _, _, _, _, wrote⟩ :=
      Handler.ran_no_call h safe bound quiet (st := serializeTxWithCpi c ms sg ix pid hCpi) bounds rfl rfl rfl rfl ran
        fits
    exact ⟨external_of_wrote wrote notSystem notSpl live _ _ _,
      foreign_kept post fun k a get other _ => wrote.foreign get other⟩
  simp only [rows, initEntry_eq, placeEntry_eq, quoteEntry_eq, cancelEntry_eq, cancelAllEntry_eq, crankEntry_eq,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact five _ init_safe init_bounded (fun _ _ _ => rfl) _ (by decide) done
  · exact five _ place_safe place_bounded (fun _ _ _ => rfl) _ (by decide) done
  · obtain ⟨-, done⟩ := exactly_ok bounds same done (by decide)
    have done := Handler.untimed_run (fun now => quoteSteps now.unixTime now.slot) bounds same rfl rfl done (by decide)
    obtain ⟨count, a, new, table, sat, -, -, -, -, changes, -⟩ :=
      StepHandler.ran_at (fun slot => quoteHandler slot c.unixTimestamp)
        (quoteLoop 0 Batch.slot Batch.time Batch.count) (fun _ => quote_safe _ _)
        (fun _ => quote_bounded _ _) (quote_refines 0 Batch.slot Batch.time Batch.count) (quote_checked _)
        (st := serializeTxWithCpi c ms sg ix pid hCpi) bounds rfl rfl rfl rfl done (by decide)
    have owned := (sat (0, Head.accountOf bookSize { writable := true }) (List.mem_cons_self ..)).owner
    have saw := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
    have book : (c.acctOrEmpty ((trailingInputs c ms sg ix pid (prefixIndex 3 count) 3).key 0)).owner = pid :=
      (congrArg ChainAcct.owner (saw.acct 0)).symm.trans owned
    refine ⟨external_of_changes changes book notSpl live _ _ _, foreign_kept post fun k a get other funded => ?_⟩
    have old : c.acctOrEmpty k = a := by unfold Chain.acctOrEmpty; rw [get]
    have same := changes.2.1 k (fun h => other (by rw [← old, h]; exact book))
    rw [old] at same
    cases found : (commitIx c ms sg post).accts k with
    | none =>
      unfold Chain.acctOrEmpty at same
      rw [found] at same
      exact absurd (same ▸ rfl) funded
    | some b =>
      unfold Chain.acctOrEmpty at same
      rw [found] at same
      exact congrArg some same
  · exact five _ cancel_safe cancel_bounded (fun _ _ _ => rfl) _ (by decide) done
  · exact five _ cancelAll_safe cancelAll_bounded (fun _ _ _ => rfl) _ (by decide) done
  · exact five _ crank_safe crank_bounded (fun _ _ _ => rfl) _ (by decide) done

/-- **Every transaction of the Limit book is an external step**, for any behaviour of called programs. -/
theorem limitMatcher_external (notSystem : pid ≠ Pubkey.zero) (notSpl : pid ≠ splTokenProgId)
    (bounds : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) {hCpi : VerifyCpiHandler} :
    AgaveExternalIxStep pid isOffCurve isProgPda allowedSigners c
      (executeChainTxnWithCpi c pid entry ms sg ix hCpi) :=
  (both notSystem notSpl bounds live isOffCurve isProgPda allowedSigners).1

/-- Every transaction, successful or not, leaves each funded account of another program as it was. -/
theorem limitMatcher_exec_foreign_kept (notSystem : pid ≠ Pubkey.zero) (notSpl : pid ≠ splTokenProgId)
    (bounds : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) {hCpi : VerifyCpiHandler} :
    ForeignKept pid c (executeChainTxnWithCpi c pid entry ms sg ix hCpi) :=
  (both notSystem notSpl bounds live (fun _ => False) (fun _ => False) (fun _ => False)).2

end Percolator.LimitBook.Proofs
