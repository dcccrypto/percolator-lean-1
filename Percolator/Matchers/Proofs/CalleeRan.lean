import LeanSVM.Verify.CalleeDeployed
import LeanSVM.Verify.TransactionHandlerAccepted

/-!
# What a deployed program did when it was called

`deployed_ran` is `AcceptedAll.ran` (lean-svm) for a call that the caller knows as `AfterCall`.
-/
set_option autoImplicit false

namespace Percolator.Matchers.Proofs
open LeanSVM LeanSVM.Verify

/-- **What Solana did.** A deployed program that was called (`AfterCall`) ran one instruction. An account that it
owns and did not resize is afterwards as that instruction left it. The proof is that of `AcceptedAll.ran`
(`LeanSVM/Verify/CalleeDeployed.lean`), starting from `AfterCall` (`TransactionHandlerAccepted.lean`) instead of
`AcceptedAll`: here `Answered` asks for the owner and the lamports word, `WrittenBack` for `KeptLength`. -/
theorem deployed_ran {program : Pubkey} {entry : Ptr → SolanaM Unit} {cpi : VerifyCpiHandler}
    {linked : List (List UInt8)} {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)} {c₁ c₂ : Chain}
    (deployed : Deployed program entry cpi linked) (called : AfterCall cpi program data accounts c₁ c₂) :
    ∃ c₀ after, SameContents accounts c₀ c₁ ∧ c₀.sysvars = c₁.sysvars ∧
      CalleeRan program entry data accounts c₀ after ∧
      ∀ k signer, (k, true, signer) ∈ accounts → (c₁.acctOrEmpty k).owner = program →
        (after.acctOrEmpty k).data.size = (c₁.acctOrEmpty k).data.size →
        (c₁.acctOrEmpty k).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
          CpiAccountSnapshot.of (c₂.acctOrEmpty k) = CpiAccountSnapshot.of (after.acctOrEmpty k) := by
  obtain ⟨mem, inv, mem', shown, answered, -, passed⟩ := called
  obtain ⟨c₀, after, same, clock, run, held, lengths⟩ := deployed.2 mem inv mem' data accounts c₁ shown answered
  refine ⟨c₀, after, same, clock, run, fun k signer declared owned unresized small => ?_⟩
  obtain ⟨i, at_⟩ := List.getElem?_of_mem declared
  have each := congrArg (fun l => l[i]?) shown.infos
  simp only [List.getElem?_map, at_, Option.map_some, Option.map_eq_some_iff] at each
  obtain ⟨info, here, snapshot⟩ := each
  have length := congrArg (fun a => a.data.length) snapshot
  simp only [cpiSnapshot, CpiAccountSnapshot.of, Array.length_toList] at length
  have read : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun p => congrArg Nat.succ (ih (p + 1))
  have size : (c₁.acctOrEmpty k).data.size = info.dataLen.toNat := length.symm.trans (read _ _)
  obtain ⟨lamportsWord, infoWords⟩ := lengths i _ info at_ here rfl
  have word : memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen :=
    UInt64.toNat_inj.mp (lamportsWord.trans (unresized.trans size))
  have kept : KeptLength mem' inv info :=
    ⟨UInt64.le_iff_toNat_le.mpr (size ▸ small), word, fun other member shared =>
      (infoWords other member shared).trans word⟩
  exact (passed i _ info at_ here rfl owned word).trans (held i _ info at_ here rfl kept).symm

end Percolator.Matchers.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers.Proofs."
