import LeanSVM.Svm.ElfCarries
import Percolator.Governance.Proofs.HistoryVault

/-! 28 Dec 2026. The money promises of Percolator's voting program, said about the bytes of its `.so`.
The promises and their proofs are Anatoly Yakovenko's (percolator-lean, `Governance/Audit/History.lean`), and so are `CertifiedElf` and
`elf_carries` (lean-svm). New here: the two are joined. The only premise is `same`, the certificate of the file; `GovFinal.lean` supplies it. -/
set_option autoImplicit false

namespace BigChain.Gov
open LeanSVM LeanSVM.Verify LeanSVM.Svm Percolator.GovernanceModule Percolator.Governance.Audit

/-- The same deployment, read as one of the Lean program. A step of the bytes does not look at this field. -/
def asGov (dep : Deployment) : Deployment := { dep with entrypoint := dispatch }

theorem step_asGov {so : ByteArray} {dep : Deployment} {a b : Chain} {e : TxEntry}
    (s : ElfStep so dep a e b) : ElfStep so (asGov dep) a e b := by
  cases s with
  | ours signed ran => exact .ours signed ran
  | other notOurs rules clock => exact .other notOurs rules clock

theorem path_map {R S : Chain → TxEntry → Chain → Prop} (f : ∀ a e b, R a e b → S a e b) {a b : Chain} {es : List TxEntry}
    (p : HistoryPath R a es b) : HistoryPath S a es b := by
  induction p with
  | nil => exact .nil _
  | entry s _ ih => exact .entry (f _ _ _ s) ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

/-- `OnChainAlone` with the program's part run by the machine on the bytes of `so`. No Lean program is named. -/
def ElfOnChainAlone (so : ByteArray) (dep : Deployment) (c : Chain) : Prop :=
  dep.progId ≠ systemProgId ∧ dep.progId ≠ splTokenProgId ∧ ∃ c₀ history, StartsNew dep.progId c₀ ∧
    HistoryPath (fun a e b => OnlyItSignsForTheVaults dep a ∧ ElfStep so dep a e b) c₀ history c

/-- What the promise says at the end of a history: the vault of a realm belongs to the program alone and holds at least the coins of any
    escrows of this realm together. -/
def VaultHoldsEveryStake (dep : Deployment) (c : Chain) (realm : Pubkey) : Prop :=
  let r := realmAt c realm
  let vault := c.acctOrEmpty r.escrowVault
  (∃ authority, AtCanonical (vaultSeeds realm) dep.progId authority ∧ OnlyFor vault r.mint authority) ∧
  ∀ escrows : List Pubkey, escrows.Nodup →
    (∀ k ∈ escrows, IsEscrow c dep.progId k ∧ (escrowAt c k).realm = realm) →
    (escrows.map fun k => (escrowAt c k).amount.toNat).sum ≤ vault.splAmount.toNat

/-- **Any order of calls, any callers, any other programs: the vault holds every stake. Said about the bytes.** -/
theorem vault_holds_every_stake {so : ByteArray} (same : CertifiedElf so dispatch) (dep : Deployment) (c : Chain) (realm : Pubkey)
    (on : ElfOnChainAlone so dep c) (is : IsRealm c dep.progId realm) : VaultHoldsEveryStake dep c realm := by
  obtain ⟨notSystem, notToken, c₀, es, new, path⟩ := on
  exact Percolator.Governance.Proofs.History.theVaultHoldsEveryStake (asGov dep) c realm
    ⟨rfl, notSystem, notToken, c₀, es, new, path_map (S := fun a e b => OnlyItSignsForTheVaults (asGov dep) a ∧ EntryStep (asGov dep) a e b)
      (fun a e b s => ⟨s.1, (elf_carries same).step (asGov dep) rfl a e b (step_asGov s.2)⟩) path⟩ is

/-- **Nobody but its owner changes what an escrow records. Said about the bytes.** -/
theorem only_the_owner_changes_an_escrow {so : ByteArray} (same : CertifiedElf so dispatch) (dep : Deployment) (c c' : Chain)
    (entry : TxEntry) (k : Pubkey) (reached : ElfReached so dep c) (notToken : dep.progId ≠ splTokenProgId)
    (step : ElfStep so dep c entry c') (is : IsEscrow c dep.progId k) :
    (IsEscrow c' dep.progId k ∧ escrowAt c' k = escrowAt c k) ∨
    ∃ ms signers data calls, entry = .ours ms signers data calls ∧ (escrowAt c k).owner ∈ signers := by
  obtain ⟨notSystem, c₀, es, new, path⟩ := reached
  exact Percolator.Governance.Proofs.History.onlyTheOwnerChangesAnEscrow (asGov dep) c c' entry k
    ⟨(elf_carries same).reached (asGov dep) rfl c ⟨notSystem, c₀, es, new, path_map (fun _ _ _ => step_asGov) path⟩, notToken⟩
    ((elf_carries same).step (asGov dep) rfl c entry c' (step_asGov step)) is

end BigChain.Gov

#print axioms BigChain.Gov.vault_holds_every_stake
#print axioms BigChain.Gov.only_the_owner_changes_an_escrow
