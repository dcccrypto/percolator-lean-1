import LeanSVM.Svm.ElfCarries
import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Never

/-! PROTOTYPE, 28 Dec 2026. Two promises of Percolator Core, said about the bytes of the `.so`.

Premise `same` is what `lean-svm certify --kernel-proof` writes for one file. It exists today for six of the nine programs, NOT for Core.
Premises `StaysSane` and `VaultFallsOnlyForSigners` are proved in percolator-lean (`Core/Proofs/HistoryOps.lean`, `Core/Proofs/Never*`); here
they are taken as premises so that this file needs the pages of promises only, not the proofs. -/
set_option autoImplicit false

namespace BigChain
open LeanSVM LeanSVM.Verify LeanSVM.Svm Percolator Percolator.Core.Audit

/-- The same deployment, read as one of the Lean program. A step of the bytes does not look at this field. -/
def asCore (dep : Deployment) : Deployment := { dep with entrypoint := Percolator.Core.program }

theorem step_asCore {so : ByteArray} {dep : Deployment} {a b : Chain} {e : TxEntry}
    (s : ElfStep so dep a e b) : ElfStep so (asCore dep) a e b := by
  cases s with
  | ours signed ran => exact .ours signed ran
  | other notOurs rules clock => exact .other notOurs rules clock

theorem path_asCore {so : ByteArray} {dep : Deployment} {a b : Chain} {es : List TxEntry}
    (p : HistoryPath (ElfStep so dep) a es b) : HistoryPath (ElfStep so (asCore dep)) a es b := by
  induction p with
  | nil => exact .nil _
  | entry s _ ih => exact .entry (step_asCore s) ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

theorem reached_asCore {so : ByteArray} {dep : Deployment} {c : Chain} (r : ElfReached so dep c) :
    ElfReached so (asCore dep) c := by
  obtain ⟨notSystem, c₀, es, new, run⟩ := r
  exact ⟨notSystem, c₀, es, new, path_asCore run⟩

/-- **The vault always holds what the exchange owes, said about the bytes.** Any history of the chain, any callers, any other programs: if the
    program at `dep.progId` is the file `so`, every DEX's vault holds at least the sum of all that its records owe. No Lean program is named in
    what is said about the chain. -/
theorem vault_covers_on_the_bytes {so : ByteArray} (same : CertifiedElf so Percolator.Core.program)
    (promise : Headline.StaysSane) (dep : Deployment) (c : Chain) (dex : Pubkey)
    (reached : ElfReached so dep c) (here : DexOf c dep.progId dex)
    (signs : OnlyItSigns dep (dexAt c dex).vaultPda) :
    Headline.VaultIsThere c dex ∧ VaultCovers c dep.progId dex (dexAt c dex).vaultPda :=
  (promise (asCore dep) c dex ((elf_carries same).reached (asCore dep) rfl c (reached_asCore reached)) here).2 signs

/-- **Tokens leave the vault only for those who sign, said about the bytes**, and no more than their own records give up. -/
theorem vault_falls_only_for_signers_on_the_bytes {so : ByteArray} (same : CertifiedElf so Percolator.Core.program)
    (promise : Never.VaultFallsOnlyForSigners) (dep : Deployment) (dex : Pubkey) (c c' : Chain) (e : TxEntry)
    (reached : ElfReached so dep c) (here : DexOf c dep.progId dex) (step : ElfStep so dep c e c')
    (signs : OnlyItSigns dep (Never.vaultOf c dex))
    (falls : tokens c' (Never.vaultOf c dex) < tokens c (Never.vaultOf c dex)) :
    ∃ metas sg data calls, e = .ours metas sg data calls ∧
      tokens c (Never.vaultOf c dex) - tokens c' (Never.vaultOf c dex) ≤
        ((metas.map (·.key)).eraseDups.map (Never.signedAway c c' dep.progId dex sg)).sum :=
  promise (asCore dep) dex c c' e
    ⟨(elf_carries same).reached (asCore dep) rfl c (reached_asCore reached), here,
      (elf_carries same).step (asCore dep) rfl c e c' (step_asCore step)⟩ signs falls

end BigChain

#print axioms BigChain.vault_covers_on_the_bytes
#print axioms BigChain.vault_falls_only_for_signers_on_the_bytes
