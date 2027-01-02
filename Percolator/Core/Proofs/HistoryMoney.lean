import Percolator.Core.Audit.InitDex
import Percolator.Core.Proofs.HistoryRun
import Percolator.Core.Proofs.Booked

/-!
# The vault over a history

Along every history, the vault of a DEX that only the program signs for stays usable and holds what the DEX owes
(`money_reached`), if each operation shows `OpMoney`. Steps of other programs, time and the removal of empty accounts
are proved here.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never
open Percolator.Core.Audit.Headline (VaultIsThere)
open Percolator.Core.Proofs.Booked

/-- `b` is the token account `a`, except for its balance and its SOL. -/
structure SameVault (a b : ChainAcct) : Prop where
  live : IsLiveSplAccount a → IsLiveSplAccount b
  mint : b.splMint = a.splMint
  owner : b.splOwner = a.splOwner
  delegate : b.splDelegateOpt = a.splDelegateOpt
  close : b.splCloseAuthOpt = a.splCloseAuthOpt
  native : b.splIsNative = a.splIsNative
  funded : a.lamports ≠ 0 → b.lamports ≠ 0

theorem sameVault_refl {a b : ChainAcct} (same : b = a) : SameVault a b := by
  subst same
  exact ⟨id, rfl, rfl, rfl, rfl, rfl, id⟩

/-- The DEX names the one address of its vault, with the bump of that address. -/
def VaultAtItsAddress (c : Chain) (pid dex : Pubkey) : Prop :=
  CanonicalBump (InitDex.vaultSeeds dex) pid (vaultOf c dex) (dexAt c dex).vaultBump

/-- The vault of the DEX is usable, holds SOL, and holds what the DEX owes. -/
def Safe (c : Chain) (pid dex : Pubkey) : Prop :=
  VaultIsThere c dex ∧ (c.acctOrEmpty (vaultOf c dex)).lamports ≠ 0 ∧ VaultCovers c pid dex (vaultOf c dex)

structure Money (dep : Deployment) (c : Chain) : Prop where
  safe : ∀ d, DexOf c dep.progId d → OnlyItSigns dep (vaultOf c d) → Safe c dep.progId d
  apart : ∀ d e, DexOf c dep.progId d → DexOf c dep.progId e → vaultOf c d = vaultOf c e →
    OnlyItSigns dep (vaultOf c e) → d = e
  address : ∀ d, DexOf c dep.progId d → VaultAtItsAddress c dep.progId d

/-- What a proof about one call gives: the vault is the same token account, and the records of the DEX change by exactly
    the tokens that came or went (`MoneyBooked`), or no record changes and the vault only gets tokens. -/
def Booked (pid x v : Pubkey) (c c' : Chain) : Prop :=
  SameVault (c.acctOrEmpty v) (c'.acctOrEmpty v) ∧
  ((∃ mine : List Pubkey, mine.Nodup ∧ MoneyBooked pid x v mine c c') ∨
    ((∀ k, owedBy c' pid x k = owedBy c pid x k) ∧ tokens c v ≤ tokens c' v))

/-- What one step owes: the DEXes that were there stay safe, and a new one starts safe with a vault of its own. -/
structure MoneyStep (dep : Deployment) (c c' : Chain) : Prop where
  keeps : ∀ d, DexOf c dep.progId d → OnlyItSigns dep (vaultOf c d) → Safe c dep.progId d → Safe c' dep.progId d
  starts : ∀ d, DexOf c' dep.progId d → ¬ DexOf c dep.progId d → OnlyItSigns dep (vaultOf c' d) →
    Safe c' dep.progId d ∧ ∀ e, DexOf c' dep.progId e → vaultOf c' e = vaultOf c' d → e = d
  /-- A new DEX starts with nothing. -/
  empty : ∀ d, DexOf c' dep.progId d → ¬ DexOf c dep.progId d →
    tokens c' (vaultOf c' d) = 0 ∧ ∀ k, owedBy c' dep.progId d k = 0
  /-- The records of a DEX follow its vault. -/
  books : ∀ d, DexOf c dep.progId d → OnlyItSigns dep (vaultOf c d) → Safe c dep.progId d →
    Booked dep.progId d (vaultOf c d) c c'
  address : ∀ d, DexOf c' dep.progId d → ¬ DexOf c dep.progId d → VaultAtItsAddress c' dep.progId d

theorem vault_step {pid d : Pubkey} {c c' : Chain} (step : Step pid c c') (numbered : Numbered c pid)
    (was : DexOf c pid d) : DexOf c' pid d ∧ vaultOf c' d = vaultOf c d ∧
    (dexAt c' d).quoteMint = (dexAt c d).quoteMint := by
  have live : LiveDex c pid d := ⟨was, (numbered.dexes d was).1⟩
  have keys := step.keys d live
  refine ⟨(step.dexes d live).1.1, ?_, ?_⟩
  · unfold vaultOf
    rw [keys]
  · rw [keys]

theorem money_step {dep : Deployment} {c c' : Chain} (old : Money dep c) (step : Step dep.progId c c')
    (numbered : Numbered c dep.progId) (does : MoneyStep dep c c') : Money dep c' := by
  have safe : ∀ d, DexOf c' dep.progId d → OnlyItSigns dep (vaultOf c' d) → Safe c' dep.progId d := by
    intro d is only
    by_cases was : DexOf c dep.progId d
    · have before := vault_step step numbered was
      rw [before.2.1] at only
      exact does.keeps d was only (old.safe d was only)
    · exact (does.starts d is was only).1
  refine ⟨safe, fun d e isD isE same only => ?_, fun d is => ?_⟩
  rotate_left
  · by_cases was : DexOf c dep.progId d
    · have address := old.address d was
      unfold VaultAtItsAddress vaultOf at address ⊢
      rw [step.keys d ⟨was, (numbered.dexes d was).1⟩]
      exact address
    · exact does.address d is was
  have onlyD : OnlyItSigns dep (vaultOf c' d) := same ▸ only
  by_cases wasD : DexOf c dep.progId d
  · by_cases wasE : DexOf c dep.progId e
    · have d_ := (vault_step step numbered wasD).2.1
      have e_ := (vault_step step numbered wasE).2.1
      rw [d_, e_] at same
      rw [e_] at only
      exact old.apart d e wasD wasE same only
    · exact (does.starts e isE wasE only).2 d isD same
  · exact ((does.starts d isD wasD onlyD).2 e isE same.symm).symm

/-- A safe vault stays safe if it stays the same token account, its balance covers what it did, and no account records
    more. -/
theorem safe_of {pid d : Pubkey} {c c' : Chain} (step : Step pid c c') (numbered : Numbered c pid)
    (was : DexOf c pid d) (old : Safe c pid d)
    (same : SameVault (c.acctOrEmpty (vaultOf c d)) (c'.acctOrEmpty (vaultOf c d)))
    (covers : VaultCovers c' pid d (vaultOf c d)) : Safe c' pid d := by
  obtain ⟨usable, funded, -⟩ := old
  obtain ⟨-, vault, mint⟩ := vault_step step numbered was
  obtain ⟨live, mintIs, owner, delegate, close, native⟩ := usable
  refine ⟨?_, ?_, ?_⟩
  · change IsLiveSplAccount (c'.acctOrEmpty (vaultOf c' d)) ∧
      (c'.acctOrEmpty (vaultOf c' d)).splMint = (dexAt c' d).quoteMint ∧
      (c'.acctOrEmpty (vaultOf c' d)).splOwner = vaultOf c' d ∧
      (c'.acctOrEmpty (vaultOf c' d)).splDelegateOpt = 0 ∧
      (c'.acctOrEmpty (vaultOf c' d)).splCloseAuthOpt = 0 ∧ (c'.acctOrEmpty (vaultOf c' d)).splIsNative = 0
    rw [vault, mint]
    exact ⟨same.live live, same.mint.trans mintIs, same.owner.trans owner, same.delegate.trans delegate,
      same.close.trans close, same.native.trans native⟩
  · rw [vault]
    exact same.funded funded
  · rw [vault]
    exact covers

private theorem sum_le {f g : Pubkey → Nat} (ks : List Pubkey) (each : ∀ k ∈ ks, f k ≤ g k) :
    (ks.map f).sum ≤ (ks.map g).sum := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (each k List.mem_cons_self) (ih fun j member => each j (List.mem_cons_of_mem _ member))

private theorem covers_same {pid d v : Pubkey} {c c' : Chain} (old : VaultCovers c pid d v)
    (owed : ∀ k, owedBy c' pid d k = owedBy c pid d k) (more : tokens c v ≤ tokens c' v) : VaultCovers c' pid d v := by
  intro ks once
  exact Nat.le_trans (sum_le ks fun k _ => Nat.le_of_eq (owed k)) (Nat.le_trans (old ks once) more)

private theorem owedBy_congr {pid d k : Pubkey} {c c' : Chain}
    (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : owedBy c' pid d k = owedBy c pid d k := by
  have m : MarketOf c' pid d k ↔ MarketOf c pid d k := by unfold MarketOf marketAt; rw [owner, data]
  have p : PortfolioOf c' pid d k ↔ PortfolioOf c pid d k := by unfold PortfolioOf portfolioAt; rw [owner, data]
  simp only [owedBy, m, p, marketAt, portfolioAt, data]

private theorem vault_init {pid d : Pubkey} {c : Chain} (old : Safe c pid d) :
    IsLiveSplAccount (c.acctOrEmpty (vaultOf c d)) := old.1.1

/-! ### Steps without a call of this program -/

/-- A step that leaves no new DEX, changes no record, and keeps every vault that only the program signs for,
    with at least its tokens. -/
theorem moneyStep_outside {dep : Deployment} {c c' : Chain} (step : Step dep.progId c c')
    (numbered : Numbered c dep.progId) (news : ∀ d, DexOf c' dep.progId d → DexOf c dep.progId d)
    (owed : ∀ d k, owedBy c' dep.progId d k = owedBy c dep.progId d k)
    (vaults : ∀ v, OnlyItSigns dep v → IsLiveSplAccount (c.acctOrEmpty v) → (c.acctOrEmpty v).lamports ≠ 0 →
      (c.acctOrEmpty v).splDelegateOpt = 0 → (c.acctOrEmpty v).splCloseAuthOpt = 0 → (c.acctOrEmpty v).splOwner = v →
      (c.acctOrEmpty v).splIsNative = 0 →
      SameVault (c.acctOrEmpty v) (c'.acctOrEmpty v) ∧
      (c.acctOrEmpty v).splAmount.toNat ≤ (c'.acctOrEmpty v).splAmount.toNat) : MoneyStep dep c c' := by
  refine ⟨fun d was only old => ?_, fun d is new => absurd (news d is) new, fun d is new => absurd (news d is) new,
    fun d _ only old => ?_, fun d is new => absurd (news d is) new⟩
  rotate_left
  · have usable := old.1
    obtain ⟨same, more⟩ := vaults _ only (vault_init old) old.2.1 usable.2.2.2.1 usable.2.2.2.2.1 usable.2.2.1 usable.2.2.2.2.2
    refine ⟨same, .inr ⟨owed d, ?_⟩⟩
    rw [tokens_eq (.inl (vault_init old).1), tokens_eq (.inl (same.live (vault_init old)).1)]
    exact more
  have usable := old.1
  obtain ⟨same, more⟩ := vaults _ only (vault_init old) old.2.1 usable.2.2.2.1 usable.2.2.2.2.1 usable.2.2.1 usable.2.2.2.2.2
  refine safe_of step numbered was old same (covers_same old.2.2 (owed d) ?_)
  rw [tokens_eq (.inl (vault_init old).1), tokens_eq (.inl (same.live (vault_init old)).1)]
  exact more

theorem moneyStep_time {dep : Deployment} {c c' : Chain} (numbered : Numbered c dep.progId)
    (accts : c'.accts = c.accts) : MoneyStep dep c c' := by
  have same : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k := fun k => by
    unfold Chain.acctOrEmpty
    rw [accts]
  refine moneyStep_outside (step_time accts) numbered (fun d is => ?_) (fun d k => ?_) fun v _ _ _ _ _ _ _ => ?_
  · unfold DexOf at is ⊢
    rwa [same] at is
  · exact owedBy_same (same k)
  · rw [same]
    exact ⟨sameVault_refl rfl, Nat.le_refl _⟩

theorem moneyStep_reap {dep : Deployment} {c : Chain} (ours : dep.progId ≠ Pubkey.zero)
    (numbered : Numbered c dep.progId) (sane : ∀ dex, Positions.Sane c dep.progId dex) : MoneyStep dep c (reapZeroLamportAccounts c) := by
  have either : ∀ k, (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k ∨
      ((reapZeroLamportAccounts c).acctOrEmpty k).owner = Pubkey.zero ∧ (c.acctOrEmpty k).lamports = 0 := by
    intro k
    unfold Chain.acctOrEmpty reapZeroLamportAccounts
    cases get : c.accts k with
    | none => simp [get]
    | some a =>
      by_cases empty : a.lamports = 0
      · exact .inr (by simp [get, empty])
      · exact .inl (by simp [get, empty])
  refine moneyStep_outside (step_reap ours) numbered (fun d is => ?_) (fun d k => ?_) fun v _ _ funded _ _ _ _ => ?_
  · rcases either d with same | ⟨gone, -⟩
    · unfold DexOf at is ⊢
      rwa [same] at is
    · exact absurd (is.1.symm.trans gone) ours
  · rcases either k with same | ⟨gone, dead⟩
    · exact owedBy_same same
    · -- an account without SOL was no record before either
      rw [owedBy_owner (by rw [gone]; exact Ne.symm ours)]
      exact ((ite_eq_right fun m => (sane d).2.2.2 k (.inr (.inl m)) dead).trans
        (ite_eq_right fun p => (sane d).2.2.2 k (.inr (.inr p)) dead)).symm
  · rcases either v with same | ⟨-, empty⟩
    · rw [same]
      exact ⟨sameVault_refl rfl, Nat.le_refl _⟩
    · exact absurd empty funded

theorem moneyStep_other {dep : Deployment} {c c' : Chain} {p : Pubkey} (ours : dep.progId ≠ Pubkey.zero)
    (numbered : Numbered c dep.progId) (step : EntryStep dep c (.other p) c') : MoneyStep dep c c' := by
  have records := other_records ours step
  have history := other_step ours step
  refine moneyStep_outside history numbered (fun d is => ?_) (fun d k => ?_) fun v only init funded free open_ own plain => ?_
  · obtain ⟨owner, data⟩ := records d d (.inr (.inr is))
    unfold DexOf at is ⊢
    rwa [owner, data] at is
  · by_cases was : (c.acctOrEmpty k).owner = dep.progId
    · obtain ⟨owner, data, -⟩ := other_data ours step k was
      exact owedBy_congr owner data
    · rw [owedBy_owner was]
      exact (ite_eq_right fun m => was ((records d k (.inl m)).1.symm.trans m.1)).trans
        (ite_eq_right fun p => was ((records d k (.inr (.inl p))).1.symm.trans p.1))
  · cases step with
    | other notOurs rules _ =>
      have cannot : ExternalCannotSign dep.isOffCurve dep.isProgPda dep.userSigns v := .inl ⟨only.1, only.2.1⟩
      cases get : c.accts v with
      | none =>
        refine absurd init.2.1 ?_
        simp only [Chain.acctOrEmpty, get]
        decide
      | some a =>
        have here : c.acctOrEmpty v = a := by simp only [Chain.acctOrEmpty, get]
        rw [here] at init funded free open_ own plain ⊢
        have positive : ∀ n : UInt64, a.lamports.toNat ≤ n.toNat → n ≠ 0 := by
          intro n more zero
          rw [zero] at more
          exact funded (UInt64.toNat_inj.mp (Nat.le_zero.mp more))
        by_cases token : p = splTokenProgId
        · obtain ⟨signers, valid, rule⟩ := rules.splTokenRule token
          have noKey (signed : Authorizes c.acctOrEmpty signers a.splOwner) : False := by
            rw [own] at signed
            rcases signed with signed | multisig
            · exact valid _ signed cannot
            · rw [here] at multisig
              exact absurd (init.2.1.symm.trans multisig.2) (by decide)
          rcases (here ▸ rule v).account init with ⟨a', after, kept⟩ | signed | ⟨set, -⟩ | ⟨set, -⟩ | system | burnt
          · have now : c'.acctOrEmpty v = a' := by simp only [Chain.acctOrEmpty, after]
            rw [now]
            exact ⟨⟨fun _ => kept.still, kept.mint, kept.owner, kept.delegateOpt, kept.closeOpt, kept.native,
              fun _ => positive _ kept.lamports⟩, kept.amount.resolve_right fun native => native.1 plain⟩
          · exact (noKey signed).elim
          · exact absurd free set
          · exact absurd open_ set
          · exact absurd (own.symm.trans system) only.2.2.2.1
          · exact absurd (own.symm.trans burnt) only.2.2.2.2
        · obtain ⟨lamports, more, after⟩ := rules.ownerRule v a get (by rw [init.1]; exact Ne.symm token)
          have now : c'.acctOrEmpty v = { a with lamports := lamports } := by simp only [Chain.acctOrEmpty, after]
          rw [now]
          exact ⟨⟨id, rfl, rfl, rfl, rfl, rfl, fun _ => positive _ more⟩, Nat.le_refl _⟩

/-! ### A call that books its money -/

/-- From the sentence of an operation. -/
theorem booked_of {pid x v : Pubkey} {c c' : Chain} {mine : List Pubkey} (once : mine.Nodup)
    (money : MoneyBooked pid x v mine c c') (same : SameVault (c.acctOrEmpty v) (c'.acctOrEmpty v)) :
    Booked pid x v c c' :=
  ⟨same, .inl ⟨mine, once, money⟩⟩

theorem Booked.covers {pid x v : Pubkey} {c c' : Chain} (booked : Booked pid x v c c') (old : VaultCovers c pid x v) :
    VaultCovers c' pid x v := by
  obtain ⟨-, ⟨mine, once, money, others⟩ | ⟨owed, more⟩⟩ := booked
  rotate_left
  · exact covers_same old owed more
  intro ks distinct
  have rest : ((ks.filter (¬ · ∈ mine)).map (owedBy c' pid x)).sum ≤
      ((ks.filter (¬ · ∈ mine)).map (owedBy c pid x)).sum :=
    sum_le _ fun k member => Nat.le_of_eq (others k (by simpa using (List.mem_filter.mp member).2))
  have all := old (mine ++ ks.filter (¬ · ∈ mine)) (List.nodup_append.mpr ⟨once, distinct.filter _,
    fun k hk y hy e => absurd (e ▸ hk) (by simpa using (List.mem_filter.mp hy).2)⟩)
  have own := sum_sub (owedBy c' pid x) (distinct.filter (· ∈ mine)) (r := mine)
    fun k member => by simpa using (List.mem_filter.mp member).2
  have cut := sum_split (owedBy c' pid x) (· ∈ mine) ks
  simp only [owedByAll, List.map_append, List.sum_append] at *
  omega

/-- The accounts that a call changes are no new DEX. -/
theorem news_of {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    {keys : List Pubkey} (only : d.OnlyChanges keys)
    (each : ∀ k ∈ keys, DexOf d.committed d.pid k → DexOf d.c d.pid k) :
    ∀ x, DexOf d.committed d.pid x → DexOf d.c d.pid x := by
  intro x is
  by_cases member : x ∈ keys
  · exact each x member is
  · unfold DexOf at is ⊢
    rwa [only x member] at is

theorem moneyStep_booked {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {dep : Deployment}
    (d : Attempt entry op n) (ok : d.ok) (step : Step d.pid d.c d.committed) (numbered : Numbered d.c d.pid)
    (pid : d.pid = dep.progId)
    (clean : ∀ k, (d.committed.acctOrEmpty k).lamports = 0 →
      SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k) ∨
      (d.committed.acctOrEmpty k).data.size = 0 ∨ (d.committed.acctOrEmpty k).data.size = 165)
    (news : ∀ x, DexOf d.committed d.pid x → DexOf d.c d.pid x)
    (booked : ∀ x, DexOf d.c d.pid x → OnlyItSigns dep (vaultOf d.c x) → Safe d.c d.pid x →
      Booked d.pid x (vaultOf d.c x) d.c d.after) : MoneyStep dep d.c d.committed := by
  suffices both : ∀ x, DexOf d.c d.pid x → OnlyItSigns dep (vaultOf d.c x) → Safe d.c d.pid x →
      Safe d.committed d.pid x ∧ Booked d.pid x (vaultOf d.c x) d.c d.committed by
    exact ⟨fun x was only old => pid ▸ (both x (pid ▸ was) only (pid ▸ old)).1,
      fun x is new => absurd (news x (pid ▸ is)) (pid ▸ new),
      fun x is new => absurd (news x (pid ▸ is)) (pid ▸ new),
      fun x was only old => pid ▸ (both x (pid ▸ was) only (pid ▸ old)).2,
      fun x is new => absurd (news x (pid ▸ is)) (pid ▸ new)⟩
  intro x was only old
  have money := booked x was only old
  generalize vaultIs : vaultOf d.c x = v at money
  have same : SameVault (d.c.acctOrEmpty v) (d.after.acctOrEmpty v) := money.1
  have either : ∀ k, d.after.acctOrEmpty k = d.committed.acctOrEmpty k ∨
      (d.after.acctOrEmpty k).lamports = 0 ∧ (d.after.acctOrEmpty k).data.size = 0 ∧
        ((d.committed.acctOrEmpty k).data.size = 0 ∨ (d.committed.acctOrEmpty k).data.size = 165) := by
    intro k
    rw [d.after_eq ok]
    refine (removed d.c d.committed k).imp id fun gone => ⟨gone.1, gone.2.1, ?_⟩
    exact (clean k gone.2.2.1).resolve_left gone.2.2.2
  have funded : (d.after.acctOrEmpty v).lamports ≠ 0 := same.funded (vaultIs ▸ old.2.1)
  have vault : d.committed.acctOrEmpty v = d.after.acctOrEmpty v :=
    ((either v).resolve_right fun gone => funded gone.1).symm
  have owed : ∀ k, owedBy d.committed d.pid x k = owedBy d.after d.pid x k := by
    intro k
    rcases either k with eq | ⟨-, none_, empty⟩
    · exact owedBy_same eq.symm
    · rw [owedBy_size (by rcases empty with e | e <;> rw [e] <;> decide)
        (by rcases empty with e | e <;> rw [e] <;> decide),
        owedBy_size (by rw [none_]; decide) (by rw [none_]; decide)]
  have held : tokens d.committed v = tokens d.after v := by
    unfold tokens
    rw [vault]
  refine ⟨safe_of step numbered was old (by rw [vaultIs, vault]; exact same) ?_, ?_⟩
  · rw [vaultIs]
    exact covers_same (money.covers (vaultIs ▸ old.2.2)) owed (Nat.le_of_eq held.symm)
  · refine ⟨vault ▸ same, money.2.imp (fun ⟨mine, once, gained, others⟩ => ⟨mine, once, ?_, fun k out => ?_⟩)
      fun ⟨still, more⟩ => ⟨fun k => (owed k).trans (still k), held ▸ more⟩⟩
    · unfold owedByAll at gained ⊢
      rw [held, List.map_congr_left fun k _ => owed k]
      exact gained
    · exact (owed k).trans (others k out)

/-! ### The history -/

/-- What one operation shows about the vaults, for every call of it in a reached chain. -/
def OpMoney (op : UInt8) : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId → (∀ dex, Positions.Sane c dep.progId dex) →
  Money dep c → byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
  Step dep.progId c c' → MoneyStep dep c c'

/-- How the owner of a handler proves `OpMoney`: about its own attempts. No signer of a call is a vault that only the
    program signs for. -/
theorem opMoney_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (dep : Deployment) (d : Attempt run op 0), d.ok → d.pid = dep.progId →
      Reached Percolator.Core.program dep d.c → Numbered d.c d.pid → (∀ dex, Positions.Sane d.c d.pid dex) →
      (∀ v, OnlyItSigns dep v → v ∉ d.sg) → Money dep d.c → Step d.pid d.c d.committed →
      MoneyStep dep d.c d.committed) : OpMoney op := by
  intro dep c c' metas sg data calls reached numbered sane money byte step history
  have entry : dep.entrypoint = Percolator.Core.program := reached.1
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have long := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).1
  cases step with
  | ours policy signed _ unlinked done recorded accepted =>
    rename_i cpi linked returns post _
    let d : Attempt run op 0 :=
      ⟨c, dep.progId, sg, data, metas, cpi, linked, returns, Nat.zero_le _, bounds, ⟨long, byte⟩, policy, unlinked⟩
    have ok : d.ok := ⟨post, (routed _ _ _ _ _ d.start d.fits rfl long byte).symm.trans (entry ▸ done), accepted⟩
    have after : d.committed = commitIx c metas sg post := by
      unfold Attempt.committed
      rw [d.result_of_run ((routed _ _ _ _ _ d.start d.fits rfl long byte).symm.trans (entry ▸ done))
        accepted]
    have absent : ∀ v, OnlyItSigns dep v → v ∉ sg := by
      intro v only inside
      rcases signed v inside with ⟨-, onCurve⟩ | ⟨signs, -⟩
      · exact onCurve only.1
      · exact only.2.2.1 signs
    have result := each dep d ok rfl reached numbered sane absent money (after ▸ history)
    rw [after] at result
    exact result

/-- What one step of any kind does with the money. -/
theorem money_entry (ops : OpsStep) (each : ∀ op, OpMoney op) {dep : Deployment} {a b : Chain} {e : TxEntry}
    (start : Reached Percolator.Core.program dep a) (money : Money dep a) (one : EntryStep dep a e b) :
    Step dep.progId a b ∧ MoneyStep dep a b := by
  have numbered := reached_numbered ops start
  have sane := (reached_sane ops start).2
  have ours : dep.progId ≠ Pubkey.zero := start.2.1
  cases e with
  | ours metas sg data calls =>
    have step := (ops dep a b metas sg data calls start numbered sane one).1
    exact ⟨step, each _ dep a b metas sg data calls start numbered sane money rfl one step⟩
  | other p => exact ⟨other_step ours one, moneyStep_other ours numbered one⟩

theorem money_reached (ops : OpsStep) (each : ∀ op, OpMoney op) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) : Money dep c := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  have start : Reached Percolator.Core.program dep c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  have money : Money dep c₀ := ⟨fun d is => absurd is.1 (fresh.unowned d), fun d _ is => absurd is.1 (fresh.unowned d),
    fun d is => absurd is.1 (fresh.unowned d)⟩
  clear entry ne fresh
  induction path with
  | nil => exact money
  | @entry a b _ e rest one _ ih =>
    have numbered := reached_numbered ops start
    have sane := (reached_sane ops start).2
    have ours : dep.progId ≠ Pubkey.zero := start.2.1
    have both := money_entry ops each start money one
    refine ih ?_ (money_step money both.1 numbered both.2)
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩
  | @reap a _ _ _ ih =>
    have numbered := reached_numbered ops start
    have ours : dep.progId ≠ Pubkey.zero := start.2.1
    have sane := (reached_sane ops start).2
    refine ih ?_ (money_step money (step_reap ours) numbered (moneyStep_reap ours numbered sane))
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩
  | @time a b _ _ slot accts _ ih =>
    have numbered := reached_numbered ops start
    refine ih ?_ (money_step money (step_time accts) numbered (moneyStep_time numbered accts))
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.time slot accts (.nil _))⟩

end Percolator.Core.Proofs.Never
