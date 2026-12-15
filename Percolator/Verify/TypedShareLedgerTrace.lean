import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Hygiene

/-!
# Share-ledger accounting over compiled chain transactions

The compiled step relations below contain executions and Agave external steps only.
They contain no share equations, receipt enumeration certificates, or invariant
preservation hypotheses. Receipt enumeration includes every program-owned receipt
with the correct size, magic, and pool binding. The dead-share slack is an explicit
parameter. It is zero before bootstrap. The first deposit sets it to pre-deposit
NAV + DEAD_INS_SHARES (exactly 1000 at zero NAV), and every later transaction
keeps it immutable. DeadPhase records admissibility, not the bootstrap history.

The accounting and enumeration lemmas are separate from the compiled step relation.
This module proves complete receipt enumeration across arbitrary compiled traces,
and full ledger preservation for external/frame and reverted transactions. Successful
handler-to-ledger refinement is still required before claiming trace preservation
for arbitrary successful dispatches or closing issue #112.

Both invariants require a live serialized pool or vault, in addition to complete
receipt enumeration. In particular, an uninitialized receipt buffer cannot serve
as the tracked pool. CPI policy alone still leaves self-invocation unconstrained,
so successful handler refinement also needs to establish that CPI targets are
external, or use a policy that constrains self-invocation.
-/

namespace Percolator.Verify.TypedShareLedgerTrace

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule Percolator.PercolatorVault

theorem sumMap_congr {keys : List Pubkey} {f g : Pubkey → Nat}
    (h : ∀ x ∈ keys, g x = f x) : (keys.map g).sum = (keys.map f).sum := by
  induction keys with
  | nil => rfl
  | cons a keys ih =>
    have ha : g a = f a := h a (List.mem_cons_self)
    have hs : (keys.map g).sum = (keys.map f).sum :=
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons]
    rw [ha, hs]

theorem sumMap_replace {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    (hnd : keys.Nodup) (hk : k ∈ keys) (h : ∀ x ∈ keys, x ≠ k → g x = f x) :
    (keys.map g).sum + f k = (keys.map f).sum + g k := by
  induction keys with
  | nil => cases hk
  | cons a keys ih =>
    by_cases hak : a = k
    · subst hak
      have hnd' : keys.Nodup := (List.nodup_cons.mp hnd).2
      have hna : a ∉ keys := (List.nodup_cons.mp hnd).1
      have hs : (keys.map g).sum = (keys.map f).sum :=
        sumMap_congr (fun x hx => h x (List.mem_cons_of_mem a hx) (fun hxka => hna (hxka ▸ hx)))
      simp only [List.map_cons, List.sum_cons]
      rw [hs]
      omega
    · have hnd' : keys.Nodup := (List.nodup_cons.mp hnd).2
      have hmem : k ∈ keys := by
        cases List.mem_cons.mp hk with
        | inl hhead => exact absurd hhead (fun hkk => hak hkk.symm)
        | inr htail => exact htail
      have hih := ih hnd' hmem (fun x hx hxk => h x (List.mem_cons_of_mem a hx) hxk)
      have ha : g a = f a := h a (List.mem_cons_self) hak
      simp only [List.map_cons, List.sum_cons]
      omega

theorem le_sumMap_of_mem {keys : List Pubkey} {f : Pubkey → Nat} {k : Pubkey}
    (hk : k ∈ keys) : f k ≤ (keys.map f).sum := by
  revert hk
  induction keys with
  | nil =>
    intro hk
    cases hk
  | cons a keys ih =>
    intro hk
    cases List.mem_cons.mp hk with
    | inl hhead =>
      subst hhead
      simp only [List.map_cons, List.sum_cons]
      omega
    | inr htail =>
      have hle := ih htail
      simp only [List.map_cons, List.sum_cons]
      omega

theorem sumMap_split {a b : List Pubkey} {f : Pubkey → Nat} {k : Pubkey} :
    ((a ++ k :: b).map f).sum = (a.map f).sum + f k + (b.map f).sum := by
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

/-- Insurance pool `totalShares` word read from its serialized account. -/
def insTotalShares (c : Chain) (pool : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pool).data InsPoolOff.totalShares.toNat).toNat

/-- Insurance pool `withdrawDelaySlots` word read from its serialized account. -/
def insDelayOf (c : Chain) (pool : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pool).data InsPoolOff.withdrawDelaySlots.toNat).toNat

/-- Insurance receipt `shares` word read from its serialized account. -/
def insSharesOf (c : Chain) (k : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty k).data InsRecOff.shares.toNat).toNat

/-- Insurance receipt `pendingWithdrawShares` word from its serialized account. -/
def insPendingOf (c : Chain) (k : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty k).data InsRecOff.pendingWithdrawShares.toNat).toNat

/-- Sum of `shares` over the live receipt keys of one insurance pool. -/
def insSharesSum (c : Chain) (keys : List Pubkey) : Nat :=
  (keys.map (insSharesOf c)).sum

/-- Sum of `pendingWithdrawShares` over the live receipt keys of one pool. -/
def insPendingSum (c : Chain) (keys : List Pubkey) : Nat :=
  (keys.map (insPendingOf c)).sum

/-- Vault `totalShares` word read from its serialized account. -/
def vaultTotalShares (c : Chain) (vault : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.totalShares.toNat).toNat

/-- Vault `totalPendingShares` word read from its serialized account. -/
def vaultTotalPendingShares (c : Chain) (vault : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat).toNat

/-- Vault receipt `shares` word read from its serialized account. -/
def vaultSharesOf (c : Chain) (k : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty k).data PvRecOff.shares.toNat).toNat

/-- Vault receipt `pendingWithdrawShares` word from its serialized account. -/
def vaultPendingOf (c : Chain) (k : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty k).data PvRecOff.pendingWithdrawShares.toNat).toNat

/-- Sum of `shares` over the live receipt keys of one vault. -/
def vaultSharesSum (c : Chain) (keys : List Pubkey) : Nat :=
  (keys.map (vaultSharesOf c)).sum

/-- Sum of `pendingWithdrawShares` over the live receipt keys of one vault. -/
def vaultPendingSum (c : Chain) (keys : List Pubkey) : Nat :=
  (keys.map (vaultPendingOf c)).sum

/-- Serialized receipt identity. Lamports do not determine whether a receipt is live. -/
structure ReceiptLayout where
  size : Nat
  magic : UInt32
  binding : Nat
  magic_ne_zero : magic ≠ 0

/-- All receipt accounts counted by the ledger, including receipts absent from transaction metas. -/
def isLiveReceiptFor (layout : ReceiptLayout) (progId pool : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  ∃ a, c.accts k = some a ∧ a.owner = progId ∧ a.data.size = layout.size ∧
    byteArrayReadU32 a.data 0 = layout.magic ∧ byteArrayReadPubkey a.data layout.binding = pool

def insReceiptLayout : ReceiptLayout :=
  ⟨InsRecOff.size.toNat, MAGIC_INS_RECPT, InsRecOff.pool.toNat, by decide⟩

def vaultReceiptLayout : ReceiptLayout :=
  ⟨PvRecOff.size.toNat, MAGIC_PVREC, PvRecOff.vault.toNat, by decide⟩

abbrev InsRecBound := isLiveReceiptFor insReceiptLayout
abbrev VaultRecBound := isLiveReceiptFor vaultReceiptLayout

/-- Sound and complete finite enumeration of live receipts. -/
structure ReceiptEnumeration (layout : ReceiptLayout) (progId pool : Pubkey)
    (keys : List Pubkey) (c : Chain) : Prop where
  nodup : keys.Nodup
  sound : ∀ k ∈ keys, isLiveReceiptFor layout progId pool c k
  complete : ∀ k, isLiveReceiptFor layout progId pool c k → k ∈ keys

/-- Structural identity of the tracked insurance pool. -/
def isLiveInsPool (progId : Pubkey) (c : Chain) (pool : Pubkey) : Prop :=
  ∃ a, c.accts pool = some a ∧ a.owner = progId ∧ a.data.size = InsPoolOff.size.toNat ∧
    byteArrayReadU32 a.data 0 = MAGIC_INS_POOL

/-- Structural identity of the tracked vault. -/
def isLiveVault (progId : Pubkey) (c : Chain) (vault : Pubkey) : Prop :=
  ∃ a, c.accts vault = some a ∧ a.owner = progId ∧ a.data.size = PvOff.size.toNat ∧
    byteArrayReadU32 a.data 0 = MAGIC_PVAULT

/-- A live pool and a live receipt occupy distinct accounts by their serialized sizes. -/
theorem isLiveInsPool.ne_receipt {progId pool rec bound : Pubkey} {c : Chain}
    (hp : isLiveInsPool progId c pool) (hr : InsRecBound progId bound c rec) : pool ≠ rec := by
  intro eq
  subst rec
  obtain ⟨a, ha, _, hs, _⟩ := hp
  obtain ⟨b, hb, _, ht, _, _⟩ := hr
  have hab : a = b := Option.some.inj (ha.symm.trans hb)
  subst b
  change a.data.size = 168 at hs
  change a.data.size = 136 at ht
  omega

/-- A live vault cannot be mistaken for any live vault receipt. -/
theorem isLiveVault.ne_receipt {progId vault rec bound : Pubkey} {c : Chain}
    (hp : isLiveVault progId c vault) (hr : VaultRecBound progId bound c rec) : vault ≠ rec := by
  intro eq
  subst rec
  obtain ⟨a, ha, _, hs, _⟩ := hp
  obtain ⟨b, hb, _, ht, _, _⟩ := hr
  have hab : a = b := Option.some.inj (ha.symm.trans hb)
  subst b
  have hsize : PvOff.size.toNat ≠ PvRecOff.size.toNat := by decide
  exact hsize (hs.symm.trans ht)

/-- Exact slack: virgin zero supply, or the fixed slack chosen by the first deposit. -/
def DeadPhase (minimum total dead : Nat) : Prop :=
  (dead = 0 ∧ total = 0) ∨ minimum ≤ dead

structure InsShareLedgerInv (progId pool : Pubkey) (keys : List Pubkey)
    (dead : Nat) (c : Chain) : Prop where
  receipts : ReceiptEnumeration insReceiptLayout progId pool keys c
  poolPresent : ∃ a, c.accts pool = some a
  poolOwned : (c.acctOrEmpty pool).owner = progId
  poolLive : isLiveInsPool progId c pool
  totalShares_eq : insTotalShares c pool = insSharesSum c keys + dead
  phase : DeadPhase DEAD_INS_SHARES.toNat (insTotalShares c pool) dead
  pending_le : ∀ k ∈ keys, insPendingOf c k ≤ insSharesOf c k
  pending_delay : ∀ k ∈ keys, insPendingOf c k ≠ 0 → insDelayOf c pool ≠ 0

/-- Queue coverage is an aggregate inequality over the complete receipt enumeration. -/
theorem InsShareLedgerInv.pendingSum_le_sharesSum {progId pool : Pubkey} {keys : List Pubkey}
    {dead : Nat} {c : Chain} (inv : InsShareLedgerInv progId pool keys dead c) :
    insPendingSum c keys ≤ insSharesSum c keys := by
  have bound := inv.pending_le
  clear inv
  unfold insPendingSum insSharesSum
  induction keys with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.le_refl]
  | cons k ks ih =>
    have head := bound k List.mem_cons_self
    have tail := ih (fun x hx => bound x (List.mem_cons_of_mem k hx))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Queued shares plus reserved dead shares are covered by serialized pool supply. -/
theorem InsShareLedgerInv.pendingSum_add_dead_le_total {progId pool : Pubkey} {keys : List Pubkey}
    {dead : Nat} {c : Chain} (inv : InsShareLedgerInv progId pool keys dead c) :
    insPendingSum c keys + dead ≤ insTotalShares c pool := by
  have bound := inv.pendingSum_le_sharesSum
  have total := inv.totalShares_eq
  omega

/-- Disabled withdrawal delays imply an empty aggregate queue. -/
theorem InsShareLedgerInv.pendingSum_eq_zero_of_no_delay {progId pool : Pubkey} {keys : List Pubkey}
    {dead : Nat} {c : Chain} (inv : InsShareLedgerInv progId pool keys dead c)
    (disabled : insDelayOf c pool = 0) : insPendingSum c keys = 0 := by
  have zero : ∀ k ∈ keys, insPendingOf c k = 0 := by
    intro k hk
    by_cases zero : insPendingOf c k = 0
    · exact zero
    · exact False.elim (inv.pending_delay k hk zero disabled)
  unfold insPendingSum
  rw [sumMap_congr (f := fun _ => 0) zero]
  clear inv zero
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, Nat.zero_add]
    exact ih

/-- A single receipt update changes the aggregate by exactly that receipt's delta.
The additive form avoids truncated natural subtraction and also covers another pool's receipt. -/
theorem insPendingSum_delta {c c' : Chain} {keys : List Pubkey} {rec : Pubkey}
    (nodup : keys.Nodup)
    (frame : ∀ k ∈ keys, k ≠ rec → insPendingOf c' k = insPendingOf c k) :
    insPendingSum c' keys + (if rec ∈ keys then insPendingOf c rec else 0) =
      insPendingSum c keys + (if rec ∈ keys then insPendingOf c' rec else 0) := by
  by_cases member : rec ∈ keys
  · simp only [ite_eq_left member]
    exact sumMap_replace nodup member frame
  · simp only [ite_eq_right member, Nat.add_zero]
    exact sumMap_congr (fun k hk => frame k hk (fun eq => member (eq ▸ hk)))

structure VaultShareLedgerInv (progId vault : Pubkey) (keys : List Pubkey)
    (dead : Nat) (c : Chain) : Prop where
  receipts : ReceiptEnumeration vaultReceiptLayout progId vault keys c
  vaultPresent : ∃ a, c.accts vault = some a
  vaultOwned : (c.acctOrEmpty vault).owner = progId
  vaultLive : isLiveVault progId c vault
  totalShares_eq : vaultTotalShares c vault = vaultSharesSum c keys + dead
  phase : DeadPhase DEAD_PV_SHARES.toNat (vaultTotalShares c vault) dead
  totalPendingShares_eq : vaultTotalPendingShares c vault = vaultPendingSum c keys
  pending_le : ∀ k ∈ keys, vaultPendingOf c k ≤ vaultSharesOf c k

/-- The first deposit fixes the slack from the pre-deposit NAV. -/
def deadAfterDeposit (minimum total nav dead : Nat) : Nat :=
  if total = 0 then nav + minimum else dead

theorem deadAfterDeposit_first (minimum nav : Nat) :
    deadAfterDeposit minimum 0 nav 0 = nav + minimum := rfl

theorem deadAfterDeposit_later {minimum total nav dead : Nat} (h : total ≠ 0) :
    deadAfterDeposit minimum total nav dead = dead := by
  simp only [deadAfterDeposit, h, ite_false]

theorem deadAfterDeposit_clean (minimum : Nat) : deadAfterDeposit minimum 0 0 0 = minimum := by
  simp [deadAfterDeposit]

/-- The imported policy constrains canonical calls and non-self external calls only.
    Agreement on those calls suffices, regardless of behavior on other self calls.
    Successful dispatch refinement must discharge the non-self premise before using
    the policy's owner-write frame rule. -/
theorem cpiPolicyAgave_of_external_agreement {progId : Pubkey} {h g : VerifyCpiHandler}
    (policy : CpiPolicyAgave progId h)
    (canonical : ∀ mem inv, (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) →
      g mem inv = h mem inv)
    (external : ∀ mem inv, ¬ isProgInv progId mem inv → g mem inv = h mem inv) :
    CpiPolicyAgave progId g := by
  constructor
  · intro mem inv hc
    rw [canonical mem inv hc]
    exact policy.1 mem inv hc
  · intro mem mem' inv hns hny hnp run
    have hr : h mem inv = (0, mem') := (external mem inv hnp).symm.trans run
    exact policy.2 mem mem' inv hns hny hnp hr

/-- Actual compiled transactions, including any opcode and atomic rollback.
    Bounds and the Agave CPI policy constrain the execution environment, not its outcome. -/
inductive InsCompiledStep (progId : Pubkey) : Chain → Chain → Prop where
  | execute (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi) :
      InsCompiledStep progId c
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi)
  | external {c c' : Chain} (ext : Pubkey) (hne : ext ≠ progId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
      InsCompiledStep progId c c'
  | frame {c c' : Chain} (accounts : c'.accts = c.accts) : InsCompiledStep progId c c'

inductive VaultCompiledStep (progId : Pubkey) : Chain → Chain → Prop where
  | execute (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi) :
      VaultCompiledStep progId c
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi)
  | external {c c' : Chain} (ext : Pubkey) (hne : ext ≠ progId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
      VaultCompiledStep progId c c'
  | frame {c c' : Chain} (accounts : c'.accts = c.accts) : VaultCompiledStep progId c c'

/-- Failed transactions discard every intermediate write. -/
theorem compiled_revert {dispatch : Ptr → SolanaM Unit} {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState}
    (run : dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId dispatch metas signers ix hCpi = c := by
  unfold executeChainTxnWithCpi
  dsimp only
  rw [run]

theorem ins_compiled_revert_preserves {progId pool : Pubkey} {keys : List Pubkey} {dead : Nat}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {error : UInt64} {post : SvmState}
    (run : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (h : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  rw [compiled_revert run]
  exact h

theorem vault_compiled_revert_preserves {progId vault : Pubkey} {keys : List Pubkey} {dead : Nat}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {error : UInt64} {post : SvmState}
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (h : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  rw [compiled_revert run]
  exact h

private theorem acctOrEmpty_of_some {c : Chain} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [h]

/-- A non-owner external instruction preserves the owner's data, permitting lamport credits. -/
theorem external_owned_data {progId ext k : Pubkey} {c c' : Chain}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (hne : ext ≠ progId) (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (own : (c.acctOrEmpty k).owner = progId) (existsAcct : ∃ a, c.accts k = some a) :
    (c'.acctOrEmpty k).owner = progId ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  obtain ⟨a, ha⟩ := existsAcct
  rw [acctOrEmpty_of_some ha] at own
  obtain ⟨lam, _, hpost⟩ := run.ownerRule k a ha (by simpa only [own] using hne.symm)
  rw [acctOrEmpty_of_some hpost, acctOrEmpty_of_some ha]
  exact ⟨own, rfl⟩

private theorem magic_zero_of_allZero {a : ChainAcct}
    (zero : ∀ i, i < a.data.size → byteArrayRead a.data i = 0) : byteArrayReadU32 a.data 0 = 0 := by
  have hb : ∀ j : Nat, byteArrayRead a.data j = 0 := fun j =>
    if hj : j < a.data.size then zero j hj else by
      unfold byteArrayRead
      simp [hj]
  unfold byteArrayReadU32
  rw [hb 0, hb 1, hb 2, hb 3]
  decide

/-- External instructions cannot introduce a forged live receipt by assigning its owner. -/
theorem external_liveReceipt_iff {layout : ReceiptLayout} {progId pool ext k : Pubkey} {c c' : Chain}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (hne : ext ≠ progId) (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
    isLiveReceiptFor layout progId pool c' k ↔ isLiveReceiptFor layout progId pool c k := by
  constructor
  · rintro ⟨a2, h2, ho2, hs2, hm2, hb2⟩
    have hmag : byteArrayReadU32 a2.data 0 ≠ 0 :=
      fun hz => layout.magic_ne_zero (hm2.symm.trans hz)
    cases h1 : c.accts k with
    | none =>
      exact (hmag (magic_zero_of_allZero
        (run.assignZeroInit progId k a2 hne.symm (Or.inl h1) h2 ho2))).elim
    | some a1 =>
      by_cases ho1 : a1.owner = progId
      · obtain ⟨lam, _, hpost⟩ := run.ownerRule k a1 h1 (by simpa only [ho1] using hne.symm)
        have heq := Option.some.inj (h2.symm.trans hpost)
        subst a2
        exact ⟨a1, h1, ho1, hs2, hm2, hb2⟩
      · exact (hmag (magic_zero_of_allZero
          (run.assignZeroInit progId k a2 hne.symm (Or.inr ⟨a1, h1, ho1⟩) h2 ho2))).elim
  · rintro ⟨a, ha, ho, hs, hm, hb⟩
    obtain ⟨lam, _, hpost⟩ := run.ownerRule k a ha (by simpa only [ho] using hne.symm)
    exact ⟨{ a with lamports := lam }, hpost, ho, hs, hm, hb⟩

/-- Completeness is preserved without restricting attention to the transaction account list. -/
theorem ReceiptEnumeration.external {layout : ReceiptLayout} {progId pool ext : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (h : ReceiptEnumeration layout progId pool keys c) (hne : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
    ReceiptEnumeration layout progId pool keys c' :=
  ⟨h.nodup, fun k hk => (external_liveReceipt_iff hne run).mpr (h.sound k hk),
    fun k hk => h.complete k ((external_liveReceipt_iff hne run).mp hk)⟩

theorem ins_external_preserves {progId pool ext : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} (hne : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (h : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead c' := by
  have hp := external_owned_data hne run h.poolOwned h.poolPresent
  obtain ⟨pa, hpa⟩ := h.poolPresent
  have hown : pa.owner = progId := (acctOrEmpty_of_some hpa) ▸ h.poolOwned
  obtain ⟨lam, _, hpost⟩ := run.ownerRule pool pa hpa (by simpa only [hown] using hne.symm)
  have hr : ∀ k ∈ keys, (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    intro k hk
    obtain ⟨a, ha, ho, _, _, _⟩ := h.receipts.sound k hk
    exact (external_owned_data hne run (by simpa only [acctOrEmpty_of_some ha] using ho) ⟨a, ha⟩).2
  have ht : insTotalShares c' pool = insTotalShares c pool :=
    congrArg (fun data => (byteArrayReadU64 data InsPoolOff.totalShares.toNat).toNat) hp.2
  have hd : insDelayOf c' pool = insDelayOf c pool :=
    congrArg (fun data => (byteArrayReadU64 data InsPoolOff.withdrawDelaySlots.toNat).toNat) hp.2
  have hs : ∀ k ∈ keys, insSharesOf c' k = insSharesOf c k :=
    fun k hk => congrArg (fun data => (byteArrayReadU64 data InsRecOff.shares.toNat).toNat) (hr k hk)
  have hq : ∀ k ∈ keys, insPendingOf c' k = insPendingOf c k :=
    fun k hk => congrArg (fun data => (byteArrayReadU64 data InsRecOff.pendingWithdrawShares.toNat).toNat)
      (hr k hk)
  have hsum : insSharesSum c' keys = insSharesSum c keys := sumMap_congr hs
  refine ⟨h.receipts.external hne run, ⟨_, hpost⟩, hp.1, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, ho, hs, hm⟩ := h.poolLive
    obtain ⟨lam, _, hnew⟩ := run.ownerRule pool a ha (by simpa only [ho] using hne.symm)
    exact ⟨{ a with lamports := lam }, hnew, ho, hs, hm⟩
  · rw [ht, hsum]
    exact h.totalShares_eq
  · rw [ht]
    exact h.phase
  · intro k hk
    rw [hq k hk, hs k hk]
    exact h.pending_le k hk
  · intro k hk hn
    rw [hd]
    exact h.pending_delay k hk ((hq k hk) ▸ hn)

theorem vault_external_preserves {progId vault ext : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} (hne : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (h : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have hp := external_owned_data hne run h.vaultOwned h.vaultPresent
  obtain ⟨pa, hpa⟩ := h.vaultPresent
  have hown : pa.owner = progId := (acctOrEmpty_of_some hpa) ▸ h.vaultOwned
  obtain ⟨lam, _, hpost⟩ := run.ownerRule vault pa hpa (by simpa only [hown] using hne.symm)
  have hr : ∀ k ∈ keys, (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    intro k hk
    obtain ⟨a, ha, ho, _, _, _⟩ := h.receipts.sound k hk
    exact (external_owned_data hne run (by simpa only [acctOrEmpty_of_some ha] using ho) ⟨a, ha⟩).2
  have ht : vaultTotalShares c' vault = vaultTotalShares c vault :=
    congrArg (fun data => (byteArrayReadU64 data PvOff.totalShares.toNat).toNat) hp.2
  have htp : vaultTotalPendingShares c' vault = vaultTotalPendingShares c vault :=
    congrArg (fun data => (byteArrayReadU64 data PvOff.totalPendingShares.toNat).toNat) hp.2
  have hs : ∀ k ∈ keys, vaultSharesOf c' k = vaultSharesOf c k :=
    fun k hk => congrArg (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat) (hr k hk)
  have hq : ∀ k ∈ keys, vaultPendingOf c' k = vaultPendingOf c k :=
    fun k hk => congrArg (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
      (hr k hk)
  have hsum : vaultSharesSum c' keys = vaultSharesSum c keys := sumMap_congr hs
  have hpsum : vaultPendingSum c' keys = vaultPendingSum c keys := sumMap_congr hq
  refine ⟨h.receipts.external hne run, ⟨_, hpost⟩, hp.1, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, ho, hs, hm⟩ := h.vaultLive
    obtain ⟨lam, _, hnew⟩ := run.ownerRule vault a ha (by simpa only [ho] using hne.symm)
    exact ⟨{ a with lamports := lam }, hnew, ho, hs, hm⟩
  · rw [ht, hsum]
    exact h.totalShares_eq
  · rw [ht]
    exact h.phase
  · rw [htp, hpsum]
    exact h.totalPendingShares_eq
  · intro k hk
    rw [hq k hk, hs k hk]
    exact h.pending_le k hk

/-- Fresh creation extends the complete enumeration, regardless of the current supply. -/
theorem ReceiptEnumeration.fresh {layout : ReceiptLayout} {progId pool k : Pubkey}
    {c c' : Chain} {keys : List Pubkey} (h : ReceiptEnumeration layout progId pool keys c)
    (fresh : k ∉ keys) (created : isLiveReceiptFor layout progId pool c' k)
    (others : ∀ x, x ≠ k →
      (isLiveReceiptFor layout progId pool c' x ↔ isLiveReceiptFor layout progId pool c x)) :
    ReceiptEnumeration layout progId pool (k :: keys) c' := by
  refine ⟨List.nodup_cons.mpr ⟨fresh, h.nodup⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact created
    · exact (others x (fun heq => fresh (heq ▸ hx))).mpr (h.sound x hx)
  · intro x hx
    by_cases heq : x = k
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (h.complete x ((others x heq).mp hx)))

/-- Top-ups preserve the same complete enumeration when receipt identity is unchanged. -/
theorem ReceiptEnumeration.topup {layout : ReceiptLayout} {progId pool : Pubkey}
    {c c' : Chain} {keys : List Pubkey} (h : ReceiptEnumeration layout progId pool keys c)
    (identity : ∀ x, isLiveReceiptFor layout progId pool c' x ↔ isLiveReceiptFor layout progId pool c x) :
    ReceiptEnumeration layout progId pool keys c' :=
  ⟨h.nodup, fun x hx => (identity x).mpr (h.sound x hx),
    fun x hx => h.complete x ((identity x).mp hx)⟩

theorem ins_frame_preserves {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (accounts : c'.accts = c.accts) (h : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead c' := by
  have he : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k := by
    intro k
    unfold Chain.acctOrEmpty
    rw [accounts]
  have hr : ∀ k, InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
    intro k
    unfold InsRecBound isLiveReceiptFor
    rw [accounts]
  have hs : insSharesOf c' = insSharesOf c := by
    funext k
    unfold insSharesOf
    rw [he]
  refine ⟨h.receipts.topup hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [accounts] using h.poolPresent
  · rw [he]
    exact h.poolOwned
  · simpa only [isLiveInsPool, accounts] using h.poolLive
  · simpa only [insTotalShares, insSharesSum, hs, he] using h.totalShares_eq
  · simpa only [insTotalShares, he] using h.phase
  · simpa only [insPendingOf, insSharesOf, he] using h.pending_le
  · simpa only [insPendingOf, insDelayOf, he] using h.pending_delay

theorem vault_frame_preserves {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (accounts : c'.accts = c.accts) (h : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have he : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k := by
    intro k
    unfold Chain.acctOrEmpty
    rw [accounts]
  have hr : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k := by
    intro k
    unfold VaultRecBound isLiveReceiptFor
    rw [accounts]
  have hs : vaultSharesOf c' = vaultSharesOf c := by
    funext k
    unfold vaultSharesOf
    rw [he]
  have hq : vaultPendingOf c' = vaultPendingOf c := by
    funext k
    unfold vaultPendingOf
    rw [he]
  refine ⟨h.receipts.topup hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [accounts] using h.vaultPresent
  · rw [he]
    exact h.vaultOwned
  · simpa only [isLiveVault, accounts] using h.vaultLive
  · simpa only [vaultTotalShares, vaultSharesSum, hs, he] using h.totalShares_eq
  · simpa only [vaultTotalShares, he] using h.phase
  · simpa only [vaultTotalPendingShares, vaultPendingSum, hq, he] using h.totalPendingShares_eq
  · simpa only [vaultPendingOf, vaultSharesOf, he] using h.pending_le

/-- Closure removes exactly the closed receipt, including the auto-close withdrawal case. -/
theorem ReceiptEnumeration.close {layout : ReceiptLayout} {progId pool k : Pubkey}
    {c c' : Chain} {keys : List Pubkey} (h : ReceiptEnumeration layout progId pool keys c)
    (closed : ¬ isLiveReceiptFor layout progId pool c' k)
    (others : ∀ x, x ≠ k →
      (isLiveReceiptFor layout progId pool c' x ↔ isLiveReceiptFor layout progId pool c x)) :
    ReceiptEnumeration layout progId pool (keys.filter (fun x => x != k)) c' := by
  refine ⟨h.nodup.filter _, ?_, ?_⟩
  · intro x hx
    obtain ⟨hm, hn⟩ := List.mem_filter.mp hx
    exact (others x (by simpa using hn)).mpr (h.sound x hm)
  · intro x hx
    have hn : x ≠ k := fun heq => closed (heq ▸ hx)
    exact List.mem_filter.mpr ⟨h.complete x ((others x hn).mp hx), by simpa using hn⟩

/-- Exact first-deposit slack from the compiled first-deposit formula. -/
theorem first_deposit_slack {minimum nav amount shares total : Nat}
    (amount_gt : minimum < amount) (minted : shares = amount - minimum)
    (supply : total = nav + amount) : total = shares + (nav + minimum) := by
  omega

/-- A new receipt at positive supply adds the same mint to both sides, with fixed slack. -/
theorem fresh_receipt_share_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total minted dead : Nat}
    (supply : total = (keys.map f).sum + dead)
    (created : g k = minted) (frame : ∀ x ∈ keys, g x = f x) :
    total + minted = ((k :: keys).map g).sum + dead := by
  have hs := sumMap_congr frame
  simp only [List.map_cons, List.sum_cons]
  omega

/-- A top-up adds the same mint once because the receipt enumeration has no duplicates. -/
theorem topup_share_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total minted dead : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum + dead)
    (changed : g k = f k + minted) (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total + minted = (keys.map g).sum + dead := by
  have hs := sumMap_replace nodup member frame
  omega

/-- A burn subtracts the same number from supply and the unique receipt, retaining exact slack. -/
theorem withdraw_share_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn dead : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum + dead) (covered : burn ≤ f k)
    (changed : g k = f k - burn) (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - burn = (keys.map g).sum + dead := by
  have hs := sumMap_replace nodup member frame
  have hk := le_sumMap_of_mem (f := f) member
  omega

def liveReceiptB (layout : ReceiptLayout) (progId pool : Pubkey) (c : Chain) (k : Pubkey) : Bool :=
  match c.accts k with
  | none => false
  | some a => a.owner == progId && a.data.size == layout.size &&
      byteArrayReadU32 a.data 0 == layout.magic && byteArrayReadPubkey a.data layout.binding == pool

theorem liveReceiptB_iff {layout : ReceiptLayout} {progId pool k : Pubkey} {c : Chain} :
    liveReceiptB layout progId pool c k = true ↔ isLiveReceiptFor layout progId pool c k := by
  unfold liveReceiptB isLiveReceiptFor
  cases c.accts k with
  | none => simp
  | some a => simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, exists_eq_left']
              exact ⟨fun ⟨⟨⟨ho, hs⟩, hm⟩, hb⟩ => ⟨ho, hs, hm, hb⟩,
                fun ⟨ho, hs, hm, hb⟩ => ⟨⟨⟨ho, hs⟩, hm⟩, hb⟩⟩

private def uniqueKeys : List Pubkey → List Pubkey
  | [] => []
  | k :: ks => if k ∈ ks then uniqueKeys ks else k :: uniqueKeys ks

private theorem mem_uniqueKeys {x : Pubkey} {keys : List Pubkey} : x ∈ uniqueKeys keys ↔ x ∈ keys := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    unfold uniqueKeys
    split
    · rename_i hk
      rw [ih]
      exact ⟨List.mem_cons_of_mem k, fun hx => by
        rcases List.mem_cons.mp hx with hx | hx
        · exact hx ▸ hk
        · exact hx⟩
    · simp only [List.mem_cons, ih]

private theorem nodup_uniqueKeys (keys : List Pubkey) : (uniqueKeys keys).Nodup := by
  induction keys with
  | nil => exact List.nodup_nil
  | cons k ks ih =>
    unfold uniqueKeys
    split
    · exact ih
    · rename_i hk
      exact List.nodup_cons.mpr ⟨fun hx => hk (mem_uniqueKeys.mp hx), ih⟩

/-- A computed receipt enumeration after an execution. No invariant occurs in this definition. -/
def compiledReceiptKeys (layout : ReceiptLayout) (progId pool : Pubkey) (keys : List Pubkey)
    (metas : List TxAccMeta) (post : Chain) : List Pubkey :=
  (uniqueKeys (keys ++ metas.map TxAccMeta.key)).filter (liveReceiptB layout progId pool post)

/-- Serialized commit cannot modify any account outside the transaction's writable keys. -/
theorem compiled_readOnly_eq {dispatch : Ptr → SolanaM Unit} {progId k : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (readonly : metaIsWritable metas k = false) :
    (executeChainTxnWithCpi c progId dispatch metas signers ix hCpi).accts k = c.accts k := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok u post =>
    cases u
    exact commitTx_readOnly_eq c metas signers post readonly

/-- Complete enumeration is preserved by every compiled transaction, including fresh creation,
    top-ups, close, auto-close, admin operations, and rollback. Only finite commit support is needed. -/
theorem ReceiptEnumeration.compiled {layout : ReceiptLayout} {progId pool : Pubkey} {c : Chain}
    {keys : List Pubkey} (h : ReceiptEnumeration layout progId pool keys c)
    (dispatch : Ptr → SolanaM Unit) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) :
    let post := executeChainTxnWithCpi c progId dispatch metas signers ix hCpi
    ReceiptEnumeration layout progId pool (compiledReceiptKeys layout progId pool keys metas post) post := by
  dsimp only
  refine ⟨(nodup_uniqueKeys _).filter _, ?_, ?_⟩
  · intro k hk
    exact liveReceiptB_iff.mp (List.mem_filter.mp hk).2
  · intro k hk
    apply List.mem_filter.mpr
    refine ⟨mem_uniqueKeys.mpr ?_, liveReceiptB_iff.mpr hk⟩
    by_cases hm : k ∈ metas.map TxAccMeta.key
    · exact List.mem_append_right _ hm
    · have ro : metaIsWritable metas k = false := by
        unfold metaIsWritable
        apply List.any_eq_false.mpr
        intro m hmem
        have hn : m.key ≠ k := fun heq => hm (List.mem_map.mpr ⟨m, hmem, heq⟩)
        simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
      have eq := compiled_readOnly_eq (dispatch := dispatch) (progId := progId)
        (c := c) (signers := signers) (ix := ix) (hCpi := hCpi) ro
      have hpre : isLiveReceiptFor layout progId pool c k := by
        unfold isLiveReceiptFor at hk ⊢
        rw [eq] at hk
        exact hk
      exact List.mem_append_left _ (h.complete k hpre)
theorem InsCompiledStep.receipts {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (step : InsCompiledStep progId c c') (h : ReceiptEnumeration insReceiptLayout progId pool keys c) :
    ∃ keys', ReceiptEnumeration insReceiptLayout progId pool keys' c' := by
  cases step with
  | execute metas signers ix hCpi _ _ =>
    exact ⟨_, h.compiled InsuranceModule.dispatch metas signers ix hCpi⟩
  | external ext hne isOffCurve isProgPda allowedSigners run =>
    exact ⟨keys, h.external hne run⟩
  | frame accounts =>
    refine ⟨keys, h.topup ?_⟩
    intro k
    unfold isLiveReceiptFor
    rw [accounts]

theorem VaultCompiledStep.receipts {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (step : VaultCompiledStep progId c c') (h : ReceiptEnumeration vaultReceiptLayout progId pool keys c) :
    ∃ keys', ReceiptEnumeration vaultReceiptLayout progId pool keys' c' := by
  cases step with
  | execute metas signers ix hCpi _ _ =>
    exact ⟨_, h.compiled PercolatorVault.dispatch metas signers ix hCpi⟩
  | external ext hne isOffCurve isProgPda allowedSigners run =>
    exact ⟨keys, h.external hne run⟩
  | frame accounts =>
    refine ⟨keys, h.topup ?_⟩
    intro k
    unfold isLiveReceiptFor
    rw [accounts]

inductive InsCompiledTrace (progId : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : InsCompiledTrace progId c c
  | snoc {c0 c1 c2 : Chain} : InsCompiledTrace progId c0 c1 → InsCompiledStep progId c1 c2 →
      InsCompiledTrace progId c0 c2

inductive VaultCompiledTrace (progId : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : VaultCompiledTrace progId c c
  | snoc {c0 c1 c2 : Chain} : VaultCompiledTrace progId c0 c1 → VaultCompiledStep progId c1 c2 →
      VaultCompiledTrace progId c0 c2

theorem ins_compiled_trace_complete {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (trace : InsCompiledTrace progId c c') (h : ReceiptEnumeration insReceiptLayout progId pool keys c) :
    ∃ keys', ReceiptEnumeration insReceiptLayout progId pool keys' c' := by
  induction trace with
  | refl => exact ⟨keys, h⟩
  | snoc _ step ih =>
    obtain ⟨ks, hks⟩ := ih
    exact step.receipts hks

theorem vault_compiled_trace_complete {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (trace : VaultCompiledTrace progId c c') (h : ReceiptEnumeration vaultReceiptLayout progId vault keys c) :
    ∃ keys', ReceiptEnumeration vaultReceiptLayout progId vault keys' c' := by
  induction trace with
  | refl => exact ⟨keys, h⟩
  | snoc _ step ih =>
    obtain ⟨ks, hks⟩ := ih
    exact step.receipts hks

theorem InsShareLedgerInv.dead_unique {progId pool : Pubkey} {keys : List Pubkey} {c : Chain}
    {dead dead' : Nat} (h : InsShareLedgerInv progId pool keys dead c)
    (h' : InsShareLedgerInv progId pool keys dead' c) : dead' = dead := by
  have ht := h.totalShares_eq
  have ht' := h'.totalShares_eq
  omega

/-- Complete duplicate-free receipt enumerations give the same sum, regardless of order. -/
theorem ReceiptEnumeration.sum_eq {layout : ReceiptLayout} {progId pool : Pubkey} {c : Chain}
    {keys keys' : List Pubkey} (a : ReceiptEnumeration layout progId pool keys c)
    (b : ReceiptEnumeration layout progId pool keys' c) (f : Pubkey → Nat) :
    (keys.map f).sum = (keys'.map f).sum := by
  have perm := (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr (fun k =>
    ⟨fun hk => b.complete k (a.sound k hk), fun hk => a.complete k (b.sound k hk)⟩)
  clear a b
  induction perm with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
  | swap x y xs =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The exact dead amount is unique even when the receipt lists use different orders. -/
theorem InsShareLedgerInv.dead_unique_keys {progId pool : Pubkey} {keys keys' : List Pubkey} {c : Chain}
    {dead dead' : Nat} (h : InsShareLedgerInv progId pool keys dead c)
    (h' : InsShareLedgerInv progId pool keys' dead' c) : dead' = dead := by
  have sums := h.receipts.sum_eq h'.receipts (insSharesOf c)
  have total := h.totalShares_eq
  have total' := h'.totalShares_eq
  change insSharesSum c keys = insSharesSum c keys' at sums
  omega

theorem VaultShareLedgerInv.dead_unique {progId vault : Pubkey} {keys : List Pubkey} {c : Chain}
    {dead dead' : Nat} (h : VaultShareLedgerInv progId vault keys dead c)
    (h' : VaultShareLedgerInv progId vault keys dead' c) : dead' = dead := by
  have ht := h.totalShares_eq
  have ht' := h'.totalShares_eq
  omega

private def w64 (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]
private def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
private def pubBytes (k : Pubkey) : ByteArray := w64 k.w0 ++ w64 k.w1 ++ w64 k.w2 ++ w64 k.w3
def wk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def wa (key owner : Pubkey) (data : ByteArray := .empty) (executable := false) : ChainAcct :=
  ⟨key, owner, 10000000, data, executable⟩
private def wchain (accounts : List ChainAcct) : Chain where
  accts := fun k => accounts.find? (fun a => a.key == k)
  keysConsistent := by
    intro k a ha
    have h := List.find?_some ha
    simpa only [beq_iff_eq] using h
private def tokenData (mint owner : Pubkey) (amount : UInt64) : ByteArray :=
  pubBytes mint ++ pubBytes owner ++ w64 amount ++ zeros 36 ++ ByteArray.mk #[1] ++ zeros 56
private def mintData : ByteArray := zeros 44 ++ ByteArray.mk #[6, 1] ++ zeros 36
def insuranceInitial : Chain := wchain [
  wa (wk 201) (wk 203)
    (w64 MAGIC_INS_POOL.toUInt64 ++ w64 0 ++ w64 0 ++ pubBytes (wk 204) ++
      pubBytes (wk 205) ++ pubBytes (wk 206) ++ pubBytes (wk 208) ++ w64 100 ++ w64 0),
  wa (wk 202) (wk 203) (zeros 136),
  wa (wk 207) (wk 204),
  wa (wk 205) (wk 204)
    (w64 MAGIC_DEX.toUInt64 ++ pubBytes (wk 208) ++ pubBytes (wk 210) ++ zeros 64),
  wa (wk 206) (wk 204) (w64 MAGIC_MARKET.toUInt64 ++ w64 0 ++ pubBytes (wk 205) ++ zeros 320 ++
      pubBytes (wk 201) ++ zeros 64),
  wa (wk 209) splTokenProgId (tokenData (wk 208) (wk 207) 100000),
  wa (wk 208) splTokenProgId mintData,
  wa (wk 210) splTokenProgId (tokenData (wk 208) (wk 210) 0),
  wa splTokenProgId (wk 999) .empty true,
  wa (wk 204) (wk 999) .empty true]
def insuranceMetas : List TxAccMeta :=
  [⟨wk 201, true⟩, ⟨wk 202, true⟩, ⟨wk 207, false⟩, ⟨wk 205, true⟩,
    ⟨wk 206, true⟩, ⟨wk 209, true⟩, ⟨wk 208, false⟩, ⟨wk 210, true⟩,
    ⟨splTokenProgId, false⟩, ⟨wk 204, false⟩]
def depositIx : ByteArray := ByteArray.mk #[1] ++ w64 100000
private instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSplTokenV1Inv mem inv) := by
  unfold isSplTokenV1Inv
  infer_instance
private instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSystemProgInv mem inv) := by
  unfold isSystemProgInv
  infer_instance
private def canonicalCpi (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  decide (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv)
private def externalIdentityCpi : VerifyCpiHandler := fun mem inv =>
  if canonicalCpi mem inv then defaultCpiHandler mem inv else (0, mem)
private theorem externalIdentityCpi_policy (progId : Pubkey) : CpiPolicyAgave progId externalIdentityCpi := by
  apply cpiPolicy_implies_cpiPolicyAgave
  constructor
  · intro mem inv h
    simp only [externalIdentityCpi, canonicalCpi, decide_eq_true h, ite_true]
  · intro mem mem' inv hns hny _ run
    have hn : ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := not_or.mpr ⟨hns, hny⟩
    simp only [externalIdentityCpi, canonicalCpi, decide_eq_false hn, Bool.false_eq_true, ite_false] at run
    have hm := (Prod.mk.inj run).2
    subst mem'
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl⟩
private def insuranceAfter : Chain := executeChainTxnWithCpi insuranceInitial (wk 203)
  InsuranceModule.dispatch insuranceMetas [wk 202, wk 207] depositIx externalIdentityCpi
private def vaultInitial : Chain := wchain [
  wa (wk 301) (wk 303)
    (w64 (MAGIC_PVAULT.toUInt64 + ((1 : UInt64) <<< 40)) ++ pubBytes (wk 304) ++ pubBytes (wk 305) ++
      pubBytes (wk 306) ++ pubBytes (wk 312) ++ w64 0 ++ w64 0 ++ w64 0 ++ w64 1000000 ++
      pubBytes (wk 311) ++ zeros 64 ++ w64 100 ++ zeros 32),
  wa (wk 302) (wk 303) (zeros 152),
  wa (wk 307) (wk 304),
  wa (wk 309) splTokenProgId (tokenData (wk 308) (wk 307) 1000000),
  wa (wk 305) (wk 304) (w64 MAGIC_DEX.toUInt64 ++ pubBytes (wk 308) ++ pubBytes (wk 310) ++ zeros 64),
  wa (wk 306) (wk 304)
    (w64 MAGIC_PORTFOLIO.toUInt64 ++ zeros 16 ++ pubBytes (wk 305) ++ pubBytes (wk 313) ++ zeros 888),
  wa (wk 308) splTokenProgId mintData,
  wa (wk 310) splTokenProgId (tokenData (wk 308) (wk 310) 0),
  wa (wk 312) splTokenProgId (tokenData (wk 308) (wk 313) 0),
  wa splTokenProgId (wk 999) .empty true,
  wa (wk 304) (wk 999) .empty true]
private def vaultMetas : List TxAccMeta :=
  [⟨wk 301, true⟩, ⟨wk 302, true⟩, ⟨wk 307, false⟩, ⟨wk 309, true⟩,
    ⟨wk 305, true⟩, ⟨wk 306, true⟩, ⟨wk 308, false⟩, ⟨wk 310, true⟩,
    ⟨splTokenProgId, false⟩, ⟨wk 304, false⟩]
private def vaultAfter : Chain := executeChainTxnWithCpi vaultInitial (wk 303)
  PercolatorVault.dispatch vaultMetas [wk 302, wk 307]
    (ByteArray.mk #[2] ++ w64 1000000) externalIdentityCpi

theorem insurance_bounds :
    AgaveTxBounds insuranceInitial insuranceMetas [wk 202, wk 207] depositIx := by
  unfold AgaveTxBounds
  decide +kernel

/-- The concrete insurance fixture is a live virgin pool with no live receipts. -/
theorem insurance_initial_ledger : InsShareLedgerInv (wk 203) (wk 201) [] 0 insuranceInitial := by
  have empty : ∀ k, ¬ InsRecBound (wk 203) (wk 201) insuranceInitial k := by
    intro k
    rintro ⟨a, lookup, owner, size, magic, _⟩
    have member := List.mem_of_find?_eq_some lookup
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h
    all_goals
      subst a
      revert owner size magic
      decide +kernel
  refine ⟨⟨List.nodup_nil, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    cases hk
  · intro k hk
    exact False.elim (empty k hk)
  · exact ⟨insuranceInitial.acctOrEmpty (wk 201), rfl⟩
  · decide +kernel
  · refine ⟨insuranceInitial.acctOrEmpty (wk 201), rfl, ?_, ?_, ?_⟩
    all_goals decide +kernel
  · decide +kernel
  · exact Or.inl ⟨rfl, by decide +kernel⟩
  · intro k hk
    cases hk
  · intro k hk
    cases hk

private theorem vault_bounds : AgaveTxBounds vaultInitial vaultMetas [wk 302, wk 307]
    (ByteArray.mk #[2] ++ w64 1000000) := by
  unfold AgaveTxBounds
  decide +kernel

/-- Successful compiled insurance deposit with a policy-compliant identity external callee.
    The insurance handler, serializer, and writable-account commit all execute concretely.
    This callback models an external callee and does not execute the Core token transfer. -/
theorem ins_compiled_deposit_witness : InsCompiledStep (wk 203) insuranceInitial insuranceAfter :=
  .execute insuranceInitial insuranceMetas [wk 202, wk 207] depositIx externalIdentityCpi
    insurance_bounds (externalIdentityCpi_policy _)

/-- The vault witness executes the real vault handler with the same explicit CPI abstraction. -/
theorem vault_compiled_deposit_witness : VaultCompiledStep (wk 303) vaultInitial vaultAfter :=
  .execute vaultInitial vaultMetas [wk 302, wk 307] (ByteArray.mk #[2] ++ w64 1000000)
    externalIdentityCpi vault_bounds (externalIdentityCpi_policy _)

private theorem insurance_deposit_readbacks :
    insTotalShares insuranceAfter (wk 201) = 100000 ∧
      insSharesOf insuranceAfter (wk 202) = 99000 ∧ insPendingOf insuranceAfter (wk 202) = 0 := by
  decide +kernel

private theorem vault_deposit_readbacks :
    vaultTotalShares vaultAfter (wk 301) = 1000000 ∧ vaultSharesOf vaultAfter (wk 302) = 999000 ∧
      vaultTotalPendingShares vaultAfter (wk 301) = 0 ∧ vaultPendingOf vaultAfter (wk 302) = 0 := by
  decide +kernel

/-- The ledger arithmetic is proved for an arbitrary chain `c`, so the kernel never re-reduces the
closed `insuranceAfter` term while checking the rewrites. -/
private theorem ins_share_ledger_of_readbacks (c : Chain)
    (ht : insTotalShares c (wk 201) = 100000) (hs : insSharesOf c (wk 202) = 99000)
    (hp : insPendingOf c (wk 202) = 0) :
    insTotalShares c (wk 201) = insSharesSum c [wk 202] + DEAD_INS_SHARES.toNat ∧
      insPendingSum c [wk 202] = 0 := by
  simp only [insSharesSum, insPendingSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [ht, hs, hp]
  decide

/-- Exact clean-first-deposit supply and pending readbacks, computed from the compiled insurance execution. -/
theorem ins_share_ledger_witness :
    insTotalShares insuranceAfter (wk 201) = insSharesSum insuranceAfter [wk 202] + DEAD_INS_SHARES.toNat ∧
      insPendingSum insuranceAfter [wk 202] = 0 := by
  obtain ⟨ht, hs, hp⟩ := insurance_deposit_readbacks
  exact ins_share_ledger_of_readbacks insuranceAfter ht hs hp

private theorem vault_share_ledger_of_readbacks (c : Chain)
    (ht : vaultTotalShares c (wk 301) = 1000000) (hs : vaultSharesOf c (wk 302) = 999000)
    (htp : vaultTotalPendingShares c (wk 301) = 0) (hp : vaultPendingOf c (wk 302) = 0) :
    vaultTotalShares c (wk 301) = vaultSharesSum c [wk 302] + DEAD_PV_SHARES.toNat ∧
      vaultTotalPendingShares c (wk 301) = vaultPendingSum c [wk 302] := by
  simp only [vaultSharesSum, vaultPendingSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [ht, hs, htp, hp]
  decide

/-- Exact clean-first-deposit supply and stored pending sum from the compiled vault execution. -/
theorem vault_share_ledger_witness :
    vaultTotalShares vaultAfter (wk 301) = vaultSharesSum vaultAfter [wk 302] + DEAD_PV_SHARES.toNat ∧
      vaultTotalPendingShares vaultAfter (wk 301) = vaultPendingSum vaultAfter [wk 302] := by
  obtain ⟨ht, hs, htp, hp⟩ := vault_deposit_readbacks
  exact vault_share_ledger_of_readbacks vaultAfter ht hs htp hp

end Percolator.Verify.TypedShareLedgerTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerTrace."
