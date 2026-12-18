/-
  Percolator.Verify.PromiseToken2022Trace: Token-2022 custody (`#180` / `#200`) along interleaved traces.
  PROVED here, under exactly the hypotheses written in each statement:
  * §1 Idle steps keep `Inv22` and `Frozen`: slot ticks, foreign programs, and Token-2022 issuer steps.
  * §2 Mint guard on the function the compiled `handleInitDex` runs (`requireCollateralMint`, strict mode):
    an accepted mint has no freeze authority and none of the 13 denied extensions at any reachable TLV entry.
  * §3 Exact committed balance delta (debit, credit, sum) of the compiled Token-2022 `TransferChecked` helpers.
  * §4 `Token2022Trace` embeds in `ProgramAgaveTrace` of the compiled `Core.dispatch`. Reverted transactions
    change nothing. §5 A concrete database satisfying `Inv22` and a non-trivial trace through the main theorem.
  ASSUMED (not proved in this file):
  * `Token2022HandlerPres w Scope`: per-`LiveOp` preservation of `Inv22` by SUCCESSFUL handler runs inside a
    caller-chosen `Scope`. `#180` proved it for its `Token2022CoreScope` in 13 files that `ca1d7ab` deleted.
    The §4 trace theorems hold only relative to it. With `Scope := False` it is trivial, as §5 uses it.
  * `IssuerRule`: the model of the external Token-2022 program on the vault token account. It has no
    permanent-delegate debit. §2 rejects that extension at `InitDex`, but the link is not derived here.
-/
import Percolator.Verify.AbstractToken2022VaultCpi
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.WitnessAuto
namespace Percolator.Verify.PromiseToken2022Trace
open LeanSVM LeanSVM.Verify LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType LeanSVM.Verify.Token2022Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractToken2022VaultCpi
/-- The global invariant with the vault held in a base (165-byte) Token-2022 account. -/
abbrev Inv22 (w : TypedWorld) (c : AccountDb) : Prop := TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey
/-- An external-program step of the Agave runtime, in the signer model of `w` (the vault PDA never signs). -/
abbrev ExtStep (w : TypedWorld) (ext : Pubkey) : AccountDb → AccountDb → Prop :=
  AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners
/-! ## 1. Idle steps -/
/-- The vault token account keeps its identity and authorities, and is never debited (freeze and thaw allowed). -/
def VaultKept (a a' : ChainAcct) : Prop :=
  a'.isInitToken2022Base165 ∧ a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
  a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splCloseAuthOpt = a.splCloseAuthOpt ∧ a.splAmount.toNat ≤ a'.splAmount.toNat
/-- MODEL of the external Token-2022 program on one token account: kept, unless its owner, a set delegate
    or a set close authority signed. -/
def IssuerRule (signers : List Pubkey) (a : ChainAcct) (post : Option ChainAcct) : Prop :=
  (∃ a', post = some a' ∧ VaultKept a a') ∨ a.splOwner ∈ signers ∨
  (a.splDelegateOpt ≠ 0 ∧ a.splDelegate ∈ signers) ∨ (a.splCloseAuthOpt ≠ 0 ∧ a.splCloseAuth ∈ signers)
/-- Steps that leave every account alone keep the invariant. -/
theorem tick_preserves {w : TypedWorld} {c c' : AccountDb} (same : c'.accts = c.accts) (inv : Inv22 w c) :
    Inv22 w c' ∧ w.Frozen c c' := by
  obtain ⟨dex, market, retired⟩ := AuthFrozen.refl w.progId w.dexKey c
  exact ⟨by simpa only [TypedChainGlobalInvAtFor, same] using inv,
    ⟨fun a h t => by simpa only [same] using dex a h t, fun k a h t l => by simpa only [same] using market k a h t l,
     fun k a h t => by simpa only [same] using retired k a h t⟩⟩
private theorem external_core {w : TypedWorld} {c c' : AccountDb} {ext : Pubkey} (ne : ext ≠ w.progId)
    (run : ExtStep w ext c c') (inv : Inv22 w c)
    (vault : ∀ vA, c.accts w.vaultKey = some vA → vA.isInitToken2022Base165 → vA.splOwner = w.vaultKey →
      vA.splDelegateOpt = 0 → vA.splCloseAuthOpt = 0 → ∃ vA', c'.accts w.vaultKey = some vA' ∧ VaultKept vA vA') :
    Inv22 w c' ∧ w.Frozen c c' := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hCls, hBack, hMk, hPf⟩ := inv
  obtain ⟨lamD, _, hD'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne run hD hDl.1
  obtain ⟨vA', hV', hVi', hMint', hOwn', hDel', hCls', hAmt⟩ :=
    vault vA hV ((isCollateralTokenFor_2022_iff vA).mp hVi) hOwn hDel hCls
  refine ⟨⟨{ dA with lamports := lamD }, vA', hD', hDl, hVk, hBk, hV', (isCollateralTokenFor_2022_iff vA').mpr hVi',
    hMint'.trans hMint, hOwn'.trans hOwn, hDel'.trans hDel, hCls'.trans hCls, Nat.le_trans hBack hAmt,
    fun k a2 h2 hl hd => ?_, fun k a2 h2 hl hd => ?_⟩,
    ⟨fun _ h _ => Option.some.inj (hD.symm.trans h) ▸ ⟨_, hD', hDl, rfl, rfl⟩,
     fun k a h hl hd => let ⟨_, _, h'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne run h hl.1
       ⟨_, h', Or.inl ⟨hl, hd, rfl⟩⟩,
     fun k a h hr => let ⟨_, _, h'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne run h hr.1
       ⟨_, h', hr⟩⟩⟩
  · obtain ⟨a1, _, h1, _, rfl⟩ := ext_backtrack ne run h2 hl.1 fun h => absurd (hl.2.2.symm.trans h) (by decide)
    exact hMk k a1 h1 hl hd
  · obtain ⟨a1, _, h1, _, rfl⟩ := ext_backtrack ne run h2 hl.1 fun h => absurd (hl.2.2.symm.trans h) (by decide)
    exact hPf k a1 h1 hl hd
/-- A foreign program (neither Core nor Token-2022) cannot touch Token-2022 custody: Agave owner rule. -/
theorem foreign_preserves {w : TypedWorld} {c c' : AccountDb} {ext : Pubkey} (ne : ext ≠ w.progId)
    (ne22 : ext ≠ splToken2022ProgId) (run : ExtStep w ext c c') (inv : Inv22 w c) : Inv22 w c' ∧ w.Frozen c c' :=
  external_core ne run inv fun vA hV hVi _ _ _ =>
    let ⟨lamV, _, hV'⟩ := run.ownerRule w.vaultKey vA hV fun own => ne22 (own.symm.trans hVi.1)
    ⟨{ vA with lamports := lamV }, hV', hVi, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
/-- A Token-2022 step obeying `IssuerRule` keeps custody: the vault PDA cannot sign externally, and the
    invariant says the vault account has no delegate and no close authority. -/
theorem issuer_preserves {w : TypedWorld} {c c' : AccountDb} {signers : List Pubkey}
    (run : ExtStep w splToken2022ProgId c c')
    (valid : ExternalSignersValid w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners signers)
    (rule : ∀ a, c.accts w.vaultKey = some a → a.isInitToken2022Base165 →
      IssuerRule signers a (c'.accts w.vaultKey)) (inv : Inv22 w c) : Inv22 w c' ∧ w.Frozen c c' :=
  external_core w.hProgNe2022.symm run inv fun vA hV hVi hOwn hDel hCls => by
    rcases rule vA hV hVi with ⟨a', h, kept⟩ | owned | delegated | closer
    · exact ⟨a', h, kept⟩
    · exact ((valid _ owned) (Or.inl ⟨hOwn ▸ w.hVaultOff, hOwn⟩)).elim
    · exact (delegated.1 hDel).elim
    · exact (closer.1 hCls).elim
/-! ## 2. Mint guard -/
/-- Strict mode (`allowKyc = false`, i.e. `InitDex` with `allowFreeze ≠ 1`): an accepted collateral mint has
    no freeze authority (COption tag at byte 46), and is either a base 82-byte mint or carries none of the
    13 denied extensions at any reachable TLV entry. -/
theorem collateral_mint_custody_safe {mint tokProg : AccountView} {decimals : UInt8} {e₁ e₂ e₃ e₄ : UInt64}
    {s s' : SvmState} (run : requireCollateralMint mint tokProg decimals false e₁ e₂ e₃ e₄ s = .ok () s') :
    s.readU32 (AccountView.dataPtr mint + 46) = 0 ∧
    (s.readU64 (mint + ABI.accDataLenOffset) = BASE_MINT_SIZE ∨
      ∀ ty ∈ [TransferFeeConfig, PermanentDelegate, TransferHook, NonTransferable, InterestBearingConfig,
        Pausable, PermissionedBurn, ConfidentialTransferMint, ConfidentialTransferFeeConfig,
        DefaultAccountState, MintCloseAuthority, ConfidentialMintBurn, ScaledUiAmount],
      ∀ payload, ¬ ExtensionAt s (AccountView.dataPtr mint) ty
        (s.readU64 (mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) := by
  obtain ⟨-, -, -, -, freeze, base | ⟨-, -, -, -, -, allowed, -⟩⟩ := requireCollateralMint_sound run
  · exact ⟨freeze rfl, Or.inl base⟩
  · exact ⟨freeze rfl, Or.inr fun ty hTy payload entry => Bool.noConfusion
      ((isRejectedMintExtension_forbidden ty hTy).symm.trans (allowed ty payload entry))⟩
/-! ## 3. Exact balance delta of the compiled Token-2022 transfer -/
section Transfer
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler}
/-- Exact committed delta of moving `amount` from slot `src` to slot `dst`: debit, credit, conserved sum. -/
def ExactDelta (b : Slots c metas signers ix pid) (src dst : Fin 7) (amount : UInt64) (post : SvmState) : Prop :=
  let bal := fun k => ((commitTx c metas signers post).acctOrEmpty k).splAmount.toNat
  bal (b.key src) + amount.toNat = (b.acct src).splAmount.toNat ∧
  bal (b.key dst) = (b.acct dst).splAmount.toNat + amount.toNat ∧
  bal (b.key src) + bal (b.key dst) = (b.acct src).splAmount.toNat + (b.acct dst).splAmount.toNat
/-- The committed transfer post-condition conserves the two balances exactly, with no wrap-around. -/
theorem exactDelta_of_post {tokenProg : Pubkey} {b : Slots c metas signers ix pid} {src dst mint : Fin 7}
    {amount : UInt64} {post : SvmState} (h : CollateralPostGen tokenProg b src dst mint amount post) :
    ExactDelta b src dst amount post := by
  obtain ⟨_, hs, -, -, -, -, -, -, le, eqS, -⟩ := h.srcCommit
  obtain ⟨_, hd, -, -, -, -, -, -, lt, eqD, -⟩ := h.dstCommit
  have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
  have add := UInt64.toNat_add (b.acct dst).splAmount amount
  rw [Nat.mod_eq_of_lt lt] at add
  simp only [ExactDelta, Chain.acctOrEmpty, hs, hd, eqS, eqD]
  omega
variable (hp : CpiPolicyAgaveToken2022 pid hCpi) (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
  {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
  (hTok : b.key 6 = splToken2022ProgId)
  (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
  (srcOwner : (b.acct src).owner = splToken2022ProgId) (dstOwner : (b.acct dst).owner = splToken2022ProgId)
  (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
  (srcWrite : metaIsWritable metas (b.key src) = true) (dstWrite : metaIsWritable metas (b.key dst) = true)
  {amount : UInt64} {dec : UInt8} {s0 post : SvmState}
  (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
  (hHand0 : s0.cpiHandler = hCpi)
  (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
include hp nd hsrcN hdstN hTok srcSize dstSize srcOwner dstOwner srcMint dstMint srcWrite dstWrite pre
  hHand0 hSpHi
/-- Compiled unsigned `TransferChecked` to Token-2022 (deposits): exact committed balance delta. -/
theorem tokenTransferChecked_token2022_exact_delta (hSpLo : 376 ≤ s0.stackSp.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () post) : ExactDelta b src dst amount post :=
  exactDelta_of_post (tokenTransferChecked_token2022_commit hp b nd hsrcN hdstN hTok srcSize dstSize
    srcOwner dstOwner srcMint dstMint srcWrite dstWrite pre hHand0 hSpLo hSpHi run)
/-- Compiled PDA-signed `TransferChecked` to Token-2022 (vault payouts): exact committed balance delta. -/
theorem tokenTransferCheckedSigned_token2022_exact_delta {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSpLo : 449 ≤ s0.stackSp.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    ExactDelta b src dst amount post :=
  exactDelta_of_post (tokenTransferCheckedSigned_token2022_commit hp b nd hsrcN hdstN hTok srcSize dstSize
    srcOwner dstOwner srcMint dstMint srcWrite dstWrite pre hHand0 hSpLo hSpHi run)
end Transfer
/-! ## 4. Interleaved traces of the compiled dispatcher -/
/-- Input-side scope of one live transaction (accounts, authorities, wire layout). -/
abbrev TxScope := LiveOp → AccountDb → List TxAccMeta → List Pubkey → ByteArray → Prop
/-- ASSUMED interface (see the file header): inside `Scope`, every successful compiled handler run under the
    mixed-token CPI policy keeps the Token-2022 invariant. No post-state fact is assumed about failed runs. -/
def Token2022HandlerPres (w : TypedWorld) (Scope : TxScope) : Prop :=
  ∀ (o : LiveOp) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (post : SvmState), AgaveTxBounds c metas signers ix →
    CpiPolicyAgaveToken2022 w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers → Scope o c metas signers ix →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post → Inv22 w c →
    Inv22 w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post)
/-- One step: slot tick, foreign program, Token-2022 issuer step, or ANY `Core.dispatch` transaction under the
    mixed-token CPI policy. Only a SUCCESSFUL dispatch owes `Scope`, so reverted transactions are free. -/
inductive Token2022Step (w : TypedWorld) (Scope : TxScope) : AccountDb → AccountDb → Prop where
  | tick {c c' : AccountDb} (mono : c.slot.toNat ≤ c'.slot.toNat) (same : c'.accts = c.accts) :
      Token2022Step w Scope c c'
  | foreign {c c' : AccountDb} (ext : Pubkey) (ne : ext ≠ w.progId) (ne22 : ext ≠ splToken2022ProgId)
      (run : ExtStep w ext c c') : Token2022Step w Scope c c'
  | issuer {c c' : AccountDb} (signers : List Pubkey) (run : ExtStep w splToken2022ProgId c c')
      (valid : ExternalSignersValid w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners signers)
      (rule : ∀ a, c.accts w.vaultKey = some a → a.isInitToken2022Base165 →
        IssuerRule signers a (c'.accts w.vaultKey)) : Token2022Step w Scope c c'
  | tx (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (sign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (scope : ∀ o post, Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post →
        o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post →
        Scope o c metas signers ix) :
      Token2022Step w Scope c (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix hCpi)
/-- Interleaved multi-transaction traces. -/
inductive Token2022Trace (w : TypedWorld) (Scope : TxScope) : AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : Token2022Trace w Scope c c
  | step {c0 c1 c2 : AccountDb} (pre : Token2022Trace w Scope c0 c1) (next : Token2022Step w Scope c1 c2) :
      Token2022Trace w Scope c0 c2
/-- Every such trace is a `ProgramAgaveTrace` of the compiled `Core.dispatch`. -/
theorem Token2022Trace.toAgave {w : TypedWorld} {Scope : TxScope} {c0 cN : AccountDb}
    (tr : Token2022Trace w Scope c0 cN) : w.AgaveTrace c0 cN := by
  induction tr with
  | refl => exact .refl _
  | step _ next ih =>
    cases next with
    | tick mono same => exact .step ih (.tick mono same)
    | foreign ext ne _ run => exact .step ih (.externalTx ext ne run)
    | issuer _ run _ _ => exact .step ih (.externalTx _ w.hProgNe2022.symm run)
    | tx metas signers ix hCpi bounds policy sign _ =>
      exact .step ih (.matcherTx _ metas signers ix hCpi policy.toAgave True.intro bounds sign)
/-- Single-step preservation. A reverted transaction leaves the chain as it was. -/
theorem token2022_step_preserves_globalInv {w : TypedWorld} {Scope : TxScope} (H : Token2022HandlerPres w Scope)
    {c c' : AccountDb} (step : Token2022Step w Scope c c') (inv : Inv22 w c) : Inv22 w c' ∧ w.Frozen c c' := by
  cases step with
  | tick _ same => exact tick_preserves same inv
  | foreign _ ne ne22 run => exact foreign_preserves ne ne22 run inv
  | issuer _ run valid rule => exact issuer_preserves run valid rule inv
  | tx metas signers ix hCpi bounds policy sign scope =>
    unfold executeChainTxnWithCpi
    dsimp only
    cases run : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) with
    | err _ _ => exact ⟨inv, AuthFrozen.refl _ _ _⟩
    | ok _ post =>
      obtain ⟨o, _, _, _, _, _, _, _, _, hRun⟩ := dispatch_ok_exists_op run
      exact H o c metas signers ix hCpi post bounds policy sign (scope o post run hRun) hRun inv
/-- `#180` headline: the Token-2022 invariant and the frozen authorities survive every interleaved trace. -/
theorem token2022_trace_preserves_globalInv {w : TypedWorld} {Scope : TxScope} (H : Token2022HandlerPres w Scope)
    {c0 cN : AccountDb} (tr : Token2022Trace w Scope c0 cN) (h0 : Inv22 w c0) : Inv22 w cN ∧ w.Frozen c0 cN := by
  induction tr with
  | refl => exact ⟨h0, AuthFrozen.refl _ _ _⟩
  | step _ next ih => exact (token2022_step_preserves_globalInv H next ih.1).imp_right ih.2.trans
/-- Custody under `Inv22`: liabilities are exactly the recorded vault balance, backed by the Token-2022
    account, which the vault PDA owns with no delegate and no close authority. -/
def Custody22 (w : TypedWorld) (c : AccountDb) : Prop :=
  w.liabilities c = w.vaultBal c ∧ w.vaultBal c ≤ w.splBal c ∧
  (c.acctOrEmpty w.vaultKey).owner = splToken2022ProgId ∧ (c.acctOrEmpty w.vaultKey).splOwner = w.vaultKey ∧
  (c.acctOrEmpty w.vaultKey).splDelegateOpt = 0 ∧ (c.acctOrEmpty w.vaultKey).splCloseAuthOpt = 0
theorem inv22_custody {w : TypedWorld} {c : AccountDb} (inv : Inv22 w c) : Custody22 w c := by
  obtain ⟨dA, vA, hD, _, _, hBk, hV, hVi, _, hOwn, hDel, hCls, hBack, _, _⟩ := inv
  unfold Custody22 TypedWorld.liabilities TypedWorld.vaultBal TypedWorld.splBal Chain.acctOrEmpty
  rw [hD, hV]
  exact ⟨hBk, hBack, ((isCollateralTokenFor_2022_iff vA).mp hVi).1, hOwn, hDel, hCls⟩
/-- Solvency and custody at the end of every interleaved trace (relative to `H`). -/
theorem token2022_trace_custody {w : TypedWorld} {Scope : TxScope} (H : Token2022HandlerPres w Scope)
    {c0 cN : AccountDb} (tr : Token2022Trace w Scope c0 cN) (h0 : Inv22 w c0) : Custody22 w cN :=
  inv22_custody (token2022_trace_preserves_globalInv H tr h0).1
/-! ## 5. Non-vacuity: a concrete Token-2022 world -/
/-- A typed DEX record (`PDEX` magic, vault PDA at byte 40, all buckets zero). -/
def witnessDex : ChainAcct where
  key := concreteTypedWorld.dexKey
  owner := concreteTypedWorld.progId
  lamports := 1
  data := ⟨#[0x50, 0x44, 0x45, 0x58] ++ Array.replicate 36 0 ++
    (pubkeyToBytes concreteTypedWorld.vaultKey).toArray ++ Array.replicate 64 0⟩
/-- An initialized base Token-2022 account owned by the vault PDA (state byte 108 = 1). -/
def witnessVault : ChainAcct where
  key := concreteTypedWorld.vaultKey
  owner := splToken2022ProgId
  lamports := 1
  data := ⟨Array.replicate 32 0 ++ (pubkeyToBytes concreteTypedWorld.vaultKey).toArray ++
    Array.replicate 44 0 ++ #[1] ++ Array.replicate 56 0⟩
/-- The two-account database at slot `slot`. -/
def witnessDb (slot : UInt64) : AccountDb := WitnessAuto.mkChain slot [witnessDex, witnessVault]
theorem witness_inv22 (slot : UInt64) : Inv22 concreteTypedWorld (witnessDb slot) := by
  have other {k a} (h : [witnessDex, witnessVault].find? (·.key == k) = some a) (size : a.data.size ≠ 136) :
      a.owner ≠ concreteTypedWorld.progId := by
    rcases List.mem_cons.mp (List.mem_of_find?_eq_some h) with rfl | m
    · exact absurd (by decide +kernel) size
    · exact List.mem_singleton.mp m ▸ by decide +kernel
  exact ⟨witnessDex, witnessVault, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    show _ + _ + _ + _ + _ = _ by decide +kernel, rfl,
    (isCollateralTokenFor_2022_iff _).mpr ⟨rfl, by decide +kernel, Or.inl (by decide +kernel)⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun k a h m _ => absurd m.1 (other h (m.2.1 ▸ by decide)),
    fun k a h p _ => absurd p.1 (other h (p.2.1 ▸ by decide))⟩
/-- The trace theorem run on a one-tick trace with the empty scope `False`, where the interface is trivial. -/
theorem witness_trace : Token2022Trace concreteTypedWorld (fun _ _ _ _ _ => False) (witnessDb 0) (witnessDb 1) ∧
    Inv22 concreteTypedWorld (witnessDb 1) ∧ concreteTypedWorld.splBal (witnessDb 1) = 0 :=
  have tr : Token2022Trace concreteTypedWorld (fun _ _ _ _ _ => False) (witnessDb 0) (witnessDb 1) :=
    .step (.refl _) (.tick (by decide) rfl)
  ⟨tr, (token2022_trace_preserves_globalInv (fun _ _ _ _ _ _ _ _ _ _ no => no.elim) tr (witness_inv22 0)).1,
    by decide +kernel⟩
end Percolator.Verify.PromiseToken2022Trace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseToken2022Trace."
