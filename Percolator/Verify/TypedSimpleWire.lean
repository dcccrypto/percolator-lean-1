/- Account, invariant, and ledger preservation for the eight simple handlers. -/
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedCoreExactRules
import LeanSVM.Verify.TxCommitAuto
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.StructUpdateAuto
import Percolator.Verify.TypedVaultWire
namespace Percolator.Verify.TypedSimpleWire
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedSimpleSpecs
open Percolator.Core.Kernels.Specs (PFrame)
open Percolator.Core.Kernels.Specs.InvMkt (KeepsInv sweepResolvedDust_preserves_inv)
open Percolator.Verify.TypedVaultWire
  (DirtyOK stepFacts_core dirtyOK_market_upd dirtyOK_market dirtyOK_portfolio_upd spl_eq_of_data_eq)
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.FrameAuto LeanSVM.Verify.SymExec
open LeanSVM.Verify.AgaveAuto
/-! ## 1. `CpiHandlerFree` Bridge & Shared `AccountDb` Preservation Helpers -/
/-- A primitive commutes with a handler swap when its result and state do. -/
private theorem cpiFree_step {α : Type} (m : SolanaM α)
    (swap : ∀ s h, m {s with cpiHandler := h} = (match m s with
      | .ok v t => .ok v {t with cpiHandler := h}
      | .err e t => .err e {t with cpiHandler := h}) := by
      intros
      rfl) : CpiHandlerFree m := by
  intro h s t v run
  rw [swap, run]
private theorem cpiFree_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiHandlerFree m) (hf : ∀ a, CpiHandlerFree (f a)) : CpiHandlerFree (m >>= f) := by
  intro h2 s s' b h
  obtain ⟨a, s1, h1, h2'⟩ := (bind_ok_iff m f b s s').mp h
  exact (bind_ok_iff m f b _ _).mpr ⟨a, { s1 with cpiHandler := h2 }, hm h2 s s1 a h1, hf a h2 s1 s' b h2'⟩
private theorem cpiFree_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α} (ha : CpiHandlerFree a) (hb :
    CpiHandlerFree b) : CpiHandlerFree (if p then a else b) := by
  split <;> assumption
private theorem cpiFree_dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬ p → SolanaM α} (ha : ∀ h,
    CpiHandlerFree (a h)) (hb : ∀ h, CpiHandlerFree (b h)) : CpiHandlerFree (if h : p then a h else b h) := by
  split
  · exact ha _
  · exact hb _
private theorem cpiFree_cond {α : Type} (c : Bool) {t e : SolanaM α} (ht : CpiHandlerFree t) (he : CpiHandlerFree e) :
    CpiHandlerFree (if c then t else e) := by
  cases c <;> assumption
private theorem writeU64_with_cpi (s : SvmState) (p v : UInt64) (h2 : VerifyCpiHandler) : ({ s with cpiHandler := h2
    }).writeU64 p v = { s.writeU64 p v with cpiHandler := h2 } := by
  cases s
  rfl
private theorem cpiFree_sysGetClock (outPtr : UInt64) : CpiHandlerFree (sysGetClock outPtr) := by
  intro h2 s s' rc h
  unfold sysGetClock at h ⊢
  by_cases h0 : outPtr == 0
  · simp only [h0, ↓reduceIte] at h ⊢
    cases h
    rfl
  · by_cases h1 : decide (outPtr.toNat ≥ ACC_MEM_LO.toNat) || outPtr.toNat % 8 != 0
    · simp [h0, h1] at h
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h
      simp only [writeU64_with_cpi]
private theorem bool_rec_split {P : Prop} {α : Type} (f : Bool.Reflects false P → α) (t : Bool.Reflects true P → α) (b
    : Bool) (hb : b.Reflects P) (Q : α → Prop) (hf : ∀ h, Q (f h)) (ht : ∀ h, Q (t h)) : Q (Bool.rec (motive := fun x
    => x.Reflects P → α) f t b hb) := by
  cases b
  · exact hf hb
  · exact ht hb
private theorem cpiFree_mulDiv64Wide (a b denom : UInt64) : CpiHandlerFree (Math.mulDiv64Wide a b denom) := by
  unfold Math.mulDiv64Wide
  refine cpiFree_bind (cpiFree_step (stackAlloc 8)) fun outBuf =>
    cpiFree_bind ?_ fun _ => cpiFree_step (rawLoadU64 outBuf)
  conv =>
    arg 1
    whnf
  refine bool_rec_split (α := SolanaM Unit) (Q := CpiHandlerFree) _ _ _ _ ?_ ?_ <;> intro _
  · exact cpiFree_bind (cpiFree_ite _ (cpiFree_step (pure _)) (cpiFree_step (SolanaM.fail _)))
      fun _ => cpiFree_step (rawStoreU64 _ _)
  · exact cpiFree_step (rawStoreU64 _ _)
private theorem cpiFree_mulDiv64 (a b denom : UInt64) : CpiHandlerFree (Math.mulDiv64 a b denom) := by
  unfold Math.mulDiv64
  exact cpiFree_bind (cpiFree_ite _ (cpiFree_step (pure _)) (cpiFree_step (SolanaM.fail _))) fun _ =>
    cpiFree_cond _ (cpiFree_step (pure _)) (cpiFree_ite _ (cpiFree_step (pure _))
      (cpiFree_mulDiv64Wide a b denom))
private theorem cpiFree_require (c : Bool) (e : UInt64) : CpiHandlerFree (SolanaM.require c e) :=
  cpiFree_ite _ (cpiFree_step (pure _)) (cpiFree_step (SolanaM.fail _))
private theorem cpiFree_skipAccounts (rem : UInt64) (cursor : Ptr) :
    CpiHandlerFree (Input.skipAccounts cursor rem) := by
  induction cursor, rem using Input.skipAccounts.induct with
  | case1 cursor =>
    rw [Input.skipAccounts, dite_eq_left rfl]
    exact cpiFree_step (pure _)
  | case2 cursor remaining more ih =>
    rw [Input.skipAccounts, dite_eq_right more]
    exact cpiFree_bind (cpiFree_bind (cpiFree_step (rawLoadU8 _)) fun _ =>
      cpiFree_ite _ (cpiFree_bind (cpiFree_step (rawLoadU64 _)) fun _ => cpiFree_step (pure _))
        (cpiFree_step (pure _))) ih

private theorem cpiFree_zeroWords (base offset nWords : UInt64) :
    CpiHandlerFree (CPI.zeroWords base offset nWords) := by
  induction offset, nWords using CPI.zeroWords.induct with
  | case1 _ _ zero =>
    rw [CPI.zeroWords, dite_eq_left zero]
    exact cpiFree_step (pure _)
  | case2 _ _ more ih =>
    rw [CPI.zeroWords, dite_eq_right more]
    exact cpiFree_bind (cpiFree_step (rawStoreU64 _ _)) fun _ => ih

private theorem cpiFree_zeroWordsLoop (nWords : UInt64) (base off : Ptr) :
    CpiHandlerFree (Percolator.Core.Kernels.zeroWordsLoop base off nWords) :=
  Percolator.Core.Kernels.Specs.zeroWordsLoop_eq base nWords.toNat off nWords rfl ▸ cpiFree_zeroWords base off nWords

private theorem cpiFree_checkAllLegsFlatLoop (pflData idx : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.checkAllLegsFlatLoop pflData idx) := by
  induction idx using Percolator.Core.Kernels.checkAllLegsFlatLoop.induct pflData with
  | case1 _ done =>
    rw [Percolator.Core.Kernels.checkAllLegsFlatLoop, dite_eq_left done]
    exact cpiFree_step (pure _)
  | case2 _ more ih =>
    rw [Percolator.Core.Kernels.checkAllLegsFlatLoop, dite_eq_right more]
    exact cpiFree_bind (cpiFree_step (rawLoadU8 _)) fun _ => cpiFree_bind (cpiFree_step (rawLoadU8 _)) fun _ =>
      cpiFree_bind (cpiFree_require _ _) fun _ => ih

open Lean Meta Elab Tactic in
/-- Prove `CpiHandlerFree` by structural recursion over binds and branches, unfolding wrappers. -/
local elab "prove_cpi_free" : tactic => do
  let rules := #[(``Bind.bind, ``cpiFree_bind), (``ite, ``cpiFree_ite), (``dite, ``cpiFree_dite),
    (``cond, ``cpiFree_cond),
    (``sysGetClock, ``cpiFree_sysGetClock), (``Math.mulDiv64, ``cpiFree_mulDiv64),
    (``Math.mulDiv64Wide, ``cpiFree_mulDiv64Wide),
    (``Input.skipAccounts, ``cpiFree_skipAccounts), (``CPI.zeroWords, ``cpiFree_zeroWords),
    (``Percolator.Core.Kernels.zeroWordsLoop, ``cpiFree_zeroWordsLoop),
    (``Percolator.Core.Kernels.checkAllLegsFlatLoop, ``cpiFree_checkAllLegsFlatLoop)]
  let rec solve (fuel : Nat) (goal : MVarId) (program? : Option Expr := none) : MetaM Unit :=
    goal.withContext do
      let fuel + 1 := fuel | throwError "CPI-free proof search exceeded its depth limit"
      let target ← goal.getType
      if target.isForall then
        solve fuel (← goal.intro1P).2
      else
        let_expr CpiHandlerFree _ program := target
          | throwError "Expected CpiHandlerFree, got {target}"
        let program := (program?.getD program).headBeta
        if #[``Pure.pure, ``SolanaM.pure, ``SolanaM.fail, ``rawLoadU8, ``rawLoadU16, ``rawLoadU32, ``rawLoadU64,
            ``rawStoreU8, ``rawStoreU16, ``rawStoreU32, ``rawStoreU64, ``stackAlloc].contains
            (program.getAppFn.constName?.getD .anonymous) then
          let step ← mkAppM ``cpiFree_step #[program]
          let law ← whnf (← inferType step).bindingDomain!
          let commutes ← forallTelescope law fun xs eq => do
            mkLambdaFVars xs (← mkEqRefl eq.appArg!)
          goal.assign (mkApp step commutes)
          return
        if let some (_, rule) := rules.find? (fun r => program.getAppFn.isConstOf r.1) then
          let goal ← goal.change (mkApp target.appFn! program)
          for premise in ← goal.apply (← mkConstWithFreshMVarLevels rule) do
            solve fuel premise
        else if let some body ← unfoldDefinition? program then
          solve fuel goal (some body)
        else
          let reduced ← whnfCore program
          if reduced == program then
            throwError "No CPI-free proof rule for {program.getAppFn}"
          solve fuel goal (some reduced)
  liftMetaTactic fun goal => do
    solve 300 goal
    return []

private theorem commitAcctsGo_with_cpi (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec) (sPost :
    SvmState) (h2 : VerifyCpiHandler) (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (acc : Pubkey →
    Option ChainAcct) : commitAcctsGo allMetas allSpecs { sPost with cpiHandler := h2 } idx ms ss acc =
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc := by
  induction ms generalizing idx ss acc with
  | nil => rfl
  | cons m ms ih =>
    cases ss with
    | nil => rfl
    | cons spec ss =>
      unfold commitAcctsGo
      split <;> exact ih (idx + 1) ss _
/-- A CPI-free handler obligation only needs the default-handler serialization. -/
private theorem pres_of_cpiFree {w : TypedWorld} {o : LiveOp} (hm : ∀ i, CpiHandlerFree (o.handler i)) (h : ∀ c metas
    signers ix t, AgaveTxBounds c metas signers ix → w.Inv c → o.handler ACC_MEM_LO (serializeTx c metas signers ix
    w.progId) = .ok () t → StepFacts w (.live o) c (commitTx c metas signers t)) : HandlerPres w o := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun _
  have hRun0 := hm ACC_MEM_LO defaultCpiHandler _ sPost () hRun
  have hs : { serializeTxWithCpi c metas signers ix w.progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix w.progId := serializeTxWithCpi_default c metas signers ix w.progId
  rw [hs] at hRun0
  have hCmt : commitTx c metas signers { sPost with cpiHandler := defaultCpiHandler } =
      commitTx c metas signers sPost := by
    unfold commitTx
    dsimp only
    congr 1
    exact commitAcctsGo_with_cpi _ _ sPost defaultCpiHandler _ _ _ _
  exact hCmt ▸ h c metas signers ix _ hB hInv hRun0
/-! ## 2. Generic `AccountDb` / `StepFacts` Preservation Helpers -/

section Serialization

variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas m : List TxAccMeta} {signers sg : List Pubkey} {ix : ByteArray} {p : Pubkey}
  {n k : Nat} {sPost t : SvmState}

private theorem ite_ok {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {s : SvmState} {r : SvmStep α} (h : (if c
    then a else b) s = r) : a s = r ∨ b s = r := by
  by_cases hc : c
  · exact Or.inl ((congrFun (ite_eq_left hc) s).symm.trans h)
  · exact Or.inr ((congrFun (ite_eq_right hc) s).symm.trans h)
private theorem acctOrEmpty_some_eq {c : AccountDb} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) :
    c.acctOrEmpty k = a := AgaveAuto.acctOrEmpty_eq_of_lookup h
private theorem acct_eq (b : TxSlotBundle c metas signers ix p n) {i : Fin n} {a : ChainAcct}
    (h : c.accts (b.key i) = some a) : b.acct i = a :=
  acctOrEmpty_some_eq h
/-- The account frame needed by `stepFacts_core`: clean keys retain their owner and data, and a newly materialized
    clean key has an empty account. -/
private structure AccountFrame (c c' : AccountDb) (dirty : Pubkey → Prop) : Prop where
  present : ∀ k a, ¬ dirty k → c.accts k = some a →
    ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  absent : ∀ k, ¬ dirty k → c.accts k = none → ∀ a', c'.accts k = some a' →
    a'.owner = Pubkey.zero ∧ a'.data.size = 0
private theorem accountFrame_of_avoid {D : Pubkey → Prop} {W : UInt64 → Prop} (hB :
    AgaveTxBounds c metas signers ix) (hMem : MemStackOr (serializeTx c metas signers ix p) sPost W) (hDisj :
    SlotsAvoid c metas signers D W) : AccountFrame c (commitTx c metas signers sPost) D := by
  have frame : AgaveAuto.AccountFrame c (commitTx c metas signers sPost) D := by svm_agave_close
  exact ⟨fun k a clean old => by
    obtain ⟨a', lookup, owner, bytes, _⟩ := frame.present k a clean old
    exact ⟨a', lookup, owner, bytes⟩, frame.absent⟩

private def DexAccountPres (w : TypedWorld) (c post : AccountDb) : Prop :=
  ∀ dA, c.accts w.dexKey = some dA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) →
      ∃ dA', post.accts w.dexKey = some dA' ∧
        IsDexAcct w.progId dA' ∧ (dexOf dA').vaultPda = w.vaultKey ∧
        DexBucketsConserved (dexOf dA') ∧
        (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
        (dexOf dA').vaultBalance = (dexOf dA).vaultBalance
private def DexPresFields (d1 d2 : Dex) : Prop :=
  d1.magic = d2.magic ∧ d1.quoteMint = d2.quoteMint ∧
  d1.vaultPda = d2.vaultPda ∧ d1.vaultBalance = d2.vaultBalance ∧
  (DexBucketsConserved d2 → DexBucketsConserved d1)
private theorem AccountFrame.dex_preserved {w : TypedWorld} {c post : AccountDb} {dirty : Pubkey → Prop} (h :
    AccountFrame c post dirty) (hClean : ¬ dirty w.dexKey) : DexAccountPres w c post := by
  intro d hd hDex hPda hConserved
  obtain ⟨d', hd', hOwner, hData⟩ := h.present _ _ hClean hd
  have hRead : dexOf d' = dexOf d := congrArg Dex.readBytes hData
  exact ⟨d', hd', ⟨hOwner.trans hDex.1, hData ▸ hDex.2.1, hRead ▸ hDex.2.2⟩, hRead ▸ hPda,
    hRead ▸ hConserved, congrArg Dex.quoteMint hRead, congrArg Dex.vaultBalance hRead⟩
private theorem dexAccountPres_of {w : TypedWorld} {c post : AccountDb} {d d' : ChainAcct} (hd : c.accts w.dexKey =
    some d) (hd' : post.accts w.dexKey = some d') (hIs : IsDexAcct w.progId d') (hF : DexPresFields (dexOf d') (dexOf
    d)) : DexAccountPres w c post := by
  intro old hOld _ hv hc
  cases hd.symm.trans hOld
  exact ⟨d', hd', hIs, hF.2.2.1.trans hv, hF.2.2.2.2 hc, hF.2.1, hF.2.2.2.1⟩
/-- `StepFacts` for a commit whose writes `W` avoid every slot outside the dirty keys `D`. -/
private theorem stepFacts_of_avoid {W : UInt64 → Prop} (D :
    Pubkey → Prop) (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c) (hMem : MemStackOr (serializeTx c metas
    signers ix w.progId) sPost W) (hDisj : SlotsAvoid c metas signers D W) (hVault : ¬ D w.vaultKey) (hDex : D
    w.dexKey → DexAccountPres w c (commitTx c metas signers sPost)) (hDirty : ∀ k, D k → DirtyOK w c (commitTx c metas
    signers sPost) k) : StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  have clean := accountFrame_of_avoid hB hMem hDisj
  refine stepFacts_core hInv D clean.present clean.absent hDirty ?_
  intro d v hd hv hDl hPda hConserved hToken hMint hOwner hDelegate hBacked
  obtain ⟨d', hd', hDex', hPda', hConserved', hQuote, hBalance⟩ :=
    Classical.byCases hDex clean.dex_preserved d hd hDl hPda hConserved
  obtain ⟨v', hv', hOwner', hData⟩ := clean.present _ _ hVault hv
  obtain ⟨hToken', hMint', hOwner'', hDelegate', hAmount⟩ := spl_eq_of_data_eq hOwner' hData
  exact ⟨d', v', hd', hDex', hPda', hConserved', hQuote, hv', hToken'.mpr hToken,
    hMint'.trans (hMint.trans hQuote.symm), hOwner''.trans hOwner, hDelegate'.trans hDelegate,
    by rwa [hBalance, hAmount], Nat.le_of_eq (by rw [hBalance, hAmount]),
    fun _ => Nat.le_of_eq (congrArg UInt64.toNat hAmount.symm)⟩
private theorem ne_dex {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : w.Inv c) (hD : (c.acctOrEmpty
    k).data.size ≠ Dex.size.toNat) : w.dexKey ≠ k := by
  obtain ⟨dA, -, hdA, hDl, -⟩ := id hInv
  rintro rfl
  exact hD ((congrArg (·.data.size) (acctOrEmpty_some_eq hdA)).trans hDl.2.1)
private theorem ne_vault {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : w.Inv c) (hV : (c.acctOrEmpty
    k).data.size ≠ 165) : w.vaultKey ≠ k := by
  obtain ⟨-, vA, -, -, -, -, hvA, hVi, -⟩ := id hInv
  rintro rfl
  exact hV ((congrArg (·.data.size) (acctOrEmpty_some_eq hvA)).trans hVi.2.1)
private theorem not_mkt {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat) (hne : sz.toNat ≠
    Market.size.toNat := by decide) : ¬ IsMktAcct p a := fun hm => hne (h ▸ hm.2.1)
private theorem not_pfl {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat) (hne : sz.toNat ≠
    portfolioLayout.totalSize.toNat := by decide) : ¬ IsPflAcct p a :=
  fun hp => hne (h ▸ hp.2.1)
private theorem not_retired {p : Pubkey} {a : ChainAcct} {m : UInt32} (h : byteArrayReadU32 a.data 0 = m) (hne : m ≠
    MAGIC_CLOSED := by decide) : ¬ IsRetiredAcct p a := fun hr => hne (h ▸ hr.2.2)
/-- One present data slot rewritten in place. -/
private theorem stepFacts_slot {b : TxSlotBundle c metas
    signers ix w.progId n} {i : Fin n} {old : ChainAcct} {sz : UInt64} (hInv : w.Inv c) (hold : c.accts (b.key i) =
    some old) (hSz : old.data.size = sz.toNat) (hFrame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val])) (hDirty
    : DirtyOK w c (commitTx c metas signers sPost) (b.key i)) (hD : sz.toNat ≠ Dex.size.toNat := by decide) (hV :
    sz.toNat ≠ 165 := by decide) : StepFacts w (.live o) c (commitTx c metas signers sPost) :=
  stepFacts_of_avoid (· = b.key i) b.hB hInv hFrame
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun _ h => congrArg b.key (Fin.ext (List.mem_singleton.mp h)))
    (ne_vault hInv (acctOrEmpty_some_eq hold ▸ hSz ▸ hV))
    (absurd · (ne_dex hInv (acctOrEmpty_some_eq hold ▸ hSz ▸ hD))) fun _ h => h ▸ hDirty
private theorem inDirtyDataSlots_sub (b : TxSlotBundle c metas signers ix p k) {i : Fin k}
    (nd : b.nonDup i = true) {sz : UInt64} {dirty : List Nat} (hi : i.val ∈ dirty) (hs : sz.toNat ≤ (b.acct
    i).data.size) {x : UInt64} (hx : inSpan (b.dataPtr i.val) sz x) : b.inDirtyDataSlots dirty x := by
  refine ⟨i, hi, nd, ?_⟩
  unfold inSpan at hx
  unfold inSpanNat
  omega

private theorem in_slot_dirty {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {a :
    ChainAcct} {sz : UInt64} {dirty : List Nat} {x : UInt64} (nd : b.nonDup i = true) (hi : i.val ∈ dirty) (h :
    c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) (hx : inSpan (b.dataPtr i.val) sz x) :
    b.inDirtyDataSlots dirty x :=
  inDirtyDataSlots_sub b nd hi (Nat.le_of_eq (acct_eq b h ▸ hs).symm) hx

/-- The dex slot `i` (fields kept) and a market-sized slot `j`, both rewritten in place. -/
private theorem stepFacts_dexMkt {b : TxSlotBundle c metas
    signers ix w.progId n} {i j : Fin n} {d m : ChainAcct} (hInv : w.Inv c) (ni : b.nonDup i = true) (nj : b.nonDup j
    = true) (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true) (hd : c.accts
    (b.key i) = some d) (hm : c.accts (b.key j) = some m) (hDl : IsDexAcct w.progId d) (sm : m.data.size =
    Market.size.toNat) (hFrame : MemStackOr b.sPre sPost (fun x => inSpan (b.dataPtr i.val) Dex.size x ∨ inSpan
    (b.dataPtr j.val) Market.size x))
    (hF : b.key i = w.dexKey → DexPresFields (Dex.read sPost (b.dataPtr i.val)) (dexOf d)) (hMkt : ∀ m',
    (commitTx c metas signers sPost).accts (b.key j) = some m' → m'.owner = m.owner → m'.data.size = m.data.size →
    mktOf m' = Market.read sPost (b.dataPtr j.val) → DirtyOK w c (commitTx c metas signers sPost) (b.key j)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  have hDirty : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val, j.val]) := hFrame.weaken fun _ hx =>
    hx.elim (in_slot_dirty ni (by simp) hd hDl.2.1) (in_slot_dirty nj (by simp) hm sm)
  obtain ⟨d', hd', hO, hS, -, hR⟩ := Dex.readBytes_commitTx b rfl hDirty ni hd (hDl.2.1 ▸ Nat.le_refl _) wi
  obtain ⟨m', hm', hO', hS', -, hR'⟩ := Market.readBytes_commitTx b rfl hDirty nj hm (sm ▸ Nat.le_refl _) wj
  have dex (key : w.dexKey = b.key i) : DexAccountPres w c (commitTx c metas signers sPost) := by
    have fields : DexPresFields (dexOf d') (dexOf d) := by
      change DexPresFields (Dex.readBytes d'.data) (dexOf d)
      rw [hR]
      exact hF key.symm
    exact dexAccountPres_of (key ▸ hd) (key ▸ hd')
      ⟨hO.trans hDl.1, hS.trans hDl.2.1, fields.1.trans hDl.2.2⟩ fields
  exact stepFacts_of_avoid (fun k => k = b.key i ∨ k = b.key j) b.hB hInv hDirty
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun _ h => (List.mem_cons.mp h).imp (congrArg b.key ∘ Fin.ext)
      (congrArg b.key ∘ Fin.ext ∘ List.mem_singleton.mp))
    (fun h => h.elim (ne_vault hInv (acctOrEmpty_some_eq hd ▸ hDl.2.1 ▸ by decide))
      (ne_vault hInv (acctOrEmpty_some_eq hm ▸ sm ▸ by decide)))
    (fun h => h.elim dex
      (absurd · (ne_dex hInv (acctOrEmpty_some_eq hm ▸ sm ▸ by decide))))
    fun _ h => h.elim (· ▸ DirtyOK.sized hd hd' (hDl.2.1 ▸ by decide) (hS.trans hDl.2.1 ▸ by decide)
      (hS.trans hDl.2.1 ▸ by decide) (absurd · (not_retired (m := MAGIC_DEX) hDl.2.2))) (· ▸ hMkt m' hm' hO' hS' hR')
/-- A dirty-key certificate from the four clauses specialised to the pre/post accounts. -/
private theorem dirtyOK_of {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hMkt : IsMktAcct w.progId post → (mktOf post).dex = w.dexKey → MktGlobalInv (mktOf post))
    (hPfl : IsPflAcct w.progId post → (pflOf post).dex = w.dexKey → PflMmExact post)
    (hFmkt : IsMktAcct w.progId pre → IsRetiredAcct w.progId post)
    (hRet : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w c c' k :=
  .of_lookups hPre hPost hMkt hPfl (fun hm _ => Or.inr (hFmkt hm)) hRet
private theorem slot_dirty {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {a :
    ChainAcct} {sz : UInt64} {s t : SvmState} (nd : b.nonDup i = true) (h : c.accts (b.key i) = some a) (hs :
    a.data.size = sz.toNat) (hW : MemStackOr s t (inSpan (b.dataPtr i.val) sz)) : MemStackOr s t (b.inDirtyDataSlots
    [i.val]) :=
  hW.weaken fun _ => in_slot_dirty nd (List.mem_singleton_self _) h hs
private theorem structMemWrites_within {s t : SvmState} {base size off width : UInt64} (hv : SpanValid base size) (fit
    : off.toNat + width.toNat ≤ size.toNat) (h : StructMemWrites base [⟨off, width⟩] s t) : MemStackOr s t (inSpan
    base size) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact hv.inSpan_sub fit hx) h
@[local svm_step_spec] private theorem stepKernelClock {s t : SvmState} {α : Type} {v : α} {k : UInt64 → SolanaM α}
    (lo : 41 ≤ s.stackSp.toNat) (run : (Core.Kernels.getClockSlot >>= k) s = .ok v t) :
    ∃ u, SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 40 ∧ k s.slot u = .ok v t := by
  obtain ⟨value, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  have actual : LeanSVM.getClockSlot s = .ok value u := by
    unfold Core.Kernels.getClockSlot at clock
    unfold LeanSVM.getClockSlot getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64, u64_add_0] using clock
  obtain ⟨t', -, frame, stack, next⟩ := AgaveAuto.step_getClockSlot lo ((bind_ok_iff ..).mpr ⟨value, u, actual, tail⟩)
  exact ⟨t', frame, stack, next⟩
private theorem pureOwnedCM (a : AccountView) (p n : UInt64) : PureM (checkOwned a p n) :=
  PeelFrameAuto.pureM_checkOwned a p n
/-- `requireWritable`, `checkOwned` and `checkUninitErr` on a slot: a present, owned, zero-magic account. -/
private theorem fresh_slot (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {size
    : UInt64} (min4 : 4 ≤ size.toNat) {err : UInt64} {t : SvmState} (h : (AccountView.requireWritable (b.slotPtr
    i.val) >>= fun _ => checkOwned (b.slotPtr i.val) b.progIdPtr size >>= fun _ => checkUninitErr (b.slotPtr i.val)
    err) b.sPre = .ok () t) : t = b.sPre ∧ metaIsWritable m (b.key i) = true ∧ ∃ a, c.accts (b.key i) = some a ∧
    a.owner = p ∧ a.data.size = size.toNat ∧ byteArrayReadU32 a.data 0 = 0 ∧ SpanValid (b.dataPtr i.val) size := by
  obtain ⟨w, h⟩ := bind_pureM_unit_ok (PureM.requireWritable _) h
  obtain ⟨o, h⟩ := bind_pureM_unit_ok (pureOwnedCM _ _ _) h
  obtain ⟨_, a, ha, ho, hs, hv⟩ := b.lift_checkOwned nd (by omega) o
  obtain ⟨rfl, hz⟩ := b.lift_checkUninit_err nd (acct_eq b ha ▸ hs ▸ min4) h
  exact ⟨rfl, (b.lift_checkWritable nd w).1, a, ha, ho, hs, acct_eq b ha ▸ hz, hv⟩
/-! ## 3. Ops 14, 5, 22 (`startWindDown`, `initPortfolio`, `setPortfolioMatcher`) -/
private theorem startWindDown_frame (bounds : AgaveTxBounds c metas signers ix) (run :
    handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) (b0 : StartWindDownAccs.Bundle c
    metas signers ix p) : MemStackOr b0.tx.sPre t (inSpan b0.mktData Market.size) := by
  unfold handleStartWindDown at run
  obtain ⟨⟨_, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl⟩ := StartWindDownAccs.unpack_sound bounds unpack
  have room : MathSpecs.StackRoom b.tx.sPre 41 := ⟨show 41 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  have valid : SpanValid (AccountView.dataPtr (b.tx.slotPtr 0)) Market.size := b.mkt_spanValid
  dsimp only at run
  svm_peel_body run using room
  exact hmem.weaken fun _ hx => valid.inSpan_sub (w := 1) (by decide)
    (AccountFrameAuto.WallOf.inSpan_of_wspan (valid.subspan (by decide)) (by decide) hx)
theorem startWindDown_pres (w : TypedWorld) : HandlerPres w .startWindDown :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, -, -, ⟨a, ha, hO, hS, hR⟩, -⟩ := handleStartWindDown_spec hB hRun
    exact stepFacts_slot hInv b.mkt_some b.mkt_size
      (slot_dirty (b.allNonDup 0) b.mkt_some b.mkt_size (startWindDown_frame hB hRun b))
      (dirtyOK_market_upd hInv b.mkt_some ha (hO.trans b.mkt_owner.symm) (hS.trans b.mkt_size.symm)
        b.mkt_owner b.mkt_size b.mkt_magic (au := ({· with status := STATUS_WINDDOWN})) (fun _ =>
          ⟨rfl, rfl, rfl, fun h =>
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hs =>
            absurd hs (by decide : STATUS_WINDDOWN ≠ STATUS_RESOLVED)⟩⟩) hR)
private theorem initPortfolio_frame (run :
    handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) (b :
    Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p) : ∃ old, c.accts b.pflKey = some old ∧ old.data.size =
    PflOff.size.toNat ∧ byteArrayReadU32 old.data 0 = 0 ∧ MemStackOr b.tx.sPre t (inSpan b.pflData PflOff.size) :=
    by
  let slots := b.tx
  simp only [handleInitPortfolio, Lifecycle.InitPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at run
  svm_peel_prefix run with slots
  have nd := b.allNonDup
  obtain ⟨⟨⟩, _, chkFresh, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, -, old, hold, -, hSz, hMag0, hv⟩ := fresh_slot b.tx (nd 1) (by decide) chkFresh
  have high : b.tx.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  change SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO slots.specs 1)) PflOff.size at hv
  refine ⟨old, hold, hSz, hMag0, ?_⟩
  change MemStackOr b.tx.sPre t
    (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO slots.specs 1)) PflOff.size)
  dsimp only at run
  svm_symexec run using [zeroWordsRun]
  svm_frame_close
theorem initPortfolio_pres (w : TypedWorld) : HandlerPres w .initPortfolio :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, _, ⟨aPost, haPost, _, hSz, hHdr, hLegs⟩, _⟩ := handleInitPortfolio_spec hB hRun
    obtain ⟨old, hold, hOldSz, hMag0, hMem⟩ := initPortfolio_frame hRun b
    refine stepFacts_slot hInv hold hOldSz (slot_dirty (b.allNonDup 1) hold hOldSz hMem)
      (dirtyOK_of hold haPost (absurd · (not_mkt hSz)) (fun _ _ => ?_) (absurd · (not_mkt hOldSz))
        (absurd · (not_retired hMag0)))
    unfold PflMmExact TypedChainComposition.legSum pflOf legOf
    rw [hHdr]
    refine (List.sum_eq_zero_iff_forall_eq_nat.mpr fun x hx => ?_).symm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [hLegs j (List.mem_range.mp hj)]
    rfl
private theorem setPortfolioMatcher_frame (bounds : AgaveTxBounds c metas signers ix) (run :
    handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) (b0 :
    Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p) : ∃ old, c.accts b0.pflKey = some old ∧
    old.owner = p ∧ old.data.size = PflOff.size.toNat ∧ byteArrayReadU32 old.data 0 = MAGIC_PORTFOLIO ∧ MemStackOr
    b0.tx.sPre t (inSpan b0.pflData PflOff.size) := by
  unfold handleSetPortfolioMatcher at run
  obtain ⟨⟨_, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound bounds unpack
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨⟨⟩, _, chkM, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, old, hold, hOwn, sz, hMag, hv⟩ := b.tx.lift_checkOwnedMagic (b.allNonDup 0) (by decide) chkM
  svm_peel_body run
  have hSub : ∀ x, inSpan (b.tx.dataPtr 0 + PortfolioHeader.matcherCtxOff) 32 x →
      inSpan (b.tx.dataPtr 0) PflOff.size x := fun _ => hv.inSpan_sub (by decide)
  refine ⟨old, hold, hOwn, sz, hMag, ?_⟩
  split at run
  · obtain ⟨w1, _, cursor, run⟩ := (bind_ok_iff ..).mp run
    rw [PureM.eq_state (PureM.bind (PureM.rawLoadU8 _) fun _ => PureM.ite _
      (fun _ => PureM.bind (PureM.rawLoadU64 _) fun _ => PureM.pure _) fun _ => PureM.pure _) cursor] at run
    obtain ⟨nd, _, chk, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, rfl⟩ := (isNonDupAcc_ok_iff ..).mp chk
    obtain ⟨_, run⟩ := bind_require_ok run
    exact (PeelFrameAuto.pubkeyCopy_memStackOr (hv.field_noWrap (by decide)).2.1 run).weaken hSub
  · exact (PeelFrameAuto.zeroWords_memStackOr_span (hv.subspan (by decide)) (by decide) run).weaken hSub
theorem setPortfolioMatcher_pres (w : TypedWorld) : HandlerPres w .setPortfolioMatcher :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ metas _ _ _ hB hInv hRun => by
    obtain ⟨b, old, hold, _, _, aPost, haPost, _, hSz, hHdrPost, hSlotsPost, _⟩ :=
      handleSetPortfolioMatcher_spec hB hRun
    obtain ⟨old', hold', hOwn, hOldSz, hMag, hMem⟩ := setPortfolioMatcher_frame hB hRun b
    cases hold.symm.trans hold'
    refine stepFacts_slot hInv hold hOldSz (slot_dirty (b.allNonDup 0) hold hOldSz hMem) ?_
    have size := hOldSz.trans (congrArg UInt64.toNat portfolioLayout_totalSize)
    apply dirtyOK_portfolio_upd hInv hold haPost (hSz.trans size.symm) hOwn size hMag
      (au := fun f => {f with matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero})
      (fun _ => ⟨rfl, rfl⟩) hHdrPost
    intro j hj
    have bound : j < portfolioLayout.count.toNat := hj
    rw [← portfolioLayout.slotListBytes_getElem aPost.data bound,
      ← portfolioLayout.slotListBytes_getElem old.data bound]
    simp only [hSlotsPost]
/-! ## 4. Op 4 (`updateOracle`) -/
private def oracleWriteSpan (mData : Ptr) (x : UInt64) : Prop :=
  inSpan (mData + Market.markPriceOff) 16 x ∨ inSpan (mData + Market.kLongOff) 16 x
private def mktInvFields (m : Market) :=
  (m.adlLong, m.adlShort, m.maxFrontBps, m.realizedPool, m.insFronted, m.status, m.resolvedNum, m.resolvedDen)
private theorem mktGlobalInv_of_fields {m m' : Market} (h : mktInvFields m' = mktInvFields m) (hm : MktGlobalInv m) :
    MktGlobalInv m' := by
  simp only [mktInvFields, Prod.mk.injEq] at h
  simp only [MktGlobalInv, h]
  exact hm
/-- What `dirtyOK_market` needs of a rewritten market record `m'` with predecessor `m`. -/
private def MktKeep (m' m : Market) : Prop :=
  m'.dex = m.dex ∧ mktFrozenFields m' = mktFrozenFields m ∧ m'.magic = m.magic ∧ (MktGlobalInv m → MktGlobalInv m')
private theorem MktKeep.congr {m1 m2 m : Market} (h : m1 = m2) (k : MktKeep m2 m) : MktKeep m1 m := h ▸ k
/-- The oracle writes keep everything `dirtyOK_market` needs. -/
private theorem oracle_keep {s1 s2 : SvmState} {base : Ptr} (hv : SpanValid base Market.size) (hMem : MemStackOr s1 s2
    (oracleWriteSpan base)) : MktKeep (Market.read s2 base) (Market.read s1 base) := by
  unfold oracleWriteSpan at hMem
  have h : (Market.read s2 base).dex = (Market.read s1 base).dex ∧
      mktFrozenFields (Market.read s2 base) = mktFrozenFields (Market.read s1 base) ∧
      (Market.read s2 base).magic = (Market.read s1 base).magic ∧
      mktInvFields (Market.read s2 base) = mktInvFields (Market.read s1 base) := by
    simp only [mktFrozenFields, mktAuthKeys, marketRules, mktInvFields, Prod.mk.injEq, MarketRules.mk.injEq]
    svm_pres_close
  exact ⟨h.1, h.2.1, h.2.2.1, mktGlobalInv_of_fields h.2.2.2⟩
private theorem adjacentWrite {p q x : Ptr} (hq : q = p + 8) (hv : SpanValid p 16)
    (h : WSpan p 8 x ∨ WSpan q 8 x) : inSpan p 16 x := by
  apply (WSpan.iff_inSpan (Nat.le_of_lt hv.2)).mp
  rcases h with h | h
  · exact h.mono (by decide)
  · subst q
    exact h.of_shift (c := 8)

private theorem sidePay_writes {m delta : UInt64} {side : Bool} {s t : SvmState}
    (room : MathSpecs.StackRoom s 24) (run : applySidePay m side delta s = .ok () t) :
    SymFrame (fun x => WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) s t := by
  by_cases hz : delta = 0
  · simp only [applySidePay, hz, beq_self_eq_true, ↓reduceIte] at run
    cases run
    exact SymFrame.refl _ _
  unfold applySidePay at run
  cases side
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe.weaken fun _ => Or.symm
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe

private theorem oracle_writes {m x : Ptr} (hv : SpanValid m Market.size)
    (h : (WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) ∨
      WSpan (m + Market.markPriceOff) 8 x ∨ WSpan (m + Market.lastOracleSlotOff) 8 x) : oracleWriteSpan m x := by
  rcases h with k | price
  · exact Or.inr (adjacentWrite (UInt64.add_assoc m Market.kLongOff 8).symm (hv.subspan (by decide)) k)
  · exact Or.inl (adjacentWrite (UInt64.add_assoc m Market.markPriceOff 8).symm (hv.subspan (by decide)) price)

private theorem updateOracle_frame (bounds : AgaveTxBounds c metas signers ix) (run :
    handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) : ∃ b :
    Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p, ∃ old, c.accts b.mktKey = some old ∧ old.owner = p ∧
    old.data.size = Market.size.toNat ∧ (mktOf old).magic = MAGIC_MARKET ∧ metaIsWritable metas b.mktKey = true ∧
    SpanValid b.mktData Market.size ∧ MemStackOr b.tx.sPre t (oracleWriteSpan b.mktData) := by
  unfold handleUpdateOracle at run
  obtain ⟨⟨_, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.UpdateOracleAccs.unpack_sound bounds unpack
  obtain ⟨_, run⟩ := bind_require_ok run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkSigner_ok run
  obtain ⟨⟨⟩, _, wrt, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hWrt, rfl⟩ := b.tx.lift_checkWritable (b.allNonDup 0) wrt
  obtain ⟨⟨⟩, _, owned, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, old, hOld, hOwn, size, hMag, hv⟩ := b.tx.lift_checkOwnedMagic (b.allNonDup 0) (by decide) owned
  have room : MathSpecs.StackRoom b.tx.sPre 1040 := ⟨show 1040 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  svm_symexec run 3
  obtain ⟨clk, frame, stack, run⟩ := stepKernelClock (Nat.le_trans (by decide) room.1) run
  have high := Nat.le_trans stack.2 room.2
  have clockWrites := (frame.to_memStackOr room.2).weaken (w2 := oracleWriteSpan b.mktData) fun _ h => h.elim
  refine ⟨b, old, hOld, hOwn, size, hMag, hWrt, hv, clockWrites.trans_same ?_⟩
  svm_symexec +split run using [sidePay_writes]
  all_goals
    apply (hframe.to_memStackOr high).weaken
    intro x hx
    apply oracle_writes hv
    rcases hx with before | slot
    · first
      | exact Or.inr (Or.inl before)
      | exact before.elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr slot)
theorem updateOracle_pres (w : TypedWorld) : HandlerPres w .updateOracle :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun c metas signers ix t hB hInv hRun => by
    obtain ⟨b, old, hold, hOwn, hSz, hMag, hWrt, hv, hMem⟩ := updateOracle_frame hB hRun
    have hFrame := slot_dirty (b.allNonDup 0) hold hSz (hMem.weaken fun _ hx => by
      rcases hx with hx | hx <;> exact hv.inSpan_sub (by decide) hx)
    let post := commitTx c metas signers t
    let wire : TxCommitAuto.ChainWireEnv c w.progId handleUpdateOracle metas signers ix 2 post :=
      ⟨b.tx, t, hRun, rfl⟩
    have nd := b.allNonDup 0
    have writable : metaIsWritable metas (wire.slots.key 0) = true := hWrt
    have read := TxCommitAuto.commit_mem_to_acct wire ⟨hFrame⟩ (j := 0) nd (Or.inl writable)
    have hPost : post.accts (wire.slots.key 0) = some (post.acctOrEmpty (wire.slots.key 0)) := by
      svm_commit_wire with wire
    obtain rfl : b.tx.acct 0 = old := acct_eq b.tx hold
    have fit := Nat.le_of_eq hSz.symm
    have hRead := read.struct (svm_codec Market) fit
    have hPre := Market.readBytes_eq_read_pre b.tx nd fit
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id hInv
    refine stepFacts_slot hInv hold hSz hFrame
      (dirtyOK_market hold hPost read.owner_eq read.data_size_eq ⟨hOwn, hSz, hMag⟩ ?_
        (hMk _ _ hold ⟨hOwn, hSz, hMag⟩))
    exact MktKeep.congr hRead (m := Market.readBytes (b.tx.acct 0).data) (hPre ▸ oracle_keep hv hMem)
/-! ## 5. Op 19 `closeAccount_pres` -/
private theorem lamports_disj_inSlotHeaderOrData (b : TxSlotBundle c metas signers ix p k) {i
    : Fin k} (ndi : b.nonDup i = true) (j : Nat) (hj : j < metas.length) (hndj : ((txAccSpecs c metas signers)[j]'(by
    rw [txAccSpecs_length]
    exact hj)).isDup = false) : ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO
    (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ inSpan (b.slotPtr i.val +
    ABI.accLamportsOffset) 8 x := by
  intro x hx hLam
  have hIi := serializeTx_slot_info c metas signers ix p b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i ndi)
  have hIj := serializeTx_slot_info c metas signers ix p b.hB hj hndj
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  unfold inSpan TxSlotBundle.slotPtr TxSlotBundle.specs at hLam
  rw [u64_add_toNat_noWrap (by omega)] at hLam
  by_cases hEq : i.val = j
  · subst hEq
    unfold inSlotHeaderOrData inSpanNat AccountView.dataPtr at hx
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hx
    omega
  · have hFullJ := inSlotHeaderOrData_sub_inSlotFull hIj.2.1 hx
    unfold inSlotFull inSpanNat at hFullJ
    rcases serializeTx_nonDup_disj_slots c metas signers ix p b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hEq (b.hNonDup i ndi) hndj with h | h <;> omega
private theorem lamports_avoid (b : TxSlotBundle c metas signers ix p n)
    {i : Fin n} (canonical : b.nonDup i = true) {D : Pubkey → Prop} :
    SlotsAvoid c metas signers D (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8) :=
  fun j hj nd _ => lamports_disj_inSlotHeaderOrData b canonical j hj nd

private theorem setLamports_memStackOr (b : TxSlotBundle c metas signers ix p k) {i : Fin k}
    (ndi : b.nonDup i = true) {v : UInt64} {s t : SvmState} (h : AccountView.setLamports (b.slotPtr i.val) v s = .ok
    () t) : MemStackOr s t (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8) := by
  have hIi := b.slot_info ndi
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  obtain rfl := (rawStoreU64_ok_iff ..).mp h
  have hNW : (b.slotPtr i.val + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  exact fun x hx => mem_writeU64_outside_span s _ x v hNW (fun hIn => hx (Or.inr hIn))
private theorem closeTailFrame (b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p)
    (hOwnPre : (b.tx.acct 0).owner = p) (closeSize : UInt64)
    (hSzVal : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = closeSize) (fit4 : 4 ≤ closeSize.toNat)
      (align8 : closeSize.toNat % 8 = 0)
      (hRun : (do
        zeroWordsRun (AccountView.dataPtr (b.tx.slotPtr 0)) (closeSize >>> 3)
        PortfolioHeader.set_magic (AccountView.dataPtr (b.tx.slotPtr 0)) MAGIC_CLOSED
        let accLam ← AccountView.lamports (b.tx.slotPtr 0)
        let destLam ← AccountView.lamports b.destPtr
        AccountView.setLamports b.destPtr (← checkedAdd64 destLam accLam)
        AccountView.setLamports (b.tx.slotPtr 0) 0) b.tx.sPre = .ok () t) :
      ∃ old, c.accts b.accKey = some old ∧ old.owner = p ∧ old.data.size = closeSize.toNat ∧
      t.readU32 b.accData = MAGIC_CLOSED ∧ MemStackOr b.tx.sPre t (fun x => b.tx.inDirtyDataSlots [0] x ∨
        inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x) := by
  have ni : b.tx.nonDup 0 = true := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
    (s := b.tx.sPre) (MemStackOr.refl _ _) ni
  change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
  rw [hSzVal] at info
  obtain ⟨old, hold⟩ : ∃ old, c.accts b.accKey = some old := by
    cases he : c.accts (b.tx.key 0) with
    | none =>
      have h0 : (b.tx.acct 0).data.size = 0 := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, he]
      omega
    | some old => exact ⟨old, he⟩
  have hs : old.data.size = closeSize.toNat := by rw [← acct_eq b.tx (i := 0) hold, info]
  have hv := b.tx.slot_dataSpanValid_of_eq ni hSzVal
  obtain ⟨⟨⟩, s0, zero, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s1, setMag, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hFitM : PortfolioHeader.magicOff.toNat + 4 ≤ closeSize.toNat := fit4
  obtain ⟨rm1, w1⟩ := storeU32_at_spec hv hFitM setMag
  have hFr0 : MemStackOr b.tx.sPre s1 (b.tx.inDirtyDataSlots [0]) := slot_dirty ni hold hs
    ((structMemWrites_within hv (by simp) (zeroInit_all_zero_fields _ _ hv align8 zero).1).trans_same
      (structMemWrites_within hv hFitM w1))
  svm_symexec hRun 2
  obtain ⟨⟨_, _⟩, hRun⟩ := bind_checkedAdd64_ok hRun
  obtain ⟨⟨⟩, s2, setDest, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hLam := (setLamports_memStackOr b.tx nj setDest).trans_union (setLamports_memStackOr b.tx ni hRun)
  have h4 : 4 ≤ (b.tx.acct 0).data.size := acct_eq b.tx hold ▸ hs ▸ fit4
  have hm := (hLam.readU32_outside hv hFitM fun x hx => by
    rw [show PortfolioHeader.magicOff = 0 from rfl, u64_add_0] at hx
    have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
      (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x
      (Or.inr (Or.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left h4 _)⟩))
    exact fun h => h.elim (sep nj) (sep ni)).trans rm1
  rw [show PortfolioHeader.magicOff = 0 from rfl, u64_add_0] at hm
  exact ⟨old, hold, acct_eq b.tx (i := 0) hold ▸ hOwnPre, hs, hm,
    hFr0.trans_union hLam |>.weaken fun _ => Or.imp_right Or.symm⟩
private theorem closeAccount_frame (bounds : AgaveTxBounds c metas signers ix) (run :
    handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) : ∃ b :
    Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p, ∃ old, c.accts b.accKey = some old ∧
    old.owner = p ∧ (old.data.size = PflOff.size.toNat ∨ old.data.size = Market.size.toNat) ∧ metaIsWritable metas
    b.accKey = true ∧ t.readU32 b.accData = MAGIC_CLOSED ∧ MemStackOr b.tx.sPre t (fun x => b.tx.inDirtyDataSlots [0]
    x ∨ inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.tx.slotPtr b.destCanon.val +
    ABI.accLamportsOffset) 8 x) := by
  unfold handleCloseAccount at run
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ := Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  have ni : b.tx.nonDup 0 = true := b.acc_nonDup
  dsimp only at run
  svm_peel_body run
  have slot := b.tx.slot_info ni
  have wi := slot.2.2.2.2.2.2.2.2.1.mp hwritable
  have hOwnPre := slot.2.2.2.2.1.symm.trans (hkey.trans b.tx.lift_progId)
  rcases ite_ok run with run | run
  · obtain ⟨sizeB, run⟩ := bind_require_ok run
    obtain ⟨⟨⟩, _, hOwnR, run⟩ := (bind_ok_iff ..).mp run
    rw [((PortfolioHeader.require_owner_ok_iff ..).mp hOwnR).2] at run
    obtain ⟨_, run⟩ := bind_require_ok run
    obtain ⟨⟨⟩, sMid, hFlat, run⟩ := (bind_ok_iff ..).mp run
    obtain rfl := (Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_spec _ _ _ _ hFlat).1
    replace run := bind_pure_ok run
    obtain ⟨old, hold, hOwn, hSz, hMag, hMem⟩ := closeTailFrame b hOwnPre _
      (beq_iff_eq.mp sizeB) (by decide) (by decide) run
    exact ⟨b, old, hold, hOwn, Or.inl hSz, wi, hMag, hMem⟩
  rcases ite_ok run with run | run
  · obtain ⟨sizeB, run⟩ := bind_require_ok run
    svm_symexec run 14
    replace run := bind_pure_ok run
    obtain ⟨old, hold, hOwn, hSz, hMag, hMem⟩ := closeTailFrame b hOwnPre _
      (beq_iff_eq.mp sizeB) (by decide) (by decide) run
    exact ⟨b, old, hold, hOwn, Or.inr hSz, wi, hMag, hMem⟩
  cases run
private theorem ownerLen_pres_of_close_frame (b : TxSlotBundle c metas signers ix p k) {i j :
    Fin k} (ni : b.nonDup i = true) (nj : b.nonDup j = true) {s t : SvmState} (h : MemStackOr s t (fun x =>
    b.inDirtyDataSlots [i.val] x ∨ inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x ∨ inSpan (b.slotPtr j.val +
    ABI.accLamportsOffset) 8 x)) (x : UInt64) (hx : inSlotOwnerDataLen (b.slotPtr i.val) x) : t.mem x = s.mem x := by
  have hi := b.slot_info ni
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have dataStart : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have low : (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr i.val).toNat := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h80 : (80 : UInt64).toNat = 80 := rfl
    unfold inSlotOwnerDataLen inSpanNat at hx
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hx
    omega
  have sep {z : Fin k} (nz : b.nonDup z = true) := lamports_avoid b nz (D := fun _ => False) i.val
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i ni) id x (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx)
  apply h x
  rintro (hStack | ⟨z, hz, _, hIn⟩ | hLam | hLam)
  · omega
  · obtain rfl : z = i := Fin.ext (List.mem_singleton.mp hz)
    exact (Nat.not_le_of_lt low.2) hIn.1
  · exact sep ni hLam
  · exact sep nj hLam
theorem closeAccount_pres (w : TypedWorld) : HandlerPres w .closeAccount :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, old, hold, hOwn, hCase, hWrt, hMagClose, hMem⟩ := closeAccount_frame hB hRun
    have hdr := ownerLen_pres_of_close_frame b.tx b.acc_nonDup b.dest_canon_nonDup hMem
    obtain ⟨aPost, haPost, hPostOwn, hPostSz, -, -, -, hPostU32, -⟩ := b.tx.commitTx_dirty_readback _
      (i := 0) b.acc_nonDup hold hWrt (fun x h => hdr x (Or.inl h)) (fun x h => hdr x (Or.inr h))
    have h4 : 4 ≤ old.data.size := hCase.elim (· ▸ by decide) (· ▸ by decide)
    have hRet : IsRetiredAcct w.progId aPost := ⟨hPostOwn.trans hOwn, hPostSz ▸ h4, by
      rw [hPostU32 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
      exact hMagClose⟩
    exact stepFacts_of_avoid (· = b.accKey) hB hInv hMem
      ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun _ h =>
        congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).union
        ((lamports_avoid b.tx b.acc_nonDup).union (lamports_avoid b.tx b.dest_canon_nonDup)))
      (ne_vault hInv (acctOrEmpty_some_eq hold ▸ hCase.elim (· ▸ by decide) (· ▸ by decide)))
      (absurd · (ne_dex hInv (acctOrEmpty_some_eq hold ▸ hCase.elim (· ▸ by decide) (· ▸ by decide))))
      fun _ h => h ▸
        dirtyOK_of hold haPost (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide))
          (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide)) (fun _ => hRet) fun _ => hRet
/-! ## 6. Op 16 `resolveMarket_pres` -/
/-- Supply the sweep proof with an unused portfolio span below the serialized accounts. -/
private theorem resolveFrame {d m : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (hd : ACC_MEM_LO.toNat ≤ d.toNat) (hm : ACC_MEM_LO.toNat ≤ m.toNat)
    (sep : spansDisjoint d Dex.size m Market.size) : PFrame d m STACK_MEM_HI := by
  have gap : STACK_MEM_HI.toNat + PflOff.size.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨vd, vm, ⟨Nat.le_refl _, by decide⟩, sep, Or.inr (Nat.le_trans gap hd), Or.inr (Nat.le_trans gap hm)⟩

private theorem mktGlobalInv_resolved {m' m : Market} {a d : UInt64} (h : MktGlobalInv m) (hL : m'.adlLong =
    m.adlLong) (hS : m'.adlShort = m.adlShort) (hF : m'.maxFrontBps = m.maxFrontBps) (hI : m'.insFronted = 0) (hN :
    m'.resolvedNum = if a < d then a else d) (hD : m'.resolvedDen = d) : MktGlobalInv m' := by
  refine ⟨hL ▸ h.1, hS ▸ h.2.1, hF ▸ h.2.2.1, Or.inr hI, fun _ => hI, fun _ => ?_⟩
  rw [hN, hD]
  split
  · exact UInt64.le_iff_toNat_le.mp (UInt64.le_of_lt ‹_›)
  · exact Nat.le_refl _
private theorem resolve_sweep (b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix w.progId)
    (pf : PFrame b.dexData b.mktData STACK_MEM_HI) (inv : w.Inv c) {d m : ChainAcct} {s4 : SvmState}
    (hd : c.accts b.dexKey = some d) (hm : c.accts b.mktKey = some m) (hMkt : IsMktAcct w.progId m)
    (linked : (mktOf m).dex = b.dexKey) (hFr : MemStackOr b.tx.sPre s4 (inSpan b.mktData Market.size))
    (dexPre : Dex.read s4 b.dexData = dexOf d) {num den : UInt64}
    (rf4 : Market.read s4 b.mktData = { mktOf m with
      resolvedNum := if num < den then num else den
      resolvedDen := den, status := STATUS_RESOLVED, insFronted := 0 })
    (run : Core.Kernels.sweepResolvedDust b.dexData b.mktData s4 = .ok () t) :
    MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
      (b.dexKey = w.dexKey → DexPresFields (Dex.read t b.dexData) (dexOf d)) ∧
      (Market.read t b.mktData).dex = (mktOf m).dex ∧
      ((mktOf m).dex = w.dexKey → MktKeep (Market.read t b.mktData) (mktOf m)) := by
  have writes := TypedTradeWire1.sweepResolvedDust_frame pf run
  have ident := (TypedTradeWire1.sweepResolvedDust_id pf run).1
  have dexId : (Dex.read t b.dexData).magic = (dexOf d).magic := ident.1.trans (congrArg Dex.magic dexPre)
  have marketMagic : (Market.read t b.mktData).magic = (mktOf m).magic := by
    rw [ident.2.1, rf4]
  have marketDex : (Market.read t b.mktData).dex = (mktOf m).dex := by
    rw [ident.2.2.1, rf4]
  have touched : MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (hFr.weaken fun _ => Or.inr).trans_same (writes.weaken fun _ h =>
      h.imp (Percolator.Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
        (Percolator.Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide)))
  have preserve (key : b.dexKey = w.dexKey) :
      KeepsInv (dexOf d) (Market.read s4 b.mktData) (Dex.read t b.dexData) (Market.read t b.mktData) := by
    obtain ⟨dA, -, hD, -, -, conserved, -, -, -, -, -, -, hMarket, -⟩ := id inv
    have hC : DexBucketsConserved (dexOf d) :=
      Option.some.inj (hD.symm.trans (key ▸ hd)) ▸ conserved
    have prev := hMarket _ _ hm hMkt (linked.trans key)
    have next : MktGlobalInv (Market.read s4 b.mktData) := by
      rw [rf4]
      exact mktGlobalInv_resolved prev rfl rfl rfl rfl rfl rfl
    obtain ⟨_, _, readback, facts⟩ := sweepResolvedDust_preserves_inv (pf.leg (i := 0) (by decide))
      s4 t dexPre rfl rfl rfl next hC run
    simpa only [readback.rd, readback.rm] using facts
  refine ⟨touched, ?_, marketDex, ?_⟩
  · intro key
    obtain ⟨-, -, mint, vault, balance, conserved⟩ := preserve key
    exact ⟨dexId, mint, vault, balance, fun _ => conserved⟩
  · intro key
    obtain ⟨global, frozen, -⟩ := preserve (linked.symm.trans key)
    rw [rf4] at frozen
    exact ⟨marketDex, frozen, marketMagic, fun _ => global⟩

private theorem resolveFields {base num den : UInt64} {s t : SvmState} {tail : SolanaM Unit}
    (valid : SpanValid base Market.size) (run : (do
      Market.set_resolvedNum base num
      Market.set_resolvedDen base den
      Market.set_status base STATUS_RESOLVED
      Market.set_insFronted base 0
      tail) s = .ok () t) :
    ∃ mid, tail mid = .ok () t ∧ MemStackOr s mid (inSpan base Market.size) ∧
      Market.read mid base = {Market.read s base with
        resolvedNum := num
        resolvedDen := den, status := STATUS_RESOLVED, insFronted := 0} := by
  svm_peel_body run with writes
  refine ⟨_, run, ?_, ?_⟩
  · svm_frame_close
  · simp only [hupdate_3, hupdate_2, hupdate_1, hupdate]

private theorem resolveMarket_frame (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    ∃ b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix w.progId, ∃ d m,
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧
      IsDexAcct w.progId d ∧ IsMktAcct w.progId m ∧
      MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
      (b.dexKey = w.dexKey → DexPresFields (Dex.read t b.dexData) (dexOf d)) ∧
      (Market.read t b.mktData).dex = (mktOf m).dex ∧
      ((mktOf m).dex = w.dexKey → MktKeep (Market.read t b.mktData) (mktOf m)) := by
  unfold handleResolveMarket at run
  obtain ⟨⟨_, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.ResolveMarketAccs.unpack_sound bounds unpack
  have ni := b.allNonDup 0
  have nj := b.allNonDup 1
  obtain ⟨⟨⟩, _, chkD, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, d, hd, hDOwn, sd, hDMag, vd⟩ := b.tx.lift_checkOwnedMagic ni (by decide) chkD
  obtain ⟨⟨⟩, _, chkM, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, m, hm, hMOwn, sm, hMMag, vm⟩ := b.tx.lift_checkOwnedMagic nj (by decide) chkM
  have ds : Dex.size.toNat ≤ (b.tx.acct 0).data.size := acct_eq b.tx hd ▸ sd ▸ Nat.le_refl _
  have ms : Market.size.toNat ≤ (b.tx.acct 1).data.size := acct_eq b.tx hm ▸ sm ▸ Nat.le_refl _
  have dp := acct_eq b.tx hd ▸ Dex.readBytes_eq_read_pre b.tx ni ds
  have mp := acct_eq b.tx hm ▸ Market.readBytes_eq_read_pre b.tx nj ms
  have disj := b.tx.lift_disj_data (by decide : (0 : Fin 2) ≠ 1) ni nj ds ms
  obtain ⟨⟨⟩, _, checkLink, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨link, rfl⟩ := (Market.require_dex_ok_iff ..).mp checkLink
  have keyRead : readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 0)) = b.dexKey :=
    b.tx.lift_read_keyPtr (i := 0) ni
  change (Market.read b.tx.sPre (b.tx.dataPtr (1 : Fin 2).val)).dex =
    readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 0)) at link
  have linked : (mktOf m).dex = b.dexKey := by
    change (Market.readBytes m.data).dex = b.dexKey
    rw [mp]
    exact link.trans keyRead
  svm_symexec run 10
  obtain ⟨s₄, run, hFr, rf4⟩ := resolveFields vm run
  have dexPre : Dex.read s₄ b.dexData = dexOf d :=
    (Dex.read_eq_of_memStackOr vd hFr (fun _ hx hy => not_inSpan_of_spansDisjoint disj hy hx)).trans dp.symm
  have above {i : Fin 2} (nd : b.tx.nonDup i = true) : ACC_MEM_LO.toNat ≤ (b.tx.dataPtr i.val).toNat :=
    Nat.le_trans (b.tx.slot_info nd).1 (slot_data_span (w := 0) nd (Nat.zero_le _)).1
  have pf := resolveFrame vd vm (above ni) (above nj) disj
  have hMkt : IsMktAcct w.progId m := ⟨hMOwn, sm, hMMag⟩
  rw [← mp] at rf4
  exact ⟨b, d, m, hd, hm, ⟨hDOwn, sd, hDMag⟩, hMkt, resolve_sweep b pf inv hd hm hMkt linked hFr dexPre rf4 run⟩

theorem resolveMarket_pres (w : TypedWorld) : HandlerPres w .resolveMarket :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, d, m, hd, hm, hDl, hMl, hMem, hDexF, link, keep⟩ := resolveMarket_frame hB hInv hRun
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id hInv
    refine stepFacts_dexMkt hInv (b.allNonDup 0) (b.allNonDup 1) b.dex_writable b.mkt_writable hd hm hDl
      hMl.2.1 hMem hDexF fun _ hm' hO hS hR => ?_
    by_cases tracked : (mktOf m).dex = w.dexKey
    · exact dirtyOK_market hm hm' hO hS hMl (MktKeep.congr hR (keep tracked)) (hMk _ _ hm hMl)
    · exact DirtyOK.of_lookups hm hm' (fun _ key => (tracked ((congrArg Market.dex hR).trans link ▸ key)).elim)
        (fun pfl _ => absurd pfl (not_pfl (hS.trans hMl.2.1))) (fun _ key => (tracked key).elim)
        (absurd · (not_retired hMl.2.2))
/-! ## 7. Op 2 `createMarket_pres` -/
private theorem pureFundingCM (cfg : UInt64) : PureM (Percolator.Core.Kernels.checkFundingCfg cfg) := by
  unfold Percolator.Core.Kernels.checkFundingCfg
  apply PureM.ite <;> intro _
  · exact PureM.require _ _
  · exact PureM.pure _
private theorem afterFeeChecks {α : Type} {c : Prop} [Decidable c] {test : Bool} {err ptr : UInt64}
    {tail : Unit → SolanaM α} {s t : SvmState} {r : α}
    (run : (if c then (do
      SolanaM.require test err
      let empty ← Percolator.Core.Kernels.pubkeyIsZero ptr
      SolanaM.require (!empty) err >>= tail) else tail ()) s = .ok r t) : tail () s = .ok r t := by
  split at run
  · obtain ⟨_, next⟩ := bind_require_ok run
    obtain ⟨_, _, next⟩ := bind_pureM_ok (PeelFrameAuto.pureM_pubkeyIsZero _) next
    exact (bind_require_ok next).2
  · exact run
private theorem marketBirthInv {s : SvmState} {ix : LeanSVM.ByteSlice} {m : Market}
    (birth : TypedCoreExactRules.BirthRules s ix m) : MktGlobalInv m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, front, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, status, long, short, -, -, -, -, -, -, -, -, ins, -⟩ := birth
  exact ⟨UInt64.le_of_eq long, UInt64.le_of_eq short, front, Or.inr ins, fun _ => ins,
    fun resolved => absurd (status.symm.trans resolved) (by decide)⟩

private theorem marketAuthorities {m p len cfg : UInt64} {s t : SvmState}
    (vm : SpanValid m Market.size) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (do
      if len >= 113 then Market.copy_rewardRecipient m (p + 81)
      Market.set_fundingCfg m cfg
      if len >= 155 then Market.copy_insuranceAuth m (p + 123)
      if len >= 187 then Market.copy_bufferAuth m (p + 155)) s = .ok () t) :
    MemStackOr s t (inSpan m Market.size) := by
  svm_symexec +split run
  all_goals svm_frame_close

private theorem createMarket_inv {s : SvmState} (b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p)
    (size : (b.tx.acct 1).data.size = Market.size.toNat)
    (h : handleCreateMarket ACC_MEM_LO b.tx.sPre = .ok () s) : MktGlobalInv (Market.read s b.mktData) := by
  obtain ⟨_, _, _, _, _, _, unpack, birth⟩ := TypedCoreExactRules.handleCreateMarket_birth_rules _ _ _
    (show 400 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) h
  obtain ⟨_, _, rfl, rfl, _, _, _, _⟩ := Lifecycle.CreateMarketAccs.unpack_sound b.tx.hB unpack
  apply marketBirthInv (birth _)
  exact (b.tx.slot_spanValid (b.allNonDup 1)).1.mono (by
    rw [size]
    decide)
private theorem createMarket_frame (bounds : AgaveTxBounds c metas signers ix) (run :
    handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) : ∃ b :
    Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, ∃ d oldM, c.accts b.dexKey = some d ∧ c.accts b.mktKey =
    some oldM ∧ IsDexAcct p d ∧ oldM.data.size = Market.size.toNat ∧ (mktOf oldM).magic = 0 ∧ metaIsWritable metas
    b.dexKey = true ∧ metaIsWritable metas b.mktKey = true ∧ MemStackOr b.tx.sPre t (fun x => inSpan b.dexData
    Dex.size x ∨ inSpan b.mktData Market.size x) := by
  unfold handleCreateMarket at run
  obtain ⟨⟨_, _, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds unpack
  let i : Fin 4 := 0
  let j : Fin 4 := 1
  have ni := b.allNonDup i
  have nj := b.allNonDup j
  obtain ⟨_, run⟩ := bind_require_ok run
  obtain ⟨⟨⟩, _, hWrtD, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hWrtDC, rfl⟩ := b.tx.lift_checkWritable ni hWrtD
  obtain ⟨⟨⟩, _, chkD, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, d, hd, hDOwn, sd, hDMag, vd⟩ := b.tx.lift_checkOwnedMagic ni (by decide) chkD
  obtain ⟨⟨⟩, _, chkM, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, hWrtM, oldM, hm, -, sm, hOldMMag, vm⟩ := fresh_slot b.tx nj (by decide) chkM
  obtain ⟨⟨⟩, _, matchMint, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (Dex.require_quoteMint_ok_iff ..).mp matchMint
  svm_peel_fast run
  obtain ⟨_, f, cfg, run⟩ := Percolator.Verify.KernelSpecs.do_if_val_jp_ok run
  obtain rfl : f = b.tx.sPre := by
    split at cfg
    · exact (loadU64_ok_iff ..).mp cfg |>.2
    · exact (pure_ok_iff ..).mp cfg |>.2
  obtain ⟨maxFrontBps, bps, front, run⟩ := Percolator.Verify.KernelSpecs.do_if_val_jp_ok run
  obtain rfl : bps = b.tx.sPre := by
    split at front
    · exact (loadU16_ok_iff ..).mp front |>.2
    · exact (pure_ok_iff ..).mp front |>.2
  obtain ⟨_, run⟩ := bind_require_ok run
  obtain ⟨hFront, run⟩ := bind_require_ok run
  replace run := afterFeeChecks run
  dsimp only at run
  repeat obtain ⟨_, run⟩ := bind_require_ok run
  iterate 2 obtain ⟨_, run⟩ := bind_checkedAdd64_ok run
  repeat obtain ⟨_, run⟩ := bind_require_ok run
  obtain ⟨_, _, run⟩ := bind_pureM_ok (pureFundingCM _) run
  have room : MathSpecs.StackRoom b.tx.sPre (8 + 41) :=
    ⟨(by decide : 8 + 41 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩
  obtain ⟨_, mid, _, _, _, mem, budget, run⟩ := step_mulDiv64Ceil (Nat.le_trans (by decide) room.1) run
  have mulStep := AccountFrameAuto.StepFrame.of_symexec mem budget
  obtain ⟨_, run⟩ := bind_require_ok run
  svm_symexec run 1
  obtain ⟨⟨_, _⟩, run⟩ := bind_checkedAdd64_ok run
  obtain ⟨⟨⟩, u, setId, run⟩ := (bind_ok_iff ..).mp run
  have idStep := AccountFrameAuto.StepFrame.of_storeU64 setId
  svm_step_compose [mulStep, idStep] => initStep
  have hUSp := initStep.room_after (need := 41) room
  have memMid := mulStep.to_memStackOr room.2
  have fId := (memMid.weaken fun _ h => h.elim).trans_same
    (Dex.set_nextMarketId_memStackOr_struct _ _ _ _ vd setId)
  have fMkt : MemStackOr u t (inSpan b.mktData Market.size) := by
    change MemStackOr u t (inSpan (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size)
    change SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size at vm
    generalize (AccountView.dataPtr (b.tx.slotPtr 1)) = mData at run vm ⊢
    have low := hUSp.1
    have high := hUSp.2
    svm_symexec run using [zeroWordsRun, stepKernelClock]
    have writes : MemStackOr u u₂₂ (inSpan mData Market.size) := by svm_frame_close
    exact writes.trans_same (marketAuthorities vm (Nat.le_trans hstack.2 high) run)
  exact ⟨b, d, oldM, hd, hm, ⟨hDOwn, sd, hDMag⟩, sm, hOldMMag, hWrtDC, hWrtM,
    (fId.weaken fun _ => Or.inl).trans_same (fMkt.weaken fun _ => Or.inr)⟩
theorem createMarket_pres (w : TypedWorld) : HandlerPres w .createMarket :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, d, oldM, hd, hm, hDl, sm, hMag0, hDWrt, hMWrt, hMem⟩ := createMarket_frame hB hRun
    have market := createMarket_inv b (acct_eq b.tx hm ▸ sm) hRun
    obtain ⟨_, _, old, dex, -⟩ := handleCreateMarket_spec hB hRun
    cases hd.symm.trans old
    exact stepFacts_dexMkt hInv (b.allNonDup 0) (b.allNonDup 1) hDWrt hMWrt hd hm hDl sm hMem
      (fun _ => dex ▸ ⟨rfl, rfl, rfl, rfl, id⟩)
      fun _ hm' _ hS hR => dirtyOK_of hm hm' (fun _ _ => hR ▸ market)
        (absurd · (not_pfl (hS.trans sm))) (fun h => absurd (h.2.2.symm.trans hMag0) (by decide))
        (absurd · (not_retired hMag0))
/-! ## 8. Op 0 `initDex_pres` (system transfer / allocate / assign and token `InitializeAccount3` CPIs) -/
private theorem pureM_unpack_initDex (i : Ptr) : PureM (Lifecycle.InitDexAccs.unpack i) := by
  unfold Lifecycle.InitDexAccs.unpack LeanSVM.Verify.unpack6
  exact PureM.bind (PureM.parseStrict6 i _) fun _ => PureM.pure _
private theorem pureUninitCM (a : AccountView) (e : UInt64) : PureM (checkUninitErr a e) :=
  PeelFrameAuto.pureM_checkUninitErr a e
private theorem core_checkTokenProg_ok {tokProg : AccountView} {s s' : SvmState}
    (h : Percolator.Core.Kernels.checkTokenProg tokProg s = .ok () s') :
    accKey s tokProg = splTokenProgId ∧ s' = s :=
  (TypedVaultSpecs.kernel_checkToken_iff tokProg s s').mp h

private theorem withinSlot_full {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {base
    size x : Ptr} (h : WithinSlot b i base size) (hx : inSpan base size x) : inSlotFull (b.slotPtr i.val) (b.acct
    i).data.size x := by
  unfold WithinSlot slotSize inSpan inSlotFull inSpanNat at *
  omega
private theorem initDex_genesis_frame {base mint vault : Ptr} {bump decimals freeze : UInt8}
    {s t : SvmState} (hv : SpanValid base Dex.size)
    (run : (do
      zeroWordsRun base (Dex.size >>> 3)
      Dex.set_magic base MAGIC_DEX
      Dex.set_vaultBump base bump
      Dex.set_decimals base decimals
      Dex.set_allowFreeze base freeze
      Dex.copy_quoteMint base mint
      Dex.copy_vaultPda base vault
      Dex.set_nextMarketId base 1) s = .ok () t) :
    MemStackOr s t (inSpan base Dex.size) := by
  obtain ⟨⟨⟩, mid, zero, run⟩ := (bind_ok_iff ..).mp run
  have hzero := structMemWrites_within hv (by decide) (zeroInit_all_zero_fields _ _ hv (by decide) zero).1
  svm_symexec run
  exact hzero.trans_same (by svm_frame_close)
private theorem cpiFree_unpack_initDex (i : Ptr) : CpiHandlerFree (Lifecycle.InitDexAccs.unpack i) := by
  prove_cpi_free
private theorem cpiFree_requireWritable (a : AccountView) : CpiHandlerFree (AccountView.requireWritable a) := by
  prove_cpi_free
private theorem cpiFree_checkFresh (a : AccountView) (p n : UInt64) : CpiHandlerFree (AccountView.requireWritable a
    >>= fun _ => checkOwned a p n >>= fun _ => checkUninitErr a) := by
  prove_cpi_free

private theorem fresh_vault_dirty {w : TypedWorld} {c post : AccountDb} {key : Pubkey} {token : ChainAcct}
    (oldEmpty : ∀ a, c.accts key = some a → a.data.size = 0)
    (lookup : post.accts key = some token) (size : token.data.size = 165) : DirtyOK w c post key where
  mkt _ h hm _ := absurd hm (not_mkt (sz := 165) (Option.some.inj (lookup.symm.trans h) ▸ size))
  pfl _ h hp _ := absurd hp (not_pfl (sz := 165) (Option.some.inj (lookup.symm.trans h) ▸ size))
  fmkt a h hm _ := absurd hm (not_mkt (sz := 0) (oldEmpty a h))
  fret a h hr := by
    have := oldEmpty a h
    have := hr.2.1
    omega

private theorem initDex_commit
    (b : Lifecycle.InitDexAccs.Bundle c metas signers ix w.progId) (hInv : w.Inv c)
    {oldD : ChainAcct} (hd : c.accts b.dexKey = some oldD) (sd : oldD.data.size = Dex.size.toNat)
    (hOldDMag : byteArrayReadU32 oldD.data 0 = 0) (dexRead : SlotReadback b.tx sPost 0)
    (hWrtV : metaIsWritable metas b.vaultPdaKey = true) (hVaultPreSz0 : (b.tx.acct 3).data.size = 0)
    (hDLPostV : sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165)
    (hFrame : MemStackOr b.tx.sPre sPost (fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan b.dexData Dex.size x ∨ b.tx.inDirtySlots [3] x)) :
    StepFacts w (.live .initDex) c (commitTx c metas signers sPost) := by
  let v : Fin 6 := 3
  have nd := b.allNonDup
  have hds : (b.tx.acct 0).data.size = Dex.size.toNat := acct_eq b.tx hd ▸ sd
  have hdPost := dexRead.lookup
  have hdPostSz := dexRead.data_size_eq.trans (congrArg (·.data.size) (acct_eq b.tx hd))
  have hvPost : (commitTx c metas signers sPost).accts b.vaultPdaKey = some (readChainAcctFromSlot sPost
      b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct v).executable) :=
    commitTx_writable_at_slot c metas signers sPost hWrtV (Nat.lt_of_lt_of_le v.isLt b.tx.hLen) rfl
      (b.tx.hNonDup v (nd v))
  have hvPostSz : (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct v).executable).data.size = 165 := by
    rw [readChainAcctFromSlot_size, hDLPostV]
    rfl
  have hv0 {a} (h : c.accts b.vaultPdaKey = some a) : a.data.size = (0 : UInt64).toNat :=
    acct_eq b.tx (i := v) h ▸ hVaultPreSz0
  have hDNeDex : w.dexKey ≠ b.dexKey := by
    obtain ⟨dA, -, hdA, hDl, -⟩ := id hInv
    rintro e
    cases (e ▸ hdA).symm.trans hd
    exact absurd (hDl.2.2.symm.trans hOldDMag) (by decide)
  let dirty : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have avoidDex : SlotsAvoid c metas signers dirty (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0])
      (fun i hi => Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))).mono
      fun _ hx => in_slot_dirty (nd 0) (List.mem_singleton_self 0) hd sd hx
  have avoidVaultDirty : SlotsAvoid c metas signers dirty (b.tx.inDirtySlots [3]) :=
    SlotsAvoid.of_dirtySlots (b := b.tx) fun i hi => Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have dex : DirtyOK w c (commitTx c metas signers sPost) b.dexKey :=
    DirtyOK.sized hd hdPost (sd ▸ by decide) (hdPostSz.trans sd ▸ by decide) (hdPostSz.trans sd ▸ by decide)
      (absurd · (not_retired hOldDMag))
  have vault : DirtyOK w c (commitTx c metas signers sPost) b.vaultPdaKey :=
    fresh_vault_dirty (fun _ h => hv0 h) hvPost hvPostSz
  have hvD := ne_vault hInv (show (b.tx.acct 0).data.size ≠ 165 from hds ▸ by decide)
  have hvV := ne_vault hInv (show (b.tx.acct v).data.size ≠ 165 from hVaultPreSz0 ▸ by decide)
  have hdV := ne_dex hInv (show (b.tx.acct v).data.size ≠ Dex.size.toNat from hVaultPreSz0 ▸ by decide)
  refine stepFacts_of_avoid (o := .initDex) dirty b.tx.hB hInv hFrame
    (AgaveAuto.SlotsAvoid.union (lamports_avoid b.tx (nd 1)) (avoidDex.union avoidVaultDirty))
    (fun h => h.elim hvD hvV) (fun h => h.elim (absurd · hDNeDex) (absurd · hdV)) ?_
  intro key h
  rcases h with rfl | rfl
  · exact dex
  · exact vault

private theorem core_checkSysProg_ok {sysProg : AccountView} {s s' : SvmState} (h :
    Percolator.Core.Kernels.checkSysProg sysProg s = .ok () s') : accKey s sysProg = systemProgId ∧ s' = s :=
  (checkSystemProgWithErr_ok_iff sysProg PErr.invalidSysProg s s').mp h
private theorem pre_ok {α : Type} {m : SolanaM α} (hf : CpiHandlerFree m) {c metas signers ix p hCpi} {a : α}
    (h : m (serializeTxWithCpi c metas signers ix p hCpi) = .ok a (serializeTxWithCpi c metas signers ix p hCpi)) :
    m (serializeTx c metas signers ix p) = .ok a (serializeTx c metas signers ix p) :=
  hf defaultCpiHandler _ _ _ h

private theorem headerClean (b : TxSlotBundle c metas signers ix p n) {s : SvmState} {dirty : List Nat}
    (fr : MemStackOr b.sPre s (b.inDirtySlots dirty)) {i : Fin n} (nd : b.nonDup i = true) (clean : i.val ∉ dirty) :
    AccMemUnchanged b.sPre s (b.slotPtr i.val) 88 := by
  have h := (b.slot_unchanged_of_memStackOr fr nd clean).1
  have bound := (b.slot_info nd).2.1
  intro x hx
  apply h x
  unfold inSpan at hx ⊢
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have top : x.toNat < (b.slotPtr i.val).toNat + 88 := hx.2
  exact ⟨hx.1, by omega⟩

local notation "vaultW " b:max => fun x : Ptr => inSpan (TxSlotBundle.slotPtr b 1 + ABI.accLamportsOffset) 8 x ∨
  TxSlotBundle.inDirtySlots b [3] x

private theorem initVaultCpis (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave p hCpi) {top s2 s3 s4 : SvmState} {bump : UInt8}
    (tokKey : b.tx.key 4 = splTokenProgId) (sysKey : b.tx.key 5 = systemProgId)
    (topFrame : MemStackOr b.tx.sPre top (fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x))
    (hH1 : top.cpiHandler = hCpi) (hLow : 1024 ≤ top.stackSp.toNat) (hHigh : top.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlloc : CPI.systemAllocateSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) 165 TAG_DEX_VAULT
      (AccountView.keyPtr (b.tx.slotPtr 0)) bump top = .ok () s2)
    (hAssign : CPI.systemAssignSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) (AccountView.keyPtr (b.tx.slotPtr 4))
      TAG_DEX_VAULT (AccountView.keyPtr (b.tx.slotPtr 0)) bump s2 = .ok () s3)
    (hInit : CPI.tokenInitializeAccount3 (b.tx.slotPtr 4) (b.tx.slotPtr 3) (b.tx.slotPtr 2)
      (AccountView.keyPtr (b.tx.slotPtr 3)) s3 = .ok () s4) :
    (b.tx.acct 3).data.size = 0 ∧ s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165 ∧
      MemStackOr b.tx.sPre s4 (vaultW b.tx) ∧ AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88 := by
  have nd := b.allNonDup
  have i0 := b.tx.slot_info (nd ⟨0, by decide⟩)
  have i1 := b.tx.slot_info (nd ⟨1, by decide⟩)
  have i3 := b.tx.slot_info (nd ⟨3, by decide⟩)
  have i4 := b.tx.slot_info (nd ⟨4, by decide⟩)
  have i5 := b.tx.slot_info (nd ⟨5, by decide⟩)
  dsimp only at i0 i1 i3 i4 i5
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have n165 : (165 : UInt64).toNat = 165 := rfl
  have n200 : (200 : UInt64).toNat = 200 := rfl
  have n224 : (224 : UInt64).toNat = 224 := rfl
  have fits (i : Fin 6) : WithinSlot b.tx i (b.tx.slotPtr i.val + ABI.accLamportsOffset) 8 :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, ABI.maxPermittedDataIncrease])
  have vault {base w x} (within : WithinSlot b.tx 3 base w) (hx : inSpan base w x) :
      b.tx.inDirtySlots [3] x := ⟨3, by decide, nd 3, withinSlot_full within hx⟩
  have lenSlot : WithinSlot b.tx 3 (b.tx.slotPtr 3 + ABI.accDataLenOffset) 8 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accDataLenOffset, ABI.maxPermittedDataIncrease])
  have dataSlot : WithinSlot b.tx 3 (b.tx.dataPtr 3) 165 :=
    slot_data_span (nd 3) (by simp [ABI.maxPermittedDataIncrease])
  have W1 : MemStackOr b.tx.sPre top (vaultW b.tx) := topFrame.weaken fun _ => Or.imp_right (vault (fits 3))
  have k0 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega)
  have k3 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have k4 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega)
  have slots {s} (fr : MemStackOr b.tx.sPre s (vaultW b.tx)) :
      MemStackOr b.tx.sPre s (b.tx.inDirtySlots [1, 3]) :=
    fr.weaken fun _ hx => hx.elim (fun h => ⟨1, by decide, nd 1, withinSlot_full (fits 1) h⟩)
      fun ⟨j, hj, hn, hp⟩ => ⟨j, List.mem_cons_of_mem 1 hj, hn, hp⟩
  have sys := (b.tx.slot_hdr_info_of_unchanged (nd 5) (headerClean b.tx (slots W1) (nd 5) (by decide))).1
  obtain ⟨sp2, _, h2, _, _, preLen, _, _, _, _, _, allocFrame⟩ := systemAllocateSigned_memStackOr hPol hH1
    (by omega) hHigh i5.1 (by omega) (sys.trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have length : top.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) =
      b.tx.sPre.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) := by
    apply topFrame.readU64_disjoint (FrameAuto.slot_spanValid lenSlot (nd 3))
    intro x hx h
    have sep (i : Fin 6) := lamports_disj_inSlotHeaderOrData b.tx (nd i) 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 6) b.tx.hLen) (b.tx.hNonDup 3 (nd 3)) x (Or.inr (Or.inl hx))
    exact h.elim (sep 1) (sep 3)
  have vaultSize := congrArg UInt64.toNat (preLen.symm.trans (length.trans i3.2.2.2.2.2.2.1))
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at vaultSize
  have W2 : MemStackOr b.tx.sPre s2 (vaultW b.tx) :=
    W1.trans_same (allocFrame.weaken fun _ h => Or.inr (h.elim (vault lenSlot) (vault dataSlot)))
  have sp2' : s2.stackSp.toNat = top.stackSp.toNat - 200 := by rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, _, _, assignFrame, _⟩ := b.tx.systemAssignSigned_bundle_frame hPol (nd 5) (nd 3)
    sysKey (slots W2) (by decide) (h2.trans hH1) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hAssign
  have sp3' : s3.stackSp.toNat = s2.stackSp.toNat - 224 := by rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  have W3 : MemStackOr b.tx.sPre s3 (vaultW b.tx) :=
    W2.trans_same (assignFrame.weaken fun _ => Or.inr)
  obtain ⟨_, _, _, _, _, len, _, _, _, _, _, _, initFrame, _⟩ :=
    b.tx.tokenInitializeAccount3_bundle_frame hPol
    (nd 4) (nd 3) (nd 2) tokKey (slots W3) (by decide) (by decide) (h3.trans (h2.trans hH1))
    (by omega) (by omega) (by omega) (by omega) hInit
  have W4 := W3.trans_same (initFrame.weaken fun _ => Or.inr)
  exact ⟨vaultSize.symm, len, W4, headerClean b.tx (slots W4) (nd 0) (by decide)⟩

private theorem initDex_finish (b : Lifecycle.InitDexAccs.Bundle c metas signers ix w.progId) (hInv : w.Inv c)
    {old : ChainAcct} (hd : c.accts b.dexKey = some old) (sd : old.data.size = Dex.size.toNat)
    (oldMagic : byteArrayReadU32 old.data 0 = 0) (hWrtD : metaIsWritable metas b.dexKey = true)
    (hWrtV : metaIsWritable metas b.vaultPdaKey = true) (vaultSize : (b.tx.acct 3).data.size = 0)
    {s4 : SvmState} (len : s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165)
    (W4 : MemStackOr b.tx.sPre s4 (vaultW b.tx)) (header : AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88)
    (tail : MemStackOr s4 sPost (inSpan (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size)) :
    StepFacts w (.live .initDex) c (commitTx c metas signers sPost) := by
  have nd := b.allNonDup
  have tailDirty := slot_dirty (nd 0) hd sd tail
  have tailHead : AccMemUnchanged s4 sPost (b.tx.slotPtr 0) 88 := by
    have bound := (b.tx.slot_info (nd ⟨0, by decide⟩)).2.1
    dsimp only at bound
    have base := dataPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega)
    have valid := FrameAuto.slot_spanValid (FrameAuto.slot_base_span (b := b.tx) (i := 0) (w := 88)
      (by change 88 ≤ 88 + _ + _
          omega)) (nd 0)
    apply tail.accMemUnchanged valid
    intro x hx written
    have high : x.toNat < (b.tx.slotPtr 0).toNat + 88 := hx.2
    exact (Nat.not_le_of_lt high) (base ▸ written.1)
  have read : SlotReadback b.tx sPost 0 := (readback_of_header (i := 0) ⟨nd 0, hWrtD⟩
    (header.trans tailHead)).1
  have full := tailDirty.weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have tailVault := (b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1
  have same := tailVault.readU64 (off := ABI.accDataLenOffset) (b.tx.slot_spanValid (nd 3)).2
    (vaultSize ▸ by decide)
  apply initDex_commit b hInv hd sd oldMagic read hWrtV vaultSize (same.symm.trans len)
  exact (W4.trans tail).weaken fun _ hx => hx.elim (Or.imp_right Or.inr) (Or.inr ∘ Or.inl)

private theorem initDexTopUp (b : Lifecycle.InitDexAccs.Bundle c metas signers ix pid)
    (policy : CpiPolicyAgave pid hCpi) {rent cur : UInt64}
    (sysId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 5) = systemProgId)
    (transfer : (if cur < rent then CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3)
      (rent - cur) else pure ()) (b.tx.sPreCpi hCpi) = .ok () top) :
    MemStackOr b.tx.sPre top (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      top.cpiHandler = hCpi ∧ 1024 ≤ top.stackSp.toNat ∧ top.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
  have nd := b.allNonDup
  have i1 := b.tx.slot_info (nd ⟨1, by decide⟩)
  have i3 := b.tx.slot_info (nd ⟨3, by decide⟩)
  have i5 := b.tx.slot_info (nd ⟨5, by decide⟩)
  dsimp only at i1 i3 i5
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) : WithinSlot b.tx i (b.tx.slotPtr i.val + ABI.accLamportsOffset) 8 :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, ABI.maxPermittedDataIncrease])
  split at transfer
  · obtain ⟨stack, handler, _, _, _, _, _, _, _, _, _, mem⟩ := systemTransfer_ok policy rfl
      (show 200 ≤ STACK_MEM_HI.toNat by decide) (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat by decide)
      i5.1 (by omega) sysId i1.1 (by omega) i3.1 (by omega)
      (slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3)) transfer
    rw [stack]
    exact ⟨mem, handler, show 1024 ≤ (STACK_MEM_HI - 200).toNat by decide,
      show (STACK_MEM_HI - 200).toNat ≤ STACK_MEM_HI.toNat by decide⟩
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp transfer
    exact ⟨fun x _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide,
      show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat by decide⟩

theorem initDex_pres (w : TypedWorld) : HandlerPres w .initDex := by
  intro c metas signers ix hCpi sPost hB hInv hPol _ hRun _
  change handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at hRun
  unfold handleInitDex at hRun
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, hUnp, hRun⟩ := bind_pureM_ok (pureM_unpack_initDex _) hRun
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    Lifecycle.InitDexAccs.unpack_sound hB (pre_ok (cpiFree_unpack_initDex _) hUnp)
  have nd := b.allNonDup
  replace hRun := (SvmPeel.bind_require_ok hRun).2
  obtain ⟨_, _, hRun⟩ := bind_pureM_ok (PureM.requireSigner _) hRun
  obtain ⟨_, hWV, hRun⟩ := bind_pureM_ok (PureM.requireWritable _) hRun
  have hWrtV := (b.tx.lift_checkWritable (nd 3) (pre_ok (cpiFree_requireWritable _) hWV)).1
  obtain ⟨_, _, hRun⟩ := bind_pureM_ok (PureM.isSigner _) hRun
  replace hRun := (SvmPeel.bind_require_ok hRun).2
  obtain ⟨_, hFD, hRun⟩ := bind_pureM_ok (PureM.bind (PureM.requireWritable _) fun _ =>
    PureM.bind (pureOwnedCM _ _ _) fun _ => pureUninitCM _ _) hRun
  obtain ⟨-, hWrtD, oldD, hd, _, sd, oldMagic, vd⟩ := fresh_slot b.tx (nd 0) (by decide)
    (pre_ok (cpiFree_checkFresh _ _ _) hFD)
  replace vd : SpanValid (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size := vd
  obtain ⟨⟨⟩, sCT, hCT, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨tokId, rfl⟩ := core_checkTokenProg_ok hCT
  obtain ⟨⟨⟩, sCS, hCS, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨sysId, rfl⟩ := core_checkSysProg_ok hCS
  have tokKey : b.tx.key 4 = splTokenProgId :=
    (b.tx.lift_read_keyPtr (nd 4)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans tokId)
  have sysKey : b.tx.key 5 = systemProgId :=
    (b.tx.lift_read_keyPtr (nd 5)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans sysId)
  svm_peel_body hRun
  obtain ⟨sf, freeze, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  obtain rfl : sf = serializeTxWithCpi c metas signers ix w.progId hCpi := by
    split at freeze <;> simp_all only [require_ok_iff, pure_ok_iff]
  dsimp only at hRun
  svm_step_one hRun
  obtain ⟨top, transfer, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  obtain ⟨topFrame, hH1, hLow, hHigh⟩ := initDexTopUp b hPol sysId transfer
  obtain ⟨⟨⟩, s2, hAlloc, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s3, hAssign, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s4, hInit, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨vaultSize, len, W4, header⟩ :=
    initVaultCpis b hPol tokKey sysKey topFrame hH1 hLow hHigh hAlloc hAssign hInit
  have tail := initDex_genesis_frame vd hRun
  exact initDex_finish b hInv hd sd oldMagic hWrtD hWrtV vaultSize len W4 header tail

/-! ## 8b. Private compatibility shims for `TypedGenesisReachable` (`wire%`) -/
private theorem disj_of_inDirtyDataSlots (b : TxSlotBundle c metas signers ix p k) (DirtyKeys
    : Pubkey → Prop) {dirty : List Nat} (hKey : ∀ i : Fin k, i.val ∈ dirty → DirtyKeys (b.key i)) : SlotsAvoid c metas
    signers DirtyKeys (b.inDirtyDataSlots dirty) :=
  SlotsAvoid.of_dirtyDataSlots (b := b) hKey
private theorem disj_of_inDirtySlots (b : TxSlotBundle c metas signers ix p k) (DirtyKeys :
    Pubkey → Prop) {dirty : List Nat} (hKey : ∀ i : Fin k, i.val ∈ dirty → DirtyKeys (b.key i)) : SlotsAvoid c metas
    signers DirtyKeys (b.inDirtySlots dirty) :=
  SlotsAvoid.of_dirtySlots (b := b) hKey
private theorem readPubkey_eq_of_disj_W {s1 s2 : SvmState} {pk : Ptr} {W : UInt64 → Prop} (hv : SpanValid pk 32) (hMem
    : MemStackOr s1 s2 W) (hD : ∀ x, inSpan pk 32 x → ¬ W x) : readPubkey s2 pk = readPubkey s1 pk :=
  hMem.readPubkey_disjoint hv hD
/-! ## 9. Master `SimpleOpsPres` Wire & Kernel-Purity Axiom Verification -/
end Serialization

/-- All 8 `Percolator.Core.SimpleOps` handlers preserve `TypedWorld.Inv`, `TypedWorld.Frozen`, and the ledger
    inequality `S + V' ≤ S' + V` (with zero SPL outflow) unconditionally over compiled `Percolator.Core.dispatch`
    (`CpiPolicyAgave` + `AgaveTxBounds`). -/
theorem simpleOpsPres (w : TypedWorld) : SimpleOpsPres w where
  initDex := initDex_pres w
  createMarket := createMarket_pres w
  updateOracle := updateOracle_pres w
  initPortfolio := initPortfolio_pres w
  startWindDown := startWindDown_pres w
  resolveMarket := resolveMarket_pres w
  closeAccount := closeAccount_pres w
  setPortfolioMatcher := setPortfolioMatcher_pres w
#print axioms simpleOpsPres
#print axioms initDex_pres
#print axioms createMarket_pres
#print axioms updateOracle_pres
#print axioms initPortfolio_pres
#print axioms startWindDown_pres
#print axioms resolveMarket_pres
#print axioms closeAccount_pres
#print axioms setPortfolioMatcher_pres
end Percolator.Verify.TypedSimpleWire
