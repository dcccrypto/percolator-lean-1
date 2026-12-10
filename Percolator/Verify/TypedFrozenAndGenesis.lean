import Percolator.Verify.TypedComposition
import Percolator.PercolatorVault
import Percolator.Core.Kernels
import Percolator.InsuranceModule
import Percolator.LimitMatcher
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedModuleMathAndIns
namespace Percolator.Verify.TypedFrozenAndGenesis
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.DoStep
open Percolator Percolator.TypedAccounts Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedComposition
export TypedChainComposition (MarketRules marketRules)
def liveOps : List LiveOp :=
  [.initDex, .createMarket, .updateOracle, .initPortfolio, .depositCollateral,
   .withdrawCollateral, .depositInsurance, .withdrawInsurance, .refreshLeg, .trade, .liquidate,
   .clearDeadLeg, .startWindDown, .resolveMarket, .claimResolved, .closeAccount, .claimReward,
   .setPortfolioMatcher, .tradeWithMatcher, .depositBuffer, .withdrawBuffer, .refreshLegs, .updateOracles]
theorem liveOps_length : liveOps.length = 23 := by decide
theorem liveOps_codes_nodup : (liveOps.map LiveOp.code).Nodup := by decide
theorem liveOps_complete (o : LiveOp) : o ∈ liveOps := by
  cases o
  all_goals simp [liveOps]
theorem live_code_iff_not_dead (b : UInt8) : (∃ o : LiveOp, o.code = b) ↔ ¬ isDeadOp b := by
  have key : ∀ b : UInt8, (∃ o ∈ liveOps, o.code = b) ↔ ¬ isDeadOp b := by
    unfold isDeadOp liveOps LiveOp.code
    decide
  exact ⟨fun h => h.elim fun o ho => (key b).mp ⟨o, liveOps_complete o, ho⟩,
    fun h => ((key b).mpr h).imp fun _ => And.right⟩
theorem all_opcodes_dispatched_and_covered (w : TypedWorld) :
    (∀ b : UInt8, ¬ isDeadOp b → ∃ o : LiveOp, o.code = b ∧ HandlerPres w o) ∧
    (∀ (input : Ptr) (s s1 : SvmState) (n : UInt64) (acc0 : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, acc0, ix, progId) s1 → 1 ≤ ix.len.toNat →
      isDeadOp (s.readU8 ix.ptr) →
      Percolator.Core.entrypoint input s = (PErr.invalidInstruction, s)) ∧
    liveOps.length = 23 ∧ (liveOps.map LiveOp.code).Nodup ∧
    LiveOp.depositInsurance.code = 8 ∧ LiveOp.depositBuffer.code = 24 ∧
    LiveOp.withdrawBuffer.code = 25 ∧ isDeadOp 15 :=
  ⟨fun b hb => ((live_code_iff_not_dead b).mpr hb).imp fun o ho => ⟨ho, (waveHandlers w).get o⟩,
    fun _ _ _ _ _ _ _ => entrypoint_invalid_opcodes_err, liveOps_length, liveOps_codes_nodup,
    rfl, rfl, rfl, .inr (.inr (.inl rfl))⟩
theorem dispatch_ok_is_live {input : Ptr} {s s' : SvmState}
    (hOk : Percolator.Core.dispatch input s = .ok () s') :
    ∃ (o : LiveOp) (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, acc0, ix, progId) s ∧ 1 ≤ ix.len.toNat ∧
      s.readU8 ix.ptr = o.code ∧ ¬ isDeadOp (s.readU8 ix.ptr) ∧ o.handler input s = .ok () s' := by
  obtain ⟨o, n, acc0, ix, progId, s1, hP, hL, hC, hH⟩ := dispatch_ok_exists_op hOk
  cases PureM.parseIxOnly input s _ s1 hP
  exact ⟨o, n, acc0, ix, progId, hP, hL, hC, (live_code_iff_not_dead _).mp ⟨o, hC.symm⟩, hH⟩
def RulesFrozen (progId dexKey : Pubkey) (c c' : AccountDb) : Prop :=
  (∀ k a, c.accts k = some a → IsMktAcct progId a → (mktOf a).dex = dexKey →
    ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct progId a' ∧ (mktOf a').dex = dexKey ∧
          marketRules (mktOf a') = marketRules (mktOf a))
        ∨ IsRetiredAcct progId a')) ∧
  (∀ k a, c.accts k = some a → IsRetiredAcct progId a →
    ∃ a', c'.accts k = some a' ∧ IsRetiredAcct progId a')
theorem RulesFrozen.refl (progId dexKey : Pubkey) (c : AccountDb) : RulesFrozen progId dexKey c c :=
  ⟨fun _ a h hl hd => ⟨a, h, .inl ⟨hl, hd, rfl⟩⟩, fun _ a h hr => ⟨a, h, hr⟩⟩
theorem RulesFrozen.trans {progId dexKey : Pubkey} {c1 c2 c3 : AccountDb}
    (h12 : RulesFrozen progId dexKey c1 c2) (h23 : RulesFrozen progId dexKey c2 c3) :
    RulesFrozen progId dexKey c1 c3 := by
  refine ⟨fun k a h hl hd => ?_, fun k a h hr => (h12.2 k a h hr).elim fun a2 h2 => h23.2 k a2 h2.1 h2.2⟩
  obtain ⟨a2, h2, ⟨hl2, hd2, hk2⟩ | hr2⟩ := h12.1 k a h hl hd
  · exact (h23.1 k a2 h2 hl2 hd2).imp fun _ h3 => ⟨h3.1, h3.2.imp_left fun hL => ⟨hL.1, hL.2.1, hL.2.2.trans hk2⟩⟩
  · exact (h23.2 k a2 h2 hr2).imp fun _ h3 => ⟨h3.1, .inr h3.2⟩
def RulesHandler (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    w.VaultSeedScope o metas → RulesFrozen w.progId w.dexKey c (commitTx c metas signers sPost)
def RulesResidual (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    w.VaultSeedScope o metas →
    ∀ (k : Pubkey) (a a' : ChainAcct), c.accts k = some a → IsMktAcct w.progId a →
      (mktOf a).dex = w.dexKey → (commitTx c metas signers sPost).accts k = some a' →
      IsMktAcct w.progId a' → marketRules (mktOf a') = marketRules (mktOf a)
theorem rulesFrozen_of_authFrozen {progId dexKey : Pubkey} {c c' : AccountDb}
    (h : AuthFrozen progId dexKey c c') : RulesFrozen progId dexKey c c' := by
  refine ⟨fun k a hk hl hd => ?_, h.2.2⟩
  obtain ⟨a', hk', hc⟩ := h.2.1 k a hk hl hd
  exact ⟨a', hk', hc.imp_left fun hL => ⟨hL.1, hL.2.1, congrArg Prod.snd hL.2.2⟩⟩
theorem rulesHandler (w : TypedWorld) (o : LiveOp) : RulesHandler w o :=
  fun c m g i h p hB hI hP hS hR scope =>
    rulesFrozen_of_authFrozen ((waveHandlers w).get o c m g i h p hB hI hP hS hR scope).2.1
theorem rulesResidual (w : TypedWorld) (o : LiveOp) : RulesResidual w o := by
  intro c m g i h p hB hI hP hS hR scope k a a' hk hl hd hk' hl'
  obtain ⟨post, hPost, hCases⟩ := (rulesHandler w o c m g i h p hB hI hP hS hR scope).1 k a hk hl hd
  cases hk'.symm.trans hPost
  exact hCases.elim (fun hLive => hLive.2.2) fun hRet => absurd (hRet.2.2.symm.trans hl'.2.2) (by decide)
theorem market_rules_frozen_step {w : TypedWorld} {k : StepKind} {c c' : AccountDb}
    (h : TypedChainStep w k c c') (hInv : w.Inv c) : RulesFrozen w.progId w.dexKey c c' :=
  rulesFrozen_of_authFrozen (h.facts (waveHandlers w) hInv).2.1
theorem market_rules_frozen_typedTrace {w : TypedWorld} {log : List StepRec} {c0 cN : AccountDb}
    (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) : RulesFrozen w.progId w.dexKey c0 cN :=
  rulesFrozen_of_authFrozen (typedChainTrace_facts (waveHandlers w) tr h0).2.1
theorem market_rules_frozen_trace (w : TypedWorld) {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0) :
    RulesFrozen w.progId w.dexKey c0 cN :=
  rulesFrozen_of_authFrozen (TypedComposition.programAgaveTrace_preserves_globalInv w scope h0).2
def coreEntrypointProgram (input : Ptr) (s : SvmState) : SvmStep Unit :=
  let result := Percolator.Core.entrypoint input s
  match Percolator.Core.dispatch input s with
  | .ok () _ => .ok () result.2
  | .err _ _ => .err result.1 result.2
theorem coreEntrypointProgram_eq_dispatch : coreEntrypointProgram = Percolator.Core.dispatch := by
  funext input s
  rcases h : Percolator.Core.dispatch input s with ⟨⟨⟩, s'⟩ | ⟨code, s'⟩
  · simp only [coreEntrypointProgram, Percolator.Core.entrypoint, SolanaM.runEntry, h]
  · simp only [coreEntrypointProgram, Percolator.Core.entrypoint, SolanaM.runEntry, h]
theorem market_rules_frozen_trace_unconditional (w : TypedWorld) {c0 cN : AccountDb}
    (tr : ProgramAgaveTrace w.progId coreEntrypointProgram w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners w.allowedInboundPdas (fun _ => True) c0 cN)
    (scope : VaultScopedTrace w (coreEntrypointProgram_eq_dispatch ▸ tr)) (h0 : w.Inv c0) :
    RulesFrozen w.progId w.dexKey c0 cN :=
  market_rules_frozen_trace w scope h0
theorem pvAdlDustMargin_eq_core :
    PercolatorVault.pvAdlDustMargin = Percolator.Core.Kernels.adlDustMargin := rfl
theorem pvComputeMarginWithFloor_eq_core :
    PercolatorVault.pvComputeMarginWithFloor = Percolator.Core.Kernels.computeMarginWithFloor := by
  funext effQty markPrice bps floor
  by_cases h : (effQty == 0) = true
  all_goals simp [h, PercolatorVault.pvComputeMarginWithFloor,
    Percolator.Core.Kernels.computeMarginWithFloor, Percolator.Core.Kernels.computeMarginReq]
theorem pvComputeMarginWithAdlFloor_eq_core :
    PercolatorVault.pvComputeMarginWithAdlFloor = Percolator.Core.Kernels.computeMarginWithAdlFloor := by
  funext effQty oi raw markPrice bps floor
  by_cases h : (effQty == 0) = true
  all_goals simp [h, pvAdlDustMargin_eq_core, PercolatorVault.pvComputeMarginWithAdlFloor,
    Percolator.Core.Kernels.computeMarginWithAdlFloor, Percolator.Core.Kernels.computeMarginReq]
theorem pvInlineEffQty_eq_effQtyCeil (rawB oiSide rawSide : UInt64) :
    (if rawSide == 0 then pure 0
      else if oiSide >= rawSide then pure rawB
      else mulDiv64Ceil rawB oiSide rawSide : SolanaM UInt64) =
    Percolator.Core.Kernels.effQtyCeil rawB oiSide rawSide := rfl
private theorem initPool_split {s s' : SvmState} {cond : Prop} [Decidable cond] {a b c d : SolanaM Unit}
    (h : (if cond then (a >>= fun _ => b >>= fun _ => c >>= fun _ => d)
      else (b >>= fun _ => c >>= fun _ => d)) s = .ok () s') :
    ∃ sm, (if cond then (a >>= fun _ => b >>= fun _ => c) else (b >>= fun _ => c)) s = .ok () sm := by
  by_cases hc : cond
  all_goals simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
  · obtain ⟨_, _, ha, _, _, hb, _, _, hc, -⟩ := h
    exact ⟨_, _, _, ha, _, _, hb, hc⟩
  · obtain ⟨_, _, hb, _, _, hc, -⟩ := h
    exact ⟨_, _, _, hb, hc⟩
private theorem initPool_run {input : Ptr} {s s' : SvmState} {pool payer mkt dex mint perc sys : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseStrict7 input PErr.aliasedAccounts s =
      .ok (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s)
    (hRun : InsuranceModule.handleInitPool input s = .ok () s') :
    let kind := if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0
    ix.len ≥ 18 ∧ kind ≤ 1 ∧ s.readU64 (ix.ptr + 2) ≤ InsuranceModule.MAX_COOLDOWN_SLOTS ∧
    readPubkey s (AccountView.dataPtr mkt + InsuranceModule.poolAuthOff kind) =
      readPubkey s (AccountView.keyPtr pool) ∧
    ∃ sm, initSystemCalls pool payer mkt sys ix progId (s.readU8 (ix.ptr + 1))
      (if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0) (s.readU64 (ix.ptr + 10))
      (s.readU64 (pool + ABI.accLamportsOffset)) kind s = .ok () sm := by
  unfold InsuranceModule.handleInitPool at hRun
  svm_symexec hRun
  rw [hParse] at hparse
  cases hparse
  replace hRun := TypedInsuranceSpecs.peel_optLoadU8 (TypedInsuranceSpecs.peel_optLoad hRun)
  svm_symexec hRun
  exact ⟨hreq, hreq_5, hreq_6, hreq_15, initPool_split hRun⟩
theorem compiled_initPool_binds_cooldown_seed
    {input : Ptr} {s s' : SvmState} {pool payer mkt dex mint perc sys : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseStrict7 input PErr.aliasedAccounts s =
      .ok (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s)
    (hRun : InsuranceModule.handleInitPool input s = .ok () s')
    (hPool : SpanValid (AccountView.dataPtr pool) InsPoolHeader.size)
    (hKeys : ∀ a ∈ [perc, dex, mkt, mint], InitKeySpan (AccountView.dataPtr pool) (AccountView.keyPtr a))
    (hSystem : ∀ sm, initSystemCalls pool payer mkt sys ix progId
      (s.readU8 (ix.ptr + 1)) (if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0)
      (s.readU64 (ix.ptr + 10))
      (s.readU64 (pool + ABI.accLamportsOffset)) (if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0) s =
        .ok () sm →
      ∀ a ∈ [perc, dex, mkt, mint], readPubkey sm (AccountView.keyPtr a) = readPubkey s (AccountView.keyPtr a)) :
    18 ≤ ix.len.toNat ∧ s.readU64 (ix.ptr + 2) ≤ InsuranceModule.MAX_COOLDOWN_SLOTS ∧
    (∃ sm, initSystemCalls pool payer mkt sys ix progId (s.readU8 (ix.ptr + 1))
        (if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0)
        (s.readU64 (ix.ptr + 10)) (s.readU64 (pool + ABI.accLamportsOffset))
        (if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0) s = .ok () sm) ∧
    (InsPoolHeader.read s' (AccountView.dataPtr pool)).cooldownSlots = s.readU64 (ix.ptr + 2) ∧
    (InsPoolHeader.read s' (AccountView.dataPtr pool)).cooldownSlots ≤ InsuranceModule.MAX_COOLDOWN_SLOTS ∧
    (InsPoolHeader.read s' (AccountView.dataPtr pool)).bump = s.readU8 (ix.ptr + 1) := by
  obtain ⟨hLen, -, hMax, -, hSys⟩ := initPool_run hParse hRun
  rw [insModule_init_pins_authorities hParse hRun hPool hKeys hSystem]
  exact ⟨UInt64.le_iff_toNat_le.mp hLen, hMax, hSys, rfl, hMax, rfl⟩
theorem compiled_initPool_pins_kind_authority
    {input : Ptr} {s s' : SvmState} {pool payer mkt dex mint perc sys : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseStrict7 input PErr.aliasedAccounts s =
      .ok (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s)
    (hRun : InsuranceModule.handleInitPool input s = .ok () s')
    (hPool : SpanValid (AccountView.dataPtr pool) InsPoolHeader.size)
    (hKeys : ∀ a ∈ [perc, dex, mkt, mint], InitKeySpan (AccountView.dataPtr pool) (AccountView.keyPtr a))
    (hSystem : ∀ sm, initSystemCalls pool payer mkt sys ix progId
      (s.readU8 (ix.ptr + 1)) (if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0)
      (s.readU64 (ix.ptr + 10))
      (s.readU64 (pool + ABI.accLamportsOffset)) (if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0) s =
        .ok () sm →
      ∀ a ∈ [perc, dex, mkt, mint], readPubkey sm (AccountView.keyPtr a) = readPubkey s (AccountView.keyPtr a))
    (hLen27 : ix.len ≥ 27) :
    s.readU8 (ix.ptr + 26) ≤ 1 ∧
    readPubkey s (AccountView.dataPtr mkt + InsuranceModule.poolAuthOff (s.readU8 (ix.ptr + 26))) =
      readPubkey s (AccountView.keyPtr pool) ∧
    (∃ sm, initSystemCalls pool payer mkt sys ix progId (s.readU8 (ix.ptr + 1))
        (if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0)
        (s.readU64 (ix.ptr + 10)) (s.readU64 (pool + ABI.accLamportsOffset))
        (s.readU8 (ix.ptr + 26)) s = .ok () sm) ∧
    (InsPoolHeader.read s' (AccountView.dataPtr pool)).poolKind = s.readU8 (ix.ptr + 26) := by
  obtain ⟨-, hK, -, hA, hSys⟩ := initPool_run hParse hRun
  rw [ite_eq_left hLen27] at hK hA hSys
  rw [insModule_init_pins_authorities hParse hRun hPool hKeys hSystem]
  exact ⟨hK, hA, hSys, ite_eq_left hLen27⟩
theorem compiled_initPool_buffer_pins_bufferAuth
    {input : Ptr} {s s' : SvmState} {pool payer mkt dex mint perc sys : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseStrict7 input PErr.aliasedAccounts s =
      .ok (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s)
    (hRun : InsuranceModule.handleInitPool input s = .ok () s')
    (hPool : SpanValid (AccountView.dataPtr pool) InsPoolHeader.size)
    (hKeys : ∀ a ∈ [perc, dex, mkt, mint], InitKeySpan (AccountView.dataPtr pool) (AccountView.keyPtr a))
    (hSystem : ∀ sm, initSystemCalls pool payer mkt sys ix progId
      (s.readU8 (ix.ptr + 1)) (if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0)
      (s.readU64 (ix.ptr + 10))
      (s.readU64 (pool + ABI.accLamportsOffset)) (if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0) s =
        .ok () sm →
      ∀ a ∈ [perc, dex, mkt, mint], readPubkey sm (AccountView.keyPtr a) = readPubkey s (AccountView.keyPtr a))
    (hLen27 : ix.len ≥ 27) (hKind : s.readU8 (ix.ptr + 26) = 1) :
    readPubkey s (AccountView.dataPtr mkt + MktOff.bufferAuth) = readPubkey s (AccountView.keyPtr pool) ∧
    (∃ sm, initSystemCalls pool payer mkt sys ix progId (s.readU8 (ix.ptr + 1))
        (if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0)
        (s.readU64 (ix.ptr + 10)) (s.readU64 (pool + ABI.accLamportsOffset)) 1 s = .ok () sm) ∧
    InsuranceModule.poolTag 1 = InsuranceModule.TAG_BUF_POOL ∧
    InsuranceModule.TAG_BUF_POOL ≠ InsuranceModule.TAG_INS_POOL ∧
    (InsPoolHeader.read s' (AccountView.dataPtr pool)).poolKind = 1 := by
  obtain ⟨_, hA, hSys, hHdr⟩ := compiled_initPool_pins_kind_authority hParse hRun hPool hKeys hSystem hLen27
  rw [hKind] at hA hSys hHdr
  exact ⟨hA, hSys, rfl, by decide, hHdr⟩
theorem genesis_initDex_dex_record {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : Percolator.Core.SimpleOps.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
      let d := Dex.read t b.dexData
      d.magic = MAGIC_DEX ∧ d.vaultBalance = 0 ∧ d.totalCapital = 0 ∧ d.totalInsurance = 0 ∧
      d.totalResidual = 0 ∧ d.totalRewards = 0 ∧ d.totalBuffer = 0 ∧ d.nextMarketId = 1 ∧
      DexBucketsConserved d := by
  obtain ⟨b, -, -, _, _, _, _, hRec, hCons⟩ := TypedSimpleSpecs.handleInitDex_spec bounds run
  refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCons⟩
  all_goals exact hRec ▸ rfl
theorem oco_fill_cancels_sibling_when_fill_covers (fillQty remOco : Nat) :
    min fillQty remOco ≤ remOco ∧ (fillQty ≥ remOco → remOco - min fillQty remOco = 0) :=
  LimitMatcher.oco_sync_cancels_partner fillQty remOco
end Percolator.Verify.TypedFrozenAndGenesis