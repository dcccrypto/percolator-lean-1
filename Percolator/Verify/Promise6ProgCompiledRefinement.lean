/-
  Percolator.Verify.Promise6ProgCompiledRefinement — 6-program compiled refinement via `OpContractAuto`
  (#176 / #206 G2 / #220 Stage 1). Proves (`[propext, Classical.choice, Quot.sound]`, 0 `WaveHandlers`, ZERO
  `coreRebalance`): `CoreOpSpec`, `coreOpContract` (21/21 opcodes), `core_txTrace_refines_star`,
  `core_compiled_refines_star`, `percolator6_compiled_trace_safe`, `percolator6_multiProg_*`, and
  `compiled_6prog_refinement_witness`. Boundary (`#220` Stage 2): CPI companions assume `CoreRely`, `s.iReserved = 0`.
-/
import LeanSVM.Verify.OpContractAuto
import Percolator.Verify.PromiseCrossProgram6
import Percolator.Verify.Promise6ProgRg
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.PromiseCoreMktInsLaw
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import LeanSVM.Verify.WitnessAuto
set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgCompiledRefinement
open LeanSVM LeanSVM.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open LeanSVM.Verify.OpContractAuto (OpContract TxPred TxStep MultiProgTxStep)
open Percolator.Core.Kernels.Specs (DexOp DexStep DexBucketsEq DexBucketsRel)
open Percolator.Verify.AbstractWorld (AbstractTrace RefinesStep)
open Percolator.Verify PromiseCoreWaveHandlers PromiseCoreWaveHandlersSimple PromiseCoreWaveHandlersVault
open Percolator.Verify PromiseCoreWaveHandlersTrade PromiseCoreWaveHandlersTradeCore
open Percolator.Verify PromiseCoreWaveHandlersTradeMatcher PromiseCoreWaveHandlersLiq
open Percolator.Verify PromiseCrossProgram6 Promise6ProgRg PromiseCoreMktInsLaw
open Percolator.Verify.PromiseCoreFlatWithdrawFwd (wChain withdrawMetas wReady op7_flat_withdraw_exists)

/-! ## 1. Per-opcode `OpContract` across all 21 Core opcodes (no catch-all) -/
/-- Admissibility for `OpContractAuto.TxStep` on `Core.dispatch` (top-level txs, `linked = []`). -/
def CoreAdm (w : TypedWorld) : TxPred := fun c ms sg ix hCpi linked =>
  CpiPolicyAgave w.progId hCpi ∧ Token2022NoOwnerEscalation w.progId hCpi ∧
  ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg ∧
  w.TxVaultScope c ms sg ix hCpi ∧ linked = []
private def opAuth (w : TypedWorld) (o : LiveOp) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Prop :=
  match o with
  | .trade => TradeAuth w c ms sg
  | .liquidate => byteArrayRead ix 1 = 1 → LiqMode1Auth w c ms sg
  | .tradeWithMatcher => MatcherAuth w.progId c ms sg
  | x => if isSimpleOp x then SimpleAuth w x c ms sg else True
/-- Exact per-opcode DEX bucket relation and authorizing signer across all 21 live Core opcodes. -/
def CoreBodySpec (w : TypedWorld) (o : LiveOp) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (c' : Chain) : Prop :=
  if o.code ∈ tokenOpCodes then VaultOpSpec w o c ms sg ix c'
  else opAuth w o c ms sg ix ∧
    DexsRel (if isSimpleOp o then DexBucketsEq else DexBucketsRel (opDexOk ix o)) w.progId w.dexKey c c'
/-- Per-opcode post-state spec of committed `Core.dispatch` runs. -/
def CoreOpSpec (w : TypedWorld) (op : UInt8) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (c' : Chain) : Prop :=
  CoreAdm w c ms sg ix hCpi linked → w.Inv c →
  ∃ o : LiveOp, o.code = op ∧ CoreBodySpec w o c ms sg ix c' ∧ StepFacts w (.live o) c c' ∧ c'.slot = c.slot ∧
    ∀ k a a', c.accts k = some a → c'.accts k = some a' →
      AbstractInsuranceSpecs.MktInsStepLaw w.progId sg a a' ∧ AbstractInsuranceSpecs.MktBufStepLaw w.progId sg a a'
private theorem dexBucketsEq_of_false {ok : DexOp → Prop} (hf : ∀ k, ¬ ok k) {D D' : Dex}
    (h : DexBucketsRel ok D D') : DexBucketsEq D D' :=
  let ⟨_, eq, tr⟩ := h
  (by induction tr with | refl => rfl | snoc _ s _ => exact absurd s.choose_spec.1 (hf _) : D' = _) ▸ eq
private theorem coreBodySpec_of_run (w : TypedWorld) (o : LiveOp) {c : AccountDb} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) = .ok () t)
    (hScope : w.VaultSeedScope o ms) : CoreBodySpec w o c ms sg ix (commitTx c ms sg t) := by
  by_cases ho : o.code ∈ tokenOpCodes
  · simpa only [CoreBodySpec, ho, ↓reduceIte] using
      vaultOps_spec w o ho c ms sg ix hCpi t hB hInv hPol h22 hSig hRun hScope
  simp only [CoreBodySpec, ho, ↓reduceIte]
  have hb := (nonVault_handlerBoth w o ho c ms sg ix hCpi t hB hInv hPol h22 hSig hRun hScope).2.2.2
  have hAuth : opAuth w o c ms sg ix := by
    cases o
    all_goals first
      | exact absurd ho (by decide)
      | exact trade_auth_spec w hB hInv hRun
      | exact fun eq => liq_mode1_auth_spec w hB hInv hPol h22 hSig hScope eq hRun
      | exact tradeWithMatcher_auth_spec hB hRun
      | exact simple_auth_spec w _ hB hPol h22 hRun
      | exact trivial
  by_cases hs : isSimpleOp o
  · have hf : ∀ k, ¬ opDexOk ix o k := by
      cases o
      all_goals first | exact absurd hs (by decide) | exact nofun
    exact ⟨hAuth, by
      rw [ite_eq_left hs]
      exact fun _ _ hd hd' id id' => dexBucketsEq_of_false hf (hb _ _ hd hd' id id')⟩
  · exact ⟨hAuth, ite_eq_right hs ▸ hb⟩
/-- **Per-opcode `OpContract` for `Percolator.Core.dispatch` (all 21 live opcodes, 0 `WaveHandlers` premise).** -/
def coreOpContract (w : TypedWorld) (op : UInt8) : OpContract w.progId Percolator.Core.dispatch op where
  Enabled := fun c ms sg ix hCpi linked => CoreAdm w c ms sg ix hCpi linked ∧ w.Inv c
  Spec := CoreOpSpec w op
  Foot := fun ms k => metaIsWritable ms k = true
  sound {c ms sg ix hCpi linked t} hB hOp hRun hAdm hInv := by
    obtain ⟨hPol, h22, hSig, hScope, rfl⟩ := hAdm
    rw [LinkedCpiAuto.serializeTxWithLinkedCpi_nil] at hRun
    obtain ⟨o, hCode, hH⟩ := routeOK hB hRun
    exact ⟨o, hCode.symm.trans hOp, coreBodySpec_of_run w o hB hInv hPol h22 hSig hH (hScope o t hCode hRun),
      (core_wave_handlers w).get o c ms sg ix hCpi t hB hInv hPol h22 hSig hH (hScope o t hCode hRun), rfl,
      fun _ _ _ ha ha' => ⟨core_dispatch_mktInsStepLaw w hB hInv hPol h22 hSig hScope hRun ha ha',
        core_dispatch_mktBufStepLaw w hB hInv hPol h22 hSig hScope hRun ha ha'⟩⟩
  frame {c ms sg ix hCpi linked t} _ _ _ k hClean := by
    simp only [Chain.acctOrEmpty, commitTx_not_writable_eq c ms sg t ((Bool.not_eq_true _).mp hClean)]
/-- Invalid / dead Core opcodes fail to commit (so `coreOpContract` holds vacuously). -/
theorem core_invalid_op_fails {pid : Pubkey} {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hB : AgaveTxBounds c ms sg ix)
    (hBad : ∀ o : LiveOp, o.code ≠ byteArrayRead ix 0) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) ≠ .ok () t :=
  fun hRun => (routeOK hB hRun).elim fun _ ⟨hc, _⟩ => hBad _ hc.symm
/-- Whole-trace `w.Inv` preservation across `TxStep` traces of `Core.dispatch` via `OpContract.dispatch_inv`. -/
theorem core_txTrace_inv (w : TypedWorld) {c c' : Chain}
    (tr : LeanSVM.Verify.Star (TxStep w.progId Percolator.Core.dispatch (CoreAdm w)) c c')
    (hInv : w.Inv c) : w.Inv c' :=
  OpContract.dispatch_inv (coreOpContract w)
    (fun _ _ ⟨_, _, _, _, _, a, sp, _⟩ hI => (sp a hI).choose_spec.2.2.1.1) tr hInv

/-! ## 2. Exact `CoreStep` simulation (zero `coreRebalance`) and trace refinement -/
def progIdx : Prog → Fin 6
  | .core => 0 | .vault => 1 | .insurance => 2 | .reward => 3 | .governance => 4 | _ => 5
def compiledStepOf (w : TypedWorld) (i : Fin 6) (c c' : AccountDb) : Prop :=
  ∃ p : Prog, progIdx p = i ∧ CompiledPercolator6Step w p c c'
def DexMatch (d : Dex) (s : W) : Prop :=
  s.coreVault = d.vaultBalance.toNat ∧ s.userCash = d.totalCapital.toNat ∧ s.insurance = d.totalInsurance.toNat ∧
  s.buffer = d.totalBuffer.toNat ∧ s.payout = d.totalResidual.toNat ∧ s.fee = d.totalRewards.toNat ∧ s.iReserved = 0
structure Percolator6ChainRel (w : TypedWorld) (c : AccountDb) (s : W) : Prop where
  inv : w.Inv c
  slotEq : s.slot = c.slot.toNat
  coreVaultEq : s.coreVault = (dexOf (c.acctOrEmpty w.dexKey)).vaultBalance.toNat
  userCashEq : s.userCash = (dexOf (c.acctOrEmpty w.dexKey)).totalCapital.toNat
  insuranceEq : s.insurance = (dexOf (c.acctOrEmpty w.dexKey)).totalInsurance.toNat
  bufferEq : s.buffer = (dexOf (c.acctOrEmpty w.dexKey)).totalBuffer.toNat
  payoutEq : s.payout = (dexOf (c.acctOrEmpty w.dexKey)).totalResidual.toNat
  feeEq : s.fee = (dexOf (c.acctOrEmpty w.dexKey)).totalRewards.toNat
  reservedZero : s.iReserved = 0
theorem Percolator6ChainRel.coreVault_le_splBal {w : TypedWorld} {c : AccountDb} {s : W}
    (hR : Percolator6ChainRel w c s) : s.coreVault ≤ w.splBal c :=
  hR.coreVaultEq ▸ (TypedWorld.inv_ledger hR.inv).2
private theorem lowerVNav {cap : Nat} {d : Dex} {s : W} {limit slot : Nat} (hSlot : s.slot = slot)
    (hM : DexMatch d s) (hLim : limit ≤ s.userCash) :
    ∃ s₁ : W, LeanSVM.Verify.Star (stepOf cap 0) s s₁ ∧ DexMatch d s₁ ∧ s₁.slot = slot ∧
      s₁.vNav ≤ limit ∧ s₁.userCash = s.userCash :=
  if h : s.vNav ≤ limit then ⟨s, .refl s, hM, hSlot, h, rfl⟩
  else ⟨{ s with vNav := limit }, .snoc (.refl s) (.vaultTradePnl limit (by omega) hLim), hM, hSlot, Nat.le_refl _, rfl⟩
private abbrev addN := @MathAuto.toNat_add_eq
private abbrev subNN := @MathAuto.toNat_sub_eq
private theorem leN {a b : UInt64} (h : a ≤ b) : a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le.mp h
private theorem subN {a b : UInt64} (h : b ≤ a) : (a - b).toNat = a.toNat - b.toNat := subNN (leN h)
/-- Every `DexStep` transition of `Core` refines a 1- or 2-step sequence of concrete `CoreStep` constructors. -/
theorem dexStep_sim (cap : Nat) {k : DexOp} {d d' : Dex} {s : W} {slot : Nat} (hSlot : s.slot = slot)
    (hM : DexMatch d s) (hStep : DexStep k d d') :
    ∃ s', LeanSVM.Verify.Star (stepOf cap 0) s s' ∧ DexMatch d' s' ∧ s'.slot = slot := by
  obtain ⟨hV, hU, hI, hB, hP, hF, hRes⟩ := id hM
  cases hStep with
  | chargeFee f hp hl hnw =>
    have hL := leN hl
    obtain ⟨_, tr, m, sl1, hLeV, hU1⟩ := lowerVNav hSlot hM (Nat.sub_le s.userCash f.toNat)
    exact ⟨_, .snoc tr (.chargeFee f.toNat hp (by omega)),
      ⟨m.1, by rw [m.2.1, subN hl], m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, by rw [m.2.2.2.2.2.1, addN hnw],
        m.2.2.2.2.2.2⟩, sl1⟩
  | realizePnl fromR fromIns hp hr hi hnw =>
    have hLr := leN hr
    have hLi := leN hi
    have hSum : (fromR + fromIns).toNat = fromR.toNat + fromIns.toNat := addN (by omega)
    have hUC := (addN (Nat.lt_of_le_of_lt (by omega : _ ≤ d.totalCapital.toNat + (fromR + fromIns).toNat)
      (by omega : d.totalCapital.toNat + (fromR + fromIns).toNat < 2 ^ 64))).trans
      (congrArg (d.totalCapital.toNat + ·) hSum)
    by_cases hPos : 0 < fromIns.toNat
    · exact ⟨_, .snoc (.snoc (.refl s) (.front fromIns.toNat hPos (by omega)))
        (.settlePayout (fromR.toNat + fromIns.toNat) hp (by
          dsimp only
          omega)),
        ⟨hV, by
          dsimp only
          rw [hUC, hU], by
          dsimp only
          rw [subN hi, hI], hB, by
          dsimp only
          rw [subN hr, hP]
          omega, hF, hRes⟩, hSlot⟩
    · exact ⟨_, .snoc (.refl s) (.settlePayout fromR.toNat (by omega) (by omega)),
        ⟨hV, by
          dsimp only
          rw [hUC, hU, (by omega : fromIns.toNat = 0), Nat.add_zero],
          by
            dsimp only
            rw [subN hi, hI, (by omega : fromIns.toNat = 0), Nat.sub_zero], hB,
          by
            dsimp only
            rw [subN hr, hP], hF, hRes⟩, hSlot⟩
  | settleLoser rep toR hp hl hIn hRn =>
    have hS' : (rep + toR).toNat = rep.toNat + toR.toNat := addN (Nat.lt_of_le_of_lt hl d.totalCapital.toNat_lt)
    have hRS := UInt64.le_iff_toNat_le.mpr (hS'.symm ▸ hl)
    obtain ⟨_, tr, m, sl1, hLeV, hU1⟩ := lowerVNav hSlot hM (Nat.sub_le s.userCash (rep.toNat + toR.toNat))
    exact ⟨_, .snoc tr (.settleLoser rep.toNat toR.toNat hp (by omega)),
      ⟨m.1, by rw [m.2.1, subN hRS, hS'], by rw [m.2.2.1, addN hIn], m.2.2.2.1,
        by rw [m.2.2.2.2.1, addN hRn], m.2.2.2.2.2.1, m.2.2.2.2.2.2⟩, sl1⟩
  | badDebtCover rep toR hp hl hIn hRn =>
    have hS' : (rep + toR).toNat = rep.toNat + toR.toNat := addN (Nat.lt_of_le_of_lt hl d.totalBuffer.toNat_lt)
    exact ⟨_, .snoc (.refl s) (.badDebtCover rep.toNat toR.toNat hp (hB ▸ hl)), ⟨hV, hU, by rw [hI, addN hIn],
      by rw [hB, subN (UInt64.le_iff_toNat_le.mpr (hS'.symm ▸ hl)), hS'], by rw [hP, addN hRn], hF, hRes⟩, hSlot⟩
  | liqFee f hp hc hv =>
    have hC := leN hc
    obtain ⟨_, tr, m, sl1, hLeV, hU1⟩ := lowerVNav hSlot hM (Nat.sub_le s.userCash f.toNat)
    exact ⟨_, .snoc tr (.liqFee f.toNat hp (by omega) (m.1 ▸ leN hv)),
      ⟨by rw [m.1, subN hv], by rw [m.2.1, subN hc], m.2.2.1, m.2.2.2.1, m.2.2.2.2.1,
        m.2.2.2.2.2.1, m.2.2.2.2.2.2⟩, sl1⟩
  | sweepDustToIns a hp hr hi => exact ⟨_, .snoc (.refl s) (.sweepDustToIns a.toNat hp (hP ▸ leN hr)),
      ⟨hV, hU, by rw [hI, addN hi], hB, by rw [hP, subN hr], hF, hRes⟩, hSlot⟩
  | sweepDustToFee a hp hr hf => exact ⟨_, .snoc (.refl s) (.sweepDustToFee a.toNat hp (hP ▸ leN hr)),
      ⟨hV, hU, hI, hB, by rw [hP, subN hr], by rw [hF, addN hf], hRes⟩, hSlot⟩
  | sweepOrphanIns a hp hi hf => exact ⟨_, .snoc (.refl s) (.sweepOrphanIns a.toNat hp (hI ▸ hRes ▸ leN hi)),
      ⟨hV, hU, by rw [hI, subN hi], hB, hP, by rw [hF, addN hf], hRes⟩, hSlot⟩
  | sweepOrphanBufToFee a hp hb hf => exact ⟨_, .snoc (.refl s) (.sweepOrphanBufToFee a.toNat hp (hB ▸ leN hb)),
      ⟨hV, hU, hI, by rw [hB, subN hb], hP, by rw [hF, addN hf], hRes⟩, hSlot⟩
  | sweepOrphanBufToIns a hp hb hi => exact ⟨_, .snoc (.refl s) (.sweepOrphanBufToIns a.toNat hp (hB ▸ leN hb)),
      ⟨hV, hU, by rw [hI, addN hi], by rw [hB, subN hb], hP, hF, hRes⟩, hSlot⟩
/-- Any finite `DexBucketsRel ok` segment refines `Star (stepOf cap 0)` without `coreRebalance`. -/
theorem dexTrace_sim (cap : Nat) {ok : DexOp → Prop} {d d' : Dex} {s : W} {slot : Nat} (hSlot : s.slot = slot)
    (hM : DexMatch d s) (hRel : DexBucketsRel ok d d') :
    ∃ s', LeanSVM.Verify.Star (stepOf cap 0) s s' ∧ DexMatch d' s' ∧ s'.slot = slot := by
  obtain ⟨dm, hEq, hTr⟩ := hRel
  obtain ⟨eV, eU, eI, eB, eP, eF⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by simpa only [DexBucketsEq, Prod.mk.injEq] using hEq
  have hMm : DexMatch dm s := ⟨eV ▸ hM.1, eU ▸ hM.2.1, eI ▸ hM.2.2.1, eB ▸ hM.2.2.2.1, eP ▸ hM.2.2.2.2.1,
    eF ▸ hM.2.2.2.2.2.1, hM.2.2.2.2.2.2⟩
  clear hM eV eU eI eB eP eF
  induction hTr with
  | refl => exact ⟨s, .refl s, hMm, hSlot⟩
  | snoc _ hSt ih =>
    obtain ⟨s₁, tr₁, hm₁, sl₁⟩ := ih
    exact dexStep_sim cap sl₁ hm₁ hSt.choose_spec.2 |>.elim fun s₂ ⟨tr₂, hm₂, sl₂⟩ => ⟨s₂, tr₁.trans tr₂, hm₂, sl₂⟩
private theorem vaultOp_sim (w : TypedWorld) (cap : Nat) {o : LiveOp} (ho : o.code ∈ tokenOpCodes)
    {c c' : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {s : W} (hInv : w.Inv c)
    (hSlot : s.slot = c'.slot.toNat) (hM : DexMatch (dexOf (c.acctOrEmpty w.dexKey)) s)
    (hVSp : VaultOpSpec w o c ms sg ix c') : ∃ s', LeanSVM.Verify.Star (stepOf cap 0) s s' ∧
      DexMatch (dexOf (c'.acctOrEmpty w.dexKey)) s' ∧ s'.slot = c'.slot.toNat := by
  have hCon := (TypedWorld.inv_ledger hInv).1
  dsimp only [TypedWorld.liabilities, TypedWorld.vaultBal] at hCon
  obtain ⟨hV, hU, hI, hB, hP, hF, hRes⟩ := id hM
  let same {d' : Dex} (h : d' = _) : ∃ s', LeanSVM.Verify.Star (stepOf cap 0) s s' ∧ DexMatch d' s' ∧ s'.slot = _ :=
    ⟨s, .refl s, h ▸ hM, hSlot⟩
  cases o
  all_goals first | exact absurd ho (by decide : ¬ _ ∈ tokenOpCodes) | dsimp only [VaultOpSpec] at hVSp
  case depositCollateral => exact hVSp.2.2.elim same fun ⟨hnw, hEq⟩ => ⟨_, .snoc (.refl s) (.userDeposit _ hVSp.2.1),
      hEq.symm ▸ ⟨by rw [hV, addN hnw], by rw [hU, addN (by omega)], hI, hB, hP, hF, hRes⟩, hSlot⟩
  case withdrawCollateral =>
    obtain ⟨_, tr, m, sl1, hLeV, hU1⟩ := lowerVNav hSlot hM (Nat.sub_le s.userCash (byteArrayReadU64 ix 1).toNat)
    exact hVSp.2.2.elim same fun ⟨hlV, hlC, hEq⟩ =>
      ⟨_, .snoc tr (.userWithdraw _ hVSp.2.1 (by omega) (m.1 ▸ hlV)),
        hEq.symm ▸ ⟨by rw [m.1, subNN hlV], by rw [m.2.1, subNN hlC], m.2.2.1, m.2.2.2.1,
          m.2.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2⟩, sl1⟩
  case depositInsurance => exact hVSp.2.2.elim same fun ⟨hnw, hEq⟩ => ⟨_, .snoc (.refl s) (.insDeposit _ hVSp.2.1),
      hEq.symm ▸ ⟨by rw [hV, addN hnw], hU, by rw [hI, addN (by omega)], hB, hP, hF, hRes⟩, hSlot⟩
  case withdrawInsurance => exact hVSp.2.2.elim same fun ⟨hlV, hlI, hEq⟩ =>
    ⟨_, .snoc (.refl s) (.insWithdraw _ hVSp.2.1 (by omega) (by omega)),
      hEq.symm ▸ ⟨by rw [hV, subNN hlV], hU, by rw [hI, subNN hlI], hB, hP, hF, hRes⟩, hSlot⟩
  case claimReward =>
    obtain ⟨_, hPos, -, hWd⟩ := hVSp
    exact hWd.elim same fun ⟨hlV, hlF, hEq⟩ =>
      ⟨_, .snoc (.refl s) (.claimReward _ hPos (by omega) (by omega)),
        hEq.symm ▸ ⟨by rw [hV, subNN hlV], hU, hI, hB, hP, by rw [hF, subNN hlF], hRes⟩, hSlot⟩
  case depositBuffer => exact hVSp.2.2.elim same fun ⟨hnw, hEq⟩ => ⟨_, .snoc (.refl s) (.depositBuffer _ hVSp.2.1),
      hEq.symm ▸ ⟨by rw [hV, addN hnw], hU, hI, by rw [hB, addN (by omega)], hP, hF, hRes⟩, hSlot⟩
  case withdrawBuffer => exact hVSp.2.2.elim same fun ⟨hlV, hlB, hEq⟩ =>
    ⟨_, .snoc (.refl s) (.withdrawBuffer _ hVSp.2.1 (by omega) (by omega)),
      hEq.symm ▸ ⟨by rw [hV, subNN hlV], hU, hI, by rw [hB, subNN hlB], hP, hF, hRes⟩, hSlot⟩
/-- Real per-opcode simulation of committed `Core.dispatch` runs by `Star (stepOf cap 0)` (ZERO `coreRebalance`). -/
theorem core_committed_sim (w : TypedWorld) (cap : Nat) (x : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (y : Chain) (s : W)
    (hAdm : CoreAdm w x ms sg ix hCpi linked) (hR : Percolator6ChainRel w x s)
    (hSp : CoreOpSpec w (byteArrayRead ix 0) x ms sg ix hCpi linked y) :
    ∃ s', Percolator6ChainRel w y s' ∧ LeanSVM.Verify.Star (stepOf cap 0) s s' := by
  obtain ⟨o, -, hBody, ⟨hInv', -⟩, hSlot', -⟩ := hSp hAdm hR.inv
  have hM : DexMatch (dexOf (x.acctOrEmpty w.dexKey)) s :=
    ⟨hR.coreVaultEq, hR.userCashEq, hR.insuranceEq, hR.bufferEq, hR.payoutEq, hR.feeEq, hR.reservedZero⟩
  have hSl : s.slot = y.slot.toNat := hR.slotEq.trans (congrArg UInt64.toNat hSlot'.symm)
  obtain ⟨d0, -, hD0, hIs0, -⟩ := id hR.inv
  obtain ⟨d1, -, hD1, hIs1, -⟩ := id hInv'
  let pack {s' : W} (tr : LeanSVM.Verify.Star (stepOf cap 0) s s') (m : DexMatch (dexOf (y.acctOrEmpty w.dexKey)) s')
      (sl' : s'.slot = y.slot.toNat) : ∃ s', Percolator6ChainRel w y s' ∧ LeanSVM.Verify.Star (stepOf cap 0) s s' :=
    ⟨s', ⟨hInv', sl', m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2⟩, tr⟩
  let fromRel {ok : DexOp → Prop} (h : DexsRel (DexBucketsRel ok) w.progId w.dexKey x y) :=
    let ⟨s', tr, m, sl'⟩ := dexTrace_sim cap hSl hM (AgaveAuto.acctOrEmpty_eq_of_lookup hD0 ▸
      AgaveAuto.acctOrEmpty_eq_of_lookup hD1 ▸ h d0 d1 hD0 hD1 hIs0 hIs1)
    pack tr m sl'
  by_cases ho : o.code ∈ tokenOpCodes
  · simp only [CoreBodySpec, ho, ↓reduceIte] at hBody
    exact (vaultOp_sim w cap ho hR.inv hSl hM hBody).elim fun _ ⟨tr, m, sl'⟩ => pack tr m sl'
  simp only [CoreBodySpec, ho, ↓reduceIte] at hBody
  by_cases hs : isSimpleOp o
  · simp only [hs, ↓reduceIte] at hBody
    exact fromRel (ok := fun _ => False) fun _ _ ha hb ia ib => .ofEq (hBody.2 _ _ ha hb ia ib)
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hBody
    exact fromRel hBody.2
/-- Multi-step Core `TxStep` traces refine `Star (stepOf cap 0)` via `OpContract.refines_star`. -/
theorem core_txTrace_refines_star (w : TypedWorld) (cap : Nat) {c c' : Chain} {s : W}
    (tr : LeanSVM.Verify.Star (TxStep w.progId Percolator.Core.dispatch (CoreAdm w)) c c')
    (hR : Percolator6ChainRel w c s) : ∃ s', Percolator6ChainRel w c' s' ∧ LeanSVM.Verify.Star (stepOf cap 0) s s' :=
  OpContract.refines_star (coreOpContract w) (fun x ms sg ix hCpi linked y a adm rel sp _ =>
    core_committed_sim w cap x ms sg ix hCpi linked y a adm rel sp) tr hR
private theorem starToTrace {α : Type} {R : α → α → Prop} {a b : α} (h : LeanSVM.Verify.Star R a b) :
    AbstractTrace R a b :=
  match h with | .refl _ => .refl a | .snoc h' st => .step (starToTrace h') st
/-- **Core compiled simulation (21/21 opcodes + reverted txs, 0 `WaveHandlers` premise, ZERO `coreRebalance`).** -/
theorem core_compiled_refines_star (w : TypedWorld) (cap : Nat) :
    RefinesStep (Percolator6ChainRel w) (CompiledPercolator6Step w .core) (AbstractTrace (stepOf cap 0)) := by
  intro c c' s hR hStep
  match hStep with
  | .core _ metas signers ix hCpi hB hPol h22 hSign hScope =>
    have hTx : TxStep w.progId Percolator.Core.dispatch (CoreAdm w) c
        (executeChainTxnWithCpi c w.progId Prog.core.dispatch metas signers ix hCpi) :=
      .tx c metas signers ix hCpi [] hB ⟨hPol, h22, hSign, hScope, rfl⟩
    rcases hTx.committed (coreOpContract w) with hEq | ⟨ms, sg, ix', hC', lnk, adm, sp, -⟩
    · rw [hEq]
      exact ⟨s, hR, .refl s⟩
    · obtain ⟨s', hR', tr⟩ := core_committed_sim w cap c ms sg ix' hC' lnk _ s adm hR sp
      exact ⟨s', hR', starToTrace tr⟩
private theorem rely_preserves_rel {w : TypedWorld} {c c' : AccountDb} {s : W}
    (hR : Percolator6ChainRel w c s) (hSlot : c'.slot = c.slot) (hRely : CoreRely w c c') :
    Percolator6ChainRel w c' s := by
  obtain ⟨hInv', -⟩ := stepFacts_of_rely hRely hR.inv
  obtain ⟨dA, -, hD, hDl, -⟩ := hR.inv
  obtain ⟨_, hD'⟩ := hRely.1 w.dexKey dA hD hDl.1
  have hEq : dexOf (c.acctOrEmpty w.dexKey) = dexOf (c'.acctOrEmpty w.dexKey) :=
    (congrArg dexOf (AgaveAuto.acctOrEmpty_eq_of_lookup hD)).trans
      (congrArg dexOf (AgaveAuto.acctOrEmpty_eq_of_lookup hD')).symm
  exact ⟨hInv', hSlot ▸ hR.slotEq, hEq ▸ hR.coreVaultEq, hEq ▸ hR.userCashEq, hEq ▸ hR.insuranceEq,
    hEq ▸ hR.bufferEq, hEq ▸ hR.payoutEq, hEq ▸ hR.feeEq, hR.reservedZero⟩
/-- Non-Core compiled refinement (`LimitMatcher`/`OracleAmmMatcher` unconditional, 5 companions under `CoreRely`). -/
theorem noncore_compiled_refines_star (w : TypedWorld) (cap : Nat) {p : Prog} (hp : p ≠ .core) :
    RefinesStep (Percolator6ChainRel w) (CompiledPercolator6Step w p) (AbstractTrace (stepOf cap (progIdx p))) := by
  intro c c' s hR hStep
  let ret {x : Chain} (hSl : x.slot = c.slot) (r : CoreRely w c x) :
      ∃ s', Percolator6ChainRel w x s' ∧ AbstractTrace (stepOf cap (progIdx p)) s s' :=
    ⟨s, rely_preserves_rel hR hSl r, .refl s⟩
  cases hStep with
  | core => exact absurd rfl hp
  | limitMatcher _ _ _ _ _ _ hNe hSys hSpl hB =>
    exact ret (executeChainTxnWithCpi_slot ..) (coreRely_of_external hNe (limitMatcher_external hSys hSpl hB _ _ _))
  | oracleAmm _ _ _ _ _ _ hNe hSys hSpl hB =>
    exact ret (executeChainTxnWithCpi_slot ..) (coreRely_of_external hNe (oracleAmm_external hSys hSpl hB _ _ _))
  | companion _ _ _ _ _ _ _ _ rely => exact ret (executeChainTxnWithCpi_slot ..) rely

/-! ## 3. Global compiled safety via `OpContractAuto` & `percolator6_compiled_safety_star` -/
/-- **Compiled 6-program trace safety (0 `WaveHandlers` premise, 0 `coreRebalance`, 0 undischarged `RefinesStep`).** -/
theorem percolator6_compiled_trace_safe {w : TypedWorld} {rules₀ auth₀ cap : Nat} {c₀ cₙ : AccountDb} {s₀ : W}
    (hR₀ : Percolator6ChainRel w c₀ s₀) (hSafe₀ : GlobalSafe rules₀ auth₀ cap s₀)
    (hTr : AbstractTrace (fun c c' => ∃ p, CompiledPercolator6Step w p c c') c₀ cₙ) :
    ∃ sₙ, Percolator6ChainRel w cₙ sₙ ∧ GlobalSafe rules₀ auth₀ cap sₙ ∧
      bucketSum sₙ = sₙ.coreVault ∧ sₙ.coreVault ≤ w.splBal cₙ := by
  have hRef : ∀ i, RefinesStep (Percolator6ChainRel w) (compiledStepOf w i)
      (AbstractTrace (percolator6 rules₀ auth₀ cap i).step) := fun i c c' s hR ⟨p, hp, hStep⟩ => by
    subst hp
    cases p
    case core => exact core_compiled_refines_star w cap c c' s hR hStep
    all_goals exact noncore_compiled_refines_star w cap (by decide) c c' s hR hStep
  have hMulti : AbstractTrace (AbstractRelyGuarantee.MultiCompiledStep (compiledStepOf w)) c₀ cₙ := by
    induction hTr with
    | refl => exact .refl _
    | step _ h ih => exact .step ih (.step (progIdx h.choose) ⟨_, rfl, h.choose_spec⟩)
  obtain ⟨sₙ, hRₙ, hSafeₙ⟩ := percolator6_compiled_safety_star hRef hR₀ hSafe₀ hMulti
  exact ⟨sₙ, hRₙ, hSafeₙ, hSafeₙ.bucketsConserved, hRₙ.coreVault_le_splBal⟩
/-- Program ID assignment across the eight compiled programs (`core` fixed at `w.progId`). -/
def progIdOf (w : TypedWorld) (extId : Prog → Pubkey) : Prog → Pubkey
  | .core => w.progId | p => extId p
/-- Admissibility for `OpContractAuto.MultiProgTxStep` (`#220` Stage 2 keeps `CoreRely` on CPI companions). -/
def progAdm (w : TypedWorld) (extId : Prog → Pubkey) (p : Prog) : TxPred :=
  match p with
  | .core => CoreAdm w
  | .limitMatcher | .oracleAmm => fun _ _ _ _ _ linked =>
      extId p ≠ w.progId ∧ extId p ≠ Pubkey.zero ∧ extId p ≠ splTokenProgId ∧ linked = []
  | _ => fun c ms sg ix hCpi linked =>
      CoreRely w c (executeChainTxnWithCpi c (extId p) p.dispatch ms sg ix hCpi) ∧ linked = []
private def nonCoreContract (w : TypedWorld) (extId : Prog → Pubkey) (p : Prog) (op : UInt8) :
    OpContract (progIdOf w extId p) p.dispatch op where
  Enabled := progAdm w extId p
  Spec := fun c ms sg ix hCpi linked c' =>
    p ≠ .core → progAdm w extId p c ms sg ix hCpi linked → c'.slot = c.slot ∧ CoreRely w c c'
  Foot := fun ms k => metaIsWritable ms k = true
  sound {c ms sg ix hCpi linked t} hB _ hRun hp hAdm := by
    have go {q : Prog} (hL : linked = []) (hpId : progIdOf w extId q = extId q)
        (hRun' : q.dispatch ACC_MEM_LO
          (LinkedCpiAuto.serializeTxWithLinkedCpi c ms sg ix (progIdOf w extId q) hCpi linked) = .ok () t)
        (hR : CoreRely w c (executeChainTxnWithCpi c (extId q) q.dispatch ms sg ix hCpi)) :
        (commitTx c ms sg t).slot = c.slot ∧ CoreRely w c (commitTx c ms sg t) := by
      have hEq : executeChainTxnWithCpi c (extId q) q.dispatch ms sg ix hCpi = commitTx c ms sg t := by
        subst hL
        rw [LinkedCpiAuto.serializeTxWithLinkedCpi_nil, hpId] at hRun'
        unfold executeChainTxnWithCpi
        dsimp only
        rw [hRun']
      exact hEq ▸ ⟨executeChainTxnWithCpi_slot .., hR⟩
    cases p
    case core => exact absurd rfl hp
    case limitMatcher =>
      exact go hAdm.2.2.2 rfl hRun
        (coreRely_of_external hAdm.1 (limitMatcher_external hAdm.2.1 hAdm.2.2.1 hB _ _ _))
    case oracleAmm =>
      exact go hAdm.2.2.2 rfl hRun
        (coreRely_of_external hAdm.1 (oracleAmm_external hAdm.2.1 hAdm.2.2.1 hB _ _ _))
    all_goals exact go hAdm.2 rfl hRun hAdm.1
  frame {c ms sg ix hCpi linked t} _ _ _ k hClean := by
    simp only [Chain.acctOrEmpty, commitTx_not_writable_eq c ms sg t ((Bool.not_eq_true _).mp hClean)]
/-- Unified `OpContract` family over all eight compiled programs. -/
def progContract (w : TypedWorld) (extId : Prog → Pubkey) (p : Prog) (op : UInt8) :
    OpContract (progIdOf w extId p) p.dispatch op :=
  match p with | .core => coreOpContract w op | _ => nonCoreContract w extId _ op
private theorem starToMulti {rules₀ auth₀ cap : Nat} {a b : W} (h : LeanSVM.Verify.Star (stepOf cap 0) a b) :
    LeanSVM.Verify.Star (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) a b :=
  match h with | .refl _ => .refl a | .snoc h' st => .snoc (starToMulti h') (.step 0 st)
private theorem multiProg_sim (w : TypedWorld) (extId : Prog → Pubkey) (rules₀ auth₀ cap : Nat) (p : Prog)
    (x : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
    (linked : List (List UInt8)) (y : Chain) (a : W) (adm : progAdm w extId p x ms sg ix hCpi linked)
    (rel : Percolator6ChainRel w x a) (sp : (progContract w extId p (byteArrayRead ix 0)).Spec x ms sg ix hCpi linked y)
    (_ : ∀ k, ¬ (progContract w extId p (byteArrayRead ix 0)).Foot ms k → y.acctOrEmpty k = x.acctOrEmpty k) :
    ∃ a', Percolator6ChainRel w y a' ∧
      LeanSVM.Verify.Star (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) a a' := by
  cases p
  case core =>
    obtain ⟨a', rel', seg⟩ := core_committed_sim w cap x ms sg ix hCpi linked y a adm rel sp
    exact ⟨a', rel', starToMulti seg⟩
  all_goals
    obtain ⟨hSl, hRely⟩ := sp (by decide) adm
    exact ⟨a, rely_preserves_rel rel hSl hRely, .refl a⟩
/-- Multi-program trace refinement via `OpContractAuto.multiProg_refines_star` (ZERO `coreRebalance`). -/
theorem percolator6_multiProg_refines_star (w : TypedWorld) (extId : Prog → Pubkey) {rules₀ auth₀ cap : Nat}
    {c c' : Chain} {s : W}
    (tr : LeanSVM.Verify.Star (MultiProgTxStep (progIdOf w extId) Prog.dispatch (progAdm w extId)) c c')
    (hR : Percolator6ChainRel w c s) :
    ∃ s', Percolator6ChainRel w c' s' ∧
      LeanSVM.Verify.Star (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) s s' :=
  OpContractAuto.multiProg_refines_star (progContract w extId) (multiProg_sim w extId rules₀ auth₀ cap) tr hR
/-- Multi-program `GlobalSafe` preservation via `OpContractAuto.multiProg_preserves_inv` (ZERO `coreRebalance`). -/
theorem percolator6_multiProg_preserves_inv (w : TypedWorld) (extId : Prog → Pubkey) {rules₀ auth₀ cap : Nat}
    {c c' : Chain} {s : W}
    (tr : LeanSVM.Verify.Star (MultiProgTxStep (progIdOf w extId) Prog.dispatch (progAdm w extId)) c c')
    (hR : Percolator6ChainRel w c s) (hSafe : GlobalSafe rules₀ auth₀ cap s) :
    ∃ s', Percolator6ChainRel w c' s' ∧ GlobalSafe rules₀ auth₀ cap s' ∧
      LeanSVM.Verify.Star (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) s s' :=
  OpContractAuto.multiProg_preserves_inv (progContract w extId) (multiProg_sim w extId rules₀ auth₀ cap)
    (fun a _ hI ⟨j, st⟩ => globalSafe_iff.mpr (AbstractRelyGuarantee.rg_n_compose (percolator6 rules₀ auth₀ cap)
      (percolator6_pairwise_compatible rules₀ auth₀ cap) (globalSafe_iff.mp hI) (.step (.refl a) (.step j st))))
    tr hR hSafe

/-! ## 4. Non-vacuity witness: real non-stutter Core step + LimitMatcher step -/
private abbrev wDex : Pubkey := concreteTypedWorld.dexKey
private abbrev wVault : Pubkey := concreteTypedWorld.vaultKey
private def witMetas := withdrawMetas wDex ⟨9, 9, 9, 9⟩ ⟨7, 7, 7, 7⟩ ⟨8, 8, 8, 8⟩ ⟨6, 6, 6, 6⟩ wVault
private def witIx : ByteArray := ⟨#[7, 40, 0, 0, 0, 0, 0, 0, 0]⟩
private def witS₀ : W :=
  ⟨100, 100, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 1000, 500, 0, 10, 0, 1000⟩
private def witC₁ :=
  executeChainTxnWithCpi wChain concreteTypedWorld.progId Prog.core.dispatch witMetas [⟨7, 7, 7, 7⟩] witIx
    defaultCpiHandler
private def witC₂ :=
  executeChainTxnWithCpi witC₁ ⟨1, 0, 0, 0⟩ Prog.limitMatcher.dispatch [] [] ByteArray.empty defaultCpiHandler
private theorem witChain_inv : concreteTypedWorld.Inv wChain := by
  have hAccts : ∀ {k a}, wChain.accts k = some a →
      a.data.size ≠ Market.size.toNat ∧ (a.data.size = portfolioLayout.totalSize.toNat → PflMmExact a) := fun h => by
    unfold wChain WitnessAuto.mkChain at h
    rcases by simpa only [List.mem_cons, List.not_mem_nil, or_false] using List.mem_of_find?_eq_some h with
      rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨by decide +kernel, fun hsz => absurd hsz (by decide +kernel)⟩
      | exact ⟨by decide +kernel, fun _ => (by decide +kernel : (pflOf _).totalLockedMm.toNat = legSum Leg.lockedMm _)⟩
  refine ⟨wChain.acctOrEmpty wDex, wChain.acctOrEmpty wVault, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, ?_, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ h hm _ => absurd hm.2.1 (hAccts h).1,
    fun _ _ h hp _ => (hAccts h).2 hp.2.1⟩
  unfold DexBucketsConserved
  decide +kernel
/-- Real compiled `Core.dispatch` Op 7 (`WithdrawCollateral 40`) on `wChain` (`coreVault` & `userCash` `100 → 60`,
    exact `CoreStep.userWithdraw 40`) followed by `LimitMatcher`. -/
theorem compiled_6prog_refinement_witness :
    ∃ s₁ sₙ : W, CoreStep witS₀ s₁ ∧ s₁ ≠ witS₀ ∧ s₁.coreVault = 60 ∧ s₁.userCash = 60 ∧
      Percolator6ChainRel concreteTypedWorld witC₂ sₙ ∧ GlobalSafe 7 9 2000 sₙ ∧
      bucketSum sₙ = sₙ.coreVault ∧ sₙ.coreVault = 60 ∧ sₙ.userCash = 60 ∧
      sₙ.coreVault ≤ concreteTypedWorld.splBal witC₂ := by
  let S : ConstructiveChainAuto.LocalTxSetup wChain witMetas [⟨7, 7, 7, 7⟩] witIx
      concreteTypedWorld.progId := ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hR₀ : Percolator6ChainRel concreteTypedWorld wChain witS₀ := ⟨witChain_inv, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩
  have hNe : (⟨7, 7, 7, 7⟩ : Pubkey) ≠ wVault := by decide
  have hStep₁ : CompiledPercolator6Step concreteTypedWorld .core wChain witC₁ :=
    .core wChain witMetas [⟨7, 7, 7, 7⟩] witIx defaultCpiHandler S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (defaultCpiHandler_token2022NoOwnerEscalation _) (fun k hk => (List.mem_singleton.mp hk) ▸
        (Classical.em _).elim (fun hO => Or.inr ⟨hNe, hO⟩) (fun hO => Or.inl ⟨hNe, hO⟩))
      (fun _ _ _ _ => concreteTypedWorld_vaultSeedScope rfl)
  have hStep₂ : CompiledPercolator6Step concreteTypedWorld .limitMatcher witC₁ witC₂ := .limitMatcher ⟨1, 0, 0, 0⟩
    witC₁ [] [] ByteArray.empty defaultCpiHandler (by decide) (by decide) (by decide) (nil_bounds witC₁)
  obtain ⟨t, p, -, tc, vb, -, -, -⟩ := op7_flat_withdraw_exists (P := PromiseCoreWindDownCranksFwd.witPolicy) S
    (fun _ _ => ⟨trivial, id⟩) wReady (by decide) (by decide) (by decide +kernel)
  have hRun : Core.dispatch ACC_MEM_LO
      (serializeTx wChain witMetas [⟨7, 7, 7, 7⟩] witIx concreteTypedWorld.progId) = .ok () t := p.run
  have hExec : witC₁ = commitTx wChain witMetas [⟨7, 7, 7, 7⟩] t := by
    unfold witC₁ executeChainTxnWithCpi
    dsimp only [Prog.dispatch]
    rw [serializeTxWithCpi_default, hRun]
  have hVb1 : (dexOf (witC₁.acctOrEmpty wDex)).vaultBalance.toNat = 60 :=
    hExec ▸ congrArg UInt64.toNat (vb.trans (show _ = (60 : UInt64) by decide +kernel))
  have hTc1 : (dexOf (witC₁.acctOrEmpty wDex)).totalCapital.toNat = 60 :=
    hExec ▸ congrArg UInt64.toNat (tc.trans (show _ = (60 : UInt64) by decide +kernel))
  have hCore₁ : CoreStep witS₀ { witS₀ with coreVault := 60, userCash := 60 } :=
    .userWithdraw 40 (by decide) (by decide) (by decide)
  obtain ⟨s₁', hR₁, -⟩ := core_compiled_refines_star concreteTypedWorld 2000 wChain witC₁ witS₀ hR₀ hStep₁
  obtain ⟨sₙ, hRₙ, hSafeₙ, hSumₙ, hSplₙ⟩ := percolator6_compiled_trace_safe hR₀
    (⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ : GlobalSafe 7 9 2000 witS₀)
    (.step (.step (.refl wChain) ⟨.core, hStep₁⟩) ⟨.limitMatcher, hStep₂⟩)
  have hR₂ : Percolator6ChainRel concreteTypedWorld witC₂ s₁' := rely_preserves_rel hR₁ (executeChainTxnWithCpi_slot ..)
    (coreRely_of_external (by decide) (limitMatcher_external (by decide) (by decide) (nil_bounds witC₁) _ _ _))
  exact ⟨_, sₙ, hCore₁, @percolator6_no_identity_step 2000 0 witS₀ _ hCore₁, rfl, rfl, hRₙ, hSafeₙ, hSumₙ,
    hRₙ.coreVaultEq.trans (hR₂.coreVaultEq.symm.trans (hR₁.coreVaultEq.trans hVb1)),
    hRₙ.userCashEq.trans (hR₂.userCashEq.symm.trans (hR₁.userCashEq.trans hTc1)), hSplₙ⟩
end Percolator.Verify.Promise6ProgCompiledRefinement
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Promise6ProgCompiledRefinement."
