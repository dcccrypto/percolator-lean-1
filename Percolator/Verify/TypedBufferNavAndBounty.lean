import Percolator.Verify.TypedInsCoreLiveOpsLaw
import Percolator.Verify.TypedBufferExitLiveness
import LeanSVM.Verify.WitnessAuto
import Percolator.Verify.TypedPnlSolvent
import Percolator.Verify.TypedDustRouting

/-!
Part 2 of issue 107: buffer-pool compiled refinement and bounty without `hcap`.

Part (b) defines `MktBufStepLaw` and `CoreBufLiveOpRecord` over all 21 Core
`LiveOp`s, plus `CombinedBufStep` linking the real compiled buffer-pool
handlers (`InsuranceModule` kind 1 dispatch branches: `InitPool`, `Deposit`,
`RequestWithdraw`, `CancelWithdraw`, `ExecuteWithdraw` via `handleWithdraw`,
and `CloseReceipt`) and Core buffer transitions to the abstract `BufferTrace`.
The refinement `combinedBufTrace_refines_bufferTrace` is unconditional.

Part (c) observes that `WithdrawInsurance` can break the fronting-cap premise
`hcap`, so the bounty theorem is restated without it: its first conclusion
uses the exact solvency bound `(I + F) * S0` instead of `2 * I * S0`, and the
remaining conclusions are proved directly from `MktGlobalInv` mutex and
`MarketPnlSolvent`, with no cap premise anywhere.
-/
namespace Percolator.Verify.TypedBufferNavAndBounty

open LeanSVM.Verify.DoStep LeanSVM.Verify.WireAuto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator InsuranceModule
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedChainComposition (LiveOp mktOf MktGlobalInv IsMktAcct)
open Percolator.Verify.TypedPnlSolvent (D_PNL MarketPnlSolvent TypedMktPnlSolventInv
  marketLegs unrealLong unrealShort sideUnreal legUnreal)

/-- Market buffer cash `B` at `MktOff.buffer`. -/
def acctMktBuffer (a : ChainAcct) : UInt64 :=
  byteArrayReadU64 a.data MktOff.buffer.toNat

/-- Market buffer authority at `MktOff.bufferAuth`. -/
def acctMktBufferAuth (a : ChainAcct) : Pubkey :=
  byteArrayReadPubkey a.data MktOff.bufferAuth.toNat

/-- Status either stays or flips from active to wind-down. -/
def BufStatusMono (m1 m2 : ChainAcct) : Prop :=
  acctMktStatus m2 = acctMktStatus m1 ∨
    (acctMktStatus m1 = STATUS_ACTIVE ∧ acctMktStatus m2 = STATUS_WINDDOWN)

/-- A pure buffer charge: `writeOffShortfall` style, cash drops by `chg` and
the fronting-cap bps is preserved. -/
def BufChargeShape (m1 m2 : ChainAcct) : Prop :=
  ∃ chg : Nat,
    (acctMktBuffer m2).toNat + chg = (acctMktBuffer m1).toNat ∧
    BufStatusMono m1 m2 ∧
    acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1

/-- The pre-sweep market is determined by the resolution fields or the claimed
positive PnL. The claim amount is the decrease in the outstanding claims, and its
payout uses the fixed resolution ratio, exactly as `handleClaimResolved`. -/
def bufPreSweep (m1 m2 : ChainAcct) : Market :=
  let m := mktOf m1
  if m.status = STATUS_WINDDOWN then
    { m with
      status := STATUS_RESOLVED
      insFronted := 0
      resolvedNum := min m.realizedPool m.totalPosPnl
      resolvedDen := m.totalPosPnl }
  else
    let claimed := m.totalPosPnl.toNat - (mktOf m2).totalPosPnl.toNat
    let pay := if m.resolvedDen = 0 then 0 else
      UInt64.ofNat (claimed * m.resolvedNum.toNat / m.resolvedDen.toNat)
    { m with
      totalPosPnl := UInt64.ofNat (m.totalPosPnl.toNat - claimed)
      realizedPool := m.realizedPool - pay }

/-- Exact deterministic routing. Claims remaining is the only reason to skip
`sweepResolvedDust`. Its inputs come from the pre-sweep account, with no freely
chosen sweep flag or residual. The market projection is independent of dex data. -/
def BufResolvedRouting (m1 m2 : ChainAcct) : Prop :=
  let before := bufPreSweep m1 m2
  let after := if before.totalPosPnl = 0 then
    (TypedDustRouting.dustSweepSpec
      (decide (before.insuranceAuth ≠ Pubkey.zero))
      (decide (before.bufferAuth ≠ Pubkey.zero))
      (decide (before.rewardRecipient ≠ Pubkey.zero)) (Dex.readBytes ByteArray.empty) before).2
    else before
  (mktOf m2).totalPosPnl.toNat ≤ (mktOf m1).totalPosPnl.toNat ∧ mktOf m2 = after

/-- Resolution and subsequent claims have their own status and sweep law. -/
def BufResolvedSweep (m1 m2 : ChainAcct) : Prop :=
  (acctMktStatus m1 = STATUS_WINDDOWN ∨ acctMktStatus m1 = STATUS_RESOLVED) ∧
  acctMktStatus m2 = STATUS_RESOLVED ∧ (acctMktInsFronted m2).toNat = 0 ∧
  (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat ∧ BufResolvedRouting m1 m2

/-- The resolved routing used above is the exact compiled dust sweep, including
orphan buffer to rewards/residual and orphan buffer to insurance. -/
theorem compiled_resolved_dust_buffer_routing {d m p : Ptr}
    (pf : Percolator.Core.Kernels.Specs.PFrame d m p) {s t : SvmState}
    (pos : (Market.read s m).totalPosPnl = 0)
    (resolved : (Market.read s m).status = STATUS_RESOLVED)
    (run : Percolator.Core.Kernels.sweepResolvedDust d m s = .ok () t) :
    Market.read t m =
      (TypedDustRouting.dustSweepSpec
        (decide ((Market.read s m).insuranceAuth ≠ Pubkey.zero))
        (decide ((Market.read s m).bufferAuth ≠ Pubkey.zero))
        (decide ((Market.read s m).rewardRecipient ≠ Pubkey.zero))
        (Dex.read s d) (Market.read s m)).2 :=
  (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl pos resolved run).1.2

/-- The buffer step law, mirroring `MktInsStepLaw` for the buffer cash `B`.
A buffer decrease is either a buffer-authority withdrawal (signed, insurance
fields unchanged), a buffer top-up, a non-resolution charge preserving the
combined `I + F` sum, or the dedicated resolved dust-routing branch. -/
def MktBufStepLaw (progId : Pubkey) (signers : List Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    let B1 := (acctMktBuffer a1).toNat
    let B2 := (acctMktBuffer a2).toNat
    (acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED) ∧
    (acctMktStatus a2 = STATUS_RESOLVED →
      (acctMktStatus a1 ≠ STATUS_RESOLVED ∨ (acctMktInsFronted a1).toNat = 0) →
      (acctMktInsFronted a2).toNat = 0) ∧
    ((acctMktBufferAuth a1 ≠ Pubkey.zero ∧ acctMktBufferAuth a1 ∈ signers ∧
        B2 ≤ B1 ∧ (acctMktInsurance a2).toNat = (acctMktInsurance a1).toNat ∧
        (acctMktInsFronted a2).toNat = (acctMktInsFronted a1).toNat) ∨
      (B1 ≤ B2 ∧ (acctMktInsFronted a2).toNat ≤ (acctMktInsFronted a1).toNat ∧
        acctMktStatus a2 = acctMktStatus a1) ∨
      (B2 ≤ B1 ∧
        (acctMktInsurance a1).toNat + (acctMktInsFronted a1).toNat ≤
          (acctMktInsurance a2).toNat + (acctMktInsFronted a2).toNat ∧
        BufStatusMono a1 a2) ∨ BufResolvedSweep a1 a2)

/-- Keep-record buffer steps satisfy the law by the top-up branch. -/
theorem mktBufStepLaw_of_keepRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hB : (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat) :
    MktBufStepLaw pid sg m1 m2 := fun _ _ =>
  ⟨fun h => hS.trans h, fun h2 hPre => by
    rcases hPre with hne | hf0
    · exact absurd (hS.symm.trans h2) hne
    · rw [hF, hf0],
    Or.inr (Or.inl ⟨Nat.le_of_eq hB.symm, Nat.le_of_eq hF, hS⟩)⟩

/-- Buffer top-ups (`DepositBuffer`, op 24) satisfy the law. -/
theorem mktBufStepLaw_of_bufInRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hB : (acctMktBuffer m1).toNat ≤ (acctMktBuffer m2).toNat)
    (hF : (acctMktInsFronted m2).toNat ≤ (acctMktInsFronted m1).toNat) :
    MktBufStepLaw pid sg m1 m2 := fun _ _ =>
  ⟨fun h => hS.trans h, fun h2 hPre => by
    rcases hPre with hne | hf0
    · exact absurd (hS.symm.trans h2) hne
    · omega,
    Or.inr (Or.inl ⟨hB, hF, hS⟩)⟩

/-- Buffer authority withdrawals (`WithdrawBuffer`, op 25) satisfy the law. -/
theorem mktBufStepLaw_of_withdrawBufferRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (hAuth : acctMktBufferAuth m1 ≠ Pubkey.zero)
    (hSig : acctMktBufferAuth m1 ∈ sg) (hS : acctMktStatus m2 = acctMktStatus m1)
    (hB : (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat)
    (hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat) :
    MktBufStepLaw pid sg m1 m2 := fun _ _ =>
  ⟨fun h => hS.trans h, fun h2 hPre => by
    rcases hPre with hne | hf0
    · exact absurd (hS.symm.trans h2) hne
    · rw [hF, hf0],
    Or.inl ⟨hAuth, hSig, hB, hI, hF⟩⟩

/-- Settle charges (ops 10, 11, 12, 13, 23 and 14) satisfy the law: the
insurance sum is preserved by `InsSettleShape` and the buffer only drops. -/
theorem mktBufStepLaw_of_settleChargeRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (hIns : InsSettleShape m1 m2) (hBuf : BufChargeShape m1 m2) :
    MktBufStepLaw pid sg m1 m2 := by
  obtain ⟨R, A, hI, hF, hSt, -, hResA, -⟩ := hIns
  obtain ⟨chg, hB, hStB, -⟩ := hBuf
  intro _ _
  have hs1_of_res2 : acctMktStatus m2 = STATUS_RESOLVED →
      acctMktStatus m1 = STATUS_RESOLVED := fun h2 => by
    rcases hStB with hEq | ⟨hAct, hWd⟩
    · exact hEq.symm.trans h2
    · exact absurd (hWd.symm.trans h2) (by decide)
  refine ⟨?_, ?_, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hStB⟩))⟩
  · intro h1
    rcases hStB with hEq | ⟨hAct, -⟩
    · exact hEq.trans h1
    · exact absurd (hAct.symm.trans h1) (by decide)
  · intro h2 hPre
    have hs1 : acctMktStatus m1 = STATUS_RESOLVED := hs1_of_res2 h2
    have hF1 : (acctMktInsFronted m1).toNat = 0 := by
      rcases hPre with hne | hf0
      · exact absurd hs1 hne
      · exact hf0
    have hA : A = 0 := hResA hs1
    omega

/-- Resolution accepts the actual wind-down to resolved transition. -/
theorem mktBufStepLaw_of_resolveRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (h : BufResolvedSweep m1 m2) : MktBufStepLaw pid sg m1 m2 := fun _ _ =>
  ⟨fun _ => h.2.1, fun _ _ => h.2.2.1, Or.inr (Or.inr (Or.inr h))⟩

/-- Claims use the same dust routing after resolution. -/
theorem mktBufStepLaw_of_claimResolvedRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (h : BufResolvedSweep m1 m2) : MktBufStepLaw pid sg m1 m2 :=
  mktBufStepLaw_of_resolveRecord h

/-- `WithdrawInsurance` (op 9) leaves the buffer untouched. -/
theorem mktBufStepLaw_of_withdrawInsuranceRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (hS : acctMktStatus m2 = acctMktStatus m1)
    (hB : (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat) :
    MktBufStepLaw pid sg m1 m2 :=
  mktBufStepLaw_of_keepRecord hS hB hF

/-- The buffer record shape of every Core LiveOp, all 21 of them. -/
def CoreBufLiveOpRecord (op : LiveOp) (sg : List Pubkey) (m1 m2 : ChainAcct) : Prop :=
  match op with
  | .refreshLeg | .trade | .liquidate | .clearDeadLeg | .tradeWithMatcher =>
      InsSettleShape m1 m2 ∧ BufChargeShape m1 m2
  | .startWindDown => InsSettleShape m1 m2 ∧ BufChargeShape m1 m2
  | .depositBuffer =>
      (∃ amt : Nat, (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat + amt) ∧
      acctMktStatus m2 = acctMktStatus m1 ∧
      (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat ∧
      (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat
  | .withdrawBuffer =>
      acctMktBufferAuth m1 ≠ Pubkey.zero ∧ acctMktBufferAuth m1 ∈ sg ∧
      acctMktStatus m2 = acctMktStatus m1 ∧
      (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat ∧
      (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat ∧
      (∃ amt : Nat, 0 < amt ∧
        (acctMktBuffer m2).toNat + amt = (acctMktBuffer m1).toNat)
  | .withdrawInsurance =>
      acctMktInsuranceAuth m1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth m1 ∈ sg ∧
      acctMktStatus m2 = acctMktStatus m1 ∧
      (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat ∧
      (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat ∧
      (acctMktInsurance m2).toNat ≤ (acctMktInsurance m1).toNat
  | .resolveMarket => acctMktStatus m1 = STATUS_WINDDOWN ∧ BufResolvedSweep m1 m2
  | .claimResolved => acctMktStatus m1 = STATUS_RESOLVED ∧ BufResolvedSweep m1 m2
  | _ =>
      acctMktStatus m2 = acctMktStatus m1 ∧
      (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat ∧
      (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat ∧
      acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1

/-- The buffer step law for every Core LiveOp, with no op left out. -/
theorem mktBufStepLaw_of_any_core_buf_liveOp {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (op : LiveOp) (h : CoreBufLiveOpRecord op sg m1 m2) :
    MktBufStepLaw pid sg m1 m2 := by
  cases op
  · exact mktBufStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktBufStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktBufStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktBufStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktBufStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktBufStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktBufStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktBufStepLaw_of_withdrawInsuranceRecord h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  · exact mktBufStepLaw_of_settleChargeRecord h.1 h.2
  · exact mktBufStepLaw_of_settleChargeRecord h.1 h.2
  · exact mktBufStepLaw_of_settleChargeRecord h.1 h.2
  · exact mktBufStepLaw_of_settleChargeRecord h.1 h.2
  · exact mktBufStepLaw_of_settleChargeRecord h.1 h.2
  · exact mktBufStepLaw_of_resolveRecord h.2
  · exact mktBufStepLaw_of_claimResolvedRecord h.2
  · exact mktBufStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktBufStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktBufStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktBufStepLaw_of_settleChargeRecord h.1 h.2
  · obtain ⟨amt, hB⟩ := h.1
    exact mktBufStepLaw_of_bufInRecord h.2.1 (by omega) (Nat.le_of_eq h.2.2.2)
  · obtain ⟨amt, -, hB⟩ := h.2.2.2.2.2
    exact mktBufStepLaw_of_withdrawBufferRecord h.1 h.2.1 h.2.2.1 (by omega) h.2.2.2.1 h.2.2.2.2.1

/-- Actual compiled memory with opcode-specific ghost updates. -/
def moduleBufPost (s : SvmState) (pool market : AccountView) (inn outw : Nat)
    (a : BufferState) : BufferState :=
  { cash := (s.readU64 (market.dataPtr + MktOff.buffer)).toNat
    totalShares := (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat
    cumIn := a.cumIn + inn
    cumOut := a.cumOut + outw
    cumCharged := a.cumCharged }

/-- Core charges are exactly the settlement and resolution opcodes. -/
def BufChargeOp (op : LiveOp) : Prop :=
  op = .refreshLeg ∨ op = .trade ∨ op = .liquidate ∨ op = .clearDeadLeg ∨
    op = .tradeWithMatcher ∨ op = .startWindDown ∨ op = .resolveMarket ∨ op = .claimResolved

/-- All other Core opcodes preserve the buffer record and every ghost counter. -/
def BufKeepOp (op : LiveOp) : Prop :=
  op ≠ .depositBuffer ∧ op ≠ .withdrawBuffer ∧ ¬ BufChargeOp op

/-- Exact handler market-account slot position for each Core LiveOp:
    `startWindDown` and `updateOracle` take the market at slot 0, `tradeWithMatcher`
    takes `k` trailing markets at slots `6 .. 6 + k - 1` (`k = ix[1]`), every other
    market-mutating op takes the market at slot 1, and marketless keep-ops leave the
    tracked market untouched. -/
def CoreMktSlotOk (op : LiveOp) (pre : SvmState) (ix : LeanSVM.ByteSlice)
    (index : UInt64) : Prop :=
  match op with
  | .startWindDown | .updateOracle => index = 0
  | .tradeWithMatcher =>
      6 ≤ index.toNat ∧ index.toNat < 6 + (pre.readU8 (ix.ptr + 1)).toNat
  | .createMarket | .depositInsurance | .withdrawInsurance | .refreshLeg
  | .trade | .liquidate | .clearDeadLeg | .resolveMarket | .claimResolved
  | .claimReward | .depositBuffer | .withdrawBuffer => index = 1
  | _ => True

/-- The record's opcode is the byte parsed by the successful Core dispatch, and
`market` is bound to the exact handler market account slot for `op`. -/
def CoreBufExecution (op : LiveOp) (m1 m2 : ChainAcct) : Prop :=
  ∃ (input : Ptr) (pre post : SvmState) (n : UInt64) (first market : AccountView)
    (ix : LeanSVM.ByteSlice) (pid : Ptr) (index : UInt64),
    Core.dispatch input pre = .ok () post ∧
    parseIxOnly input pre = .ok (n, first, ix, pid) pre ∧
    pre.readU8 ix.ptr = op.code ∧
    CoreMktSlotOk op pre ix index ∧
    Market.read pre market.dataPtr = mktOf m1 ∧
    Market.read post market.dataPtr = mktOf m2 ∧
    index < n ∧ skipAccounts first index pre = .ok market pre

inductive CombinedBufStep (percProgId poolKey : Pubkey) : BufferState → BufferState → Prop
  | modInitPool {input : Ptr} {s s' : SvmState}
      {pool payer market dex mint core sys : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
      {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (run : InsuranceModule.handleInitPool input s = .ok () s')
      (parse : parseStrict7 input PErr.aliasedAccounts s =
        .ok (pool, payer, market, dex, mint, core, sys, ix, pid) s)
      (coreEq : accKey s core = percProgId)
      (marketOwner : readPubkey s market.ownerPtr = percProgId)
      (poolEq : accKey s pool = poolKey)
      (hKind : s'.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 1)
      (virgin : a.totalShares = 0)
      (hCash : a.cash = (s.readU64 (market.dataPtr + MktOff.buffer)).toNat)
      (cashFrame : s'.readU64 (market.dataPtr + MktOff.buffer) =
        s.readU64 (market.dataPtr + MktOff.buffer))
      (sharesZero : s'.readU64 (pool.dataPtr + InsPoolOff.totalShares) = 0) :
      CombinedBufStep percProgId poolKey a a
  | modDeposit {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleDeposit input s = .ok () s')
      (parse : v.Parsed input s) (poolEq : accKey s v.pool = poolKey)
      (coreEq : accKey s v.core = percProgId)
      (marketOwner : readPubkey s v.market.ownerPtr = percProgId)
      (layout : InsDepositLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
        v.vault v.tokenProgram v.core)
      (link : s.linkedCalleeProgs = [])
      (contract : CoreBufDepositCpiContract percProgId s.cpiHandler)
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
      CombinedBufStep percProgId poolKey a
        (moduleBufPost s' v.pool v.market (s.readU64 (v.ix.ptr + 1)).toNat 0 a)
  | modWithdraw {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleWithdraw input s = .ok () s')
      (parse : v.Parsed input s) (poolEq : accKey s v.pool = poolKey)
      (coreEq : accKey s v.core = percProgId)
      (marketOwner : readPubkey s v.market.ownerPtr = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (v.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (v.market.dataPtr + MktOff.marketId) =
        s.readU64 (v.pool.dataPtr + InsPoolOff.marketId))
      (layout : InsWithdrawLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
        v.vault v.tokenProgram v.core)
      (link : s.linkedCalleeProgs = [])
      (contract : CoreBufWithdrawCpiContract percProgId s.cpiHandler)
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
      CombinedBufStep percProgId poolKey a
        (moduleBufPost s' v.pool v.market 0
          (a.cash - (s'.readU64 (v.market.dataPtr + MktOff.buffer)).toNat) a)
  | modRequestWithdraw {input : Ptr} {s s' : SvmState} {pool market : AccountView}
      {n : UInt64} {ix : LeanSVM.ByteSlice} {pid : Ptr} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleRequestWithdraw input s = .ok () s')
      (parse : parseIxOnly input s = .ok (n, pool, ix, pid) s)
      (marketKey : accKey s market = readPubkey s (pool.dataPtr + InsPoolOff.market))
      (marketOwner : readPubkey s market.ownerPtr = percProgId)
      (poolEq : accKey s pool = poolKey)
      (hCash : a.cash = (s.readU64 (market.dataPtr + MktOff.buffer)).toNat)
      (hCash' : (s'.readU64 (market.dataPtr + MktOff.buffer)).toNat = a.cash)
      (hShares : a.totalShares = (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (hShares' : (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = a.totalShares) :
      CombinedBufStep percProgId poolKey a a
  | modCancelWithdraw {input : Ptr} {s s' : SvmState} {pool receipt owner market : AccountView}
      {ix : LeanSVM.ByteSlice} {pid : Ptr} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (run : InsuranceModule.handleCancelWithdraw input s = .ok () s')
      (parse : parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, pid) s)
      (poolEq : accKey s pool = poolKey)
      (receiptPool : readPubkey s (receipt.dataPtr + InsRecOff.pool) = poolKey)
      (kind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 1)
      (cash : a.cash = (s.readU64 (market.dataPtr + MktOff.buffer)).toNat)
      (shares : a.totalShares = (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (cashFrame : (s'.readU64 (market.dataPtr + MktOff.buffer)).toNat = a.cash)
      (sharesFrame : (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = a.totalShares) :
      CombinedBufStep percProgId poolKey a a
  | modCloseReceipt {input : Ptr} {s s' : SvmState} {pool receipt owner market : AccountView}
      {ix : LeanSVM.ByteSlice} {pid : Ptr} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (run : InsuranceModule.handleCloseReceipt input s = .ok () s')
      (parse : parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, pid) s)
      (poolEq : accKey s pool = poolKey)
      (receiptPool : readPubkey s (receipt.dataPtr + InsRecOff.pool) = poolKey)
      (kind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 1)
      (cash : a.cash = (s.readU64 (market.dataPtr + MktOff.buffer)).toNat)
      (shares : a.totalShares = (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (cashFrame : (s'.readU64 (market.dataPtr + MktOff.buffer)).toNat = a.cash)
      (sharesFrame : (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = a.totalShares) :
      CombinedBufStep percProgId poolKey a a
  | coreDeposit (amt : Nat) {sg : List Pubkey} {m1 m2 : ChainAcct} {a : BufferState}
      (execution : CoreBufExecution .depositBuffer m1 m2)
      (record : CoreBufLiveOpRecord .depositBuffer sg m1 m2)
      (net : (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat + amt)
      (cash : a.cash = (acctMktBuffer m1).toNat) :
      CombinedBufStep percProgId poolKey a
        {a with cash := a.cash + amt, cumIn := a.cumIn + amt}
  | coreWithdraw (amt : Nat) {sg : List Pubkey} {m1 m2 : ChainAcct} {a : BufferState}
      (execution : CoreBufExecution .withdrawBuffer m1 m2)
      (record : CoreBufLiveOpRecord .withdrawBuffer sg m1 m2)
      (net : (acctMktBuffer m2).toNat + amt = (acctMktBuffer m1).toNat)
      (cash : a.cash = (acctMktBuffer m1).toNat) :
      CombinedBufStep percProgId poolKey a
        {a with cash := a.cash - amt, cumOut := a.cumOut + amt}
  | coreCharge (amt : Nat) {sg : List Pubkey} {op : LiveOp} {m1 m2 : ChainAcct} {a : BufferState}
      (execution : CoreBufExecution op m1 m2)
      (opcode : BufChargeOp op) (record : CoreBufLiveOpRecord op sg m1 m2)
      (net : (acctMktBuffer m2).toNat + amt = (acctMktBuffer m1).toNat)
      (cash : a.cash = (acctMktBuffer m1).toNat) :
      CombinedBufStep percProgId poolKey a
        {a with cash := a.cash - amt, cumCharged := a.cumCharged + amt}
  | coreKeep {sg : List Pubkey} {op : LiveOp} {m1 m2 : ChainAcct} {a : BufferState}
      (execution : CoreBufExecution op m1 m2)
      (opcode : BufKeepOp op) (record : CoreBufLiveOpRecord op sg m1 m2)
      (cash : a.cash = (acctMktBuffer m1).toNat) :
      CombinedBufStep percProgId poolKey a a

/-- Every combined buffer step refines to a `BufferStep` trace. -/
theorem combinedBufStep_refines_bufferTrace {percProgId poolKey : Pubkey}
    {a b : BufferState} (h : CombinedBufStep percProgId poolKey a b) :
    BufferTrace a b := by
  cases h with
  | modInitPool => exact .refl _
  | @modDeposit input s post v a _ room hi kind run parse _ core _ layout link contract cash shares =>
    obtain ⟨w, parsed, facts⟩ := compiled_bufferDeposit_growth room hi kind run
    cases parse.unique parsed
    subst core
    obtain ⟨hCash, hShares⟩ := facts layout link contract
    have eqPost : moduleBufPost post v.pool v.market (s.readU64 (v.ix.ptr + 1)).toNat 0 a =
        { a with
          cash := a.cash + (s.readU64 (v.ix.ptr + 1)).toNat
          totalShares := a.totalShares +
            ((post.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat - a.totalShares)
          cumIn := a.cumIn + (s.readU64 (v.ix.ptr + 1)).toNat} := by
      simp only [moduleBufPost, Nat.add_zero]
      rw [hCash, ← cash, Nat.add_sub_cancel' (shares ▸ hShares)]
    rw [eqPost]
    exact .step (.refl _) (.deposit _ _)
  | @modWithdraw input s post v a _ room hi kind run parse _ core own len magic mktId
      layout link contract cash shares =>
    obtain ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid, hp, hn, hl,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
      (compiled_buffer_pool_withdraw_cpi_op25 room hi kind run).1
    cases parse.unique (a := v) (b := ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    dsimp only at cash shares
    obtain ⟨payout, facts⟩ := ref own len magic mktId layout link contract
    obtain ⟨_, hb, hr, hS, _, hprice, hpay, hcash, _, hshares, _⟩ := facts
    have hburn : (s.readU64 (ix.ptr + 1)).toNat ≤ a.totalShares := by omega
    have hprop : payout.toNat * a.totalShares ≤ (s.readU64 (ix.ptr + 1)).toNat * a.cash := by
      rw [shares, cash]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hprice.1) (Nat.div_mul_le_self _ _)
    have hpayout : payout.toNat ≤ a.cash := by omega
    have eqPost : moduleBufPost post pool m 0
        (a.cash - (post.readU64 (m.dataPtr + MktOff.buffer)).toNat) a =
        { a with
          cash := a.cash - payout.toNat
          totalShares := a.totalShares - (s.readU64 (ix.ptr + 1)).toNat
          cumOut := a.cumOut + payout.toNat} := by
      simp only [moduleBufPost, Nat.add_zero]
      rw [hcash, hshares, ← cash, ← shares, Nat.sub_sub_self hpayout]
    rw [eqPost]
    exact .step (.refl _) (.withdraw _ _ hburn hpayout hprop)
  | modRequestWithdraw => exact .refl _
  | modCancelWithdraw => exact .refl _
  | modCloseReceipt => exact .refl _
  | coreDeposit amt => exact .step (.refl _) (.donate amt)
  | coreWithdraw amt _ _ net cash => exact .step (.refl _) (.authWithdraw amt (by omega))
  | coreCharge amt _ _ _ net cash =>
    have le : amt ≤ a.cash := by omega
    simpa only [Nat.min_eq_left le] using BufferTrace.step (.refl a) (BufferStep.charge amt)
  | coreKeep => exact .refl _

/-- `BufferTrace` is transitive. -/
theorem bufferTrace_trans {a b c : BufferState}
    (h1 : BufferTrace a b) (h2 : BufferTrace b c) : BufferTrace a c := by
  induction h2 with
  | refl => exact h1
  | step _ hStep ih => exact .step ih hStep

/-- Combined buffer traces, snoc-built. -/
inductive CombinedBufTrace (percProgId poolKey : Pubkey) :
    BufferState → BufferState → Prop
  | refl (a : BufferState) : CombinedBufTrace percProgId poolKey a a
  | snoc {a b c : BufferState}
      (tr : CombinedBufTrace percProgId poolKey a b)
      (h : CombinedBufStep percProgId poolKey b c) :
      CombinedBufTrace percProgId poolKey a c

/-- Unconditional buffer refinement: every combined trace (compiled kind-1
module handlers plus all 21 record-carrying Core ops) is a `BufferTrace`. -/
theorem combinedBufTrace_refines_bufferTrace {percProgId poolKey : Pubkey}
    {a b : BufferState} (h : CombinedBufTrace percProgId poolKey a b) :
    BufferTrace a b := by
  induction h with
  | refl => exact .refl _
  | snoc _ hStep ih => exact bufferTrace_trans ih (combinedBufStep_refines_bufferTrace hStep)

/-! ### Part (c): bounty non-claimability without the fronting-cap premise -/

/-- Sides with every entry at the current mark have zero unrealised PnL. -/
private theorem sideUnreal_eq_zero_of_entryK {side : UInt8} {k : Nat} {ls : List Leg}
    (hk : ∀ l ∈ ls, l.side = side → l.entryK.toNat = k) : sideUnreal side k ls = 0 := by
  rw [sideUnreal, List.map_congr_left (g := fun _ => (0 : Int)) fun l hl => by
    simp [legUnreal, hk l (List.mem_filter.mp hl).1 (beq_iff_eq.mp (List.mem_filter.mp hl).2)]]
  induction ls.filter (·.side == side) with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Settled debt bound, reproved here so no cap premise is needed. -/
private theorem settledDebt_uncond {m : Market} {ls : List Leg} (h : MarketPnlSolvent m ls)
    (hl : ∀ l ∈ ls, l.side = SIDE_LONG → l.entryK = m.kLong)
    (hs : ∀ l ∈ ls, l.side = SIDE_SHORT → l.entryK = m.kShort) :
    (m.totalPosPnl.toNat : Int) + m.insFronted.toNat ≤ m.realizedPool.toNat := by
  apply Int.le_of_mul_le_mul_right _ (show (0 : Int) < D_PNL by decide)
  simpa only [unrealLong, unrealShort, Int.add_zero,
    sideUnreal_eq_zero_of_entryK (fun l h e => congrArg UInt64.toNat (hl l h e)),
    sideUnreal_eq_zero_of_entryK (fun l h e => congrArg UInt64.toNat (hs l h e))] using h.solvent

/-- Record-level bounty theorem without `hcap` (and without `hbps`): the
cash claim is bounded by the exact combined solvency sum `(I + F) * S0`, not
by `2 * I * S0`, because a signed cash `WithdrawInsurance` can reduce `I`
while `F` stays fixed. Here `hnav` is exactly the NAV-preservation premise.
The other two conclusions never needed the cap: they
follow from the `MktGlobalInv` mutex (`realizedPool = 0 ∨ insFronted = 0`)
and `MarketPnlSolvent` directly. -/
theorem typed_bounty_not_claimable_unconditional {m : Market} {legs : List Leg}
    {I0 SN S0 : Nat}
    (h : MarketPnlSolvent m legs) (hg : MktGlobalInv m)
    (hnav : I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0) :
    I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0 ∧
    (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
      ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤
        unrealLong m legs + unrealShort m legs) ∧
    ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
     (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
      m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) := by
  have hmutex := hg.2.2.2.1
  refine ⟨hnav, fun hf => ?_, fun hl hr => ?_⟩
  · have hz : m.realizedPool = 0 := hmutex.resolve_right fun e => by simp [e] at hf
    exact ⟨hz, by simpa [hz] using h.solvent⟩
  · have hm := settledDebt_uncond h hl hr
    have hz0eq : (0 : UInt64).toNat = 0 := by decide +kernel
    have hf0 : m.insFronted = 0 := by
      apply UInt64.toNat_inj.mp
      rcases hmutex with hz | hf0
      · rw [hz] at hm
        simp only [UInt64.toNat_zero] at hm
        omega
      · rw [hf0]
    refine ⟨hf0, ?_⟩
    rw [hf0] at hm
    simp only [UInt64.toNat_zero] at hm
    omega

/-- Chain-level bounty theorem without `hcap`: restates
`typed_chain_bounty_not_claimable_maxFront5000` with the exact `(I + F)`
bound in place of `2 * I`, and proves every premise from the trace
invariant `TypedMktPnlSolventInv` plus `MktGlobalInv`.
The separate `hnav` argument is exactly the NAV-preservation premise. -/
theorem typed_chain_bounty_not_claimable_unconditional
    {prog dex key : Pubkey} {db : Percolator.Verify.TypedChainComposition.AccountDb}
    {keys : List Pubkey} {a : ChainAcct}
    {I0 SN S0 : Nat} (h : TypedMktPnlSolventInv prog dex db key keys)
    (ha : db.accts key = some a) (live : IsMktAcct prog a) (sameDex : (mktOf a).dex = dex)
    (active : (mktOf a).status = STATUS_ACTIVE) :
    let m := mktOf a
    let legs := marketLegs prog dex key db keys
    MktGlobalInv m →
    I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0 →
    I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0 ∧
      (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
        ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤
          unrealLong m legs + unrealShort m legs) ∧
      ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
       (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
        m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) :=
  typed_bounty_not_claimable_unconditional (h.2.2 a ha live sameDex active)

/-- Before resolution, a positive-share insurance trace preserves combined NAV.
Resolution is excluded by the final status, rather than by a fronting cap. -/
theorem insPoolTrace_nav_nondecreasing {cap I F S : Nat} {last : Nat × Nat × Nat × Bool}
    (positive : 0 < S) (trace : InsPoolTrace cap (I, F, S, false) last) :
    0 < last.2.2.1 ∧
      (last.2.2.2 = false → (I + F) * last.2.2.1 ≤ (last.1 + last.2.1) * S) := by
  induction trace with
  | refl => exact ⟨positive, fun _ => Nat.le_refl _⟩
  | @snoc pre post _ step ih =>
    rcases pre with ⟨i, f, sh, resolved⟩
    obtain ⟨hS, hNav⟩ := ih
    dsimp only at hS hNav ⊢
    cases step with
    | deposit _ _ _ amt _ hn =>
      have hN := (deposit_at_combined_nav_preserves_both i f sh amt hn hS).1
      exact ⟨Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _),
        fun hR => SharePool.nav_monotone_trans (hNav hR)
        (Nat.add_right_comm i f amt ▸ hN) hS⟩
    | donate _ _ _ amt =>
      exact ⟨hS, fun hR => Nat.le_trans (hNav hR) (Nat.mul_le_mul_right S (show i + f ≤ i + amt + f by omega))⟩
    | withdraw _ _ _ burn payout _ hb hp =>
      have hN := (withdraw_capped_preserves_both i f sh burn payout hS (Nat.le_of_lt hb) hp).2.2
      exact ⟨Nat.sub_pos_of_lt hb, fun hR => SharePool.nav_monotone_trans (hNav hR) hN hS⟩
    | fronting _ _ _ mv hle =>
      have eq : i - mv + (f + mv) = i + f := by omega
      exact ⟨hS, fun _ => eq ▸ hNav rfl⟩
    | repay _ _ _ rep _ hle =>
      have eq : i + rep + (f - rep) = i + f := by omega
      exact ⟨hS, fun hR => eq ▸ hNav hR⟩
    | resolveSweep => exact ⟨hS, fun hR => Bool.noConfusion hR⟩

/-- Full trace-to-bounty statement: the compiled insurance trace supplies the exact
NAV-preservation premise `hnav`, with no fronting-cap premise and no manual NAV bound. -/
theorem typed_chain_bounty_not_claimable_from_insTrace
    {prog dex key pool : Pubkey} {db : Percolator.Verify.TypedChainComposition.AccountDb}
    {keys : List Pubkey} {a : ChainAcct} {cap I0 SN S0 : Nat}
    (h : TypedMktPnlSolventInv prog dex db key keys)
    (ha : db.accts key = some a) (live : IsMktAcct prog a) (sameDex : (mktOf a).dex = dex)
    (active : (mktOf a).status = STATUS_ACTIVE) (global : MktGlobalInv (mktOf a))
    (positive : 0 < S0)
    (trace : CombinedInsTrace prog pool cap (I0, 0, S0, false)
      ((mktOf a).insurance.toNat, (mktOf a).insFronted.toNat, SN, false)) :
    let m := mktOf a
    let legs := marketLegs prog dex key db keys
    I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0 ∧
      (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
        ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤
          unrealLong m legs + unrealShort m legs) ∧
      ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
       (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
        m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) := by
  have nav := (insPoolTrace_nav_nondecreasing positive
    (combinedInsTrace_refines_insPoolTrace trace nofun)).2 rfl
  apply typed_chain_bounty_not_claimable_unconditional h ha live sameDex active global
  simpa only [Nat.add_zero] using nav

/-! ### Concrete kernel-checked witnesses -/

/-- Byte function for the concrete witness market accounts below. -/
private def witBufByte (buf ins front : UInt64) (bps : UInt16) (st : UInt8) (i : Nat) :
    UInt8 :=
  if i = 0 then 0x4D
  else if i = 1 then 0x4B
  else if i = 2 then 0x54
  else if i = 3 then 0x50
  else if i = 4 then st
  else if i = 6 then bps.toUInt8
  else if i = 7 then (bps >>> 8).toUInt8
  else if i = 368 then 1
  else if 184 ≤ i ∧ i < 192 then (ins >>> UInt64.ofNat (8 * (i - 184))).toUInt8
  else if 360 ≤ i ∧ i < 368 then (front >>> UInt64.ofNat (8 * (i - 360))).toUInt8
  else if 400 ≤ i ∧ i < 408 then (buf >>> UInt64.ofNat (8 * (i - 400))).toUInt8
  else 0

private def witBufAcct (owner : Pubkey) (buf ins front : UInt64) (bps : UInt16)
    (st : UInt8) : ChainAcct :=
  ⟨Pubkey.zero, owner, 0,
    ByteArray.mk (Array.ofFn fun j : Fin 464 => witBufByte buf ins front bps st j.val),
    false⟩

private theorem witBuf_read_any (owner : Pubkey) (buf ins front : UInt64) (bps : UInt16)
    (st : UInt8) (i : Nat) :
    byteArrayRead (witBufAcct owner buf ins front bps st).data i =
      witBufByte buf ins front bps st i := by
  by_cases hi : i < 464
  · unfold witBufAcct byteArrayRead
    have hsz : (ByteArray.mk (Array.ofFn fun j : Fin 464 =>
        witBufByte buf ins front bps st j.val)).size = 464 := by
      simp [ByteArray.size]
    simp only [hsz, hi, ↓reduceDIte]
    exact Array.getElem_ofFn (h := by simp [hi])
  · have e0 : i ≠ 0 := by omega
    have e1 : i ≠ 1 := by omega
    have e2 : i ≠ 2 := by omega
    have e3 : i ≠ 3 := by omega
    have e4 : i ≠ 4 := by omega
    have e6 : i ≠ 6 := by omega
    have e7 : i ≠ 7 := by omega
    have e368 : i ≠ 368 := by omega
    have e184 : ¬ (184 ≤ i ∧ i < 192) := by omega
    have e360 : ¬ (360 ≤ i ∧ i < 368) := by omega
    have e400 : ¬ (400 ≤ i ∧ i < 408) := by omega
    have h0 : witBufByte buf ins front bps st i = 0 := by
      simp [witBufByte, e0, e1, e2, e3, e4, e6, e7, e368, e184, e360, e400]
    have hsz : (witBufAcct owner buf ins front bps st).data.size = 464 := by
      simp [witBufAcct, ByteArray.size]
    unfold byteArrayRead
    simp only [hsz, show ¬ i < 464 from hi, ↓reduceDIte, h0]

private theorem witBufAcct_live (owner : Pubkey) (buf ins front : UInt64) (bps : UInt16)
    (st : UInt8) : isLiveMktAcct owner (witBufAcct owner buf ins front bps st) := by
  refine ⟨rfl, by simp [witBufAcct, ByteArray.size, MktOff.size, Market.size], ?_⟩
  simp only [acctMagic, byteArrayReadU32, witBuf_read_any, witBufByte, Nat.reduceAdd, ↓reduceIte]
  decide +kernel

/-- The reported seven-unit orphan-buffer retention is impossible under the
exact routing. This wind-down has zero claims and an insurance authority. -/
theorem orphan_seven_buffer_cannot_remain {m2 : ChainAcct}
    (route : BufResolvedRouting
      (witBufAcct Pubkey.zero 7 0 0 5000 STATUS_WINDDOWN) m2) : acctMktBuffer m2 = 0 := by
  have wind : (mktOf (witBufAcct Pubkey.zero 7 0 0 5000 STATUS_WINDDOWN)).status =
      STATUS_WINDDOWN := by decide +kernel
  have output := congrArg Market.buffer route.2
  change acctMktBuffer m2 = _ at output
  apply output.trans
  simp only [bufPreSweep, wind, ↓reduceIte]
  decide +kernel

/-- Seven serialized accounts and op 24, with a successful token CPI handler. -/
private def witCoreSpec (n : Nat) : SerializedAccSpec :=
  { key := if n = 7 then ⟨SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3⟩
      else ⟨if n = 1 then 0 else UInt64.ofNat n, 0, 0, 0⟩
    owner := if n = 5 ∨ n = 6 then splTokenProgId else Pubkey.zero
    isSigner := if n = 3 then 1 else 0
    isWritable := if n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 6 then 1 else 0
    dataLen := if n = 1 then 136 else if n = 2 then 464 else 0 }

private def witCoreByte (n i : Nat) : UInt8 :=
  if n = 1 then
    if i < 4 then (MAGIC_DEX >>> UInt32.ofNat (8 * i)).toUInt8
    else if i = 8 then 5
    else if i = 40 then 6
    else 0
  else witBufByte 7000 1000 100 5000 STATUS_ACTIVE i

private def witCoreSlot (n i : Nat) : UInt8 :=
  if i < 88 then slotByte (witCoreSpec n) ByteArray.empty i
  else if i < 88 + (witCoreSpec n).dataLen.toNat then witCoreByte n (i - 88)
  else 0

private def witCoreState : SvmState :=
  { stackSp := STACK_MEM_HI
    cpiHandler := fun mem _ => (0, mem)
    mem := fun x =>
      let i := x.toNat - ACC_MEM_LO.toNat
      if x.toNat < ACC_MEM_LO.toNat then 0
      else if i < 8 then u64Byte 7 i
      else if i < 10480 then witCoreSlot 1 (i - 8)
      else if i < 21280 then witCoreSlot 2 (i - 10480)
      else if i < 31616 then witCoreSlot 3 (i - 21280)
      else if i < 41952 then witCoreSlot 4 (i - 31616)
      else if i < 52288 then witCoreSlot 5 (i - 41952)
      else if i < 62624 then witCoreSlot 6 (i - 52288)
      else if i < 72960 then witCoreSlot 7 (i - 62624)
      else if i < 72968 then u64Byte 9 (i - 72960)
      else if i = 72968 then 24
      else if i < 72977 then u64Byte 3000 (i - 72969)
      else 0 }

private def witCorePost : SvmState :=
  match Core.dispatch ACC_MEM_LO witCoreState with
  | .ok _ post => post
  | .err _ post => post

private theorem pure_step_eq {α : Type} {m : SolanaM α} {s : SvmState} {v : α} [BEq α] [LawfulBEq α]
    (hp : PureM m) (h : WitnessAuto.stepOkPred (m s) (fun r _ => r == v) = true) :
    m s = .ok v s := by
  obtain ⟨r, post, hr, hpred⟩ := WitnessAuto.of_stepOkPred h
  cases hp s r post hr
  rw [beq_iff_eq.mp hpred] at hr
  exact hr

private def witCoreAfterOk (post : SvmState) : Bool :=
  decide (Market.read post (AccountView.dataPtr (ACC_MEM_LO + 10480)) =
    mktOf (witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE))

private theorem witCore_exec_check :
    WitnessAuto.stepOkPred (Core.dispatch ACC_MEM_LO witCoreState) (fun _ post => witCoreAfterOk post) =
      true := by
  decide +kernel

/-- One kernel execution of `Core.dispatch` yields both the successful run and the post-state
market readback; separate `decide +kernel` goals re-ran the dispatch for each. -/
private theorem witCore_run_after :
    Core.dispatch ACC_MEM_LO witCoreState = .ok () witCorePost ∧
    Market.read witCorePost (AccountView.dataPtr (ACC_MEM_LO + 10480)) =
      mktOf (witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE) := by
  obtain ⟨u, post, hp, hpred⟩ := WitnessAuto.of_stepOkPred witCore_exec_check
  have e : witCorePost = post := by simp only [witCorePost, hp]
  cases u
  exact ⟨by rw [e]; exact hp, by rw [e]; exact of_decide_eq_true hpred⟩

private theorem witCore_run : Core.dispatch ACC_MEM_LO witCoreState = .ok () witCorePost :=
  witCore_run_after.1

private theorem witCore_before : Market.read witCoreState (AccountView.dataPtr (ACC_MEM_LO + 10480)) =
    mktOf (witBufAcct Pubkey.zero 7000 1000 100 5000 STATUS_ACTIVE) := by
  decide +kernel

private theorem witCore_after : Market.read witCorePost (AccountView.dataPtr (ACC_MEM_LO + 10480)) =
    mktOf (witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE) :=
  witCore_run_after.2

private theorem witCore_execution : CoreBufExecution .depositBuffer
    (witBufAcct Pubkey.zero 7000 1000 100 5000 STATUS_ACTIVE)
    (witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE) := by
  refine ⟨ACC_MEM_LO, witCoreState, witCorePost, 7, ACC_MEM_LO + 8, ACC_MEM_LO + 10480,
    ⟨ACC_MEM_LO + 72968, 9⟩, ACC_MEM_LO + 72977, 1, witCore_run, ?_, by decide +kernel, rfl,
    witCore_before, witCore_after, by decide +kernel, ?_⟩
  · obtain ⟨⟨n, first, ⟨ptr, len⟩, pid⟩, post, hr, hpred⟩ := WitnessAuto.of_stepOkPred (by decide +kernel :
      WitnessAuto.stepOkPred (parseIxOnly ACC_MEM_LO witCoreState) (fun v _ =>
        (v.1 == 7) && (v.2.1 == ACC_MEM_LO + 8) && (v.2.2.1.ptr == ACC_MEM_LO + 72968) &&
        (v.2.2.1.len == 9) && (v.2.2.2 == ACC_MEM_LO + 72977)) = true)
    cases PureM.parseIxOnly ACC_MEM_LO witCoreState _ post hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact hr
  · exact pure_step_eq (PureM.skipAccounts (ACC_MEM_LO + 8) 1) (by decide +kernel)

/-- Non-vacuity witness for the buffer refinement: a `DepositBuffer` of 3000
into a buffer holding 7000 with 500 shares, as a one-step combined trace,
refines to a `BufferTrace`, satisfies `MktBufStepLaw`, and preserves NAV. -/
theorem buffer_nav_refinement_witness :
    ∃ a b : BufferState,
      CombinedBufTrace Pubkey.zero Pubkey.zero a b ∧ BufferTrace a b ∧
      a.cash = 7000 ∧ b.cash = 10000 ∧ b.cumIn = 3000 ∧ b.totalShares = 500 ∧
      a.cash * b.totalShares ≤ b.cash * a.totalShares ∧
      isLiveMktAcct Pubkey.zero (witBufAcct Pubkey.zero 7000 1000 100 5000 STATUS_ACTIVE) ∧
      isLiveMktAcct Pubkey.zero (witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE) ∧
      MktBufStepLaw Pubkey.zero []
        (witBufAcct Pubkey.zero 7000 1000 100 5000 STATUS_ACTIVE)
        (witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE) := by
  let a1 := witBufAcct Pubkey.zero 7000 1000 100 5000 STATUS_ACTIVE
  let a2 := witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE
  have hFields : (acctMktBuffer a1).toNat = 7000 ∧ (acctMktBuffer a2).toNat = 10000 ∧
      acctMktStatus a1 = STATUS_ACTIVE ∧ acctMktStatus a2 = STATUS_ACTIVE ∧
      (acctMktInsurance a1).toNat = 1000 ∧ (acctMktInsurance a2).toNat = 1000 ∧
      (acctMktInsFronted a1).toNat = 100 ∧ (acctMktInsFronted a2).toNat = 100 := by decide +kernel
  obtain ⟨hB1, hB2, hS1, hS2, hI1, hI2, hF1, hF2⟩ := hFields
  have hRec : CoreBufLiveOpRecord .depositBuffer [] a1 a2 :=
    ⟨⟨3000, by omega⟩, hS2.trans hS1.symm, by omega, by omega⟩
  have hLaw : MktBufStepLaw Pubkey.zero [] a1 a2 :=
    mktBufStepLaw_of_bufInRecord (hS2.trans hS1.symm) (by omega) (by omega)
  have hstep : CombinedBufStep Pubkey.zero Pubkey.zero (BufferState.mk 7000 500 0 0 0)
      {cash := 7000 + 3000 - 0 - 0, totalShares := 500, cumIn := 0 + 3000,
        cumOut := 0 + 0, cumCharged := 0 + 0} :=
    .coreDeposit 3000 witCore_execution hRec (by rw [hB1, hB2]) hB1.symm
  exact ⟨BufferState.mk 7000 500 0 0 0, _, .snoc (.refl _) hstep,
    combinedBufTrace_refines_bufferTrace (.snoc (.refl _) hstep),
    rfl, by decide, rfl, rfl, by decide, witBufAcct_live .., witBufAcct_live .., hLaw⟩

/-- Four genuine serialized accounts for a kind-one queued withdrawal. -/
private def witModKey (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

private def witModByte (n i : Nat) : UInt8 :=
  if n = 1 then
    if i < 4 then (MAGIC_INS_POOL >>> UInt32.ofNat (8 * i)).toUInt8
    else if i = 5 ∨ i = 16 ∨ i = 152 then 1
    else if i = 24 then 8
    else if i = 88 then 4
    else 0
  else if n = 2 then
    if i < 4 then (MAGIC_INS_RECPT >>> UInt32.ofNat (8 * i)).toUInt8
    else if i = 8 ∨ i = 16 then 1
    else if i = 48 then 3
    else 0
  else witBufByte 7 0 0 5000 STATUS_ACTIVE i

private def witModSpec (n : Nat) : SerializedAccSpec :=
  { key := witModKey (UInt64.ofNat n)
    owner := witModKey (if n = 4 then 8 else if n = 3 then 0 else 9)
    isSigner := if n = 3 then 1 else 0
    isWritable := if n = 2 then 1 else 0
    dataLen := if n = 1 then 168 else if n = 2 then 136 else if n = 3 then 0 else 464 }

private def witModSlot (n i : Nat) : UInt8 :=
  if i < 88 then slotByte (witModSpec n) ByteArray.empty i
  else if i < 88 + (witModSpec n).dataLen.toNat then witModByte n (i - 88)
  else 0

private def witModState : SvmState :=
  { stackSp := STACK_MEM_HI
    mem := fun x =>
      let i := x.toNat - ACC_MEM_LO.toNat
      if x.toNat < ACC_MEM_LO.toNat then 0
      else if i < 8 then u64Byte 4 i
      else if i < 10512 then witModSlot 1 (i - 8)
      else if i < 20984 then witModSlot 2 (i - 10512)
      else if i < 31320 then witModSlot 3 (i - 20984)
      else if i < 42120 then witModSlot 4 (i - 31320)
      else if i < 42128 then u64Byte 9 (i - 42120)
      else if i = 42128 then 4
      else if i = 42129 then 1
      else if i < 42137 then 0
      else if i = 42137 then 9
      else 0 }

private def witModAcc (i : Nat) : AccountView :=
  ACC_MEM_LO + (if i = 0 then 8 else if i = 1 then 10512 else if i = 2 then 20984 else 31320)

private theorem witMod_parse : parseIxOnly ACC_MEM_LO witModState =
    .ok (4, witModAcc 0, ⟨ACC_MEM_LO + 42128, 9⟩, ACC_MEM_LO + 42137) witModState := by
  obtain ⟨⟨n, pool, ⟨ptr, len⟩, pid⟩, post, hr, hpred⟩ := WitnessAuto.of_stepOkPred (by decide +kernel :
    WitnessAuto.stepOkPred (parseIxOnly ACC_MEM_LO witModState) (fun v _ =>
      (v.1 == 4) && (v.2.1 == witModAcc 0) && (v.2.2.1.ptr == ACC_MEM_LO + 42128) &&
      (v.2.2.1.len == 9) && (v.2.2.2 == ACC_MEM_LO + 42137)) = true)
  cases PureM.parseIxOnly ACC_MEM_LO witModState _ post hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  rcases hpred with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  exact hr

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {value : α} (run : m s = .ok value t) : (m >>= f) s = f value t := by
  change (match m s with | .ok v post => f v post | .err code post => .err code post) = _
  rw [run]

private theorem witMod_kind : peekPoolKind ACC_MEM_LO witModState = .ok 1 witModState := by
  have len : witModState.readU64 (witModAcc 0 + ABI.accDataLenOffset) = 168 := by decide +kernel
  unfold peekPoolKind
  rw [bind_ok witMod_parse]
  dsimp only
  rw [bind_ok (show AccountView.dataLen (witModAcc 0) witModState =
    .ok (witModState.readU64 (witModAcc 0 + ABI.accDataLenOffset)) witModState from rfl)]
  simp only [len, show (4 : UInt64) ≥ 1 from by decide, show (168 : UInt64) > InsPoolOff.poolKind from by decide,
    decide_true, Bool.true_and, ↓reduceIte]
  exact congrArg (SvmStep.ok · witModState)
    (show witModState.readU8 ((witModAcc 0).dataPtr + InsPoolOff.poolKind) = 1 from by decide +kernel)

private def witModPost : SvmState :=
  match InsuranceModule.handleRequestWithdraw ACC_MEM_LO witModState with
  | .ok _ post => post
  | .err _ post => post

private theorem witMod_run :
    InsuranceModule.handleRequestWithdraw ACC_MEM_LO witModState = .ok () witModPost := by
  obtain ⟨post, hp⟩ := WitnessAuto.of_stepOk (by decide +kernel :
    WitnessAuto.stepOk (InsuranceModule.handleRequestWithdraw ACC_MEM_LO witModState) = true)
  simp only [witModPost, hp]

/-- A real compiled dispatch queues one buffer share against seven cash units.
Its unchanged cash/shares refine through a nonempty combined trace. All concrete
execution and memory checks are kernel-checked. -/
theorem compiled_kind1_dispatch_buffer_witness :
    ∃ post : SvmState,
      InsuranceModule.dispatch ACC_MEM_LO witModState = .ok () post ∧
      peekPoolKind ACC_MEM_LO witModState = .ok 1 witModState ∧
      (post.readU64 ((witModAcc 1).dataPtr + InsRecOff.pendingWithdrawShares)).toNat = 1 ∧
      CombinedBufTrace (witModKey 8) (witModKey 1) (BufferState.mk 7 1 0 0 0)
        (BufferState.mk 7 1 0 0 0) ∧
      BufferTrace (BufferState.mk 7 1 0 0 0) (BufferState.mk 7 1 0 0 0) := by
  have dispatch : InsuranceModule.dispatch ACC_MEM_LO witModState = .ok () witModPost := by
    unfold InsuranceModule.dispatch
    rw [bind_ok witMod_parse]
    dsimp only
    have op : witModState.readU8 (ACC_MEM_LO + 42128) = 4 := by decide +kernel
    simp only [SolanaM.require, show decide ((9 : UInt64) ≥ 1) = true from rfl, ↓reduceIte,
      loadU8, u64_add_0]
    rw [bind_ok (show SolanaM.pure () witModState = .ok () witModState from rfl),
      bind_ok (show rawLoadU8 (ACC_MEM_LO + 42128) witModState =
        .ok (witModState.readU8 (ACC_MEM_LO + 42128)) witModState from rfl)]
    simp only [op]
    exact witMod_run
  have step : CombinedBufStep (witModKey 8) (witModKey 1) (BufferState.mk 7 1 0 0 0)
      (BufferState.mk 7 1 0 0 0) :=
    .modRequestWithdraw (pool := witModAcc 0) (market := witModAcc 3) dispatch witMod_kind witMod_run witMod_parse
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact ⟨witModPost, dispatch, witMod_kind, by decide +kernel, .snoc (.refl _) step,
    combinedBufTrace_refines_bufferTrace (.snoc (.refl _) step)⟩

/-- Non-vacuity witness for the unconditional bounty theorem: insurance cash
100 with fronted 900 at a 5000 bps cap violates `hcap` (as after a cash
`WithdrawInsurance`), yet the exact `(I + F)` bound and both remaining
conclusions hold, all kernel-checked. -/
theorem bounty_unconditional_witness :
    ∃ (m : Market) (legs : List Leg),
      MarketPnlSolvent m legs ∧ MktGlobalInv m ∧
      ¬ m.insFronted.toNat * 10000 ≤
        (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat ∧
      (1000 * 1 ≤ (m.insurance.toNat + m.insFronted.toNat) * 1 ∧
        (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
          ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤
            unrealLong m legs + unrealShort m legs) ∧
        ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
         (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
          m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat)) := by
  let m : Market := { Market.readBytes ByteArray.empty with
    insurance := 100, insFronted := 900, maxFrontBps := 5000, realizedPool := 0,
    totalPosPnl := 0, rawBasisLong := 10000000000000, kLong := 0 }
  let legs : List Leg := [{ Leg.readBytes ByteArray.empty with
    active := 1, side := SIDE_LONG, rawBasis := 10000000000000, entryK := 1 }]
  have hSol : MarketPnlSolvent m legs :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hGlob : MktGlobalInv m :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, Or.inl rfl,
      by decide +kernel, by decide +kernel⟩
  have hCap : ¬ m.insFronted.toNat * 10000 ≤
      (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat := by
    decide +kernel
  refine ⟨m, legs, hSol, hGlob, hCap, ?_⟩
  exact typed_bounty_not_claimable_unconditional hSol hGlob (by decide +kernel)

end Percolator.Verify.TypedBufferNavAndBounty

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufferNavAndBounty."
