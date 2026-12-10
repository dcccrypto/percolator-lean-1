/- Runtime metadata preserved before the liquidation fee CPI. -/
import Percolator.Verify.TypedTradeWire1
import LeanSVM.Verify.MonadPres

namespace Percolator.Verify.TypedLiqMeta

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps

theorem mp_addErr (b o d e : UInt64) : SvmMetaPres (addU64AtErr b o d e) := by
  intro s r s' h
  obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff _ _ _ _ _ _ _).mp h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mp_trail (cur key count : Ptr) : SvmMetaPres (findMktInTrailLoop cur key count) :=
  SvmMetaPres.of_pureM (fun _ _ _ h => (TypedTradeAndLiqSpecs.findMktInTrailLoop_readback h).1)

set_option hygiene false in
local macro "meta_rule" : tactic => `(tactic| with_reducible first
  | exact SvmMetaPres.of_pureM SvmPeel.PureOp.pureM
  | apply SvmMetaPres.bind | apply SvmMetaPres.ite | apply SvmMetaPres.cond | apply SvmMetaPres.dite
  | exact SvmMetaPres.st64 _ _ _ | exact SvmMetaPres.st8 _ _ _ | exact SvmMetaPres.st32 _ _ _
  | exact mp_addErr _ _ _ _ | exact SvmMetaPres.add64 _ _ _ | exact SvmMetaPres.sub64 _ _ _ _
  | exact SvmMetaPres.md _ _ _ | exact SvmMetaPres.mdc _ _ _ | exact SvmMetaPres.stackAlloc _
  | exact mp_eqc _ _ _ | exact mp_cmaf _ _ _ _ _ _ | exact mp_sEff _ _ _ | exact mp_lcc _ _ _
  | exact SvmMetaPres.of_pureM (TypedTradeWire3.findMktInArrLoop_pure ..)
  | exact mp_trail _ _ _
  | exact SvmMetaPres.sysGetClock _ | exact hrec | intro _)

theorem mp_eqc (a b c : UInt64) : SvmMetaPres (effQtyCeil a b c) := by
  unfold effQtyCeil
  ikunf
  repeat' meta_rule
theorem mp_sEff (m : UInt64) (s : UInt8) (r : UInt64) : SvmMetaPres (sideEffQty m s r) := by
  unfold sideEffQty
  ikunf
  repeat' meta_rule
theorem mp_cmaf (a b c d e f : UInt64) : SvmMetaPres (computeMarginWithAdlFloor a b c d e f) := by
  unfold computeMarginWithAdlFloor computeMarginReq
  ikunf
  repeat' meta_rule

theorem mp_clock : SvmMetaPres Core.Kernels.getClockSlot := by
  simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, UInt64.add_zero]
    using SvmMetaPres.getClockSlotWithErr Err.invalidAccountData

theorem mp_settle (d m p i c : UInt64) (ab : Bool) : SvmMetaPres (settleAndRefreshLeg d m p i c ab) := by
  unfold settleAndRefreshLeg mulDiv64Sat creditSatGain mulDiv64CeilSat settleFirewallLoss writeOffShortfall
    creditMarketFromLoser realizeWinnerPnl realizeFrontedPnl syncLegMargins activeEffQty marginNotional marginFromNotional
  ikunf
  repeat' meta_rule

theorem mp_lcc (a b c : UInt64) : SvmMetaPres (legCloseCap a b c) := by
  unfold legCloseCap
  ikunf
  repeat' meta_rule

theorem mp_cafl (p c cs : UInt64) (rl : Bool) :
    ∀ (n : Nat) (idx : UInt64), (MAX_LEGS - idx).toNat = n → SvmMetaPres (checkAllLegsFreshLoop p c cs idx rl) := by
  rintro - idx -
  induction idx using checkAllLegsFreshLoop.induct p with
  | case1 idx h =>
    rw [checkAllLegsFreshLoop, dite_eq_left h]
    exact SvmMetaPres.pure _
  | case2 idx _ hrec =>
    rw [checkAllLegsFreshLoop]
    unfold verifyLegMktFresh FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr FreshCtx.get_trailStart
      FreshCtx.get_trailCnt verifyLegFreshAgainstMkt requireKeyEq pubkeyEq mulDiv64CeilSat marginNotional
      marginFromNotional
    ikunf
    repeat' meta_rule

/-- Preservation of the runtime fields that matter for CPIs (`cpiHandler`, `callerProgramId`) between two states. -/
def MPq (s s' : SvmState) : Prop := s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId

theorem MPq.trans {s1 s2 s3 : SvmState} (h1 : MPq s1 s2) (h2 : MPq s2 s3) : MPq s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem MPq.of_pres {α : Type} {m : SolanaM α} (hp : SvmMetaPres m) {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : MPq s s' :=
  ⟨hp.cpiHandler h, hp.callerProgramId h⟩

end Percolator.Verify.TypedLiqMeta
