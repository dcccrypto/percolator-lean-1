/-
  Percolator.Verify.TypedTradeWire3
  Discharges 2 of the 7 `TradeOpsPres` obligations (Op 26 is discharged in `TypedRefreshLegsWire`) of
  `Percolator.Verify.TypedChainComposition.TradeOpsPres`, plus H2b per-opening-leg
  intermediate IM enforcement on the compiled `handleTradeWithMatcher`:
    1. `handleTrade_pres : HandlerPres w .trade` (Op 11)
    2. `handleTradeWithMatcher_pres : HandlerPres w .tradeWithMatcher` (Op 23)
    3. `handleTradeWithMatcher_h2b_im_enforced` (mode 0 & mode 4 intermediate IM)
-/
import LeanSVM.Verify
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedTradeAndLiqSpecs
namespace Percolator.Verify.TypedTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.HandlerAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open TypedKernelInvPfl (closeCap_frame portfolioReads)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
def MemBelowBoundOr (bound : Nat) (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  ∀ x : UInt64, ¬ (x.toNat < bound ∨ W x) → s'.mem x = s.mem x
abbrev MemBelowSpOr (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  MemBelowBoundOr s.stackSp.toNat s s' W
theorem MemBelowBoundOr.refl (bound : Nat) (s : SvmState) (W : Ptr → Prop) :
    MemBelowBoundOr bound s s W := fun _ _ => rfl
theorem MemBelowBoundOr.weaken {b1 b2 : Nat} {s s' : SvmState} {W1 W2 : Ptr → Prop}
    (hb : b1 ≤ b2) (hw : ∀ x, W1 x → W2 x) (h : MemBelowBoundOr b1 s s' W1) :
    MemBelowBoundOr b2 s s' W2 :=
  fun x hx => h x fun h12 => hx (h12.imp (fun h1 => Nat.lt_of_lt_of_le h1 hb) (hw x))
theorem MemBelowBoundOr.trans_same {bound : Nat} {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowBoundOr bound s1 s2 W) (h23 : MemBelowBoundOr bound s2 s3 W) :
    MemBelowBoundOr bound s1 s3 W := fun x hx => (h23 x hx).trans (h12 x hx)
theorem MemBelowSpOr.trans {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowSpOr s1 s2 W) (hSp : s2.stackSp.toNat ≤ s1.stackSp.toNat)
    (h23 : MemBelowSpOr s2 s3 W) : MemBelowSpOr s1 s3 W :=
  MemBelowBoundOr.trans_same h12 (h23.weaken hSp (fun _ h => h))
theorem MemBelowBoundOr.to_memStackOr {bound : Nat} {s s' : SvmState} {W : Ptr → Prop}
    (hHi : bound ≤ STACK_MEM_HI.toNat) (h : MemBelowBoundOr bound s s' W) :
    MemStackOr s s' W := SymExec.MemBelowBoundOr.to_memStackOr h hHi
theorem MemBelowSpOr.read_eq_of_disj {s s' : SvmState} {base sz : Ptr} {W : Ptr → Prop}
    (_hv : SpanValid base sz) (hLo : STACK_MEM_HI.toNat ≤ base.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDisj : ∀ x, inSpan base sz x → ¬ W x) (h : MemBelowSpOr s s' W) :
    AccMemUnchanged s s' base sz := by
  exact HandlerAuto.MemBelowBoundOr.read_eq_of_disj h (Nat.le_trans hHi hLo) hDisj
/-- Stack-only step with caller-stack preservation (`MemBelowSpOr`). -/
def StepOKB (s s' : SvmState) (k : Nat) : Prop :=
  StackStep s s' k ∧ MemBelowSpOr s s' (fun _ => False) ∧ s'.slot = s.slot
theorem StepOKB.refl (s : SvmState) (k : Nat) : StepOKB s s k :=
  ⟨StackStep.refl s k, MemBelowBoundOr.refl _ s _, rfl⟩
theorem StepOKB.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat}
    (h1 : StepOKB s1 s2 k1) (h2 : StepOKB s2 s3 k2) : StepOKB s1 s3 (k1 + k2) :=
  ⟨h1.1.trans h2.1, MemBelowSpOr.trans h1.2.1 h1.1.2 h2.2.1, h2.2.2.trans h1.2.2⟩
theorem StepOKB.mono {s s' : SvmState} {k1 k2 : Nat} (h : StepOKB s s' k1) (hle : k1 ≤ k2) :
    StepOKB s s' k2 :=
  ⟨KernelSpecs.stackStep_mono h.1 hle, h.2⟩
theorem StepOKB.weaken {s s' : SvmState} {k : Nat} {W : Ptr → Prop} (h : StepOKB s s' k) :
    MemBelowSpOr s s' W := h.2.1.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)
/-! ### Record-level preservation predicates matching `TypedChainGlobalInvAt` & `AuthFrozen` -/
def DexPres (D D' : Dex) : Prop :=
  D'.magic = D.magic ∧
  D'.quoteMint = D.quoteMint ∧
  D'.vaultPda = D.vaultPda ∧
  D'.vaultBalance = D.vaultBalance ∧
  (DexBucketsConserved D → DexBucketsConserved D')
theorem DexPres.refl (D : Dex) : DexPres D D := ⟨rfl, rfl, rfl, rfl, id⟩
theorem DexPres.trans {D1 D2 D3 : Dex} (h12 : DexPres D1 D2) (h23 : DexPres D2 D3) : DexPres D1 D3 :=
  let ⟨a1, a2, a3, a4, a5⟩ := h12
  let ⟨b1, b2, b3, b4, b5⟩ := h23
  ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5 ∘ a5⟩
def MktPres (M M' : Market) : Prop :=
  M'.magic = M.magic ∧
  M'.dex = M.dex ∧
  M'.status = M.status ∧
  M'.maxFrontBps = M.maxFrontBps ∧
  M'.resolvedNum = M.resolvedNum ∧
  M'.resolvedDen = M.resolvedDen ∧
  mktFrozenFields M' = mktFrozenFields M ∧
  (MktGlobalInv M → MktGlobalInv M')
theorem MktPres.refl (M : Market) : MktPres M M := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
theorem MktPres.trans {M1 M2 M3 : Market} (h12 : MktPres M1 M2) (h23 : MktPres M2 M3) : MktPres M1 M3 :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h12
  let ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h23
  ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8 ∘ a8⟩
/-- Sum of `lockedMm` over active leg slots (`active ≠ 0`), matching `TypedChainComposition.legSum`. -/
def activeLockedSum (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j =>
    let L := Leg.read s (legPtrAt p (UInt64.ofNat j))
    if L.active = 0 then 0 else L.lockedMm.toNat).sum
def PflExact (s : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s p).totalLockedMm.toNat = activeLockedSum s p
def PflPres (s s' : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s' p).magic = (PortfolioHeader.read s p).magic ∧
  (PortfolioHeader.read s' p).dex = (PortfolioHeader.read s p).dex ∧
  (PflExact s p → PflExact s' p)
theorem PflPres.refl (s : SvmState) (p : Ptr) : PflPres s s p := ⟨rfl, rfl, id⟩
theorem PflPres.trans {s1 s2 s3 : SvmState} {p : Ptr} (h12 : PflPres s1 s2 p) (h23 : PflPres s2 s3 p) :
    PflPres s1 s3 p :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, fun h => h23.2.2 (h12.2.2 h)⟩
/-- Intermediate per-portfolio initial margin & freshness check (H2b). -/
def PortImOk (s : SvmState) (p slot : Ptr) : Prop :=
  let H := PortfolioHeader.read s p
  H.totalIm.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat ∧
  ∀ j : UInt64, j.toNat < 8 →
    let L := Leg.read s (legPtrAt p j)
    L.active ≠ 0 → L.side ≠ SIDE_FLAT →
      L.lastRefreshSlot = slot ∧ L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm
private def lockedAt (s : SvmState) (p i : Ptr) : Nat :=
  let leg := Leg.read s (legPtrAt p i)
  if leg.active = 0 then 0 else leg.lockedMm.toNat

theorem activeLockedSum_ge (s : SvmState) (p : Ptr) {i : UInt64} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0) :
    (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ activeLockedSum s p := by
  have le := TypedArrayAuto.elem_le_natSum (fun j => lockedAt s p (UInt64.ofNat j)) hi
  simpa only [TypedArrayAuto.natSum_eq_list_sum, activeLockedSum, UInt64.ofNat_toNat, lockedAt, hAct, ↓reduceIte]
    using le
theorem activeLockedSum_upd {s s' : SvmState} {p : Ptr} {i : UInt64} (hi : i.toNat < 8)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLockedSum s' p +
      (if (Leg.read s (legPtrAt p i)).active = 0 then 0 else (Leg.read s (legPtrAt p i)).lockedMm.toNat) =
    activeLockedSum s p +
      (if (Leg.read s' (legPtrAt p i)).active = 0 then 0 else (Leg.read s' (legPtrAt p i)).lockedMm.toNat) := by
  have update := TypedArrayAuto.natSum_update
    (fun j => lockedAt s p (UInt64.ofNat j)) (fun j => lockedAt s' p (UInt64.ofNat j)) hi
    (fun j hj hne => by
      unfold lockedAt
      rw [hOth (UInt64.ofNat j) (Verify.ofNat_lt8 hj) (ofNat_ne hj hne)])
  simpa only [TypedArrayAuto.natSum_eq_list_sum, activeLockedSum, UInt64.ofNat_toNat, lockedAt] using update
theorem activeLockedSum_eq_of_unchanged {s s' : SvmState} {p : Ptr}
    (hAll : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLockedSum s' p = activeLockedSum s p := by
  unfold activeLockedSum
  congr 1
  exact List.map_congr_left fun j hj => by
    rw [hAll (UInt64.ofNat j) (Verify.ofNat_lt8 (List.mem_range.mp hj))]
open TypedArrayAuto

private theorem legLens : StructArrayLens legLayout Leg.read :=
  .ofStruct legLayout Leg.size (by decide) (by decide) Leg.read_congr

theorem legPtrAt_inSpan_pfl {d m p : Ptr} (pf : PFrame d m p) {j x : UInt64} (hj : j.toNat < 8)
    (hx : inSpan (legPtrAt p j) Leg.size x) : inSpan p PflOff.size x := by
  exact legLayout.elemSpan_sub_totalSpan pf.vp hj ((legLayout_ptr p j).symm ▸ hx)
/-- Pairwise-disjoint `Dex`, `Market`, and two `Portfolio` accounts. -/
structure QuadFrame (d m pL pS : Ptr) : Prop where
  pfL : PFrame d m pL
  pfS : PFrame d m pS
  disjLS : spansDisjoint pL PflOff.size pS PflOff.size
theorem QuadFrame.swap {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) : QuadFrame d m pS pL :=
  ⟨qf.pfS, qf.pfL, spansDisjoint_symm qf.disjLS⟩
def DexMktWall (d m : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x
def MktPflWall (m p : Ptr) (x : Ptr) : Prop :=
  inSpan m Market.size x ∨ inSpan p PflOff.size x
def TriWall (d m p : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x
/-- Whole 4-account memory footprint for `tradeCore` / `tradeNettedCore`. -/
def QuadWall (d m pL pS : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x ∨ inSpan pS PflOff.size x
private theorem QuadWall_symm {d m pL pS : Ptr} : ∀ {x}, QuadWall d m pL pS x → QuadWall d m pS pL x := by
  rintro x (h | h | h | h) <;> simp only [QuadWall, h, true_or, or_true]
private theorem QuadWall.inSpan_to_quadL {d m pL pS : Ptr} {x}
    (h : TriWall d m pL x) :
    QuadWall d m pL pS x := by
  rcases h with h | h | h <;> simp only [QuadWall, h, true_or, or_true]
private theorem PortImOk.of_reads {p slot : Ptr} {s t : SvmState}
    (header : PortfolioHeader.read t p = PortfolioHeader.read s p)
    (legs : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (h : PortImOk s p slot) : PortImOk t p slot :=
  ⟨header ▸ h.1, fun j hj => legs j hj ▸ h.2 j hj⟩
theorem PflPres.of_reads {p : Ptr} {s s' : SvmState}
    (hHdr : PortfolioHeader.read s' p = PortfolioHeader.read s p)
    (hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    PflPres s s' p :=
  ⟨congrArg PortfolioHeader.magic hHdr, congrArg PortfolioHeader.dex hHdr, fun h => by
    simpa only [PflExact, hHdr, activeLockedSum_eq_of_unchanged hLegs] using h⟩
theorem pfl_unchanged_of_memBelowSpOr {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowSpOr s s' (TriWall d m pL)) :
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pS ∧ (∀ slot, PortImOk s pS slot → PortImOk s' pS slot) := by
  have pf := qf.pfS
  have hUnch : AccMemUnchanged s s' pS PflOff.size := by
    refine hMem.read_eq_of_disj pf.vp pf.vp.1 hHi (fun x hx hW => ?_)
    rcases hW with h | h | h
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) h hx
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) h hx
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) h hx
  obtain ⟨hHdr, hLegs⟩ := portfolioReads pf.vp hUnch
  exact ⟨hHdr, hLegs, PflPres.of_reads hHdr hLegs, fun _ => PortImOk.of_reads hHdr hLegs⟩
private theorem PortImOk_of_stackOnly {d m p : Ptr} (pf : PFrame d m p)
    {s s' : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowSpOr s s' (fun _ => False)) {slot : Ptr}
    (h : PortImOk s p slot) : PortImOk s' p slot := by
  have hUnch : AccMemUnchanged s s' p PflOff.size :=
    hMem.read_eq_of_disj pf.vp pf.vp.1 hHi (fun _ _ hF => hF)
  obtain ⟨hHdr, hLegs⟩ := portfolioReads pf.vp hUnch
  exact PortImOk.of_reads hHdr hLegs h
/-! ### 2. Stack-Only Helpers (`StepOKB`) & Margin/Freshness Specs -/
/-- A footprint-free `StepFrame` is a `StepOKB`. -/
private theorem StepOKB.of_frame {s s' : SvmState} {k : Nat}
    (f : AccountFrameAuto.StepFrame (fun _ => False) k s s') : StepOKB s s' k :=
  ⟨f.stack, f.mem, f.slotEq⟩
/-- The `svm_symexec` rule shape (`SymFrame` + `StackStep` conjuncts) of a `StepFrame`. -/
private theorem rule_of {W : Ptr → Prop} {k : Nat} {s s' : SvmState} (f : AccountFrameAuto.StepFrame W k s s') :
    SymExec.SymFrame W s s' ∧ StackStep s s' k :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp f
theorem kernelClock_iff (r : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok r s' ↔ LeanSVM.getClockSlot s = .ok r s' := by
  unfold Percolator.Core.Kernels.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff, UInt64.add_zero]
theorem getClockSlot_stepB {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 41) (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    r = s.slot ∧ StepOKB s s' 40 := by
  have hr : LeanSVM.getClockSlot s = .ok r s' := (kernelClock_iff _ _ _).mp h
  have run : (LeanSVM.getClockSlot >>= pure) s = .ok r s' := by simpa using hr
  obtain ⟨u, _, frame, stack, rest⟩ := AgaveAuto.step_getClockSlot hSp.1 run
  obtain ⟨rfl, eq⟩ := (pure_ok_iff ..).mp rest
  subst u
  exact ⟨rfl, stack, frame.mem, frame.slotEq⟩
@[local svm_symexec_rule]
private theorem step_kernelClock {α : Type} {k : UInt64 → SolanaM α} {r : α} {s s' : SvmState}
    (room : StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have hMeta : SvmMetaPres Percolator.Core.Kernels.getClockSlot :=
    SvmMetaPres.bind (SvmMetaPres.stackAlloc _) fun _ =>
      SvmMetaPres.bind (SvmMetaPres.sysGetClock _) fun _ =>
        SvmMetaPres.seqRight (SvmMetaPres.require _ _) (SvmMetaPres.loadU64 _ _)
  exact ⟨mid, hMeta.cpiHandler clock, hMeta.callerProgramId clock, ⟨mem, stack.2, slotEq⟩, stack, rest⟩
private theorem mulDiv64Sat_rule {a b d q : UInt64} {s s' : SvmState}
    (h : mulDiv64Sat a b d s = .ok q s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [mulDiv64Sat]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem legCloseCapU64_stepB {mData pflData mid : Ptr} {targetSide : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : legCloseCapU64 mData pflData mid targetSide s = .ok r s') :
    StepOKB s s' 8 := by
  unfold legCloseCapU64 at h
  obtain ⟨_, _, hFind, hRest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, -⟩ := findLegLoop_spec _ _ _ _ _ _ hFind
  svm_symexec +split hRest
  all_goals first | exact .of_frame (.of_eq hpost _ _) | exact .of_frame (by svm_step_compose)
theorem checkOracleFresh_pure (mData curSlot : UInt64) : PureM (checkOracleFresh mData curSlot) := by
  unfold checkOracleFresh
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _
theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := TypedTradeAndLiqSpecs.findMktInArrLoop_pure _ _ _ _
theorem checkAllLegsFreshLoop_stepB {d m p : Ptr} (pf : PFrame d m p)
    (fc cur idx : UInt64) (rl : Bool) {s s' : SvmState}
    (hSp : StackRoom s ((8 - idx.toNat) * if rl then 40 else 24))
    (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') :
    StepOKB s s' ((8 - idx.toNat) * if rl then 40 else 24) ∧
    ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      let L := Leg.read s' (legPtrAt p j)
      L.active ≠ 0 → L.side ≠ SIDE_FLAT →
        L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm) :=
  let ⟨frame, visits⟩ := TypedTradeAndLiqSpecs.freshLoop_frame
    (TypedKernelInvPfl.portfolio_frame pf.vp) fc cur idx rl hSp h
  ⟨.of_frame frame, visits⟩
private theorem requirePortfolioIm_stepB {d m p : Ptr} (pf : PFrame d m p)
    (fc cur : UInt64) {s s' : SvmState} (hSp : StackRoom s 320)
    (h : requirePortfolioIm p fc cur s = .ok () s') :
    StepOKB s s' 320 ∧ PortImOk s' p cur := by
  have ⟨hFresh, hTot⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨hStep, hAll⟩ := checkAllLegsFreshLoop_stepB pf fc cur 0 true (by simpa using hSp) hFresh
  exact ⟨hStep, hTot, fun j hj hAct hSide =>
    ⟨(hAll j (Nat.zero_le _) hj hAct hSide).1, (hAll j (Nat.zero_le _) hj hAct hSide).2 rfl⟩⟩
/-! ### 3. Mutating Core Kernel Specs (`DexPres`, `MktPres`, `PflPres`, `MemBelowSpOr`) -/
/-- A capital-only header update with all legs fixed preserves `PflPres`. -/
private theorem PflPres.of_capital {p : Ptr} {s s' : SvmState} {c : UInt64}
    (hH : PortfolioHeader.read s' p = { PortfolioHeader.read s p with capital := c })
    (hL : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    PflPres s s' p :=
  ⟨by rw [hH], by rw [hH], fun hex => by
    unfold PflExact at hex ⊢
    rw [hH, activeLockedSum_eq_of_unchanged hL]
    exact hex⟩
private theorem rwp_rule {d m p : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (vp : SpanValid p PflOff.size) {posPnl ret : UInt64} {s s' : SvmState}
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size), (p, PflOff.size)]) s s' ∧
      StackStep s s' 8 := by
  svm_symexec +split h using [realizeWinnerPnl, realizeFrontedPnl]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
theorem findOrAllocLegSlot_pres {d m p : Ptr} (pf : PFrame d m p)
    (mktKey : Ptr) (mid : UInt64) {slotIdx : UInt64} {s s' : SvmState}
    (h : findOrAllocLegSlot p mktKey mid s = .ok slotIdx s') :
    slotIdx.toNat < 8 ∧ (Leg.read s' (legPtrAt p slotIdx)).active ≠ 0 ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PflPres s s' p ∧ MemBelowSpOr s s' (inSpan p PflOff.size) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have alloc := TypedKernelInvPfl.allocation_effect pf h
  refine ⟨alloc.bound, alloc.active, alloc.header, alloc.others, ⟨by rw [alloc.header], by rw [alloc.header], ?_⟩,
    fun x hx => alloc.memory x fun hw => hx (.inr hw), alloc.stack, alloc.slot⟩
  have update := activeLockedSum_upd alloc.bound alloc.others
  simp only [alloc.active, ↓reduceIte, alloc.locked] at update
  intro eqPre
  unfold PflExact at eqPre ⊢
  rw [alloc.header]
  split at update <;> simp_all only [UInt64.toNat_zero, Nat.add_zero, Nat.add_right_cancel_iff]

theorem freeLegIfEmpty_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) {s s' : SvmState}
    (h : freeLegIfEmpty p slotIdx s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PflPres s s' p ∧ MemBelowSpOr s s' (inSpan p PflOff.size) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have release := release_effect (pf.leg hi).vl h
  obtain ⟨other, header, dex, mkt⟩ := legSlotFrame pf hi (wholeLegWrites release.memory)
  refine ⟨dex, mkt, header, other, ⟨by rw [header], by rw [header], fun pre => ?_⟩,
    fun x hx => release.memory x fun hw => hx (.inr (legPtrAt_inSpan_pfl pf hi hw)), release.stack, release.slot⟩
  by_cases empty : releasable (Leg.read s (legPtrAt p slotIdx))
  · have sum := activeLockedSum_upd hi other
    simp only [release.clear empty, empty.1, empty.2.2.2.2, zeroLeg, ↓reduceIte, UInt64.toNat_zero, Nat.add_zero] at sum
    simpa only [PflExact, header, sum] using pre
  · rwa [release.keep empty]
private theorem wos_rule {d m sf r : UInt64} {s s' : SvmState} (h : writeOffShortfall d m sf false s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 0 := by
  unfold writeOffShortfall at h
  split at h
  · exact rule_of (.of_eq ((pure_ok_iff ..).mp h).2 _ _)
  · exact nomatch h
private theorem burn_rule {m pb : Ptr} (vm : SpanValid m Market.size) {s s' : SvmState}
    (h : burnStep m pb s = .ok () s') : SymExec.SymFrame (inSpan m Market.size) s s' ∧ StackStep s s' 0 := by
  svm_symexec +split h using [burnStep]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem free_rule {p fc fd : Ptr} (vp : SpanValid p PflOff.size) {s s' : SvmState}
    (h : freeStep p fc fd s = .ok () s') : SymExec.SymFrame (inSpan p PflOff.size) s s' ∧ StackStep s s' 0 := by
  svm_symexec +split h using [freeStep]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem lock_rule {d m p : Ptr} (pf : PFrame d m p) {i ll ld : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} (h : lockStep p (legPtrAt p i) ll ld s = .ok () s') :
    SymExec.SymFrame (inSpan p PflOff.size) s s' ∧ StackStep s s' 0 := by
  have vp := pf.vp
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  svm_symexec +split h using [lockStep]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem cap_rule {d m capDeb : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    {s s' : SvmState} (h : capStep d m capDeb s = .ok () s') :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) s s' ∧ StackStep s s' 0 := by
  svm_symexec +split h using [capStep, creditMarketFromLoser]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem firewall_frame {d m p : Ptr} (pf : PFrame d m p) {i pp loss : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} {r : UInt64 × UInt64} (h : settleFirewallLoss d m p (legPtrAt p i) pp loss false s = .ok r t) :
    SymExec.SymFrame (TriWall d m p) s t ∧ StackStep s t 0 := by
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp
  rw [sfl_eq_model] at h
  svm_symexec h using [sflModel, burn_rule, free_rule, lock_rule, wos_rule, cap_rule]
  unfold TriWall
  exact rule_of (by svm_step_compose)

private theorem portfolio_of_lockMove {d m p i : Ptr} {s t : SvmState} {D M H L}
    (pf : PFrame d m p) (hi : i.toNat < 8) (active : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (ctx : Ctx s t d m p (legPtrAt p i) D M H L)
    (move : LockMove (PortfolioHeader.read s p) H (Leg.read s (legPtrAt p i)) L) :
    PflPres s t p ∧ (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧
      ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  have ids := move.identity
  simp only [Prod.mk.injEq] at ids
  have other (j : Ptr) (hj : j.toNat < 8) (ne : j ≠ i) := Ctx.other_leg pf hi hj ne.symm ctx
  refine ⟨⟨ctx.rh ▸ ids.1, ctx.rh ▸ ids.2.1, fun (eq : (PortfolioHeader.read s p).totalLockedMm.toNat = _) => ?_⟩,
    (congrArg Leg.active ctx.rl).trans ids.2.2, other⟩
  have sum := activeLockedSum_upd hi other
  rw [ctx.rl, ids.2.2] at sum
  simp only [active, ↓reduceIte] at sum
  have := move.balance (eq ▸ activeLockedSum_ge s p hi active)
  unfold PflExact
  rw [ctx.rh]
  omega

theorem settleAndRefreshLeg_frame {d m p slotIdx curSlot : Ptr} {s s' : SvmState} {rr : UInt64}
    (pf : PFrame d m p) (hi : slotIdx.toNat < 8) (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p slotIdx curSlot false s = .ok rr s') :
    AccountFrameAuto.StepFrame (TriWall d m p) 56 s s' := by
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  unfold settleAndRefreshLeg at h
  svm_symexec +split h using [mulDiv64Sat_rule, ceilSat_frame, creditSatGain, firewall_frame,
    rwp_rule, syncLegMargins_frame]
  all_goals
    unfold TriWall
    svm_step_compose
    all_goals exact fun _ => id

theorem settleAndRefreshLeg_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (curSlot : UInt64) {s s' : SvmState} {rr : UInt64}
    (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p slotIdx curSlot false s = .ok rr s') :
    DexPres (Dex.read s d) (Dex.read s' d) ∧
    MktPres (Market.read s m) (Market.read s' m) ∧
    PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (TriWall d m p) ∧
    StackStep s s' 56 ∧ s'.slot = s.slot := by
  obtain ⟨loss, winner⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p slotIdx false
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, buckets, vault, _, _, move, market⟩, noLoss⟩ :=
    settleAndRefreshLeg_core pf hi curSlot false s s' rr rfl rfl rfl rfl hSp loss winner h
  have keys := market.keys
  simp only [settlementKeys, Prod.mk.injEq] at keys
  obtain ⟨magic, mint, pda, mmagic, dex, front, num, den, frozen⟩ := keys
  have ⟨pfl, active, other⟩ := portfolio_of_lockMove pf hi hAct ctx move
  have stable := market.status (Classical.byContradiction fun bad => Bool.false_ne_true (noLoss bad))
  refine ⟨ctx.rd ▸ ⟨magic, mint, pda, vault, fun eq => buckets.trans (eq.trans (congrArg UInt64.toNat vault).symm)⟩,
    ctx.rm ▸ ⟨mmagic, dex, stable, front, num, den, frozen, market.inv⟩, pfl, active, other, ?_⟩
  exact let fr := settleAndRefreshLeg_frame pf hi hSp h
    ⟨fr.mem, fr.stack, fr.slotEq⟩
private theorem rawLeg_pres {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0) (room : StackRoom s 40)
    (run : TypedKernelInvPfl.rawLegOp m p i raw cur side s = .ok () t) :
    Dex.read t d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read t m) ∧ PflPres s t p ∧
    (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s t (MktPflWall m p) ∧ StackStep s t 40 ∧ t.slot = s.slot := by
  obtain ⟨_, _, _, c, move⟩ := TypedKernelInvPfl.rawLeg_effect pf hi room run
  have frame := TypedKernelInvPfl.rawLeg_frame pf hi room run
  have ⟨pfl, active, other⟩ := portfolio_of_lockMove pf hi hAct c move
  exact ⟨c.rd, c.rm ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩, pfl, active, other, frame.mem, frame.stack, frame.slotEq⟩
theorem creditLegRaw_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (targetSide : UInt8) (rawAdd curSlot : UInt64)
    {s s' : SvmState} (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 40)
    (h : creditLegRaw m p slotIdx targetSide rawAdd curSlot s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read s' m) ∧ PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (MktPflWall m p) ∧
    StackStep s s' 40 ∧ s'.slot = s.slot :=
  rawLeg_pres (side := some targetSide) pf hi hAct hSp h
theorem debitLegRaw_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (rawSub curSlot : UInt64)
    {s s' : SvmState} (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 40)
    (h : debitLegRaw m p slotIdx rawSub curSlot s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read s' m) ∧ PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (MktPflWall m p) ∧
    StackStep s s' 40 ∧ s'.slot = s.slot :=
  rawLeg_pres (side := none) pf hi hAct hSp h
/-! ### 4. Composite Core Kernels (`bilateralReduceCore`, `tradeCore`, `tradeNettedCore`) & H2b Netted IM -/
private theorem MemBelowBoundOr.quad_unchanged {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {bound : Nat} {s s' : SvmState} (hHi : bound ≤ STACK_MEM_HI.toNat)
    (h : MemBelowBoundOr bound s s' (fun _ => False)) :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' pL = PortfolioHeader.read s pL ∧
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pL ∧ PflPres s s' pS := by
  have hm := MemBelowBoundOr.to_memStackOr hHi h
  have clean {base width : Ptr} (hv : SpanValid base width) : AccMemUnchanged s s' base width :=
    hm.accMemUnchanged hv (fun _ _ => id)
  have hD := Dex.read_eq_of_mem_agree qf.pfL.vd (clean qf.pfL.vd)
  have hM := Market.read_eq_of_mem_agree qf.pfL.vm (clean qf.pfL.vm)
  obtain ⟨hHL, hLL⟩ := portfolioReads qf.pfL.vp (clean qf.pfL.vp)
  obtain ⟨hHS, hLS⟩ := portfolioReads qf.pfS.vp (clean qf.pfS.vp)
  exact ⟨hD, hM, hHL, hHS, hLL, hLS, PflPres.of_reads hHL hLL, PflPres.of_reads hHS hLS⟩
/-- Every active leg of `p` stays active from `s` to `s'`. -/
private def LegsActKeep (p : Ptr) (s s' : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active ≠ 0 →
    (Leg.read s' (legPtrAt p j)).active ≠ 0
private theorem LegsActKeep.of_eq {p : Ptr} {s s' : SvmState}
    (h : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    LegsActKeep p s s' := fun j hj hA => by rwa [h j hj]
private theorem LegsActKeep.of_slot {p : Ptr} {s s' : SvmState} {i : UInt64}
    (hA : (Leg.read s' (legPtrAt p i)).active ≠ 0 ∨
      (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active)
    (hO : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    LegsActKeep p s s' := fun j hj hAct => by
  by_cases hji : j = i
  · subst hji
    exact hA.elim id fun hEq => hEq ▸ hAct
  · rwa [hO j hj hji]
/-- The accounts of a trade core run. The portfolios are indexed by `Bool` so that step rules can
name the portfolio they leave untouched. -/
private structure Quad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr
/-- The four accounts of `Q` are pairwise disjoint. -/
private abbrev Quad.QF (Q : Quad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
/-- The memory footprint of `Q`. -/
private abbrev Quad.W (Q : Quad) : Ptr → Prop := QuadWall Q.d Q.m (Q.p true) (Q.p false)
/-- Account-level effect of a run on a `Quad`, with a descending stack pointer. -/
private structure QR (Q : Quad) (s s' : SvmState) : Prop where
  dex : DexPres (Dex.read s Q.d) (Dex.read s' Q.d)
  mkt : MktPres (Market.read s Q.m) (Market.read s' Q.m)
  pl : PflPres s s' (Q.p true)
  ps : PflPres s s' (Q.p false)
  descends : s'.stackSp.toNat ≤ s.stackSp.toNat
/-- Every active leg of both portfolios stays active. -/
private def AK (Q : Quad) (s s' : SvmState) : Prop := ∀ b, LegsActKeep (Q.p b) s s'
section QuadRel
variable {Q : Quad} {s s' t : SvmState} {k : Nat} {b : Bool} {i cur : UInt64}
private theorem QuadFrame.pfb (qf : Q.QF) :
    ∀ b, PFrame Q.d Q.m (Q.p b)
  | true => qf.pfL
  | false => qf.pfS
private theorem QR.refl (Q : Quad) (s : SvmState) : QR Q s s :=
  ⟨DexPres.refl _, MktPres.refl _, PflPres.refl _ _, PflPres.refl _ _, Nat.le_refl _⟩
private theorem QR.trans (q1 : QR Q s t) (q2 : QR Q t s') : QR Q s s' :=
  ⟨q1.dex.trans q2.dex, q1.mkt.trans q2.mkt, q1.pl.trans q2.pl, q1.ps.trans q2.ps, Nat.le_trans q2.descends q1.descends⟩
private theorem AK.refl (Q : Quad) (s : SvmState) : AK Q s s := fun _ _ _ h => h
private theorem AK.trans (q1 : AK Q s t) (q2 : AK Q t s') : AK Q s s' :=
  fun b j hj h => q2 b j hj (q1 b j hj h)
/-- A stack-only step after a run from `s0` (itself reached from `e`) leaves the run's effect unchanged. -/
private theorem QR.glue (qf : Q.QF) {e s0 : SvmState} (hHi : e.stackSp.toNat ≤ STACK_MEM_HI.toNat) (qe : QR Q e s0)
    (q : QR Q s0 s) (hF : SymExec.SymFrame (fun _ => False) s s') : QR Q s0 s' :=
  have ⟨hD, hM, _, _, _, _, hPL, hPS⟩ :=
    MemBelowBoundOr.quad_unchanged qf (Nat.le_trans q.descends (Nat.le_trans qe.descends hHi)) hF.mem
  q.trans ⟨hD ▸ DexPres.refl _, hM ▸ MktPres.refl _, hPL, hPS, hF.spLe⟩
private theorem AK.glue (qf : Q.QF) {e s0 : SvmState} (hHi : e.stackSp.toNat ≤ STACK_MEM_HI.toNat) (qe : QR Q e s0)
    (q : QR Q s0 s) (a : AK Q s0 s) (hF : SymExec.SymFrame (fun _ => False) s s') : AK Q s0 s' := by
  have ⟨_, _, _, _, hLL, hLS, _, _⟩ :=
    MemBelowBoundOr.quad_unchanged qf (Nat.le_trans q.descends (Nat.le_trans qe.descends hHi)) hF.mem
  refine a.trans fun b j hj h => ?_
  cases b
  · rwa [hLS j hj]
  · rwa [hLL j hj]
private theorem AK.act {b : Bool} {i : UInt64} (h : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hi : i.toNat < 8)
    (a : AK Q s s') : (Leg.read s' (legPtrAt (Q.p b) i)).active ≠ 0 :=
  a b i hi h
/-- Lift a step confined to `d`, `m` and portfolio `b` to the quad. The other portfolio is untouched. -/
private theorem QR.lift (qf : Q.QF) (b : Bool)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hD : DexPres (Dex.read s Q.d) (Dex.read s' Q.d))
    (hM : MktPres (Market.read s Q.m) (Market.read s' Q.m)) (hP : PflPres s s' (Q.p b))
    (hMem : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p b))) (hSt : StackStep s s' k) (hSl : s'.slot = s.slot) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' k ∧ QR Q s s' ∧
      (LegsActKeep (Q.p b) s s' → AK Q s s') ∧
      ∀ slot, PortImOk s (Q.p !b) slot → PortImOk s' (Q.p !b) slot := by
  cases b
  · have ⟨_, hL, hPL, hIm⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hHi hMem
    exact ⟨⟨hMem.weaken (Nat.le_refl _) fun _ h => QuadWall_symm (QuadWall.inSpan_to_quadL h), hSt.2, hSl⟩,
      hSt, ⟨hD, hM, hPL, hP, hSt.2⟩, fun hA c => c.casesOn hA (.of_eq hL), hIm⟩
  · have ⟨_, hS, hPS, hIm⟩ := pfl_unchanged_of_memBelowSpOr qf hHi hMem
    exact ⟨⟨hMem.weaken (Nat.le_refl _) fun _ => QuadWall.inSpan_to_quadL, hSt.2, hSl⟩,
      hSt, ⟨hD, hM, hP, hPS, hSt.2⟩, fun hA c => c.casesOn (.of_eq hS) hA, hIm⟩
/-- Lift a step writing only portfolio `b`'s account. -/
private theorem QR.liftP (qf : Q.QF) (b : Bool)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hP : PflPres s s' (Q.p b))
    (hMem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size)) (stack : StackStep s s' 0)
    (hSl : s'.slot = s.slot) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧
      (LegsActKeep (Q.p b) s s' → AK Q s s') ∧
      ∀ slot, PortImOk s (Q.p !b) slot → PortImOk s' (Q.p !b) slot :=
  have pf := qf.pfb b
  have hD := Dex.read_eq_of_mem_agree pf.vd (hMem.read_eq_of_disj pf.vd pf.vd.1 hHi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm)
  have hM := Market.read_eq_of_mem_agree pf.vm (hMem.read_eq_of_disj pf.vm pf.vm.1 hHi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hx hm)
  QR.lift qf b hHi (hD ▸ DexPres.refl _) (hM ▸ MktPres.refl _) hP
    (hMem.weaken (Nat.le_refl _) fun _ h => Or.inr (Or.inr h)) stack hSl
/-! #### `svm_symexec` rules for the kernels called by `tradeCore` -/
private theorem StepOKB.qsym {k : Nat}
    (h : StepOKB s s' k) : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' k :=
  ⟨⟨h.2.1, h.1.2, h.2.2⟩, h.1⟩
private theorem postAdl_qrule {q oi raw r : UInt64} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : postAdlRawAddU64 q oi raw s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem marginReq_qrule {eff mark bps r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : computeMarginReq eff mark bps s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem sideCap_qrule {oi rM rL q r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : sideCapAndRedU64 oi rM rL q s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem requireIm_qrule {fc : Ptr} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : requirePortfolioIm (Q.p b) fc cur s = .ok () s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 320 ∧ PortImOk s' (Q.p b) cur :=
  have ⟨st, hIm⟩ := requirePortfolioIm_stepB (qf.pfb b) fc cur ⟨hlo, hHi⟩ h
  ⟨st.qsym.1, st.qsym.2, hIm⟩
private theorem findLeg_qrule {β : Type} {p mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, FirstRes (LegMatch s p mid) 0 v ∧ f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, hv⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, hv, e ▸ h2⟩
private theorem oracle_qrule {β : Type} {mk : UInt64} {f : Unit → SolanaM β} {r : β}
    (h : (checkOracleFresh mk cur >>= f) s = .ok r s') : f () s = .ok r s' :=
  have ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure _ _⟩) h
  h
/-- The optional oracle check before a join point is pure: skip it. -/
private theorem oracle_ite {β : Type} {c : Prop} [Decidable c] {mk : UInt64} {k : Unit → SolanaM β} {r : β}
    (h : (if c then checkOracleFresh mk cur >>= k else k ()) s = .ok r s') : k () s = .ok r s' := by
  split at h
  · exact oracle_qrule h
  · exact h
private theorem settle_qrule {rr : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hlo : 56 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : settleAndRefreshLeg Q.d Q.m (Q.p b) i cur false s = .ok rr s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 56 ∧ QR Q s s' ∧ AK Q s s' :=
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := settleAndRefreshLeg_pres (qf.pfb b) hi cur hAct ⟨hlo, hHi⟩ h
  have ⟨f, st, q, ak, _⟩ := QR.lift qf b hHi hD hM hP hMem hSt hSl
  ⟨f, st, q, ak (.of_slot (.inr hA) hO)⟩
private theorem credit_qrule {side : UInt8} {raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hlo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 40 ∧ QR Q s s' ∧ AK Q s s' :=
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := creditLegRaw_pres (qf.pfb b) hi side raw cur hAct ⟨hlo, hHi⟩ h
  have ⟨f, st, q, ak, _⟩ := QR.lift qf b hHi (hD ▸ DexPres.refl _) hM hP
    (hMem.weaken (Nat.le_refl _) fun _ => Or.inr) hSt hSl
  ⟨f, st, q, ak (.of_slot (.inr hA) hO)⟩
private theorem debit_qrule {raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hlo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 40 ∧ QR Q s s' ∧ AK Q s s' :=
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := debitLegRaw_pres (qf.pfb b) hi raw cur hAct ⟨hlo, hHi⟩ h
  have ⟨f, st, q, ak, _⟩ := QR.lift qf b hHi (hD ▸ DexPres.refl _) hM hP
    (hMem.weaken (Nat.le_refl _) fun _ => Or.inr) hSt hSl
  ⟨f, st, q, ak (.of_slot (.inr hA) hO)⟩
private theorem alloc_qrule {key : Ptr} {mid : UInt64} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧
      AK Q s s' ∧ i.toNat < 8 ∧ (Leg.read s' (legPtrAt (Q.p b) i)).active ≠ 0 :=
  have ⟨hi, hA, _, hO, hP, hMem, hSp, hSl⟩ := findOrAllocLegSlot_pres (qf.pfb b) key mid h
  have ⟨f, st, q, ak, _⟩ := QR.liftP qf b hHi hP hMem (PeelFrameAuto.StackStep.of_sp_eq 0 hSp) hSl
  ⟨f, st, q, ak (.of_slot (.inl hA) hO), hi, hA⟩
private theorem free_qrule (qf : Q.QF) (hi : i.toNat < 8)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : freeLegIfEmpty (Q.p b) i s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧
      ∀ slot, PortImOk s (Q.p !b) slot → PortImOk s' (Q.p !b) slot :=
  have ⟨_, _, _, _, hP, hMem, hSp, hSl⟩ := freeLegIfEmpty_pres (qf.pfb b) hi h
  have ⟨f, st, q, _, hIm⟩ := QR.liftP qf b hHi hP hMem (PeelFrameAuto.StackStep.of_sp_eq 0 hSp) hSl
  ⟨f, st, q, hIm⟩
end QuadRel
open Lean Elab Tactic in
/-- Close `QR Q s t` / `AK Q s t` by chaining the step facts and stack-only frames back from `t` to `s`. -/
local elab "quad_chain" : tactic => do
  for _ in [0:512] do
    if (← getUnsolvedGoals).isEmpty then return
    evalTactic (← `(tactic| first
      | exact QR.refl _ _
      | exact AK.refl _ _
      | refine QR.trans ?_ (by with_reducible assumption)
      | refine AK.trans ?_ (by with_reducible assumption)
      | refine QR.glue (by with_reducible assumption) (by with_reducible assumption) ?_ ?_
          (by with_reducible assumption)
      | refine AK.glue (by with_reducible assumption) (by with_reducible assumption) ?_ ?_ ?_
          (by with_reducible assumption)))
section QuadRules2
variable {Q : Quad} {s s' t x : SvmState} {b : Bool} {c : UInt64}
/-- Lift a step writing only `Dex` and `Market`. -/
private theorem QR.liftDM {k : Nat} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hD : DexPres (Dex.read s Q.d) (Dex.read s' Q.d)) (hM : MktPres (Market.read s Q.m) (Market.read s' Q.m))
    (writes : AccountFrameAuto.StepFrame (DexMktWall Q.d Q.m) k s s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' k ∧ QR Q s s' ∧ AK Q s s' :=
  have tri (c : Bool) : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p c)) :=
    MemBelowBoundOr.weaken (Nat.le_refl _) (fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) writes.mem
  have ⟨_, hL, hP, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hHi (tri false)
  have ⟨f, st, q, ak, _⟩ := QR.lift qf true hHi hD hM hP (tri true) writes.stack writes.slotEq
  ⟨f, st, q, ak (.of_eq hL)⟩
private theorem QR.capital (qf : Q.QF)
    (read : PortfolioHeader.read s' (Q.p b) = { PortfolioHeader.read s (Q.p b) with capital := c })
    (writes : StructMemWrites (Q.p b) [⟨PortfolioHeader.capitalOff, 8⟩] s s')
    (frame : AccountFrameAuto.StepFrame (SymExec.WSpan (Q.p b + PortfolioHeader.capitalOff) 8) 0 s s')
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' := by
  have pf := qf.pfb b
  have legRead (j : UInt64) (hj : j.toNat < 8) :=
    legLens.readElem_eq_of_hdr_structWrites pf.vp hj (by decide) writes
  simp only [legLayout_ptr] at legRead
  have fits := frame.to_region pf.vp (by decide)
  have ⟨f, st, q, ak, _⟩ := QR.liftP qf b hHi (PflPres.of_capital read legRead)
    (MemBelowBoundOr.weaken (Nat.le_refl _) (fun _ h => h.elim id False.elim) fits.mem)
    frame.stack frame.slotEq
  exact ⟨f, st, q, ak (.of_eq legRead)⟩
private theorem setCap_qrule (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' :=
  have hp := (qf.pfb b).vp.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat by decide)
  have ⟨read, writes⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ hp h
  QR.capital qf read writes (.of_storeU64 h) hHi
private theorem addCap_qrule {r : UInt64} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (PortfolioHeader.add_capital (Q.p b) c) s = .ok r s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' :=
  have hp := (qf.pfb b).vp.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat by decide)
  have ⟨read, _, _, _, writes⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ hp h
  QR.capital qf read writes (.of_addU64AtErr h) hHi
def InPremiumBand (cap p : UInt64) : Prop :=
  PREM_ZERO.toNat - cap.toNat ≤ p.toNat ∧ p.toNat ≤ PREM_ZERO.toNat + cap.toNat

private theorem blend_in_band {cap cur sample w : UInt64} (hc : InPremiumBand cap cur)
    (hs : InPremiumBand cap sample) (hw : w.toNat ≤ POS_SCALE.toNat) :
    InPremiumBand cap (blendPremium cur sample w) := by
  have step (d : UInt64) : (d * w / POS_SCALE).toNat ≤ d.toNat := by
    rw [UInt64.toNat_div, UInt64.toNat_mul]
    apply Nat.div_le_of_le_mul
    exact Nat.le_trans (Nat.mod_le ..) (by
      simpa only [Nat.mul_comm POS_SCALE.toNat] using Nat.mul_le_mul_left d.toNat hw)
  unfold InPremiumBand at *
  unfold blendPremium
  split
  · have h := UInt64.le_iff_toNat_le.mp ‹cur ≤ sample›
    have bound := step (sample - cur)
    rw [toNat_sub_eq h] at bound
    have := sample.toNat_lt
    rw [toNat_add_eq (by omega)]
    omega
  · have h : sample.toNat ≤ cur.toNat := by
      simp only [UInt64.le_iff_toNat_le] at *
      omega
    have bound := step (cur - sample)
    rw [toNat_sub_eq h] at bound
    rw [toNat_sub_eq (by omega)]
    omega

private theorem sample_in_band (up : Prop) [Decidable up] (raw cap : UInt64) (hc : cap.toNat ≤ 150000) :
    let mag := if raw < cap then raw else cap
    InPremiumBand cap (if up then PREM_ZERO + mag else PREM_ZERO - mag) := by
  have hm : (if raw < cap then raw else cap).toNat ≤ cap.toNat := by
    split
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
    · exact Nat.le_refl _
  have hz : PREM_ZERO.toNat = 2 ^ 62 := rfl
  unfold InPremiumBand
  dsimp only
  by_cases h : up
  · rw [ite_eq_left h, toNat_add_eq (by omega)]
    omega
  · rw [ite_eq_right h, toNat_sub_eq (by omega)]
    omega

private theorem fill_in_band (up : Bool) (move raw stored w : UInt64)
    (hm : move.toNat ≤ 1500) (hp : stored = 0 ∨ InPremiumBand (move * 100) stored) :
    InPremiumBand (move * 100) (fillPremium up stored (move * 100) raw w) := by
  unfold fillPremium
  apply blend_in_band
  · split
    · unfold InPremiumBand
      omega
    · exact hp.resolve_left (by simpa only [beq_iff_eq] using ‹¬ (stored == 0) = true›)
  · apply sample_in_band
    simp only [UInt64.toNat_mul, UInt64.reduceToNat]
    exact Nat.le_trans (Nat.mod_le ..) (by omega)
  · split
    · have h := UInt64.lt_iff_toNat_lt.mp ‹w < MAX_PREM_WEIGHT_E6›
      change w.toNat < 250000 at h
      change w.toNat ≤ 1000000
      omega
    · decide

private theorem premium_write_cases {m qty px mark oi : UInt64} {s t : SvmState}
    (run : updatePremiumEwma m qty px mark oi s = .ok () t) :
    let pre := Market.read s m
    let cap := pre.maxMoveBps * 100
    t = s ∨ ∃ v, Market.set_premiumEwma m v s = .ok () t ∧ (pre.maxMoveBps.toNat ≤ 1500 →
      (pre.premiumEwma = 0 ∨ InPremiumBand cap pre.premiumEwma) → InPremiumBand cap v) := by
  unfold updatePremiumEwma at run
  split at run
  · exact Or.inl ((pure_ok_iff ..).mp run).2
  replace run := SymExec.step_loadU64 (p := m) (o := Market.fundingCfgOff) run
  split at run
  · exact Or.inl ((pure_ok_iff ..).mp run).2
  replace run := SymExec.step_loadU64 (p := m) (o := Market.maxMoveBpsOff) run
  replace run := SymExec.step_loadU64 (p := m) (o := Market.premiumEwmaOff) run
  let pre := Market.read s m
  let diff := if px ≥ mark then px - mark else mark - px
  let raw := diff * POS_SCALE / mark
  let cap := pre.maxMoveBps * 100
  let w := qty * POS_SCALE / oi
  exact Or.inr ⟨fillPremium (px ≥ mark) pre.premiumEwma cap raw w, run,
    fill_in_band (px ≥ mark) pre.maxMoveBps raw pre.premiumEwma w⟩

/-- Every accounting field is framed. The only possible write preserves the market's birth band. -/
theorem updatePremiumEwma_frame_and_bound {m qty px mark oi : UInt64} {s t : SvmState}
    (hv : SpanValid m Market.size) (run : updatePremiumEwma m qty px mark oi s = .ok () t) :
    let pre := Market.read s m
    let post := Market.read t m
    let cap := pre.maxMoveBps * 100
    post = { pre with premiumEwma := post.premiumEwma } ∧
      StructMemWrites m [⟨Market.premiumEwmaOff, 8⟩] s t ∧
      (pre.maxMoveBps.toNat ≤ 1500 → InPremiumBand cap pre.premiumEwma → InPremiumBand cap post.premiumEwma) := by
  rcases premium_write_cases run with rfl | ⟨v, store, bounds⟩
  · exact ⟨rfl, StructMemWrites.refl _ _ _, fun _ => id⟩
  obtain ⟨read, writes⟩ := Market.read_after_set_premiumEwma _ _ _ _ hv store
  dsimp only
  rw [read]
  exact ⟨rfl, writes, fun hm hp => bounds hm (Or.inr hp)⟩

private theorem premium_qrule {qty px mark oi : UInt64} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : updatePremiumEwma Q.m qty px mark oi s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' := by
  rcases premium_write_cases run with rfl | ⟨v, store, _⟩
  · exact QR.liftDM qf hHi (DexPres.refl _) (MktPres.refl _) (.of_eq rfl _ _)
  have vm := qf.pfL.vm
  obtain ⟨read, writes⟩ := Market.read_after_set_premiumEwma _ _ _ _ vm store
  have dex := Dex.read_eq_of_structMemWrites qf.pfL.vd vm (fit1 (by decide)) qf.pfL.dm writes
  have frame := (AccountFrameAuto.StepFrame.of_storeU64 store).to_region vm (by decide)
  apply QR.liftDM qf hHi (dex ▸ DexPres.refl _)
  · rw [read]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · exact frame.weaken fun _ h => Or.inr (h.elim id False.elim)
private theorem fee_qrule (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditTradeFee Q.d Q.m c s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' := by
  have vd := qf.pfL.vd
  have vm := qf.pfL.vm
  have dm := qf.pfL.dm
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  svm_step_compose => writes
  have frame := writes.weaken (W₂ := DexMktWall Q.d Q.m) (by
    unfold DexMktWall
    svm_wall_sub)
  have drewards : (Dex.read s₂ Q.d).totalRewards = (Dex.read s Q.d).totalRewards := by svm_pres_close
  have enough : c.toNat ≤ (Dex.read s Q.d).totalCapital.toNat := by assumption
  have noWrap : (Dex.read s₂ Q.d).totalRewards.toNat + c.toNat < 2 ^ 64 := by assumption
  rw [drewards] at noWrap
  have hd : DexPres (Dex.read s Q.d) (Dex.read s' Q.d) := by
    have read : Dex.read s' Q.d = { Dex.read s Q.d with
        totalCapital := (Dex.read s Q.d).totalCapital - c, totalRewards := (Dex.read s₂ Q.d).totalRewards + c } := by
      svm_struct_update
    rw [read, drewards]
    refine ⟨rfl, rfl, rfl, rfl, fun inv => ?_⟩
    unfold DexBucketsConserved at inv ⊢
    dsimp only
    rw [u64_sub_toNat enough, u64_add_toNat noWrap]
    omega
  have hm : MktPres (Market.read s Q.m) (Market.read s' Q.m) := by
    rw [show Market.read s' Q.m = _ from by svm_struct_update]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  exact QR.liftDM qf hHi hd hm frame
private theorem mktWrite_qrule {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β}
    (qf : Q.QF) (hL : adlL ≤ ADL_ONE) (hS : adlS ≤ ADL_ONE)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, SymExec.SymFrame Q.W s t ∧ StackStep s t 0 ∧ QR Q s t ∧
      AK Q s t ∧ k t = .ok r s' := by
  have hv := qf.pfL.vm
  have hd := qf.pfL.dm
  have hvD := qf.pfL.vd
  svm_symexec h 6
  svm_step_compose => writes
  have frame := writes.weaken (W₂ := DexMktWall Q.d Q.m) (by
    unfold DexMktWall
    svm_wall_sub)
  have hDex : Dex.read s₆ Q.d = Dex.read s Q.d := by svm_struct_update
  have hMP : MktPres (Market.read s Q.m) (Market.read s₆ Q.m) := by
    rw [show Market.read s₆ Q.m = _ from by svm_struct_update]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun inv => ⟨hL, hS, inv.2.2⟩⟩
  have ⟨f, st, q, ak⟩ := QR.liftDM qf hHi (hDex ▸ DexPres.refl _) hMP frame
  exact ⟨s₆, f, st, q, ak, h⟩
open LeanSVM.Verify.AccountFrameAuto in
private theorem StepFrame.quad {W : Ptr → Prop} {k : Nat} (f : StepFrame W k s s') (q : QR Q s s')
    (a : AK Q s s') : SymExec.SymFrame W s s' ∧ StackStep s s' k ∧ QR Q s s' ∧ AK Q s s' :=
  ⟨f.toSymFrame, f.stack, q, a⟩
private theorem spread_qrule {qty px : UInt64} {clamp : Bool} (qf : Q.QF) (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 16 ∧ QR Q s s' ∧ AK Q s s' := by
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_qrule, addCap_qrule]
  all_goals
    try subst hpost
    exact StepFrame.quad (by svm_step_compose) (by quad_chain) (by quad_chain)
/-- An `IM` check stays valid across a stack-only step that follows a framed run from `s`. -/
private theorem PortImOk.glue {p slot : Ptr} (pf : PFrame Q.d Q.m p) (h : PortImOk t p slot)
    (hF : SymExec.SymFrame (fun _ => False) t s') (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (q : QR Q s t) : PortImOk s' p slot :=
  PortImOk_of_stackOnly pf (Nat.le_trans q.descends hHi) hF.mem h
private theorem AK.found {b : Bool} {mid r : UInt64} (hRes : FirstRes (LegMatch s (Q.p b) mid) 0 r) (hLt : r < MAX_LEGS)
    (a : AK Q s x) : (Leg.read x (legPtrAt (Q.p b) r)).active ≠ 0 :=
  a b r (UInt64.lt_iff_toNat_lt.mp hLt) (hRes.active hLt)
private theorem PortImOk.free {t : SvmState} {slot : Ptr}
    (hfree : ∀ slot, PortImOk t (Q.p false) slot → PortImOk s' (Q.p false) slot)
    (h : PortImOk t (Q.p false) slot) : PortImOk s' (Q.p false) slot :=
  hfree slot h
/-- Package an accumulated quad-wall frame, the chained effect and a postcondition. -/
private theorem QR.out {W : Ptr → Prop} {k K : Nat} {X : Prop} (f : SymExec.SymFrame W s s') (st : StackStep s s' k)
    (hW : ∀ x, W x → Q.W x) (hk : k ≤ K) (q : QR Q s s')
    (hx : X) : SymExec.SymFrame Q.W s s' ∧ StackStep s s' K ∧ QR Q s s' ∧ X :=
  ⟨⟨MemBelowBoundOr.weaken (Nat.le_refl _) hW f.mem, f.spLe, f.slotEq⟩, KernelSpecs.stackStep_mono st hk, q, hx⟩
private theorem bilat_qrule {slotL slotS qty redL redS cur : UInt64} {reqPos : Bool} (qf : Q.QF) (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) (hActL : (Leg.read s (legPtrAt (Q.p true) slotL)).active ≠ 0)
    (hActS : (Leg.read s (legPtrAt (Q.p false) slotS)).active ≠ 0) (hlo : 112 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p true) (Q.p false) slotL slotS qty redL redS cur reqPos s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 112 ∧ QR Q s s' ∧ AK Q s s' := by
  have room : StackRoom s 112 := ⟨hlo, hHi⟩
  obtain ⟨u, _, _, _, _, _, _, fr, long, short, rest⟩ := TypedKernelInvPfl.reduction_prefix (room.mono (by decide)) h
  have before := fr.toSymFrame
  have available := fr.stack.room_after (need := 80) room
  unfold TypedKernelInvPfl.reductionTail at rest
  svm_symexec rest using [mktWrite_qrule, debit_qrule]
  all_goals
    try subst hpost
    first
      | exact StepFrame.quad (by svm_step_compose) (by quad_chain) (by quad_chain)
      | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
end QuadRules2
/-- `tradeCore`'s quad frame and effect, with the IM postconditions of the opening modes. -/
private def TCSpec (Q : Quad) (args : Ptr) (s s' : SvmState) : Prop :=
  SymExec.SymFrame Q.W s s' ∧ StackStep s s' 1056 ∧ QR Q s s' ∧
    (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' (Q.p true) s.slot ∧ PortImOk s' (Q.p false) s.slot) ∧
    ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
      PortImOk s' (Q.p false) s.slot)
section QuadCore
variable {Q : Quad} {s s' : SvmState} {args : Ptr}
private theorem mode_ne {a b : UInt8} {P : Prop} (h : s.readU8 (args + TradeArgs.modeOff) = a)
    (hab : a ≠ b) : s.readU8 (args + TradeArgs.modeOff) = b → P :=
  fun hb => absurd (h.symm.trans hb) hab
private theorem tradeCore_m0 (qf : Q.QF) (hSp : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  have hHi := hSp.2
  unfold tradeCore at h
  svm_symexec +split h using [step_kernelClock, oracle_qrule, alloc_qrule, settle_qrule, spread_qrule, postAdl_qrule,
    deriveAdl_frame, closeCap_frame, marginReq_qrule, setCap_qrule, fee_qrule, premium_qrule, mktWrite_qrule,
    credit_qrule, requireIm_qrule]
  all_goals
    try subst hpost
    first
      | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
      | have q : QR Q s s' := by quad_chain
        refine QR.out hframe hstack (fun _ h => by simpa only [or_self, or_false, false_or] using h) (by omega) q
          ⟨fun _ => ⟨?_, by with_reducible assumption⟩, fun hm2 => hm2.elim (mode_ne hm (by decide))
            (mode_ne hm (by decide))⟩
        exact PortImOk.glue qf.pfL (by with_reducible assumption) (by with_reducible assumption) hHi
          (by quad_chain)
private theorem tradeCore_m1 (qf : Q.QF) (hSp : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  have hHi := hSp.2
  unfold tradeCore at h
  svm_symexec +split h using [step_kernelClock, findLeg_qrule, settle_qrule, sideCap_qrule, bilat_qrule, spread_qrule,
    requireIm_qrule, free_qrule]
  all_goals
    try subst hpost
    first
      | exact AK.found (by with_reducible assumption) hreq_2.1 (by quad_chain)
      | exact AK.found (by with_reducible assumption) hreq_2.2 (by quad_chain)
      | have q : QR Q s s' := by quad_chain
        exact QR.out hframe hstack (fun _ h => by simpa only [or_self, or_false, false_or] using h) (by omega) q
          ⟨mode_ne hm (by decide), fun hm2 => hm2.elim (mode_ne hm (by decide)) (mode_ne hm (by decide))⟩
private theorem tradeCore_m23 {c : UInt8} (qf : Q.QF) (hSp : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = c) (hc : c = 2 ∨ c = 3)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  have hHi := hSp.2
  unfold tradeCore at h
  rcases hc with rfl | rfl
  all_goals
    svm_symexec h using [step_kernelClock]
    replace h := oracle_ite h
    svm_symexec +split h using [findLeg_qrule, alloc_qrule, settle_qrule, sideCap_qrule, closeCap_frame, debit_qrule,
      spread_qrule, marginReq_qrule, setCap_qrule, fee_qrule, premium_qrule, credit_qrule, requireIm_qrule, free_qrule]
  all_goals
    try subst hpost
    first
      | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
      | exact AK.found (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
      | have q : QR Q s s' := by quad_chain
        refine QR.out hframe hstack (fun _ h => by simpa only [or_self, or_false, false_or] using h) (by omega) q
          ⟨mode_ne hm (by decide), fun _ => ?_⟩
        first
          | exact PortImOk.free (by with_reducible assumption) (by with_reducible assumption)
          | exact PortImOk.free (by with_reducible assumption) (PortImOk.glue qf.pfS
              (by with_reducible assumption) (by with_reducible assumption) hHi (by quad_chain))
end QuadCore
/-- A trade preserves the four accounts and the caller's live stack. -/
private structure TradeStep (d m l r : Ptr) (s t : SvmState) (k : Nat) : Prop where
  effect : QR ⟨d, m, fun b => cond b l r⟩ s t
  frame : AccountFrameAuto.StepFrame (QuadWall d m l r) k s t

section
variable {d m l r : Ptr} {s t u : SvmState} {k n : Nat}
private theorem TradeStep.trans (a : TradeStep d m l r s t k) (b : TradeStep d m l r t u n) :
    TradeStep d m l r s u (k + n) := ⟨a.effect.trans b.effect, a.frame.trans_same b.frame⟩
private theorem TradeStep.relax (a : TradeStep d m l r s t k) (h : k ≤ n) : TradeStep d m l r s t n :=
  { a with frame := a.frame.relax h }
private theorem TradeStep.swap (a : TradeStep d m l r s t k) : TradeStep d m r l s t k :=
  ⟨⟨a.effect.dex, a.effect.mkt, a.effect.ps, a.effect.pl, a.effect.descends⟩, a.frame.weaken fun _ => QuadWall_symm⟩
private theorem TradeStep.ofStack (qf : QuadFrame d m l r) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s t (fun _ => False)) (stack : StackStep s t k) (slot : t.slot = s.slot) :
    TradeStep d m l r s t k :=
  have ⟨hd, hm, _, _, _, _, hl, hr⟩ := MemBelowBoundOr.quad_unchanged qf hi mem
  ⟨⟨hd ▸ .refl _, hm ▸ .refl _, hl, hr, stack.2⟩, ⟨mem.weaken (Nat.le_refl _) fun _ => False.elim, stack, slot⟩⟩
end

private theorem tradeCore_spec {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hSp : StackRoom s 1056)
    (h : tradeCore d m pL pS args s = .ok () s') :
    TradeStep d m pL pS s s' 1056 ∧
    (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' pL s.slot ∧ PortImOk s' pS s.slot) ∧
    ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
      PortImOk s' pS s.slot) := by
  suffices hc : TCSpec ⟨d, m, fun b => cond b pL pS⟩ args s s' from
    have ⟨f, st, q, h0, h23⟩ := hc
    ⟨⟨q, .of_symexec f st⟩, h0, h23⟩
  by_cases h0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact tradeCore_m0 qf hSp h0 h
  by_cases h1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact tradeCore_m1 qf hSp h1 h
  by_cases h2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · exact tradeCore_m23 qf hSp h2 (.inl rfl) h
  by_cases h3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · exact tradeCore_m23 qf hSp h3 (.inr rfl) h
  unfold tradeCore at h
  svm_symexec h using [step_kernelClock]
  cases h
/-- H2b intermediate IM enforcement for `tradeNettedCore` (`mode = 4`):
    every net opening (`rem2 > 0`) enforces `PortImOk` on BOTH `pBuyer` and `pSeller` at `post`,
    and every pure handoff (`mode = 2` or `mode = 3` when `rem2 = 0`) enforces `PortImOk` on the
    transferee at `post`. Only a 100% pure bilateral close (`cBoth = qty`) performs no opening. -/
def NettedOpenImEnforced (m pBuyer pSeller args : Ptr) (pre post : SvmState) : Prop :=
  ∃ (closeB closeS : UInt64) (sB sS : SvmState),
    let mid := (Market.read pre m).marketId
    let qty := pre.readU64 (args + TradeArgs.qtyOff)
    legCloseCapU64 m pBuyer mid SIDE_SHORT pre = .ok closeB sB ∧
    legCloseCapU64 m pSeller mid SIDE_LONG sB = .ok closeS sS ∧
    let cBoth := if qty < (if closeB < closeS then closeB else closeS) then qty
                 else (if closeB < closeS then closeB else closeS)
    (cBoth = qty) ∨
    (cBoth < qty ∧ (PortImOk post pBuyer pre.slot ∨ PortImOk post pSeller pre.slot))
private theorem sub_pos_of_le_of_ne {a b : UInt64} (h : b ≤ a) (hne : b ≠ a) : b < a ∧ a - b > 0 := by
  constructor <;> u64_arith
/-- One `tradeNettedCore` sub-trade on the stack-resident args `sub` (just below `s0.stackSp`):
the mode and quantity stores followed by `tradeCore`, with `tradeCore`'s IM implications read back at mode `md`. -/
private theorem netted_sub {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {sub : Ptr} {md : UInt8}
    {q : UInt64} {s0 s sA sB s' : SvmState} {K : Nat} (q0 : TradeStep d m pL pS s0 s K)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (hR : StackRoom s0 (1056 + K))
    (ha : TradeArgs.set_mode sub md s = .ok () sA) (hb : TradeArgs.set_qty sub q sA = .ok () sB)
    (hc : tradeCore d m pL pS sub sB = .ok () s') :
    TradeStep d m pL pS s0 s' (K + 1056) ∧
      (md = 0 → PortImOk s' pL s0.slot ∧ PortImOk s' pS s0.slot) ∧
      (md = 2 ∨ md = 3 → PortImOk s' pS s0.slot) := by
  have hHi := hR.2
  have hS : sub.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  have e1 := (storeU8_ok_iff ..).mp ha
  have e2 := (storeU64_ok_iff ..).mp hb
  have hMd : sB.readU8 (sub + TradeArgs.modeOff) = md := by svm_frame_close
  have mem : MemBelowBoundOr s0.stackSp.toNat s sB (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have ⟨hd, hm, _, _, _, _, hl, hr⟩ := MemBelowBoundOr.quad_unchanged qf hHi mem
  have sameSp : sB.stackSp = s.stackSp := by simp only [e2, e1, writeU64_stackSp, writeU8_stackSp]
  have sameSlot : sB.slot = s.slot := by simp only [e2, e1, writeU64_slot, writeU8_slot]
  have qB : TradeStep d m pL pS s0 sB K :=
    ⟨q0.effect.trans ⟨hd ▸ .refl _, hm ▸ .refl _, hl, hr, Nat.le_of_eq (congrArg UInt64.toNat sameSp)⟩,
      ⟨fun x hx => (mem x (fun h => hx (h.imp_right False.elim))).trans (q0.frame.mem x hx),
        Specs.StackStep.of_sp q0.frame.stack sameSp, sameSlot.trans q0.frame.slotEq⟩⟩
  obtain ⟨qc, h0, h23⟩ := tradeCore_spec qf (qB.frame.room_of_le hR (by omega)) hc
  have hSl : sB.slot = s0.slot := qB.frame.slotEq
  exact ⟨(qB.trans qc).relax (by omega), fun hm => hSl ▸ h0 (hMd.trans hm),
    fun hm => hSl ▸ h23 (hm.imp hMd.trans hMd.trans)⟩
private theorem legCloseCapU64_qrule {mData pflData mid : Ptr} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCapU64 mData pflData mid side s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 :=
  (legCloseCapU64_stepB ⟨hlo, hHi⟩ h).qsym
private theorem tradeNettedCore_spec {d m pBuyer pSeller args : Ptr} (qf : QuadFrame d m pBuyer pSeller)
    {s s' : SvmState} (hSp : StackRoom s 3368) (h : tradeNettedCore d m pBuyer pSeller args s = .ok () s') :
    TradeStep d m pBuyer pSeller s s' 3368 ∧ NettedOpenImEnforced m pBuyer pSeller args s s' := by
  have hHi := hSp.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCloseCapU64_qrule]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have hM : MemBelowSpOr s s₆ (fun _ => False) := by
    change SymExec.MemBelowSpOr _ _ _
    svm_frame_close
  have q2 := TradeStep.ofStack qf hHi hM hstack hframe.slotEq
  -- Step 1 (`cBoth > 0`): optional `mode = 1` bilateral close
  obtain ⟨s3, q3, h⟩ : ∃ s3, TradeStep d m pBuyer pSeller s s3 1112 ∧
      (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have hM9 : MemBelowSpOr s s₉ (fun _ => False) := by
        change SymExec.MemBelowSpOr _ _ _
        svm_frame_close
      have q2f := TradeStep.ofStack qf hHi hM9 hstack hframe.slotEq
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have q := (tradeCore_spec qf.swap (q2f.frame.room_of_le hSp (by omega)) hPos).1
      exact ⟨s3, (q2f.trans q.swap).relax (by omega), h⟩
    · exact ⟨s₆, q2.relax (by omega), h⟩
  let qty := (TradeArgs.read s args).qty
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  let tailProg : UInt64 → SolanaM Unit := fun rem2 =>
    if rem2 > 0 then do
      TradeArgs.set_mode subArgs 0
      TradeArgs.set_qty subArgs rem2
      tradeCore d m pBuyer pSeller subArgs
    else pure ()
  -- Step 2 (`rem1 > 0`): optional `mode = 2` / `mode = 3` handoff
  obtain ⟨s4, rem2, q4, hTailRun, hCase4⟩ : ∃ s4 rem2,
      TradeStep d m pBuyer pSeller s s4 2184 ∧ tailProg rem2 s4 = .ok () s' ∧
      (qty - cBoth > 0 → rem2 > 0 ∨ PortImOk s4 pBuyer s.slot ∨ PortImOk s4 pSeller s.slot) := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨hr1, h⟩
    · obtain ⟨remS, s3a, hRS, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨remB, s3b, hRB, h⟩ := (bind_ok_iff ..).mp h
      have hR3 := q3.frame.room_of_le (need := 16) hSp (by omega)
      have hSa := legCloseCapU64_stepB (hR3.mono (by omega)) hRS
      have hSb := hSa.trans (legCloseCapU64_stepB (hSa.1.room_after hR3) hRB)
      have q3b := q3.trans (TradeStep.ofStack qf hR3.2 hSb.2.1 hSb.1 hSb.2.2)
      rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨_, s3c, hc, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, s3d, hd, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, s4, hTc, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨q4, -, hIm⟩ := netted_sub qf.swap q3b.swap hSub (hSp.mono (by omega)) hc hd hTc
        exact ⟨s4, _, q4.swap, h, fun _ => Or.inr (Or.inl (hIm (Or.inl rfl)))⟩
      rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨_, s3c, hc, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, s3d, hd, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, s4, hTc, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨q4, -, hIm⟩ := netted_sub qf q3b hSub (hSp.mono (by omega)) hc hd hTc
        exact ⟨s4, _, q4, h, fun _ => Or.inr (Or.inr (hIm (Or.inr rfl)))⟩
      · exact ⟨s3b, _, q3b.relax (by omega), h, Or.inl⟩
    · exact ⟨s3, _, q3.relax (by omega), h, fun hpos => absurd hpos hr1⟩
  -- Step 3 (`rem2 > 0`): residual `mode = 0` opening
  obtain ⟨qT, hTailIm, hNoTail⟩ : TradeStep d m pBuyer pSeller s s' 3240 ∧
      (rem2 > 0 → PortImOk s' pBuyer s.slot ∧ PortImOk s' pSeller s.slot) ∧ (¬ rem2 > 0 → s' = s4) := by
    rcases TypedTradeAndLiqSpecs.ifRun hTailRun with ⟨hpos, hT⟩ | ⟨hZ, hT⟩
    · obtain ⟨_, sA, ha, hT⟩ := (bind_ok_iff ..).mp hT
      obtain ⟨_, sB, hb, hT⟩ := (bind_ok_iff ..).mp hT
      obtain ⟨q5, hIm, -⟩ := netted_sub qf q4 hSub (hSp.mono (by omega)) ha hb hT
      exact ⟨q5, fun _ => hIm rfl, absurd hpos⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hT
      exact ⟨q4.relax (by omega), fun hpos => absurd hpos hZ, fun _ => rfl⟩
  refine ⟨qT.relax (by omega), closeB, closeS, s₁, s₂, hlegCloseCapU64, hlegCloseCapU64_1, ?_⟩
  change cBoth = qty ∨ _
  by_cases hcEq : cBoth = qty
  · exact Or.inl hcEq
  have hcLe : cBoth ≤ qty := by
    unfold cBoth
    split <;> first | exact UInt64.le_refl _ | exact UInt64.not_lt.mp ‹_›
  obtain ⟨hcLt, hr1Pos⟩ := sub_pos_of_le_of_ne hcLe hcEq
  refine Or.inr ⟨hcLt, ?_⟩
  by_cases hr2 : rem2 > 0
  · exact Or.inl (hTailIm hr2).1
  rw [hNoTail hr2]
  exact (hCase4 hr1Pos).resolve_left hr2
section TradeDispatch
variable {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8}

/-- Both handlers dispatch the same core. The frame is expressed in the caller's
portfolio order, while the IM evidence records the actual core order. -/
private theorem tradeDispatch_spec (takerLong : Bool) (qf : QuadFrame d m pL pS)
    (room : StackRoom s 3368)
    (run : (if mode == 4 then tradeNettedCore d m (cond takerLong pL pS) (cond takerLong pS pL) args
      else tradeCore d m (cond takerLong pL pS) (cond takerLong pS pL) args) s = .ok () s') :
    TradeStep d m pL pS s s' 3368 ∧
      let a := cond takerLong pL pS
      let b := cond takerLong pS pL
      (mode = 4 ∧ tradeNettedCore d m a b args s = .ok () s' ∧ NettedOpenImEnforced m a b args s s') ∨
      (mode ≠ 4 ∧ tradeCore d m a b args s = .ok () s' ∧
        (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' a s.slot ∧ PortImOk s' b s.slot)) := by
  have frame : QuadFrame d m (cond takerLong pL pS) (cond takerLong pS pL) := takerLong.casesOn qf.swap qf
  have orient : TradeStep d m (cond takerLong pL pS) (cond takerLong pS pL) s s' 3368 →
      TradeStep d m pL pS s s' 3368 := takerLong.casesOn TradeStep.swap id
  rcases TypedTradeAndLiqSpecs.ifRun run with ⟨h, run⟩ | ⟨h, run⟩
  · obtain ⟨q, him⟩ := tradeNettedCore_spec frame room run
    exact ⟨orient q, Or.inl ⟨beq_iff_eq.mp h, run, him⟩⟩
  · obtain ⟨q, him, _⟩ := tradeCore_spec frame (room.mono (by decide)) run
    exact ⟨orient (q.relax (by decide)), Or.inr ⟨fun e => h (beq_iff_eq.mpr e), run, him⟩⟩

end TradeDispatch
/-! ### Committing the trade and matcher effects -/

private theorem bind_nonDup {α : Type} {a e : Ptr} {f : Unit → SolanaM α} {v : α} {s t : SvmState} :
    (requireNonDup a e >>= f) s = .ok v t ↔ s.mem a = ABI.nonDupMarker ∧ f () s = .ok v t := by
  rw [bind_ok_iff]
  constructor
  · rintro ⟨⟨⟩, _, guard, tail⟩
    obtain ⟨nd, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp guard
    exact ⟨nd, tail⟩
  · exact fun ⟨nd, tail⟩ => ⟨(), s, (AccountView.requireNonDup_ok_iff ..).mpr ⟨nd, rfl⟩, tail⟩

private theorem tradePrefix_replay {c metas signers ix pid handler result post}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : TradePrefixAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid handler) = .ok result post) :
    TradePrefixAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix pid) =
      .ok result (serializeTx c metas signers ix pid) ∧ post = serializeTxWithCpi c metas signers ix pid handler := by
  have valid := bounds.valid_input pid
  have withHandler := validSerializedInput_of_mem_eq (s1 := serializeTx c metas signers ix pid)
    (s2 := serializeTxWithCpi c metas signers ix pid handler) rfl valid
  unfold TradePrefixAccs.unpack at run ⊢
  obtain ⟨⟨a, b, c, d, e, f, sl, id⟩, _, parse, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := withHandler.parse6_ok parse
  dsimp only at tail
  simp only [bind_nonDup] at tail
  simp only [bind_ok_iff, AccountView.resolveDup_ok_iff, pure_ok_iff, and_assoc, exists_eq_left] at tail
  obtain ⟨nd0, nd1, nd2, nd3, nd4, resolved, cases, rfl, rfl⟩ := tail
  refine ⟨(bind_ok_iff ..).mpr ⟨_, _, valid.parse6_valid len, ?_⟩, rfl⟩
  dsimp only
  simp only [bind_nonDup]
  simp only [bind_ok_iff, AccountView.resolveDup_ok_iff, pure_ok_iff, and_assoc, exists_eq_left]
  exact ⟨nd0, nd1, nd2, nd3, nd4, resolved, cases, rfl, trivial⟩

private theorem activeLockedSum_eq_legSum (s : SvmState) (p : Ptr) (a : ChainAcct)
    (hSlots : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    activeLockedSum s p = _root_.Percolator.Verify.TypedChainComposition.legSum Leg.lockedMm a := by
  unfold activeLockedSum _root_.Percolator.Verify.TypedChainComposition.legSum
  rw [show MAX_LEGS.toNat = 8 from rfl]
  exact congrArg List.sum (List.map_congr_left fun j hj =>
    congrArg (fun L : Leg => if L.active = 0 then 0 else L.lockedMm.toNat) (hSlots j (List.mem_range.mp hj)).symm)
private theorem pflExact_of_readBytes {s : SvmState} {p : Ptr} {a : ChainAcct}
    (hHdr : PortfolioHeader.readBytes a.data = PortfolioHeader.read s p)
    (hSlots : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    PflExact s p ↔ PflMmExact a := by
  unfold PflExact PflMmExact pflOf
  rw [← hHdr, activeLockedSum_eq_legSum s p a hSlots]
theorem slotAcct_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {k : Nat} {b : TxSlotBundle c metas signers ix progId k} {i : Fin k} {a : ChainAcct}
    (h : c.accts (b.key i) = some a) : b.acct i = a :=
  AgaveAuto.acctOrEmpty_eq_of_lookup h

private theorem commitStructRelation {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i : Fin n} {s : SvmState} (codec : TypedStructCodec α) (P : α → α → Prop) (hw : TxCommitFrame.WritableSlot b i)
    {old : ChainAcct} (lookup : c.accts (b.key i) = some old) (fit : codec.size.toNat ≤ old.data.size)
    (header : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (rel : P (codec.read b.sPre (b.dataPtr i.val)) (codec.read s (b.dataPtr i.val))) :
    ∃ a, (commitTx c metas signers s).accts (b.key i) = some a ∧ a.owner = old.owner ∧
      a.data.size = old.data.size ∧ P (codec.readBytes old.data) (codec.readBytes a.data) := by
  obtain rfl := (slotAcct_eq lookup).symm
  have after := (TxCommitFrame.readback_of_header hw header).1
  refine ⟨_, after.lookup, after.owner_eq, after.data_size_eq, ?_⟩
  rwa [← TxBuilderAuto.readStruct b hw.1 codec fit, after.readStruct codec fit]
private theorem portfolio_commitTx_pres {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {sPost : SvmState} {i : Fin k}
    (hw : TxCommitFrame.WritableSlot b i) {old : ChainAcct}
    (hOld : c.accts (b.key i) = some old) (hIs : IsPflAcct progId old)
    (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
    (hPres : PflPres b.sPre sPost (b.dataPtr i.val)) :
    ∃ a, (commitTx c metas signers sPost).accts (b.key i) = some a ∧
      IsPflAcct progId a ∧ (pflOf a).dex = (pflOf old).dex ∧
      (PflMmExact old → PflMmExact a) := by
  have he : b.acct i = old := slotAcct_eq hOld
  have hFit : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size :=
    Nat.le_of_eq (by rw [he, hIs.2.1, portfolioLayout_totalSize])
  obtain ⟨hPre, hLegs, _⟩ := portfolioLayout.readBytes_pre b hw.1 hFit
  rw [he] at hPre hLegs
  have hr := (TxCommitFrame.readback_of_header hw hHdr).1
  obtain ⟨hPost, hLegs'⟩ := hr.readArray portfolioLayout hFit
  change PortfolioHeader.readBytes _ = PortfolioHeader.read b.sPre (b.dataPtr i.val) at hPre
  change PortfolioHeader.readBytes _ = PortfolioHeader.read sPost (b.dataPtr i.val) at hPost
  refine ⟨_, hr.lookup, ⟨hr.owner_eq.trans (he ▸ hIs.1),
    hr.data_size_eq.trans (he ▸ hIs.2.1), ?_⟩, ?_, fun h => ?_⟩
  · exact (congrArg PortfolioHeader.magic hPost).trans (hPres.1.trans ((congrArg _ hPre).symm.trans hIs.2.2))
  · exact (congrArg PortfolioHeader.dex hPost).trans (hPres.2.1.trans (congrArg _ hPre).symm)
  · exact (pflExact_of_readBytes hPost hLegs').mp
      (hPres.2.2 ((pflExact_of_readBytes hPre hLegs).mpr h))
/-- Lift an account predicate by checking only the canonical dirty slots.
    The predicate must hold on newly materialized empty accounts and be independent of lamports. -/
theorem commitTx_preserves_pred_of_dirtySlots {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    (P : Pubkey → ChainAcct → Prop) (hLam : ∀ key a lam, P key a → P key { a with lamports := lam })
    (hEmpty : ∀ key lam, P key (emptyChainAcct key lam))
    (hOld : ∀ key a, c.accts key = some a → P key a)
    {sPost : SvmState} {dirty : List Nat}
    (hMem : MemStackOr b.sPre sPost (b.inDirtySlots dirty))
    (hDirty : ∀ i : Fin k, i.val ∈ dirty → b.nonDup i = true →
      ∀ a, (commitTx c metas signers sPost).accts (b.key i) = some a → P (b.key i) a) :
    ∀ key a, (commitTx c metas signers sPost).accts key = some a → P key a := by
  refine commitTx_preserves_universal_acct_pred P hLam hEmpty c metas signers ix progId
    defaultCpiHandler sPost (b.inDirtySlots dirty) b.hB hOld ?_ ?_
  · intro x hx hClean
    have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact hMem x (fun h => h.elim (fun hs => by omega) hClean)
  · rintro _ j hj rfl nd hw ⟨x, hx, i, hi, hnd, hix⟩
    have hx' := inSlotHeaderOrData_sub_inSlotFull
      (serializeTx_slot_info c metas signers ix progId b.hB hj nd).2.1 hx
    have he : j = i.val := Classical.byContradiction fun hne =>
      inSlotFull_disjoint_of_ne c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) hj (Ne.symm hne) (b.hNonDup i hnd) nd hx' hix
    subst j
    exact hDirty i hi hnd _ (commitTx_writable_at_slot c metas signers sPost hw hj rfl nd)
/-- Shared `commitTx` StepFacts lifter for BOTH Op 11 (`handleTrade`) and Op 23 (`handleTradeWithMatcher`). -/
theorem commitTx_tradeOps_stepFacts {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {k : Nat}
    (b : TxSlotBundle c metas signers ix w.progId k) {sPost : SvmState}
    {iDex iPfl1 iPfl2 : Fin k}
    (hNdD : b.nonDup iDex = true) (hNdP1 : b.nonDup iPfl1 = true) (hNdP2 : b.nonDup iPfl2 = true)
    (hWD : metaIsWritable metas (b.key iDex) = true)
    (hWP1 : metaIsWritable metas (b.key iPfl1) = true)
    (hWP2 : metaIsWritable metas (b.key iPfl2) = true)
    {dAcct p1Acct p2Acct : ChainAcct}
    (hOldD : c.accts (b.key iDex) = some dAcct) (hIsD : IsDexAcct w.progId dAcct)
    (hOldP1 : c.accts (b.key iPfl1) = some p1Acct) (hIsP1 : IsPflAcct w.progId p1Acct)
    (hOldP2 : c.accts (b.key iPfl2) = some p2Acct) (hIsP2 : IsPflAcct w.progId p2Acct)
    (hHdrD : AccMemUnchanged b.sPre sPost (b.slotPtr iDex.val) 88)
    (hHdrP1 : AccMemUnchanged b.sPre sPost (b.slotPtr iPfl1.val) 88)
    (hHdrP2 : AccMemUnchanged b.sPre sPost (b.slotPtr iPfl2.val) 88)
    (hDPres : DexPres (Dex.read b.sPre (b.dataPtr iDex.val)) (Dex.read sPost (b.dataPtr iDex.val)))
    (hP1Pres : PflPres b.sPre sPost (b.dataPtr iPfl1.val))
    (hP2Pres : PflPres b.sPre sPost (b.dataPtr iPfl2.val))
    {mktSlots : List (Fin k)}
    (hMktSpec : ∀ im ∈ mktSlots,
      b.nonDup im = true ∧ metaIsWritable metas (b.key im) = true ∧
      (∃ mAcct : ChainAcct, c.accts (b.key im) = some mAcct ∧ IsMktAcct w.progId mAcct ∧
        (mktOf mAcct).dex = b.key iDex) ∧
      AccMemUnchanged b.sPre sPost (b.slotPtr im.val) 88 ∧
      MktPres (Market.read b.sPre (b.dataPtr im.val)) (Market.read sPost (b.dataPtr im.val)))
    {dirty : List Nat}
    (hMem : MemStackOr b.sPre sPost (b.inDirtySlots dirty))
    (hDirtyCases : ∀ i : Fin k, b.nonDup i = true → i.val ∈ dirty →
      i = iDex ∨ i = iPfl1 ∨ i = iPfl2 ∨ i ∈ mktSlots ∨
      (b.key i ≠ w.vaultKey ∧
       (∃ oa : ChainAcct, c.accts (b.key i) = some oa ∧ oa.owner ≠ w.progId) ∧
       ∀ a', (commitTx c metas signers sPost).accts (b.key i) = some a' →
         a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET))
    (hInv : w.Inv c) :
    StepFacts w (.live .trade) c (commitTx c metas signers sPost) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  let Dirty (key : Pubkey) := ∃ i : Fin k, i.val ∈ dirty ∧ b.nonDup i = true ∧ b.key i = key
  have hClean {key : Pubkey} {old : ChainAcct} (hOld : c.accts key = some old)
      (hKey : ¬ Dirty key) : (commitTx c metas signers sPost).accts key = some old :=
    (b.commitTx_untouched_of_memStackOr rfl hMem (fun i nd eq mem => hKey ⟨i, mem, nd, eq⟩)
      (notNew_of_present hOld)).trans hOld
  obtain ⟨d', hd', hDOwn, hDSz, hDex⟩ := commitStructRelation (svm_codec Dex) DexPres ⟨hNdD, hWD⟩
    hOldD (Nat.le_of_eq hIsD.2.1.symm) hHdrD hDPres
  change DexPres (dexOf dAcct) (dexOf d') at hDex
  have hIsDex' : IsDexAcct w.progId d' :=
    ⟨hDOwn.trans hIsD.1, hDSz.trans hIsD.2.1, hDex.1.trans hIsD.2.2⟩
  have hClash {α : Type} (f : ChainAcct → α) {db : AccountDb} {key : Pubkey} {a a' : ChainAcct} {x y : α}
      (ha : db.accts key = some a') (hb : db.accts key = some a) (h1 : f a' = x) (h2 : f a = y)
      (hxy : x ≠ y) : False := hxy (h1.symm.trans (Option.some.inj (ha.symm.trans hb) ▸ h2))
  have hPortfolio {i : Fin k} {a : ChainAcct}
      (hw : TxCommitFrame.WritableSlot b i) (hOld : c.accts (b.key i) = some a)
      (hIs : IsPflAcct w.progId a)
      (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
      (hPres : PflPres b.sPre sPost (b.dataPtr i.val)) :
      DirtyOK w c (commitTx c metas signers sPost) (b.key i) := by
    obtain ⟨post, hPost, hIs', hLink, hMm⟩ := portfolio_commitTx_pres b hw hOld hIs hHdr hPres
    exact .of_lookups hOld hPost (fun hm => absurd (hm.2.1.symm.trans hIs'.2.1) (by decide))
      (fun _ hd => hMm (hPf _ _ hOld hIs (hLink.symm.trans hd)))
      (fun hm => absurd (hm.2.1.symm.trans hIs.2.1) (by decide))
      (fun hr => absurd (hr.2.2.symm.trans hIs.2.2) (by decide))
  refine stepFacts_core hInv Dirty (fun key a hk ha => ⟨a, hClean ha hk, rfl, rfl⟩) ?_ ?_ ?_
  · intro key hk hOld a hPost
    exact commitTx_preserves_pred_of_dirtySlots b
      (fun key a => c.accts key = none → ¬ Dirty key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ old missing _ => nomatch old.symm.trans missing) hMem
      (fun i hi nd _ _ _ h => False.elim (h ⟨i, hi, nd, rfl⟩)) key a hPost hOld hk
  · rintro key ⟨i, hi, nd, rfl⟩
    rcases hDirtyCases i nd hi with rfl | rfl | rfl | hm | ⟨_, ⟨old, hOld, hNe⟩, hRet⟩
    · exact DirtyOK.sized hOldD hd' (hIsD.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide)
        (fun hr => absurd (hr.2.2.symm.trans hIsD.2.2) (by decide))
    · exact hPortfolio ⟨hNdP1, hWP1⟩ hOldP1 hIsP1 hHdrP1 hP1Pres
    · exact hPortfolio ⟨hNdP2, hWP2⟩ hOldP2 hIsP2 hHdrP2 hP2Pres
    · obtain ⟨nd, hw, ⟨old, hOld, hIs, _⟩, hHdr, hPres⟩ := hMktSpec i hm
      obtain ⟨post, hPost, hOwner, hSize, hPres'⟩ := commitStructRelation (svm_codec Market) MktPres ⟨nd, hw⟩
        hOld (Nat.le_of_eq hIs.2.1.symm) hHdr hPres
      exact TypedVaultWire.dirtyOK_market hOld hPost hOwner hSize hIs
        ⟨hPres'.2.1, hPres'.2.2.2.2.2.2.1, hPres'.1, hPres'.2.2.2.2.2.2.2⟩ (hMk _ _ hOld hIs)
    · refine ⟨fun a ha hm _ => (hRet a ha).elim (fun _ => absurd hm.2.1 (by omega : a.data.size ≠ 464))
          fun hM => absurd (hM.symm.trans hm.2.2) (by decide),
        fun a ha hp _ => (hRet a ha).elim (fun _ => absurd hp.2.1 (by omega : a.data.size ≠ 976))
          fun hM => absurd (hM.symm.trans hp.2.2) (by decide),
        fun _ ha hm _ => hClash (·.owner) ha hOld hm.1 rfl (Ne.symm hNe) |>.elim,
        fun _ ha hr => hClash (·.owner) ha hOld hr.1 rfl (Ne.symm hNe) |>.elim⟩
  · intro d v hd hv hIsD0 hVk hBk hIsV hMint hOwn hDel hBack
    have hVault : ¬ Dirty w.vaultKey := by
      rintro ⟨i, hi, nd, hk⟩
      have hv' : c.accts (b.key i) = some v := hk ▸ hv
      rcases hDirtyCases i nd hi with rfl | rfl | rfl | hm | ⟨hNeV, _, _⟩
      · exact hClash (·.data.size) hOldD hv' hIsD.2.1 hIsV.2.1 (by decide)
      · exact hClash (·.data.size) hOldP1 hv' hIsP1.2.1 hIsV.2.1 (by decide)
      · exact hClash (·.data.size) hOldP2 hv' hIsP2.2.1 hIsV.2.1 (by decide)
      · obtain ⟨_, _, ⟨a, ha, hIs, _⟩, _, _⟩ := hMktSpec i hm
        exact hClash (·.data.size) ha hv' hIs.2.1 hIsV.2.1 (by decide)
      · exact hNeV hk
    have hv' := hClean hv hVault
    by_cases hk : b.key iDex = w.dexKey
    · have he := Option.some.inj (hOldD.symm.trans (hk.symm ▸ hd))
      subst d
      refine ⟨d', v, hk ▸ hd', hIsDex', hDex.2.2.1.trans hVk, hDex.2.2.2.2 hBk,
        hDex.2.1, hv', hIsV, hMint.trans hDex.2.1.symm, hOwn, hDel, ?_, ?_, fun _ => Nat.le_refl _⟩
      · rwa [hDex.2.2.2.1]
      · rw [hDex.2.2.2.1]
        exact Nat.le_refl _
    · have hd' : (commitTx c metas signers sPost).accts w.dexKey = some d := by
        apply hClean hd
        rintro ⟨i, hi, nd, he⟩
        have hd'' : c.accts (b.key i) = some d := he ▸ hd
        rcases hDirtyCases i nd hi with rfl | rfl | rfl | hm | ⟨_, ⟨a, ha, hNe⟩, _⟩
        · exact hk he
        · exact hClash (·.data.size) hOldP1 hd'' hIsP1.2.1 hIsD0.2.1 (by decide)
        · exact hClash (·.data.size) hOldP2 hd'' hIsP2.2.1 hIsD0.2.1 (by decide)
        · obtain ⟨_, _, ⟨a, ha, hIs, _⟩, _, _⟩ := hMktSpec i hm
          exact hClash (·.data.size) ha hd'' hIs.2.1 hIsD0.2.1 (by decide)
        · exact hClash (·.owner) ha hd'' rfl hIsD0.1 hNe
      exact ⟨d, v, hd', hIsD0, hVk, hBk, rfl, hv', hIsV, hMint, hOwn, hDel, hBack,
        Nat.le_refl _, fun _ => Nat.le_refl _⟩
private structure DataSlot {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    (i : Fin n) (size : UInt64) : Prop where
  canonical : b.nonDup i = true
  fits : size.toNat ≤ (b.acct i).data.size

private theorem DataSlot.valid {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i : Fin n} {sz : UInt64} (slot : DataSlot b i sz) : SpanValid (b.dataPtr i.val) sz :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span slot.canonical (Nat.le_add_right_of_le slot.fits)) slot.canonical

private theorem dataSlots_frame {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : DataSlot b d Dex.size) (mkt : DataSlot b m Market.size)
    (left : DataSlot b l PflOff.size) (right : DataSlot b r PflOff.size)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) := by
  have disj {i j : Fin n} {u v : UInt64} (a : DataSlot b i u) (z : DataSlot b j v) (ne : i ≠ j) :=
    b.lift_disj_data ne a.canonical z.canonical a.fits z.fits
  exact ⟨⟨dex.valid, mkt.valid, left.valid, disj dex mkt dm, disj dex left dl, disj mkt left ml⟩,
    ⟨dex.valid, mkt.valid, right.valid, disj dex mkt dm, disj dex right dr, disj mkt right mr⟩, disj left right lr⟩

private theorem dataSlots_wall {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : DataSlot b d Dex.size) (mkt : DataSlot b m Market.size)
    (left : DataSlot b l PflOff.size) (right : DataSlot b r PflOff.size) :
    ∀ x, QuadWall (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) x →
      b.inDirtyDataSlots [d.val, m.val, l.val, r.val] x := by
  rcases dex with ⟨_, _⟩
  rcases mkt with ⟨_, _⟩
  rcases left with ⟨_, _⟩
  rcases right with ⟨_, _⟩
  unfold QuadWall
  svm_wall_sub
theorem mkt_dex_of_req {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    {iM iD : Fin k} (hndM : b.nonDup iM = true) (hndD : b.nonDup iD = true)
    {mA : ChainAcct} (hmSome : c.accts (b.key iM) = some mA) (hmSz : Market.size.toNat ≤ mA.data.size)
    (hReq : readPubkey b.sPre (b.dataPtr iM.val + Market.dexOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr iD.val))) :
    (mktOf mA).dex = b.key iD := by
  have hPre := Market.readBytes_eq_read_pre b hndM (slotAcct_eq hmSome ▸ hmSz)
  rw [slotAcct_eq hmSome] at hPre
  exact (congrArg Market.dex hPre).trans (hReq.trans (b.lift_read_keyPtr hndD))
/-- A pure two-way choice feeding a continuation: keep only the continuation. -/
theorem pure_ite_bind {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals
    obtain ⟨v, _, h⟩ := SvmPeel.bind_pureM_ok h
    exact ⟨v, h⟩
private theorem tradeCore_trule {d m pL pS args : Ptr} {s s' : SvmState} (qf : QuadFrame d m pL pS)
    (hlo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore d m pL pS args s = .ok () s') : TradeStep d m pL pS s s' 3368 :=
  (tradeCore_spec qf ⟨by omega, hHi⟩ h).1.relax (by decide)
private theorem tradeNetted_trule {d m pL pS args : Ptr} {s s' : SvmState} (qf : QuadFrame d m pL pS)
    (hlo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeNettedCore d m pL pS args s = .ok () s') : TradeStep d m pL pS s s' 3368 :=
  (tradeNettedCore_spec qf ⟨hlo, hHi⟩ h).1
/-- **Op 11 (`handleTrade`) obligation of `TradeOpsPres`.** -/
theorem handleTrade_pres (w : TypedWorld) : HandlerPres w .trade := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun _
  change handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, sUnp, hUnp, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hUnpTx, rfl⟩ := tradePrefix_replay hB hUnp
  rcases accs with ⟨dex, mkt, pflL, ownerL, pflS, ownerS, ixS, pid⟩
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := TradePrefixAccs.unpack_sound (progId := w.progId) hB hUnpTx
  dsimp only at hRun
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  simp only [serializeTxWithCpi_accOwner, serializeTxWithCpi_readPubkey] at howned howned_3 howned_4 howned_5
  simp only [serializeTxWithCpi_readU64] at howned_1 howned_1_1 howned_1_2 howned_1_3
  simp only [serializeTxWithCpi_readU32] at howned_2 howned_2_1 howned_2_2 howned_2_3
  have hW {i : Fin 6} (nd : b.tx.nonDup i = true) := (b.tx.slot_info nd).2.2.2.2.2.2.2.2.1.mp
  have pid := b.tx.lift_progId
  obtain ⟨dAcct, hdSome, hdOwn, hdSz, hdMag, hdSv⟩ := b.tx.unpack_owned_magic_slot
    b.dex_nonDup (by decide) (howned.trans pid) howned_1 howned_2
  obtain ⟨mAcct, hmSome, hmOwn, hmSz, hmMag, hmSv⟩ := b.tx.unpack_owned_magic_slot
    b.mkt_nonDup (by decide) (howned_3.trans pid) howned_1_1 howned_2_1
  obtain ⟨pLAcct, hpLSome, hpLOwn, hpLSz, hpLMag, hpLSv⟩ := b.tx.unpack_owned_magic_slot
    b.pflL_nonDup (by decide) (howned_4.trans pid) howned_1_2 howned_2_2
  obtain ⟨pSAcct, hpSSome, hpSOwn, hpSSz, hpSMag, hpSSv⟩ := b.tx.unpack_owned_magic_slot
    b.pflS_nonDup (by decide) (howned_5.trans pid) howned_1_3 howned_2_3
  have dex : DataSlot b.tx 0 Dex.size := ⟨b.dex_nonDup, slotAcct_eq hdSome ▸ Nat.le_of_eq hdSz.symm⟩
  have market : DataSlot b.tx 1 Market.size := ⟨b.mkt_nonDup, slotAcct_eq hmSome ▸ Nat.le_of_eq hmSz.symm⟩
  have left : DataSlot b.tx 2 PflOff.size := ⟨b.pflL_nonDup, slotAcct_eq hpLSome ▸ Nat.le_of_eq hpLSz.symm⟩
  have right : DataSlot b.tx 4 PflOff.size := ⟨b.pflS_nonDup, slotAcct_eq hpSSome ▸ Nat.le_of_eq hpSSz.symm⟩
  have qf := dataSlots_frame dex market left right (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨k, body⟩ : ∃ k, TradeStep (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4)
      b.tx.sPre sPost k := by
    have hLo : 3456 ≤ (serializeTxWithCpi c metas signers ix w.progId hCpi).stackSp.toNat :=
      (by decide : 3456 ≤ STACK_MEM_HI.toNat)
    have hHi : (serializeTxWithCpi c metas signers ix w.progId hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat :=
      Nat.le_refl _
    obtain ⟨_, hRun⟩ := pure_ite_bind hRun
    svm_symexec +split hRun using [tradeCore_trule, tradeNetted_trule]
    all_goals
      have hM : MemBelowSpOr (serializeTxWithCpi c metas signers ix w.progId hCpi) s₁₅ (fun _ => False) := by
        change SymExec.MemBelowSpOr _ _ _
        svm_frame_close
      have before := TradeStep.ofStack (s := b.tx.sPre) qf (Nat.le_refl _) hM hstack hframe.slotEq
      exact ⟨_, before.trans (n := 3368) (by assumption)⟩
  have hDirtyMem : MemStackOr b.tx.sPre sPost (b.tx.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex market left right)
  have hHdrU {idx : Fin 6} (hnd : b.tx.nonDup idx = true) :=
    b.tx.hdr_unchanged_of_inDirtyDataSlots hDirtyMem hnd
  have hPk {p q} (h : readPubkey (b.tx.sPreCpi hCpi) p = readPubkey (b.tx.sPreCpi hCpi) q) :
      readPubkey b.tx.sPre p = readPubkey b.tx.sPre q := h
  have hMktDex := mkt_dex_of_req b.tx b.mkt_nonDup b.dex_nonDup hmSome (Nat.le_of_eq hmSz.symm) (hPk hkey)
  exact commitTx_tradeOps_stepFacts b.tx
    (iDex := ⟨0, by decide⟩) (iPfl1 := ⟨2, by decide⟩) (iPfl2 := ⟨4, by decide⟩)
    b.dex_nonDup b.pflL_nonDup b.pflS_nonDup (hW b.dex_nonDup hrequireWritable) (hW b.pflL_nonDup hrequireWritable_2)
    (hW b.pflS_nonDup hrequireWritable_3)
    hdSome ⟨hdOwn, hdSz, hdMag⟩
    hpLSome ⟨hpLOwn, hpLSz, hpLMag⟩
    hpSSome ⟨hpSOwn, hpSSz, hpSMag⟩
    (hHdrU b.dex_nonDup) (hHdrU b.pflL_nonDup) (hHdrU b.pflS_nonDup)
    body.effect.dex body.effect.pl body.effect.ps
    (mktSlots := [⟨1, by decide⟩])
    (fun _ hm => by exact List.mem_singleton.mp hm ▸ ⟨b.mkt_nonDup, hW b.mkt_nonDup hrequireWritable_1,
      ⟨mAcct, hmSome, ⟨hmOwn, hmSz, hmMag⟩, hMktDex⟩, hHdrU b.mkt_nonDup, body.effect.mkt⟩)
    (dirty := [0, 1, 2, 4])
    (hDirtyMem.weaken (fun _ hx => b.tx.inDirtyDataSlots_sub_inDirtySlots hx))
    (fun i _ hi => by
      rcases i with ⟨_ | _ | _ | _ | _ | _ | _, _⟩
      all_goals try simp at hi ⊢
      all_goals omega)
    hInv
/-! ### 6. Op 23 (`handleTradeWithMatcher_pres` & `handleTradeWithMatcher_h2b_im_enforced`) -/
section Op23Matcher
abbrev fullBundle {c metas signers ix}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) :=
  CommitCoverage.fullBundle (progId := progId) hB
theorem ptr_add {b : UInt64} (o : UInt64) (n : Nat) (ho : o.toNat = n)
    (h : b.toNat + n < 2 ^ 64) : (b + o).toNat = b.toNat + n := by
  rw [toNat_add_eq (by omega), ho]
theorem fullBundle_slotPtr_ge_accLo {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j ≤ metas.length) :
    ACC_MEM_LO.toNat ≤ ((fullBundle hB progId).slotPtr j).toNat := by
  have hP := (fullBundle hB progId).validInput.accPtr_toNat
    (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hj)
  unfold TxSlotBundle.slotPtr
  rw [hP]
  omega
theorem nonDup_of_marker_above {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j < metas.length)
    {s : SvmState} (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hMark : s.mem ((fullBundle hB progId).slotPtr j) = ABI.nonDupMarker) :
    (fullBundle hB progId).nonDup ⟨j, hj⟩ = true :=
  (CommitCoverage.full_nonDup hB _).2 (nonDup_of_marker_on_validInput (fullBundle hB progId).validInput
    (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hj)
    ((hAbv _ (fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hj))).symm.trans hMark))
theorem readPubkey_above {s t : SvmState} (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = t.mem x)
    {a : Ptr} (h1 : ACC_MEM_LO.toNat ≤ a.toNat) (h2 : a.toNat + 32 ≤ 2 ^ 64) : readPubkey s a = readPubkey t a :=
  readPubkey_eq_of_memEqRange h2 (fun x ⟨hx, _⟩ => hAbv x (by omega))
theorem checkOwnedMagic_fields {acc : AccountView} {pid : Ptr} {sz : UInt64} {mg : UInt32} {err : UInt64}
    {s s' : SvmState} (h : checkOwnedMagic acc pid sz mg err s = .ok () s') :
    readPubkey s (AccountView.ownerPtr acc) = readPubkey s pid ∧
      s.readU64 (acc + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr acc) = mg ∧ s' = s := by
  svm_symexec h using [@checkOwnedMagic, @checkMagic]
  exact ⟨howned, howned_1, howned_2, hpost⟩
private theorem prep_arith {mktArr reqBuf i : UInt64} (hi : i.toNat < 8) (hRM : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hM : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) :
    (i + 1).toNat = i.toNat + 1 ∧ (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 ∧
      (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 ∧ UInt64.ofNat (i.toNat * 8) = i * 8 ∧
      ∀ p < 8, (mktArr + UInt64.ofNat (p * 8)).toNat = mktArr.toNat + p * 8 := by
  have : STACK_MEM_HI.toNat = 12884901888 := rfl
  refine ⟨?_, ?_, ?_, ?_, fun p hp => ?_⟩ <;> u64_arith
/-- Writability and market-account facts of a canonical slot whose guards ran at a state that
    agrees with `b.sPre` on account memory. -/
theorem mkt_slot_facts {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix progId n) {j d : Fin n}
    (hNd : b.nonDup j = true) (hNdD : b.nonDup d = true) {s : SvmState}
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = b.sPre.mem x)
    (hW : s.readU8 (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0)
    (hOwn : accOwner s (b.slotPtr j.val) = readPubkey s b.progIdPtr)
    (hLen : s.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = MktOff.size)
    (hMag : s.readU32 (b.slotPtr j.val + ABI.accDataOffset) = MAGIC_MARKET)
    (hDex : readPubkey s (b.dataPtr j.val + Market.dexOff) = readPubkey s (AccountView.keyPtr (b.slotPtr d.val))) :
    metaIsWritable metas (b.key j) = true ∧ ∃ mAcct : ChainAcct, c.accts (b.key j) = some mAcct ∧
      IsMktAcct progId mAcct ∧ (mktOf mAcct).dex = b.key d ∧ SpanValid (b.dataPtr j.val) Market.size := by
  have hInfo := b.slot_info hNd
  have hInfoD := b.slot_info hNdD
  have hPid := b.disj_progId hNd
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hLo : ACC_MEM_LO.toNat = 17179869184 := rfl
  have e2 := ptr_add (b := b.slotPtr j.val) ABI.accIsWritableOffset 2 rfl (by omega)
  have hD88 : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have e16 := ptr_add (b := b.dataPtr j.val) Market.dexOff 16 rfl (by omega)
  have hK0 := keyPtr_toNat_of_lt (a := b.slotPtr d.val) (by omega)
  obtain ⟨mAcct, hmSome, hmOwn, hmSz, hmMag, hmSv⟩ := b.unpack_owned_magic_slot_of_agree hNd (by decide)
    (fun x hx => hAbv x (Nat.le_trans hInfo.1 hx.1))
    (hOwn.trans ((readPubkey_above hAbv (by omega) (by omega)).trans b.lift_progId)) hLen hMag
  refine ⟨hInfo.2.2.2.2.2.2.2.2.1.mp fun h0 => hW ((hAbv _ (by omega)).trans h0), mAcct, hmSome,
    ⟨hmOwn, hmSz, hmMag⟩, mkt_dex_of_req b hNd hNdD hmSome (Nat.le_of_eq hmSz.symm) ?_, hmSv⟩
  rw [← readPubkey_above hAbv (by omega) (by omega), ← readPubkey_above hAbv (by omega) (by omega)]
  exact hDex
section
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
private theorem step_checkDistinct {β : Type} {r : β} {s t : SvmState} {arr mid n : UInt64}
    {f : Unit → SolanaM β} (run : (checkDistinctMarketIdLoop arr mid 0 n >>= f) s = .ok r t) :
    f () s = .ok r t := by
  obtain ⟨⟨⟩, u, scan, rest⟩ := (bind_ok_iff ..).mp run
  have same (i : UInt64) : PureM (checkDistinctMarketIdLoop arr mid i n) := by
    induction i using checkDistinctMarketIdLoop.induct (count := n) with
    | case1 i hi ih =>
      intro pre _ post h
      rw [checkDistinctMarketIdLoop, dite_eq_left hi] at h
      svm_peel_body h
      exact ih _ _ _ h
    | case2 i hi =>
      rw [checkDistinctMarketIdLoop, dite_eq_right hi]
      exact PureM.pure _
  exact same 0 _ _ _ scan ▸ rest
private theorem prepMatcherOffersLoop_spec
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
    {mktArr reqBuf ctxBuf k afterMkts : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hCtxLo : ctxBuf.toNat + 56 ≤ reqBuf.toNat)
    (hReqMkt : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = AccountView.keyPtr ((fullBundle hB progId).slotPtr 0))
    (hCtx1 : s.readU64 (ctxBuf + 8) = (fullBundle hB progId).progIdPtr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx4 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx5 : s.readU64 (ctxBuf + 40) = k)
    (hNd0 : (fullBundle hB progId).nonDup ⟨0, by omega⟩ = true)
    (hOk : prepMatcherOffersLoop ((fullBundle hB progId).slotPtr (6 + i.toNat)) ctxBuf i s = .ok afterMkts sEnd) :
    sEnd.stackSp = s.stackSp ∧ sEnd.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, x.toNat < reqBuf.toNat + 32 ∨ mktArr.toNat + 64 ≤ x.toNat → sEnd.mem x = s.mem x) ∧
    afterMkts = (fullBundle hB progId).slotPtr (6 + k.toNat) ∧
    (∀ p : Nat, p < i.toNat →
      sEnd.readU64 (mktArr + UInt64.ofNat (p * 8)) = s.readU64 (mktArr + UInt64.ofNat (p * 8))) ∧
    (∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      ∃ hj : 6 + j < metas.length,
        sEnd.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j) ∧
        (fullBundle hB progId).nonDup ⟨6 + j, hj⟩ = true ∧
        metaIsWritable metas ((fullBundle hB progId).key ⟨6 + j, hj⟩) = true ∧
        ∃ mAcct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨6 + j, hj⟩) = some mAcct ∧
          IsMktAcct progId mAcct ∧ (mktOf mAcct).dex = (fullBundle hB progId).key ⟨0, by omega⟩ ∧
          SpanValid ((fullBundle hB progId).dataPtr (6 + j)) Market.size) := by
  obtain ⟨n, hn⟩ : ∃ n, 8 - i.toNat = n := ⟨_, rfl⟩
  induction n generalizing i s
  all_goals by_cases hgo : i < MAX_LEGS ∧ i < k
  · have := UInt64.lt_iff_toNat_lt.mp hgo.1
    change i.toNat < 8 at this
    omega
  rotate_left
  · rename_i n ih
    obtain ⟨hi8, hik⟩ := hgo
    have hHi : STACK_MEM_HI.toNat = 12884901888 := rfl
    have hLo : ACC_MEM_LO.toNat = 17179869184 := rfl
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
    have hjLt : 6 + i.toNat < metas.length := by omega
    obtain ⟨hI1, hMkt, hR, hOf, hP⟩ := prep_arith hiNat hReqMkt hMktHi
    rw [prepMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_symexec +split hOk using [@isNonDupAcc, @checkOwnedMagic, @checkMagic, step_checkDistinct]
    simp only [hCtx0, hCtx1, hCtx3, hCtx4] at hs₁ hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉ hkey howned
    have hW : memEqOutside s₉.mem s.mem
        (fun x => inSpan (mktArr + i * 8) 8 x ∨ inSpan (reqBuf + 32 + i * 48) 48 x) := by
      svm_frame_close
    have hC (off : UInt64) (h : off.toNat + 8 ≤ 56) : s₉.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := by
      have : (ctxBuf + off).toNat = ctxBuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      svm_frame_close
    have hS : s₉.readU64 (mktArr + i * 8) = (fullBundle hB progId).slotPtr (6 + i.toNat) := by svm_frame_close
    have hAbv9 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s₉.mem x = (fullBundle hB progId).sPre.mem x := fun x hx =>
      (hW x fun h => by
        simp only [inSpan, UInt64.reduceToNat] at h
        omega).trans (hAbv x hx)
    have hNd := nonDup_of_marker_above hB progId hjLt hAbv hreq
    obtain ⟨hGe6, hNW6, -⟩ := (fullBundle hB progId).slot_info hNd
    dsimp only at hGe6 hNW6
    obtain ⟨hWrt, mAcct, hmSome, hmIs, hDex, hmSv⟩ := mkt_slot_facts (fullBundle hB progId)
      (j := ⟨6 + i.toNat, hjLt⟩) (d := ⟨0, by omega⟩) hNd hNd0 hAbv hrequireWritable howned howned_1 howned_2 hkey
    have hNxt : nxt = (fullBundle hB progId).slotPtr (6 + (i + 1).toNat) := by
      have e80 := ptr_add (b := (fullBundle hB progId).slotPtr (6 + i.toNat)) ABI.accDataLenOffset 80 rfl (by omega)
      have h1 := ((nextCursor_ok_iff _ _ _ _).mp hcursor).2
      have h2 := ((nextCursor_ok_iff _ _ _ _).mp ((fullBundle hB progId).nextCursor_at hjLt)).2
      rw [show 6 + (i + 1).toNat = 6 + i.toNat + 1 by omega, h2, h1]
      rw [show s₉.readU8 _ = _ from hAbv9 _ (by omega),
        readU64_eq_of_memEqRange (s2 := (fullBundle hB progId).sPre) (by omega) fun x ⟨hx, _⟩ => hAbv9 x (by omega)]
      rfl
    subst hNxt
    obtain ⟨hEndSp, hEndHdl, hEndOut, hAfterMkts, hEndPrevM, hEndMkts⟩ :=
      ih (i := i + 1) (by omega) hAbv9 ((hC 0 (by decide)).trans hCtx0) ((hC 8 (by decide)).trans hCtx1)
        ((hC 24 (by decide)).trans hCtx3) ((hC 32 (by decide)).trans hCtx4) ((hC 40 (by decide)).trans hCtx5)
        hNd0 hOk (by omega)
    subst hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    refine ⟨hEndSp, hEndHdl, fun x hx => (hEndOut x hx).trans (hW x fun h => by
        simp only [inSpan, UInt64.reduceToNat] at h
        omega), hAfterMkts, fun p hp => ?_, fun j hj1 hj2 => ?_⟩
    · have := hP p (by omega)
      exact (hEndPrevM p (by omega)).trans (by svm_frame_close)
    · by_cases hji : j = i.toNat
      · subst hji
        exact ⟨hjLt, (hEndPrevM i.toNat (by omega)).trans (by rw [hOf, hS]), hNd, hWrt,
          mAcct, hmSome, hmIs, hDex, hmSv⟩
      · exact hEndMkts j (by omega) hj2
  all_goals
    rw [prepMatcherOffersLoop] at hOk
    have hEnd : afterMkts = (fullBundle hB progId).slotPtr (6 + i.toNat) ∧ sEnd = s := by
      by_cases hi8 : i < MAX_LEGS
      · rw [dite_eq_left hi8] at hOk
        have hik : ¬ i < k := fun h => hgo ⟨hi8, h⟩
        svm_symexec hOk
        exact ⟨hret, hpost⟩
      · rw [dite_eq_right hi8] at hOk
        exact (pure_ok_iff _ _ _ _).mp hOk
    obtain ⟨rfl, rfl⟩ := hEnd
    have h8 : MAX_LEGS.toNat = 8 := rfl
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, h8] at hgo
    have hik : i.toNat = k.toNat := by omega
    exact ⟨rfl, rfl, fun _ _ => rfl, by rw [hik], fun _ _ => rfl, fun j hj1 hj2 => by omega⟩
end
private theorem packedLen_shr8 (len tag : UInt64) (hL : len.toNat < 2 ^ 56) (hT : tag.toNat < 2 ^ 8) :
    (((len <<< 8) ||| tag) >>> 8) = len := by
  have hz : tag >>> 8 = 0 := UInt64.toNat_inj.mp (by svm_u64_arith)
  rw [UInt64.shiftRight_or, hz, UInt64.or_zero]
  svm_u64_arith
/-- The runtime write windows of one CPI info avoid the stack byte `x`. -/
private def InfoAvoids (x : Ptr) (info : CpiAccountInfo) : Prop :=
  ¬ (x - info.lamportsPtr < 8) ∧ (info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE ∧
    ¬ (x - info.ownerPtr < 32) ∧ ¬ (x - (info.infoPtr + 16) < 8) ∧ ¬ (x - (info.lamportsPtr + 8) < 8) ∧
    ¬ (x - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE))
/-- An account above the stack with room for its data and the realloc margin. -/
private def AccFits (s : SvmState) (a : AccountView) : Prop :=
  ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 + (Harness.readAccDataLen s a).toNat + 10240 < 2 ^ 64
open CpiInvokeAuto

private theorem expectedInfo_avoids_byte {s : SvmState} {a ip x : Ptr} (ha : AccFits s a)
    (hip : ip.toNat + 24 ≤ x.toNat) (hx : x.toNat < ACC_MEM_LO.toNat) :
    InfoAvoids x (expectedCpiInfo s ip a) := by
  obtain ⟨lo, fit⟩ := ha
  unfold Harness.readAccDataLen at fit
  change x.toNat < 17179869184 at hx
  change 17179869184 ≤ a.toNat at lo
  simp only [InfoAvoids, expectedCpiInfo, AccountView.dataPtr, AccountView.ownerPtr,
    show ABI.accLamportsOffset = 72 from rfl]
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> u64_arith

private theorem expectedInfo_avoids {s : SvmState} {ip x : Ptr} {views : List AccountView}
    (fits : ∀ a ∈ views, AccFits s a) (below : ip.toNat + 56 * views.length ≤ x.toNat)
    (hx : x.toNat < ACC_MEM_LO.toNat) :
    ∀ info ∈ expectedCpiInfosList s ip views, InfoAvoids x info := by
  induction views generalizing ip with
  | nil => simp [expectedCpiInfosList]
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at below
    simp only [expectedCpiInfosList, List.mem_cons]
    rintro info (rfl | member)
    · exact expectedInfo_avoids_byte (fits a List.mem_cons_self) (by omega) hx
    · have limit := x.toNat_lt
      have addr : (ip + 56).toNat = ip.toNat + 56 := u64_add_ofNat_toNat_noWrap (k := 56) (by omega)
      exact ih (fun a ha => fits a (.tail _ ha)) (by omega) info member

/-- Stack preservation `[s.stackSp .. ACC_MEM_LO)` and SPL-freedom of the matcher callee for
    `callExternalSigned` with one writable account or three accounts. -/
private theorem callExt_stack_spl {req len n : UInt64} {prog a0 a1 a2 : AccountView}
    {hCpi : VerifyCpiHandler} {progId : Pubkey} {s s' : SvmState}
    (hn : n = 1 ∨ n = 3 ∧ AccFits s a1 ∧ AccFits s a2) (h0 : AccFits s a0)
    (hProg : ACC_MEM_LO.toNat ≤ prog.toNat ∧ prog.toNat + 88 < 2 ^ 64)
    (hPol : CpiPolicyAgave progId hCpi) (hHdl : s.cpiHandler = hCpi)
    (hSpLo : 257 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hReqLo : s.stackSp.toNat ≤ req.toNat)
    (hReq : s.mem req = 2) (hLen : 1 ≤ len.toNat)
    (h : callExternalSigned prog ⟨req, len⟩ n a0 1 a1 0 a2 0 s = .ok () s') :
    (∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → s'.mem x = s.mem x) ∧
      readPubkey s prog.keyPtr ≠ splTokenProgId := by
  let entries := typedEntries n a0 a1 a2 1 0 0
  have fits : ∀ a ∈ entries.map Prod.fst, AccFits s a := by
    rcases hn with rfl | ⟨rfl, h1, h2⟩
    all_goals simpa [entries, typedEntries] using (by first | exact h0 | exact ⟨h0, h1, h2⟩)
  obtain ⟨u, success, ok, wire, _⟩ := typedExternal_spec ⟨by omega, hSpHi⟩ (fun e he =>
    have ⟨lo, fit⟩ := fits e.1 (List.mem_map_of_mem he)
    ⟨lo, by omega⟩) h
  let call : CpiCallArgs := ⟨s.stackSp - 256, s.stackSp - 256 + 88, n, 0, 0⟩
  change SignedCpiCallSpec call u s' at ok
  constructor
  · intro x live hx
    refine (sysInvokeSignedC_preserves_foreign_account_data _ _ _ _ _ _ _ _ ok.run x ?_).trans (wire.above x live)
    intro _ info member _
    change info ∈ (call.inv u).infos at member
    rw [wire.infos] at member
    have size : entries.length ≤ 3 := by
      rcases hn with rfl | ⟨rfl, _⟩ <;> simp [entries, typedEntries]
    have buf : (s.stackSp - 256 + 88).toNat = s.stackSp.toNat - 256 + 88 := by u64_arith
    have endPtr : call.infosPtr.toNat + 56 * (entries.map Prod.fst).length ≤ x.toNat := by
      change (s.stackSp - 256 + 88).toNat + _ ≤ _
      rw [buf, List.length_map]
      omega
    have avoid := expectedInfo_avoids fits endPtr hx info member
    exact ⟨avoid.1, Or.inr avoid.2⟩
  · intro spl
    let inv := call.inv u
    have token := (isSplTokenV1Inv_iff_readPubkey u inv).mpr
      ((wire.programKey ⟨hProg.1, Nat.le_of_lt hProg.2⟩ hSpHi).trans spl)
    have policy := hPol.1 u.mem inv (Or.inl token)
    rw [← hHdl, success] at policy
    obtain ⟨w0, w1, w2, w3⟩ := token
    have positive : ¬ inv.dataLen < 1 := by
      rw [show inv.dataLen = len from wire.dataLen, UInt64.lt_iff_toNat_lt]
      exact Nat.not_lt.mpr hLen
    have opcode : u.mem inv.dataPtr = 2 := wire.dataPtr ▸ (wire.above req hReqLo).trans hReq
    unfold defaultCpiHandler at policy
    simp (config := { decide := true }) only [w0, w1, w2, w3, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1,
      CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3, positive, opcode, Prod.mk.injEq, false_and, ↓reduceIte] at policy
/-- CPI frame + stack preservation `[sBefore.stackSp .. ACC_MEM_LO)` + vault isolation
    for Op 23 (`cpiCallMatcher`), covering both `n ≥ 7 + k` (`nInfos = 3`) and `< 7 + k` (`nInfos = 1`). -/
private theorem cpiCallMatcher_frame {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {α : Type} {jp : Unit → SolanaM α} {r : α}
    {k reqBuf : UInt64} {hCpi : VerifyCpiHandler} {sBefore sEnd : SvmState}
    (hk1 : 1 ≤ k.toNat) (hk8 : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hPol : CpiPolicyAgave progId hCpi) (hCpiHdl : sBefore.cpiHandler = hCpi)
    (hSpLo : 257 ≤ sBefore.stackSp.toNat) (hSpHi : sBefore.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hReqGe : sBefore.stackSp.toNat ≤ reqBuf.toNat)
    (hReqOp : sBefore.mem reqBuf = 2)
    (hPre : MemStackOr (fullBundle hB progId).sPre sBefore ((fullBundle hB progId).inDirtySlots []))
    (hNd3 : (fullBundle hB progId).nonDup ⟨3, by omega⟩ = true)
    (hNd4 : (fullBundle hB progId).nonDup ⟨4, by omega⟩ = true)
    (hNd5 : (fullBundle hB progId).nonDup ⟨5, by omega⟩ = true)
    (hBr : (if UInt64.ofNat metas.length ≥ 7 + k then
        isNonDupAcc ((fullBundle hB progId).slotPtr (6 + k.toNat)) >>= fun l =>
          SolanaM.require l PErr.aliasedAccounts >>= fun _ =>
          cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
            ((fullBundle hB progId).slotPtr (6 + k.toNat)) ((fullBundle hB progId).slotPtr 3) reqBuf
            (((32 + k * 48) <<< 8) ||| 3) >>= jp
      else
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 reqBuf (((32 + k * 48) <<< 8) ||| 1) >>= jp) sBefore = .ok r sEnd) :
    ∃ sAfter, jp () sAfter = .ok r sEnd ∧
    ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
        extra ((fullBundle hB progId).slotPtr 3) reqBuf (((32 + k * 48) <<< 8) ||| 3) sBefore = .ok () sAfter) ∨
      cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
        0 0 reqBuf (((32 + k * 48) <<< 8) ||| 1) sBefore = .ok () sAfter) ∧
    sAfter.stackSp = sBefore.stackSp - 256 ∧
    MemStackOr (fullBundle hB progId).sPre sAfter ((fullBundle hB progId).inDirtySlots [5]) ∧
    (∀ x : UInt64, sBefore.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat →
      sAfter.mem x = sBefore.mem x) ∧
    (fullBundle hB progId).key ⟨4, by omega⟩ ≠ splTokenProgId := by
  let bFull := fullBundle hB progId
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sBefore.mem x = bFull.sPre.mem x :=
    fun x hx => hPre x (by rintro (hStk | ⟨j, hjM, _, _⟩) <;> first | omega | cases hjM)
  have hPre0 : MemStackOr bFull.sPre sBefore (fun _ => False) := hPre.weaken fun _ ⟨_, hj, _⟩ => by cases hj
  have hHdr {j : Fin metas.length} (hnd : bFull.nonDup j = true) :=
    bFull.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (hPre0.weaken fun _ => False.elim) hnd
  have hFits (j : Fin metas.length) (hnd : bFull.nonDup j = true) : AccFits sBefore (bFull.slotPtr j.val) := by
    have := bFull.slot_info hnd
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    refine ⟨this.1, ?_⟩
    rw [readAccDataLen_of_dataFrame (dirty := []) (hPre0.weaken fun _ => False.elim) hnd]
    omega
  have h4 := bFull.slot_info hNd4
  have hKey4 := (bFull.slot_hdr_info_of_unchanged hNd4 (hHdr hNd4)).1
  have hLen {tag : UInt64} (hT : tag.toNat < 2 ^ 8) : 1 ≤ ((((32 + k * 48) <<< 8) ||| tag) >>> 8).toNat := by
    have h32k : (32 + k * 48).toNat = 32 + k.toNat * 48 := by u64_arith
    rw [packedLen_shr8 _ _ (by omega) hT]
    omega
  by_cases hHasExtra : UInt64.ofNat metas.length ≥ 7 + k
  · simp only [hHasExtra, ↓reduceIte, ← bind_assoc] at hBr
    obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBr
    svm_symexec hBr using [@isNonDupAcc]
    have h6k : 6 + k.toNat < metas.length := by
      have := hB.1
      u64_arith
    have hNdExtraT := nonDup_of_marker_above hB progId h6k hAbv hreq
    refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
    rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
    have hFrame := bFull.callExternalSigned3_bundle_preserves_other_slots (i0 := ⟨5, by omega⟩) (w0 := 1)
      (i1 := ⟨6 + k.toNat, h6k⟩) (w1 := 0) (i2 := ⟨3, by omega⟩) (w2 := 0)
      hNd5 hNdExtraT hNd3 hPre (hHdr hNd5) (hHdr hNdExtraT) (hHdr hNd3) hSpLo hSpHi hBr
    have ⟨hStackPres, hNotSpl⟩ := callExt_stack_spl (Or.inr ⟨rfl, hFits _ hNdExtraT, hFits _ hNd3⟩)
      (hFits _ hNd5) ⟨h4.1, by omega⟩ hPol hCpiHdl hSpLo hSpHi hReqGe hReqOp
      (hLen (by decide)) hBr
    simp only [show ((1 : UInt8) != 0) = true by decide,
      show ((0 : UInt8) != 0) = false by decide, ↓reduceIte, Bool.false_eq_true,
      List.append_nil] at hFrame
    exact ⟨hFrame.1, hFrame.2.2.2.2.2.1, hStackPres, fun h => hNotSpl (hKey4.trans h)⟩
  · simp only [hHasExtra, ↓reduceIte] at hBr
    obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBr
    refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
    rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
    have hFrame := bFull.callExternalSigned1_bundle_preserves_other_slots (i0 := ⟨5, by omega⟩) (w0 := 1)
      hNd5 hPre (hHdr hNd5) hSpLo hSpHi hBr
    have ⟨hStackPres, hNotSpl⟩ := callExt_stack_spl (a1 := 0) (a2 := 0) (Or.inl rfl) (hFits _ hNd5)
      ⟨h4.1, by omega⟩ hPol hCpiHdl hSpLo hSpHi hReqGe hReqOp (hLen (by decide)) hBr
    simp only [show ((1 : UInt8) != 0) = true by decide, ↓reduceIte] at hFrame
    exact ⟨hFrame.1, hFrame.2.2.2.2.2.1, hStackPres, fun h => hNotSpl (hKey4.trans h)⟩
/-- H2b per-opening-leg IM enforcement trace across `settleMatcherOffersLoop`:
    extends `TypedTradeAndLiqSpecs.MatcherSettlement` with BOTH mode 4 (`NettedOpenImEnforced`)
    and mode 0 (`PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot`)
    checked at intermediate exit `corePost` BEFORE entering the next leg `(i + 1)`. -/
inductive MatcherSettlementIm (dex taker lp ctx : Ptr) : UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      (i.toNat ≥ 8 ∨ s.readU64 (ctx + 24) ≤ i) → MatcherSettlementIm dex taker lp ctx i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {market args quotePtr maxQty limitPrice price qty : UInt64} {mode buy : UInt8}
      {long short : Ptr} :
      i.toNat < 8 →
      i < s.readU64 (ctx + 24) →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty →
      (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) →
      (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
      ((mode = 4 ∧ tradeNettedCore dex market long short args corePre = .ok () corePost ∧
          NettedOpenImEnforced market long short args corePre corePost) ∨
        (mode ≠ 4 ∧ tradeCore dex market long short args corePre = .ok () corePost ∧
          (mode = 0 → PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot))) →
      MatcherSettlementIm dex taker lp ctx (i + 1) corePost post →
      MatcherSettlementIm dex taker lp ctx i s post
theorem MatcherSettlementIm.toMatcherSettlement {dex taker lp ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : MatcherSettlementIm dex taker lp ctx i s post) :
    Percolator.Verify.TypedTradeAndLiqSpecs.MatcherSettlement dex taker lp ctx i s post := by
  induction h with
  | done hDone => exact .done hDone
  | leg hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 hCore _ ih =>
    exact .leg hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 (hCore.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩) ih
/-- Dirty account data lies above the stack. -/
private theorem inDirtyData_ge {c metas signers ix progId n} {b : TxSlotBundle c metas signers ix progId n}
    {dirty : List Nat} {x : UInt64} (h : b.inDirtyDataSlots dirty x) : ACC_MEM_LO.toNat ≤ x.toNat := by
  obtain ⟨i, -, hnd, hx⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
  have := (b.slot_info hnd).1
  unfold inSlotFull inSpanNat at hx
  omega
private theorem readU8_writeU64_low (s : SvmState) (a : UInt64) (v : UInt8) :
    (s.writeU64 a v.toUInt64).readU8 a = v := by
  simp [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SvmState.readU8,
    UInt64.add_assoc]
/-- A clean serialized slot retains every prefix of its account data. -/
private theorem cleanSlotData {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {s t : SvmState} {dirty : List Nat} (frame : MemStackOr s t (b.inDirtySlots dirty))
    {i : Fin n} (nd : b.nonDup i = true) (clean : i.val ∉ dirty)
    {size : Nat} (fit : size ≤ (b.acct i).data.size) {x : Ptr} (hx : inSpanNat (b.dataPtr i.val) size x) :
    t.mem x = s.mem x := by
  have room := (b.slot_info nd).2.1
  symm
  apply (b.slot_unchanged_of_memStackOr frame nd clean).2 x
  exact ⟨hx.1, by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left fit _)⟩
section MatcherSettlement
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

private theorem settleMatcherOffersLoop_spec_full
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : DataSlot b ⟨0, by omega⟩ Dex.size) (left : DataSlot b ⟨1, by omega⟩ PflOff.size)
    (right : DataSlot b ⟨3, by omega⟩ PflOff.size)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → DataSlot b ⟨6 + j, by omega⟩ Market.size)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    DexPres (Dex.read s (b.dataPtr 0)) (Dex.read sEnd (b.dataPtr 0)) ∧
    PflPres s sEnd (b.dataPtr 1) ∧
    PflPres s sEnd (b.dataPtr 3) ∧
    (∀ j : Nat, j < k.toNat →
      MktPres (Market.read s (b.dataPtr (6 + j)))
        (Market.read sEnd (b.dataPtr (6 + j)))) ∧
    MemBelowBoundOr (argsBuf.toNat + 32) s sEnd
      (b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·))) ∧
    MatcherSettlementIm (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 3) ctxBuf i s sEnd := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rw [hCtx3] at hOk
    by_cases hik : i < k
    · rw [ite_eq_left hik] at hOk
      have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      have hMktSlotI := hRd i.toNat (Nat.le_refl _) hikNat
      have hiMul8 : i * 8 = UInt64.ofNat (i.toNat * 8) := UInt64.toNat_inj.mp (by
        simp only [UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow])
      svm_peel_body hOk
      rw [hCtx1, hCtx4, hiMul8, hMktSlotI] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨quote, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨price, qty⟩ := quote
      obtain ⟨-, -, hP1, hP2, hQ1, hQ2, hL1, hL2, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      dsimp only at hOk
      have fit : argsBuf.toNat + 32 < 2 ^ 64 := by omega
      svm_symexec hOk 5
      have hPreMem16 : MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 : s₅.stackSp.toNat = s.stackSp.toNat := by
        exact Nat.le_antisymm hstack.2 (by simpa only [Nat.sub_zero] using hstack.1)
      have hMode16 : s₅.readU8 (argsBuf + TradeArgs.modeOff) = mode := by
        have low : s₂.readU8 (argsBuf + 8) = mode := by rw [hs₂, readU8_writeU64_low]
        rw [show TradeArgs.modeOff = 8 from rfl, ← low]
        svm_frame_close
      have qfBase := dataSlots_frame dex market left right (Fin.ne_of_val_ne (by simp +arith))
        (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
        (Fin.ne_of_val_ne (by simp +arith)) (Fin.ne_of_val_ne (by simp +arith))
        (Fin.ne_of_val_ne (by simp))
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      have hRoom16 : StackRoom s₅ 3368 := ⟨by omega, by omega⟩
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hInDirty := dataSlots_wall dex market left right
      let takerLong := s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0
      let fL := cond takerLong (b.dataPtr 1) (b.dataPtr 3)
      let fS := cond takerLong (b.dataPtr 3) (b.dataPtr 1)
      let core := if mode == 4 then tradeNettedCore (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) fL fS argsBuf
        else tradeCore (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) fL fS argsBuf
      have joined : (core >>= fun _ =>
          settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf (i + 1)) s₅ =
          .ok () sEnd := by
        by_cases netted : (mode == 4) = true <;>
          simpa only [core, fL, fS, takerLong, netted, Bool.false_eq_true, ↓reduceIte, Bool.cond_eq_ite] using! hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp joined
      obtain ⟨q, coreCase⟩ := tradeDispatch_spec takerLong qfBase hRoom16 run
      have hDP := hQuad16.1 ▸ q.effect.dex
      have hMP := hQuad16.2.1 ▸ q.effect.mkt
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (MemBelowBoundOr.weaken (by omega) hInDirty q.frame.mem)
      have hStackRd (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hOff : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hpo := u64_add_toNat_noWrap (a := p) (b := UInt64.ofNat off) (by omega)
        refine readU64_eq_of_mem_agree (by omega) fun x hx => hTotMem x fun h => ?_
        unfold inSpanNat at hx
        exact h.elim (fun _ => by omega) fun hD => absurd (inDirtyData_ge hD) (by omega)
      obtain ⟨hDRec, hP1Rec, hP3Rec, hMRec, hMemRec, hImRec⟩ :=
        ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1) (Nat.le_trans q.frame.stack.2 (by omega))
          ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
          ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
          ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right
          hMkt (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2))
          hOk
      have hStepSub : [0, 6 + i.toNat, 1, 3] ⊆ 0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·) := by
        simp [hikNat]
      refine ⟨hDP.trans hDRec, (hQuad16.2.2.2.2.2.2.1.trans q.effect.pl).trans hP1Rec,
        (hQuad16.2.2.2.2.2.2.2.trans q.effect.ps).trans hP3Rec, fun j hj1 => ?_,
        (hTotMem.weaken (Nat.le_refl _) fun _ ⟨idx, hm, hn, hin⟩ => ⟨idx, hStepSub hm, hn, hin⟩).trans_same hMemRec,
        .leg (corePre := s₅) (market := b.dataPtr (6 + i.toNat)) (args := argsBuf)
          (mode := mode) (long := fL) (short := fS)
          hiNat (hCtx3 ▸ hik) hVal hP1 hP2 hQ1 hQ2 hL1 hL2 ?_ hImRec⟩
      · by_cases hji : j = i.toNat
        · subst hji
          exact hMP.trans (hMRec _ hj1)
        · have other := hMkt j hj1
          rw [← Market.read_eq_of_mem_agree other.valid fun x hx =>
            (cleanSlotData b ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
              other.canonical (by simp +arith [hji]) other.fits hx).symm]
          exact hMRec j hj1
      · exact coreCase.imp id fun ⟨hm, hr, hi⟩ => ⟨hm, hr, fun e => hi (hMode16.trans e)⟩
    · rw [ite_eq_right hik] at hOk
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      refine ⟨DexPres.refl _, PflPres.refl _ _, PflPres.refl _ _, fun _ _ => MktPres.refl _,
        MemBelowBoundOr.refl _ _ _, .done (Or.inr (hCtx3 ▸
          UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt fun hn => hik (UInt64.lt_iff_toNat_lt.mpr hn))))⟩
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    refine ⟨DexPres.refl _, PflPres.refl _ _, PflPres.refl _ _, fun _ _ => MktPres.refl _,
      MemBelowBoundOr.refl _ _ _, .done (Or.inl (Nat.le_of_not_gt fun hn =>
        hi8 (UInt64.lt_iff_toNat_lt.mpr hn)))⟩
end MatcherSettlement

/-- A non-dup header outside the fully dirty `cpi` slots survives a frame on those slots plus dirty data. -/
private theorem hdr_unchanged_of_memStackOr_dirtyDataSlots
    {c metas signers ix progId k} (b : TxSlotBundle c metas signers ix progId k) {s1 s2 : SvmState}
    {cpi dirty : List Nat} (hMem : MemStackOr s1 s2 (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    {i : Fin k} (hi : b.nonDup i = true) (hCpi : i.val ∉ cpi) : AccMemUnchanged s1 s2 (b.slotPtr i.val) 88 := by
  apply hMem.accMemUnchanged (FrameAuto.slot_spanValid (slot_base_span (by
    simp [slotSize]
    omega)) hi)
  rintro x hx hW
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hWidth : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx
  rcases hW with ⟨j, hjm, hj, hFull⟩ | ⟨j, _, hj, hData⟩
  · have hSlots := TxCommitFrame.slotDisjoint (fun (h : i = j) => hCpi (h ▸ hjm)) hi hj
    unfold TxCommitFrame.SlotDisjoint at hSlots
    unfold inSlotFull inSpanNat at hFull
    omega
  · have hDataPtr := dataPtr_noWrap (header_end_lt hj)
    change (b.dataPtr j.val).toNat = _ at hDataPtr
    unfold inSpanNat at hData
    by_cases hEq : i = j
    · subst j
      omega
    · have hSlots := TxCommitFrame.slotDisjoint hEq hi hj
      unfold TxCommitFrame.SlotDisjoint at hSlots
      omega
/-- Op 23 request/context buffer setup: geometry, stack-only frame and readbacks before the prep loop. -/
private theorem op23_setup {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
    {f : Ptr → Ptr → Ptr → SolanaM α} (hSp : s.stackSp = STACK_MEM_HI)
    (h : (do
      let curSlot ← Core.Kernels.getClockSlot
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← PortfolioHeader.get_capital lp)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 seq
      storeU64 ctxBuf 0 a0
      storeU64 ctxBuf 8 a1
      storeU64 ctxBuf 16 a2
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k8.toUInt64
      storeU64 ctxBuf 48 curSlot
      f mktArr reqBuf ctxBuf) s = .ok r t) :
    ∃ mktArr reqBuf ctxBuf u, f mktArr reqBuf ctxBuf u = .ok r t ∧
      u.stackSp = ctxBuf ∧ u.cpiHandler = s.cpiHandler ∧
      STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 0) = a0 ∧ u.readU64 (ctxBuf + 8) = a1 ∧
      u.readU64 (ctxBuf + 24) = mktArr ∧ u.readU64 (ctxBuf + 32) = reqBuf ∧
      u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  have hRoom : StackRoom s 576 := by
    rw [StackRoom, hSp]
    decide
  svm_symexec h
  have hsp : s₁₆.stackSp = ctxBuf ∧ s₁₆.cpiHandler = s₁.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, s₁₆, h, hsp.1, hsp.2.trans hgetClockSlot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  rotate_left 4
  · rw [← hSp]
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals try svm_frame_close
  all_goals
    have e2 : s₂.stackSp.toNat = mktArr.toNat := congrArg (fun t => t.stackSp.toNat) hs₂
    have e3 : s₃.stackSp.toNat = reqBuf.toNat := congrArg (fun t => t.stackSp.toNat) hs₃
    have h1 := hF₁.spLe
    have h2 := hstack.1
    rw [hsp.1, hSp] at h2
    rw [hSp] at h1
    omega
/-- Op 23 post-CPI header check and fresh context/args setup before `settleMatcherOffersLoop`. -/
private theorem op23_tail {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
    {f : Ptr → SolanaM α} (hRoom : StackRoom s 80) (hCtx : s.stackSp.toNat + 256 = ctxBuf.toNat)
    (hHi : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h : (do
      validateMatcherHeader mc seq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 a0
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 a3
      storeU64 freshCtx 32 a4
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 b0
      storeU64 ctxBuf 8 mktArr
      storeU64 ctxBuf 16 mc
      storeU64 ctxBuf 24 k
      storeU64 ctxBuf 32 argsBuf
      f argsBuf) s = .ok r t) :
    (MatcherRetHeader.read s mc).magic = MAGIC_MRET ∧ (MatcherRetHeader.read s mc).status = 0 ∧
    (MatcherRetHeader.read s mc).seq = seq ∧
    ∃ argsBuf u, f argsBuf u = .ok r t ∧ u.stackSp.toNat = argsBuf.toNat ∧ argsBuf.toNat + 336 = ctxBuf.toNat ∧
      MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧ u.readU64 (ctxBuf + 8) = mktArr ∧
      u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf := by
  svm_symexec h using [validateMatcherHeader]
  have hSp : s₁₃.stackSp = argsBuf ∧ s₆.stackSp.toNat = freshCtx.toNat := by
    subst_vars
    exact ⟨rfl, rfl⟩
  have m : MemBelowBoundOr (ctxBuf.toNat + 40) s s₁₃ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  refine ⟨hreq.1.1, hreq.1.2, hreq.2, argsBuf, s₁₃, h, by rw [hSp.1], by omega, m, ?_, ?_, ?_⟩
  all_goals svm_frame_close
private theorem matcherContextSize {k : UInt64} {len : Nat} (bound : k.toNat ≤ 8)
    (fit : 16 + k * 16 ≤ UInt64.ofNat len) : 16 + k.toNat * 16 ≤ len := by
  have amount : (16 + k * 16).toNat = 16 + k.toNat * 16 := by u64_arith
  exact amount ▸ Nat.le_trans (UInt64.le_iff_toNat_le.mp fit) (Nat.mod_le ..)

/-- Shared decomposition of compiled `handleTradeWithMatcher` under `AgaveTxBounds` + `CpiPolicyAgave`:
    drives both `handleTradeWithMatcher_pres` (`StepFacts`) and `handleTradeWithMatcher_h2b_im_enforced`! -/
private theorem handleTradeWithMatcher_core_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (k reqSeq : UInt64) (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState)
      (_hM7 : 7 ≤ metas.length),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      (∀ w : TypedWorld, w.progId = progId → w.Inv c → StepFacts w (.live .trade) c (commitTx c metas signers sPost)) ∧
      ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          extra ((fullBundle hB progId).slotPtr 3) request (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0 ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = reqSeq ∧
      MatcherSettlementIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
        ((fullBundle hB progId).dataPtr 3) args 0 settlePre sPost := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi) ACC_MEM_LO
      (fullBundle hB progId).specs (UInt64.ofNat ix.size) := (fullBundle hB progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  rw [valid.parseIxOnly_valid] at hparse
  cases hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [pubkeyIsZero]
  rw [valid.nextCursor_at (by omega)] at hcursor
  cases hcursor
  generalize (serializeTxWithCpi c metas signers ix progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by
    have hB1 := hB.1
    have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
    simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
    omega
  let dexSlot : Fin metas.length := ⟨0, by omega⟩
  let takerSlot : Fin metas.length := ⟨1, by omega⟩
  let lpSlot : Fin metas.length := ⟨3, by omega⟩
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB progId
  have canonical (i : Fin metas.length) := @nonDup_of_marker_above c metas signers ix hB progId i i.isLt b.sPre
    (fun _ _ => rfl)
  have hNd0 := canonical dexSlot h_nd_0
  have hNd1 := canonical takerSlot h_nd_1
  have hNd3 := canonical lpSlot h_nd_3
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have writable {i : Fin metas.length} (nd : b.nonDup i = true) := (b.slot_info nd).2.2.2.2.2.2.2.2.1.mp
  have hWD_w := writable hNd0 hrequireWritable
  have hW1_w := writable hNd1 hrequireWritable_1
  have hW3_w := writable hNd3 hrequireWritable_2
  have hW5_w := writable hNd5 hrequireWritable_3
  have hPid := b.lift_progId
  obtain ⟨dAcct, hdSome, hdOwn, hdSz, hdMag, hdSv⟩ :=
    b.unpack_owned_magic_slot hNd0 (by decide) (howned.trans hPid) howned_1 howned_2
  obtain ⟨p1Acct, hp1Some, hp1Own, hp1Sz, hp1Mag, hp1Sv⟩ :=
    b.unpack_owned_magic_slot hNd1 (by decide) (howned_3.trans hPid) howned_1_1 howned_2_1
  obtain ⟨p2Acct, hp2Some, hp2Own, hp2Sz, hp2Mag, hp2Sv⟩ :=
    b.unpack_owned_magic_slot hNd3 (by decide) (howned_4.trans hPid) howned_1_2 howned_2_2
  have hSzOf {i : Fin metas.length} {a : ChainAcct} {n : Nat} (old : c.accts (b.key i) = some a)
      (size : a.data.size = n) : n ≤ (b.acct i).data.size := slotAcct_eq old ▸ Nat.le_of_eq size.symm
  have hSz0 := hSzOf hdSome hdSz
  have hSz1 := hSzOf hp1Some hp1Sz
  have hSz3 := hSzOf hp2Some hp2Sz
  have hProg4Ne : b.key programSlot ≠ progId := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans hPid.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    apply matcherContextSize hk8Nat
    rw [← hI5.2.2.2.2.1]
    exact hreq_6
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← slotAcct_eq hMcSome, ← hI5.2.2.1, ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  rw [hSpLen] at hRun
  -- Middle: clock, request/context buffers, `prepMatcherOffersLoop_spec`, `cpiCallMatcher_frame`.
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC0, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup (h := hRun) rfl
  have hBefAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sBefore.mem x = b.sPre.mem x := fun x hx =>
    hBefMem x (not_or_intro (by omega) id)
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, _, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi hBefAbv hBefC0 hBefC1 hBefC3 hBefC4 hBefC5 hNd0 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (Or.inr (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', hAfterMem, hAfterStack, hNotSpl⟩ :=
    cpiCallMatcher_frame hB hk1Nat hk8Nat hMLen hPol (hPrepHdl.trans hBefHdl)
      (by omega) (by omega) (by omega) hPrepReq hPrepMem hNd3 hNd4 hNd5 hBody
  have hAfterSp : afterCpi.stackSp = ctxBuf - 256 := by rw [hCpiSp', hPrepSp, hBefSp]
  -- Tail: header validation, fresh context/args setup, settlement loop, frame lifting to `sPre`.
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hAfterSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, hStat, hSeq, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hjU : (UInt64.ofNat (j * 8)).toNat = j * 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hmb := u64_add_toNat_noWrap (a := mktArr) (b := UInt64.ofNat (j * 8)) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans (hAfterStack x (by omega) (by omega))
  have hSettleAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → settlePre.mem x = afterCpi.mem x := fun x hx =>
    hSettleStack x (not_or_intro (by omega) id)
  have hZeroToNat : (0 : UInt64).toNat = 0 := rfl
  have h5DP : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  obtain ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopMem, hImTrace⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (by omega) hk8Nat hMLen
      (by omega) (by omega) hMktHi
      (hZeroToNat ▸ by omega) (by omega)
      hSettleC1 hSettleC3 hSettleC4
      ⟨hNd0, hSz0⟩ ⟨hNd1, hSz1⟩ ⟨hNd3, hSz3⟩
      (fun j hj => by
        obtain ⟨_, _, hNdJ, _, _, hmS, hmIs, _, hmSv⟩ := hPrepMkts j (Nat.zero_le _) hj
        exact ⟨hNdJ, hSzOf hmS hmIs.2.1⟩) (fun j _ => hSettleMktArr j)
      hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have hMcEnd (x : Ptr) (hx : inSpanNat (b.dataPtr 5) (16 + k8.toUInt64.toNat * 16) x) :
      sPost.mem x = afterCpi.mem x :=
    (cleanSlotData _ (hLoopStack.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) hNd5
      (by simp +arith [contextSlot]) hMcSz hx).trans (hSettleAbv x (by
          unfold inSpanNat at hx
          omega))
  have hNon5Hdr (j : Fin metas.length) (nd : b.nonDup j = true) (ne : j.val ≠ 5) :=
    hdr_unchanged_of_memStackOr_dirtyDataSlots b (hSettleMemPre.trans_union hLoopStack) nd (by simpa using ne)
  have hNon5DataAgree (j : Fin metas.length) (sz : UInt64)
      (nd : b.nonDup j = true) (hne : j.val ≠ 5)
      (fit : sz.toNat ≤ (b.acct j).data.size) :
      AccMemUnchanged b.sPre settlePre (b.dataPtr j.val) sz := by
    exact fun _ hx => (cleanSlotData _ hSettleMemPre nd (by simpa using hne) fit hx).symm
  have hDPreEq := Dex.read_eq_of_mem_agree hdSv (hNon5DataAgree dexSlot Dex.size hNd0 (show 0 ≠ 5 by decide) hSz0)
  have hPflPre (j : Fin metas.length) (nd : b.nonDup j = true)
      (hne : j.val ≠ 5) (hSize : PflOff.size.toNat ≤ (b.acct j).data.size)
      (hv : SpanValid (b.dataPtr j.val) PflOff.size) :
      PflPres b.sPre settlePre (b.dataPtr j.val) :=
    let ⟨hHdr, hLegs⟩ := portfolioReads hv (hNon5DataAgree j _ nd hne hSize)
    PflPres.of_reads hHdr hLegs
  have hP1PreEq := hPflPre takerSlot hNd1 (show 1 ≠ 5 by omega) hSz1 hp1Sv
  have hP3PreEq := hPflPre lpSlot hNd3 (show 3 ≠ 5 by omega) hSz3 hp2Sv
  have hTotDirtyMem : MemStackOr b.sPre sPost
      (b.inDirtySlots (5 :: 0 :: 1 :: 3 :: (List.range k8.toUInt64.toNat).map (6 + ·))) :=
    (hSettleMemPre.trans_union hLoopStack).weaken fun _ hx => by
      rcases hx with ⟨i, hi, nd, hp⟩ | hData
      · exact ⟨i, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hi)), nd, hp⟩
      · obtain ⟨i, hi, nd, hp⟩ := b.inDirtyDataSlots_sub_inDirtySlots hData
        exact ⟨i, List.mem_cons.mpr (Or.inr hi), nd, hp⟩
  have hSlot5Magic : ∀ a', (commitTx c metas signers sPost).accts (b.key contextSlot) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
    intro a' hCommit5
    refine (Nat.lt_or_ge _ 4).imp id fun hGe4 => ?_
    have byte (off : Nat) (lt : off < 4) := commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
      (b.hNonDup contextSlot hNd5) hW5_w hCommit5 off (by omega)
    have four : (4 : UInt64).toNat = 4 := rfl
    have valid : SpanValid (b.dataPtr 5) 4 := ⟨by omega, by omega⟩
    refine (rb_u32_of_mem (s := afterCpi) (off := 0) (sz := 4) ?_ valid (by decide)).trans hMag
    intro off lt
    rw [byte off lt]
    apply hMcEnd
    have small : (UInt64.ofNat off).toNat = off := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    change inSpanNat (b.dataPtr 5) _ (b.dataPtr 5 + UInt64.ofNat off)
    unfold inSpanNat
    rw [u64_add_toNat_noWrap (by omega), small]
    omega
  refine ⟨k8.toUInt64, _, reqBuf, ctxBuf, sPrepCpi, afterCpi, settlePre, by omega,
    hreq_1.1, hreq_1.2, ?_, hCpiWit, hMag, hStat, hSeq, hImTrace⟩
  · intro w hProg hInv
    subst hProg
    obtain ⟨_, v, _, _, _, _, hv, hvSpec, _⟩ := id hInv
    let b := fullBundle hB w.progId
    have hNeV5 : b.key contextSlot ≠ w.vaultKey := by
      intro hEq
      rw [← hEq, hMcSome] at hv
      cases hv
      exact hNotSpl (hMcOwnEq.symm.trans hvSpec.1)
    let mktSlots : List (Fin metas.length) :=
      (List.finRange k8.toUInt64.toNat).map fun idx => ⟨6 + idx.val, by omega⟩
    refine commitTx_tradeOps_stepFacts b
      (iDex := dexSlot) (iPfl1 := takerSlot) (iPfl2 := lpSlot)
      hNd0 hNd1 hNd3 hWD_w hW1_w hW3_w
      hdSome ⟨hdOwn, hdSz, hdMag⟩ hp1Some ⟨hp1Own, hp1Sz, hp1Mag⟩ hp2Some ⟨hp2Own, hp2Sz, hp2Mag⟩
      (hNon5Hdr dexSlot hNd0 (show 0 ≠ 5 by decide))
      (hNon5Hdr takerSlot hNd1 (show 1 ≠ 5 by decide))
      (hNon5Hdr lpSlot hNd3 (show 3 ≠ 5 by decide))
      (by rwa [← hDPreEq]) (hP1PreEq.trans hP1Out) (hP3PreEq.trans hP3Out)
      (mktSlots := mktSlots) ?_ hTotDirtyMem ?_ hInv
    · intro im him
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp him
      obtain ⟨hj, _, nd, wr, a, lookup, typed, dex, valid⟩ := hPrepMkts j.val (Nat.zero_le _) j.isLt
      have distinct : 6 + j.val ≠ 5 := by omega
      refine ⟨nd, wr, ⟨a, lookup, typed, dex⟩, hNon5Hdr ⟨6 + j.val, hj⟩ nd distinct, ?_⟩
      rw [← Market.read_eq_of_mem_agree valid (hNon5DataAgree ⟨6 + j.val, hj⟩ Market.size nd distinct
        (hSzOf lookup typed.2.1))]
      exact hMktsOut j.val j.isLt
    · intro i _ hi
      simp only [List.mem_cons] at hi
      rcases hi with h5 | h0 | h1 | h3 | hm
      · have eq : i = contextSlot := Fin.ext h5
        rw [eq]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hNeV5, ⟨mcAcct, hMcSome, hMcOwnEq ▸ hProg4Ne⟩, hSlot5Magic⟩)))
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
      · obtain ⟨j, hj, eq⟩ := List.mem_map.mp hm
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (List.mem_map.mpr ⟨⟨j, List.mem_range.mp hj⟩, List.mem_finRange _, Fin.ext eq⟩))))

/-- Op 23 chain-step preservation. -/
theorem handleTradeWithMatcher_pres (w : TypedWorld) : HandlerPres w .tradeWithMatcher := by
  intro c metas signers ix hCpi sPost hB hInv hPol _hSig hRun _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, facts, _⟩ := handleTradeWithMatcher_core_spec hB hPol hRun
  obtain ⟨hd, hm, hp, auth⟩ := facts w rfl hInv
  exact ⟨hd, hm, hp, fun _ => auth rfl⟩

/-- **H2b Per-Opening-Leg Intermediate Margin Theorem** on compiled `handleTradeWithMatcher`:
    proves BOTH `mode = 0` (`PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot`)
    AND `mode = 4` (`NettedOpenImEnforced market long short args corePre corePost`)
    are enforced after each opening leg BEFORE entering the next leg `(i + 1)`. -/
theorem handleTradeWithMatcher_h2b_im_enforced
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (dex taker lp prog ctx : AccountView) (k seq : UInt64)
      (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      ((∃ extra : AccountView, cpiCallMatcher prog ctx extra lp request
          (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher prog ctx 0 0 request
          (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).status = 0 ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).seq = seq ∧
      Percolator.Verify.TypedTradeAndLiqSpecs.MatcherSettlement (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) args 0 settlePre sPost ∧
      MatcherSettlementIm (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) args 0 settlePre sPost := by
  obtain ⟨k, seq, request, args, beforeCpi, afterCpi, settlePre, _hM7, hk1, hk8, _,
    hCpiWit, hMag, hSt, hSeq, hIm⟩ :=
    handleTradeWithMatcher_core_spec hB hPol hRun
  exact ⟨(fullBundle hB progId).slotPtr 0, (fullBundle hB progId).slotPtr 1,
    (fullBundle hB progId).slotPtr 3, (fullBundle hB progId).slotPtr 4,
    (fullBundle hB progId).slotPtr 5, k, seq, request, args, beforeCpi, afterCpi, settlePre,
    hk1, hk8, hCpiWit, hMag, hSt, hSeq, hIm.toMatcherSettlement, hIm⟩
#print axioms handleTrade_pres
#print axioms handleTradeWithMatcher_pres
#print axioms handleTradeWithMatcher_h2b_im_enforced
end Op23Matcher
end Percolator.Verify.TypedTradeWire3
