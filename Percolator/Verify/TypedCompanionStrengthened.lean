import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedCompanionFixes
import Percolator.Verify.TypedCompanionSuite
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedCompanionStrengthened

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.CPI LeanSVM.Math Percolator

open TypedOracleAmmSpecs (minWord)

section Limit
open LimitMatcher

private def OrderBytes (d x : Ptr) : Prop :=
  d.toNat + 256 ≤ x.toNat ∧ x.toNat < d.toNat + 896

private theorem orderAddr {d j : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) :
    (orderPtrAt d j).toNat = d.toNat + 256 + j.toNat * 80 ∧ j.toNat < 8 := by
  have h := UInt64.lt_iff_toNat_lt.mp hj
  simp only [orderPtrAt, BookOff.ordersBase, BookOff.orderStride, MAX_ORDERS, UInt64.toNat_add,
    UInt64.toNat_mul, UInt64.reduceToNat] at h ⊢
  omega

private theorem orderIn {d j off w : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS)
    (ho : off.toNat + w.toNat ≤ 80) (hw : 0 < w.toNat) :
    (orderPtrAt d j + off).toNat + w.toNat ≤ 2 ^ 64 ∧
      ∀ x, inSpan (orderPtrAt d j + off) w x → OrderBytes d x := by
  obtain ⟨a, n⟩ := orderAddr hd hj
  have e : (orderPtrAt d j + off).toNat = d.toNat + 256 + j.toNat * 80 + off.toNat := by
    rw [UInt64.toNat_add, a, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, fun x hx => ?_⟩
  simp only [inSpan, OrderBytes] at hx ⊢
  omega

private theorem orderByte {d j off : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS)
    (ho : off.toNat < 80) (v : UInt8) : WritesWithin (OrderBytes d) (storeU8 (orderPtrAt d j) off v) :=
  (WritesWithin.storeU8 _ _ v).weaken (orderIn hd hj (w := 1) ho (by decide)).2

private theorem orderWord {d j off : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS)
    (ho : off.toNat + 8 ≤ 80) (v : UInt64) : WritesWithin (OrderBytes d) (storeU64 (orderPtrAt d j) off v) :=
  have o := orderIn hd hj (w := 8) ho (by decide)
  (WritesWithin.storeU64 _ _ v o.1).weaken o.2

private theorem guardFrame {m : SolanaM Unit} {R : UInt64 → Prop} {c : Bool} {e : UInt64}
    (h : c = true → WritesWithin R m) : WritesWithin R (SolanaM.require c e >>= fun _ => m) :=
  fun s _ t run => h (bind_require_ok run).1 s () t (bind_require_ok run).2

private theorem readFrame {α : Type} {R : UInt64 → Prop} {m : SolanaM α} [SvmPeel.PureOp m] :
    WritesWithin R m :=
  WritesWithin.of_pureM_any _ (SvmPeel.PureOp.pureM (m := m))

private theorem clearSlotFrame {d j : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64)
    (hj : j < MAX_ORDERS) : WritesWithin (OrderBytes d) (clearOrderSlot d j) := by
  have o := orderIn hd hj (off := 0) (w := 80) (by decide) (by decide)
  have zero : WritesWithin (OrderBytes d) (zeroWords (orderPtrAt d j) 0 10) :=
    (WritesWithin.zeroWords _ 0 10 o.1 (by decide)).weaken o.2
  intro s _ t h
  unfold clearOrderSlot at h
  svm_symexec +split h
  all_goals first
    | exact zero _ () _ hzero
    | apply memEqOutside_trans (zero _ () _ hzero)
      apply orderByte (off := OrdOff.ocoLink) hd hc_1.1 (by decide) OCO_NONE s ()
      exact (storeU8_ok_iff ..).mpr hs₁

private theorem clearAllFrame {d : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (i : UInt64) :
    WritesWithin (OrderBytes d) (clearAllOrdersLoop d i) := by
  induction i using clearAllOrdersLoop.induct with
  | case1 i hi ih =>
    rw [clearAllOrdersLoop, dite_eq_left hi]
    exact WritesWithin.seqRight (clearSlotFrame hd hi) ih
  | case2 i hi =>
    rw [clearAllOrdersLoop, dite_eq_right hi]
    exact WritesWithin.pure _ _

/-- The three owner operations share the same authentication and preserve all three
    pinned book keys as well as the owner key in the account header. -/
theorem limitMatcher_place_and_cancel_require_owner_signer
    {input : Ptr} {s t : SvmState} {ctx owner : AccountView} {ix : LeanSVM.ByteSlice}
    {prog : Ptr} (parsed : parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, prog) s)
    (hd : ctx.dataPtr.toNat + 896 ≤ 2 ^ 64)
    (run : handlePlaceOrder input s = .ok () t ∨ handleCancelOrder input s = .ok () t ∨
      handleCancelAll input s = .ok () t) :
    s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s owner.keyPtr = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
    (∀ x, x.toNat < ctx.dataPtr.toNat + 256 → t.mem x = s.mem x) ∧
    readPubkey t (ctx.dataPtr + BookOff.owner) = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
    readPubkey t (ctx.dataPtr + BookOff.percolatorProg) = readPubkey s (ctx.dataPtr + BookOff.percolatorProg) ∧
    readPubkey t (ctx.dataPtr + BookOff.dex) = readPubkey s (ctx.dataPtr + BookOff.dex) := by
  suffices out : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s owner.keyPtr = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
      memEqOutside t.mem s.mem (OrderBytes ctx.dataPtr) by
    have key (off : Ptr) (ho : off.toNat + 32 ≤ 256) :
        readPubkey t (ctx.dataPtr + off) = readPubkey s (ctx.dataPtr + off) := by
      have hn := u64_add_toNat_noWrap (a := ctx.dataPtr) (b := off) (by omega)
      exact readPubkey_eq_of_mem_eq_outside (by omega) out.2.2 fun x hx h => by
        simp only [inSpan, OrderBytes, UInt64.reduceToNat] at hx h
        omega
    exact ⟨out.1, out.2.1, fun x hx => out.2.2 x (fun h => absurd h.1 (Nat.not_le.mpr hx)),
      key _ (by decide), key _ (by decide), key _ (by decide)⟩
  rcases run with h | h | h
  all_goals
    first | unfold handlePlaceOrder at h | unfold handleCancelOrder at h | unfold handleCancelAll at h
    svm_symexec h
    cases parsed.symm.trans hparse
    refine ⟨by assumption, by assumption, ?_⟩
  · refine (?_ : WritesWithin (OrderBytes ctx.dataPtr) _) s () t h
    clear h
    dsimp only
    repeat' first
      | with_reducible apply WritesWithin.seqRight (clearSlotFrame hd ?_)
      | with_reducible exact WritesWithin.pure _ _
      | (with_reducible apply WritesWithin.ite) <;> intro _
      | with_reducible apply guardFrame
        intro _
      | with_reducible apply WritesWithin.seqRight (orderByte hd ?_ ?_ _)
      | with_reducible apply WritesWithin.seqRight (orderWord hd ?_ ?_ _)
      | with_reducible apply orderByte hd ?_ ?_ _
      | with_reducible apply orderWord hd ?_ ?_ _
      | with_reducible apply WritesWithin.bind readFrame
        intro _
    all_goals first | decide | assumption | simp_all
  · exact clearSlotFrame hd hreq_7 s () t h
  · exact clearAllFrame hd 0 s () t h

def ocoCommit (d q slot mid rem fill price now : UInt64) (typ : UInt8) : SolanaM Bool := do
  let order := orderPtrAt d slot
  let link ← loadU8 order OrdOff.ocoLink
  let left := rem - fill
  storeU64 order OrdOff.remainingQty left
  if left == 0 then
    storeU8 order OrdOff.active 0
    storeU8 order OrdOff.ocoLink OCO_NONE
  if typ == OrdType.twap then
    storeU64 order OrdOff.lastFillSlot now
  let sibling := link.toUInt64
  if sibling < MAX_ORDERS && sibling != slot then
    let p := orderPtrAt d sibling
    if (← loadU8 p OrdOff.active) != 0 && (← loadU64 p OrdOff.marketId) == mid then
      let qty ← loadU64 p OrdOff.remainingQty
      let dec := if fill < qty then fill else qty
      let qty' := qty - dec
      storeU64 p OrdOff.remainingQty qty'
      if qty' == 0 then
        storeU8 p OrdOff.active 0
        storeU8 p OrdOff.ocoLink OCO_NONE
        storeU8 order OrdOff.ocoLink OCO_NONE
      else if left == 0 then
        storeU8 p OrdOff.ocoLink OCO_NONE
  storeU64 d q price
  storeU64 d (q + 8) fill
  return true

private theorem noEarlyFalse {c : Prop} [Decidable c] {m : SolanaM Bool} {s t : SvmState}
    (h : (if c then pure false else m) s = .ok true t) : ¬ c ∧ m s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | h
  · exact False.elim (Bool.noConfusion ((pure_ok_iff ..).mp h).1)
  · exact h

private theorem fillDone {d q j mid now rem fill price : UInt64} {typ : UInt8} {s before t : SvmState}
    (active : s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0)
    (h : (if (fill == 0) = true then pure false else ocoCommit d q j mid rem fill price now typ) before =
      .ok true t) :
    ∃ before rem fill price typ, s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ fill ≠ 0 ∧
      ocoCommit d q j mid rem fill price now typ before = .ok true t :=
  ⟨before, rem, fill, price, typ, active, fun e => (noEarlyFalse h).1 (beq_iff_eq.mpr e), (noEarlyFalse h).2⟩

private theorem fillCommit {d o q j now : UInt64} {s t : SvmState}
    (h : tryFillOrderSlot d o q j now s = .ok true t) :
    ∃ before rem fill price typ,
      s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ fill ≠ 0 ∧
      ocoCommit d q j (s.readU64 (o + 8)) rem fill price now typ before = .ok true t := by
  unfold tryFillOrderSlot at h
  svm_peel_fast_step h
  obtain ⟨active, h⟩ := noEarlyFalse h
  replace active := fun e => active (beq_iff_eq.mpr e)
  repeat first
    | svm_peel_fast_step h
    | replace h := (noEarlyFalse h).2
  repeat' first
    | exact fillDone active h
    | exact False.elim (Bool.noConfusion ((pure_ok_iff ..).mp h).1)
    | replace h := (noEarlyFalse h).2
    | obtain ⟨_, _, _, h⟩ := step_bind h
    | obtain ⟨_, h⟩ | ⟨_, h⟩ := (do_ite_ok_iff ..).mp h

private theorem subMin (r f : UInt64) :
    (r - (if f < r then f else r)).toNat = r.toNat - min f.toNat r.toNat := by
  split <;> simp_all [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le, UInt64.le_of_lt]
  all_goals omega

/-- A successful fill reaches the actual OCO commit with a positive fill. An active,
    same-market sibling identified by the captured link loses the minimum of its
    remaining size and the published fill and becomes inactive on exhaustion. -/
theorem limitMatcher_oco_sync_reduces_sibling {d o q j now : UInt64} {s t : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (h : tryFillOrderSlot d o q j now s = .ok true t) :
    ∃ before rem fill price typ,
      ocoCommit d q j (s.readU64 (o + 8)) rem fill price now typ before = .ok true t ∧
      s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ 0 < fill.toNat ∧
      let sib := (before.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64
      let p := orderPtrAt d sib
      let r := before.readU64 (p + OrdOff.remainingQty)
      sib < MAX_ORDERS → sib ≠ j → before.readU8 (p + OrdOff.active) ≠ 0 →
        before.readU64 (p + OrdOff.marketId) = s.readU64 (o + 8) →
        t.readU64 (d + (q + 8)) = fill ∧
        (t.readU64 (p + OrdOff.remainingQty)).toNat = r.toNat - min fill.toNat r.toNat ∧
        (r ≤ fill → t.readU64 (p + OrdOff.remainingQty) = 0 ∧ t.readU8 (p + OrdOff.active) = 0) := by
  obtain ⟨u, rem, fill, price, typ, hu, hf, commit⟩ := fillCommit h
  refine ⟨u, rem, fill, price, typ, commit, hu, Nat.pos_of_ne_zero (fun hn => hf (UInt64.toNat_inj.mp hn)), ?_⟩
  dsimp only
  intro hs hn ha hm
  clear h
  unfold ocoCommit at commit
  svm_symexec +split commit
  all_goals
    generalize (u.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64 = sib at *
    obtain ⟨aJ, nJ⟩ := orderAddr hd hj
    obtain ⟨aS, nS⟩ := orderAddr hd hs
    have hne : sib.toNat ≠ j.toNat := fun e => hn (UInt64.toNat_inj.mp e)
    have sep : (orderPtrAt d sib).toNat + 80 ≤ (orderPtrAt d j).toNat ∨
        (orderPtrAt d j).toNat + 80 ≤ (orderPtrAt d sib).toNat := by omega
    have bJ : d.toNat + 256 ≤ (orderPtrAt d j).toNat ∧ (orderPtrAt d j).toNat + 80 ≤ d.toNat + 896 := by omega
    have bS : d.toNat + 256 ≤ (orderPtrAt d sib).toNat ∧ (orderPtrAt d sib).toNat + 80 ≤ d.toNat + 896 := by
      omega
    clear aJ aS nJ nS hne
    generalize orderPtrAt d j = pj at *
    generalize orderPtrAt d sib = ps at *
    first
      | exact absurd ⟨fun e => ha ((Eq.symm (by svm_frame_close)).trans e), (by svm_frame_close : _ = _).trans hm⟩ hc_2
      | let witness {st : SvmState} (_ : st.readU8 (ps + OrdOff.active) ≠ 0) := st
        have eR : (witness hc_2.1).readU64 (ps + OrdOff.remainingQty) = u.readU64 (ps + OrdOff.remainingQty) := by
          dsimp only [witness]
          svm_frame_close
        dsimp only [witness] at eR
        simp only [eR] at *
        generalize u.readU64 (ps + OrdOff.remainingQty) = r at *
        refine ⟨by svm_frame_close, ?_, fun hr => ?_⟩
        · rw [show t.readU64 (ps + OrdOff.remainingQty) = r - (if fill < r then fill else r) by svm_frame_close,
            subMin]
        · have z : r - (if fill < r then fill else r) = 0 := by
            rw [ite_eq_right (UInt64.not_lt.mpr hr), UInt64.sub_self]
          first | exact absurd z hc_3 | exact ⟨(by svm_frame_close : _ = _).trans z, by svm_frame_close⟩

end Limit

section Ewma
open EwmaOracle OracleAdapter

theorem ewmaAfterHoursPrice_exact {mark last now move maxStep premium decay horizon price : UInt64}
    {s t : SvmState} (room : 16 ≤ s.stackSp.toNat)
    (h : ewmaAfterHoursPrice mark last now move maxStep premium decay horizon s = .ok price t) :
    let mag := if premium > PREM_ZERO then premium - PREM_ZERO else PREM_ZERO - premium
    let step := mark.toNat * min mag.toNat (move * 100).toNat / POS_SCALE.toNat
    let raw := step * min (now.toNat - last.toNat) decay.toNat / horizon.toNat
    let nudge := UInt64.ofNat (min raw maxStep.toNat)
    0 < horizon.toNat ∧ price =
      if premium > PREM_ZERO then
        if mark + nudge ≤ MAX_PRICE then mark + nudge else MAX_PRICE
      else if mark > nudge + BPS_DEN then mark - nudge else BPS_DEN := by
  unfold ewmaAfterHoursPrice at h
  svm_symexec +split h
  all_goals
    have el : (if now > last then now - last else 0).toNat = now.toNat - last.toNat := by
      split <;> u64_arith
    simp only [minWord, el] at hmulDiv_2 hmulDiv_2_1
    refine ⟨hmulDiv_1_1, ?_⟩
    rw [← hmulDiv_2, ← hmulDiv_2_1, ← minWord raw maxStep, UInt64.ofNat_toNat, hret]
    simp only [hc, ↓reduceIte]

/-- The CPI builder writes the selected price at byte 1 of the 18-byte
    UpdateOracle payload and successfully invokes the signed CPI. -/
theorem ewmaOracle_updateOracle_cpi_builder
    {cfg mkt pda prog : AccountView} {price : UInt64} {bump : UInt8} {s t : SvmState}
    (h : cpiUpdateOracle cfg mkt pda prog price bump s = .ok () t) :
    ∃ buf allocated afterOpcode afterPrice beforeInstruction afterInstruction signers ready,
      stackAlloc 280 s = .ok buf allocated ∧
      storeU8 (buf + 184) 0 IxOp.updateOracle allocated = .ok () afterOpcode ∧
      storeU64 (buf + 184) 1 price afterOpcode = .ok () afterPrice ∧
      writeInstruction buf prog.keyPtr (buf + 40) 2 (buf + 184) 18 beforeInstruction =
        .ok () afterInstruction ∧
      writeEwoPdaSeeds (buf + 208) cfg.keyPtr bump afterInstruction = .ok signers ready ∧
      sysInvokeSignedC buf (buf + 72) 2 signers 1 ready = .ok 0 t ∧
      t.cpiTrace = ready.cpiTrace ++
        [decodeCpiInvocation ready.mem buf (buf + 72) 2 signers 1 ready.callerProgramId ready.txDataAllocated] := by
  unfold cpiUpdateOracle at h
  obtain ⟨buf, allocated, hAlloc, h⟩ := step_bind h
  obtain ⟨_, afterOpcode, hOp, h⟩ := step_bind h
  obtain ⟨_, afterPrice, hPrice, h⟩ := step_bind h
  iterate 6 obtain ⟨_, _, _, h⟩ := step_bind h
  obtain ⟨_, afterInstruction, hIx, h⟩ := step_bind h
  obtain ⟨signers, ready, hSeeds, h⟩ := step_bind h
  have call := CpiInvokeAuto.signedCall_of_checked h
  exact ⟨buf, allocated, afterOpcode, afterPrice, _, afterInstruction, signers, ready,
    hAlloc, hOp, hPrice, hIx, hSeeds, call.run, call.trace⟩

def CrankReturn (cfg mkt pda prog : AccountView) (next curSlot : UInt64)
    (bump : UInt8) (t : SvmState) : Prop :=
  ∃ beforeCpi afterCpi afterPrice afterSlot,
    cpiUpdateOracle cfg mkt pda prog next bump beforeCpi = .ok () afterCpi ∧
    storeU64 cfg.dataPtr EwoOff.ewmaPrice next afterCpi = .ok () afterPrice ∧
    storeU64 cfg.dataPtr EwoOff.lastCrankSlot curSlot afterPrice = .ok () afterSlot ∧
    (t = afterSlot ∨ storeU8 cfg.dataPtr EwoOff.state STATE_TERMINATED afterSlot = .ok () t)

def LiveCrankPrice (d m mark last now move maxStep rawP : UInt64)
    (empty confOk : Bool) (ready : SvmState) (next : UInt64) : Prop :=
  let prem := ready.readU64 (m + MktOff.premiumEwma)
  if rawP > 0 && confOk then
    next = computeSettleStepU64 mark (if rawP < BPS_DEN then BPS_DEN else rawP) maxStep empty
  else if empty then next = mark
  else if prem == 0 || prem == PREM_ZERO then next = mark
  else ∃ after, ewmaAfterHoursPrice mark last now move maxStep prem
    (ready.readU64 (d + EwoOff.decaySlots)) (ready.readU64 (d + EwoOff.markHorizonSlots))
    ready = .ok next after

/-- The compiled crank passes the computed step to the Core CPI builder and persists that
    price. The fallback reads the two time parameters from the config at the fallback. -/
theorem ewmaOracle_crank_binds_horizon_and_cpi_price
    {input : Ptr} {s t : SvmState} (h : EwmaOracle.handleCrank input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (mkt live pda prog : AccountView) (now : UInt64) (ts : UInt64)
      (clockState boundState : SvmState) (maxStep next : UInt64),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok live s ∧
      AccountView.nextCursor live s = .ok pda s ∧
      AccountView.nextCursor pda s = .ok prog s ∧
      getClockSlotAndTs s = .ok (now, ts) clockState ∧
      let d := cfg.dataPtr
      let m := AccountView.dataPtr mkt
      let mark := clockState.readU64 (m + MktOff.markPrice)
      let last := clockState.readU64 (m + MktOff.lastOracleSlot)
      let move := clockState.readU64 (m + MktOff.maxMoveBps)
      let empty := clockState.readU64 (m + MktOff.oiLong) == 0 &&
        clockState.readU64 (m + MktOff.oiShort) == 0 &&
        clockState.readU64 (m + MktOff.rawBasisLong) == 0 &&
        clockState.readU64 (m + MktOff.rawBasisShort) == 0
      mulDiv64 mark (if now == last + 1 && move > 1 then move >>> 1 else move)
        BPS_DEN clockState = .ok maxStep boundState ∧
      CrankReturn cfg mkt pda prog next now (boundState.readU8 (d + EwoOff.pdaBump)) t ∧
      (if s.readU8 (d + EwoOff.state) == STATE_SETTLING then
        next = computeSettleStepU64 mark (boundState.readU64 (d + EwoOff.settledPrice)) maxStep empty
      else
        ∃ rawP rawC feedState ready confOk,
          parseOracleFeed live (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner) (d + EwoOff.liveFeedId)
            (boundState.readU8 (d + EwoOff.feedKind))
            ((boundState.readU8 (d + EwoOff.flags) &&& FLAG_PIN_LIVE_FID) != 0)
            true (boundState.readU64 (d + EwoOff.maxFeedAge)) now ts boundState =
              .ok (rawP, rawC) feedState ∧
          (if rawP > 0 then do
            let maxC ← mulDiv64 rawP (boundState.readU64 (d + EwoOff.maxConfBps)) BPS_DEN
            return decide (rawC ≤ maxC)
          else pure false : SolanaM Bool) feedState = .ok confOk ready ∧
          ((rawP > 0 && confOk) || !empty) = true ∧
          LiveCrankPrice d m mark last now move maxStep rawP empty confOk ready next) := by
  unfold EwmaOracle.handleCrank at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hparse, h⟩ := step_parseIxOnly h
  svm_symexec h
  obtain ⟨⟨now, ts⟩, clockState, hc, h⟩ := step_bind h
  svm_symexec h 7
  obtain ⟨maxStep, boundState, hb, h⟩ := step_bind h
  svm_symexec h
  have finish {st : SvmState} {next : UInt64} (h : (cpiUpdateOracle cfg mkt ewoPda percProg next
      (boundState.readU8 (cfg.dataPtr + EwoOff.pdaBump)) >>= fun _ =>
      storeU64 cfg.dataPtr EwoOff.ewmaPrice next >>= fun _ =>
      storeU64 cfg.dataPtr EwoOff.lastCrankSlot now) st = .ok () t) :
      CrankReturn cfg mkt ewoPda percProg next now (boundState.readU8 (cfg.dataPtr + EwoOff.pdaBump)) t := by
    obtain ⟨_, s1, h1, h⟩ := step_bind h
    obtain ⟨_, s2, h2, h⟩ := step_bind h
    exact ⟨st, s1, s2, t, h1, h2, h, Or.inl rfl⟩
  refine ⟨n, cfg, ix, progId, mkt, liveFeed, ewoPda, percProg, now, ts, clockState, boundState, maxStep, ?_⟩
  by_cases hs : (s.readU8 (cfg.dataPtr + EwoOff.state) == STATE_SETTLING) = true
  · rw [ite_eq_left hs] at h
    svm_symexec h
    obtain ⟨_, s1, h1, h⟩ := step_bind h
    obtain ⟨_, s2, h2, h⟩ := step_bind h
    obtain ⟨_, s3, h3, h⟩ := step_bind h
    refine ⟨_, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hc, hb, ⟨_, s1, s2, s3, h1, h2, h3, ?_⟩, ?_⟩
    · rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr h
      · exact Or.inl ((pure_ok_iff ..).mp h).2
    · simp only [hs, ↓reduceIte]
  · rw [ite_eq_right hs] at h
    svm_symexec h
    obtain ⟨⟨rawP, rawC⟩, feedState, hf, h⟩ := step_bind h
    dsimp only at h
    by_cases hp : rawP > 0
    rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at h
    obtain ⟨maxC, ready, hm, h⟩ := step_bind h
    have hConf : (if rawP > 0 then do
          let maxC ← mulDiv64 rawP (boundState.readU64 (cfg.dataPtr + EwoOff.maxConfBps)) BPS_DEN
          return decide (rawC ≤ maxC)
        else pure false : SolanaM Bool) feedState = .ok (decide (rawC ≤ maxC)) ready := by
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      exact (bind_ok_iff ..).mpr ⟨maxC, ready, hm, rfl⟩
    have h := step_pure h
    generalize decide (rawC ≤ maxC) = confOk at hConf h
    obtain ⟨hDead, h⟩ := step_require h
    rotate_left
    rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at h
    obtain ⟨ready, hr⟩ : ∃ r, feedState = r := ⟨_, rfl⟩
    have hConf : (if rawP > 0 then do
          let maxC ← mulDiv64 rawP (boundState.readU64 (cfg.dataPtr + EwoOff.maxConfBps)) BPS_DEN
          return decide (rawC ≤ maxC)
        else pure false : SolanaM Bool) feedState = .ok false ready := by
      rw [ite_eq_right_of_eq_false _ _ (eq_false hp), hr]
      rfl
    rw [hr] at h
    have h := step_pure h
    generalize false = confOk at hConf h
    obtain ⟨hDead, h⟩ := step_require h
    all_goals
      suffices ∃ next, CrankReturn cfg mkt ewoPda percProg next now
          (boundState.readU8 (cfg.dataPtr + EwoOff.pdaBump)) t ∧ LiveCrankPrice cfg.dataPtr (AccountView.dataPtr mkt)
          _ _ now _ maxStep rawP _ confOk ready next by
        obtain ⟨next, ret, price⟩ := this
        exact ⟨next, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hc, hb, ret, by
          rw [ite_eq_right hs]
          exact ⟨rawP, rawC, feedState, ready, confOk, hf, hConf, hDead, price⟩⟩
      unfold LiveCrankPrice
      split at h <;> rename_i live
      · simp only [live, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true] at h ⊢
        exact ⟨_, finish (step_pure h), rfl⟩
      rw [Bool.not_eq_true] at live
      split at h <;> rename_i he
      · simp only [live, he, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true] at h ⊢
        exact ⟨_, finish (step_pure h), rfl⟩
      rw [Bool.not_eq_true] at he
      simp only [live, he, ↓reduceIte, Bool.not_false, Bool.and_self, Bool.false_eq_true] at h ⊢
      have h := step_loadU64 h
      split at h <;> rename_i hz
      · simpa using (step_require (step_pure h)).1
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      svm_symexec h 2
      obtain ⟨first, intermediate, hFirst, h⟩ := step_bind h
      obtain ⟨raw, after, hRaw, h⟩ := step_bind h
      rw [← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
      obtain ⟨next, nextState, hNext, h⟩ := step_bind h
      refine ⟨next, finish (step_require h).2, nextState, ?_⟩
      unfold ewmaAfterHoursPrice
      exact (bind_ok_iff ..).mpr ⟨first, intermediate, hFirst, (bind_ok_iff ..).mpr ⟨raw, after, hRaw, hNext⟩⟩

def copyKeys (d : Ptr) : List (UInt64 × Ptr) → SolanaM Unit
  | [] => pure ()
  | (off, src) :: rest => do
    pubkeyCopy (d + off) src
    copyKeys d rest

def keySources (perc mkt live settle : AccountView) : List (UInt64 × Ptr) :=
  [(EwoOff.percProg, perc.keyPtr), (EwoOff.market, mkt.keyPtr),
    (EwoOff.liveFeed, live.keyPtr), (EwoOff.liveFeedOwner, live.ownerPtr),
    (EwoOff.settleFeed, settle.keyPtr), (EwoOff.settleFeedOwner, settle.ownerPtr)]

def SafeKeys (d : Ptr) (keys : List (UInt64 × Ptr)) : Prop :=
  ∀ off src, (off, src) ∈ keys → src.toNat + 32 ≤ 2 ^ 64 ∧
    (src.toNat + 32 ≤ d.toNat ∨ d.toNat + 368 ≤ src.toNat)

def initWords (d age conf horizon expiry lo hi settleAge settleConf mark now decay : UInt64) :
    SolanaM Unit := do
  storeU64 d EwoOff.maxFeedAge age
  storeU64 d EwoOff.maxConfBps conf
  storeU64 d EwoOff.markHorizonSlots horizon
  storeU64 d EwoOff.expirySlot expiry
  storeU64 d EwoOff.minSettlePrice lo
  storeU64 d EwoOff.maxSettlePrice hi
  storeU64 d EwoOff.settleMaxAge settleAge
  storeU64 d EwoOff.settleMaxConfBps settleConf
  storeU64 d EwoOff.ewmaPrice mark
  storeU64 d EwoOff.settledPrice 0
  storeU64 d EwoOff.lastCrankSlot now
  storeU64 d EwoOff.decaySlots decay

/-- The recorded CPI argument is also the final EWMA price field on both crank paths. -/
theorem ewmaOracle_crank_readback {cfg mkt pda prog : AccountView}
    {next curSlot : UInt64} {bump : UInt8} {t : SvmState}
    (hd : cfg.dataPtr.toNat + 368 ≤ 2 ^ 64)
    (h : CrankReturn cfg mkt pda prog next curSlot bump t) :
    t.readU64 (cfg.dataPtr + EwoOff.ewmaPrice) = next ∧
    t.readU64 (cfg.dataPtr + EwoOff.lastCrankSlot) = curSlot := by
  obtain ⟨_, _, _, _, _, hw, hc, he⟩ := h
  svm_symexec hw
  svm_symexec hc
  rcases he with rfl | he
  all_goals try svm_symexec he
  all_goals exact ⟨by svm_frame_close, by svm_frame_close⟩

private def writeEwmaConfig (d age conf horizon expiry lo hi sa sc mark now decay : UInt64)
    (flags bump mode kind settleKind : UInt8) (perc mkt live settle : AccountView) : SolanaM Unit := do
  storeU32 d EwoOff.magic MAGIC_EWMA_ORACLE
  storeU8 d EwoOff.state STATE_LIVE
  storeU8 d EwoOff.pdaBump bump
  storeU8 d EwoOff.feedKind kind
  storeU8 d EwoOff.settleFeedKind settleKind
  storeU8 d EwoOff.flags flags
  storeU8 d EwoOff.mode mode
  pubkeyCopy (d + EwoOff.percProg) perc.keyPtr
  pubkeyCopy (d + EwoOff.market) mkt.keyPtr
  pubkeyCopy (d + EwoOff.liveFeed) live.keyPtr
  pubkeyCopy (d + EwoOff.liveFeedOwner) live.ownerPtr
  pubkeyCopy (d + EwoOff.settleFeed) settle.keyPtr
  pubkeyCopy (d + EwoOff.settleFeedOwner) settle.ownerPtr
  initWords d age conf horizon expiry lo hi sa sc mark now decay

private theorem copyRead {d off src : Ptr} {a b : SvmState} (hd : d.toNat + 368 ≤ 2 ^ 64)
    (ho : off.toNat + 32 ≤ 368) (fs : src.toNat + 32 ≤ 2 ^ 64 ∧ (src.toNat + 32 ≤ d.toNat ∨ d.toNat + 368 ≤ src.toNat))
    (h : pubkeyCopy (d + off) src a = .ok () b) : b = writePubkey a (d + off) (readPubkey a src) := by
  have e : (d + off).toNat = d.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  exact (pubkeyCopy_ok_iff _ _ _ _ (show _ ∨ _ by omega) (by omega) fs.1).mp h

private theorem skipIf {c : Prop} [Decidable c] {g1 g2 : Bool} {e1 e2 : UInt64} {f : SolanaM Unit}
    {s t : SvmState} (h : (if c then SolanaM.require g1 e1 >>= fun _ => SolanaM.require g2 e2 >>= fun _ => f
      else f) s = .ok () t) : f s = .ok () t := by
  split at h
  · exact (step_require (step_require h).2).2
  · exact h

private theorem initWordsOut {d age conf horizon expiry lo hi sa sc mark now decay : UInt64} {s t : SvmState}
    (hd : d.toNat + 368 ≤ 2 ^ 64) (h : initWords d age conf horizon expiry lo hi sa sc mark now decay s = .ok () t) :
    t.readU64 (d + EwoOff.markHorizonSlots) = horizon ∧ t.readU64 (d + EwoOff.expirySlot) = expiry ∧
      t.readU64 (d + EwoOff.decaySlots) = decay ∧
      ∀ off : UInt64, off.toNat + 32 ≤ 272 → readPubkey t (d + off) = readPubkey s (d + off) := by
  unfold initWords at h
  svm_symexec h
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, fun off ho => by svm_frame_close⟩

private theorem initTail {d age conf horizon expiry lo hi sa sc mark now decay : UInt64}
    {flags bump mode kind settleKind : UInt8} {perc mkt live settle : AccountView} {s t : SvmState}
    (h : writeEwmaConfig d age conf horizon expiry lo hi sa sc mark now decay flags bump mode kind settleKind
      perc mkt live settle s = .ok () t) :
    ∃ keyState wordState, copyKeys d (keySources perc mkt live settle) keyState = .ok () wordState ∧
      initWords d age conf horizon expiry lo hi sa sc mark now decay wordState = .ok () t ∧
      (d.toNat + 368 ≤ 2 ^ 64 → t.readU64 (d + EwoOff.markHorizonSlots) = horizon ∧
        t.readU64 (d + EwoOff.expirySlot) = expiry ∧ t.readU64 (d + EwoOff.decaySlots) = decay ∧
        (SafeKeys d (keySources perc mkt live settle) →
          ∀ k ∈ keySources perc mkt live settle, readPubkey t (d + k.1) = readPubkey keyState k.2)) := by
  unfold writeEwmaConfig at h
  svm_symexec h
  refine ⟨s₇, s₁₃, ?_, h, fun hd => ?_⟩
  · simp only [keySources, copyKeys, bind_ok_iff]
    exact ⟨_, _, hcopy, _, _, hcopy_1, _, _, hcopy_2, _, _, hcopy_3, _, _, hcopy_4, _, _, hcopy_5, rfl⟩
  obtain ⟨w1, w2, w3, wk⟩ := initWordsOut hd h
  refine ⟨w1, w2, w3, fun safe k hk => ?_⟩
  replace hcopy := copyRead hd (by decide) (safe EwoOff.percProg _ (by simp [keySources])) hcopy
  replace hcopy_1 := copyRead hd (by decide) (safe EwoOff.market _ (by simp [keySources])) hcopy_1
  replace hcopy_2 := copyRead hd (by decide) (safe EwoOff.liveFeed _ (by simp [keySources])) hcopy_2
  replace hcopy_3 := copyRead hd (by decide) (safe EwoOff.liveFeedOwner _ (by simp [keySources])) hcopy_3
  replace hcopy_4 := copyRead hd (by decide) (safe EwoOff.settleFeed _ (by simp [keySources])) hcopy_4
  replace hcopy_5 := copyRead hd (by decide) (safe EwoOff.settleFeedOwner _ (by simp [keySources])) hcopy_5
  have := safe _ _ hk
  clear safe hF₈ hF₉ hF₁₀ hF₁₁ hF₁₂ hF₁₃ hframe h
  simp only [keySources, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  all_goals exact (wk _ (by decide)).trans (Eq.trans (by svm_frame_close) (by svm_frame_close))

/-- Initialization checks the exact EV budget against the Core market configuration,
    caches the decay from fundingCfg, and writes the instruction horizon and expiry.
    Core's maxMoveBps is the budget input and remains a Core market field. -/
theorem ewmaOracle_init_binds_evBudget_and_state
    {input : Ptr} {s t : SvmState} (h : handleInitEwmaOracle input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (pda perc mkt live settle : AccountView) (marketState : SvmState),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok pda s ∧
      AccountView.nextCursor pda s = .ok perc s ∧
      AccountView.nextCursor perc s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok live s ∧
      verifyEwoPda cfg pda (s.readU8 (ix.ptr + 1)) progId s = .ok () marketState ∧
      (if n ≥ 6 then AccountView.nextCursor live marketState = .ok settle marketState else settle = live) ∧
      let d := cfg.dataPtr
      let m := mkt.dataPtr
      let cfgFunding := marketState.readU64 (m + MktOff.fundingCfg)
      let decay := (cfgFunding >>> 48) &&& 0xFFFF
      let move := marketState.readU64 (m + MktOff.maxMoveBps)
      let horizon := s.readU64 (ix.ptr + 24)
      let expiry := s.readU64 (ix.ptr + 32)
      evBudgetOkU64 move ((cfgFunding >>> 32) &&& 0xFFFF) decay
        (marketState.readU64 (m + MktOff.tradeFeeBps)) horizon = true ∧
      readPubkey marketState (m + MktOff.oracleAuth) = readPubkey marketState pda.keyPtr ∧
      ∃ keyState wordState now,
        copyKeys d (keySources perc mkt live settle) keyState = .ok () wordState ∧
        initWords d (s.readU64 (ix.ptr + 8)) (s.readU64 (ix.ptr + 16)) horizon expiry
          (s.readU64 (ix.ptr + 40)) (s.readU64 (ix.ptr + 48)) (s.readU64 (ix.ptr + 56))
          (s.readU64 (ix.ptr + 64)) (marketState.readU64 (m + MktOff.markPrice)) now decay
          wordState = .ok () t ∧
        (d.toNat + 368 ≤ 2 ^ 64 →
          t.readU64 (d + EwoOff.markHorizonSlots) = horizon ∧
          t.readU64 (d + EwoOff.expirySlot) = expiry ∧ t.readU64 (d + EwoOff.decaySlots) = decay ∧
          (SafeKeys d (keySources perc mkt live settle) →
            ∀ k ∈ keySources perc mkt live settle, readPubkey t (d + k.1) = readPubkey keyState k.2)) := by
  unfold handleInitEwmaOracle at h
  simp (config := { zeta := false }) only [← initWords.eq_1, ← writeEwmaConfig.eq_1] at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hp, h⟩ := step_parseIxOnly h
  svm_symexec h
  obtain ⟨_, marketState, hVerified, h⟩ := step_bind h
  svm_symexec h
  replace h := skipIf h
  svm_symexec +split h
  all_goals
    obtain ⟨⟨now, _⟩, _, -, h⟩ := step_bind h
    svm_symexec +split h
  all_goals
    obtain ⟨ks, ws, hk, hw, out⟩ := initTail h
    refine ⟨n, cfg, ix, progId, ewoPda, percProg, mkt, liveFeed, _, marketState, hp, hcursor, hcursor_1,
      hcursor_2, hcursor_3, hVerified, ?_, hreq_22, hreq_16, ks, ws, now, hk, hw, out⟩
    split <;> first | exact hcursor_4 | exact absurd ‹n ≥ 6› ‹¬n ≥ 6› | rfl

end Ewma

private theorem minGt (a b : UInt64) : (if a > b then b else a).toNat = min a.toNat b.toNat :=
  (minWord b a).trans (Nat.min_comm _ _)

private theorem subOrOne (m d : UInt64) : (if m > d then m - d else 1).toNat = max 1 (m.toNat - d.toNat) := by
  split <;> simp_all [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le, UInt64.le_of_lt]
  all_goals omega

section Matcher
open Matcher

/-- The runtime spread for an offer, before adding the impact term. -/
def matcherLegSpread (mode side : UInt8) (buy sell : UInt64) : UInt64 :=
  if offerIsBuying mode side then buy else sell

/-- The exact price written by an accepted leg, with unsigned flooring as in the program. -/
def matcherLegPrice (mode side : UInt8) (requested mark maxMove maxFill impact buy sell : UInt64) :
    Nat :=
  let qty := (cappedFill requested maxFill).toNat
  let rawBps := (matcherLegSpread mode side buy sell).toNat + qty * impact.toNat / POS_SCALE.toNat
  let delta := mark.toNat * min rawBps maxMove.toNat / BPS_DEN.toNat
  if offerIsBuying mode side then mark.toNat + delta else max 1 (mark.toNat - delta)

def ExactLeg (s t : SvmState) (d ix j nAllowed maxFill buy sell : UInt64) : Prop :=
  let o := ix + 32 + j * 48
  let mid := s.readU64 (o + 8)
  let qty := s.readU64 (o + 16)
  let mark := s.readU64 (o + 32)
  let move := s.readU64 (o + 40)
  let impact := s.readU64 (d + PropOff.impactBps)
  checkMarketAllowedLoop d mid 0 nAllowed s = .ok () s ∧
  (∃ a, a < nAllowed ∧ mid = s.readU64 (d + (PropOff.allowedMarkets + a * 8))) ∧
  (t.readU64 (d + (PropOff.quotesBase + j * 16))).toNat =
    matcherLegPrice (s.readU8 (o + 0)) (s.readU8 (o + 1)) qty mark move maxFill impact buy sell

/-- The allowlist loop is read-only, and it succeeds on any state agreeing on the allowlist. -/
private theorem allowedLoop {d mid i count : UInt64} {s t u : SvmState}
    (hw : ∀ j, j < count → s.readU64 (d + (PropOff.allowedMarkets + j * 8)) =
      u.readU64 (d + (PropOff.allowedMarkets + j * 8)))
    (h : checkMarketAllowedLoop d mid i count s = .ok () t) :
    t = s ∧ checkMarketAllowedLoop d mid i count u = .ok () u ∧
      ∃ a, a < count ∧ mid = u.readU64 (d + (PropOff.allowedMarkets + a * 8)) := by
  induction i using checkMarketAllowedLoop.induct count with
  | case1 i hi ih =>
    rw [checkMarketAllowedLoop, dite_eq_left hi] at h
    replace h := step_loadU64 h
    rw [hw i hi] at h
    have run : checkMarketAllowedLoop d mid i count u = (if (u.readU64 (d + (PropOff.allowedMarkets + i * 8)) ==
        mid) = true then pure () else checkMarketAllowedLoop d mid (i + 1) count) u := by
      rw [checkMarketAllowedLoop, dite_eq_left hi]
      rfl
    rw [run]
    by_cases he : (u.readU64 (d + (PropOff.allowedMarkets + i * 8)) == mid) = true
    · rw [ite_eq_left he] at h ⊢
      exact ⟨((pure_ok_iff ..).mp h).2, rfl, i, hi, (beq_iff_eq.mp he).symm⟩
    · rw [ite_eq_right he] at h ⊢
      exact ih h
  | case2 i hi =>
    rw [checkMarketAllowedLoop, dite_eq_right hi] at h
    exact False.elim (do_fail_ne_ok _ _ _ _ h)

private theorem exactQuoteLoop {d ix buy sell maxFill count i k : UInt64} {origin s t : SvmState}
    (hd : d.toNat + 272 ≤ 2 ^ 64) (ha : STACK_MEM_HI.toNat ≤ d.toNat) (hk : k.toNat ≤ 8) (hc : count.toNat ≤ 8)
    (hl : 16 * (k.toNat - i.toNat) ≤ s.stackSp.toNat) (hh : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (sep : ∀ j : UInt64, j < k → STACK_MEM_HI.toNat ≤ (ix + 32 + j * 48).toNat ∧
      (ix + 32 + j * 48).toNat + 48 ≤ 2 ^ 64 ∧
      ((ix + 32 + j * 48).toNat + 48 ≤ d.toNat ∨ d.toNat + 272 ≤ (ix + 32 + j * 48).toNat))
    (prior : MemBelowBoundOr STACK_MEM_HI.toNat origin s
      (fun x => d.toNat + 16 ≤ x.toNat ∧ x.toNat < d.toNat + 16 + k.toNat * 16))
    (h : quoteBatchOffersLoop d ix buy sell maxFill count i k s = .ok () t) :
    MemBelowBoundOr STACK_MEM_HI.toNat s t
      (fun x => d.toNat + 16 + i.toNat * 16 ≤ x.toNat ∧ x.toNat < d.toNat + 16 + k.toNat * 16) ∧
      ∀ j, i ≤ j → j < k → ExactLeg origin t d ix j count maxFill buy sell := by
  induction i using quoteBatchOffersLoop.induct ix k generalizing s t with
  | case1 i hi ih =>
    rw [quoteBatchOffersLoop, dite_eq_left hi] at h
    have hin := UInt64.lt_iff_toNat_lt.mp hi
    have hinc := LoopAuto.idx_succ_toNat hi
    have m16 : (i * 16).toNat = i.toNat * 16 := MathAuto.toNat_mul_eq (show i.toNat * 16 < 2 ^ 64 by omega)
    svm_symexec +split h
    all_goals
      have room := hstack.1
      obtain ⟨ihF, ihL⟩ := ih (by omega) (Nat.le_trans hframe.spLe hh) (by svm_frame_close) h
      refine ⟨by svm_frame_close, fun j hij hjk => ?_⟩
      by_cases hj : j = i
      · subst hj
        have eqs : ∀ off : UInt64, off.toNat + 8 ≤ 48 →
            origin.readU64 (ix + 32 + j * 48 + off) = s.readU64 (ix + 32 + j * 48 + off) ∧
              origin.readU8 (ix + 32 + j * 48 + off) = s.readU8 (ix + 32 + j * 48 + off) := by
          have := sep j hi
          exact fun off hoff => ⟨by svm_frame_close, by svm_frame_close⟩
        obtain ⟨-, run, allowed⟩ := allowedLoop (u := origin) (fun a ha => by
          have := UInt64.lt_iff_toNat_lt.mp ha
          have : (a * 8).toNat = a.toNat * 8 := MathAuto.toNat_mul_eq (show a.toNat * 8 < 2 ^ 64 by omega)
          svm_frame_close) hcheckMarketAllowedLoop
        unfold ExactLeg
        simp (disch := decide) only [eqs, show origin.readU64 (d + PropOff.impactBps) =
          s.readU64 (d + PropOff.impactBps) by svm_frame_close]
        refine ⟨run, allowed, ?_⟩
        rw [show t.readU64 (d + (PropOff.quotesBase + j * 16)) =
          s₃.readU64 (d + (PropOff.quotesBase + j * 16)) by svm_frame_close, hs₃, readU64_writeU64_same']
        simp only [matcherLegPrice, matcherLegSpread, ← hmulDiv_2, ← MathAuto.toNat_add_eq hadd]
        rw [← minGt, ← hmulDiv_2_1]
        simp only [hc_1, ↓reduceIte, Bool.false_eq_true]
        first | exact MathAuto.toNat_add_eq hadd_1 | exact subOrOne _ _
      · have hle := UInt64.le_iff_toNat_le.mp hij
        have hne : j.toNat ≠ i.toNat := fun e => hj (UInt64.toNat_inj.mp e)
        exact ihL j (UInt64.le_iff_toNat_le.mpr (by omega)) hjk
  | case2 i hi =>
    rw [quoteBatchOffersLoop, dite_eq_right hi] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    refine ⟨fun _ _ => rfl, fun j hij hjk => absurd (UInt64.lt_of_le_of_lt hij hjk) hi⟩

/-- The two limbs of the executable notional accumulator, interpreted as a natural. -/
def matcherNotional (n : Notional) : Nat := n.hi.toNat * 2 ^ 64 + n.lo.toNat

private theorem notionalHighStep (n : Notional) (qty mark : UInt64) (hp : mark ≤ MAX_PRICE) :
    (n.addProduct qty mark).hi.toNat ≤ n.hi.toNat + 1_000_000_000_001 := by
  have hm : mark.toNat ≤ 1_000_000_000_000 := UInt64.le_iff_toNat_le.mp hp
  have prod := Nat.mul_le_mul (Nat.le_of_lt qty.toNat_lt) hm
  have wide : (Core.Kernels.mulHi64 qty mark).toNat ≤ 1_000_000_000_000 := by
    rw [Core.Kernels.Specs.mulHi64_spec]
    exact (Nat.div_le_iff_le_mul (by decide)).2 (by omega)
  have carry : (if n.lo + qty * mark < n.lo then (1 : UInt64) else 0).toNat ≤ 1 := by
    split <;> decide
  change (n.hi + Core.Kernels.mulHi64 qty mark + (if n.lo + qty * mark < n.lo then 1 else 0)).toNat ≤ _
  rw [UInt64.toNat_add, UInt64.toNat_add]
  omega

private theorem scanHigh {ix i k maxFill : UInt64} {b a outB outA : Notional} {s : SvmState}
    (h : scanBatchNotionals ix i k maxFill b a s = .ok (outB, outA) s) :
    outB.hi.toNat ≤ b.hi.toNat + (k.toNat - i.toNat) * 1_000_000_000_001 ∧
    outA.hi.toNat ≤ a.hi.toNat + (k.toNat - i.toNat) * 1_000_000_000_001 := by
  induction i, b, a using scanBatchNotionals.induct ix k maxFill with
  | case1 i b a hi ih1 ih2 =>
    rw [scanBatchNotionals, dite_eq_left hi] at h
    have inc := LoopAuto.idx_succ_toNat hi
    have il := UInt64.lt_iff_toNat_lt.mp hi
    svm_symexec +split h
    all_goals
      have nb := notionalHighStep b (cappedFill (s.readU64 (ix + 32 + i * 48 + 16)) maxFill) _ hreq
      have na := notionalHighStep a (cappedFill (s.readU64 (ix + 32 + i * 48 + 16)) maxFill) _ hreq
    · obtain ⟨hb, ha⟩ := ih1 _ _ h
      omega
    · obtain ⟨hb, ha⟩ := ih2 _ _ h
      omega
  | case2 i b a hi =>
    rw [scanBatchNotionals, dite_eq_right hi] at h
    obtain ⟨⟨⟩, -⟩ := (pure_ok_iff ..).mp h
    omega

private theorem scanFits {ix k maxFill : UInt64} {outB outA : Notional} {s : SvmState} (hk : k.toNat ≤ 8)
    (h : scanBatchNotionals ix 0 k maxFill ⟨0, 0⟩ ⟨0, 0⟩ s = .ok (outB, outA) s) :
    matcherNotional outB * 5000 < 2 ^ 128 ∧ matcherNotional outA * 5000 < 2 ^ 128 := by
  have hs := scanHigh h
  have := outB.lo.toNat_lt
  have := outA.lo.toNat_lt
  unfold matcherNotional
  change _ ≤ 0 + (k.toNat - 0) * _ ∧ _ ≤ 0 + (k.toNat - 0) * _ at hs
  omega

private theorem notionalZero (a : Notional) :
    (a.hi ||| a.lo) == 0 ↔ matcherNotional a = 0 := by
  simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_or, show (0 : UInt64).toNat = 0 from rfl,
    Nat.or_eq_zero_iff, matcherNotional]
  omega

/-- A positive batch: the smaller side keeps half the spread, the larger side gets the search. -/
private theorem spreadSides {half : UInt64} {lo hi : Notional} (hh : half.toNat ≤ 10000)
    (pos : 0 < matcherNotional lo) (le : matcherNotional lo ≤ matcherNotional hi)
    (fit : matcherNotional hi * 5000 < 2 ^ 128) :
    (half - half / 2).toNat = half.toNat - notionalDiscountNat half.toNat (matcherNotional lo) (matcherNotional lo) ∧
    (half - searchDiscount hi (lo.scale (half / 2)) (half / 2) 0 4096).toNat =
      half.toNat - notionalDiscountNat half.toNat (matcherNotional lo) (matcherNotional hi) := by
  have search : (searchDiscount hi (lo.scale (half / 2)) (half / 2) 0 4096).toNat =
      half.toNat / 2 * matcherNotional lo / matcherNotional hi :=
    TypedCompanionFixes.matcher_searchDiscount_exact hi lo half (Nat.lt_of_lt_of_le pos le) le hh fit
  have hd : half.toNat / 2 * matcherNotional lo / matcherNotional hi ≤ half.toNat / 2 :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ le) (Nat.le_of_eq (Nat.mul_comm _ _)))
  have h2 : (half / 2).toNat = half.toNat / 2 := rfl
  unfold notionalDiscountNat
  rw [MathAuto.toNat_sub_eq (by omega), MathAuto.toNat_sub_eq (by omega), search, h2, Nat.mul_div_cancel _ pos]
  exact ⟨rfl, rfl⟩

private theorem batchSpreadExact (half : UInt64) (buy sell : Notional) (side : Bool)
    (hh : half.toNat ≤ 10000) (hb : matcherNotional buy * 5000 < 2 ^ 128)
    (hs : matcherNotional sell * 5000 < 2 ^ 128) :
    let sideTotal := if side then matcherNotional buy else matcherNotional sell
    let discount := notionalDiscountNat half.toNat (min (matcherNotional buy) (matcherNotional sell)) sideTotal
    let actual := if side then (batchHalfSpreads half buy sell).1 else (batchHalfSpreads half buy sell).2
    actual.toNat = half.toNat - discount ∧ discount ≤ half.toNat / 2 ∧
      discount * sideTotal ≤ (half.toNat / 2) * min (matcherNotional buy) (matcherNotional sell) := by
  have bounds := TypedCompanionFixes.matcher_notional_weighted_discount_bound
    (matcherNotional buy) (matcherNotional sell) half.toNat side
  refine ⟨?_, bounds.1, bounds.2.2⟩
  unfold batchHalfSpreads
  by_cases hzero : (((buy.hi ||| buy.lo) == 0) || ((sell.hi ||| sell.lo) == 0)) = true
  · rw [ite_eq_left hzero]
    simp only [Bool.or_eq_true, notionalZero] at hzero
    rcases hzero with hz | hz <;> cases side <;> simp [hz, notionalDiscountNat]
  · rw [ite_eq_right hzero]
    simp only [Bool.or_eq_true, notionalZero, not_or] at hzero
    by_cases hc : buy.le sell = true
    · have hle : matcherNotional buy ≤ matcherNotional sell := (TypedCompanionFixes.notional_compare ..).mp hc
      have P := spreadSides hh (Nat.pos_of_ne_zero hzero.1) hle hs
      rw [ite_eq_left hc, Nat.min_eq_left hle]
      cases side <;> first | exact P.1 | exact P.2
    · have hle : matcherNotional sell ≤ matcherNotional buy :=
        Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hc ((TypedCompanionFixes.notional_compare ..).mpr h)))
      have P := spreadSides hh (Nat.pos_of_ne_zero hzero.2) hle hb
      rw [ite_eq_right hc, Nat.min_eq_right hle]
      cases side <;> first | exact P.1 | exact P.2

/-- On a successful compiled quote, every offer passes the executable allowlist check
    and its stored price uses the exact half-spread selected for that side of the batch. -/
theorem matcher_match_binds_allowed_and_notional_spread
    {input : Ptr} {s t : SvmState} {n : UInt64} {ctx : AccountView}
    {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (parsed : parseIxOnly input s = .ok (n, ctx, ix, prog) s)
    (hd : ctx.dataPtr.toNat + 272 ≤ 2 ^ 64)
    (ha : STACK_MEM_HI.toNat ≤ ctx.dataPtr.toNat)
    (hlo : 128 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ixNW : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      (ix.ptr + 32 + j * 48).toNat + 48 ≤ 2 ^ 64)
    (ixSeparate : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      ∀ x : UInt64, (ix.ptr + 32 + j * 48).toNat ≤ x.toNat →
        x.toNat < (ix.ptr + 32 + j * 48).toNat + 48 →
        STACK_MEM_HI.toNat ≤ x.toNat ∧
          (x.toNat < ctx.dataPtr.toNat ∨ ctx.dataPtr.toNat + 272 ≤ x.toNat))
    (h : handlePropAmmQuote input s = .ok () t) :
    let d := ctx.dataPtr
    let k := (s.readU8 (ix.ptr + 1)).toUInt64
    let count := (s.readU8 (d + PropOff.allowedCount)).toUInt64
    let half := s.readU64 (d + PropOff.halfSpreadBps)
    let maxFill := s.readU64 (d + PropOff.maxFillQty)
    ∃ buy sell,
      ((k = 1 ∧ (buy, sell) = (half, half)) ∨
        (k ≠ 1 ∧ ∃ b a, scanBatchNotionals ix.ptr 0 k maxFill ⟨0, 0⟩ ⟨0, 0⟩ s = .ok (b, a) s ∧
          (buy, sell) = batchHalfSpreads half b a ∧
          (∀ side : Bool,
              let total := if side then matcherNotional b else matcherNotional a
              let discount := notionalDiscountNat half.toNat (min (matcherNotional b) (matcherNotional a)) total
              (if side then buy else sell).toNat = half.toNat - discount ∧
              discount ≤ half.toNat / 2 ∧
              discount * total ≤ (half.toNat / 2) * min (matcherNotional b) (matcherNotional a)))) ∧
      ∀ j, j < k → ExactLeg s t d ix.ptr j count maxFill buy sell := by
  have sep : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      STACK_MEM_HI.toNat ≤ (ix.ptr + 32 + j * 48).toNat ∧ (ix.ptr + 32 + j * 48).toNat + 48 ≤ 2 ^ 64 ∧
      ((ix.ptr + 32 + j * 48).toNat + 48 ≤ ctx.dataPtr.toNat ∨
        ctx.dataPtr.toNat + 272 ≤ (ix.ptr + 32 + j * 48).toNat) := fun j hj => by
    have nw := ixNW j hj
    have e := UInt64.toNat_ofNat_of_lt' (n := (ix.ptr + 32 + j * 48).toNat + 47) (show _ < 2 ^ 64 by omega)
    obtain ⟨lo, s1⟩ := ixSeparate j hj _ (Nat.le_refl _) (by omega)
    obtain ⟨_, s2⟩ := ixSeparate j hj (UInt64.ofNat ((ix.ptr + 32 + j * 48).toNat + 47)) (by omega) (by omega)
    rw [e] at s2
    omega
  unfold handlePropAmmQuote at h
  svm_symexec +split h
  all_goals
    cases parsed.symm.trans hparse
    have hkn : (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_6.1.2
    obtain ⟨_, q, hq, h⟩ := step_bind h
    have h0 : (0 : UInt64).toNat = 0 := rfl
    svm_symexec h
    obtain ⟨-, legs⟩ := exactQuoteLoop hd ha hkn (UInt64.le_iff_toNat_le.mp hreq_7.2)
      (by omega) hhi sep (fun _ _ => rfl) hq
    dsimp only
    first
      | refine ⟨_, _, Or.inl ⟨hc, rfl⟩, fun j hj => ?_⟩
      | refine ⟨_, _, Or.inr ⟨hc, _, _, hscanBatchNotionals, Prod.eta _, fun side => batchSpreadExact _ _ _ side
          (UInt64.le_iff_toNat_le.mp hreq_8) (scanFits hkn hscanBatchNotionals).1
          (scanFits hkn hscanBatchNotionals).2⟩, fun j hj => ?_⟩
    have leg := legs j (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hj
    have := UInt64.lt_iff_toNat_lt.mp hj
    have m16 : (j * 16).toNat = j.toNat * 16 := MathAuto.toNat_mul_eq (show j.toNat * 16 < 2 ^ 64 by omega)
    unfold ExactLeg at leg ⊢
    rw [show t.readU64 (ctx.dataPtr + (PropOff.quotesBase + j * 16)) =
      q.readU64 (ctx.dataPtr + (PropOff.quotesBase + j * 16)) by svm_frame_close]
    exact leg

end Matcher

section Amm
open OracleAmmMatcher OracleAdapter TypedOracleAmmSpecs

private theorem ammAllow {d mid i count index : UInt64} {s : SvmState}
    (hbound : index < count) (h : findAmmMarketSlotLoop d mid i count s = .ok index s)
    (countBound : count ≤ MAX_LEGS) :
    s.readU64 (d + (AmmOff.allowedMarkets + index * 8)) = mid := by
  induction i using findAmmMarketSlotLoop.induct count with
  | case1 i hi ih =>
    rw [findAmmMarketSlotLoop, dite_eq_left hi] at h
    svm_symexec +split h
    · exact hret ▸ hc
    · exact ih h
  | case2 i hi =>
    rw [findAmmMarketSlotLoop, dite_eq_right hi] at h
    obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp h
    exact absurd (UInt64.lt_of_lt_of_le hbound countBound) (UInt64.lt_irrefl _)

/-- Oracle AMM admits one allowlisted market per quote. The increasing branch enforces
    pause, inventory and configured utilization limits. The reducing branch decreases
    inventory and uses the executable close-mode authorization. The execution-price band
    for increasing trades is the Core offer's maxMove band in modes 0 and 4. -/
theorem oracleAmm_match_enforces_paused_allowed_and_caps
    {input : Ptr} {s t : SvmState} (h : handleOracleAmmQuote input s = .ok () t) :
    ∃ (ctx feed ply : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr) (index : UInt64),
      parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feed, ply, ix, prog) s ∧
      let d := ctx.dataPtr
      let o := ix.ptr + 32
      let mid := s.readU64 (o + 8)
      let mark := s.readU64 (o + 32)
      let move := s.readU64 (o + 40)
      let qty := s.readU64 (o + 16)
      let count := (s.readU8 (d + AmmOff.allowedCount)).toUInt64
      let slot := d + AmmOff.slotsBase + index * AmmOff.slotStride
      (s.readU8 (ix.ptr + 1)).toUInt64 = 1 ∧
      index < count ∧ s.readU64 (d + (AmmOff.allowedMarkets + index * 8)) = mid ∧
      AmmRiskCaps d slot ply.dataPtr feed mid qty mark count (s.readU8 (o + 0))
        (s.readU8 (o + 1)) (s.readU8 (o + 2)) s ∧
      (d.toNat + 32 ≤ 2 ^ 64 → ∃ afterConfidence,
        TypedCompanionSuite.AmmFeedAccepted slot feed afterConfidence ∧
        TypedCompanionSuite.AmmQuoteBounds d slot ply.dataPtr mid qty mark move
          (s.readU8 (o + 0)) (s.readU8 (o + 1)) s t afterConfidence) := by
  unfold handleOracleAmmQuote at h
  svm_symexec h
  obtain ⟨index, hi, h⟩ := (do_bind_pure_ok_iff (pure_findAmmMarketSlotLoop _ _ _ _) ..).mp h
  svm_symexec h
  refine ⟨ctx, feedAcc, lpPfl, ix, progId, index, hparse, hreq_5, hreq_8, ammAllow hreq_8 hi hreq_7.2,
    ?_, fun span => TypedCompanionSuite.oracleAmm_nonReducing_clamp_exact span hreq_6.2 h⟩
  exact (quoteBody_risk_and_header h).1

end Amm

end Percolator.Verify.TypedCompanionStrengthened
