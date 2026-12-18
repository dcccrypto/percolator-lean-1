/-
  Percolator.Verify.PromiseCoreCranksFwd
  Forward existence (G3) of the compiled Core leg cranks `Op 10` (`RefreshLeg`), `Op 13` (`ClearDeadLeg`) and
  `Op 17` (`ClaimResolved`), over ANY chain and `LocalTxSetup` of the three crank accounts (DEX, market, portfolio,
  all writable). Every premise is a fact about chain account bytes, the instruction bytes or the signer policy.
  Each conclusion is an `ExitStep` of `Core.dispatch` plus the records of the COMMITTED chain.

  ## 1. Shared crank kit
  * `CrankWire`: the premises of the common account prefix as facts about the CHAIN account bytes (owners, sizes,
    magics, DEX links, and leg slot `i` being the first active slot of the market). No premise mentions an
    `SvmState`.
  * `wire`: under `CrankWire` the serialized input has the typed layout (`PFrame`), decodes to the chain records
    (`Ctx`), finds slot `i`, and passes `unpack`, the owner and magic checks and both DEX-link checks (`Wired`).
  * `Post`, `Post.release`: the typed post-state of a run and its transport across `freeLegIfEmpty`.
  * `Post.exit`: a successful handler run with a `Post` is an `ExitStep` of `Core.dispatch`, and the COMMITTED
    chain decodes to the `Post` records (`Landed`).

  ## 2. `Op 13` (`ClearDeadLeg`)
  * `closeLong` / `closeShort`: `closeSingleLegSide` SUCCEEDS on a side with zero open interest, in an active or a
    wind-down market, and only moves the side's raw basis and ADL factor (`deadLong`, `deadShort`).
  * `op13_clearDeadLeg_constructive`: a settled OPEN leg (`side ≠ FLAT`, `rawBasis > 0`, `posPnl = 0`, `entryK` at
    the side index) whose side has zero open interest is cleared. `Core.dispatch` returns `.ok`, the transaction
    is an `ExitStep`, and on the COMMITTED chain the market is `clearedMkt` (one active leg fewer), the header
    has the leg's whole lock back in capital (`closedHdr`) and the leg slot is zeroed.
  Scope: the handler rejects a flat leg, so the leg is open. Its side must have ZERO open interest (`oiOf = 0`),
  in an active or a wind-down market. On an active market `closeSingleLegSide` admits `oiOf = 0` OR a zero
  `legCloseCap`, and only the `oiOf = 0` branch is proved. The zero-cap branch with open interest left, a wind-down
  side with open interest left, and an unsettled leg are NOT proved.

  ## 3. `Op 10` (`RefreshLeg`), `Op 17` (`ClaimResolved`) and witnesses
  * `op10_refreshLeg_constructive`: a settled leg (`posPnl = 0`, `entryK` at the side index when open) of an
    active or wind-down market is refreshed. The header margins are re-derived (`syncHdr`) and the committed leg
    is `released (syncLeg ...)`: a leg that is NOT releasable keeps `syncLeg` (`lastRefreshSlot = slot`, new
    margins), a releasable flat leg is zeroed.
    Scope: the ONE-byte instruction. The two-byte form (explicit flag `0`, bankrupt probe `2`) is NOT proved.
  * `op17_claimResolved_constructive`: a flat winner (`side = FLAT`, `rawBasis = 0`, `posPnl > 0`) of a resolved
    market is paid: `capital` gains exactly `resolvedPayout`, the committed leg is `released` of the leg with
    `posPnl := 0`. Scope (`ClaimFits`): the payout is funded and fits, and STRICTLY
    `L₀.posPnl.toNat < M₀.totalPosPnl.toNat`, so the aggregate `totalPosPnl` stays positive and the final dust
    sweep is a no-op. The claim with `posPnl = totalPosPnl` (which runs the sweep) is NOT proved.
  * `refresh_witness`, `clear_witness`, `claim_witness`: all premises hold together on concrete chains.
-/
import Percolator.Verify.PromiseCoreKernelFwd
import Percolator.Verify.PromiseCoreWindDownFwd
import LeanSVM.Verify.ConstructiveExitAuto
import LeanSVM.Verify.WitnessAuto

namespace Percolator.Verify.PromiseCoreCranksFwd

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ExecAuto Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps TxForward ConstructiveChainAuto ConstructiveExitAuto
open Percolator.Verify.PromiseCoreKernelFwd
open Percolator.Verify.TypedChainComposition (route)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route witPolicy wk wb)

/-! ## 1. Shared crank kit -/
/-- The private `checkDexMarketPortfolio` of `Percolator.Core.TradeAndLiqOps`, as a term and as an unfold step. -/
local elab "ta_priv% " id:ident : term => pure (Lean.mkConst (Lean.mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
  (`Percolator.Core.TradeAndLiqOps ++ id.getId)))
local elab "unfold_check" : tactic => Lean.Elab.Tactic.liftMetaTactic1 fun g => do
  return some (← Lean.Meta.unfoldTarget g (Lean.mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
    `Percolator.Core.TradeAndLiqOps.checkDexMarketPortfolio))

/-- The accounts of a leg crank: DEX, market, portfolio, all writable. No signer is listed. -/
def crankMetas (dex mkt pfl : Pubkey) : List TxAccMeta := [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩]

/-! Wire syntax over the ambient keys `dex mkt pfl` and chain `ch`: the meta list, a slot-bound proof, the account
and data pointers of slot `i`, and (below) the chain records `M₀`, `H₀`, `L₀` of the market, header and leg `i`. -/
set_option hygiene false in
scoped notation "M₃" => crankMetas dex mkt pfl
scoped macro "slot!" : term => `(by simp [crankMetas])
scoped notation "ptr" S:max i:max => TxSlotBundle.slotPtr (LocalTxSetup.slots S) i
scoped notation "dat" S:max i:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) i)

variable {ch : Chain} {signers : List Pubkey} {ix : ByteArray} {pid dex mkt pfl : Pubkey}

/-- Records decoded from the chain account bytes. -/
abbrev dexOf (ch : Chain) (k : Pubkey) : Dex := Dex.readBytes (ch.acctOrEmpty k).data
abbrev mktOf (ch : Chain) (k : Pubkey) : Market := Market.readBytes (ch.acctOrEmpty k).data
abbrev hdrOf (ch : Chain) (k : Pubkey) : PortfolioHeader := PortfolioHeader.readBytes (ch.acctOrEmpty k).data
abbrev legOf (ch : Chain) (k : Pubkey) (j : Nat) : Leg := legLayout.readBytes (svm_codec Leg) (ch.acctOrEmpty k).data j

/-- Chain premises of the crank prefix: the three accounts are program-owned with exact sizes and magics, the
    market and portfolio link to the DEX, and slot `i` is the FIRST active leg slot of this market (its stored
    market key is `mkt`). -/
structure CrankWire (ch : Chain) (pid dex mkt pfl : Pubkey) (i : UInt64) : Prop where
  own : ∀ k ∈ [dex, mkt, pfl], (ch.acctOrEmpty k).owner = pid
  size : (ch.acctOrEmpty dex).data.size = Dex.size.toNat ∧ (ch.acctOrEmpty mkt).data.size = Market.size.toNat ∧
    (ch.acctOrEmpty pfl).data.size = PflOff.size.toNat
  magic : (dexOf ch dex).magic = MAGIC_DEX ∧ (mktOf ch mkt).magic = MAGIC_MARKET ∧
    (hdrOf ch pfl).magic = MAGIC_PORTFOLIO
  link : (mktOf ch mkt).dex = dex ∧ (hdrOf ch pfl).dex = dex ∧ (legOf ch pfl i.toNat).market = mkt
  slot : i.toNat < 8
  hit : (legOf ch pfl i.toNat).active ≠ 0 ∧ (legOf ch pfl i.toNat).marketId = (mktOf ch mkt).marketId
  first : ∀ j < i.toNat, ¬ ((legOf ch pfl j).active ≠ 0 ∧ (legOf ch pfl j).marketId = (mktOf ch mkt).marketId)

/-- State-level facts of the serialized input derived from `CrankWire`: the typed layout, the decoded records,
    the leg lookup, the market key, the data sizes, and the four prefix steps as run equations. -/
structure Wired (S : LocalTxSetup ch M₃ signers ix pid) (i : UInt64) : Prop where
  pf : PFrame (dat S 0) (dat S 1) (dat S 2)
  ctx : Ctx S.slots.sPre S.slots.sPre (dat S 0) (dat S 1) (dat S 2) (legPtrAt (dat S 2) i) (dexOf ch dex)
    (mktOf ch mkt) (hdrOf ch pfl) (legOf ch pfl i.toNat)
  hit : LegMatch S.slots.sPre (dat S 2) (mktOf ch mkt).marketId i
  first : ∀ j : UInt64, j.toNat < i.toNat → ¬ LegMatch S.slots.sPre (dat S 2) (mktOf ch mkt).marketId j
  key : SpanValid (AccountView.keyPtr (ptr S 1)) 32 ∧ readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 1)) = mkt
  fit : Dex.size.toNat ≤ (S.slots.acct ⟨0, slot!⟩).data.size ∧ Market.size.toNat ≤ (S.slots.acct ⟨1, slot!⟩).data.size ∧
    PflOff.size.toNat ≤ (S.slots.acct ⟨2, slot!⟩).data.size
  up : ∀ {β : Type} (f : _ → SolanaM β), (DexMarketPortfolioAccs.unpack ACC_MEM_LO >>= f) S.slots.sPre =
    f (ptr S 0, ptr S 1, ptr S 2, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre
  chk : ∀ {β : Type} (f : Unit → SolanaM β), ((ta_priv% checkDexMarketPortfolio) (ptr S 0) (ptr S 1) (ptr S 2)
    S.slots.progIdPtr >>= f) S.slots.sPre = f () S.slots.sPre
  rq1 : ∀ {β : Type} (f : Unit → SolanaM β), (Market.require_dex (dat S 1) (AccountView.keyPtr (ptr S 0))
    PErr.dexMismatch >>= f) S.slots.sPre = f () S.slots.sPre
  rq2 : ∀ {β : Type} (f : Unit → SolanaM β), (PortfolioHeader.require_dex (dat S 2) (AccountView.keyPtr (ptr S 0))
    PErr.dexMismatch >>= f) S.slots.sPre = f () S.slots.sPre

/-- `CrankWire` gives `Wired` on any `LocalTxSetup` of the three accounts. -/
theorem wire (S : LocalTxSetup ch M₃ signers ix pid) {i : UInt64} (w : CrankWire ch pid dex mkt pfl i) : Wired S i := by
  obtain ⟨own, size, magic, link, slot, hit, first⟩ := w
  have hp := fwd_unpack3 S.slots PErr.aliasedAccounts (Nat.le_refl 3) (fun _ _ => rfl)
  have f₀ := S.facts 0 slot!
  have f₁ := S.facts 1 slot!
  have f₂ := S.facts 2 slot!
  have a₀ := S.acct_eq ⟨0, slot!⟩ dex
  have a₁ := S.acct_eq ⟨1, slot!⟩ mkt
  have a₂ := S.acct_eq ⟨2, slot!⟩ pfl
  have w₀ := f₀.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)
  have w₁ := f₁.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl)
  have w₂ := f₂.writable_ne (S.metaWritable ⟨2, slot!⟩ rfl)
  have o₀ := f₀.owned ((congrArg ChainAcct.owner a₀).trans (own dex (by simp)))
  have o₁ := f₁.owned ((congrArg ChainAcct.owner a₁).trans (own mkt (by simp)))
  have o₂ := f₂.owned ((congrArg ChainAcct.owner a₂).trans (own pfl (by simp)))
  have z₀ := (congrArg (·.data.size) a₀).trans size.1
  have z₁ := (congrArg (·.data.size) a₁).trans size.2.1
  have z₂ := (congrArg (·.data.size) a₂).trans size.2.2
  have l₀ := (f₀.dataLen.trans (congrArg UInt64.ofNat z₀)).trans (UInt64.ofNat_toNat ..)
  have l₁ := (f₁.dataLen.trans (congrArg UInt64.ofNat z₁)).trans (UInt64.ofNat_toNat ..)
  have l₂ := (f₂.dataLen.trans (congrArg UInt64.ofNat z₂)).trans (UInt64.ofNat_toNat ..)
  have rd := (f₀.readStruct (svm_codec Dex) (Nat.le_of_eq z₀.symm)).trans
    (congrArg Dex.readBytes (congrArg ChainAcct.data a₀))
  have rm := (f₁.readStruct (svm_codec Market) (Nat.le_of_eq z₁.symm)).trans
    (congrArg Market.readBytes (congrArg ChainAcct.data a₁))
  have rh := (f₂.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) (Nat.le_of_eq z₂.symm))).trans
    (congrArg PortfolioHeader.readBytes (congrArg ChainAcct.data a₂))
  have tot := Nat.le_trans (show legLayout.totalSize ≤ PflOff.size.toNat by decide +kernel) (Nat.le_of_eq z₂.symm)
  have lg : ∀ j : UInt64, j.toNat < 8 → Leg.read S.slots.sPre (legPtrAt (dat S 2) j) = legOf ch pfl j.toNat := by
    intro j hj
    have h := S.readArray ⟨2, slot!⟩ legLayout (svm_codec Leg) tot (by decide) hj
    rw [legLayout_ptr] at h
    exact h.trans (congrArg (legLayout.readBytes (svm_codec Leg) · j.toNat) (congrArg ChainAcct.data a₂))
  have g₀ : S.slots.sPre.readU32 (dat S 0) = MAGIC_DEX :=
    u64_add_0 (dat S 0) ▸ (congrArg Dex.magic rd).trans magic.1
  have g₁ : S.slots.sPre.readU32 (dat S 1) = MAGIC_MARKET :=
    u64_add_0 (dat S 1) ▸ (congrArg Market.magic rm).trans magic.2.1
  have g₂ : S.slots.sPre.readU32 (dat S 2) = MAGIC_PORTFOLIO :=
    u64_add_0 (dat S 2) ▸ (congrArg PortfolioHeader.magic rh).trans magic.2.2
  have k1 : readPubkey S.slots.sPre ((dat S 1) + Market.dexOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 0)) :=
    (congrArg Market.dex rm).trans (link.1.trans f₀.key.symm)
  have k2 : readPubkey S.slots.sPre ((dat S 2) + PortfolioHeader.dexOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 0)) :=
    (congrArg PortfolioHeader.dex rh).trans (link.2.1.trans f₀.key.symm)
  have chk : ∃ t, (ta_priv% checkDexMarketPortfolio) (ptr S 0) (ptr S 1) (ptr S 2) S.slots.progIdPtr
      S.slots.sPre = .ok () t ∧ t = S.slots.sPre := by
    unfold_check
    iterate 7 svm_fwd_step
  obtain ⟨_, chk, e⟩ := chk
  subst e
  have dj := fun (i j : Fin (M₃).length) (ne : i ≠ j) (wi wj : UInt64)
      (hi : wi.toNat ≤ (S.slots.acct i).data.size) (hj : wj.toNat ≤ (S.slots.acct j).data.size) =>
    (u64_add_0 (dat S i.val) ▸ u64_add_0 (dat S j.val) ▸ S.dataDisjoint ne (oi := 0) (oj := 0) (wi := wi) (wj := wj)
      (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans hi (Nat.le_add_right _ _)))
      (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans hj (Nat.le_add_right _ _))) :
      spansDisjoint (dat S i.val) wi (dat S j.val) wj)
  have e₀ := Nat.le_of_eq z₀.symm
  have e₁ := Nat.le_of_eq z₁.symm
  have e₂ := Nat.le_of_eq z₂.symm
  have f : PFrame (dat S 0) (dat S 1) (dat S 2) := ⟨f₀.spanValid (w := Dex.size) e₀,
    f₁.spanValid (w := Market.size) e₁, f₂.spanValid (w := PflOff.size) e₂,
    dj ⟨0, slot!⟩ ⟨1, slot!⟩ (fun e => by cases e) _ _ e₀ e₁, dj ⟨0, slot!⟩ ⟨2, slot!⟩ (fun e => by cases e) _ _ e₀ e₂,
    dj ⟨1, slot!⟩ ⟨2, slot!⟩ (fun e => by cases e) _ _ e₁ e₂⟩
  refine ⟨f, ⟨rd, rm, rh, lg i slot, MemStackOr.refl _ _⟩, ?_, ?_, ⟨f₁.keySpan, f₁.key⟩,
    ⟨e₀, e₁, e₂⟩, fun f => ?_, fun _ => bindRun chk, fun _ => bindRun ((Market.require_dex_ok_iff ..).mpr ⟨k1, rfl⟩),
    fun _ => bindRun ((PortfolioHeader.require_dex_ok_iff ..).mpr ⟨k2, rfl⟩)⟩
  · unfold LegMatch
    rw [lg i slot]
    exact hit
  · intro j hj h
    unfold LegMatch at h
    rw [lg j (by omega)] at h
    exact first j.toNat hj h
  · unfold DexMarketPortfolioAccs.unpack
    exact (bindRun (bindRun hp.run)).trans rfl

/-- Typed post-state of a crank run `s0 → t`: only the three account data spans (and the stack) are written, and
    the DEX, market, header and leg `i` decode to the given records. -/
structure Post (d m p i : UInt64) (s0 t : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  mem : MemStackOr s0 t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x)
  rd : Dex.read t d = D
  rm : Market.read t m = M
  rh : PortfolioHeader.read t p = H
  rl : Leg.read t (legPtrAt p i) = L
open Classical in
/-- The leg slot after `freeLegIfEmpty`: zeroed when releasable, else unchanged. -/
noncomputable def released (L : Leg) : Leg := if releasable L then zeroLeg else L
/-- The typed context of the kernel layer is a `Post`. -/
theorem Post.ofCtx {d m p i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) {s0 t : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 t d m p (legPtrAt p i) D M H L) : Post d m p i s0 t D M H L :=
  ⟨c.w.weaken fun _ => wall_sub pf hi, c.rd, c.rm, c.rh, c.rl⟩
/-- `freeLegIfEmpty` keeps a `Post`, replacing the leg by `released`. -/
theorem Post.release {d m p i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) {s0 s t : SvmState} {D : Dex}
    {M : Market} {H : PortfolioHeader} {L : Leg} (q : Post d m p i s0 s D M H L) (rel : ReleaseEffect p i s t) :
    Post d m p i s0 t D M H (released L) := by
  obtain ⟨-, rh, rd, rm⟩ := legSlotFrame pf hi (wholeLegWrites rel.memory)
  have w : MemStackOr s t (inSpan (legPtrAt p i) Leg.size) := fun x hx => rel.memory x fun k => hx (.inr k)
  refine ⟨q.mem.trans_same (w.weaken fun _ k => .inr (.inr (leg_in_pfl pf hi k))), rd.trans q.rd, rm.trans q.rm,
    rh.trans q.rh, ?_⟩
  unfold released
  split
  · exact rel.clear (q.rl ▸ ‹_›)
  · exact (congrArg (Leg.read · _) (rel.keep (q.rl ▸ ‹_›))).trans q.rl
/-- The committed chain decodes to the given records. -/
def Landed (ch : Chain) (dex mkt pfl : Pubkey) (i : UInt64) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) :
    Prop := dexOf ch dex = D ∧ mktOf ch mkt = M ∧ hdrOf ch pfl = H ∧ legOf ch pfl i.toNat = L
/-- **Exit.** A successful routed run with a `Post` is an `ExitStep` of compiled `Core.dispatch` on the three
    accounts, and the committed chain decodes to the `Post` records. -/
theorem Post.exit {P : AgavePolicy} (S : LocalTxSetup ch M₃ signers ix pid) (signed : P.Signed signers) {i : UInt64}
    (hi : i.toNat < 8) (wd : Wired S i) (len : 0 < ix.size) {t : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (run : route (byteArrayRead ix 0) ACC_MEM_LO S.slots.sPre = .ok () t)
    (q : Post (dat S 0) (dat S 1) (dat S 2) i S.slots.sPre t D M H L) :
    ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩] t ∧
      Landed (commitTx ch M₃ signers t) dex mkt pfl i D M H L := by
  have runD := (dispatch_route S len).trans run
  have p : ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩] t :=
    ⟨constructive_local_step S signed runD (q.mem.weaken fun x hx => hx.elim
      (S.dataFootprint (i := ⟨0, slot!⟩) (by simp) wd.fit.1 x) fun hx => hx.elim
      (S.dataFootprint (i := ⟨1, slot!⟩) (by simp) wd.fit.2.1 x)
      (S.dataFootprint (i := ⟨2, slot!⟩) (by simp) wd.fit.2.2 x)) (by svm_slots_writable), runD⟩
  obtain ⟨a₀, l₀, r₀⟩ := p.readStruct (S.metaWritable ⟨0, slot!⟩ rfl) dex (svm_codec Dex) wd.fit.1
  obtain ⟨a₁, l₁, r₁⟩ := p.readStruct (S.metaWritable ⟨1, slot!⟩ rfl) mkt (svm_codec Market) wd.fit.2.1
  obtain ⟨a₂, l₂, r₂⟩ := p.readStruct (S.metaWritable ⟨2, slot!⟩ rfl) pfl (svm_codec PortfolioHeader)
    (Nat.le_trans (by decide) wd.fit.2.2)
  obtain ⟨a₃, l₃, r₃⟩ := p.readArray (S.metaWritable ⟨2, slot!⟩ rfl) pfl legLayout (svm_codec Leg)
    (Nat.le_trans (show legLayout.totalSize ≤ PflOff.size.toNat by decide +kernel) wd.fit.2.2) (by decide)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Dex.readBytes (congrArg ChainAcct.data (acctOrEmpty_of_lookup l₀))).trans (r₀.trans q.rd)
  · exact (congrArg Market.readBytes (congrArg ChainAcct.data (acctOrEmpty_of_lookup l₁))).trans
      (r₁.trans q.rm)
  · exact (congrArg PortfolioHeader.readBytes (congrArg ChainAcct.data (acctOrEmpty_of_lookup l₂))).trans
      (r₂.trans q.rh)
  · exact (congrArg (legLayout.readBytes (svm_codec Leg) · i.toNat)
      (congrArg ChainAcct.data (acctOrEmpty_of_lookup l₃))).trans
      ((r₃ i.toNat hi).trans ((congrArg (Leg.read t) (legLayout_ptr _ i)).trans q.rl))

set_option hygiene false in
scoped notation "M₀" => mktOf ch mkt
set_option hygiene false in
scoped notation "H₀" => hdrOf ch pfl
set_option hygiene false in
scoped notation "L₀" => legOf ch pfl (UInt64.toNat i)

/-! ## 2. `Op 13` (`ClearDeadLeg`) -/
open LeanSVM.Verify.MathSpecs

variable {i : UInt64}

set_option hygiene false in
/-- A raw market store, stepped as the typed setter `t` it is (with stack tracking, as `kt`). -/
local macro "kw " t:term : tactic => `(tactic| (
  refine seqT (m := $t) rfl rfl fun _ _ h sp => ?_
  ktail))
set_option hygiene false in
/-- A checked subtraction `a - b` with `le : b ≤ a` (with stack tracking). -/
local macro "ksub " le:term : tactic => `(tactic| (
  refine seqT (checkedSub64_succeeds _ _ _ _ (UInt64.le_iff_toNat_le.mp $le)) rfl fun _ _ h sp => ?_
  ktail))
/-- ADL factor stored for a side whose open interest is zero: `ADL_ONE` once no raw basis is left, else `0`. -/
def deadAdl (r : UInt64) : UInt64 := if r = 0 then ADL_ONE else 0
/-- Market after a dead LONG / SHORT leg of raw basis `rawB` leaves its side. -/
def deadLong (M : Market) (rawB : UInt64) : Market :=
  { M with rawBasisLong := M.rawBasisLong - rawB, adlLong := deadAdl (M.rawBasisLong - rawB) }
def deadShort (M : Market) (rawB : UInt64) : Market :=
  { M with rawBasisShort := M.rawBasisShort - rawB, adlShort := deadAdl (M.rawBasisShort - rawB) }
/-- `legCloseCap` against zero open interest SUCCEEDS and writes only its own stack. -/
theorem cap0_fwd (rawB raw : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ r t, legCloseCap rawB 0 raw s = .ok r t ∧ StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  suffices h : ∃ r t, legCloseCap rawB 0 raw s = .ok r t from
    let ⟨r, t, run⟩ := h
    ⟨r, t, run, (legCloseCap_spec room run).2.1, (legCloseCap_spec room run).2.2.1⟩
  unfold legCloseCap
  split
  · exact ⟨_, _, rfl⟩
  split
  · exact ⟨_, _, rfl⟩
  rename_i nz _
  obtain ⟨q, t, h, -⟩ := mulDiv64_succeeds_full rawB 0 raw s (by simpa using nz) (by simp [floorMulDiv]) room
  exact ⟨q, t, h⟩
/-- `deriveAdlU64` at zero open interest SUCCEEDS with `deadAdl` and writes only its own stack. -/
theorem adl0_fwd (raw : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ r t, deriveAdlU64 0 raw s = .ok r t ∧ r = deadAdl raw ∧ StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  suffices h : ∃ r t, deriveAdlU64 0 raw s = .ok r t from
    let ⟨r, t, run⟩ := h
    ⟨r, t, run, UInt64.toNat_inj.mp ((deriveAdlU64_spec room run).1.trans (by
      by_cases z : raw = 0
      all_goals simp [deadAdl, z, c_adl_one])), (deriveAdlU64_spec room run).2.2.1,
      (deriveAdlU64_spec room run).2.2.2.1⟩
  unfold deriveAdlU64
  split
  · exact ⟨_, _, rfl⟩
  rename_i nz
  obtain ⟨q, t, h, -⟩ := mulDiv64_succeeds_full ADL_ONE 0 raw s (fun e => nz (by simp [e])) (by simp [floorMulDiv])
    room
  exact ⟨q, t, h⟩

set_option hygiene false in
/-- `closeSingleLegSide` on a side with zero open interest, both statuses. The three typed market setters of the
    side are the parameters. Uses the ambient `c`, `room`, `dead`, `le`, `eo`, `er`. -/
local macro "close_side " setOi:term:max setRaw:term:max setAdl:term:max : tactic => `(tactic| (
  obtain ⟨v, sp0⟩ : ∃ v, s.stackSp = v := ⟨_, rfl⟩
  unfold closeSingleLegSide
  kt
  kt
  rw [eo, er]
  cases wdn
  · rw [ite_eq_left (by decide)]
    refine ExecOk.bind (cap0_fwd rawB _ (room.mono (by omega))) fun q t r => ?_
    have c := c.stackOnly f r.2
    have room := StackStep.room_after (need := 48) (k := 8) room r.1
    obtain ⟨v, sp0⟩ : ∃ v, t.stackSp = v := ⟨_, rfl⟩
    ktr rfl
    ksub le
    kw $setRaw m _
    refine ExecOk.bind (adl0_fwd _ (room.mono (by omega))) fun a u r => ?_
    obtain ⟨rfl, st, mem⟩ := r
    have c := c.stackOnly f mem
    have room := StackStep.room_after (need := 40) (k := 8) (room.mono (by omega)) st
    obtain ⟨v, sp0⟩ : ∃ v, u.stackSp = v := ⟨_, rfl⟩
    kw $setAdl m _
    exact ⟨_, _, rfl, c, room⟩
  · rw [ite_eq_right (by decide)]
    ksub le
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
    refine ExecOk.bind_of_eq rfl ?_
    ksub (UInt64.le_refl 0)
    kw $setOi m _
    kw $setRaw m _
    refine ExecOk.bind (adl0_fwd _ (room.mono (by omega))) fun a u r => ?_
    obtain ⟨rfl, st, mem⟩ := r
    have c := c.stackOnly f mem
    have room := StackStep.room_after (need := 40) (k := 8) (room.mono (by omega)) st
    obtain ⟨v, sp0⟩ : ∃ v, u.stackSp = v := ⟨_, rfl⟩
    kw $setAdl m _
    exact ⟨_, _, rfl, Eq.mp (by
      rw [show (0 : UInt64) - 0 = _ from dead.symm]
      rfl) c, room⟩))
/-- **`closeSingleLegSide`, forward, dead long side** (and `closeShort` for the short side). -/
theorem closeLong {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (room : StackRoom s 56) (rawB : UInt64)
    (wdn : Bool) (dead : M.oiLong = 0) (le : rawB ≤ M.rawBasisLong) :
    ∃ b t, closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wdn s = .ok b t ∧
      Ctx s0 t d m p lp D (deadLong M rawB) H L ∧ StackRoom t 40 := by
  have eo : s.readU64 (m + Market.oiLongOff) = 0 := by
    rw [← dead, ← c.rm]
    rfl
  have er : s.readU64 (m + Market.rawBasisLongOff) = M.rawBasisLong := by
    rw [← c.rm]
    rfl
  close_side Market.set_oiLong Market.set_rawBasisLong Market.set_adlLong
theorem closeShort {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (room : StackRoom s 56) (rawB : UInt64)
    (wdn : Bool) (dead : M.oiShort = 0) (le : rawB ≤ M.rawBasisShort) :
    ∃ b t, closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wdn s = .ok b t ∧
      Ctx s0 t d m p lp D (deadShort M rawB) H L ∧ StackRoom t 40 := by
  have eo : s.readU64 (m + Market.oiShortOff) = 0 := by
    rw [← dead, ← c.rm]
    rfl
  have er : s.readU64 (m + Market.rawBasisShortOff) = M.rawBasisShort := by
    rw [← c.rm]
    rfl
  close_side Market.set_oiShort Market.set_rawBasisShort Market.set_adlShort

/-- Market after `ClearDeadLeg` of leg `L` on its zero-OI side: the side loses the leg's raw basis, its ADL factor
    is re-derived, and one active leg is dropped. -/
def clearedMkt (M : Market) (L : Leg) : Market :=
  if L.side = SIDE_LONG then { deadLong M L.rawBasis with activeLegs := M.activeLegs - 1 }
  else { deadShort M L.rawBasis with activeLegs := M.activeLegs - 1 }
/-- A leg flattened in place. -/
def flatLeg (L : Leg) : Leg := { L with side := SIDE_FLAT, rawBasis := 0 }
/-- A zero margin target releases the whole lock into capital. -/
theorem lockRebal_zero (o c t : UInt64) : lockRebal o 0 c t = (0, c + o, t - o) := by
  by_cases h : o > 0
  · simp [lockRebal, h]
  · simp [lockRebal, u64_eq_zero_of_not_pos h]

/-- **Op 13, forward.** On any chain where slot `i` holds a settled open leg of the market and that leg's side has
    zero open interest, compiled `Core.dispatch` succeeds on a `ClearDeadLeg` transaction (no signer needed), the
    transaction is an `ExitStep`, and the committed chain has the market `clearedMkt`, the leg's lock released
    into capital (`closedHdr` of the refreshed header and leg) and the leg slot zeroed. -/
theorem op13_clearDeadLeg_constructive {P : AgavePolicy} (S : LocalTxSetup ch M₃ signers ix pid)
    (signed : P.Signed signers) (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.clearDeadLeg)
    (w : CrankWire ch pid dex mkt pfl i) (status : (M₀).status = STATUS_ACTIVE ∨ (M₀).status = STATUS_WINDDOWN)
    (fit : SyncFits L₀ M₀ H₀) (opn : (L₀).side ≠ SIDE_FLAT ∧ 0 < (L₀).rawBasis)
    (settled : (L₀).posPnl = 0 ∧ (L₀).entryK = kSideOf M₀ (L₀).side)
    (dead : oiOf L₀ M₀ = 0) (raw : (L₀).rawBasis ≤ rawOf L₀ M₀) (act : 1 ≤ (M₀).activeLegs.toNat) :
    ∃ t nM nI, ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩] t ∧
      nM.toNat = newMarginNat L₀ M₀ (M₀).mmBps ∧ nI.toNat = newMarginNat L₀ M₀ (M₀).imBps ∧
      Landed (commitTx ch M₃ signers t) dex mkt pfl i (dexOf ch dex) (clearedMkt M₀ L₀)
        (closedHdr (syncHdr H₀ L₀ nM nI) (syncLeg H₀ L₀ M₀ ch.slot nM nI)) zeroLeg := by
  have wd := wire S w
  have hi := w.slot
  have f := wd.pf.leg hi
  suffices h : ∃ b t, handleClearDeadLeg ACC_MEM_LO S.slots.sPre = .ok b t ∧ ∃ nM nI,
      nM.toNat = newMarginNat L₀ M₀ (M₀).mmBps ∧ nI.toNat = newMarginNat L₀ M₀ (M₀).imBps ∧
      Post (dat S 0) (dat S 1) (dat S 2) i S.slots.sPre t (dexOf ch dex) (clearedMkt M₀ L₀)
        (closedHdr (syncHdr H₀ L₀ nM nI) (syncLeg H₀ L₀ M₀ ch.slot nM nI)) zeroLeg by
    obtain ⟨⟨⟩, t, run, nM, nI, hM, hI, q⟩ := h
    have e := q.exit S signed hi wd tag.1 ((congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2).trans run)
    exact ⟨t, nM, nI, e.1, hM, hI, e.2⟩
  have lk := w.link.2.2
  have actv := w.hit.1
  have c := wd.ctx
  have hit := wd.hit
  have first := wd.first
  have room := S.room (k := 256) (by decide)
  obtain ⟨v, sp0⟩ : ∃ v, S.slots.sPre.stackSp = v := ⟨_, rfl⟩
  unfold handleClearDeadLeg
  simp only [wd.up, wd.chk, wd.rq1, wd.rq2]
  generalize legOf ch pfl i.toNat = L at *
  generalize mktOf ch mkt = M at *
  generalize hdrOf ch pfl = H at *
  generalize dexOf ch dex = D at *
  kt
  ktr (by simpa using status)
  obtain ⟨_, t1, cert, rfl, sp1⟩ := TxForward.fwd_getClockSlot _ (room.mono (by decide)) (stack_aligned S)
  refine ExecOk.bind_of_eq (clock_eq cert.run) ?_
  have c := c.stackOnly f cert.mem
  have room := room_sub40 room sp1
  obtain ⟨v, sp0⟩ : ∃ v, t1.stackSp = v := ⟨_, rfl⟩
  have kT : readPubkey t1 (AccountView.keyPtr (ptr S 1)) = mkt :=
    (DoStep.readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt wd.key.1.2) cert.mem fun x hx h => h.elim
      (fun lt => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans wd.key.1.1 hx.1) lt)) id).trans wd.key.2
  kt
  refine ExecOk.bind_of_eq (findLegLoop_fwd _ _ i _ hi ((legMatch_stack wd.pf cert.mem _ hi).mpr hit) fun j hj h =>
    first j hj ((legMatch_stack wd.pf cert.mem _ (by omega)).mp h)) ?_
  ktr (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hi))
  refine ExecOk.bind_of_eq
    ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market c.rl).trans (lk.trans kT.symm), rfl⟩) ?_
  kt
  kt
  ktr (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr opn.1, decide_eq_true opn.2⟩)
  obtain ⟨t2, run2, nM, nI, st2, hM, hI, c2, lf⟩ := settleAndRefreshLeg_fwd wd.pf hi _ true c (room.mono (by omega))
    fit (fun _ _ => settled.2) settled.1
  refine ExecOk.bind_of_eq run2 ?_
  rw [ite_eq_right (by decide), ← apply_ite (· >>= _)]
  have room := StackStep.room_after (need := 176) (k := 40) room st2
  have lock := lock_ok lf fit.2.2.2.2.1 fit.2.2.2.2.2
  refine ExecOk.bind (P := fun _ x => ∃ K : Market, K.activeLegs = M.activeLegs ∧
    { K with activeLegs := M.activeLegs - 1 } = clearedMkt M L ∧ StackRoom x 40 ∧ Ctx S.slots.sPre x (dat S 0)
      (dat S 1) (dat S 2) (legPtrAt (dat S 2) i) D K (syncHdr H L nM nI) (syncLeg H L M S.slots.sPre.slot nM nI))
    ?_ fun _ x r => ?_
  · by_cases hl : L.side = SIDE_LONG
    · rw [ite_eq_left (beq_iff_eq.mpr hl)]
      obtain ⟨b, t, run, k, rm⟩ := closeLong f c2 (room.mono (by omega)) L.rawBasis (M.status == STATUS_WINDDOWN)
        ((ite_eq_left hl).symm.trans dead) ((show rawOf L M = M.rawBasisLong from ite_eq_left hl) ▸ raw)
      exact ⟨b, t, run, deadLong M L.rawBasis, rfl, (show clearedMkt M L = _ from ite_eq_left hl).symm, rm, k⟩
    · rw [ite_eq_right fun h => hl (beq_iff_eq.mp h)]
      obtain ⟨b, t, run, k, rm⟩ := closeShort f c2 (room.mono (by omega)) L.rawBasis (M.status == STATUS_WINDDOWN)
        ((ite_eq_right hl).symm.trans dead) ((show rawOf L M = M.rawBasisShort from ite_eq_right hl) ▸ raw)
      exact ⟨b, t, run, deadShort M L.rawBasis, rfl, (show clearedMkt M L = _ from ite_eq_right hl).symm, rm, k⟩
  obtain ⟨K, eA, eK, room, c⟩ := r
  obtain ⟨v, sp0⟩ : ∃ v, x.stackSp = v := ⟨_, rfl⟩
  kt
  kt
  ktx subOk f.vm (by decide) (leRead (eA ▸ act) (congrArg UInt64.toNat (rdActive c.rm))) with kSubU64At_sp
  rw [eA, eK] at c
  replace c : Ctx _ _ _ _ _ _ D (clearedMkt M L) (syncHdr H L nM nI)
    (flatLeg (syncLeg H L M S.slots.sPre.slot nM nI)) := c
  have nm := fun (K : Market) (b : UInt64) =>
    flat_margin (L := flatLeg (syncLeg H L M S.slots.sPre.slot nM nI)) rfl K b
  obtain ⟨t5, run5, nM', nI', -, hM', hI', c5, -⟩ := syncLegMargins_fwd wd.pf hi _ c room
    ⟨by simp [(nm _ 0).1], fun b _ => by simp [(nm _ 0).1, marginReqNat, adlDustNat],
      ltRead (congrArg (Nat.add _) (nm _ _).2) (UInt64.toNat_lt _),
      ltRead (congrArg (Nat.add _) (nm _ _).2) (UInt64.toNat_lt _), lock.1, lock.2⟩
  refine ExecOk.bind_of_eq run5 ?_
  obtain rfl : nM' = 0 := UInt64.toNat_inj.mp (hM'.trans (nm _ _).2)
  obtain rfl : nI' = 0 := UInt64.toNat_inj.mp (hI'.trans (nm _ _).2)
  obtain ⟨t6, run6, rel⟩ := freeLegIfEmpty_fwd wd.pf i hi t5
  have q := (Post.ofCtx wd.pf hi c5).release wd.pf hi rel
  rw [released, ite_eq_left ⟨actv, rfl, rfl, settled.1, by simp [syncLeg, lockRebal_zero]⟩] at q
  exact ⟨(), t6, run6, nM, nI, hM, hI, by simpa [syncHdr, syncLeg, flatLeg, lockRebal_zero, closedHdr] using q⟩

/-! ## 3. `Op 10` (`RefreshLeg`), `Op 17` (`ClaimResolved`) and witnesses -/
open Percolator.Verify.AbstractTradeAndLiqSpecs (resolvedPayout)

/-- **Op 10, forward.** On any chain where slot `i` holds a settled leg of an active or wind-down market, compiled
    `Core.dispatch` succeeds on a one-byte `RefreshLeg` transaction (no signer needed), the transaction is an
    `ExitStep`, and the committed chain has the header margins re-derived and the leg equal to
    `released (syncLeg ...)`: a non-releasable leg is stamped with `lastRefreshSlot := ch.slot` and the new
    margins, a releasable flat leg is zeroed. -/
theorem op10_refreshLeg_constructive {P : AgavePolicy} (S : LocalTxSetup ch M₃ signers ix pid)
    (signed : P.Signed signers) (tag : ix.size = 1 ∧ byteArrayRead ix 0 = IxOp.refreshLeg)
    (w : CrankWire ch pid dex mkt pfl i) (status : (M₀).status = STATUS_ACTIVE ∨ (M₀).status = STATUS_WINDDOWN)
    (fit : SyncFits L₀ M₀ H₀)
    (settled : (L₀).posPnl = 0 ∧
      ((L₀).side ≠ SIDE_FLAT → 0 < (L₀).rawBasis.toNat → (L₀).entryK = kSideOf M₀ (L₀).side)) :
    ∃ t nM nI, ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩] t ∧
      nM.toNat = newMarginNat L₀ M₀ (M₀).mmBps ∧ nI.toNat = newMarginNat L₀ M₀ (M₀).imBps ∧
      Landed (commitTx ch M₃ signers t) dex mkt pfl i (dexOf ch dex) M₀ (syncHdr H₀ L₀ nM nI)
        (released (syncLeg H₀ L₀ M₀ ch.slot nM nI)) := by
  have wd := wire S w
  have hi := w.slot
  have f := wd.pf.leg hi
  suffices h : ∃ b t, handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok b t ∧ ∃ nM nI,
      nM.toNat = newMarginNat L₀ M₀ (M₀).mmBps ∧ nI.toNat = newMarginNat L₀ M₀ (M₀).imBps ∧
      Post (dat S 0) (dat S 1) (dat S 2) i S.slots.sPre t (dexOf ch dex) M₀ (syncHdr H₀ L₀ nM nI)
        (released (syncLeg H₀ L₀ M₀ ch.slot nM nI)) by
    obtain ⟨⟨⟩, t, run, nM, nI, hM, hI, q⟩ := h
    have e := q.exit S signed hi wd (tag.1 ▸ Nat.one_pos)
      ((congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2).trans run)
    exact ⟨t, nM, nI, e.1, hM, hI, e.2⟩
  have c := wd.ctx
  have room := S.room (k := 256) (by decide)
  obtain ⟨v, sp0⟩ : ∃ v, S.slots.sPre.stackSp = v := ⟨_, rfl⟩
  unfold handleRefreshLeg
  simp only [wd.up, wd.chk, wd.rq1, wd.rq2]
  kt
  ktr (by simpa using status)
  obtain ⟨_, t1, cert, rfl, sp1⟩ := TxForward.fwd_getClockSlot _ (room.mono (by decide)) (stack_aligned S)
  refine ExecOk.bind_of_eq (clock_eq cert.run) ?_
  have c := c.stackOnly f cert.mem
  have room := room_sub40 room sp1
  obtain ⟨v, sp0⟩ : ∃ v, t1.stackSp = v := ⟨_, rfl⟩
  have kT : readPubkey t1 (AccountView.keyPtr (ptr S 1)) = mkt :=
    (DoStep.readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt wd.key.1.2) cert.mem fun x hx h => h.elim
      (fun lt => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans wd.key.1.1 hx.1) lt)) id).trans wd.key.2
  kt
  refine ExecOk.bind_of_eq (findLegLoop_fwd _ _ i _ hi ((legMatch_stack wd.pf cert.mem _ hi).mpr wd.hit) fun j hj h =>
    wd.first j hj ((legMatch_stack wd.pf cert.mem _ (by omega)).mp h)) ?_
  ktr (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hi))
  refine ExecOk.bind_of_eq ((Leg.require_market_ok_iff ..).mpr
    ⟨(congrArg Leg.market c.rl).trans (w.link.2.2.trans kT.symm), rfl⟩) ?_
  rw [ite_eq_right fun h => absurd (UInt64.le_iff_toNat_le.mp h) (by
    rw [S.ixLen, tag.1]
    decide)]
  refine ExecOk.bind_of_eq rfl ?_
  rw [ite_eq_right (by decide)]
  ktr (by decide)
  obtain ⟨t2, run2, nM, nI, -, hM, hI, c2, -⟩ := settleAndRefreshLeg_fwd wd.pf hi _ false c (room.mono (by omega))
    fit settled.2 settled.1
  refine ExecOk.bind_of_eq run2 ?_
  obtain ⟨t3, run3, rel⟩ := freeLegIfEmpty_fwd wd.pf i hi t2
  exact ⟨(), t3, run3, nM, nI, hM, hI, (Post.ofCtx wd.pf hi c2).release wd.pf hi rel⟩

/-- No-wrap and funding premises of a claim: the payout is covered by the market pool and the DEX residual, both
    capital totals fit, and `L.posPnl.toNat < M.totalPosPnl.toNat` (strict), which leaves the aggregate
    `totalPosPnl` positive after this claim so the final dust sweep is a no-op. -/
def ClaimFits (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop :=
  resolvedPayout M L ≤ M.realizedPool.toNat ∧ resolvedPayout M L ≤ D.totalResidual.toNat ∧
  H.capital.toNat + resolvedPayout M L < 2 ^ 64 ∧ D.totalCapital.toNat + resolvedPayout M L < 2 ^ 64 ∧
  L.posPnl.toNat < M.totalPosPnl.toNat
/-- DEX and market after a claim paying `pay` to leg `L`. -/
def claimDex (D : Dex) (pay : UInt64) : Dex :=
  { D with totalResidual := D.totalResidual - pay, totalCapital := D.totalCapital + pay }
def claimMkt (M : Market) (L : Leg) (pay : UInt64) : Market :=
  { M with realizedPool := M.realizedPool - pay, totalPosPnl := M.totalPosPnl - L.posPnl }

/-- **Op 17, forward.** On any chain where slot `i` holds a flat winning leg of a resolved market, compiled
    `Core.dispatch` succeeds on a `ClaimResolved` transaction (no signer needed), the transaction is an
    `ExitStep`, and the committed chain has `capital` credited with exactly `resolvedPayout`, the pool, residual
    and pending-PnL totals debited, and the leg `released` with `posPnl := 0`. `ClaimFits` requires the strict
    `L₀.posPnl.toNat < M₀.totalPosPnl.toNat`, so `totalPosPnl` stays positive and the dust sweep is a no-op. -/
theorem op17_claimResolved_constructive {P : AgavePolicy} (S : LocalTxSetup ch M₃ signers ix pid)
    (signed : P.Signed signers) (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.claimResolved)
    (w : CrankWire ch pid dex mkt pfl i) (resolved : (M₀).status = STATUS_RESOLVED)
    (flat : (L₀).side = SIDE_FLAT ∧ (L₀).rawBasis = 0) (win : 0 < (L₀).posPnl)
    (fits : ClaimFits (dexOf ch dex) M₀ H₀ L₀) :
    ∃ t pay, ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩] t ∧
      pay.toNat = resolvedPayout M₀ L₀ ∧
      Landed (commitTx ch M₃ signers t) dex mkt pfl i (claimDex (dexOf ch dex) pay) (claimMkt M₀ L₀ pay)
        { H₀ with capital := (H₀).capital + pay } (released { L₀ with posPnl := 0 }) := by
  have wd := wire S w
  have hi := w.slot
  suffices h : ∃ b t, handleClaimResolved ACC_MEM_LO S.slots.sPre = .ok b t ∧ ∃ pay : UInt64,
      pay.toNat = resolvedPayout M₀ L₀ ∧ Post (dat S 0) (dat S 1) (dat S 2) i S.slots.sPre t
        (claimDex (dexOf ch dex) pay) (claimMkt M₀ L₀ pay) { H₀ with capital := (H₀).capital + pay }
        (released { L₀ with posPnl := 0 }) by
    obtain ⟨⟨⟩, t, run, pay, hp, q⟩ := h
    have e := q.exit S signed hi wd tag.1 ((congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2).trans run)
    exact ⟨t, pay, e.1, hp, e.2⟩
  obtain ⟨fPool, fRes, fCap, fTot, more⟩ := fits
  have f := wd.pf.leg hi
  obtain ⟨pf, c, hit, first, key, -, up, chk, rq1, rq2⟩ := wd
  unfold handleClaimResolved
  simp only [up, chk, rq1, rq2]
  clear up chk rq1 rq2
  have lk := w.link.2.2
  have room := S.room (k := 8) (by decide)
  generalize legOf ch pfl i.toNat = L at *
  generalize mktOf ch mkt = M at *
  generalize hdrOf ch pfl = H at *
  generalize dexOf ch dex = D at *
  ks
  ka ⟨_, _, require_succeeds _ _ _ (by simpa using resolved)⟩
  ks
  refine ExecOk.bind_of_eq (findLegLoop_fwd _ _ i _ hi hit first) ?_
  ka ⟨_, _, require_succeeds _ _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hi))⟩
  refine ExecOk.bind_of_eq ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market c.rl).trans
    (lk.trans key.2.symm), rfl⟩) ?_
  ks
  ks
  ka ⟨_, _, require_succeeds _ _ _ (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr flat.1, beq_iff_eq.mpr flat.2⟩)⟩
  ks
  ks
  ks
  rw [← apply_ite (· >>= _)]
  refine ExecOk.bind (P := fun pay x => pay.toNat = resolvedPayout M L ∧
    Ctx S.slots.sPre x (dat S 0) (dat S 1) (dat S 2) (legPtrAt (dat S 2) i) D M H L) ?_ fun pay x r => ?_
  · by_cases z : (M.resolvedDen == 0 || L.posPnl == 0) = true
    · rw [ite_eq_left z]
      refine ⟨0, _, rfl, ?_, c⟩
      rcases (Bool.or_eq_true ..).mp z with h0 | h0
      all_goals simp [resolvedPayout, beq_iff_eq.mp h0]
    · rw [ite_eq_right z]
      obtain ⟨q, s1, run, hq, -, -, mem, -⟩ := mulDiv64_succeeds_full L.posPnl M.resolvedNum M.resolvedDen _
        (fun e => z (by simp [e])) (Nat.lt_of_le_of_lt fPool (UInt64.toNat_lt _)) room
      exact ⟨q, s1, run, hq, c.stackOnly f (memStackOr_false_of_stack mem)⟩
  obtain ⟨hp, c⟩ := r
  have nz : ¬ ((M.totalPosPnl - L.posPnl == 0) = true) := fun e => absurd
    (congrArg UInt64.toNat (beq_iff_eq.mp e)) (by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt more))]
      exact Nat.sub_ne_zero_of_lt more)
  refine (fun key => ?main) (?tail : ∀ y, Ctx S.slots.sPre y (dat S 0) (dat S 1) (dat S 2) (legPtrAt (dat S 2) i)
    (claimDex D pay) { M with realizedPool := M.realizedPool - pay } { H with capital := H.capital + pay } L →
    ∃ b u, (?rest : SolanaM Unit) y = SvmStep.ok b u ∧ ∃ pay : UInt64, pay.toNat = resolvedPayout M L ∧
      Post (dat S 0) (dat S 1) (dat S 2) i S.slots.sPre u (claimDex D pay) (claimMkt M L pay)
        { H with capital := H.capital + pay } (released { L with posPnl := 0 }))
  case main =>
    by_cases pos : pay > 0
    · rw [ite_eq_left pos]
      ka subOk f.vm (by decide) (leRead (b := M.realizedPool.toNat) (by omega)
        (congrArg (fun m : Market => m.realizedPool.toNat) c.rm))
      ka subOk f.vd (by decide) (leRead (b := D.totalResidual.toNat) (by omega)
        (congrArg (fun d : Dex => d.totalResidual.toNat) c.rd))
      ka addOk f.vp (by decide) (ltRead (b := H.capital.toNat + pay.toNat)
        (congrArg (fun h : PortfolioHeader => h.capital.toNat + pay.toNat) c.rh) (by omega))
      ka addOk f.vd (by decide) (ltRead (b := D.totalCapital.toNat + pay.toNat)
        (congrArg (fun d : Dex => d.totalCapital.toNat + pay.toNat) c.rd) (by omega))
      exact key _ c
    · rw [ite_eq_right pos]
      obtain rfl := u64_eq_zero_of_not_pos pos
      exact key _ (by simpa [claimDex] using c)
  case tail =>
    intro y c
    rw [ite_eq_left win]
    ka subOk f.vm (by decide) (leRead (b := M.totalPosPnl.toNat) (Nat.le_of_lt more)
      (congrArg (fun m : Market => m.totalPosPnl.toNat) c.rm))
    ks
    obtain ⟨t3, run3, rel⟩ := freeLegIfEmpty_fwd pf i hi _
    refine ExecOk.bind_of_eq run3 ?_
    have q := (Post.ofCtx pf hi c).release pf hi rel
    replace c : Ctx t3 t3 (dat S 0) (dat S 1) (dat S 2) (legPtrAt (dat S 2) i) _ _ _ _ := Ctx.init
    unfold sweepResolvedDust
    ks
    rw [q.rm, ite_eq_right nz]
    exact ⟨(), _, rfl, pay, hp, q⟩

/-! ## Non-vacuity: concrete chains on which the three cranks run -/
/-- Witness accounts: a DEX with residual `10`, market `7` in status `st` (mark `100`, pool `10`, pending winner
    PnL `10`, long side with raw basis `1` and no open interest, payout ratio `1/1`, one active leg), and a portfolio
    whose slot `0` holds that market's leg with the given side, raw basis and positive PnL. -/
def wDex : ChainAcct := ⟨wk 10, wk 1, 1, wb 136 [(0, 0x50), (1, 0x44), (2, 0x45), (3, 0x58), (112, 10)], false⟩
def wMkt (st : UInt8) : ChainAcct := ⟨wk 11, wk 1, 1, wb 464 [(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, st),
  (8, 7), (16, 10), (80, 100), (176, 10), (192, 10), (224, 1), (272, 1), (280, 1), (288, 1)], false⟩
def wPfl (side raw pnl : UInt8) : ChainAcct := ⟨wk 12, wk 1, 1, wb 976 [(0, 0x50), (1, 0x46), (2, 0x4C), (3, 0x4F),
  (24, 10), (144, 1), (145, side), (152, 7), (160, 11), (192, raw), (208, pnl)], false⟩
def wChain (m p : ChainAcct) : Chain := WitnessAuto.mkChain 1 [wDex, m, p]
/-- An active market with an open long leg on its dead side, and the resolved market with a flat winner. -/
abbrev wLive : Chain := wChain (wMkt 0) (wPfl 1 1 0)
abbrev wDone : Chain := wChain (wMkt 2) (wPfl 0 0 4)
/-- The witness chains meet the crank premises. -/
theorem wLive_wire : CrankWire wLive (wk 1) (wk 10) (wk 11) (wk 12) 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
theorem wDone_wire : CrankWire wDone (wk 1) (wk 10) (wk 11) (wk 12) 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
theorem wLive_fit : SyncFits (legOf wLive (wk 12) 0) (mktOf wLive (wk 11)) (hdrOf wLive (wk 12)) := by
  refine ⟨by decide +kernel, fun b hb => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  rcases hb with rfl | rfl
  all_goals decide +kernel
/-- **Non-vacuity.** `RefreshLeg` and `ClearDeadLeg` both run on `wLive`. `ClaimResolved` runs on `wDone` and the
    committed portfolio capital is exactly the payout `4`. -/
theorem refresh_witness : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx wLive
    (crankMetas (wk 10) (wk 11) (wk 12)) [] ⟨#[10]⟩ (wk 1)) = .ok () t := by
  obtain ⟨t, _, _, p, -⟩ := op10_refreshLeg_constructive (P := witPolicy) (ch := wLive) (ix := ⟨#[10]⟩)
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩ (fun _ _ => ⟨trivial, id⟩) ⟨rfl, rfl⟩ wLive_wire
    (.inl (by decide +kernel)) wLive_fit ⟨by decide +kernel, fun _ _ => by decide +kernel⟩
  exact ⟨t, p.run⟩
theorem clear_witness : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx wLive
    (crankMetas (wk 10) (wk 11) (wk 12)) [] ⟨#[13]⟩ (wk 1)) = .ok () t := by
  obtain ⟨t, _, _, p, -⟩ := op13_clearDeadLeg_constructive (P := witPolicy) (ch := wLive) (ix := ⟨#[13]⟩)
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩ (fun _ _ => ⟨trivial, id⟩) ⟨by decide, rfl⟩
    wLive_wire (.inl (by decide +kernel)) wLive_fit (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨t, p.run⟩
theorem claim_witness : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx wDone
    (crankMetas (wk 10) (wk 11) (wk 12)) [] ⟨#[17]⟩ (wk 1)) = .ok () t ∧
    (hdrOf (commitTx wDone (crankMetas (wk 10) (wk 11) (wk 12)) [] t) (wk 12)).capital = 4 := by
  obtain ⟨t, pay, p, hp, -, -, hH, -⟩ := op17_claimResolved_constructive (P := witPolicy) (ch := wDone)
    (ix := ⟨#[17]⟩) ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩ (fun _ _ => ⟨trivial, id⟩)
    ⟨by decide, rfl⟩ wDone_wire (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain rfl : pay = 4 := UInt64.toNat_inj.mp (hp.trans (by decide +kernel))
  exact ⟨t, p.run, (congrArg PortfolioHeader.capital hH).trans (by decide +kernel)⟩

end Percolator.Verify.PromiseCoreCranksFwd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreCranksFwd."
