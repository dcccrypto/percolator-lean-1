/-
  Percolator.Verify.PromiseDelayedExitFwdKit (#200 G3, #203)
  The forward kit shared by the delayed-exit stacks of `InsuranceModule` (insurance and buffer pools) and
  `PercolatorVault`: one clock rule (`fwd_clock`), one `mulDiv64` rule and its exit-cap payout form (`fwd_md`,
  `fwd_payout`), the typed-view write equations (`view_write`) and the `LocalTxSetup` / `ExitStep` readbacks through
  typed account views (`pre_view`, `post_view`).
-/
import LeanSVM.Compiler.SourceSimulation
import LeanSVM.Input
import LeanSVM.Math
import LeanSVM.Runtime
import LeanSVM.Types
import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.ConstructiveExitAuto
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.Memory
import LeanSVM.Verify.ProgramTrace
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.TxUnpack
import LeanSVM.Verify.TypedProgram
import LeanSVM.Verify.World

namespace Percolator.Verify.PromiseDelayedExitFwdKit

open LeanSVM LeanSVM.Verify MathSpecs TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Compiler.SourceSimulation (stepState)

/-- A module's own clock read `g` (it runs wherever the SDK's `getClockSlot` does, see `fwd_clock_of`) as an exact
    certificate on its `stepState`, with the stack pointer it leaves. -/
theorem fwd_clock {g : SolanaM UInt64} (hg : ∀ s t, LeanSVM.getClockSlot s = .ok s.slot t → g s = .ok s.slot t)
    (s : SvmState) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0) :
    TxExecState (fun _ => False) g s s.slot (stepState (g s)) ∧ (stepState (g s)).stackSp = s.stackSp - 40 := by
  obtain ⟨_, t, st, rfl, sp⟩ := fwd_getClockSlot s room align
  have ok := hg s t st.run
  have e : stepState (g s) = t := by
    rw [ok]
    rfl
  exact e ▸ ⟨{ st with run := ok }, sp⟩

/-- `fwd_clock` for a module whose own clock read `g` is `stackAlloc`, `sysGetClock`, a return-code check and
    the slot load. -/
scoped macro "fwd_clock_of " g:ident : term => `(fwd_clock (g := $g) (fun _ _ run => by
  unfold LeanSVM.getClockSlot LeanSVM.getClock at run
  unfold $g
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using run))

/-- `mulDiv64` as an exact certificate: the floor quotient, the clock, and the stack it leaves (at most one word
    lower, still aligned). -/
theorem fwd_md (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hq : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64)
    (room : StackRoom s 8) :
    TxExecState (fun _ => False) (Math.mulDiv64 a b d) s (UInt64.ofNat (floorMulDiv a.toNat b.toNat d.toNat))
        (stepState (Math.mulDiv64 a b d s)) ∧
      (stepState (Math.mulDiv64 a b d s)).slot = s.slot ∧
      (∀ k, StackRoom s (k + 8) → StackRoom (stepState (Math.mulDiv64 a b d s)) k) ∧
      (s.stackSp.toNat % 8 = 0 → (stepState (Math.mulDiv64 a b d s)).stackSp.toNat % 8 = 0) := by
  obtain ⟨q, t, st, val, sp⟩ := fwd_mulDiv64 a b d s hd hq room
  have e : stepState (Math.mulDiv64 a b d s) = t := by
    rw [st.run]
    rfl
  have hq' : q = UInt64.ofNat (floorMulDiv a.toNat b.toNat d.toNat) := by
    rw [← val, UInt64.ofNat_toNat]
  have lo := room.1
  have sub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
    change 8 ≤ _
    omega)
  refine e ▸ hq' ▸ ⟨st, st.slotEq, fun k r => ?_, fun align => ?_⟩
  · have lo' := r.1
    have hi' := r.2
    rw [StackRoom]
    rcases sp with sp | sp
    all_goals
      rw [sp]
      omega
  · rcases sp with sp | sp
    all_goals
      rw [sp]
      omega

/-- **Exit-cap payout**: the pro-rata share `floor(a * b / d)` with the `b = 0` shortcut the handlers take. -/
theorem fwd_payout (a b d : UInt64) (s : SvmState) (hd : d ≠ 0)
    (hq : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    TxExecution (fun _ => False) (if b == 0 then pure 0 else Math.mulDiv64 a b d) s (fun q t =>
      q = UInt64.ofNat (floorMulDiv a.toNat b.toNat d.toNat) ∧ t.slot = s.slot ∧
        ∀ k, StackRoom s (k + 8) → StackRoom t k) := by
  by_cases h : (b == 0) = true
  · rw [ite_eq_left h, beq_iff_eq.mp h]
    refine ⟨0, s, fwd_pure s 0, ?_, rfl, fun k r => r.mono (Nat.le_add_right _ _)⟩
    simp [floorMulDiv]
  · rw [ite_eq_right h]
    have md := fwd_md a b d s hd hq room
    exact ⟨_, _, md.1, rfl, md.2.1, md.2.2.1⟩

/-- The share argument of an exit instruction `[tag : u8, shares : u64]`: its offset, and its value in `ix`. -/
scoped notation "ixShares" => (1 : UInt64)

/-- The share argument of the exit instruction `ix`. -/
abbrev ixReq (ix : ByteArray) : UInt64 := byteArrayReadU64 ix (UInt64.toNat ixShares)

/-- Record equation of one raw word write into a typed view (`rd`, `sz`), keyed by the handler's own offset
    accessor `off` and proved from the view's generated field setter. -/
scoped macro "view_write " n:ident rd:ident sz:ident off:ident fld:ident setter:ident : command =>
  `(theorem $n {s : SvmState} {p v : UInt64} (span : SpanValid p $sz) :
      $rd (s.writeU64 (p + $off) v) p = { $rd s p with $fld:ident := v } := by
    obtain ⟨_, run, post, -⟩ := $setter p v s span
    cases run
    exact post)

/-- A decidable guard on a serialized read, from the read's chain value. -/
theorem dec_of {α : Type} {x a : α} {p : α → Prop} [DecidablePred p] (e : x = a) (h : p a) : decide (p x) = true :=
  decide_eq_true (e ▸ h)

variable {P : AgavePolicy} {pid : Pubkey} {prog : SvmProgram} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
  {ix : ByteArray} {α : Type}

/-- The serialized data length of a slot is at least any width its account data covers. -/
theorem len_ge {n k : Nat} {hk : k < n} {b : TxSlotBundle c ms sg ix pid n}
    (f : SlotFacts b k hk) {w : UInt64} (fit : w.toNat ≤ (b.acct ⟨k, hk⟩).data.size) :
    decide (b.sPre.readU64 (b.slotPtr k + ABI.accDataLenOffset) ≥ w) = true := by
  have lt := f.fits
  refine decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)
  rw [f.dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact fit

/-- **Serialized typed view**: slot `i`'s data decodes, in the pre-state, to the typed view of account `key`. -/
theorem pre_view (S : LocalTxSetup c ms sg ix pid) (i : Fin ms.length) (key : Pubkey) (codec : TypedStructCodec α)
    (fit : codec.size.toNat ≤ (c.acctOrEmpty key).data.size) (hk : S.slots.key i = key := by rfl) :
    codec.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr i)) = codec.readBytes (c.acctOrEmpty key).data := by
  subst hk
  exact (S.facts i.val i.isLt).readStruct codec fit

/-- **Committed typed view**: after an `ExitStep`, account `key` of a writable slot `i` decodes to what the
    post-state holds at that slot. -/
theorem post_view {S : LocalTxSetup c ms sg ix pid} {dirty : List (Fin ms.length)} {t : SvmState}
    (p : ExitStep P pid prog S dirty t) (i : Fin ms.length) (key : Pubkey) (codec : TypedStructCodec α)
    (fit : codec.size.toNat ≤ (c.acctOrEmpty key).data.size) (hk : S.slots.key i = key := by rfl)
    (hw : (ms[i.val]'i.isLt).isWritable = true := by rfl) :
    codec.readBytes ((commitTx c ms sg t).acctOrEmpty key).data =
      codec.read t (AccountView.dataPtr (S.slots.slotPtr i)) := by
  subst hk
  exact (p.readback (S.metaWritable i hw)).readStruct codec fit

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseDelayedExitFwdKit.")

end Percolator.Verify.PromiseDelayedExitFwdKit
