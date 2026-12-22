import Percolator.Matcher
import LeanSVM.Verify.Query
import LeanSVM.Compiler.SourceSimKit
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Matchers.Proofs.MatcherDslEq

Each `Percolator.Matcher` handler equals its text before the DSL port (commit `9a3309e6`), for every
input and state. Downstream proofs continue with `rw [handleX_eq]`.

The helper lemmas and `handleInitPropAmm_eq` are the output of `ripsolve`'s `port.sh`. In Ops 1 and 2
the DSL stores whole 64-bit words where the earlier text stored a `u8` or two `u32`s:
`writeU64_patch_low_byte` and `writeU64_u32_pair` show the resulting memory is the same.
-/
namespace PortEq
private theorem ite_bind_eq {α β : Type} (c : Prop) [Decidable c] (a b : LeanSVM.SolanaM α) (f : α → LeanSVM.SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by split <;> rfl
private theorem bind_done_eq (m : LeanSVM.SolanaM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s; change LeanSVM.SolanaM.bind m (fun _ => LeanSVM.SolanaM.pure ()) s = m s
  unfold LeanSVM.SolanaM.bind LeanSVM.SolanaM.pure; cases m s <;> rfl

private theorem ge_zero_eq (n : UInt64) : (n ≥ 0) = True := eq_true (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
private theorem ge_ofNat_zero_eq (n : UInt64) : (n ≥ UInt64.ofNat 0) = True := ge_zero_eq n
private theorem require_true_eq (e : UInt64) : LeanSVM.SolanaM.require true e = pure () := rfl

/-! State by state: a read is a term, so its place among the checks does not matter; a check that is known to hold is dropped. -/
section Run
open LeanSVM
variable {α β : Type} {s : SvmState} {p o e : UInt64}
private theorem run_u8 {f : UInt8 → SolanaM β} : (loadU8 p o >>= f) s = f (s.readU8 (p + o)) s := rfl
private theorem run_u16 {f : UInt16 → SolanaM β} : (loadU16 p o >>= f) s = f (s.readU16 (p + o)) s := rfl
private theorem run_u32 {f : UInt32 → SolanaM β} : (loadU32 p o >>= f) s = f (s.readU32 (p + o)) s := rfl
private theorem run_u64 {f : UInt64 → SolanaM β} : (loadU64 p o >>= f) s = f (s.readU64 (p + o)) s := rfl
private theorem run_put8 {v : UInt8} {f : Unit → SolanaM β} : (storeU8 p o v >>= f) s = f () (s.writeU8 (p + o) v) := rfl
private theorem run_put16 {v : UInt16} {f : Unit → SolanaM β} : (storeU16 p o v >>= f) s = f () (s.writeU16 (p + o) v) := rfl
private theorem run_put32 {v : UInt32} {f : Unit → SolanaM β} : (storeU32 p o v >>= f) s = f () (s.writeU32 (p + o) v) := rfl
private theorem run_put64 {v : UInt64} {f : Unit → SolanaM β} : (storeU64 p o v >>= f) s = f () (s.writeU64 (p + o) v) := rfl
private theorem run_raw8 {q : UInt64} {f : UInt8 → SolanaM β} : (rawLoadU8 q >>= f) s = f (s.readU8 q) s := rfl
private theorem run_rawput8 {q : UInt64} {v : UInt8} {f : Unit → SolanaM β} : (rawStoreU8 q v >>= f) s = f () (s.writeU8 q v) := rfl
private theorem run_rawlast8 {q : UInt64} {v : UInt8} : rawStoreU8 q v s = .ok () (s.writeU8 q v) := rfl
private theorem run_raw16 {q : UInt64} {f : UInt16 → SolanaM β} : (rawLoadU16 q >>= f) s = f (s.readU16 q) s := rfl
private theorem run_rawput16 {q : UInt64} {v : UInt16} {f : Unit → SolanaM β} : (rawStoreU16 q v >>= f) s = f () (s.writeU16 q v) := rfl
private theorem run_rawlast16 {q : UInt64} {v : UInt16} : rawStoreU16 q v s = .ok () (s.writeU16 q v) := rfl
private theorem run_raw32 {q : UInt64} {f : UInt32 → SolanaM β} : (rawLoadU32 q >>= f) s = f (s.readU32 q) s := rfl
private theorem run_rawput32 {q : UInt64} {v : UInt32} {f : Unit → SolanaM β} : (rawStoreU32 q v >>= f) s = f () (s.writeU32 q v) := rfl
private theorem run_rawlast32 {q : UInt64} {v : UInt32} : rawStoreU32 q v s = .ok () (s.writeU32 q v) := rfl
private theorem run_raw64 {q : UInt64} {f : UInt64 → SolanaM β} : (rawLoadU64 q >>= f) s = f (s.readU64 q) s := rfl
private theorem run_rawput64 {q : UInt64} {v : UInt64} {f : Unit → SolanaM β} : (rawStoreU64 q v >>= f) s = f () (s.writeU64 q v) := rfl
private theorem run_rawlast64 {q : UInt64} {v : UInt64} : rawStoreU64 q v s = .ok () (s.writeU64 q v) := rfl
private theorem run_last8 {v : UInt8} : storeU8 p o v s = .ok () (s.writeU8 (p + o) v) := rfl
private theorem run_last16 {v : UInt16} : storeU16 p o v s = .ok () (s.writeU16 (p + o) v) := rfl
private theorem run_last32 {v : UInt32} : storeU32 p o v s = .ok () (s.writeU32 (p + o) v) := rfl
private theorem run_last64 {v : UInt64} : storeU64 p o v s = .ok () (s.writeU64 (p + o) v) := rfl
private theorem run_check {c : Bool} {f : Unit → SolanaM β} : (SolanaM.require c e >>= f) s = if c = true then f () s else .err e s := by
  cases c
  all_goals rfl
private theorem run_ite {c : Prop} [Decidable c] {a b : SolanaM β} : (if c then a else b) s = if c then a s else b s := by
  split
  all_goals rfl
private theorem run_done {a : α} : (pure a : SolanaM α) s = .ok a s := rfl
private theorem and_ite {a b : Prop} [Decidable a] [Decidable b] {x y : SvmStep β} : (if a ∧ b then x else y) = if a then if b then x else y else y := by
  by_cases h : a
  all_goals simp only [h, true_and, false_and, ite_true, ite_false]
private theorem both_if {c : Prop} [Decidable c] {x y x' y' : SvmStep β} (h : c → x = x') (g : ¬ c → y = y') : (if c then x else y) = if c then x' else y' := by
  split
  · exact h ‹_›
  · exact g ‹_›
private theorem left_if {c : Prop} [Decidable c] {x y z : SvmStep β} (h : c) (g : x = z) : (if c then x else y) = z := (ite_eq_left h).trans g
private theorem right_if {c : Prop} [Decidable c] {x y z : SvmStep β} (h : c) (g : z = x) : z = (if c then x else y) := g.trans (ite_eq_left h).symm
private theorem both_call {m : SolanaM α} {f g : α → SolanaM β} (h : ∀ a t, f a t = g a t) : (m >>= f) s = (m >>= g) s := by
  change SolanaM.bind m f s = SolanaM.bind m g s
  unfold SolanaM.bind
  cases m s
  · exact h _ _
  · rfl
end Run
end PortEq

namespace Percolator.Matcher
open LeanSVM.Verify LeanSVM.Verify.DslSubWordAndSize
open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

/-- The eight bytes a `u64` store writes. -/
theorem writeU64_mem_bytes (s : SvmState) (p w a : UInt64) :
    (s.writeU64 p w).mem a =
      if a = p + 7 then (w >>> 56).toUInt8 else if a = p + 6 then (w >>> 48).toUInt8
      else if a = p + 5 then (w >>> 40).toUInt8 else if a = p + 4 then (w >>> 32).toUInt8
      else if a = p + 3 then (w >>> 24).toUInt8 else if a = p + 2 then (w >>> 16).toUInt8
      else if a = p + 1 then (w >>> 8).toUInt8 else if a = p then w.toUInt8 else s.mem a := by
  have e0 : w.toUInt32.toUInt16.toUInt8 = w.toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp
  have e1 : (w.toUInt32.toUInt16 >>> 8).toUInt8 = (w >>> 8).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.shiftRight_eq_div_pow]
    omega
  have e2 : (w.toUInt32 >>> 16).toUInt16.toUInt8 = (w >>> 16).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.shiftRight_eq_div_pow]
    omega
  have e3 : ((w.toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (w >>> 24).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.shiftRight_eq_div_pow]
    omega
  have e4 : (w >>> 32).toUInt32.toUInt16.toUInt8 = (w >>> 32).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.shiftRight_eq_div_pow]
  have e5 : ((w >>> 32).toUInt32.toUInt16 >>> 8).toUInt8 = (w >>> 40).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.shiftRight_eq_div_pow]
    omega
  have e6 : ((w >>> 32).toUInt32 >>> 16).toUInt16.toUInt8 = (w >>> 48).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.shiftRight_eq_div_pow]
    omega
  have e7 : (((w >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (w >>> 56).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.shiftRight_eq_div_pow]
    omega
  dsimp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, UInt64.add_assoc, UInt64.reduceAdd, beq_iff_eq]

/-- Rewriting the low byte of a word just read is the single-byte store. -/
theorem writeU64_patch_low_byte (s : SvmState) (p : UInt64) (v : UInt8) :
    s.writeU64 p (patchWordU8 (s.readU64 p) 0 v) = s.writeU8 p v := by
  let a : ByteArray := ⟨#[s.mem p, s.mem (p + 1), s.mem (p + 2), s.mem (p + 3),
    s.mem (p + 4), s.mem (p + 5), s.mem (p + 6), s.mem (p + 7)]⟩
  have hR : s.readU64 p = byteArrayReadU64 a 0 := by
    refine LeanSVM.Compiler.SourceSimKit.readU64_of_mem_eq s p a 0 fun i hi => ?_
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact congrArg s.mem (UInt64.add_zero p)
  have hB := fun j => patchU8_byte a 0 0 v (Nat.le_refl _) (by decide) j
  rw [← hR] at hB
  generalize hw : patchWordU8 (s.readU64 p) 0 v = w
  rw [show UInt64.ofNat 0 = 0 from rfl, hw] at hB
  have b0 : w.toUInt8 = v := by
    have h := hB 0
    exact h
  have b1 : (w >>> 8).toUInt8 = s.mem (p + 1) := hB 1
  have b2 : (w >>> 16).toUInt8 = s.mem (p + 2) := hB 2
  have b3 : (w >>> 24).toUInt8 = s.mem (p + 3) := hB 3
  have b4 : (w >>> 32).toUInt8 = s.mem (p + 4) := hB 4
  have b5 : (w >>> 40).toUInt8 = s.mem (p + 5) := hB 5
  have b6 : (w >>> 48).toUInt8 = s.mem (p + 6) := hB 6
  have b7 : (w >>> 56).toUInt8 = s.mem (p + 7) := hB 7
  show ({ s with mem := (s.writeU64 p w).mem } : SvmState) =
    { s with mem := fun x => if x == p then v else s.mem x }
  refine congrArg (fun m => ({ s with mem := m } : SvmState)) (funext fun x => ?_)
  rw [writeU64_mem_bytes, b0, b1, b2, b3, b4, b5, b6, b7]
  simp only [beq_iff_eq]
  repeat' split
  all_goals simp_all

/-- Two adjacent `u32` stores are one `u64` store of the zero-extended low word, high word `0`. -/
theorem writeU64_u32_pair (s : SvmState) (p : UInt64) (m : UInt32) :
    s.writeU64 p m.toUInt64 = (s.writeU32 p m).writeU32 (p + 4) 0 := by
  have h1 : m.toUInt64.toUInt32 = m := by
    apply UInt32.toNat_inj.mp
    simp
  have h2 : (m.toUInt64 >>> 32).toUInt32 = 0 := by
    apply UInt32.toNat_inj.mp
    have := m.toNat_lt
    simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt this]
  dsimp only [SvmState.writeU64]
  rw [h1, h2]

/-- `handleInitPropAmm` equals its text before the port. -/
theorem handleInitPropAmm_eq (input : Ptr) : handleInitPropAmm input = (do
    let (ctx, owner, ix, progId) ← parseStrict2 input PErr.aliasedAccounts
    SolanaM.require (ix.len >= 36) Err.invalidInstructionData
    -- #56 #14b: `ctx` must co-sign so a front-runner cannot hijack it between `CreateAccount` and `InitPropAmm`.
    SolanaM.require (← AccountView.isSigner ctx) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.lamports ctx) != 0) Err.accountNotRentExempt
    SolanaM.require ((← AccountView.dataLen ctx) == PropOff.size) Err.invalidAccountData
    SolanaM.require ((← loadU32 (AccountView.dataPtr ctx) 0) == 0) Err.accountAlreadyInitialized
    let paused        ← loadU8  ix.ptr 1
    let nAllowed8     ← loadU8  ix.ptr 2
    let nAllowed      := nAllowed8.toUInt64
    let halfSpreadBps ← loadU64 ix.ptr 4
    let impactBps     ← loadU64 ix.ptr 12
    let maxFillQty    ← loadU64 ix.ptr 20
    SolanaM.require (nAllowed >= 1 && nAllowed <= MAX_LEGS && ix.len >= 28 + nAllowed * 8) PErr.invalidParams
    SolanaM.require (halfSpreadBps <= BPS_DEN && maxFillQty > 0) PErr.invalidParams
    let d := AccountView.dataPtr ctx
    zeroWords d 0 (PropOff.size >>> 3)
    storeU32 d PropOff.magic MAGIC_MRET
    storeU32 d PropOff.status 0
    pubkeyCopy (d + PropOff.owner) (AccountView.keyPtr owner)
    storeU64 d PropOff.halfSpreadBps halfSpreadBps
    storeU64 d PropOff.impactBps     impactBps
    storeU64 d PropOff.maxFillQty    maxFillQty
    storeU8  d PropOff.paused        paused
    storeU8  d PropOff.allowedCount  nAllowed8
    copyAllowedMarketsLoop (d + PropOff.allowedMarkets) (ix.ptr + 28) 0 nAllowed) := by
  simp only [Percolator.Matcher.handleInitPropAmm, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.lamports, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.ite_bind_eq, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]
  simp only [Percolator.Matcher.Dsl.initQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.lamports, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.ite_bind_eq, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]
  simp only [LeanSVM.Verify.Query.ixLen, LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.argByteAt, LeanSVM.loadU64, LeanSVM.loadU8, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.lamports, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.ite_bind_eq, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]

/-- `handleUpdatePropAmm` equals its text before the port. -/
theorem handleUpdatePropAmm_eq (input : Ptr) : handleUpdatePropAmm input = (do
    let (ctx, owner, ix, progId) ← parseStrict2 input PErr.aliasedAccounts
    SolanaM.require (ix.len >= 28) Err.invalidInstructionData
    SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen ctx) == PropOff.size) Err.invalidAccountData
    let d := AccountView.dataPtr ctx
    SolanaM.require ((← loadU32 d PropOff.magic) == MAGIC_MRET) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (AccountView.keyPtr owner) (d + PropOff.owner)) PErr.ownerMismatch
    let paused        ← loadU8  ix.ptr 1
    let halfSpreadBps ← loadU64 ix.ptr 4
    let impactBps     ← loadU64 ix.ptr 12
    let maxFillQty    ← loadU64 ix.ptr 20
    SolanaM.require (halfSpreadBps <= BPS_DEN && maxFillQty > 0) PErr.invalidParams
    storeU8  d PropOff.paused        paused
    storeU64 d PropOff.halfSpreadBps halfSpreadBps
    storeU64 d PropOff.impactBps     impactBps
    storeU64 d PropOff.maxFillQty    maxFillQty) := by
  unfold handleUpdatePropAmm
  refine congrArg (Bind.bind _) (funext fun ⟨ctx, owner, ix, progId⟩ => ?_)
  dsimp only
  simp only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.lamports, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, LeanSVM.Verify.Query.ixLen, LeanSVM.Verify.Query.argByteAt, LeanSVM.Verify.Query.arg, Fin.val_ofNat, Fin.val_zero, Fin.val_one, bind_assoc, pure_bind, PortEq.ite_bind_eq, PortEq.bind_done_eq, PortEq.ge_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1]
  funext s
  simp only [PortEq.run_u8, PortEq.run_u16, PortEq.run_u32, PortEq.run_u64, PortEq.run_put8, PortEq.run_put16, PortEq.run_put32, PortEq.run_put64, PortEq.run_last8, PortEq.run_last16, PortEq.run_last32, PortEq.run_last64, PortEq.run_raw8, PortEq.run_raw16, PortEq.run_raw32, PortEq.run_raw64, PortEq.run_rawput8, PortEq.run_rawput16, PortEq.run_rawput32, PortEq.run_rawput64, PortEq.run_rawlast8, PortEq.run_rawlast16, PortEq.run_rawlast32, PortEq.run_rawlast64, PortEq.run_check, PortEq.run_ite, PortEq.run_done, PortEq.and_ite, Bool.and_eq_true, decide_eq_true_eq]
  repeat' first | with_reducible rfl | refine PortEq.left_if (by assumption) ?_ | refine PortEq.right_if (by assumption) ?_ | refine PortEq.both_if (fun _ => ?_) (fun _ => ?_) | (refine PortEq.both_call (fun _ _ => ?_); try simp only [PortEq.run_u8, PortEq.run_u16, PortEq.run_u32, PortEq.run_u64, PortEq.run_put8, PortEq.run_put16, PortEq.run_put32, PortEq.run_put64, PortEq.run_last8, PortEq.run_last16, PortEq.run_last32, PortEq.run_last64, PortEq.run_raw8, PortEq.run_raw16, PortEq.run_raw32, PortEq.run_raw64, PortEq.run_rawput8, PortEq.run_rawput16, PortEq.run_rawput32, PortEq.run_rawput64, PortEq.run_rawlast8, PortEq.run_rawlast16, PortEq.run_rawlast32, PortEq.run_rawlast64, PortEq.run_check, PortEq.run_ite, PortEq.run_done, PortEq.and_ite, Bool.and_eq_true, decide_eq_true_eq])
  all_goals
    simp only [PropOff.paused, PropOff.halfSpreadBps, PropOff.impactBps, PropOff.maxFillQty]
    have h := writeU64_patch_low_byte
    simp only [patchWordU8] at h
    rw [h]

/-- `handlePropAmmQuote` equals its text before the port. -/
theorem handlePropAmmQuote_eq (input : Ptr) : handlePropAmmQuote input = (do
    let (n, ctx, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 1 && ix.len >= 80) Err.invalidInstructionData
    AccountView.requireNonDup ctx PErr.aliasedAccounts
    SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen ctx) == PropOff.size) Err.invalidAccountData
    let d := AccountView.dataPtr ctx
    SolanaM.require ((← loadU32 d PropOff.magic) == MAGIC_MRET) PErr.invalidMagic
    SolanaM.require ((← loadU8 d PropOff.paused) == 0) MErr.paused

    let k := (← loadU8 ix.ptr 1).toUInt64
    SolanaM.require (k >= 1 && k <= MAX_LEGS && ix.len >= 32 + k * 48) Err.invalidInstructionData
    let nAllowed := (← loadU8 d PropOff.allowedCount).toUInt64
    SolanaM.require (nAllowed >= 1 && nAllowed <= MAX_LEGS) MErr.marketNotAllowed
    let reqSeq ← loadU64 ix.ptr 24

    let halfSp ← loadU64 d PropOff.halfSpreadBps
    SolanaM.require (halfSp <= BPS_DEN) PErr.invalidParams
    let maxFill ← loadU64 d PropOff.maxFillQty
    let (buyHalfSp, sellHalfSp) ← if k == 1 then pure (halfSp, halfSp) else do
      let (buy, sell) ← scanBatchNotionals ix.ptr 0 k maxFill ⟨0, 0⟩ ⟨0, 0⟩
      pure (batchHalfSpreads halfSp buy sell)

    quoteBatchOffersLoop d ix.ptr buyHalfSp sellHalfSp maxFill nAllowed 0 k
    storeU32 d PropOff.magic  MAGIC_MRET
    storeU32 d PropOff.status 0
    storeU64 d PropOff.seq    reqSeq) := by
  unfold handlePropAmmQuote
  refine congrArg (Bind.bind _) (funext fun ⟨n, ctx, ix, progId⟩ => ?_)
  dsimp only
  simp only [quotePrefix, Dsl.quoteGuardQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.lamports, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, LeanSVM.Verify.Query.ixLen, LeanSVM.Verify.Query.argByteAt, LeanSVM.Verify.Query.arg, Fin.val_ofNat, Fin.val_zero, Fin.val_one, bind_assoc, pure_bind, PortEq.ite_bind_eq, PortEq.bind_done_eq, PortEq.ge_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1]
  funext s
  simp only [PortEq.run_u8, PortEq.run_u16, PortEq.run_u32, PortEq.run_u64, PortEq.run_put8, PortEq.run_put16, PortEq.run_put32, PortEq.run_put64, PortEq.run_last8, PortEq.run_last16, PortEq.run_last32, PortEq.run_last64, PortEq.run_raw8, PortEq.run_raw16, PortEq.run_raw32, PortEq.run_raw64, PortEq.run_rawput8, PortEq.run_rawput16, PortEq.run_rawput32, PortEq.run_rawput64, PortEq.run_rawlast8, PortEq.run_rawlast16, PortEq.run_rawlast32, PortEq.run_rawlast64, PortEq.run_check, PortEq.run_ite, PortEq.run_done, PortEq.and_ite, Bool.and_eq_true, decide_eq_true_eq]
  repeat' first | with_reducible rfl | refine PortEq.left_if (by assumption) ?_ | refine PortEq.right_if (by assumption) ?_ | refine PortEq.both_if (fun _ => ?_) (fun _ => ?_) | (refine PortEq.both_call (fun _ _ => ?_); try simp only [PortEq.run_u8, PortEq.run_u16, PortEq.run_u32, PortEq.run_u64, PortEq.run_put8, PortEq.run_put16, PortEq.run_put32, PortEq.run_put64, PortEq.run_last8, PortEq.run_last16, PortEq.run_last32, PortEq.run_last64, PortEq.run_raw8, PortEq.run_raw16, PortEq.run_raw32, PortEq.run_raw64, PortEq.run_rawput8, PortEq.run_rawput16, PortEq.run_rawput32, PortEq.run_rawput64, PortEq.run_rawlast8, PortEq.run_rawlast16, PortEq.run_rawlast32, PortEq.run_rawlast64, PortEq.run_check, PortEq.run_ite, PortEq.run_done, PortEq.and_ite, Bool.and_eq_true, decide_eq_true_eq])
  all_goals
    simp only [PropOff.magic, PropOff.status, PropOff.seq, UInt64.add_zero, writeU64_u32_pair]

end Percolator.Matcher

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Matcher."
