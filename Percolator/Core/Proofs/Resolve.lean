import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Audit.Resolve
import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.Records
import Percolator.Core.Proofs.Program

/-!
# Percolator.Core.Proofs.Resolve

Proofs of `Percolator.Core.Audit.Resolve`: Ops 16 and 17.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Resolve
open Percolator.Core.Proofs (MoneyBooked)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Core.Impl.Resolve Percolator.Core.Impl.Claim

/-- lean-svm's `query_ok` without `exists_const`: with it `simp` leaves helper lemmas that the hygiene audit rejects. -/
macro "reads_ok" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Query.query_bind, Query.query_pure, Query.check_ok, Query.ixLen, Query.argByteAt,
    Query.same, Query.byte, Query.word, Query.key_account, Query.key_field, Except.ok.injEq, exists_eq_left,
    exists_eq_left', exists_and_left, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
    bne_iff_ne, $defs,*] $(loc)?)

/-! ### The first word of a market -/

private theorem u32_pair_eq_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
    ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32) =
    b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt8.toBitVec_toUInt64, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  have hGe : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false :=
    fun b k hk => BitVec.getLsbD_of_ge b.toBitVec k hk
  by_cases h32 : i < 32
  · by_cases h16 : i < 16
    · by_cases h8 : i < 8
      · simp [hi, h8, h16, h32, show i < 24 by omega, show i < 40 by omega,
          show i < 48 by omega, show i < 56 by omega]
      · simp [hi, h8, h16, h32, hGe _ i (by omega), show i < 24 by omega,
          show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
          show i - 8 < 8 by omega]
    · by_cases h24 : i < 24
      · simp [hi, h16, h24, h32, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          show ¬ i < 8 by omega, show i - 16 < 8 by omega,
          show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
      · simp [hi, h16, h24, h32, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          hGe _ (i - 16) (by omega), show ¬ i < 8 by omega,
          show i - 24 < 8 by omega, show i < 40 by omega,
          show i < 48 by omega, show i < 56 by omega]
  · by_cases h48 : i < 48
    · by_cases h40 : i < 40
      · simp [hi, h32, h40, h48, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          hGe _ (i - 16) (by omega), hGe _ (i - 24) (by omega), show ¬ i < 8 by omega,
          show ¬ i < 16 by omega, show ¬ i < 24 by omega, show i < 56 by omega,
          show i - 32 < 8 by omega, show i - 32 < 32 by omega, show i - 32 < 16 by omega,
          show i - 32 < 24 by omega]
      · simp [hi, h32, h40, h48, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          hGe _ (i - 16) (by omega), hGe _ (i - 24) (by omega), hGe _ (i - 32) (by omega),
          show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega,
          show i < 56 by omega, show ¬ i - 32 < 8 by omega, show i - 40 < 8 by omega,
          show i - 32 < 32 by omega, show i - 32 < 16 by omega, show i - 32 < 24 by omega,
          show i - 32 - 8 = i - 40 by omega]
    · by_cases h56 : i < 56
      · simp [hi, h32, h48, h56, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          hGe _ (i - 16) (by omega), hGe _ (i - 24) (by omega), hGe _ (i - 32) (by omega),
          hGe _ (i - 40) (by omega), hGe _ (i - 32 - 8) (by omega), show ¬ i < 8 by omega,
          show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 40 by omega,
          show ¬ i - 32 < 8 by omega, show i - 48 < 8 by omega, show i - 32 < 32 by omega,
          show ¬ i - 32 < 16 by omega, show i - 32 < 24 by omega,
          show i - 32 - 16 = i - 48 by omega]
      · simp [hi, h32, h48, h56, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          hGe _ (i - 16) (by omega), hGe _ (i - 24) (by omega), hGe _ (i - 32) (by omega),
          hGe _ (i - 40) (by omega), hGe _ (i - 48) (by omega), hGe _ (i - 32 - 8) (by omega),
          hGe _ (i - 32 - 16) (by omega), show ¬ i < 8 by omega, show ¬ i < 16 by omega,
          show ¬ i < 24 by omega, show ¬ i < 40 by omega, show ¬ i - 32 < 8 by omega,
          show i - 56 < 8 by omega, show i - 32 < 32 by omega, show ¬ i - 32 < 16 by omega,
          show ¬ i - 32 < 24 by omega, show i - 32 - 24 = i - 56 by omega]

private theorem byteArrayReadU64_eq_bytes (data : ByteArray) (off : Nat) :
    byteArrayReadU64 data off =
      (byteArrayRead data off).toUInt64 ||| ((byteArrayRead data (off + 1)).toUInt64 <<< 8) |||
      ((byteArrayRead data (off + 2)).toUInt64 <<< 16) ||| ((byteArrayRead data (off + 3)).toUInt64 <<< 24) |||
      ((byteArrayRead data (off + 4)).toUInt64 <<< 32) ||| ((byteArrayRead data (off + 5)).toUInt64 <<< 40) |||
      ((byteArrayRead data (off + 6)).toUInt64 <<< 48) ||| ((byteArrayRead data (off + 7)).toUInt64 <<< 56) := by
  unfold byteArrayReadU64 byteArrayReadU32
  simp only [Nat.add_assoc]
  exact u32_pair_eq_bytes _ _ _ _ _ _ _ _

/-- A store of the first word with these two bytes keeps `maxFrontBps`. -/
theorem top16 (data : ByteArray) :
    (byteArrayReadU64 data 0 >>> 48).toUInt16 = byteArrayReadU16 data 6 := by
  rw [byteArrayReadU64_eq_bytes]
  unfold byteArrayReadU16
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi]
  have high : ∀ (b : UInt8) (n : Nat), 8 ≤ n → b.toBitVec.getLsbD n = false := fun b n h =>
    BitVec.getLsbD_of_ge _ _ h
  by_cases low : i < 8
  · simp (disch := omega) only [high, Bool.and_false, Bool.or_false, Bool.false_or]
    simp [low, show 48 + i < 56 by omega, show i < 64 by omega]
    all_goals
      intro _
      omega
  · simp (disch := omega) only [high, Bool.and_false, Bool.or_false, Bool.false_or]
    simp [show ¬ 48 + i < 56 by omega, show 48 + i < 64 by omega, show 48 + i - 56 = i - 8 by omega,
      show i - 8 < 64 by omega]
    intro _
    omega

/-! ### The shared step -/

theorem add_ok (a b r : UInt64) :
    (Scalar.add a b).eval = Except.ok r ↔ a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b := by
  show (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error Err.arithmeticOverflow) =
    Except.ok r ↔ _
  split <;> rename_i fits <;> simp [fits, eq_comm]

theorem toNat_sum (a b : UInt64) (fits : a.toNat + b.toNat < 18446744073709551616) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt fits

/-- The kernel, amount by amount: five sums have to fit. -/
theorem handOn_eval (gains pool crossMarginBuffer bankruptcyBuffer rewards : UInt64) (hasCrossMarginBuffer
    noBankruptcyBufferKey hasRecipient : Bool)
    (h : Home) :
    let fromPool := if gains == 0 then pool else 0
    let loose := if (gains == 0) && noBankruptcyBufferKey then bankruptcyBuffer else 0
    let orphan := if (gains == 0) && !hasCrossMarginBuffer then crossMarginBuffer else 0
    let poolIn := if hasCrossMarginBuffer then fromPool else 0
    let looseIn := if hasCrossMarginBuffer && !hasRecipient then loose else 0
    let poolOut := if hasCrossMarginBuffer then 0 else fromPool
    (Percolator.Core.Impl.handOn gains pool crossMarginBuffer bankruptcyBuffer rewards hasCrossMarginBuffer
        noBankruptcyBufferKey hasRecipient).eval =
        Except.ok h ↔
      poolIn.toNat + looseIn.toNat < 2 ^ 64 ∧ (crossMarginBuffer - orphan).toNat + (poolIn + looseIn).toNat < 2 ^ 64 ∧
      poolOut.toNat + (loose - looseIn).toNat < 2 ^ 64 ∧
      (poolOut + (loose - looseIn)).toNat + orphan.toNat < 2 ^ 64 ∧
      rewards.toNat + (poolOut + (loose - looseIn) + orphan).toNat < 2 ^ 64 ∧
      h = ⟨pool - fromPool, crossMarginBuffer - orphan + (poolIn + looseIn), bankruptcyBuffer - loose,
        rewards + (poolOut + (loose - looseIn) + orphan)⟩ := by
  intro fromPool loose orphan poolIn looseIn poolOut
  change (do
    let toCrossMarginBuffer ← Scalar.add poolIn looseIn
    let crossMarginBuffer' ← Scalar.add (crossMarginBuffer - orphan) toCrossMarginBuffer
    let some_ ← Scalar.add poolOut (loose - looseIn)
    let toRewards ← Scalar.add some_ orphan
    let rewards' ← Scalar.add rewards toRewards
    pure (⟨pool - fromPool, crossMarginBuffer', bankruptcyBuffer - loose, rewards'⟩ : Home)).eval = Except.ok h ↔ _
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, add_ok, and_assoc, exists_and_left, exists_eq_left]
  exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f.symm⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f.symm⟩⟩

theorem handOn_ok (m : Rec.Market) (h : Home) :
    (Percolator.Core.Impl.handOn m.totalPosPnl m.realizedPool m.crossMarginBuffer m.bankruptcyBuffer m.rewardAccrued
      (!decide (m.crossMarginBufferAuth = Pubkey.zero)) (decide (m.bankruptcyBufferAuth = Pubkey.zero))
      (!decide (m.rewardRecipient = Pubkey.zero))).eval = Except.ok h ↔
    (m.totalPosPnl = 0 → Room m) ∧ h = ⟨(settled m).realizedPool, (settled m).crossMarginBuffer,
        (settled m).bankruptcyBuffer,
      (settled m).rewardAccrued⟩ := by
  refine (handOn_eval _ _ _ _ _ _ _ _ h).trans ?_
  have zero : (0 : UInt64).toNat = 0 := rfl
  have b1 := UInt64.toNat_lt m.realizedPool
  have b2 := UInt64.toNat_lt m.crossMarginBuffer
  have b3 := UInt64.toNat_lt m.bankruptcyBuffer
  have b4 := UInt64.toNat_lt m.rewardAccrued
  by_cases done : m.totalPosPnl = 0 <;> by_cases ins : m.crossMarginBufferAuth = Pubkey.zero <;>
    by_cases buf : m.bankruptcyBufferAuth = Pubkey.zero <;> by_cases rec : m.rewardRecipient = Pubkey.zero <;>
    simp only [Room, settled, Percolator.Core.Audit.Resolve.handOn, looseBankruptcyBuffer, looseToCrossMarginBuffer,
        Fits,
      done, ins, buf, rec, ne_eq, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
      Bool.and_false, beq_self_eq_true, beq_iff_eq, not_true_eq_false,
      not_false_eq_true, ↓reduceIte, Bool.false_eq_true, UInt64.sub_self, UInt64.sub_zero, UInt64.add_zero,
      UInt64.zero_add, zero, Nat.add_zero, Nat.zero_add, forall_const, false_implies, true_and]
  all_goals constructor
  all_goals first
    | (rintro ⟨h1, h2, h3, h4, h5, rfl⟩
       first
         | rfl
         | (refine ⟨by (try simp only [UInt64.toNat_add] at h1 h2 h3 h4 h5 ⊢); omega, ?_⟩
            first | rfl | (congr 1 <;> ac_rfl)))
    | (intro side
       first | subst side | (obtain ⟨side, rfl⟩ := side)
       refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
         first | omega | rfl | (simp only [UInt64.toNat_add]; omega) | (congr 1 <;> ac_rfl))

/-! ### Op 16 -/

theorem resolveEntry_eq : resolveEntry =
    exactly Impl.Resolve.Resolve.count (Handler.entry resolve LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 1 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_resolve : Attempt.Routes Percolator.Core.program IxOp.resolveMarket
    (exactly Impl.Resolve.Resolve.count (Handler.entry resolve LeanSVM.getClockSlot 1) Err.invalidArgument) :=
  resolveEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem resolve_safe (now : UInt64) : (resolve now).toUpdateN.Safe := by
  refine (resolve now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Market.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Rec.Market.set_fits _ _ (by decide)

theorem resolve_bounded (now : UInt64) : (resolve now).toUpdateN.Bounded := by
  refine (resolve now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [resolve, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
  · have held : UInt64.ofNat (x.acct Impl.Resolve.Resolve.mkt).data.size = Rec.Market.size :=
      (sat _ (List.Mem.head _)).exactSize _ rfl
    simp only [resolve]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct Impl.Resolve.Resolve.mkt).data.size).toNat
      rw [held]
      decide

/-- What Op 16 reads. -/
def seen (d : ResolveCall) : Impl.Resolve.Seen :=
  ⟨d.mkt.before.reserved, (byteArrayReadU64 d.mkt.old.data 0 >>> 48).toUInt16, d.mkt.before.totalPosPnl,
    d.mkt.before.realizedPool, d.mkt.before.crossMarginBuffer, d.mkt.before.bankruptcyBuffer,
        d.mkt.before.rewardAccrued,
    d.mkt.before.windDownSlot, decide (d.mkt.before.crossMarginBufferAuth = Pubkey.zero),
        decide (d.mkt.before.bankruptcyBufferAuth = Pubkey.zero),
    decide (d.mkt.before.rewardRecipient = Pubkey.zero)⟩

private theorem resolve_reads (d : ResolveCall) (v : Impl.Resolve.Seen)
    (read : (resolve d.c.slot).read.eval d.inputs = .ok v) : v = seen d := by
  simp only [resolve] at read
  reads_ok [Rec.Market.q.status, Rec.Market.q.reserved, Rec.Market.q.oiLong, Rec.Market.q.oiShort,
    Rec.Market.q.rawBasisLong, Rec.Market.q.rawBasisShort, Rec.Market.q.activeLegs, Rec.Market.q.totalPosPnl,
    Rec.Market.q.realizedPool, Rec.Market.q.crossMarginBuffer, Rec.Market.q.bankruptcyBuffer,
        Rec.Market.q.rewardAccrued,
        Rec.Market.q.windDownSlot,
    Rec.Market.q.crossMarginBufferAuth, Rec.Market.q.bankruptcyBufferAuth, Rec.Market.q.rewardRecipient,
    DslPubkeyQuery.keyIsZero, word] at read
  obtain ⟨_, _, _, value⟩ := read.2.2.2
  exact value.symm

/-- Op 16 computes what goes home, in a later slot than the wind-down. -/
private theorem computes (v : Impl.Resolve.Seen) (slot : UInt64) (h : Home) :
    ((resolve slot).compute v slot).eval = .ok h ↔ v.since < slot ∧
      (Percolator.Core.Impl.handOn v.gains v.pool v.crossMarginBuffer v.bankruptcyBuffer v.rewards
          (!v.noCrossMarginBufferKey)
        v.noBankruptcyBufferKey (!v.noRecipient)).eval = .ok h := by
  change (do
    Scalar.require (v.since < slot) PErr.invalidStatus
    Percolator.Core.Impl.handOn v.gains v.pool v.crossMarginBuffer v.bankruptcyBuffer v.rewards
        (!v.noCrossMarginBufferKey)
      v.noBankruptcyBufferKey (!v.noRecipient)).eval = .ok h ↔ _
  have test {b : Bool} {e : UInt64} : (Scalar.require b e).eval = .ok () ↔ b = true :=
    succeeds_test.trans (and_iff_left rfl)
  have bind {α β : Type} {a : Scalar α} {f : α → Scalar β} {r : β} :
      (a >>= f).eval = .ok r ↔ ∃ u, a.eval = .ok u ∧ (f u).eval = .ok r := succeeds_bind
  simp only [bind, test, decide_eq_true_eq]
  exact ⟨fun ⟨_, a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨(), a, b⟩⟩

private theorem resolve_meets_iff (d : ResolveCall) : d.Meets (resolve d.c.slot) ↔
    d.metas.length = 1 ∧ d.Distinct ∧ (d.mkt.writable ∧ MarketAt d.mkt.old d.pid) ∧
    UInt64.ofNat d.ix.size = 1 ∧ d.mkt.before.status = STATUS_WINDDOWN ∧
    (d.mkt.before.oiLong = 0 ∧ d.mkt.before.oiShort = 0 ∧ d.mkt.before.rawBasisLong = 0 ∧
      d.mkt.before.rawBasisShort = 0 ∧ d.mkt.before.activeLegs = 0) ∧
    d.mkt.before.windDownSlot < d.c.slot ∧ (d.mkt.before.totalPosPnl = 0 → Room d.resolved) := by
  have specs : (∀ p ∈ (resolve d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.mkt.writable ∧ MarketAt d.mkt.old d.pid := by
    spec_facts [resolve, Rec.Market.account, Rec.Market.accountOf]
    exact Iff.rfl
  have reads : (∃ v, (resolve d.c.slot).read.eval d.inputs = .ok v ∧ v =
        ⟨d.mkt.before.reserved, (byteArrayReadU64 d.mkt.old.data 0 >>> 48).toUInt16, d.mkt.before.totalPosPnl,
          d.mkt.before.realizedPool, d.mkt.before.crossMarginBuffer, d.mkt.before.bankruptcyBuffer,
              d.mkt.before.rewardAccrued,
          d.mkt.before.windDownSlot, decide (d.mkt.before.crossMarginBufferAuth = Pubkey.zero),
              decide (d.mkt.before.bankruptcyBufferAuth = Pubkey.zero),
          decide (d.mkt.before.rewardRecipient = Pubkey.zero)⟩) ↔
      UInt64.ofNat d.ix.size = 1 ∧ d.mkt.before.status = STATUS_WINDDOWN ∧
      (d.mkt.before.oiLong = 0 ∧ d.mkt.before.oiShort = 0 ∧ d.mkt.before.rawBasisLong = 0 ∧
        d.mkt.before.rawBasisShort = 0 ∧ d.mkt.before.activeLegs = 0) := by
    constructor
    · rintro ⟨v, read, -⟩
      simp only [resolve] at read
      reads_ok [Rec.Market.q.status, Rec.Market.q.reserved, Rec.Market.q.oiLong, Rec.Market.q.oiShort,
        Rec.Market.q.rawBasisLong, Rec.Market.q.rawBasisShort, Rec.Market.q.activeLegs, Rec.Market.q.totalPosPnl,
        Rec.Market.q.realizedPool, Rec.Market.q.crossMarginBuffer, Rec.Market.q.bankruptcyBuffer,
            Rec.Market.q.rewardAccrued,
            Rec.Market.q.windDownSlot,
        Rec.Market.q.crossMarginBufferAuth, Rec.Market.q.bankruptcyBufferAuth, Rec.Market.q.rewardRecipient,
    DslPubkeyQuery.keyIsZero, word] at read
      obtain ⟨len, status, ⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩, -⟩ := read
      exact ⟨len, status, a, b, c, e, f⟩
    · rintro ⟨len, status, a, b, c, e, f⟩
      simp only [resolve]
      reads_ok [Rec.Market.q.status, Rec.Market.q.reserved, Rec.Market.q.oiLong, Rec.Market.q.oiShort,
        Rec.Market.q.rawBasisLong, Rec.Market.q.rawBasisShort, Rec.Market.q.activeLegs, Rec.Market.q.totalPosPnl,
        Rec.Market.q.realizedPool, Rec.Market.q.crossMarginBuffer, Rec.Market.q.bankruptcyBuffer,
            Rec.Market.q.rewardAccrued,
            Rec.Market.q.windDownSlot,
        Rec.Market.q.crossMarginBufferAuth, Rec.Market.q.bankruptcyBufferAuth, Rec.Market.q.rewardRecipient,
        DslPubkeyQuery.keyIsZero, word]
      exact ⟨_, ⟨len, status, ⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩, default, default, default, rfl⟩, rfl⟩
  constructor
  · rintro ⟨count, distinct, sat, v, w, read, done⟩
    obtain ⟨len, status, empty⟩ := reads.mp ⟨v, read, resolve_reads d v read⟩
    rw [resolve_reads d v read] at done
    obtain ⟨later, done⟩ := (computes _ _ _).mp done
    exact ⟨count, distinct, specs.mp sat, len, status, empty, later, ((handOn_ok d.resolved w).mp done).1⟩
  · rintro ⟨count, distinct, sat, len, status, empty, later, room⟩
    obtain ⟨v, read, value⟩ := reads.mpr ⟨len, status, empty⟩
    have done : ((resolve d.c.slot).compute v d.c.slot).eval = .ok
        ⟨(settled d.resolved).realizedPool, (settled d.resolved).crossMarginBuffer,
            (settled d.resolved).bankruptcyBuffer,
          (settled d.resolved).rewardAccrued⟩ := by
      rw [value]
      exact (computes _ _ _).mpr ⟨later, (handOn_ok d.resolved _).mpr ⟨room, rfl⟩⟩
    exact ⟨count, distinct, specs.mpr sat, v, _, read, done⟩

theorem resolve_met (d : ResolveCall) (ok : d.ok) : d.Meets (resolve d.c.slot) :=
  d.met_routed resolve routes_resolve (resolve_safe _) (resolve_bounded _) ok

theorem resolve_onlyIf : ResolveCall.OnlyIf := by
  intro d ok
  obtain ⟨count, _, ⟨writable, record⟩, len, status, ⟨a, b, c, e, f⟩, later, room⟩ :=
    (resolve_meets_iff d).mp (resolve_met d ok)
  exact ⟨count, (d.ix_size_iff 1 (by decide)).mp len, writable, record, status, a, b, c, e, f, later, room⟩

theorem resolve_works : ResolveCall.Works := by
  intro d ⟨count, one, writable, record, status, a, b, c, e, f, later, room⟩
  have distinct : d.Distinct := by
    refine d.distinct_of_apart count (fun i j ne => ?_)
    exact absurd (Subsingleton.elim (α := Fin 1) i j) ne
  refine d.meets_routed resolve routes_resolve (resolve_safe _) (resolve_bounded _) (fun _ _ _ => rfl)
    (fun p listed => (List.not_mem_nil listed).elim) (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide) ?_
  exact (resolve_meets_iff d).mpr ⟨count, distinct, ⟨writable, record⟩, (d.ix_size_iff 1 (by decide)).mpr one,
    status, ⟨a, b, c, e, f⟩, later, room⟩

theorem min_eq_pick (a b : UInt64) : (if a < b then a else b) = Min.min a b := by
  by_cases less : a < b
  · have le : a ≤ b := UInt64.le_of_lt less
    simp [less, UInt64.min_def, le]
  · by_cases le : a ≤ b
    · have same : a = b := by
        have h1 : ¬ a.toNat < b.toNat := fun h => less (UInt64.lt_iff_toNat_lt.mpr h)
        have h2 := UInt64.le_iff_toNat_le.mp le
        exact UInt64.toNat_inj.mp (by omega)
      subst same
      simp [UInt64.min_def]
    · simp [less, UInt64.min_def, le]

/-- The market that Op 16 resolves, before anything goes home. -/
def resolvedOf (m : Rec.Market) : Rec.Market :=
  { m with
    status := STATUS_RESOLVED, crossMarginLent := 0, resolvedNum := Min.min m.realizedPool m.totalPosPnl,
    resolvedDen := m.totalPosPnl }

/-- What the write leaves in the market. -/
theorem resolve_written (m : Rec.Market) (maxFront : UInt16) (same : maxFront = m.maxFrontBps) :
    ([Rec.Market.Put.header STATUS_RESOLVED m.reserved maxFront, .crossMarginLent 0,
      .resolvedNum (if m.realizedPool < m.totalPosPnl then m.realizedPool else m.totalPosPnl),
      .resolvedDen m.totalPosPnl, .realizedPool (settled (resolvedOf m)).realizedPool,
      .crossMarginBuffer (settled (resolvedOf m)).crossMarginBuffer,
          .bankruptcyBuffer (settled (resolvedOf m)).bankruptcyBuffer,
      .rewardAccrued (settled (resolvedOf m)).rewardAccrued].foldl
        (fun x q => Rec.Market.Put.apply q x) m) = settled (resolvedOf m) := by
  rw [min_eq_pick, same]
  simp only [List.foldl_cons, List.foldl_nil, Rec.Market.Put.apply, resolvedOf, settled,
    Percolator.Core.Audit.Resolve.handOn]
  by_cases done : m.totalPosPnl = 0 <;> by_cases ins : m.crossMarginBufferAuth = Pubkey.zero <;>
    simp only [done, ins, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> rfl

theorem toNat_add_of (a b : UInt64) (fits : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt fits

/-- Going home only moves money between the four sums. -/
theorem settled_sum (m : Rec.Market) (room : m.totalPosPnl = 0 → Room m) :
    (settled m).realizedPool.toNat + (settled m).crossMarginBuffer.toNat + (settled m).rewardAccrued.toNat +
        (settled m).bankruptcyBuffer.toNat =
      m.realizedPool.toNat + m.crossMarginBuffer.toNat + m.rewardAccrued.toNat + m.bankruptcyBuffer.toNat := by
  unfold settled
  split
  · rename_i done
    have room := room done
    have loose : looseBankruptcyBuffer m ≤ m.bankruptcyBuffer := by
      unfold looseBankruptcyBuffer
      split <;> simp
    have part : looseToCrossMarginBuffer m ≤ looseBankruptcyBuffer m := by
      unfold looseToCrossMarginBuffer
      split <;> simp
    have rest : (m.bankruptcyBuffer - looseBankruptcyBuffer m).toNat =
        m.bankruptcyBuffer.toNat - (looseBankruptcyBuffer m).toNat :=
      UInt64.toNat_sub_of_le _ _ loose
    have other : (looseBankruptcyBuffer m - looseToCrossMarginBuffer m).toNat =
        (looseBankruptcyBuffer m).toNat - (looseToCrossMarginBuffer m).toNat :=
      UInt64.toNat_sub_of_le _ _ part
    have le := UInt64.le_iff_toNat_le.mp loose
    have le' := UInt64.le_iff_toNat_le.mp part
    have none : (0 : UInt64).toNat = 0 := rfl
    have bound := UInt64.toNat_lt m.bankruptcyBuffer
    unfold Percolator.Core.Audit.Resolve.handOn
    by_cases ins : m.crossMarginBufferAuth ≠ Pubkey.zero
    · simp only [Room, Fits, ite_eq_left ins] at room ⊢
      obtain ⟨into, out⟩ := room
      have one : (m.realizedPool + looseToCrossMarginBuffer m).toNat =
          m.realizedPool.toNat + (looseToCrossMarginBuffer m).toNat := toNat_add_of _ _ (by omega)
      rw [toNat_add_of _ _ (by omega), one, toNat_add_of _ _ out, other, rest]
      omega
    · simp only [Room, Fits, ite_eq_right ins] at room ⊢
      have one : (m.realizedPool + looseBankruptcyBuffer m).toNat =
          m.realizedPool.toNat + (looseBankruptcyBuffer m).toNat :=
        toNat_add_of _ _ (by omega)
      have two : (m.realizedPool + looseBankruptcyBuffer m + m.crossMarginBuffer).toNat =
          m.realizedPool.toNat + (looseBankruptcyBuffer m).toNat + m.crossMarginBuffer.toNat := by
        rw [toNat_add_of _ _ (by omega), one]
      rw [toNat_add_of _ _ (by omega), two, rest, none]
      omega
  · rfl

/-- Everything a successful Op 16 leaves behind. -/
theorem resolve_after (d : ResolveCall) (ok : d.ok) :
    d.mkt.after = settled d.resolved ∧ d.mkt.OnlyDataChanges ∧ MarketAt d.mkt.new d.pid ∧
      d.OnlyChanges [d.mkt.key] := by
  have met := resolve_met d ok
  obtain ⟨_, _, ⟨_, record⟩, _, _, _, _, _⟩ := (resolve_meets_iff d).mp met
  have ran := d.ran_routed routes_resolve ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 1 < 2 ^ 64 by decide)
  obtain ⟨count, v, w, saw, _, read, computed, _, _, wrote⟩ := Handler.ran_quiet resolve (resolve_safe _)
    (resolve_bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 1 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have target : d.key Impl.Resolve.Resolve.mkt =
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 1 count) 1).key Impl.Resolve.Resolve.mkt := key _
  have value : v = seen d := by
    exact resolve_reads d v read
  subst value
  have home := (handOn_ok d.resolved w).mp ((computes _ _ _).mp computed).2
  obtain ⟨live, owned, size, marker⟩ := record
  have size' : d.mkt.old.data.size = Rec.Market.size.toNat := size
  have big : Rec.Market.size.toNat ≤ d.mkt.old.data.size := by omega
  have listed : (d.key Impl.Resolve.Resolve.mkt, (Rec.Market.set
      [.header STATUS_RESOLVED (seen d).reserved (seen d).maxFrontBps, .crossMarginLent 0,
        .resolvedNum (if (seen d).pool < (seen d).gains then (seen d).pool else (seen d).gains),
        .resolvedDen (seen d).gains, .realizedPool w.pool, .crossMarginBuffer w.crossMarginBuffer,
            .bankruptcyBuffer w.bankruptcyBuffer,
        .rewardAccrued w.rewards]).words) ∈
      List.ofFn (fun i : Fin 1 =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 1 count) 1).key
          ((resolve d.c.slot).targets i), ((resolve d.c.slot).fields i (seen d) d.c.slot w).words)) := by
    rw [target]
    exact List.mem_cons_self
  have data := d.newData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes
  have newData := (congrArg ChainAcct.data data).trans (TypedRecord.afterWrites_eq _ _)
  have after : d.mkt.after = settled d.resolved := by
    change Rec.Market.readBytes d.mkt.new.data = _
    rw [show d.mkt.new.data = _ from newData, Rec.Market.readBytes_set d.mkt.old.data _ big, home.2]
    exact resolve_written d.mkt.before _ (by exact top16 d.mkt.old.data)
  refine ⟨after, d.onlyData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change d.mkt.new.lamports ≠ 0
    rw [data]
    exact live
  · rw [data]
    exact owned
  · rw [show d.mkt.new.data = _ from newData, DslLifecycle.applyWordsBytes_size]
    exact size
  · rw [show d.mkt.new.data = _ from newData]
    exact Rec.Market.set_marker _ _ big marker
  · refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    change _ ∈ [d.key Impl.Resolve.Resolve.mkt]
    rw [target]
    exact List.mem_singleton.mpr rfl

theorem resolve_effect : ResolveCall.Effect := fun d ok => resolve_after d ok

theorem resolve_covers : ∀ d : ResolveCall, d.ok → Covered d.mkt.after := by
  intro d ok
  rw [(resolve_after d ok).1]
  unfold Covered settled
  split
  · rename_i done
    have gains : d.mkt.before.totalPosPnl = 0 := done
    have num : d.resolved.resolvedNum = 0 := by
      have le : d.resolved.resolvedNum ≤ 0 := gains ▸ (show Min.min d.mkt.before.realizedPool
        d.mkt.before.totalPosPnl ≤ d.mkt.before.totalPosPnl by
          simp only [UInt64.min_def]
          split
          · assumption
          · exact UInt64.le_refl _)
      exact UInt64.le_antisymm le (by simp)
    unfold Percolator.Core.Audit.Resolve.handOn
    split <;> simp [done, num]
  · have le : d.resolved.resolvedNum ≤ d.resolved.resolvedDen ∧
        d.resolved.resolvedNum ≤ d.resolved.realizedPool := by
      change Min.min d.mkt.before.realizedPool d.mkt.before.totalPosPnl ≤ d.mkt.before.totalPosPnl ∧
        Min.min d.mkt.before.realizedPool d.mkt.before.totalPosPnl ≤ d.mkt.before.realizedPool
      simp only [UInt64.min_def]
      split
      · rename_i h
        exact ⟨h, UInt64.le_refl _⟩
      · rename_i h
        exact ⟨UInt64.le_refl _, UInt64.le_of_lt (UInt64.not_le.mp h)⟩
    refine ⟨?_, le.1⟩
    have bound := UInt64.le_iff_toNat_le.mp le.2
    calc d.resolved.totalPosPnl.toNat * d.resolved.resolvedNum.toNat
        ≤ d.resolved.totalPosPnl.toNat * d.resolved.realizedPool.toNat := Nat.mul_le_mul_left _ bound
      _ = d.resolved.realizedPool.toNat * d.resolved.resolvedDen.toNat := Nat.mul_comm _ _

/-- A market that keeps its dex, its token bytes and its sums keeps the money where it is. -/
theorem balanced_market {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    {k : Pubkey} (only : d.OnlyChanges [k]) (ok : d.ok)
    (owner : (d.after.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner)
    (size : (d.after.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size)
    (market : (d.c.acctOrEmpty k).owner = d.pid ∧ (d.c.acctOrEmpty k).data.size = Rec.Market.size.toNat ∧
      byteArrayReadU32 (d.c.acctOrEmpty k).data 0 = MAGIC_MARKET)
    (marker : byteArrayReadU32 (d.after.acctOrEmpty k).data 0 = MAGIC_MARKET)
    (dexSame : (Rec.Market.readBytes (d.after.acctOrEmpty k).data).dex =
      (Rec.Market.readBytes (d.c.acctOrEmpty k).data).dex)
    (amount : (d.after.acctOrEmpty k).splAmount = (d.c.acctOrEmpty k).splAmount)
    (sum : let a := Rec.Market.readBytes (d.after.acctOrEmpty k).data
      let b := Rec.Market.readBytes (d.c.acctOrEmpty k).data
      a.realizedPool.toNat + a.crossMarginBuffer.toNat + a.rewardAccrued.toNat + a.bankruptcyBuffer.toNat =
        b.realizedPool.toNat + b.crossMarginBuffer.toNat + b.rewardAccrued.toNat + b.bankruptcyBuffer.toNat)
    (dex vault : Pubkey) : MoneyBooked d.pid dex vault [k] d.c d.after := by
  have other : ∀ j, j ≠ k → d.after.acctOrEmpty j = d.c.acctOrEmpty j := fun j ne =>
    d.after_of_onlyChanges ok only (by simp [ne])
  have token : tokens d.after vault = tokens d.c vault := by
    by_cases same : vault = k
    · subst same
      unfold tokens
      simp only [owner, amount]
    · unfold tokens
      rw [other vault same]
  have mine : owedBy d.after d.pid dex k = owedBy d.c d.pid dex k := by
    have is : MarketOf d.after d.pid dex k ↔ MarketOf d.c d.pid dex k := by
      unfold MarketOf marketAt
      simp only [owner, size, marker, market.2.2, dexSame]
    have not_portfolio : ∀ c', (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat → ¬ PortfolioOf c' d.pid dex k := by
      intro c' s p
      exact absurd (p.2.1.symm.trans s) (by decide)
    have money : (marketAt d.after k).realizedPool.toNat + (marketAt d.after k).crossMarginBuffer.toNat +
          (marketAt d.after k).rewardAccrued.toNat + (marketAt d.after k).bankruptcyBuffer.toNat =
        (marketAt d.c k).realizedPool.toNat + (marketAt d.c k).crossMarginBuffer.toNat +
          (marketAt d.c k).rewardAccrued.toNat + (marketAt d.c k).bankruptcyBuffer.toNat := by
      unfold marketAt
      exact sum
    unfold owedBy
    simp only [ite_eq_right (not_portfolio _ market.2.1), ite_eq_right (not_portfolio _ (size.trans market.2.1)), is,
      money]
  refine ⟨?_, fun j out => ?_⟩
  · simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mine, token]
  · have ne : j ≠ k := by simpa using out
    have h := other j ne
    have m : MarketOf d.after d.pid dex j = MarketOf d.c d.pid dex j := by
      unfold MarketOf marketAt
      rw [h]
    have p : PortfolioOf d.after d.pid dex j = PortfolioOf d.c d.pid dex j := by
      unfold PortfolioOf portfolioAt
      rw [h]
    unfold owedBy
    simp only [marketAt, portfolioAt, h, m, p]

theorem resolve_money :
    ∀ d : ResolveCall, d.ok →
    ∀ dex vault, MoneyBooked d.pid dex vault [d.mkt.key] d.c d.after := by
  intro d ok dex vault
  obtain ⟨after, data, record, only⟩ := resolve_after d ok
  obtain ⟨_, _, ⟨_, old⟩, _, _, _, _, room⟩ := (resolve_meets_iff d).mp (resolve_met d ok)
  have now : d.after.acctOrEmpty d.mkt.key = d.mkt.new := rfl
  have changed : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = settled d.resolved := by
    rw [now]
    exact after
  have kept : (settled d.resolved).dex = d.mkt.before.dex ∧
      (settled d.resolved).oracleAuth = d.mkt.before.oracleAuth := by
    unfold settled Percolator.Core.Audit.Resolve.handOn
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  obtain ⟨_, owned, size, marker⟩ := record
  obtain ⟨_, oldOwned, oldSize, oldMarker⟩ := old
  refine balanced_market d only ok (owned.trans oldOwned.symm) (size.trans oldSize.symm)
    ⟨oldOwned, oldSize, oldMarker⟩ marker ?_ ?_ ?_ dex vault
  · rw [changed]
    exact kept.1
  · have key := congrArg Rec.Market.oracleAuth changed
    rw [kept.2] at key
    exact congrArg Pubkey.w2 key
  · simp only [changed, settled_sum d.resolved room]
    rfl

end Percolator.Core.Audit.Resolve
