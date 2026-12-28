import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Oracles.Audit.EwmaCrank
import Percolator.Oracles.Proofs.AdapterCrankPromises
import Percolator.Oracles.Proofs.AdapterRead
import Percolator.Oracles.Proofs.EwmaInit

/-!
# Percolator.Oracles.Proofs.EwmaHandler

What the proofs of the crank of the EWMA oracle start from: how the second byte of the data chooses the handler, and
what a feed's reading is worth.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaHandler
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.EwmaOracle
open Percolator.Oracles.Audit.EwmaCrank (Judged)

/-! ### From the second byte to the handler -/

/-- An instruction whose second byte chooses one of `kinds`. -/
theorem second_byte {run : Ptr → SolanaM Unit} (kinds : CheckedDispatch.OpcodeRows)
    (is : run = fun input => do
      let (_, _, ix, _) ← parseIxOnly input
      SolanaM.require (ix.len >= 2) Err.invalidInstructionData
      let kind ← loadU8 ix.ptr 1
      CheckedDispatch.selectOp kinds OErr.badFeedFormat kind input)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {st : SvmState}
    (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem) :
    run ACC_MEM_LO st =
      if 2 ≤ ix.size then CheckedDispatch.selectOp kinds OErr.badFeedFormat (byteArrayRead ix 1) ACC_MEM_LO st
      else .err Err.invalidInstructionData st := by
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have size : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  rw [is]
  dsimp only
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  by_cases long : 2 ≤ ix.size
  · have le : UInt64.ofNat ix.size ≥ 2 := UInt64.le_iff_toNat_le.mpr (by
      rw [size]
      exact long)
    have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 := by
      have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 1) = byteArrayRead ix 1 :=
        TxBuilderAuto.readIxByte b 1 long
      exact (congrFun same _).trans h
    simp only [ite_eq_left long, SolanaM.require, decide_eq_true le, ↓reduceIte, Bind.bind, SolanaM.bind,
      SolanaM.pure, loadU8, rawLoadU8]
    rw [byte]
  · have short : ¬ UInt64.ofNat ix.size ≥ 2 := fun h => long (size ▸ UInt64.le_iff_toNat_le.mp h)
    simp only [ite_eq_right long, SolanaM.require, decide_eq_false short, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, SolanaM.bind, SolanaM.fail]

/-- The instruction ran one of its kinds. -/
theorem kind_ran {run : Ptr → SolanaM Unit} {kinds : CheckedDispatch.OpcodeRows}
    (unique : (kinds.map Prod.fst).Nodup) {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {calls : List CpiCall}
    (chooses : ∀ {st : SvmState}, st.mem = (serializeTx c ms sg ix pid).mem → run ACC_MEM_LO st =
      if 2 ≤ ix.size then CheckedDispatch.selectOp kinds OErr.badFeedFormat (byteArrayRead ix 1) ACC_MEM_LO st
      else .err Err.invalidInstructionData st)
    (ran : RanCalling run c ms sg ix pid c' calls) :
    2 ≤ ix.size ∧ ∃ h, (byteArrayRead ix 1, h) ∈ kinds ∧ RanCalling h c ms sg ix pid c' calls := by
  obtain ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done,
    after, recorded⟩ := ran
  rw [chooses same] at done
  split at done
  rotate_left
  · exact nomatch done
  rename_i long
  obtain ⟨h, member, ok⟩ := (CheckedDispatch.selectOp_iff unique).mp done
  exact ⟨long, h, member, st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy,
    unlinked, ok, after, recorded⟩

/-- How the first byte of the data chooses the instruction. -/
theorem first_byte {op : UInt8} {run : Ptr → SolanaM Unit}
    (is : ∀ st, CheckedDispatch.selectOp [(0, initOracle), (1, handleCrank)]
      PErr.invalidInstruction op ACC_MEM_LO st = run ACC_MEM_LO st) :
    Attempt.Routes EwmaOracle.dispatch op run := by
  intro c ms sg ix pid st bounds same nonEmpty byte
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have long : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [show (UInt64.ofNat ix.size).toNat = ix.size from b.ixSlice_len_toNat]
    exact nonEmpty)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = op := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 nonEmpty
    rw [byte] at h
    exact (congrFun same _).trans h
  rw [show EwmaOracle.dispatch ACC_MEM_LO st = CheckedDispatch.dispatchRows
      [(0, initOracle), (1, handleCrank)] PErr.invalidInstruction ACC_MEM_LO st from
    congrFun (DslEvent.verifiedBody_eq _ _ : EwmaOracle.dispatch ACC_MEM_LO = _) st]
  unfold CheckedDispatch.dispatchRows
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  exact is st

theorem routedCrank : Attempt.Routes EwmaOracle.dispatch 1 handleCrank := first_byte fun _ => rfl

/-- `entry` runs the handler `h` of the time and the slot. Pyth and Chainlink read the unix time. -/
def Runs {k n : Nat} {S O : Type} (h : UInt64 → UInt64 → Handler k (Fin n) 2 S O) (entry : Ptr → SolanaM Unit) : Prop :=
  entry = Handler.entryTimed (fun now => h now.unixTime now.slot) Handler.getClockNow PErr.aliasedAccounts ∨
    ∃ g, (∀ time, h time = g) ∧ entry = Handler.entry g getClockSlot PErr.aliasedAccounts

section
variable {k n : Nat} {S O : Type} {h : UInt64 → UInt64 → Handler k (Fin n) 2 S O} {entry : Ptr → SolanaM Unit}

theorem Runs.ran (runs : Runs h entry) {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix) (small : n < 2 ^ 64)
    (ran : RanCalling entry c ms sg ix pid c' calls) :
    RanCalling (Handler.entry (h c.unixTimestamp) getClockSlot PErr.aliasedAccounts) c ms sg ix pid c' calls := by
  rcases runs with rfl | ⟨g, same, rfl⟩
  · exact Handler.untimed (fun now => h now.unixTime now.slot) bounds ran small
  · rw [same]
    exact ran

theorem Runs.start (runs : Runs h entry) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (returns : Handler.ReturnData)
    (bounds : AgaveTxBounds c ms sg ix) (enough : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) :
    entry ACC_MEM_LO (Handler.start c ms sg ix pid cpi linked returns) =
      Handler.entry (h c.unixTimestamp) getClockSlot PErr.aliasedAccounts ACC_MEM_LO
        (Handler.start c ms sg ix pid cpi linked returns) := by
  rcases runs with rfl | ⟨g, same, rfl⟩
  · exact Handler.entryTimed_start (fun now => h now.unixTime now.slot) PErr.aliasedAccounts cpi linked returns bounds
      enough unique
  · rw [same]
end

/-- A handler refuses an account that is given twice. -/
theorem apart {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    (b : TxSlotBundle d.c d.metas d.sg d.ix d.pid d.metas.length)
    (slots : ∀ i : Fin n, b.nonDup (VerifiedHandler.prefixIndex n d.enough i) = true ∧
      b.key (VerifiedHandler.prefixIndex n d.enough i) = d.key i) (i j : Fin n) (ne : i ≠ j) : d.key i ≠ d.key j :=
  fun same => ne (Fin.ext (show i.val = j.val from txAccSpecs_nonDup_unique d.c d.metas d.sg
    (VerifiedHandler.prefixIndex n d.enough i).isLt (VerifiedHandler.prefixIndex n d.enough j).isLt
    (b.hNonDup _ (slots i).1) (b.hNonDup _ (slots j).1) same))

/-! ### What a reading is worth -/

theorem quote_iff {n l : Nat} {see : Now → Query (Fin n) l Seen} {pyth : Bool} {now : Now} {maxAge : UInt64}
    {x : Query.Inputs (Fin n)} {q : Quote} :
    (quoteOf pyth now maxAge see).eval x = .ok q ↔ ∃ s, (see now).eval x = .ok s ∧ Judged pyth now maxAge s q := by
  unfold quoteOf Judged
  constructor
  · intro h
    svm_query_ok [Nat.add_zero] at h
    obtain ⟨s, read, formed, sound, rfl⟩ := h
    refine ⟨s, read, formed, rfl, rfl, ?_, fun fresh => ?_⟩
    · rw [← AdapterRead.young]
      exact Bool.and_eq_true_iff
    · rw [show (s.dated && freshAt pyth now s.time maxAge) = true from fresh] at sound
      simpa only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] using sound
  · rintro ⟨s, read, formed, price, conf, fresh, fits⟩
    rw [← AdapterRead.young] at fresh
    refine Query.query_bind.mpr ⟨s, read, ?_⟩
    have same : q.fresh = (s.dated && freshAt pyth now s.time maxAge) :=
      Bool.eq_iff_iff.mpr (fresh.trans Bool.and_eq_true_iff.symm)
    have sound : (!(s.dated && freshAt pyth now s.time maxAge) ||
        (decide (s.price > 0) && decide (s.price ≤ Percolator.MAX_PRICE))) = true := by
      rw [← same]
      cases f : q.fresh
      · rfl
      · have := fits f
        rw [price] at this
        simp [this.1, this.2]
    refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr formed, ?_⟩
    refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr sound, ?_⟩
    rw [← same, ← price, ← conf]
    rfl

theorem other {a b c : UInt8} (is : a = b) (ne : b ≠ c := by decide) : a ≠ c := is ▸ ne

theorem ite_min (x y : UInt64) : (if x < y then x else y).toNat = min x.toNat y.toNat := by
  split
  · rename_i h
    have := UInt64.lt_iff_toNat_lt.mp h
    omega
  · rename_i h
    have := mt UInt64.lt_iff_toNat_lt.mpr h
    omega

end Percolator.Oracles.Proofs.EwmaHandler
