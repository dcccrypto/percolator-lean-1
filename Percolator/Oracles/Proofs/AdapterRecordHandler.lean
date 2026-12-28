import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Oracles.Audit.AdapterRecord
import Percolator.Oracles.Proofs.AdapterRecordImpl
import Percolator.Oracles.Proofs.FeedBounds

/-!
# Percolator.Oracles.Proofs.AdapterRecordHandler

The handler of a record: what it reads and writes, in the words of `Audit/AdapterRecord.lean`, and how the program gets
to it.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRecordHandler

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.CheckedDispatch LeanSVM.Input HandlerContract ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler
open Percolator.Oracles.Proofs
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open Percolator.Oracles.Audit.AdapterRecord

variable {quote : Bool} {format : UInt8} {read : Limits → Query (Fin 2) 2 Reading}

def adapterSpec : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := Rec.Adapter.size,
    exactSize := some Rec.Adapter.size, tag := some (0, MAGIC_ADAPTER) }

theorem safe (time now : UInt64) : (recordHandler quote format read time now).toUpdateN.Safe := by
  refine (recordHandler quote format read time now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => adapterSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  cases quote
  all_goals
    simp only [recordHandler, putSide, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_cons,
      List.not_mem_nil, or_false, Bool.false_eq_true, ↓reduceIte]
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [adapterSpec]
      decide

theorem bind_inv {α β : Type} {q : Query (Fin 2) 2 α} {f : α → Query (Fin 2) 2 β} {x : Query.Inputs (Fin 2)} {y : β}
    (h : (q >>= f).eval x = .ok y) : ∃ a, q.eval x = .ok a ∧ (f a).eval x = .ok y := by
  change (q.eval x >>= fun a => (f a).eval x) = .ok y at h
  cases e : q.eval x with
  | error =>
    rw [e] at h
    exact nomatch h
  | ok a =>
    rw [e] at h
    exact ⟨a, rfl, h⟩

theorem check_inv {b : Bool} {err : UInt64} {x : Query.Inputs (Fin 2)} {u : Unit}
    (h : (Query.check (l := 2) (ι := Fin 2) b err).eval x = .ok u) : b = true := by
  change (if b then Except.ok () else .error err) = .ok u at h
  cases b
  · exact nomatch h
  · rfl

theorem word_inv {i : Fin 2} {o v : UInt64} {x : Query.Inputs (Fin 2)}
    (h : (Query.word (l := 2) i o).eval x = .ok v) : byteArrayReadU64 (x.acct i).data o.toNat = v :=
  Except.ok.inj h

theorem byte_inv {i : Fin 2} {o : UInt64} {v : UInt8} {x : Query.Inputs (Fin 2)}
    (h : (Query.byte (l := 2) i o).eval x = .ok v) : byteArrayRead (x.acct i).data o.toNat = v :=
  Except.ok.inj h

theorem same_inv {a b : Key (Fin 2)} {v : Bool} {x : Query.Inputs (Fin 2)}
    (h : (Query.same (l := 2) a b).eval x = .ok v) : decide (a.get x = b.get x) = v :=
  Except.ok.inj h

/-- Reading the seven words of a side gives the page's `side`. -/
theorem side_run (quote : Bool) (x : Query.Inputs (Fin 2)) :
    (sideQ (l := 2) (0 : Fin 2) (if quote then Rec.Adapter.quoteSeenOff else Rec.Adapter.baseSeenOff)).eval x =
      .ok (side (Rec.Adapter.readBytes (x.acct 0).data) quote) := by
  cases quote
  all_goals rfl

/-! ### Reading the accounts -/

theorem side_inv {x : Query.Inputs (Fin 2)} {s : Side} (h : (sideQ (l := 2) (0 : Fin 2)
    (if quote then Rec.Adapter.quoteSeenOff else Rec.Adapter.baseSeenOff)).eval x = .ok s) :
    s = side (Rec.Adapter.readBytes (x.acct 0).data) quote :=
  Except.ok.inj (h.symm.trans (side_run quote x))

/-- What the reads of `recordRead` found. -/
theorem read_ok {time now : UInt64} {x : Query.Inputs (Fin 2)} {v : RecordView}
    (h : (recordRead quote format time now read).eval x = .ok v) :
    let d := (x.acct 0).data
    let a := Rec.Adapter.readBytes d
    (quote = true → byteArrayRead d Rec.Adapter.flagsOff.toNat &&& FLAG_HAS_QUOTE ≠ 0) ∧
    byteArrayRead d (if quote then Rec.Adapter.quoteFeedTypeOff else Rec.Adapter.feedTypeOff).toNat = format ∧
    x.key 1 = (Key.field 0 (if quote then Rec.Adapter.quoteFeedOff else Rec.Adapter.feedAccountOff)).get x ∧
    (x.acct 1).owner = (Key.field 0 (if quote then Rec.Adapter.quoteFeedOwnerOff else Rec.Adapter.feedOwnerOff)).get x ∧
    (read ⟨⟨now, time⟩, a.maxFeedAge, a.maxConfBps⟩).eval x = .ok v.reading ∧
    v.before.side = side a quote ∧ v.before.average.value = a.average ∧
    v.before.average.movedAt = a.movedAt ∧ v.alpha = a.ewmaAlphaBps ∧
    v.maxDev = a.ewmaMaxDevBps := by
  unfold recordRead at h
  obtain ⟨flags, hflags, h⟩ := bind_inv h
  obtain ⟨_, c1, h⟩ := bind_inv h
  obtain ⟨kind, hkind, h⟩ := bind_inv h
  obtain ⟨_, c2, h⟩ := bind_inv h
  obtain ⟨s1, hs1, h⟩ := bind_inv h
  obtain ⟨_, c3, h⟩ := bind_inv h
  obtain ⟨s2, hs2, h⟩ := bind_inv h
  obtain ⟨_, c4, h⟩ := bind_inv h
  obtain ⟨side, hside, h⟩ := bind_inv h
  obtain ⟨value, hvalue, h⟩ := bind_inv h
  obtain ⟨movedAt, hmoved, h⟩ := bind_inv h
  obtain ⟨alpha, halpha, h⟩ := bind_inv h
  obtain ⟨maxDev, hdev, h⟩ := bind_inv h
  obtain ⟨maxAge, hage, h⟩ := bind_inv h
  obtain ⟨maxConf, hconf, h⟩ := bind_inv h
  obtain ⟨reading, hread, h⟩ := bind_inv h
  cases Except.ok.inj h
  cases byte_inv hflags
  cases byte_inv hkind
  cases same_inv hs1
  cases same_inv hs2
  cases word_inv hvalue
  cases word_inv hmoved
  cases word_inv halpha
  cases word_inv hdev
  cases word_inv hage
  cases word_inv hconf
  have k1 := check_inv c1
  have k2 := check_inv c2
  have k3 := check_inv c3
  have k4 := check_inv c4
  refine ⟨?_, by simpa using k2, of_decide_eq_true k3, of_decide_eq_true k4, hread, side_inv ?_,
    rfl, rfl, rfl, rfl⟩
  · intro q
    subst q
    simpa using k1
  · cases quote
    all_goals exact hside

/-- The fields that a record writes. -/
def puts (quote : Bool) (a : Rec.Adapter) (r : Reading) (slot : UInt64) : List Rec.Adapter.Put :=
  let s := record (side a quote) r slot
  let before : Average := ⟨a.average, a.movedAt⟩
  let after := if quote then before else average (side a quote) r before a.ewmaAlphaBps a.ewmaMaxDevBps slot
  let live := if s.live then 1 else 0
  (if quote then [.quoteLookedAt s.lookedAt, .quoteTime s.time, .quoteConf s.conf, .quotePrice s.price, .quoteId s.id,
    .quoteLive live, .quoteSeen s.seen]
  else [.baseLookedAt s.lookedAt, .baseTime s.time, .baseConf s.conf, .basePrice s.price, .baseId s.id,
    .baseLive live, .baseSeen s.seen]) ++ [.movedAt after.movedAt, .average after.value]

theorem fields_eq {time now : UInt64} {x : Query.Inputs (Fin 2)} {v : RecordView}
    (h : (recordRead quote format time now read).eval x = .ok v) :
    ((recordHandler quote format read time now).fields 0 v now (v.after quote now)).words =
      (Rec.Adapter.set (puts quote (Rec.Adapter.readBytes (x.acct 0).data) v.reading now)).words := by
  obtain ⟨_, _, _, _, _, side_, value, movedAt, alpha, dev⟩ := read_ok h
  simp only [recordHandler, putSide, Percolator.Oracles.Proofs.AdapterRecordImpl.after_eq, puts, average,
    ← side_, ← value, ← movedAt, ← alpha, ← dev]
  cases quote
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases moves v.before.side v.reading
    all_goals rfl
  · rfl

/-- A record reads its adapter and then the feed, which each reader reads inside. -/
theorem record_bounded (quote : Bool) (format : UInt8) (read : Limits → Query (Fin 2) 2 Reading)
    (feed : ∀ x : Query.Inputs (Fin 2), adapterSpec.Sat x 0 → ∀ lim, (read lim).bounded x)
    (time now : UInt64) : (recordHandler quote format read time now).toUpdateN.Bounded := by
  refine (recordHandler quote format read time now).toVerifiedHandlerN.bounded
    (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [recordHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  have inside := feed x adapter
  change (recordRead quote format time now read).bounded x
  unfold recordRead sideQ
  svm_query_bounds [Nat.add_zero, inside]
  all_goals
    cases quote
    all_goals exact adapter.fits (by decide) (by decide)

theorem customRead_bounded (x : Query.Inputs (Fin 2)) (_ : adapterSpec.Sat x 0) (lim : Limits) :
    (judged (l := 2) false (seeCustom 1) lim).bounded x :=
  ⟨FeedBounds.seeCustom_bounded x 1 _, fun _ _ => trivial⟩

theorem pythRead_bounded (quote : Bool) (x : Query.Inputs (Fin 2)) (adapter : adapterSpec.Sat x 0)
    (lim : Limits) : (pythReading (l := 2) lim quote).bounded x := by
  have flags : Rec.Adapter.flagsOff.toNat + 1 ≤ (UInt64.ofNat (x.acct 0).data.size).toNat :=
    adapter.fits (by decide) (by decide)
  have id : (Query.Key.field (0 : Fin 2)
      (if quote then Rec.Adapter.quoteFeedIdOff else Rec.Adapter.feedIdOff)).fits x := by
    cases quote
    all_goals exact adapter.fits (by decide) (by decide)
  exact ⟨flags, fun _ _ => ⟨FeedBounds.seePyth_bounded x 1 _ _ _ id, fun _ _ => trivial⟩⟩

theorem chainlinkRead_bounded (x : Query.Inputs (Fin 2)) (_ : adapterSpec.Sat x 0) (lim : Limits) :
    (judged (l := 2) true (seeChainlink 1) lim).bounded x :=
  ⟨FeedBounds.seeChainlink_bounded x 1 _, fun _ _ => trivial⟩

theorem switchboardRead_bounded (x : Query.Inputs (Fin 2)) (_ : adapterSpec.Sat x 0) (lim : Limits) :
    (judged (l := 2) false (seeSwitchboard 1) lim).bounded x :=
  ⟨FeedBounds.seeSwitchboard_bounded x 1 _, fun _ _ => trivial⟩

theorem customBase_bounded (time now : UInt64) :
    (recordHandler false FEED_CUSTOM (judged false (seeCustom 1)) time now).toUpdateN.Bounded :=
  record_bounded _ _ _ customRead_bounded _ _
theorem customQuote_bounded (time now : UInt64) :
    (recordHandler true FEED_CUSTOM (judged false (seeCustom 1)) time now).toUpdateN.Bounded :=
  record_bounded _ _ _ customRead_bounded _ _
theorem pythBase_bounded (time now : UInt64) :
    (recordHandler false FEED_PYTH_V2 (fun lim => pythReading lim false) time now).toUpdateN.Bounded :=
  record_bounded _ _ _ (pythRead_bounded false) _ _
theorem pythQuote_bounded (time now : UInt64) :
    (recordHandler true FEED_PYTH_V2 (fun lim => pythReading lim true) time now).toUpdateN.Bounded :=
  record_bounded _ _ _ (pythRead_bounded true) _ _
theorem chainlinkBase_bounded (time now : UInt64) :
    (recordHandler false FEED_CHAINLINK (judged true (seeChainlink 1)) time now).toUpdateN.Bounded :=
  record_bounded _ _ _ chainlinkRead_bounded _ _
theorem chainlinkQuote_bounded (time now : UInt64) :
    (recordHandler true FEED_CHAINLINK (judged true (seeChainlink 1)) time now).toUpdateN.Bounded :=
  record_bounded _ _ _ chainlinkRead_bounded _ _
theorem switchboardBase_bounded (time now : UInt64) :
    (recordHandler false FEED_SWITCHBOARD (judged false (seeSwitchboard 1)) time now).toUpdateN.Bounded :=
  record_bounded _ _ _ switchboardRead_bounded _ _
theorem switchboardQuote_bounded (time now : UInt64) :
    (recordHandler true FEED_SWITCHBOARD (judged false (seeSwitchboard 1)) time now).toUpdateN.Bounded :=
  record_bounded _ _ _ switchboardRead_bounded _ _

/-! ### How the program gets there -/

/-- `[2, kind]` as `Adapter.record` runs it. -/
def kinds : List (UInt8 × (Ptr → SolanaM Unit)) :=
  [(0, recordCustomBase), (1, recordPythBase), (2, recordChainlinkBase), (3, recordSwitchboardBase),
   (4, recordCustomQuote), (5, recordPythQuote), (6, recordChainlinkQuote), (7, recordSwitchboardQuote)]

/-- `Record` chooses by the second byte: the format and the side. -/
theorem record_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st : SvmState} (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem) :
    Adapter.record ACC_MEM_LO st =
      if 2 ≤ ix.size then
        CheckedDispatch.selectOp kinds OErr.badFeedFormat (byteArrayRead ix 1) ACC_MEM_LO st
      else .err Err.invalidInstructionData st := by
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have size : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  unfold Adapter.record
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
    rfl
  · have short : ¬ UInt64.ofNat ix.size ≥ 2 := fun h => long (size ▸ UInt64.le_iff_toNat_le.mp h)
    simp only [ite_eq_right long, SolanaM.require, decide_eq_false short, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, SolanaM.bind, SolanaM.fail]

/-- One of the eight record entries ran. -/
theorem record_row {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Adapter.record c ms sg ix pid c' calls) :
    2 ≤ ix.size ∧ ∃ h, (byteArrayRead ix 1, h) ∈ kinds ∧ RanCalling h c ms sg ix pid c' calls := by
  obtain ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done,
    after, recorded⟩ := ran
  rw [record_run bounds same] at done
  split at done
  rotate_left
  · exact nomatch done
  rename_i long
  obtain ⟨h, member, ok⟩ := (CheckedDispatch.selectOp_iff (by decide)).mp done
  exact ⟨long, h, member, st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy,
    unlinked, ok, after, recorded⟩

theorem routedRecord : Attempt.Routes Adapter.dispatch 2 Adapter.record := by
  intro c ms sg ix pid st bounds same nonEmpty op
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have long : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [show (UInt64.ofNat ix.size).toNat = ix.size from b.ixSlice_len_toNat]
    exact nonEmpty)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 2 := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 nonEmpty
    rw [op] at h
    exact (congrFun same _).trans h
  unfold Adapter.dispatch
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  rfl

end Percolator.Oracles.Proofs.AdapterRecordHandler
