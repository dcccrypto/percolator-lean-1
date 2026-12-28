import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.TypedRecord
import Percolator.Matchers.Audit.LimitBook
import Percolator.LimitBook.Proofs.RecordLemmas
import Percolator.LimitBook
import Percolator.LimitBook.Proofs.QuoteLoop
import Percolator.LimitBook.Proofs.QuoteSound
import LeanSVM.Verify.DslEvent
import Percolator.Matchers.Proofs.LimitBook

/-! # Proofs of the Limit order book's the quote -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslIxSysvar LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract Percolator Percolator.LimitBook
open Percolator.Declared

/-! ### The calling instruction -/

/-- What `fromPercolator` compares, on a book of 896 bytes, is what the promise says. -/
theorem fromPercolator_eval (x : Inputs (Fin 3)) (small : (x.acct 2).data.size < 2 ^ 64) :
    (fromPercolator (l := 64)).eval x = .ok () ↔
      x.key 2 = instructionsKey ∧
        Audit.CallerIs (x.acct 2).data (Audit.view (x.acct 0).data).head.percolatorProg
          (Audit.view (x.acct 0).data).head.dex (x.key 1) (x.key 0) := by
  have u16 : LeanSVM.Verify.byteArrayReadU16 = DslIxSysvar.byteArrayReadU16 := rfl
  unfold fromPercolator Audit.CallerIs
  rw [u16]
  query_ok [readKey, queryU16, Query.size, Head.q.dex, Head.q.percolatorProg]
  refine and_congr_right fun _ => ?_
  have dex : byteArrayReadPubkey (x.acct 0).data (UInt64.toNat 208) = (Audit.view (x.acct 0).data).head.dex := rfl
  have prog : byteArrayReadPubkey (x.acct 0).data (UInt64.toNat 176) =
      (Audit.view (x.acct 0).data).head.percolatorProg := rfl
  simp only [dex, prog]
  generalize (Audit.view (x.acct 0).data).head.dex = dexKey
  generalize (Audit.view (x.acct 0).data).head.percolatorProg = progKey
  generalize (x.acct 2).data = data at small ⊢
  have size : (UInt64.ofNat data.size).toNat = data.size := by
    rw [UInt64.toNat_ofNat']; omega
  have le6 : (6 : UInt64) ≤ UInt64.ofNat data.size ↔ 6 ≤ data.size := by
    rw [UInt64.le_iff_toNat_le, size]; rfl
  rw [le6]
  refine and_congr_right fun six => ?_
  have up : ∀ a : UInt16, a.toUInt64.toNat = a.toNat := fun a => UInt16.toNat_toUInt64 a
  have lim : ∀ a : UInt16, a.toNat < 65536 := fun a => a.toNat_lt
  have last : (UInt64.ofNat data.size - 2).toNat = data.size - 2 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, size]; exact Nat.le_trans (by decide) six), size]
    rfl
  rw [last, show UInt64.toNat 0 = 0 from rfl]
  generalize DslIxSysvar.byteArrayReadU16 data 0 = count
  generalize DslIxSysvar.byteArrayReadU16 data (data.size - 2) = cur
  have := lim cur
  have slot : (2 + cur.toUInt64 * 2).toNat = 2 + cur.toNat * 2 := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  rw [slot]
  generalize DslIxSysvar.byteArrayReadU16 data (2 + cur.toNat * 2) = start
  have := lim start
  have first : start.toUInt64.toNat = start.toNat := up start
  rw [first]
  generalize DslIxSysvar.byteArrayReadU16 data start.toNat = n
  have := lim n
  have o3 : (start.toUInt64 + 3).toNat = start.toNat + 3 := by
    simp (disch := omega) only [UInt64.toNat_add, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have o102 : (start.toUInt64 + 102).toNat = start.toNat + 102 := by
    simp (disch := omega) only [UInt64.toNat_add, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have o168 : (start.toUInt64 + 168).toNat = start.toNat + 168 := by
    simp (disch := omega) only [UInt64.toNat_add, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have oprog : (start.toUInt64 + 2 + n.toUInt64 * 33).toNat = start.toNat + 2 + n.toNat * 33 := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have olen : (start.toUInt64 + 34 + n.toUInt64 * 33).toNat = start.toNat + 34 + n.toNat * 33 := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have oop : (start.toUInt64 + 36 + n.toUInt64 * 33).toNat = start.toNat + 36 + n.toNat * 33 := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have oend : (start.toUInt64 + 37 + n.toUInt64 * 33).toNat = start.toNat + 37 + n.toNat * 33 := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  rw [o3, o102, o168, oprog, olen, oop]
  generalize DslIxSysvar.byteArrayReadU16 data (start.toNat + 34 + n.toNat * 33) = length
  have c1 : cur.toUInt64 < count.toUInt64 ↔ cur.toNat < count.toNat := by
    rw [UInt64.lt_iff_toNat_lt, up, up]
  have c2 : 2 + cur.toUInt64 * 2 + 2 ≤ UInt64.ofNat data.size ↔ 2 + cur.toNat * 2 + 2 ≤ data.size := by
    rw [UInt64.le_iff_toNat_le, size, UInt64.toNat_add, slot, Nat.mod_eq_of_lt (by simp; omega)]; rfl
  have c3 : start.toUInt64 + 2 ≤ UInt64.ofNat data.size ↔ start.toNat + 2 ≤ data.size := by
    rw [UInt64.le_iff_toNat_le, size, UInt64.toNat_add, up, Nat.mod_eq_of_lt (by simp; omega)]; rfl
  have c4 : (8 : UInt64) ≤ n.toUInt64 ↔ 8 ≤ n.toNat := by rw [UInt64.le_iff_toNat_le, up]; rfl
  have c5 : n.toUInt64 ≤ 64 ↔ n.toNat ≤ 64 := by rw [UInt64.le_iff_toNat_le, up]; rfl
  have c6 : start.toUInt64 + 37 + n.toUInt64 * 33 ≤ UInt64.ofNat data.size ↔
      start.toNat + 37 + n.toNat * 33 ≤ data.size := by
    rw [UInt64.le_iff_toNat_le, size, oend]
  have c7 : (1 : UInt64) ≤ length.toUInt64 ↔ 1 ≤ length.toNat := by rw [UInt64.le_iff_toNat_le, up]; rfl
  simp only [c1, c2, c3, c4, c5, c6, c7, and_assoc]

theorem fromPercolator_bounded (x : Inputs (Fin 3)) (book : UInt64.ofNat (x.acct 0).data.size = 896) :
    (fromPercolator (l := 64)).bounded x := by
  unfold fromPercolator
  generalize whole : UInt64.ofNat (x.acct 2).data.size = S
  have room : ∀ (off : UInt64) (w : Nat), off.toNat + w ≤ S.toNat → Query.Fits x 2 off w := fun off w h => by
    show off.toNat + w ≤ (UInt64.ofNat (x.acct 2).data.size).toNat
    rw [whole]; exact h
  have up : ∀ a : UInt16, a.toUInt64.toNat = a.toNat := fun a => UInt16.toNat_toUInt64 a
  have lim : ∀ a : UInt16, a.toNat < 65536 := fun a => a.toNat_lt
  refine bind_bounded _ _ x trivial fun _ _ => ?_
  refine bind_bounded _ _ x trivial fun _ _ => ?_
  refine bind_bounded _ _ x trivial fun size sized => ?_
  obtain rfl : S = size := whole.symm.trans (Except.ok.inj sized)
  refine bind_bounded _ _ x trivial fun _ c6 => ?_
  have six : 6 ≤ S.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Query.check_ok.mp c6))
  refine bind_bounded _ _ x (room 0 2 (by simp; omega)) fun count _ => ?_
  have last : (S - 2).toNat = S.toNat - 2 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact Nat.le_trans (by decide) six)]
    rfl
  refine bind_bounded _ _ x (room (S - 2) 2 (by omega)) fun cur _ => ?_
  try dsimp only
  have := lim cur
  refine bind_bounded _ _ x trivial fun _ c1 => ?_
  have c1' := Query.check_ok.mp c1
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c1'
  have slot : (2 + cur.toUInt64 * 2).toNat = 2 + cur.toNat * 2 := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have inTable : 2 + cur.toNat * 2 + 2 ≤ S.toNat := by
    have h := UInt64.le_iff_toNat_le.mp c1'.2
    rwa [UInt64.toNat_add, slot, Nat.mod_eq_of_lt (by simp; omega)] at h
  refine bind_bounded _ _ x (room (2 + cur.toUInt64 * 2) 2 (by omega)) fun start _ => ?_
  try dsimp only
  have := lim start
  have first : start.toUInt64.toNat = start.toNat := up start
  refine bind_bounded _ _ x trivial fun _ c2 => ?_
  have h2 : start.toNat + 2 ≤ S.toNat := by
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Query.check_ok.mp c2))
    rwa [UInt64.toNat_add, first, Nat.mod_eq_of_lt (by simp; omega)] at h
  refine bind_bounded _ _ x (room start.toUInt64 2 (by omega)) fun n _ => ?_
  try dsimp only
  have := lim n
  refine bind_bounded _ _ x trivial fun _ c3 => ?_
  have c3' := Query.check_ok.mp c3
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at c3'
  have oend : (start.toUInt64 + 37 + n.toUInt64 * 33).toNat = start.toNat + 37 + n.toNat * 33 := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have all : start.toNat + 37 + n.toNat * 33 ≤ S.toNat := oend ▸ UInt64.le_iff_toNat_le.mp c3'.2
  have key : ∀ off : UInt64, off.toNat + 32 ≤ S.toNat → (Key.field 2 off : Key (Fin 3)).fits x := fun off h =>
    room off 32 h
  have o3 : (start.toUInt64 + 3).toNat = start.toNat + 3 := by
    simp (disch := omega) only [UInt64.toNat_add, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have o102 : (start.toUInt64 + 102).toNat = start.toNat + 102 := by
    simp (disch := omega) only [UInt64.toNat_add, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have o168 : (start.toUInt64 + 168).toNat = start.toNat + 168 := by
    simp (disch := omega) only [UInt64.toNat_add, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have oprog : (start.toUInt64 + 2 + n.toUInt64 * 33).toNat = start.toNat + 2 + n.toNat * 33 := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have olen : (start.toUInt64 + 34 + n.toUInt64 * 33).toNat = start.toNat + 34 + n.toNat * 33 := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have oop : (start.toUInt64 + 36 + n.toUInt64 * 33).toNat = start.toNat + 36 + n.toNat * 33 := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, up, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  have eight : 8 ≤ n.toNat := by
    have h := UInt64.le_iff_toNat_le.mp c3'.1.1
    rwa [up] at h
  refine bind_bounded _ _ x ⟨key _ (by omega), Head.fits_q.dex book (by decide)⟩ fun _ _ => ?_
  refine bind_bounded _ _ x trivial fun _ _ => ?_
  refine bind_bounded _ _ x ⟨key _ (by omega), trivial⟩ fun _ _ => ?_
  refine bind_bounded _ _ x trivial fun _ _ => ?_
  refine bind_bounded _ _ x ⟨key _ (by omega), trivial⟩ fun _ _ => ?_
  refine bind_bounded _ _ x trivial fun _ _ => ?_
  refine bind_bounded _ _ x ⟨key _ (by omega), Head.fits_q.percolatorProg book (by decide)⟩ fun _ _ => ?_
  refine bind_bounded _ _ x trivial fun _ _ => ?_
  refine bind_bounded _ _ x (room _ 2 (by omega)) fun length _ => ?_
  try dsimp only
  refine bind_bounded _ _ x trivial fun _ _ => ?_
  exact bind_bounded _ _ x (room _ 1 (by omega)) fun _ _ => trivial

/-! ### What the handler reads -/

/-- The number of rows, as the handler reads it. -/
abbrev countOf (ix : ByteArray) : UInt64 := (byteArrayRead ix 1).toUInt64

/-- The portfolio is the owner's, of the book's DEX and Percolator, and names this book. -/
def PortfolioFits (x : Inputs (Fin 3)) : Prop :=
  (x.acct 1).lamports ≠ 0 ∧ (x.acct 1).owner = (Audit.view (x.acct 0).data).head.percolatorProg ∧
    byteArrayReadPubkey (x.acct 1).data Rec.Portfolio.dexOff.toNat = (Audit.view (x.acct 0).data).head.dex ∧
    byteArrayReadPubkey (x.acct 1).data Rec.Portfolio.ownerOff.toNat = (Audit.view (x.acct 0).data).head.owner ∧
    byteArrayReadPubkey (x.acct 1).data Rec.Portfolio.matcherCtxOff.toNat = x.key 0

/-- What the handler keeps of the request. -/
def batchOf (slot time : UInt64) (ix : ByteArray) : Batch := ⟨slot, time, byteArrayReadU64 ix 8, countOf ix⟩

theorem quote_read (slot time : UInt64) (x : Inputs (Fin 3)) (a : Batch) :
    (quoteHandler slot time).read.eval x = .ok a ↔
      ((1 ≤ countOf x.ix ∧ countOf x.ix ≤ 8) ∧ 16 + countOf x.ix * 48 ≤ UInt64.ofNat x.ix.size) ∧
        PortfolioFits x ∧ (fromPercolator (l := 64)).eval x = .ok () ∧ a = batchOf slot time x.ix := by
  unfold quoteHandler PortfolioFits
  dsimp only
  query_ok [Head.q.dex, Head.q.owner, Head.q.percolatorProg, Query.requireLamports]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (fromPercolator (l := 64)).eval x = .ok () ∧ batchOf slot time x.ix = a) ↔ _
  simp only [and_assoc, eq_comm (a := batchOf slot time x.ix)]
  exact Iff.rfl

/-- The number of rows as a number. -/
theorem count_ok (ix : ByteArray) (small : ix.size < 2 ^ 64) :
    ((1 ≤ countOf ix ∧ countOf ix ≤ 8) ∧ 16 + countOf ix * 48 ≤ UInt64.ofNat ix.size) ↔
      (1 ≤ (countOf ix).toNat ∧ (countOf ix).toNat ≤ 8) ∧ 16 + (countOf ix).toNat * 48 ≤ ix.size := by
  have byte : (countOf ix).toNat < 256 := by
    unfold countOf; rw [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _
  have size : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat']; omega
  have all : (16 + countOf ix * 48).toNat = 16 + (countOf ix).toNat * 48 := by
    simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.mod_eq_of_lt]
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, all, size]
  exact Iff.rfl

/-! ### The loop's premise, safe and bounded -/

theorem quote_checked (time : UInt64) :
    StepHandler.Checked (fun slot => quoteHandler slot time) (quoteLoop 0 Batch.slot Batch.time Batch.count) := by
  intro slot x a sat read
  obtain ⟨⟨⟨-, most⟩, fits⟩, -, -, rfl⟩ := (quote_read slot time x a).mp read
  have size : UInt64.ofNat (x.acct 0).data.size = 896 :=
    (sat _ (List.Mem.head _)).exactSize 896 rfl
  have byte : (countOf x.ix).toNat < 256 := by
    unfold countOf; rw [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _
  have eight : (countOf x.ix).toNat ≤ 8 := UInt64.le_iff_toNat_le.mp most
  have inside : 16 + (countOf x.ix).toNat * 48 ≤ x.ix.size := by
    have all : (16 + countOf x.ix * 48).toNat = 16 + (countOf x.ix).toNat * 48 := by
      simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.mod_eq_of_lt]
    have low := UInt64.le_iff_toNat_le.mp fits
    rw [all, UInt64.toNat_ofNat'] at low
    exact Nat.le_trans low (Nat.mod_le _ _)
  refine ⟨size, eight, ?_⟩
  change 16 + 48 * (countOf x.ix).toNat ≤ x.ix.size
  omega

theorem quote_safe (slot time : UInt64) : (quoteHandler slot time).toUpdateN.Safe := by
  refine (quoteHandler slot time).safe (tSpecs := fun _ => Head.accountOf bookSize { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl)
    (fun x a slot b long sat apart read computed _ => ?_)
  change Contract.Fits 896 (Head.set [.header 0, .seq b.seq]).words
  have every : ∀ f ∈ (Head.set [.header 0, .seq b.seq]).words, f.1.toNat + 8 ≤ 896 := by
    intro f hf
    simp [Head.set, Head.Put.writes, LeanSVM.Writes.put] at hf
    rcases hf with rfl | rfl | nothing
    · show (0 : UInt64).toNat + 8 ≤ 896
      decide
    · show (8 : UInt64).toNat + 8 ≤ 896
      decide
    · exact nomatch nothing
  exact every

theorem quote_bounded (slot time : UInt64) : (quoteHandler slot time).toUpdateN.Bounded := by
  refine (quoteHandler slot time).bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [quoteHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨trivial, show (0 : UInt64).toNat + 4 ≤ (896 : UInt64).toNat by decide⟩
    · exact ⟨trivial, show (0 : UInt64).toNat + 4 ≤ Rec.Portfolio.accountSize.toNat by decide⟩
  · have book : UInt64.ofNat (x.acct 0).data.size = 896 := (sat _ (List.Mem.head _)).exactSize 896 rfl
    have pfl : UInt64.ofNat (x.acct 1).data.size = Rec.Portfolio.accountSize :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize _ rfl
    have sixtyFour : 64 ≤ x.ix.size := long
    unfold quoteHandler
    dsimp only
    refine bind_bounded _ _ x (show 1 + 1 ≤ x.ix.size by omega) fun _ _ => ?_
    refine bind_bounded _ _ x (show 8 + 8 ≤ x.ix.size by omega) fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (requireLamports_bounded _ _ _) fun _ _ => ?_
    refine bind_bounded _ _ x ⟨trivial, Head.fits_q.percolatorProg book (by decide)⟩ fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x ⟨?_, Head.fits_q.dex book (by decide)⟩ fun _ _ => ?_
    · show AccountRegion.fits (UInt64.ofNat (x.acct 1).data.size).toNat _ 32
      rw [pfl]; decide
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x ⟨?_, Head.fits_q.owner book (by decide)⟩ fun _ _ => ?_
    · show AccountRegion.fits (UInt64.ofNat (x.acct 1).data.size).toNat _ 32
      rw [pfl]; decide
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x ⟨?_, trivial⟩ fun _ _ => ?_
    · show AccountRegion.fits (UInt64.ofNat (x.acct 1).data.size).toNat _ 32
      rw [pfl]; decide
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    exact bind_bounded _ _ x (fromPercolator_bounded x book) fun _ _ => trivial

/-! ### The header words -/

/-- The two words that the handler stores before the loop, in the words of the promise. -/
theorem start_view (data : ByteArray) (size : data.size = 896) (tagged : byteArrayReadU32 data 0 = Head.marker)
    (seq : UInt64) :
    let new := DslLifecycle.applyWordsBytes data (Head.set [.header 0, .seq seq]).words
    byteArrayReadU32 new 0 = Head.marker ∧
    (Audit.view new).head = { (Audit.view data).head with status := 0, seq := seq } ∧
    (∀ i < 8, (Audit.view new).order i = (Audit.view data).order i) ∧
    (∀ j < 8, (Audit.view new).quote j = (Audit.view data).quote j) := by
  intro new
  have miss : ∀ j n : Nat, 16 ≤ j → TypedRecord.Miss (Head.set [.header 0, .seq seq]).words j n := by
    intro j n far w m
    simp [Head.set, Head.Put.writes, LeanSVM.Writes.put] at m
    rcases m with rfl | rfl | nothing
    · exact Or.inl (by show 0 + 8 ≤ j; omega)
    · exact Or.inl (by show 8 + 8 ≤ j; omega)
    · exact nomatch nothing
  refine ⟨?_, ?_, fun i hi => ?_, fun j hj => ?_⟩
  · exact Head.set_marker data [.header 0, .seq seq] (by omega) tagged
  · show Head.readBytes new = _
    rw [Head.readBytes_set data _ (by omega)]
    rfl
  · have iNat : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    have small : UInt64.ofNat i < 8 := UInt64.lt_iff_toNat_lt.mpr (by rw [iNat]; exact hi)
    have at_i := orderAt_toNat _ small
    rw [iNat] at at_i
    change Order.readBytesAt new (orderAt (UInt64.ofNat i)) = Order.readBytesAt data (orderAt (UInt64.ofNat i))
    exact Order.readBytesAt_outside _ _ _ (by omega) (miss _ _ (by omega))
  · have at16 : (16 + 16 * UInt64.ofNat j).toNat = 16 + 16 * j := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
      simp only [UInt64.reduceToNat]
      omega
    exact Quote.readBytesAt_outside _ _ _ (by rw [at16]; omega) (miss _ _ (by rw [at16]; omega))

/-! ### The call -/

theorem quoteEntry_eq :
    quoteEntry = Handler.entryTimed (fun now => quoteSteps now.unixTime now.slot) Handler.getClockNow
      PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem quote_row : ((2 : UInt8), CheckedDispatch.exactly 3
    (Handler.entryTimed (fun now => quoteSteps now.unixTime now.slot) Handler.getClockNow
      PErr.aliasedAccounts)) ∈ rows := by
  rw [← quoteEntry_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

theorem quoting_exactly : Audit.Quoting.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table quote_row h unique)

/-- The data of each passed account is below the size limit of a transaction. -/
theorem data_small (d : Audit.Quoting) (i : Fin 3) : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
  have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this

/-- What the specs ask of the three accounts. -/
theorem quote_specs (slot time : UInt64) (d : Audit.Quoting) :
    (∀ p ∈ (quoteHandler slot time).specs, p.2.Sat d.inputs p.1) ↔
      (metaIsWritable d.metas (d.key 0) = true ∧
        IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid bookSize Head.marker) ∧
      (d.c.acctOrEmpty (d.key 1)).data.size = Rec.Portfolio.accountSize.toNat ∧
      byteArrayReadU32 (d.c.acctOrEmpty (d.key 1)).data 0 = Rec.Portfolio.marker := by
  have book : (Head.accountOf bookSize { writable := true }).Sat d.inputs (0 : Fin 3) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid bookSize Head.marker := by
    refine (d.sat_record 0 (Head.accountOf bookSize { writable := true }) rfl rfl rfl rfl
      (UInt64.le_refl _)).trans ⟨fun h => ⟨h.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, fun s => ?_, h.2⟩⟩
    cases s
  have sized : UInt64.ofNat (d.c.acctOrEmpty (d.key 1)).data.size = Rec.Portfolio.accountSize ↔
      (d.c.acctOrEmpty (d.key 1)).data.size = Rec.Portfolio.accountSize.toNat := by
    constructor
    · intro e
      rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (data_small d 1)]
    · intro e
      rw [e, UInt64.ofNat_toNat]
  have portfolio : portfolioSpec.Sat d.inputs (1 : Fin 3) ↔
      (d.c.acctOrEmpty (d.key 1)).data.size = Rec.Portfolio.accountSize.toNat ∧
        byteArrayReadU32 (d.c.acctOrEmpty (d.key 1)).data 0 = Rec.Portfolio.marker := by
    constructor
    · intro s
      exact ⟨sized.mp (s.exactSize _ rfl), s.tag 0 _ rfl⟩
    · rintro ⟨len, tagged⟩
      refine ⟨fun w => ?_, fun w => ?_, trivial, fun _ => ?_, fun off v e => ?_, fun off v e => ?_,
        fun need => ?_, fun m e => ?_⟩
      · cases w
      · cases w
      · change Rec.Portfolio.accountSize ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key 1)).data.size
        rw [sized.mpr len]
        exact UInt64.le_refl _
      · cases e
      · cases e
        exact tagged
      · cases need
      · cases e
        exact sized.mpr len
  simp only [quoteHandler, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    book, portfolio]

/-- The rows of a request, as the loop counts them. -/
theorem rows_range (d : Audit.Quoting) : d.rows = (List.range' 0 d.count).map (MatcherRequest.row d.ix) := by
  unfold Audit.Quoting.rows
  rw [List.range_eq_range']

theorem quote_both (d : Audit.Quoting) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key] := by
  obtain ⟨count, ran⟩ := ran_timed d _ table quote_row ok (by decide) unique
  have long : 64 ≤ d.ix.size :=
    long_of_ran (quoteSteps d.c.unixTimestamp) (quote_safe _ _) (quote_bounded _ _) d.fits ran (by decide)
  have met := met_of_ran d (quoteSteps d.c.unixTimestamp) (quote_safe _ _) (quote_bounded _ _) count ran (by decide)
  have distinct := met.distinct
  have steps := StepHandler.ran (fun slot => quoteHandler slot d.c.unixTimestamp)
    (quoteLoop 0 Batch.slot Batch.time Batch.count) (fun _ => quote_safe _ _)
    (fun _ => quote_bounded _ _) (quote_refines 0 Batch.slot Batch.time Batch.count) (quote_checked _)
  obtain ⟨_, a, new, last, specs, read, computed, folded, -, changed⟩ :=
    steps d.c d.committed d.metas d.sg d.ix d.pid PErr.aliasedAccounts d.calls d.fits ran
  obtain ⟨⟨writes, live, owned, size, tagged⟩, pflSize, pflTag⟩ := (quote_specs _ _ d).mp specs
  obtain ⟨rows, ⟨lamports, owner, dex, ownerIs, names⟩, caller, rfl⟩ := (quote_read _ _ _ a).mp read
  obtain rfl : batchOf d.c.slot d.c.unixTimestamp d.ix = new := Except.ok.inj computed
  have ixSmall : d.ix.size < 2 ^ 64 := by have := d.fits.2.2; omega
  have counted := (count_ok d.ix ixSmall).mp rows
  have countIs : (countOf d.ix).toNat = d.count := UInt8.toNat_toUInt64 _
  rw [countIs] at counted
  obtain ⟨⟨some_, most⟩, inside⟩ := counted
  obtain ⟨key2, callerIs⟩ := (fromPercolator_eval _ (data_small d 2)).mp caller
  change (d.c.acctOrEmpty (d.key 0)).data.size = 896 at size
  change (List.range (countOf d.ix).toNat).foldlM
    (fun t j => answerQ d.c.slot d.c.unixTimestamp (MatcherRequest.row d.ix j) (16 + 16 * UInt64.ofNat j) t)
    (DslLifecycle.applyWordsBytes (d.c.acctOrEmpty (d.key 0)).data (Head.set [.header 0, .seq d.number]).words) =
      .ok last at folded
  obtain ⟨marked, head, orders, quotes⟩ := start_view _ size tagged d.number
  rw [countIs, List.range_eq_range'] at folded
  obtain ⟨answers, s', isAnswers, orderIs, quoteIs, quoteKept, markerIs, headIs, sizeIs⟩ :=
    answers_from d.c.slot d.c.unixTimestamp d.ix d.count 0 _ last (by omega)
      (by rw [DslLifecycle.applyWordsBytes_size, size])
      (Audit.view (d.c.acctOrEmpty (d.key 0)).data).order orders folded
  rw [← rows_range] at isAnswers
  have committed : d.committed.acctOrEmpty (d.key 0) = { d.c.acctOrEmpty (d.key 0) with data := last } :=
    changed.1
  have after : d.after.acctOrEmpty (d.key 0) = { d.c.acctOrEmpty (d.key 0) with data := last } :=
    (d.after_acct ok (.inl (by rw [committed]; exact live))).trans committed
  have dataNew : d.book.new.data = last := congrArg ChainAcct.data after
  refine ⟨⟨count, distinct, some_, most, inside, writes,
    ⟨live, owned, size, tagged⟩, ⟨⟨lamports, owner, pflSize, pflTag⟩, dex, ownerIs, names, key2, callerIs⟩,
    answers, s', isAnswers⟩, ⟨answers, s', isAnswers, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [dataNew]; exact markerIs.trans marked
  · rw [dataNew]; exact headIs.trans head
  · rw [dataNew]; exact orderIs
  · intro j hj
    rw [dataNew]
    have := quoteIs j hj
    rwa [Nat.zero_add] at this
  · intro j hj more
    rw [dataNew]
    exact (quoteKept j hj (.inr (by omega))).trans (quotes j hj)
  · refine ⟨live, ?_, ?_⟩
    · change d.after.acctOrEmpty (d.key 0) = { d.c.acctOrEmpty (d.key 0) with data := d.book.new.data }
      rw [dataNew]; exact after
    · change d.book.new.data.size = (d.c.acctOrEmpty (d.key 0)).data.size
      rw [dataNew, sizeIs, size]
  · intro k out
    exact changed.2.1 k (fun e => out (List.mem_singleton.mpr e))

end Percolator.LimitBook.Proofs
