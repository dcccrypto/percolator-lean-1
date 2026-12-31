import LeanSVM.Verify.TokenWords
import Percolator.Core.Proofs.ClearPositionExamples
import Percolator.Core.Proofs.Words

/-!
# A record fixes every byte of its account

A DEX, a market, a portfolio and a token account have no byte that no field covers. So two accounts of the right size
with the same marker and the same record hold the same data.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit

/-- `a` and `b` hold the same `n` bytes from place `o` on. -/
def SameAt (a b : ByteArray) (o n : Nat) : Prop := ∀ i < n, byteArrayRead a (o + i) = byteArrayRead b (o + i)

variable {a b : ByteArray} {o n m : Nat}

theorem SameAt.join (first : SameAt a b o n) (then_ : SameAt a b (o + n) m) : SameAt a b o (n + m) := by
  intro i small
  by_cases low : i < n
  · exact first i low
  · have rest := then_ (i - n) (by omega)
    rwa [show o + n + (i - n) = o + i by omega] at rest

theorem same8 (h : byteArrayRead a o = byteArrayRead b o) : SameAt a b o 1 := by
  intro i small
  obtain rfl : i = 0 := by omega
  exact h

theorem same16 (h : byteArrayReadU16 a o = byteArrayReadU16 b o) : SameAt a b o 2 := by
  have bits := congrArg UInt16.toBitVec h
  simp only [byteArrayReadU16, UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16] at bits
  have bit (j : Nat) := congrArg (fun v : BitVec 16 => v.getLsbD j) bits
  intro i small
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  match i, small with
  | 0, _ => simpa [hj, show j < 16 by omega] using bit j
  | 1, _ =>
    simpa [hj, show 8 + j < 16 by omega, show ¬ 8 + j < 8 by omega,
      BitVec.getLsbD_of_ge _ (8 + j) (by omega : 8 ≤ 8 + j)] using bit (8 + j)

theorem same32 (h : byteArrayReadU32 a o = byteArrayReadU32 b o) : SameAt a b o 4 := by
  have bits := congrArg UInt32.toBitVec h
  simp only [byteArrayReadU32, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32] at bits
  have bit (j : Nat) := congrArg (fun v : BitVec 32 => v.getLsbD j) bits
  intro i small
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  match i, small with
  | 0, _ => simpa [hj, show j < 32 by omega, show j < 16 by omega, show j < 24 by omega] using bit j
  | 1, _ =>
    simpa [hj, show 8 + j < 32 by omega, show 8 + j < 16 by omega, show 8 + j < 24 by omega, show ¬ 8 + j < 8 by omega,
      BitVec.getLsbD_of_ge _ (8 + j) (by omega : 8 ≤ 8 + j)] using bit (8 + j)
  | 2, _ =>
    simpa [hj, show 16 + j < 32 by omega, show ¬ 16 + j < 16 by omega, show 16 + j < 24 by omega,
      show 16 + j - 8 = 8 + j by omega, BitVec.getLsbD_of_ge _ (16 + j) (by omega : 8 ≤ 16 + j),
      BitVec.getLsbD_of_ge _ (8 + j) (by omega : 8 ≤ 8 + j)] using bit (16 + j)
  | 3, _ =>
    simpa [hj, show 24 + j < 32 by omega, show ¬ 24 + j < 16 by omega, show ¬ 24 + j < 24 by omega,
      show 24 + j - 8 = 16 + j by omega, show 24 + j - 16 = 8 + j by omega,
      BitVec.getLsbD_of_ge _ (24 + j) (by omega : 8 ≤ 24 + j), BitVec.getLsbD_of_ge _ (16 + j) (by omega : 8 ≤ 16 + j),
      BitVec.getLsbD_of_ge _ (8 + j) (by omega : 8 ≤ 8 + j)] using bit (24 + j)

theorem same64 (h : byteArrayReadU64 a o = byteArrayReadU64 b o) : SameAt a b o 8 := by
  have bits := congrArg UInt64.toBitVec h
  simp only [byteArrayReadU64, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64] at bits
  have bit (j : Nat) := congrArg (fun v : BitVec 64 => v.getLsbD j) bits
  have low : byteArrayReadU32 a o = byteArrayReadU32 b o := by
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa [hj, show j < 64 by omega] using bit j
  have high : byteArrayReadU32 a (o + 4) = byteArrayReadU32 b (o + 4) := by
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa [hj, show 32 + j < 64 by omega, show ¬ 32 + j < 32 by omega,
      BitVec.getLsbD_of_ge _ (32 + j) (by omega : 32 ≤ 32 + j)] using bit (32 + j)
  exact (same32 low).join (same32 high)

theorem sameKey (h : byteArrayReadPubkey a o = byteArrayReadPubkey b o) : SameAt a b o 32 := by
  simp only [byteArrayReadPubkey, Pubkey.mk.injEq] at h
  exact (((same64 h.1).join (same64 h.2.1)).join (same64 h.2.2.1)).join (same64 h.2.2.2)

theorem same_data (size : a.size = b.size) (all : SameAt a b 0 b.size) : a = b := by
  refine ByteArray.ext (Array.ext size fun i ha hb => ?_)
  have here := all i hb
  rw [Nat.zero_add, byteArrayRead, byteArrayRead, dite_eq_left (show i < a.size from ha),
    dite_eq_left (show i < b.size from hb)] at here
  exact here

theorem same_dex (sizeA : a.size = Rec.Dex.size.toNat) (sizeB : b.size = Rec.Dex.size.toNat)
    (marker : byteArrayReadU32 a 0 = byteArrayReadU32 b 0) (same : Rec.Dex.readBytes a = Rec.Dex.readBytes b) :
    a = b := by
  refine same_data (sizeA.trans sizeB.symm) ?_
  rw [sizeB]
  simp only [Rec.Dex.readBytes, Rec.Dex.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := same
  exact ((((((same32 marker).join (same8 h1)).join (same8 h2)).join (same8 h3)).join (same8 h4)).join
    (sameKey h5)).join (sameKey h6) |>.join (same64 h7)

theorem same_market (sizeA : a.size = Rec.Market.size.toNat) (sizeB : b.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 a 0 = byteArrayReadU32 b 0)
    (same : Rec.Market.readBytes a = Rec.Market.readBytes b) : a = b := by
  refine same_data (sizeA.trans sizeB.symm) ?_
  rw [sizeB]
  simp only [Rec.Market.readBytes, Rec.Market.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, k1, k2, k3, k4, k5, k6, w1, w2, w3, w4, w5, w6, w7, w8, w9, v1, v2, v3, v4, v5, v6, v7, v8,
    v9, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15⟩ := same
  have head := (((((same32 marker).join (same8 h1)).join (same8 h2)).join (same16 h3)).join (same64 h4))
  have keys := ((((((head.join (sameKey k1)).join (sameKey k2)).join (sameKey k3)).join (sameKey k4)).join
    (sameKey k5)).join (sameKey k6))
  have rules := ((((((((keys.join (same64 w1)).join (same64 w2)).join (same64 w3)).join (same64 w4)).join
    (same64 w5)).join (same64 w6)).join (same64 w7)).join (same64 w8)).join (same64 w9)
  have sides := ((((((((rules.join (same64 v1)).join (same64 v2)).join (same64 v3)).join (same64 v4)).join
    (same64 v5)).join (same64 v6)).join (same64 v7)).join (same64 v8)).join (same64 v9)
  exact ((((((((sides.join (same64 u1)).join (same64 u2)).join (same64 u3)).join (same64 u4)).join
    (same64 u5)).join (same64 u6)).join (same64 u7)).join (same64 u8)).join (same64 u9) |>.join (same64 u10)
    |>.join (same64 u11) |>.join (same64 u12) |>.join (same64 u13) |>.join (same64 u14) |>.join (same64 u15)

theorem same_place (j : Nat) (same : positionIn a j = positionIn b j) : SameAt a b (136 + j * 96) 96 := by
  rw [Words.positionIn_eq, Words.positionIn_eq] at same
  simp only [Words.legFrom, Rec.Leg.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := same
  exact (((((((((((same8 h1).join (same8 h2)).join (same16 h3)).join (same32 h4)).join (same64 h5)).join
    (sameKey h6)).join (same64 h7)).join (same64 h8)).join (same64 h9)).join (same64 h10)).join (same64 h11)).join
    (same64 h12)

theorem same_portfolio (sizeA : a.size = Rec.Portfolio.accountSize.toNat)
    (sizeB : b.size = Rec.Portfolio.accountSize.toNat) (marker : byteArrayReadU32 a 0 = byteArrayReadU32 b 0)
    (same : Rec.Portfolio.readBytes a = Rec.Portfolio.readBytes b)
    (places : ∀ j < 8, positionIn a j = positionIn b j) : a = b := by
  refine same_data (sizeA.trans sizeB.symm) ?_
  rw [sizeB]
  simp only [Rec.Portfolio.readBytes, Rec.Portfolio.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := same
  have head := (((((((same32 marker).join (same32 h1)).join (sameKey h2)).join (sameKey h3)).join (sameKey h4)).join
    (same64 h5)).join (same64 h6)).join (same64 h7) |>.join (same64 h8)
  have p (j : Nat) (small : j < 8) := same_place j (places j small)
  exact (((((((head.join (p 0 (by decide))).join (p 1 (by decide))).join (p 2 (by decide))).join
    (p 3 (by decide))).join (p 4 (by decide))).join (p 5 (by decide))).join (p 6 (by decide))).join (p 7 (by decide))

/-- A token account whose balance alone changed, to the balance of `b`. -/
theorem same_token {x y z : ChainAcct} (only : LeanSVM.Verify.OnlyBalance x y)
    (like : LeanSVM.Verify.OnlyBalance x z)
    (amount : y.splAmount = z.splAmount) : y.data = z.data := by
  have size : y.data.size = z.data.size := only.2.1.trans like.2.1.symm
  refine same_data size fun i _ => ?_
  rw [Nat.zero_add]
  by_cases inside : i < 64 ∨ 72 ≤ i
  · exact (only.2.2.2 i inside).trans (like.2.2.2 i inside).symm
  · have bytes := same64 (o := 64) amount (i - 64) (by omega)
    rwa [show 64 + (i - 64) = i by omega] at bytes

/-! ### Accounts as numbers at places -/

section Words
open Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.ClearPosition.Examples (half word)

def byteOf (at_ : List (Nat × Nat)) (i : Nat) : UInt8 :=
  UInt8.ofNat (((at_.lookup (i / 8 * 8)).getD 0) >>> (8 * (i % 8)))

/-- `size` bytes, zero except for these 64-bit numbers, each at a multiple of 8. -/
def words (size : Nat) (at_ : List (Nat × Nat)) : ByteArray :=
  ⟨⟨(List.range size).map (byteOf at_)⟩⟩

def readOf (size : Nat) (at_ : List (Nat × Nat)) (i : Nat) : UInt8 := if i < size then byteOf at_ i else 0

variable (size : Nat) (at_ : List (Nat × Nat))

theorem read_byte (i : Nat) : byteArrayRead (words size at_) i = readOf size at_ i := by
  unfold byteArrayRead words readOf
  simp only [ByteArray.size, List.size_toArray, List.length_map, List.length_range]
  split
  · next h =>
    change (List.map _ (List.range size))[i]'(by simpa using h) = _
    rw [List.getElem_map, List.getElem_range]
  · rfl

theorem read_half (o : Nat) : byteArrayReadU32 (words size at_) o = half (readOf size at_) o := by
  simp only [byteArrayReadU32, read_byte, half]

/-- A word at a multiple of 8 is the number in the list. The kernel looks it up once, not once for each byte. -/
def wordOf (o : Nat) : UInt64 :=
  if o % 8 = 0 ∧ o + 8 ≤ size then UInt64.ofNat ((at_.lookup o).getD 0) else word (readOf size at_) o

theorem bytes_join (x : BitVec 64) : let b := fun k : Nat => (⟨(x >>> (8 * k)).setWidth 8⟩ : UInt8)
    word b 0 = ⟨x⟩ := by
  intro b
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp only [word, half, b, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
  obtain ⟨q, j, rfl, hq, hj⟩ : ∃ q j, i = 8 * q + j ∧ q < 8 ∧ j < 8 := ⟨i / 8, i % 8, by omega, by omega, by omega⟩
  have qs : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases qs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases js with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [← BitVec.getLsbD_eq_getElem]

theorem read_word (o : Nat) : byteArrayReadU64 (words size at_) o = wordOf size at_ o := by
  have plain : byteArrayReadU64 (words size at_) o = word (readOf size at_) o := by
    simp only [byteArrayReadU64, read_half, word]
  rw [plain]
  unfold wordOf
  split
  · next h =>
    have each (k : Nat) (lt : k < 8) : readOf size at_ (o + k) =
        ⟨((BitVec.ofNat 64 ((at_.lookup o).getD 0)) >>> (8 * k)).setWidth 8⟩ := by
      unfold readOf byteOf
      rw [ite_eq_left (by omega), show (o + k) / 8 * 8 = o by omega, show (o + k) % 8 = k by omega]
      apply UInt8.toNat_inj.mp
      change (_ >>> _) % 2 ^ 8 = (BitVec.setWidth 8 _).toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases small : i < 8
      · simp [small, show 8 * k + i < 64 by omega]
      · simp [small]
    refine Eq.trans ?_ (bytes_join _)
    simp only [word, half, Nat.add_assoc, Nat.zero_add, Nat.reduceAdd]
    rw [← each 0 (by decide), ← each 1 (by decide), ← each 2 (by decide), ← each 3 (by decide), ← each 4 (by decide),
      ← each 5 (by decide), ← each 6 (by decide), ← each 7 (by decide)]
    rfl
  · rfl

/-- The position whose bytes begin at `o`. -/
def legAt (o : Nat) : Rec.Leg :=
  let r := readOf size at_
  let w := wordOf size at_
  ⟨r o, r (o + 1), (r (o + 2)).toUInt16 ||| ((r (o + 3)).toUInt16 <<< 8), half r (o + 4), w (o + 8),
    ⟨w (o + 16), w (o + 24), w (o + 32), w (o + 40)⟩, w (o + 48), w (o + 56), w (o + 64), w (o + 72), w (o + 80),
    w (o + 88)⟩

/-- About the function: the stages read `(List.range 8).map (positionIn _)`. -/
theorem read_place : positionIn (words size at_) = fun j => legAt size at_ (136 + j * 96) := by
  funext j
  rw [Words.positionIn_eq]
  simp only [Words.legFrom, legAt, byteArrayReadPubkey, byteArrayReadU16, read_half, read_word, read_byte,
    Nat.add_assoc]

end Words

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
