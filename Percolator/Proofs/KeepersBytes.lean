import Percolator.Core.Proofs.Words

/-! # A portfolio account is its marker, its header and its eight places -/
set_option autoImplicit false

namespace Percolator.Proofs.Keepers
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Proofs.Words

theorem u32_bytes (d : ByteArray) (o : Nat) : u32ToLeBytes (byteArrayReadU32 d o) =
    [byteArrayRead d o, byteArrayRead d (o + 1), byteArrayRead d (o + 2), byteArrayRead d (o + 3)] := by
  unfold byteArrayReadU32 u32ToLeBytes
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | (exfalso; omega) | simp

theorem u16_low (d : ByteArray) (o : Nat) : (byteArrayReadU16 d o).toUInt8 = byteArrayRead d o ∧
    (byteArrayReadU16 d o >>> 8).toUInt8 = byteArrayRead d (o + 1) := by
  unfold byteArrayReadU16
  refine ⟨?_, ?_⟩ <;>
  · refine UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | (exfalso; omega) | simp

/-- The bytes `o` up to `o + n` are the same. -/
def Same (a b : ByteArray) (o n : Nat) : Prop := ∀ k < n, byteArrayRead a (o + k) = byteArrayRead b (o + k)

theorem Same.glue {a b : ByteArray} {o n m : Nat} (x : Same a b o n) (y : Same a b (o + n) m) :
    Same a b o (n + m) := by
  intro k lt
  by_cases h : k < n
  · exact x k h
  · have := y (k - n) (by omega)
    rwa [show o + n + (k - n) = o + k by omega] at this

theorem same_u64 {a b : ByteArray} {o : Nat} (h : byteArrayReadU64 a o = byteArrayReadU64 b o) : Same a b o 8 := by
  intro k lt
  have := congrArg u64ToLeBytes h
  rw [u64_bytes, u64_bytes] at this
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := this
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first | assumption | (exfalso; omega)

theorem same_u32 {a b : ByteArray} {o : Nat} (h : byteArrayReadU32 a o = byteArrayReadU32 b o) : Same a b o 4 := by
  intro k lt
  have := congrArg u32ToLeBytes h
  rw [u32_bytes, u32_bytes] at this
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨x0, x1, x2, x3⟩ := this
  rcases k with _ | _ | _ | _ | k
  all_goals first | assumption | (exfalso; omega)

theorem same_key {a b : ByteArray} {o : Nat} (h : byteArrayReadPubkey a o = byteArrayReadPubkey b o) :
    Same a b o 32 := by
  unfold byteArrayReadPubkey at h
  injection h with x y z w
  exact (same_u64 x).glue ((same_u64 y).glue ((same_u64 z).glue (same_u64 w)))

theorem same_leg {a b : ByteArray} {o : Nat} (h : legFrom a o = legFrom b o) : Same a b o 96 := by
  unfold legFrom at h
  injection h with active side r1 r2 id market raw entry pnl mm im lock
  have two : Same a b o 2 := by
    intro k lt
    rcases k with _ | _ | k
    · exact active
    · exact side
    · omega
  have word : Same a b (o + 2) 2 := by
    intro k lt
    rcases k with _ | _ | k
    · rw [Nat.add_zero, ← (u16_low a _).1, ← (u16_low b _).1, r1]
    · rw [← (u16_low a _).2, ← (u16_low b _).2, r1]
    · omega
  exact two.glue <| word.glue <| (same_u32 r2).glue <| (same_u64 id).glue <| (same_key market).glue <|
    (same_u64 raw).glue <| (same_u64 entry).glue <| (same_u64 pnl).glue <| (same_u64 mm).glue <|
    (same_u64 im).glue (same_u64 lock)

theorem portfolio_ext {a b : ByteArray} (sa : a.size = 904) (sb : b.size = 904)
    (marker : byteArrayReadU32 a 0 = byteArrayReadU32 b 0)
    (header : Rec.Portfolio.readBytes a = Rec.Portfolio.readBytes b)
    (places : ∀ j < 8, positionIn a j = positionIn b j) : a = b := by
  have bankrupt : byteArrayReadU32 a 4 = byteArrayReadU32 b 4 := congrArg Rec.Portfolio.bankrupt header
  have dex : byteArrayReadPubkey a 8 = byteArrayReadPubkey b 8 := congrArg Rec.Portfolio.dex header
  have owner : byteArrayReadPubkey a 40 = byteArrayReadPubkey b 40 := congrArg Rec.Portfolio.owner header
  have matcher : byteArrayReadPubkey a 72 = byteArrayReadPubkey b 72 := congrArg Rec.Portfolio.matcherCtx header
  have capital : byteArrayReadU64 a 104 = byteArrayReadU64 b 104 := congrArg Rec.Portfolio.capital header
  have locked : byteArrayReadU64 a 112 = byteArrayReadU64 b 112 := congrArg Rec.Portfolio.totalLockedMm header
  have mm : byteArrayReadU64 a 120 = byteArrayReadU64 b 120 := congrArg Rec.Portfolio.totalMm header
  have im : byteArrayReadU64 a 128 = byteArrayReadU64 b 128 := congrArg Rec.Portfolio.totalIm header
  have head : Same a b 0 136 :=
    (same_u32 marker).glue <| (same_u32 bankrupt).glue <| (same_key dex).glue <| (same_key owner).glue <|
      (same_key matcher).glue <| (same_u64 capital).glue <| (same_u64 locked).glue <| (same_u64 mm).glue
      (same_u64 im)
  have leg (j : Nat) (lt : j < 8) : Same a b (136 + j * 96) 96 := by
    have h := places j lt
    rw [positionIn_eq, positionIn_eq] at h
    exact same_leg h
  have all : Same a b 0 904 := head.glue <| (leg 0 (by decide)).glue <| (leg 1 (by decide)).glue <|
    (leg 2 (by decide)).glue <| (leg 3 (by decide)).glue <| (leg 4 (by decide)).glue <|
    (leg 5 (by decide)).glue <| (leg 6 (by decide)).glue (leg 7 (by decide))
  refine bytes_eq (sa.trans sb.symm) fun i lt => ?_
  have := all i (sb ▸ lt)
  rwa [Nat.zero_add] at this

end Percolator.Proofs.Keepers
