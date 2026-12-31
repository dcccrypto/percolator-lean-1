import LeanSVM.Verify.Cpi
import LeanSVM.Verify.DslPubkeyQuery
import Percolator.Layout

/-!
# What Core sends a matcher

One description, imported by Core and by every matcher. A head of 16 bytes,
`[2, how many markets, 0 × 6, number : u64]`, then 48 bytes for each asked market:
`[taker buys, old price, maker's side, 0 × 5, market number, quantity, mark, band, maker's contracts]`, the last
five `u64`. The taker's limit is not in it: the matcher names its own price. A matcher can read the limit all the same,
in the instructions sysvar, where the taker's instruction stands. Core still refuses every price that is worse.
-/
set_option autoImplicit false

namespace Percolator
open LeanSVM.Verify (u64ToLeBytes u64ToLeBytes_injective byteArrayRead byteArrayReadU32 byteArrayReadU64)

/-- One market of the request. -/
structure MatcherAsk where
  /-- The side: the taker buys, so the maker sells. -/
  takerBuys : Bool
  /-- The market winds down, or its price is not young. -/
  oldPrice : Bool
  /-- The maker's position before the call, as Core counts it: `SIDE_FLAT`, `SIDE_LONG` or `SIDE_SHORT`, and the
  contracts. A fill on the other side of at most that many never opens or turns the position.
  WARNING: these two are only as true as the caller. Anyone can call a matcher directly with invented bytes. -/
  makerSide : UInt8
  makerContracts : UInt64
  (marketId qty mark : UInt64)
  /-- A price may differ from the mark by this share of it, in basis points. -/
  bandBps : UInt64

structure MatcherRequest where
  /-- The number that the answer has to carry. -/
  number : UInt64
  asks : List MatcherAsk

def MatcherAsk.bytes (a : MatcherAsk) : List UInt8 :=
  let flag (b : Bool) : UInt8 := if b then 1 else 0
  [flag a.takerBuys, flag a.oldPrice, a.makerSide, 0, 0, 0, 0, 0] ++
  u64ToLeBytes a.marketId ++ u64ToLeBytes a.qty ++ u64ToLeBytes a.mark ++ u64ToLeBytes a.bandBps ++
  u64ToLeBytes a.makerContracts

def MatcherRequest.bytes (r : MatcherRequest) : List UInt8 :=
  [2, UInt8.ofNat r.asks.length, 0, 0, 0, 0, 0, 0] ++ u64ToLeBytes r.number ++ r.asks.flatMap (·.bytes)

/-! ### Writing it

Core writes each row as six words at the offsets above. -/

/-- The first word of a row. The flags are 0 or 1, the side is `SIDE_FLAT`, `SIDE_LONG` or `SIDE_SHORT`. -/
@[inline] def MatcherRequest.flagsWord (takerBuys oldPrice makerSide : UInt64) : UInt64 :=
  takerBuys + (oldPrice <<< (8 : UInt64)) + (makerSide <<< (16 : UInt64))

/-- The first word of the head, for `count` rows. The second, at `MatcherHead.number`, is the number. -/
@[inline] def MatcherRequest.headWord (count : UInt64) : UInt64 := (count <<< (8 : UInt64)) + 2

/-- The first word holds the bytes that `MatcherAsk.bytes` begins with. -/
theorem MatcherRequest.flagsWord_bytes (buys old : Bool) (side : UInt8) (h : side ≤ 2) :
    let flag (b : Bool) : UInt8 := if b then 1 else 0
    u64ToLeBytes (MatcherRequest.flagsWord (flag buys).toUInt64 (flag old).toUInt64 side.toUInt64) =
      [flag buys, flag old, side, 0, 0, 0, 0, 0] := by
  have : side = 0 ∨ side = 1 ∨ side = 2 := by
    have := UInt8.le_iff_toNat_le.mp h
    simp only [← UInt8.toNat_inj, UInt8.reduceToNat] at this ⊢; omega
  rcases this with rfl | rfl | rfl <;> cases buys <;> cases old <;> decide

/-! ### Reading it

Every matcher reads with these offsets and `MatcherRequest.row`, and no others. -/

/-- Where the head's fields are. -/
abbrev MatcherHead.count : UInt64 := 1
abbrev MatcherHead.number : UInt64 := 8
abbrev MatcherHead.size : UInt64 := 16

/-- Where a row's fields are, from its start, and its length. -/
abbrev MatcherAt.takerBuys : UInt64 := 0
abbrev MatcherAt.oldPrice : UInt64 := 1
abbrev MatcherAt.makerSide : UInt64 := 2
abbrev MatcherAt.marketId : UInt64 := 8
abbrev MatcherAt.qty : UInt64 := 16
abbrev MatcherAt.mark : UInt64 := 24
abbrev MatcherAt.bandBps : UInt64 := 32
abbrev MatcherAt.makerContracts : UInt64 := 40
abbrev MatcherAt.size : UInt64 := 48

/-- One row as the data holds it: the flags are bytes. -/
structure MatcherRow where
  (takerBuys oldPrice makerSide : UInt8)
  (marketId qty mark bandBps makerContracts : UInt64)

/-- Row `i` of the data of a call. -/
def MatcherRequest.row (ix : ByteArray) (i : Nat) : MatcherRow :=
  let at_ := MatcherHead.size.toNat + MatcherAt.size.toNat * i
  ⟨byteArrayRead ix (at_ + MatcherAt.takerBuys.toNat), byteArrayRead ix (at_ + MatcherAt.oldPrice.toNat),
    byteArrayRead ix (at_ + MatcherAt.makerSide.toNat),
    byteArrayReadU64 ix (at_ + MatcherAt.marketId.toNat), byteArrayReadU64 ix (at_ + MatcherAt.qty.toNat),
    byteArrayReadU64 ix (at_ + MatcherAt.mark.toNat), byteArrayReadU64 ix (at_ + MatcherAt.bandBps.toNat),
    byteArrayReadU64 ix (at_ + MatcherAt.makerContracts.toNat)⟩

/-- The reader reads what `bytes` writes: the second row of a request of two. -/
example : (MatcherRequest.row ⟨(MatcherRequest.bytes
    ⟨7, [⟨false, false, 0, 0, 0, 0, 0, 0⟩, ⟨true, false, 2, 11, 12, 13, 14, 15⟩]⟩).toArray⟩ 1) =
    ⟨1, 0, 2, 12, 13, 14, 15, 11⟩ := by rfl

/-! ### What is written is what is read

The fields of `MatcherRequest.bytes`, read back with the offsets above. -/

/-- A row as a matcher reads it. -/
def MatcherAsk.asRow (a : MatcherAsk) : MatcherRow :=
  let flag (b : Bool) : UInt8 := if b then 1 else 0
  ⟨flag a.takerBuys, flag a.oldPrice, a.makerSide, a.marketId, a.qty, a.mark, a.bandBps,
    a.makerContracts⟩

private theorem read_list (l : List UInt8) (i : Nat) : byteArrayRead ⟨l.toArray⟩ i = l.getD i 0 := by
  have size : (⟨l.toArray⟩ : ByteArray).size = l.length := by simp [ByteArray.size]
  unfold byteArrayRead
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (size ▸ h)]
    rfl
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

private theorem read_after (pre post : List UInt8) (k : Nat) :
    byteArrayRead ⟨(pre ++ post).toArray⟩ (pre.length + k) = post.getD k 0 := by
  rw [read_list, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]

private theorem read_bytes (d : ByteArray) (o : Nat) : u64ToLeBytes (byteArrayReadU64 d o) =
    [byteArrayRead d o, byteArrayRead d (o + 1), byteArrayRead d (o + 2), byteArrayRead d (o + 3),
      byteArrayRead d (o + 4), byteArrayRead d (o + 5), byteArrayRead d (o + 6), byteArrayRead d (o + 7)] := by
  unfold byteArrayReadU64 byteArrayReadU32 u64ToLeBytes
  simp only [List.cons.injEq, and_true, Nat.add_assoc, Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | (exfalso; omega) | simp [-UInt32.toUInt64_shiftLeft]

private theorem read_word (l pre post : List UInt8) (v : UInt64) (at_ : Nat)
    (split : l = pre ++ (u64ToLeBytes v ++ post)) (length : pre.length = at_) :
    byteArrayReadU64 ⟨l.toArray⟩ at_ = v := by
  subst split length
  apply u64ToLeBytes_injective
  have zero := read_after pre (u64ToLeBytes v ++ post) 0
  rw [Nat.add_zero] at zero
  rw [read_bytes, zero]
  simp only [read_after]
  rfl

private theorem MatcherAsk.length_bytes (a : MatcherAsk) : a.bytes.length = 48 := rfl

private theorem length_rows : ∀ l : List MatcherAsk, (l.flatMap (·.bytes)).length = 48 * l.length
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, length_rows l, a.length_bytes, List.length_cons]
    omega

/-- The count of rows, as long as it fits in a byte. -/
theorem MatcherRequest.count_bytes (r : MatcherRequest) :
    byteArrayRead ⟨r.bytes.toArray⟩ MatcherHead.count.toNat = UInt8.ofNat r.asks.length := by
  rw [read_list]
  rfl

theorem MatcherRequest.number_bytes (r : MatcherRequest) :
    byteArrayReadU64 ⟨r.bytes.toArray⟩ MatcherHead.number.toNat = r.number :=
  read_word _ [2, UInt8.ofNat r.asks.length, 0, 0, 0, 0, 0, 0] (r.asks.flatMap (·.bytes)) _ _
    (by simp only [MatcherRequest.bytes, List.append_assoc]) rfl

theorem MatcherRequest.size_bytes (r : MatcherRequest) :
    (⟨r.bytes.toArray⟩ : ByteArray).size = 16 + 48 * r.asks.length := by
  have : r.bytes.length = 16 + 48 * r.asks.length := by
    simp only [MatcherRequest.bytes, List.length_append, length_rows]
    rfl
  simpa [ByteArray.size] using this

/-- **Row `i` of the data reads back as the `i`-th row of the request.** -/
theorem MatcherRequest.row_bytes (r : MatcherRequest) (i : Nat) (h : i < r.asks.length) :
    MatcherRequest.row ⟨r.bytes.toArray⟩ i = r.asks[i].asRow := by
  obtain ⟨pre, post, all, length⟩ : ∃ pre post, r.bytes = pre ++ (r.asks[i].bytes ++ post) ∧
      pre.length = 16 + 48 * i := by
    refine ⟨[2, UInt8.ofNat r.asks.length, 0, 0, 0, 0, 0, 0] ++ u64ToLeBytes r.number ++
      (r.asks.take i).flatMap (·.bytes), (r.asks.drop (i + 1)).flatMap (·.bytes), ?_, ?_⟩
    · have parts : r.asks = r.asks.take i ++ r.asks[i] :: r.asks.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
      have rows := congrArg (List.flatMap (·.bytes)) parts
      rw [List.flatMap_append, List.flatMap_cons] at rows
      unfold MatcherRequest.bytes
      rw [rows]
      simp only [List.append_assoc]
    · rw [List.length_append, List.length_append, length_rows, List.length_take, Nat.min_eq_left (Nat.le_of_lt h)]
      rfl
  have size16 : MatcherHead.size.toNat = 16 := rfl
  have size48 : MatcherAt.size.toNat = 48 := rfl
  generalize r.asks[i] = a at all ⊢
  have byte : ∀ k, byteArrayRead ⟨r.bytes.toArray⟩ (16 + 48 * i + k) = (a.bytes ++ post).getD k 0 := fun k => by
    rw [all, ← length, read_after]
  have word : ∀ (before after : List UInt8) (v : UInt64) (k : Nat), a.bytes = before ++ (u64ToLeBytes v ++ after) →
      before.length = k → byteArrayReadU64 ⟨r.bytes.toArray⟩ (16 + 48 * i + k) = v := by
    intro before after v k split size
    refine read_word _ (pre ++ before) (after ++ post) v _ ?_ (by rw [List.length_append, length, size])
    rw [all, split]
    simp only [List.append_assoc]
  unfold MatcherRequest.row MatcherAsk.asRow
  simp only [size16, size48, MatcherRow.mk.injEq]
  let flag (b : Bool) : UInt8 := if b then 1 else 0
  let head : List UInt8 := [flag a.takerBuys, flag a.oldPrice, a.makerSide, 0, 0, 0, 0, 0]
  refine ⟨byte _, byte _, byte _,
    word head _ a.marketId _ (by simp only [MatcherAsk.bytes, List.append_assoc]; rfl) rfl,
    word (head ++ u64ToLeBytes a.marketId) _ a.qty _ (by simp only [MatcherAsk.bytes, List.append_assoc]; rfl) rfl,
    word (head ++ u64ToLeBytes a.marketId ++ u64ToLeBytes a.qty) _ a.mark _
      (by simp only [MatcherAsk.bytes, List.append_assoc]; rfl) rfl,
    word (head ++ u64ToLeBytes a.marketId ++ u64ToLeBytes a.qty ++ u64ToLeBytes a.mark) _ a.bandBps _
      (by simp only [MatcherAsk.bytes, List.append_assoc]; rfl) rfl,
    word (head ++ u64ToLeBytes a.marketId ++ u64ToLeBytes a.qty ++ u64ToLeBytes a.mark ++ u64ToLeBytes a.bandBps)
      [] a.makerContracts _ (by simp only [MatcherAsk.bytes, List.append_assoc, List.append_nil]; rfl) rfl⟩

/-- All rows of the data, in order. -/
theorem MatcherRequest.rows_bytes (r : MatcherRequest) :
    (List.range r.asks.length).map (MatcherRequest.row ⟨r.bytes.toArray⟩) = r.asks.map (·.asRow) := by
  refine List.ext_getElem (by simp) fun i _ h => ?_
  rw [List.length_map] at h
  simp only [List.getElem_map, List.getElem_range, r.row_bytes i h]

/-! ### The answer

The matcher writes it into its own account: a header (`MRET`, status 0, the request's number) and one quote of 16
bytes (price, quantity) for row `j` at `16 + 16 * j`. -/

abbrev MatcherAnswerAt.status : Nat := 4
abbrev MatcherAnswerAt.number : Nat := 8
abbrev MatcherAnswerAt.price (j : Nat) : Nat := 16 + 16 * j
abbrev MatcherAnswerAt.qty (j : Nat) : Nat := 24 + 16 * j
/-- Room for eight quotes. -/
abbrev MatcherAnswerAt.size : Nat := 144

/-- **A good answer**, as a matcher promises it: it carries the number asked for, and for each of the `count` rows a
price that is not 0 and at most `MAX_PRICE` and a quantity from 1 to the one asked. Core also checks who owns the
account. -/
def MatcherRequest.GoodAnswer (answer : ByteArray) (number : UInt64) (count : Nat) (row : Nat → MatcherRow) : Prop :=
  MatcherAnswerAt.size ≤ answer.size ∧ byteArrayReadU32 answer 0 = MAGIC_MRET ∧
  byteArrayReadU32 answer MatcherAnswerAt.status = 0 ∧
  byteArrayReadU64 answer MatcherAnswerAt.number = number ∧
  ∀ j < count, let price := byteArrayReadU64 answer (MatcherAnswerAt.price j)
    let qty := byteArrayReadU64 answer (MatcherAnswerAt.qty j)
    0 < price ∧ price ≤ MAX_PRICE ∧ 0 < qty ∧ qty ≤ (row j).qty

end Percolator
