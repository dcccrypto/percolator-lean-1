import Percolator.MatcherRequest
import Percolator.Core.Impl.TradeWithMatcher
import LeanSVM.Verify.OfferCall
import LeanSVM.Verify.OfferCallData

/-!
# The bytes of a request

`request_bytes`: the data of the call that Op 23 makes, for offers that are the rows of `asks`, is
`MatcherRequest.bytes`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeRequest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.OfferCall (OfferCall)
open LeanSVM.Verify.OfferCall.OfferCall (zeros zeros_size put)
open Percolator
open Percolator.Core.Impl.TradeWithMatcher (call Row)

/-- The bytes of the words. -/
def le (vs : List UInt64) : List UInt8 := vs.flatMap u64ToLeBytes

theorem le_length (vs : List UInt64) : (le vs).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [le, List.flatMap_cons, List.length_append, ← le, ih, List.length_cons]
    change 8 + 8 * vs.length = 8 * (vs.length + 1)
    omega

/-- The words `vs`, one after the other from `start`. -/
def run (start : Nat) : List UInt64 → Contract.Words
  | [] => []
  | v :: vs => (UInt64.ofNat start, v) :: run (start + 8) vs

theorem run_append (start : Nat) (vs ws : List UInt64) :
    run start (vs ++ ws) = run start vs ++ run (start + 8 * vs.length) ws := by
  induction vs generalizing start with
  | nil => simp [run]
  | cons v vs ih =>
    rw [List.cons_append, run, ih, run, List.cons_append, List.length_cons]
    have : start + 8 + 8 * vs.length = start + 8 * (vs.length + 1) := by omega
    rw [this]

theorem size_list (a : ByteArray) : a.data.toList.length = a.size := Array.length_toList

theorem patch_toList (a : ByteArray) (off : Nat) (v : List UInt8) (fits : off + v.length ≤ a.size) :
    (patch a off v).data.toList = a.data.toList.take off ++ v ++ a.data.toList.drop (off + v.length) := by
  have size : a.data.size = a.size := rfl
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp only [List.length_append, List.length_take, List.length_drop, Array.length_toList, size]
    change (patch a off v).size = _
    rw [patch_size]
    omega
  · have lt : i < a.size := by
      rw [Array.length_toList] at h₁
      change i < (patch a off v).size at h₁
      rwa [patch_size] at h₁
    have left : (patch a off v).data.toList[i] = if off ≤ i then v[i - off]?.getD a[i] else a[i] := by
      rw [Array.getElem_toList]
      exact Array.getElem_ofFn _
    have old : ∀ (j : Nat) (h : j < a.data.toList.length), a.data.toList[j] = a[j]'(by rwa [size_list] at h) :=
      fun j h => rfl
    rw [left]
    by_cases below : i < off
    · rw [ite_eq_right (by omega), List.getElem_append_left (by simp [size]; omega),
        List.getElem_append_left (by simp [size]; omega), List.getElem_take, old]
    by_cases inside : i < off + v.length
    · have k : i - off < v.length := by omega
      rw [ite_eq_left (by omega), List.getElem_append_left (by simp [size]; omega),
        List.getElem_append_right (by simp [size]; omega), List.getElem?_eq_getElem k, Option.getD_some]
      congr 1
      simp [size]
      omega
    · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega), Option.getD_none,
        List.getElem_append_right (by simp [size]; omega), List.getElem_drop, old]
      congr 1
      simp [size]
      omega

theorem run_toList : ∀ (vs : List UInt64) (start : Nat) (a : ByteArray), start + 8 * vs.length ≤ a.size →
    a.size < 2 ^ 64 → (applyWordsBytes a (run start vs)).data.toList =
      a.data.toList.take start ++ le vs ++ a.data.toList.drop (start + 8 * vs.length)
  | [], start, a, _, _ => by simp [run, applyWordsBytes, le]
  | v :: vs, start, a, fits, small => by
    rw [List.length_cons] at fits
    have at_ : (UInt64.ofNat start).toNat = start := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have eight : (u64ToLeBytes v).length = 8 := rfl
    have one := patch_toList a start (u64ToLeBytes v) (by omega)
    rw [run, applyWordsBytes, at_, run_toList vs (start + 8) _ (by rw [patch_size]; omega) (by rwa [patch_size]), one]
    have first : (a.data.toList.take start ++ u64ToLeBytes v).length = start + 8 := by
      rw [List.length_append, List.length_take, size_list, eight]
      omega
    rw [List.take_left' first, List.drop_append, first, List.drop_eq_nil_of_le (by rw [first]; omega),
      List.nil_append, List.drop_drop]
    have : start + (u64ToLeBytes v).length + (start + 8 + 8 * vs.length - (start + 8)) =
        start + 8 * (v :: vs).length := by
      rw [eight, List.length_cons]
      omega
    rw [this, le, le, List.flatMap_cons]
    simp only [List.append_assoc]

/-- A bankruptcy buffer of zeros that `vs` fills. -/
theorem all_toList (vs : List UInt64) (n : Nat) (is : n = 8 * vs.length) (small : n < 2 ^ 64) :
    (applyWordsBytes (zeros n) (run 0 vs)).data.toList = le vs := by
  have size : (zeros n).size = n := zeros_size n
  rw [run_toList vs 0 _ (by omega) (by omega), List.take_zero, List.nil_append,
    List.drop_eq_nil_of_le (by rw [size_list, size]; omega), List.append_nil]

/-! ### The request of Op 23 -/

/-- The six words of a row of the request. -/
def rowOf (a : MatcherAsk) : Row :=
  let flag (b : Bool) : UInt8 := if b then 1 else 0
  ⟨MatcherRequest.flagsWord (flag a.takerBuys).toUInt64 (flag a.oldPrice).toUInt64
    a.makerSide.toUInt64, a.marketId, a.qty, a.mark, a.bandBps, a.makerContracts⟩

def wordsOf (a : MatcherAsk) : List UInt64 :=
  let r := rowOf a
  [r.flags, r.marketId, r.qty, r.mark, r.bandBps, r.makerContracts]

theorem ask_bytes (a : MatcherAsk) (side : a.makerSide ≤ 2) : le (wordsOf a) = a.bytes := by
  have flags := MatcherRequest.flagsWord_bytes a.takerBuys a.oldPrice a.makerSide side
  dsimp only at flags
  unfold le wordsOf rowOf MatcherAsk.bytes
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, flags, List.append_assoc]

theorem asks_bytes : ∀ (asks : List MatcherAsk), (∀ a ∈ asks, a.makerSide ≤ 2) →
    le (asks.flatMap wordsOf) = asks.flatMap (·.bytes)
  | [], _ => rfl
  | a :: asks, sides => by
    rw [List.flatMap_cons, List.flatMap_cons, le, List.flatMap_append, ← le, ← le,
      ask_bytes a (sides a List.mem_cons_self), asks_bytes asks fun b hb => sides b (List.mem_cons_of_mem _ hb)]

/-- The words of one offer, at its place. -/
private theorem offer_words (a : MatcherAsk) (at_ : Nat) (_small : at_ + 48 < 2 ^ 64) :
    (call.asks.offerWords (rowOf a)).words.map (fun p => (p.1 + UInt64.ofNat at_, p.2)) = run at_ (wordsOf a) := by
  have add (k : Nat) (lt : k < 48) : UInt64.ofNat k + UInt64.ofNat at_ = UInt64.ofNat (at_ + k) := by
    rw [Nat.add_comm, UInt64.ofNat_add]
  change [((0 : UInt64) + UInt64.ofNat at_, _), ((8 : UInt64) + UInt64.ofNat at_, _),
    ((16 : UInt64) + UInt64.ofNat at_, _), ((24 : UInt64) + UInt64.ofNat at_, _),
    ((32 : UInt64) + UInt64.ofNat at_, _), ((40 : UInt64) + UInt64.ofNat at_, _)] = _
  rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, show (8 : UInt64) = UInt64.ofNat 8 from rfl,
    show (16 : UInt64) = UInt64.ofNat 16 from rfl, show (24 : UInt64) = UInt64.ofNat 24 from rfl,
    show (32 : UInt64) = UInt64.ofNat 32 from rfl, show (40 : UInt64) = UInt64.ofNat 40 from rfl,
    add 0 (by omega), add 8 (by omega), add 16 (by omega), add 24 (by omega), add 32 (by omega),
    add 40 (by omega)]
  rfl

private theorem offers_words : ∀ (asks : List MatcherAsk) (j : Nat) (d : ByteArray), j + asks.length ≤ 8 →
    ((asks.map fun a => call.asks.offerWords (rowOf a)).zipIdx j).foldl
      (fun d p => put d (16 + p.2 * 48) p.1) d = applyWordsBytes d (run (16 + 48 * j) (asks.flatMap wordsOf))
  | [], _, _, _ => rfl
  | a :: asks, j, d, few => by
    rw [List.length_cons] at few
    rw [List.map_cons, List.zipIdx_cons, List.foldl_cons, offers_words asks (j + 1) _ (by omega),
      List.flatMap_cons, run_append, applyWordsBytes_append]
    have six : (wordsOf a).length = 6 := rfl
    have next : 16 + 48 * j + 8 * 6 = 16 + 48 * (j + 1) := by omega
    have here : 16 + j * 48 = 16 + 48 * j := by omega
    rw [six, next]
    unfold put
    rw [here, offer_words a _ (by omega)]

private theorem head_bytes (n : Nat) (few : n ≤ 8) :
    u64ToLeBytes (MatcherRequest.headWord (UInt64.ofNat n)) = [2, UInt8.ofNat n, 0, 0, 0, 0, 0, 0] := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem request_bytes {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St} (slot : UInt64)
    (asks : List MatcherAsk) (offers : b.offers = asks.map fun a => call.asks.offerWords (rowOf a))
    (few : asks.length ≤ 8) (sides : ∀ a ∈ asks, a.makerSide ≤ 2) :
    (call.callData b slot).data.toList = (MatcherRequest.mk (b.read.seq + 1) asks).bytes := by
  let count := UInt64.ofNat asks.length
  let words := [MatcherRequest.headWord count, b.read.seq + 1] ++ asks.flatMap wordsOf
  have length : b.offers.length = asks.length := by rw [offers, List.length_map]
  have long : ∀ l : List MatcherAsk, (l.flatMap wordsOf).length = 6 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      change 6 + 6 * l.length = 6 * (l.length + 1)
      omega
  have size : 16 + asks.length * 48 = 8 * words.length := by
    simp only [words, List.length_append, List.length_cons, List.length_nil, long]
    omega
  have data : call.callData b slot = applyWordsBytes (zeros (16 + asks.length * 48)) (run 0 words) := by
    change (b.offers.zipIdx.foldl (fun d p => put d (16 + p.2 * 48) p.1)
      (put (zeros (16 + b.offers.length * 48)) 0
        (.put 0 (MatcherRequest.headWord (UInt64.ofNat b.offers.length)) <|
          .put MatcherHead.number (b.read.seq + 1) .nil))) = _
    rw [length, offers, offers_words asks 0 _ (by omega)]
    simp only [words, run_append, applyWordsBytes_append]
    rfl
  rw [data, all_toList words _ size (by omega)]
  unfold MatcherRequest.bytes
  change le words = _
  simp only [words, le, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show (asks.flatMap wordsOf).flatMap u64ToLeBytes = asks.flatMap (·.bytes) from asks_bytes asks sides,
    head_bytes _ few]

end Percolator.Core.Proofs.TradeRequest

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeRequest."
