import Percolator.Core.Proofs.TradeViews
import Percolator.Core.Proofs.TradeAfter

/-!
# What the trades write into a market and into a portfolio's header, read back as records
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeCamePut

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core
open Percolator.Core.Impl.TradeRecords (bookWords)
open Percolator.Core.Impl.TradeFill (Purse)

/-- The header that the trades write: the free money and the three sums. -/
def headWords (p : Purse) : LeanSVM.Writes :=
  .put Rec.Portfolio.capitalOff p.free <| .put Rec.Portfolio.totalLockedMmOff p.locked <|
    .put Rec.Portfolio.totalMmOff p.allMm <| .put Rec.Portfolio.totalImOff p.allIm .nil

theorem put_zero (d : ByteArray) (ws : LeanSVM.Writes) : OfferCall.OfferCall.put d 0 ws = Words.put d ws.words := by
  rw [TradeTable.put_is]
  congr 1
  refine (List.map_congr_left fun p _ => ?_).trans (List.map_id _)
  exact Prod.ext (UInt64.add_zero _) rfl

section Other
variable {d : ByteArray} {ws : Contract.Words} {offs : List Nat} (is : ws.map (fun w => w.1.toNat) = offs)
include is

theorem clear (o n : Nat) (h : ∀ x ∈ offs, o + n ≤ x ∨ x + 8 ≤ o) : Words.Clear ws o n :=
  fun _ m => h _ (is ▸ List.mem_map_of_mem m)

theorem byte (o : Nat) (h : ∀ x ∈ offs, o + 1 ≤ x ∨ x + 8 ≤ o) :
    byteArrayRead (Words.put d ws) o = byteArrayRead d o := Words.byte_other (clear is o 1 h) d

theorem word (o : Nat) (h : ∀ x ∈ offs, o + 8 ≤ x ∨ x + 8 ≤ o) :
    byteArrayReadU64 (Words.put d ws) o = byteArrayReadU64 d o := Words.u64_other (clear is o 8 h) d

theorem key (o : Nat) (h : ∀ x ∈ offs, o + 32 ≤ x ∨ x + 8 ≤ o) :
    byteArrayReadPubkey (Words.put d ws) o = byteArrayReadPubkey d o := Words.key_other (clear is o 32 h) d

theorem new (o : Nat) (v : UInt64) (fit : o + 8 ≤ d.size) (h : ∀ x ∈ offs, x = o ∨ o + 8 ≤ x ∨ x + 8 ≤ o)
    (last : Words.last ws o (byteArrayReadU64 d o) = v) : byteArrayReadU64 (Words.put d ws) o = v :=
  (Words.u64_put (fun _ m => h _ (is ▸ List.mem_map_of_mem m)) fit).trans last

theorem half (o : Nat) (h : ∀ x ∈ offs, o + 4 ≤ x ∨ x + 8 ≤ o) :
    byteArrayReadU32 (Words.put d ws) o = byteArrayReadU32 d o := Words.u32_other (clear is o 4 h) d
end Other

theorem bookOffs (b : Impl.TradeFill.Book) : (bookWords b).words.map (fun w => w.1.toNat) =
    [320, 336, 328, 344, 360, 368, 376, 384, 352, 400, 296, 440, 448] := rfl

theorem headOffs (p : Purse) : (headWords p).words.map (fun w => w.1.toNat) = [104, 112, 120, 128] := rfl

theorem market_put (d : ByteArray) (size : d.size = Rec.Market.size.toNat) (b : Impl.TradeFill.Book) :
    Rec.Market.readBytes (OfferCall.OfferCall.put d 0 (bookWords b)) =
      TradeDone.marketWith (Rec.Market.readBytes d) b := by
  have s : d.size = Rec.Market.size.toNat := size
  rw [put_zero]
  unfold Rec.Market.readBytes TradeDone.marketWith byteArrayReadU16
  simp only [Rec.Market.mk.injEq]
  repeat' refine And.intro ?_ ?_
  all_goals try simp (disch := decide) only [byte (bookOffs b), word (bookOffs b), key (bookOffs b)]
  all_goals
    refine new (bookOffs b) _ _ ?_ ?_ rfl
    · rw [s]
      decide
    · decide

theorem portfolio_put (d : ByteArray) (size : d.size = Rec.Portfolio.accountSize.toNat) (p : Purse) :
    Rec.Portfolio.readBytes (OfferCall.OfferCall.put d 0 (headWords p)) =
      { Rec.Portfolio.readBytes d with
        capital := p.free, totalLockedMm := p.locked, totalMm := p.allMm, totalIm := p.allIm } := by
  have s : d.size = 904 := size
  rw [put_zero]
  unfold Rec.Portfolio.readBytes
  simp only [Rec.Portfolio.mk.injEq]
  repeat' refine And.intro ?_ ?_
  all_goals try simp (disch := decide) only [half (headOffs p), key (headOffs p)]
  all_goals
    refine new (headOffs p) _ _ ?_ ?_ rfl
    · rw [s]
      decide
    · decide

/-- The header is read from the first 136 bytes. -/
theorem header_same {d d' : ByteArray} (same : ∀ i < 136, byteArrayRead d' i = byteArrayRead d i) :
    Rec.Portfolio.readBytes d' = Rec.Portfolio.readBytes d := by
  have half (o : Nat) (h : o + 4 ≤ 136) : byteArrayReadU32 d' o = byteArrayReadU32 d o := by
    unfold byteArrayReadU32
    rw [same o (by omega), same (o + 1) (by omega), same (o + 2) (by omega), same (o + 3) (by omega)]
  have word (o : Nat) (h : o + 8 ≤ 136) : byteArrayReadU64 d' o = byteArrayReadU64 d o := by
    unfold byteArrayReadU64
    rw [half o (by omega), half (o + 4) (by omega)]
  have key (o : Nat) (h : o + 32 ≤ 136) : byteArrayReadPubkey d' o = byteArrayReadPubkey d o := by
    unfold byteArrayReadPubkey
    rw [word o (by omega), word (o + 8) (by omega), word (o + 16) (by omega), word (o + 24) (by omega)]
  have byte (o : Nat) (h : o < 136) : byteArrayRead d' o = byteArrayRead d o := same o h
  unfold Rec.Portfolio.readBytes
  simp only [Rec.Portfolio.mk.injEq]
  repeat' refine And.intro ?_ ?_
  all_goals first
    | exact word _ (by decide)
    | exact key _ (by decide)
    | exact half _ (by decide)
    | exact byte _ (by decide)

end Percolator.Core.Proofs.TradeCamePut
