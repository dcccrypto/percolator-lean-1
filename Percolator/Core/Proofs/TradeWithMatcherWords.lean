import Percolator.Core.Compiled.Trade
import LeanSVM.Verify.OfferCallProof
import LeanSVM.Verify.OfferCallCopy

/-!
# Op 23: where the words of the second pass lie

What the compiled step reads in its room, and what it leaves in `out`.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TradeWithMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall
open LeanSVM.Verify.DslArith LeanSVM.Verify.Query Percolator

/-! ### The calculation -/

/-- `fillWords` after its loads: the values of the words of its input. -/
def fillIn (s : SvmState) (i : Ptr) : Scalar Filled :=
  fillCalc (s.readU64 (i + 480)) (s.readU64 (i + 488)) (s.readU64 (i + 496)) (s.readU64 (i + 504))
    (s.readU64 (i + 512)) (s.readU64 (i + 520)) (s.readU64 (i + 72))
    ⟨s.readU64 (i + 0), s.readU64 (i + 8), s.readU64 (i + 16), s.readU64 (i + 24), s.readU64 (i + 32),
      s.readU64 (i + 40), s.readU64 (i + 80), s.readU64 (i + 88), s.readU64 (i + 96), s.readU64 (i + 104),
      s.readU64 (i + 128), s.readU64 (i + 136), s.readU64 (i + 144), s.readU64 (i + 320), s.readU64 (i + 328),
      s.readU64 (i + 336), s.readU64 (i + 344), s.readU64 (i + 352), s.readU64 (i + 368), s.readU64 (i + 376),
      s.readU64 (i + 384), s.readU64 (i + 48), s.readU64 (i + 400), s.readU64 (i + 56), s.readU64 (i + 64)⟩
    (positionOf (s.readU64 (i + 160)) (s.readU64 (i + 168)) (s.readU64 (i + 176)) (s.readU64 (i + 184))
      (s.readU64 (i + 192)) (s.readU64 (i + 200)) (s.readU64 (i + 208)))
    (positionOf (s.readU64 (i + 240)) (s.readU64 (i + 248)) (s.readU64 (i + 256)) (s.readU64 (i + 264))
      (s.readU64 (i + 272)) (s.readU64 (i + 280)) (s.readU64 (i + 288)))

def posWords (at_ : UInt64) (x : TradeFill.Position) : Contract.Words :=
  [(at_, 1 + TradeFill.pick x.long 256 (TradeFill.pick x.short 512 0)), (at_ + 8, x.long + x.short),
    (at_ + 16, x.entryK), (at_ + 24, x.unpaid), (at_ + 32, x.mm), (at_ + 40, x.im), (at_ + 48, x.lock)]

/-- What `fillWords` stores. -/
def fillOut (v : Filled) : Contract.Words :=
  [(0, v.book.long.contracts), (8, v.book.long.units), (16, v.book.short.contracts), (24, v.book.short.units),
    (32, v.book.pool.cash), (40, v.book.pool.crossMarginBuffer), (48, v.book.pool.owed), (56, v.book.pool.lent),
    (64, v.book.openLegs), (72, v.book.fees), (80, v.book.premium), (88, v.book.premiumSlot),
    (96, v.book.fundingOwed)] ++
  posWords 160 v.a ++ posWords 240 v.b ++
  [(320, v.n.debt), (328, v.n.freed), (336, v.n.gets), (344, v.n.pays), (352, (if v.n.needsInitial then 1 else 0) +
    if v.k.needsInitial then 65536 else 0),
    (360, v.k.debt), (368, v.k.freed), (376, v.k.gets), (384, v.k.pays),
    (400, v.creditA), (408, v.creditB)]

theorem fillWords_run (i o : Ptr) (s : SvmState) :
    fillWords i o s = ((fillIn s i).run >>= fun v => fun t => .ok () (Contract.writeWords o t (fillOut v))) s := rfl

/-- The words that `stepWork` brings into its room. -/
def roomWords (s : SvmState) (run leg ans d rt rm : Ptr) : Contract.Words :=
  copied s d [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88), (376, 96),
    (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344), (0, 352),
    (232, 368), (248, 376), (240, 384), (288, 400), (264, 408), (272, 48), (440, 56), (448, 64)] ++
  copied s run [(264, 72)] ++
  copied s rt [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] ++
  copied s rm [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)] ++
  [(480, (s.readU8 (leg + 1)).toUInt64), (488, (s.readU8 (leg + 0)).toUInt64), (496, s.readU64 (leg + 2)),
    (504, s.readU64 (leg + 10))] ++ copied s ans [(0, 512), (8, 520)]

theorem calcF_is : calcF = fillWords := by
  funext i o
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

/-- Writes into the first `m` bytes at `p` leave a word that lies outside them. -/
theorem kept64 (p q : Ptr) (m : Nat) (fit : p.toNat + m < 2 ^ 64) (small : q.toNat + 8 < 2 ^ 64)
    (apart : q.toNat + 8 ≤ p.toNat ∨ p.toNat + m ≤ q.toNat) (fs : Contract.Words)
    (inside : ∀ f ∈ fs, f.1.toNat + 8 ≤ m) (s : SvmState) :
    (Contract.writeWords p s fs).readU64 q = s.readU64 q := by
  refine LeanSVM.Verify.DslStageCheckKit.writeWords_readU64_outside p s fs q (by omega) (fun f at_ => ?_) (fun f
    at_ => ?_)
  · have := inside f at_
    have : (p + f.1).toNat = p.toNat + f.1.toNat := u64_add_toNat_noWrap (by omega)
    omega
  · have := inside f at_
    have : (p + f.1).toNat = p.toNat + f.1.toNat := u64_add_toNat_noWrap (by omega)
    unfold spansDisjoint
    have eight : (8 : UInt64).toNat = 8 := rfl
    omega

theorem kept8 (p q : Ptr) (m : Nat) (fit : p.toNat + m < 2 ^ 64)
    (apart : q.toNat < p.toNat ∨ p.toNat + m ≤ q.toNat) (fs : Contract.Words)
    (inside : ∀ f ∈ fs, f.1.toNat + 8 ≤ m) (s : SvmState) :
    (Contract.writeWords p s fs).readU8 q = s.readU8 q := by
  have same := LeanSVM.Verify.DslCreateRecord.writeWords_outside (p := p) (x := q) (n := m) fit
    (show ¬ inSpanNat p m q by
      unfold inSpanNat
      omega) fs s inside
  unfold SvmState.readU8
  rw [same]

theorem copied_kept (p src : Ptr) (m n : Nat) (fit : p.toNat + m < 2 ^ 64) (small : src.toNat + n < 2 ^ 64)
    (apart : src.toNat + n ≤ p.toNat ∨ p.toNat + m ≤ src.toNat) (fs : Contract.Words)
    (inside : ∀ f ∈ fs, f.1.toNat + 8 ≤ m) (s : SvmState) (l : List (UInt64 × UInt64))
    (reads : ∀ w ∈ l, w.1.toNat + 8 ≤ n) : copied (Contract.writeWords p s fs) src l = copied s src l := by
  refine List.map_congr_left fun w at_ => ?_
  have := reads w at_
  have : (src + w.1).toNat = src.toNat + w.1.toNat := u64_add_toNat_noWrap (by omega)
  exact congrArg (Prod.mk w.2) (kept64 p _ m fit (by omega) (by omega) fs inside s)

theorem in_even (s : SvmState) (run leg ans d rt rm : Ptr) :
    ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat % 8 = 0 := by
  simp [roomWords, copied]

/-- A word of the room, by what was brought there last. -/
theorem room_read (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) (o v : UInt64) (fits : o.toNat + 8 ≤ 944)
    (even : o.toNat % 8 = 0) (found : (roomWords s run leg ans d rt rm).reverse.lookup o = some v) :
    (Contract.writeWords buf s (roomWords s run leg ans d rt rm)).readU64 (buf + o) = v := by
  rw [readU64_writeWords buf 944 top64 o fits even _
    (fun f at_ => ⟨inside f at_, in_even s run leg ans d rt rm f at_⟩), found]
  rfl

theorem in_market (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) :
    let r := Contract.writeWords buf s (roomWords s run leg ans d rt rm)
    (⟨r.readU64 (buf + 0), r.readU64 (buf + 8), r.readU64 (buf + 16), r.readU64 (buf + 24), r.readU64 (buf + 32),
      r.readU64 (buf + 40), r.readU64 (buf + 80), r.readU64 (buf + 88), r.readU64 (buf + 96), r.readU64 (buf +
      104), r.readU64 (buf + 128), r.readU64 (buf + 136), r.readU64 (buf + 144), r.readU64 (buf + 320),
      r.readU64 (buf + 328), r.readU64 (buf + 336), r.readU64 (buf + 344), r.readU64 (buf + 352), r.readU64
      (buf + 368), r.readU64 (buf + 376), r.readU64 (buf + 384), r.readU64 (buf + 48), r.readU64 (buf + 400),
      r.readU64 (buf + 56), r.readU64 (buf + 64)⟩ : Market) =
      (⟨s.readU64 (d + 304), s.readU64 (d + 320), s.readU64 (d + 336), s.readU64 (d + 312), s.readU64 (d + 328),
          s.readU64 (d + 344), s.readU64 (d + 360), s.readU64 (d + 368), s.readU64 (d + 376), s.readU64 (d + 384),
          s.readU64 (d + 352), s.readU64 (d + 400), s.readU64 (d + 296), s.readU64 (d + 280), s.readU64 (d + 208),
          s.readU64 (d + 216), s.readU64 (d + 256), s.readU64 (d + 0), s.readU64 (d + 232), s.readU64 (d + 248),
          s.readU64 (d + 240), s.readU64 (d + 272), s.readU64 (d + 288), s.readU64 (d + 440),
          s.readU64 (d + 448)⟩ : Market) := by
  intro r
  have look := room_read s buf run leg ans d rt rm top64 inside
  simp only [r]
  rw [look 0 _ (by decide) (by decide) rfl,
    look 8 _ (by decide) (by decide) rfl,
    look 16 _ (by decide) (by decide) rfl,
    look 24 _ (by decide) (by decide) rfl,
    look 32 _ (by decide) (by decide) rfl,
    look 40 _ (by decide) (by decide) rfl,
    look 80 _ (by decide) (by decide) rfl,
    look 88 _ (by decide) (by decide) rfl,
    look 96 _ (by decide) (by decide) rfl,
    look 104 _ (by decide) (by decide) rfl,
    look 128 _ (by decide) (by decide) rfl,
    look 136 _ (by decide) (by decide) rfl,
    look 144 _ (by decide) (by decide) rfl,
    look 320 _ (by decide) (by decide) rfl,
    look 328 _ (by decide) (by decide) rfl,
    look 336 _ (by decide) (by decide) rfl,
    look 344 _ (by decide) (by decide) rfl,
    look 352 _ (by decide) (by decide) rfl,
    look 368 _ (by decide) (by decide) rfl,
    look 376 _ (by decide) (by decide) rfl,
    look 384 _ (by decide) (by decide) rfl,
    look 48 _ (by decide) (by decide) rfl,
    look 400 _ (by decide) (by decide) rfl,
    look 56 _ (by decide) (by decide) rfl,
    look 64 _ (by decide) (by decide) rfl]

theorem in_taker (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) :
    let r := Contract.writeWords buf s (roomWords s run leg ans d rt rm)
    positionOf (r.readU64 (buf + 160)) (r.readU64 (buf + 168)) (r.readU64 (buf + 176)) (r.readU64 (buf + 184))
      (r.readU64 (buf + 192)) (r.readU64 (buf + 200)) (r.readU64 (buf + 208)) =
      (positionOf (s.readU64 (rt + 0)) (s.readU64 (rt + 48)) (s.readU64 (rt + 56)) (s.readU64 (rt + 64))
          (s.readU64 (rt + 72)) (s.readU64 (rt + 80)) (s.readU64 (rt + 88))) := by
  intro r
  have look := room_read s buf run leg ans d rt rm top64 inside
  simp only [r]
  rw [look 160 _ (by decide) (by decide) rfl,
    look 168 _ (by decide) (by decide) rfl,
    look 176 _ (by decide) (by decide) rfl,
    look 184 _ (by decide) (by decide) rfl,
    look 192 _ (by decide) (by decide) rfl,
    look 200 _ (by decide) (by decide) rfl,
    look 208 _ (by decide) (by decide) rfl]

theorem in_maker (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) :
    let r := Contract.writeWords buf s (roomWords s run leg ans d rt rm)
    positionOf (r.readU64 (buf + 240)) (r.readU64 (buf + 248)) (r.readU64 (buf + 256)) (r.readU64 (buf + 264))
      (r.readU64 (buf + 272)) (r.readU64 (buf + 280)) (r.readU64 (buf + 288)) =
      (positionOf (s.readU64 (rm + 0)) (s.readU64 (rm + 48)) (s.readU64 (rm + 56)) (s.readU64 (rm + 64))
          (s.readU64 (rm + 72)) (s.readU64 (rm + 80)) (s.readU64 (rm + 88))) := by
  intro r
  have look := room_read s buf run leg ans d rt rm top64 inside
  simp only [r]
  rw [look 240 _ (by decide) (by decide) rfl,
    look 248 _ (by decide) (by decide) rfl,
    look 256 _ (by decide) (by decide) rfl,
    look 264 _ (by decide) (by decide) rfl,
    look 272 _ (by decide) (by decide) rfl,
    look 280 _ (by decide) (by decide) rfl,
    look 288 _ (by decide) (by decide) rfl]

/-- What `fillWords` reads in the room that `stepWork` filled. -/
theorem in_calc (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) :
    fillIn (Contract.writeWords buf s (roomWords s run leg ans d rt rm)) buf =
      fillCalc (s.readU8 (leg + 1)).toUInt64 (s.readU8 (leg + 0)).toUInt64 (s.readU64 (leg + 2))
        (s.readU64 (leg + 10)) (s.readU64 (ans + 0)) (s.readU64 (ans + 8)) (s.readU64 (run + 264))
        ⟨s.readU64 (d + 304), s.readU64 (d + 320), s.readU64 (d + 336), s.readU64 (d + 312), s.readU64 (d + 328),
          s.readU64 (d + 344), s.readU64 (d + 360), s.readU64 (d + 368), s.readU64 (d + 376), s.readU64 (d + 384),
          s.readU64 (d + 352), s.readU64 (d + 400), s.readU64 (d + 296), s.readU64 (d + 280), s.readU64 (d + 208),
          s.readU64 (d + 216), s.readU64 (d + 256), s.readU64 (d + 0), s.readU64 (d + 232), s.readU64 (d + 248),
          s.readU64 (d + 240), s.readU64 (d + 272), s.readU64 (d + 288), s.readU64 (d + 440), s.readU64 (d + 448)⟩
        (positionOf (s.readU64 (rt + 0)) (s.readU64 (rt + 48)) (s.readU64 (rt + 56)) (s.readU64 (rt + 64))
          (s.readU64 (rt + 72)) (s.readU64 (rt + 80)) (s.readU64 (rt + 88)))
        (positionOf (s.readU64 (rm + 0)) (s.readU64 (rm + 48)) (s.readU64 (rm + 56)) (s.readU64 (rm + 64))
          (s.readU64 (rm + 72)) (s.readU64 (rm + 80)) (s.readU64 (rm + 88))) := by
  have look := room_read s buf run leg ans d rt rm top64 inside
  unfold fillIn
  rw [in_market s buf run leg ans d rt rm top64 inside, in_taker s buf run leg ans d rt rm top64 inside,
    in_maker s buf run leg ans d rt rm top64 inside,
    look 512 _ (by decide) (by decide) rfl,
    look 520 _ (by decide) (by decide) rfl,
    look 480 _ (by decide) (by decide) rfl,
    look 488 _ (by decide) (by decide) rfl,
    look 496 _ (by decide) (by decide) rfl,
    look 504 _ (by decide) (by decide) rfl,
    look 72 _ (by decide) (by decide) rfl]

theorem out_inside (v : Filled) : ∀ f ∈ fillOut v, f.1.toNat + 8 ≤ 416 ∧ f.1.toNat % 8 = 0 := by
  simp [fillOut, posWords]

/-- What `fillWords` left in `out`. -/
theorem out_read (s1 : SvmState) (out : Ptr) (fit : out.toNat + 416 < 2 ^ 64) (v : Filled) (o w : UInt64)
    (inside : o.toNat + 8 ≤ 416) (even : o.toNat % 8 = 0) (found : (fillOut v).reverse.lookup o = some w) :
    (Contract.writeWords out s1 (fillOut v)).readU64 (out + o) = w := by
  rw [readU64_writeWords out 416 fit o inside even _ (out_inside v), found]
  rfl

theorem out_bw (s1 : SvmState) (out : Ptr) (fit : out.toNat + 416 < 2 ^ 64) (v : Filled) :
    copied (Contract.writeWords out s1 (fillOut v)) out [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360), (40,
      368), (48, 376), (56, 384),
    (64, 352), (72, 400),
    (80, 296), (88, 440), (96, 448)] =
      (bookWords v.book).words  := by
  change [(320, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 0)), (336, (Contract.writeWords out s1
    (fillOut v)).readU64 (out + 8)), (328, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 16)), (344,
    (Contract.writeWords out s1 (fillOut v)).readU64 (out + 24)), (360, (Contract.writeWords out s1 (fillOut
      v)).readU64 (out + 32)), (368, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 40)), (376,
        (Contract.writeWords out s1 (fillOut v)).readU64
    (out + 48)), (384, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 56)), (352, (Contract.writeWords
      out s1 (fillOut v)).readU64 (out + 64)), (400, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 72)),
    (296, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 80)), (440,
      (Contract.writeWords out s1 (fillOut v)).readU64 (out + 88)), (448,
      (Contract.writeWords out s1 (fillOut v)).readU64 (out + 96))] = _
  rw [out_read s1 out fit v 0 _ (by decide) (by decide) rfl, out_read s1 out fit v 8 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 16 _ (by decide) (by decide) rfl, out_read s1 out fit v 24 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 32 _ (by decide) (by decide) rfl, out_read s1 out fit v 40 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 48 _ (by decide) (by decide) rfl, out_read s1 out fit v 56 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 64 _ (by decide) (by decide) rfl, out_read s1 out fit v 72 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 80 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 88 _ (by decide) (by decide) rfl, out_read s1 out fit v 96 _ (by decide) (by decide) rfl]
  rfl

theorem out_tw (s1 : SvmState) (out : Ptr) (fit : out.toNat + 416 < 2 ^ 64) (v : Filled) :
    copied (Contract.writeWords out s1 (fillOut v)) out [(160, 0), (168, 48), (176, 56), (184, 64), (192, 72),
      (200, 80), (208, 88)] =
      (positionWords v.a).words  := by
  change [(0, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 160)), (48, (Contract.writeWords out s1
    (fillOut v)).readU64 (out + 168)), (56, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 176)), (64,
    (Contract.writeWords out s1 (fillOut v)).readU64 (out + 184)), (72, (Contract.writeWords out s1 (fillOut
      v)).readU64 (out + 192)), (80, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 200)), (88,
        (Contract.writeWords out s1 (fillOut v)).readU64
    (out + 208))] = _
  rw [out_read s1 out fit v 160 _ (by decide) (by decide) rfl, out_read s1 out fit v 168 _ (by decide) (by decide)
    rfl,
    out_read s1 out fit v 176 _ (by decide) (by decide) rfl, out_read s1 out fit v 184 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 192 _ (by decide) (by decide) rfl, out_read s1 out fit v 200 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 208 _ (by decide) (by decide) rfl]
  rfl

theorem out_mw (s1 : SvmState) (out : Ptr) (fit : out.toNat + 416 < 2 ^ 64) (v : Filled) :
    copied (Contract.writeWords out s1 (fillOut v)) out [(240, 0), (248, 48), (256, 56), (264, 64), (272, 72),
      (280, 80), (288, 88)] =
      (positionWords v.b).words  := by
  change [(0, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 240)), (48, (Contract.writeWords out s1
    (fillOut v)).readU64 (out + 248)), (56, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 256)), (64,
    (Contract.writeWords out s1 (fillOut v)).readU64 (out + 264)), (72, (Contract.writeWords out s1 (fillOut
      v)).readU64 (out + 272)), (80, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 280)), (88,
        (Contract.writeWords out s1 (fillOut v)).readU64
    (out + 288))] = _
  rw [out_read s1 out fit v 240 _ (by decide) (by decide) rfl, out_read s1 out fit v 248 _ (by decide) (by decide)
    rfl,
    out_read s1 out fit v 256 _ (by decide) (by decide) rfl, out_read s1 out fit v 264 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 272 _ (by decide) (by decide) rfl, out_read s1 out fit v 280 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 288 _ (by decide) (by decide) rfl]
  rfl

end Percolator.Core.Impl.TradeWithMatcher
