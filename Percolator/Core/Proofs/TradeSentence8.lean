import Percolator.Core.Proofs.TradeSentences
import Percolator.Core.Proofs.FundingArith
import Percolator.Core.Proofs.SaneLimits

/-!
# Op 11 and Op 23, sentence 8: the premium

`premiumMoves`: the three words that a trade writes of the premium are what the page says.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole batch batch_iff)
open Percolator.Core.Proofs.TradePurse (topAll)
open Percolator.Core.Proofs.TradeFill (fillTaker_eq)

/-- `start` as the audit page says it. -/
theorem start_int {opens contracts old : UInt64} {goal : Nat} {p own : Int}
    (is : (old.toNat : Int) - PREM_ZERO.toNat = p) (to : (goal : Int) = PREM_ZERO.toNat + own) :
    (Proofs.TradeStep.start opens contracts old.toNat goal : Int) - PREM_ZERO.toNat =
      Funding.thinned p own opens.toNat contracts.toNat := by
  unfold Proofs.TradeStep.start Funding.thinned
  dsimp only
  change _ = p - ((p - _) * (Nat.min (opens.toNat * 1000000 / contracts.toNat - 250000) 750000 : Nat)).tdiv 750000
  have most : Nat.min (opens.toNat * 1000000 / contracts.toNat - 250000) 750000 ≤ 750000 := Nat.min_le_right _ _
  generalize Nat.min (opens.toNat * 1000000 / contracts.toNat - 250000) 750000 = more at *
  have part (n : Nat) : n * more / 750000 ≤ n := by
    have := Nat.mul_le_mul_left n most
    omega
  have over (n : Nat) : ((n : Int) * (more : Int)).tdiv 750000 = ((n * more / 750000 : Nat) : Int) := by
    rw [← Int.natCast_mul]
    rfl
  split
  · next up =>
    have far : p - Max.max (Min.min p own) (Min.min 0 (Max.max p own)) =
        -((Nat.min goal PREM_ZERO.toNat - old.toNat : Nat) : Int) := by
      change _ = -((Min.min goal PREM_ZERO.toNat - old.toNat : Nat) : Int)
      omega
    rw [far, Int.neg_mul, Int.neg_tdiv, over]
    omega
  · next down =>
    have far : p - Max.max (Min.min p own) (Min.min 0 (Max.max p own)) =
        ((old.toNat - Nat.max goal PREM_ZERO.toNat : Nat) : Int) := by
      change _ = ((old.toNat - Max.max goal PREM_ZERO.toNat : Nat) : Int)
      omega
    have less := part (old.toNat - Nat.max goal PREM_ZERO.toNat)
    rw [far, over]
    omega

/-- A quarter, taken in millionths. -/
theorem quarter_of (n : Nat) : n * 250000 / 1000000 = n / 4 :=
  Nat.mul_div_mul_right n 4 (show 0 < 250000 by decide)

/-- A fill at the mark takes off the old premium `p` at least the share of the contracts that it opens. `w` is the share
of all that it moves. -/
theorem thins (p : Int) (o c : Nat) {w : Nat} (more : o * 1000000 / c ≤ w) :
    (Funding.thinned p (0 * 1000000) o c + ((0 * 1000000 - Funding.thinned p (0 * 1000000) o c) *
      (Min.min w 250000 : Nat)).tdiv 1000000).natAbs * 1000000 ≤ p.natAbs * (1000000 - o * 1000000 / c) + 2000000 := by
  generalize share : o * 1000000 / c = s at more
  have is : (Funding.thinned p (0 * 1000000) o c).natAbs =
      p.natAbs - p.natAbs * Min.min (s - 250000) 750000 / 750000 := by
    unfold Funding.thinned
    dsimp only
    rw [share, show Max.max (Min.min p (0 * 1000000)) (Min.min 0 (Max.max p (0 * 1000000))) = 0 by omega, Int.sub_zero]
    have most : Min.min (s - 250000) 750000 ≤ 750000 := Nat.min_le_right _ _
    generalize Min.min (s - 250000) 750000 = e at *
    have less : p.natAbs * e / 750000 ≤ p.natAbs := by
      have := Nat.mul_le_mul_left p.natAbs most
      omega
    rcases Int.natAbs_eq p with h | h
    · rw [show (p * (e : Int)).tdiv 750000 = ((p.natAbs * e / 750000 : Nat) : Int) by
        rw [h, ← Int.natCast_mul]
        simp only [Int.natAbs_natCast]
        rfl]
      omega
    · rw [show (p * (e : Int)).tdiv 750000 = -((p.natAbs * e / 750000 : Nat) : Int) by
        rw [h, Int.neg_mul, Int.neg_tdiv, ← Int.natCast_mul]
        simp only [Int.natAbs_neg, Int.natAbs_natCast]
        rfl]
      omega
  generalize Funding.thinned p (0 * 1000000) o c = q at *
  have part : Min.min w 250000 ≤ 250000 := Nat.min_le_right _ _
  have size : (q + ((0 * 1000000 - q) * (Min.min w 250000 : Nat)).tdiv 1000000).natAbs =
      q.natAbs - q.natAbs * Min.min w 250000 / 1000000 := by
    have less : q.natAbs * Min.min w 250000 / 1000000 ≤ q.natAbs := by
      have := Nat.mul_le_mul_left q.natAbs part
      omega
    rw [Int.zero_mul, Int.zero_sub, Int.neg_mul, Int.neg_tdiv]
    rcases Int.natAbs_eq q with h | h
    · rw [show (q * ((Min.min w 250000 : Nat) : Int)).tdiv 1000000 =
          ((q.natAbs * Min.min w 250000 / 1000000 : Nat) : Int) by
        rw [h, ← Int.natCast_mul]
        simp only [Int.natAbs_natCast]
        rfl]
      omega
    · rw [show (q * ((Min.min w 250000 : Nat) : Int)).tdiv 1000000 =
          -((q.natAbs * Min.min w 250000 / 1000000 : Nat) : Int) by
        rw [h, Int.neg_mul, Int.neg_tdiv, ← Int.natCast_mul]
        simp only [Int.natAbs_neg, Int.natAbs_natCast]
        rfl]
      omega
  rw [size]
  by_cases low : s ≤ 250000
  · rw [show s - 250000 = 0 by omega, Nat.zero_min, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at is
    rw [is]
    have a : p.natAbs * s ≤ p.natAbs * Min.min w 250000 := Nat.mul_le_mul_left _ (Nat.le_min.mpr ⟨more, low⟩)
    have b := Nat.mul_sub p.natAbs 1000000 s
    generalize p.natAbs * Min.min w 250000 = x at *
    generalize p.natAbs * s = y at *
    omega
  · rw [Nat.min_eq_right (show 250000 ≤ w by omega), quarter_of]
    have quarter : (q.natAbs - q.natAbs / 4) * 4 ≤ 3 * q.natAbs + 3 := by
      clear is size
      omega
    have rest : 750000 * q.natAbs ≤ p.natAbs * (1000000 - s) + 749999 := by
      clear size quarter part more
      rcases Nat.le_total s 1000000 with high | high
      · rw [Nat.min_eq_left (by omega)] at is
        have whole : p.natAbs * (s - 250000) + p.natAbs * (1000000 - s) = p.natAbs * 750000 := by
          rw [← Nat.mul_add, show s - 250000 + (1000000 - s) = 750000 by omega]
        generalize p.natAbs * (s - 250000) = x at *
        generalize p.natAbs * (1000000 - s) = y at *
        omega
      · rw [Nat.min_eq_right (by omega)] at is
        omega
    clear is size
    generalize q.natAbs - q.natAbs / 4 = z at *
    generalize p.natAbs * (1000000 - s) = y at *
    omega

/-- Sentence 8 of the trade pages. -/
theorem premiumMoves {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    PremiumMoves d := by
  intro f mem
  intro m after slot far own old moved part
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have header := done.header f mem
  have so := sound done sane mem
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  have maxPrice : MAX_PRICE.toNat < 2 ^ 64 := MAX_PRICE.toNat_lt
  have price : (UInt64.ofNat f.price).toNat = f.price := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt header.sizes.2 maxPrice)
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have now : f.m d.after = marketWith m m' := fd.market
  have newWord : (f.m d.after).premiumEwma = m'.premium := by rw [now]; rfl
  have newSlot : (f.m d.after).premiumSlot = m'.premiumSlot := by rw [now]; rfl
  have newOwed : (f.m d.after).fundingOwed = m'.fundingOwed := by rw [now]; rfl
  have oiL : (f.m d.after).oiLong = m'.long.contracts := by rw [now]; rfl
  have oiS : (f.m d.after).oiShort = m'.short.contracts := by rw [now]; rfl
  have limits : Limits (marketAt d.before f.market) := sane.limits f.market (done.markets f mem).1
  have past : (marketAt d.before f.market).premiumSlot.toNat ≤ d.before.slot.toNat :=
    sane.premiumPast f.market (done.markets f mem).1
  obtain ⟨-, maxL, maxS, subL, subS, -, -, -, bands, -, -, -, -, maxMove, maxMark, premiumTop, owedTop, -⟩ := limits
  have market : marketAt d.before f.market = m := rfl
  rw [market] at maxL maxS maxMove maxMark premiumTop owedTop past
  -- who holds what before
  obtain ⟨short, long, hs0, hl0, -⟩ := Proofs.TradeEffects.fill_fits fd.run
  have hs : short.toNat = Proofs.TradeEffects.heldOf (bookOf m).short (read d.before f.buyer f.market).short := hs0
  have hl : long.toNat = Proofs.TradeEffects.heldOf (bookOf m).long (read d.before f.seller f.market).long := hl0
  have buyerShort : (-position d.before f.buyer f.market).toNat = short.toNat := by
    rw [position_before sane isB.1, market, hs]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.1 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have sellerLong : (position d.before f.seller f.market).toNat = long.toNat := by
    rw [position_before sane isB.2, market, hl]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.2 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have held (side : Impl.Settle.Side) (u : UInt64) (le : u.toNat ≤ side.units.toNat) :
      Proofs.TradeEffects.heldOf side u ≤ side.contracts.toNat := by
    unfold Proofs.TradeEffects.heldOf Proofs.TradeSides.worth
    split
    · omega
    · rename_i cut
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ le)
  have shortLe : short.toNat ≤ m.oiShort.toNat := by
    rw [hs]
    have w := so.within.2
    refine held (bookOf m).short (read d.before f.buyer f.market).short ?_
    change _ ≤ (bookOf (f.m d.before)).short.units.toNat
    omega
  have longLe : long.toNat ≤ m.oiLong.toNat := by
    rw [hl]
    have w := so.within.1
    refine held (bookOf m).long (read d.before f.seller f.market).long ?_
    change _ ≤ (bookOf (f.m d.before)).long.units.toNat
    omega
  have sp := Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) short long
  have closes : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).closes.toNat = f.bothClose d.before := by
    unfold Fill.bothClose
    rw [sp.1, qty, buyerShort, sellerLong]
  have over : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).over.toNat = f.handedOver d.before := by
    unfold Fill.handedOver
    rw [sp.2.1, closes, qty, buyerShort, sellerLong]
  have opens : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens.toNat = f.bothOpen d.before := by
    unfold Fill.bothOpen
    have := sp.2.2
    rw [← closes, ← over]
    omega
  obtain ⟨⟨-, -, -⟩, interest, -⟩ := contracts_moved done sane mem
  dsimp only at interest
  have longs : m'.long.contracts.toNat + f.bothClose d.before = m.oiLong.toNat + f.bothOpen d.before := by
    have := interest.1
    rw [oiL] at this
    exact this
  have shorts : m'.short.contracts.toNat + f.bothClose d.before = m.oiShort.toNat + f.bothOpen d.before := by
    have := interest.2
    rw [oiS] at this
    exact this
  have us : short.toNat.toUInt64 = short := UInt64.ofNat_toNat
  have ul : long.toNat.toUInt64 = long := UInt64.ofNat_toNat
  obtain ⟨split_, isSplit, none, some⟩ := Proofs.TradeEffects.fill_premium
    (show (fill (termsOf m) ⟨UInt64.ofNat f.qty, UInt64.ofNat f.price⟩ d.before.slot (bookOf m)
      (read d.before f.buyer f.market) (read d.before f.seller f.market)).eval = .ok (m', (a', ta), (b', tb)) from
      fd.run)
  have s_eq : split_ = Impl.TradeMoney.split (UInt64.ofNat f.qty) short long := by
    rw [isSplit, ← hs, ← hl, us, ul]
  rw [s_eq] at none some
  have fee : (termsOf m).feeBps = m.tradeFeeBps := rfl
  have both : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).over +
      (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens = 0 ↔
      f.handedOver d.before + f.bothOpen d.before = 0 := by
    have o := (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).over.toNat_lt
    have small : f.handedOver d.before + f.bothOpen d.before < 2 ^ 64 := by
      have := (UInt64.ofNat f.qty).toNat_lt
      have c := sp.2.2
      rw [closes, over, opens] at c
      omega
    rw [← UInt64.toNat_inj, Settle.add_toNat (by rw [over, opens]; exact small), over, opens]
    rfl
  by_cases still : m.tradeFeeBps = 0 ∨ f.handedOver d.before + f.bothOpen d.before = 0
  · rw [ite_eq_left still, newWord, newSlot, newOwed]
    refine none fun moves => ?_
    rcases still with h | h
    · exact moves.2 h
    · exact moves.1 (both.mpr h)
  rw [ite_eq_right still]
  have free : m.tradeFeeBps ≠ 0 := fun h => still (.inl h)
  have moved : f.handedOver d.before + f.bothOpen d.before ≠ 0 := fun h => still (.inr h)
  have moves : Proofs.TradeFill.Moves (termsOf m) (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long) :=
    ⟨fun h => moved (both.mp h), free⟩
  obtain ⟨slotNow, owedIs, pulls⟩ := some moves
  have bound : f.handedOver d.before + f.bothOpen d.before ≤ 10 ^ 13 := by
    have top : MAX_OI.toNat = 10 ^ 13 := rfl
    have a := UInt64.le_iff_toNat_le.mp maxL
    have b := UInt64.le_iff_toNat_le.mp maxS
    obtain ⟨short2, long2, hs2, hl2, -, -, -, limits2⟩ := Proofs.TradeEffects.fill_fits fd.run
    dsimp only at limits2
    have o : f.handedOver d.before = min (f.qty - f.bothClose d.before)
        (max short.toNat long.toNat - f.bothClose d.before) := by
      unfold Fill.handedOver
      rw [buyerShort, sellerLong]
    have c : f.bothClose d.before = min f.qty (min short.toNat long.toNat) := by
      unfold Fill.bothClose
      rw [buyerShort, sellerLong]
    have sum := sp.2.2
    rw [closes, over, opens, qty] at sum
    by_cases none_ : f.bothOpen d.before = 0
    · omega
    have same2 : short2 = short ∧ long2 = long :=
      ⟨UInt64.toNat_inj.mp (by rw [hs2, hs]), UInt64.toNat_inj.mp (by rw [hl2, hl])⟩
    rw [same2.1, same2.2] at limits2
    have o2 : (Impl.TradeMoney.split (⟨UInt64.ofNat f.qty, UInt64.ofNat f.price⟩ : Order).qty short long).opens ≠
        0 := fun z => none_ (by
      rw [← opens]
      exact congrArg UInt64.toNat z)
    obtain ⟨-, -, l3, l4, -⟩ := limits2.resolve_left o2
    have c3 := UInt64.le_iff_toNat_le.mp l3
    have c4 := UInt64.le_iff_toNat_le.mp l4
    omega
  have mark : (termsOf m).mark.toNat = f.mark d.before := rfl
  have chosen : (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark).toNat =
      if f.price = 0 then f.mark d.before else f.price := by
    unfold pick
    by_cases z : f.price = 0
    · have z' : UInt64.ofNat f.price = 0 := by rw [z]; rfl
      rw [z', show ((0 : UInt64) != 0) = false from rfl, ite_eq_right Bool.false_ne_true, ite_eq_left z, mark]
    · have nz : UInt64.ofNat f.price ≠ 0 := fun h => z (by rw [← price, h]; rfl)
      rw [ite_eq_right z, show (UInt64.ofNat f.price != 0) = true by simpa using nz, ite_eq_left rfl, price]
  have p12 : MAX_PRICE.toNat = 10 ^ 12 := rfl
  have markLe := UInt64.le_iff_toNat_le.mp maxMark
  have priceLe : (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark).toNat ≤ 10 ^ 12 := by
    rw [chosen]
    have := header.sizes.2
    split
    · change m.markPrice.toNat ≤ _
      omega
    · omega
  have moveLe : m.maxMoveBps.toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp maxMove
  have topIs : (termsOf m).premTop.toNat = Funding.top m := Proofs.FundingArith.top_toNat ..
  have largest := Proofs.FundingArith.top_le m moveLe
  -- the premium that the fill starts from
  have faded : ((Proofs.TradeFill.faded (termsOf m) d.before.slot (bookOf m)).toNat : Int) - PREM_ZERO.toNat =
      Funding.premiumAt m slot := Proofs.FundingArith.stored_int m d.before.slot
  have oldMost : (Funding.premiumAt m slot).natAbs ≤ 150000000000 :=
    Nat.le_trans (Proofs.FundingArith.premiumAt_abs m _) (Nat.le_trans premiumTop largest)
  have z62 : PREM_ZERO.toNat = 4611686018427387904 := by decide
  have full : PREM_FULL.toNat = 1000000000000 := rfl
  have pulled := pulls (by omega) priceLe (by change m.markPrice.toNat ≤ _; omega) (by rw [over, opens]; exact bound)
    (by omega) (by rw [over, opens]; exact moved)
  have own_ : (Proofs.TradeStep.target (termsOf m)
      (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark) : Int) = PREM_ZERO.toNat + own := by
    have dist : Proofs.TradeStep.distance (termsOf m)
        (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark) ≤ 150000000000 := by
      have cut : (termsOf m).premTop.toNat / 1000000 * 1000000 ≤ (termsOf m).premTop.toNat := Nat.div_mul_le_self _ _
      unfold Proofs.TradeStep.distance
      exact Nat.le_trans (Nat.mul_le_mul_right 1000000 (Nat.min_le_right _ _)) (by omega)
    unfold Proofs.TradeStep.target
    change _ = (PREM_ZERO.toNat : Int) + (if f.price = 0 then 0 else
      if f.mark d.before ≤ f.price then far else -far) * 1000000
    simp only [UInt64.le_iff_toNat_le, mark, chosen]
    by_cases z : f.price = 0
    · rw [ite_eq_left z, ite_eq_left z, ite_eq_left (Nat.le_refl _)]
      have d0 : Proofs.TradeStep.distance (termsOf m)
          (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark) = 0 := by
        unfold Proofs.TradeStep.distance
        rw [chosen, ite_eq_left z, mark, Nat.sub_self, Nat.add_zero, Nat.zero_mul, Nat.zero_div]
        exact (congrArg (· * 1000000) (Nat.zero_min _)).trans (Nat.zero_mul _)
      rw [d0]
      omega
    have farIs : far * 1000000 = (Proofs.TradeStep.distance (termsOf m)
        (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark) : Int) := by
      change Min.min ((f.far d.before : Int) * 1000000 / (f.mark d.before : Int))
          ((Funding.top m / 1000000 : Nat) : Int)
        * 1000000 = _
      unfold Proofs.TradeStep.distance Fill.far
      rw [chosen, ite_eq_right z, mark, topIs]
      change _ = ((Min.min (α := Nat)
        ((f.price - f.mark d.before + (f.mark d.before - f.price)) * 1000000 / f.mark d.before)
        (Funding.top m / 1000000) * 1000000 : Nat) : Int)
      have q : ((f.price - f.mark d.before + (f.mark d.before - f.price) : Nat) : Int) * 1000000 /
          (f.mark d.before : Int) =
          (((f.price - f.mark d.before + (f.mark d.before - f.price)) * 1000000 / f.mark d.before : Nat) : Int) := by
        rw [Int.natCast_ediv, Int.natCast_mul]
        rfl
      rw [q]
      generalize (f.price - f.mark d.before + (f.mark d.before - f.price)) * 1000000 / f.mark d.before = v
      omega
    rw [ite_eq_right z, ite_eq_right z]
    split
    · rw [farIs]
      exact Int.natCast_add _ _
    · rw [Int.neg_mul, farIs]
      have le : Proofs.TradeStep.distance (termsOf m)
          (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark) ≤ PREM_ZERO.toNat := by omega
      omega
  have contracts : (Impl.Settle.greatest m'.long.contracts m'.short.contracts).toNat =
      max (f.m d.after).oiLong.toNat (f.m d.after).oiShort.toNat := by
    rw [oiL, oiS, Settle.greatest_toNat]
  have movedNat : (split_.over + split_.opens).toNat = f.handedOver d.before + f.bothOpen d.before := by
    rw [s_eq, Settle.add_toNat (by rw [over, opens]; omega), over, opens]
  rw [s_eq] at movedNat
  have exact_ := pulled.exact_ free (by
    change (m.tradeFeeBps != 0) = true
    simpa using free)
  -- what the new contracts take of it
  have first := start_int (opens := (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens)
    (contracts := Impl.Settle.greatest m'.long.contracts m'.short.contracts) faded own_
  rw [opens, contracts] at first
  change _ = old at first
  dsimp only at exact_
  rw [own_, movedNat, contracts] at exact_
  have partIs : Nat.min ((f.handedOver d.before + f.bothOpen d.before) * 1000000 /
      max (f.m d.after).oiLong.toNat (f.m d.after).oiShort.toNat) 250000 = part := rfl
  rw [partIs] at exact_
  refine ⟨?_, newSlot.trans slotNow, ?_⟩
  · unfold Funding.premium
    change ((f.m d.after).premiumEwma.toNat : Int) - PREM_ZERO.toNat = _
    rw [newWord, exact_]
    generalize Proofs.TradeStep.start _ _ _ _ = from_ at first ⊢
    rw [show (PREM_ZERO.toNat : Int) + own - from_ = own - old by omega]
    change _ = old + ((own - old) * part).tdiv 1000000
    omega
  · have within : Proofs.FundingArith.Bounded m := ⟨premiumTop, owedTop⟩
    unfold Funding.owed
    change ((f.m d.after).fundingOwed.toNat : Int) - PREM_ZERO.toNat = _
    rw [newOwed, owedIs]
    unfold Proofs.TradeFill.owedNow
    change ((if m.rawBasisLong = 0 ∧ m.rawBasisShort = 0 then PREM_ZERO else _).toNat : Int) - PREM_ZERO.toNat = _
    split
    · omega
    · exact Proofs.FundingArith.owedAt_int m d.before.slot moveLe within

/-- Sentence 8b follows from sentence 8 alone. -/
theorem oldPremiumThins {d : Deal} (moves : PremiumMoves d) : OldPremiumThins d := by
  intro f mem m m' share fee opened atMark
  have is := moves f mem
  dsimp only at is
  rw [ite_eq_right fun c => c.elim fee fun z => opened (Nat.add_eq_zero_iff.mp z).2] at is
  have now := is.1
  have own : (if f.price = 0 then (0 : Int) else if f.mark d.before ≤ f.price then
      Min.min ((f.far d.before : Int) * 1000000 / (f.mark d.before : Int))
        ((Funding.top (f.m d.before) : Int) / 1000000)
      else -Min.min ((f.far d.before : Int) * 1000000 / (f.mark d.before : Int))
        ((Funding.top (f.m d.before) : Int) / 1000000)) = 0 := by
    split
    · rfl
    · next some =>
      have eq := atMark.resolve_left some
      have none : f.far d.before = 0 := by
        unfold Fill.far
        rw [eq]
        omega
      rw [ite_eq_left (Nat.le_of_eq eq.symm), none]
      simp only [Int.natCast_zero, Int.zero_mul, Int.zero_ediv]
      omega
  rw [own] at now
  clear own is atMark
  change (Funding.premium m').natAbs * 1000000 ≤ (Funding.premiumAt m d.before.slot.toNat).natAbs *
    (1000000 - share) + 2000000
  change Funding.premium m' = _ at now
  rw [now]
  have more : share ≤ (f.handedOver d.before + f.bothOpen d.before) * 1000000 /
      max m'.oiLong.toNat m'.oiShort.toNat := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  exact thins _ _ _ more

end Percolator.Core.Proofs.TradeDone
