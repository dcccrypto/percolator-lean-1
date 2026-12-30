import Percolator.Core.Proofs.TradeCredit
import Percolator.Core.Proofs.TradeSize

/-! # A trade that both can afford is never refused (trade sentence 17, on the calculation)

`single_works`: the fill and both money checks succeed for every order that the market allows and that both traders can
afford. A liquidation may have cut the market: then the margins are asked with a small cushion (`TradeSize`). Unpaid
gains count towards initial margins in the share that the market had money for BEFORE the trade, which is at most what
the program counts after it. What is assumed is what the
promise's `CanTrade` and `Sane` say, as numbers; nothing about the program that calls the calculation is said here. -/
namespace Percolator.Core.Proofs.TradeAffords

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle (Side Pool excess least)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split split Split.charged Split.takenOff pay Money)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Impl.TradeBook (bookBoth)
open Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeStep (gap gap_eq feeOf priceDiff)
open Percolator.Core.Proofs.TradeMoney (split_ok takenOff_ok pay_ok)
open Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeFill Percolator.Core.Proofs.TradeReduces
open Percolator.Core.Proofs.CreditSafe (shareNat fundsNat)
open Percolator.Core.Proofs.TradeCredit (gainOf fill_credit)
open Percolator.Core.Proofs.TradeEffects (heldOf position Sound)
open Percolator.Core.Proofs.TradeSize (askedMargin move_runs fill_margins)
open Percolator.Core.Audit.Positions (ShareKept)

/-! ## The parts -/

/-- A share of a value that fits can always be computed. -/
theorem fee_works {mark n bps : UInt64} (value : n.toNat * mark.toNat ≤ 10 ^ 23) (hb : bps.toNat ≤ 10000) :
    ∃ r, (Impl.Settle.shareOfValue mark n bps).eval = .ok r ∧ r.toNat ≤ 10 ^ 17 := by
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  have e4 : BPS_DEN.toNat = 10000 := rfl
  have v : ceilDiv (n.toNat * mark.toNat) 1000000 ≤ 10 ^ 17 := by
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  have sh : ceilDiv (ceilDiv (n.toNat * mark.toNat) 1000000 * bps.toNat) 10000 ≤ 10 ^ 17 := by
    have := Nat.mul_le_mul v hb
    generalize ceilDiv (n.toNat * mark.toNat) 1000000 * bps.toNat = w at *
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  obtain ⟨w, h1⟩ := ceil_works (a := n) (b := mark) (d := POS_SCALE) (by decide) (by rw [e6]; omega)
  have ew := (mulDivCeil_exact h1).2.2.1
  rw [e6] at ew
  obtain ⟨r, h2⟩ := ceil_works (a := w) (b := bps) (d := LeanSVM.Verify.BPS_SCALE) (by decide) (by
    rw [scale, e4, ew, ← Proofs.Settle.ceilDiv_eq]
    exact Nat.lt_of_le_of_lt sh (by decide))
  have h3 : (Impl.Settle.shareOfValue mark n bps).eval = .ok r := by
    simp only [Impl.Settle.shareOfValue, Scalar.eval_ok_bind]
    exact ⟨w, h1, h2⟩
  have er := shareOfValue_ok h3
  rw [e6, e4] at er
  exact ⟨r, h3, by omega⟩

/-- The money part of a fill works if the one who pays the price difference can hold it with his fee. -/
theorem pay_all_works {t : Terms} {s : Split} {qty price contracts fees premium : UInt64}
    (feeBps : t.feeBps.toNat ≤ 10000)
    (valueB : (s.charged true).toNat * t.mark.toNat ≤ 10 ^ 23)
    (valueS : (s.charged false).toNat * t.mark.toNat ≤ 10 ^ 23)
    (buyer : (priceDiff t qty price).toNat + feeOf t (s.charged true) < 2 ^ 64)
    (seller : (-priceDiff t qty price).toNat + feeOf t (s.charged false) < 2 ^ 64)
    (small : gap t qty price < 2 ^ 64)
    (market : fees.toNat + feeOf t (s.charged true) + feeOf t (s.charged false) < 2 ^ 64) :
    ∃ z, (pay t s qty price contracts fees premium).eval = .ok z ∧
      z.buyerGets.toNat = (-priceDiff t qty price).toNat ∧ z.sellerGets.toNat = (priceDiff t qty price).toNat := by
  obtain ⟨diff, h1⟩ := ceil_works (a := qty) (b := excess price t.mark + excess t.mark price) (d := POS_SCALE)
    (by decide) (by rw [gap_eq]; exact small)
  have e1 := (mulDivCeil_exact h1).2.2.1
  rw [gap_eq] at e1
  have eD : diff.toNat = gap t qty price := by rw [e1, gap, Proofs.Settle.ceilDiv_eq]
  obtain ⟨bf, h2, -⟩ := fee_works valueB feeBps
  obtain ⟨sf, h3, -⟩ := fee_works valueS feeBps
  have eB : bf.toNat = feeOf t (s.charged true) := shareOfValue_ok h2
  have eS : sf.toNat = feeOf t (s.charged false) := shareOfValue_ok h3
  have two := add_works (a := bf) (b := sf) (by omega)
  have twoN := add_toNat (a := bf) (b := sf) (by omega)
  have all := add_works (a := fees) (b := bf + sf) (by omega)
  have z : (0 : UInt64).toNat = 0 := rfl
  simp only [pay, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  by_cases up : t.mark ≤ price
  · simp only [up, ite_true, UInt64.sub_self]
    have d : priceDiff t qty price = (gap t qty price : Int) := by rw [priceDiff, ite_eq_left up]
    have a := add_works (a := diff) (b := bf) (by omega)
    have b := add_works (a := 0) (b := sf) (by have := sf.toNat_lt; omega)
    refine ⟨_, ⟨diff, h1, bf, h2, sf, h3, _, a _, _, b _, _, two _, _, all _, rfl⟩, ?_, ?_⟩ <;> dsimp only <;> omega
  · simp only [up, ite_false, UInt64.sub_zero]
    have d : priceDiff t qty price = -(gap t qty price : Int) := by rw [priceDiff, ite_eq_right up]
    have a := add_works (a := 0) (b := bf) (by have := bf.toNat_lt; omega)
    have b := add_works (a := diff) (b := sf) (by omega)
    refine ⟨_, ⟨diff, h1, bf, h2, sf, h3, _, a _, _, b _, _, two _, _, all _, rfl⟩, ?_, ?_⟩ <;> dsimp only <;> omega

/-- A payer's cost covers both parts of what `pay` adds up. -/
theorem parts_fit {x : Int} {f : Nat} (h : (x + f).toNat < 2 ^ 64) (hf : f < 2 ^ 64) : x.toNat + f < 2 ^ 64 := by
  omega

/-! ## The whole fill -/

/-- The parts of an order: what the two hold on the sides where they take off, in contracts. -/
def splitOf (o : Order) (m : Book) (a b : Position) : Split :=
  split o.qty (.ofNat (heldOf m.short a.short)) (.ofNat (heldOf m.long b.long))

/-- What the market and the order must allow (`Fits` of the promise). -/
structure Allowed (t : Terms) (o : Order) (m : Book) (a b : Position) : Prop where
  some : 0 < o.qty
  high : o.price.toNat ≤ 10 ^ 12
  /-- One side of a position at most. -/
  oneA : a.long = 0 ∨ a.short = 0
  oneB : b.long = 0 ∨ b.short = 0
  /-- A side holds at least what these two hold. -/
  longs : a.long.toNat + b.long.toNat ≤ m.long.units.toNat
  shorts : a.short.toNat + b.short.toNat ≤ m.short.units.toNat
  /-- Who opens finds contracts on both sides, or nobody, and enough of them for the units (`ShareKept`). -/
  kept : (splitOf o m a b).opens = 0 ∨ ∀ s ∈ [m.long, m.short],
    (s.contracts = 0 → s.units = 0) ∧ ShareKept s.contracts.toNat s.units.toNat
  near : (splitOf o m a b).closes = o.qty ∨
    ((pick o.price o.price t.mark).toNat - t.mark.toNat) + (t.mark.toNat - (pick o.price o.price t.mark).toNat) ≤
      t.mark.toNat * (t.imBps - t.mmBps).toNat / BPS_DEN.toNat
  active : (splitOf o m a b).opens = 0 ∨ t.active = true
  room : (splitOf o m a b).opens = 0 ∨ ∀ oi ∈ [m.long.contracts.toNat, m.short.contracts.toNat],
    let n := oi + (splitOf o m a b).opens.toNat - (splitOf o m a b).closes.toNat
    n ≤ t.maxContracts.toNat ∧ n ≤ MAX_OI.toNat ∧ ceilDiv (n * t.mark.toNat) POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat

/-- What `Sane` says of the market beyond `InLimits`, and that all money fits into one vault. -/
structure Sums (t : Terms) (o : Order) (m : Book) (a b : Position) : Prop where
  feeBps : t.feeBps.toNat ≤ 10000
  owed : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat
  /-- The market counts at least the positions of these two. -/
  legs : (if a.long + a.short = 0 then 0 else 1) + (if b.long + b.short = 0 then 0 else 1) ≤ m.openLegs.toNat ∧
    m.openLegs.toNat ≤ 2 ^ 62
  /-- The reward account can take both fees. -/
  fees : m.fees.toNat + feeOf t ((splitOf o m a b).charged true) +
    feeOf t ((splitOf o m a b).charged false) < 2 ^ 64

/-- What a fill did to one trader. `k` is the counter of the side on which he stood, `mm` and `im` are what the margins
    of the new position are at most. -/
structure After (k : UInt64) (p : Pool) (x y : Position) (n : Tally) (mm im : Nat) (cost : Int) (needs : Bool) :
    Prop where
  mm : y.mm.toNat ≤ mm ∧ y.mm.toNat ≤ 2 ^ 57
  im : y.im.toNat ≤ im ∧ y.im.toNat ≤ 2 ^ 57
  lock : y.lock.toNat ≤ x.lock.toNat ∧ y.lock.toNat ≤ y.mm.toNat
  debt : n.debt.toNat = lossOf k p (asTrader x) - x.lock.toNat
  kept : x.lock.toNat + n.debt.toNat ≤ n.freed.toNat + y.lock.toNat + lossOf k p (asTrader x)
  money : (n.pays.toNat : Int) - n.gets.toNat = cost
  needs : n.needsInitial = needs

/-- What the buyer and the seller of this order pay: the price difference and the fee. -/
def costA (t : Terms) (o : Order) (m : Book) (a b : Position) : Int :=
  priceDiff t o.qty (pick o.price o.price t.mark) + feeOf t ((splitOf o m a b).charged true)
def costB (t : Terms) (o : Order) (m : Book) (a b : Position) : Int :=
  -priceDiff t o.qty (pick o.price o.price t.mark) + feeOf t ((splitOf o m a b).charged false)

/-- The contracts that the buyer and the seller hold afterwards, on either side; in a cut market about so many. -/
def sizeA (o : Order) (m : Book) (a : Position) : Nat := (position m a + o.qty.toNat).natAbs
def sizeB (o : Order) (m : Book) (b : Position) : Nat := (position m b - o.qty.toNat).natAbs

/-- What is on a side after the fill, if the market has room for what is opened. -/
theorem room_after {t : Terms} {oi opens closes : UInt64} (small : oi.toNat ≤ 10 ^ 13)
    (value : oi.toNat * t.mark.toNat ≤ 10 ^ 23) (cl : closes.toNat ≤ oi.toNat)
    (room : opens = 0 ∨ let n := oi.toNat + opens.toNat - closes.toNat
      n ≤ t.maxContracts.toNat ∧ n ≤ MAX_OI.toNat ∧
        ceilDiv (n * t.mark.toNat) POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat) :
    let n := oi.toNat + opens.toNat - closes.toNat
    n ≤ 10 ^ 13 ∧ n * t.mark.toNat ≤ 10 ^ 23 ∧
      (opens ≠ 0 → n ≤ t.maxContracts.toNat ∧ ceilDiv (n * t.mark.toNat) 1000000 ≤ 10 ^ 17) := by
  dsimp only at room ⊢
  rcases room with none_ | ⟨r1, r2, r3⟩
  · have : opens.toNat = 0 := by rw [none_]; rfl
    have le : oi.toNat + opens.toNat - closes.toNat ≤ oi.toNat := by omega
    exact ⟨Nat.le_trans le small, Nat.le_trans (Nat.mul_le_mul_right _ le) value, fun h => absurd none_ h⟩
  · have e6 : POS_SCALE.toNat = 1000000 := rfl
    have eOI : MAX_OI.toNat = 10 ^ 13 := rfl
    have eN : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := rfl
    rw [eOI] at r2
    rw [e6, eN] at r3
    refine ⟨r2, ?_, fun _ => ⟨r1, r3⟩⟩
    generalize (oi.toNat + opens.toNat - closes.toNat) * t.mark.toNat = w at r3 ⊢
    simp only [Proofs.Settle.ceilDiv_eq] at r3
    omega

/-- The check of the program's limits on the open contracts passes. -/
theorem limits_pass {t : Terms} {opens long' short' value : UInt64} {nl ns : Nat} (hl : long'.toNat = nl)
    (hs : short'.toNat = ns)
    (rl : opens ≠ 0 → nl ≤ t.maxContracts.toNat ∧ ceilDiv (nl * t.mark.toNat) 1000000 ≤ 10 ^ 17)
    (rs : opens ≠ 0 → ns ≤ t.maxContracts.toNat ∧ ceilDiv (ns * t.mark.toNat) 1000000 ≤ 10 ^ 17)
    (bl : nl ≤ 10 ^ 13) (bs : ns ≤ 10 ^ 13)
    (hv : (mulDivCeil (Impl.Settle.greatest long' short') t.mark POS_SCALE).eval = .ok value) :
    (decide (opens = 0) || (decide (Impl.Settle.greatest long' short' ≤ t.maxContracts) &&
      decide (Impl.Settle.greatest long' short' ≤ MAX_OI) && decide (value ≤ MAX_MKT_NOTIONAL))) = true := by
  by_cases none_ : opens = 0
  · rw [decide_eq_true none_, Bool.true_or]
  obtain ⟨r1, r2⟩ := rl none_
  obtain ⟨q1, q2⟩ := rs none_
  rw [Proofs.Settle.ceilDiv_eq] at r2 q2
  have gC := greatest_toNat long' short'
  rw [hl, hs] at gC
  have eOI : MAX_OI.toNat = 10 ^ 13 := rfl
  have eN : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := rfl
  have ev := (mulDivCeil_exact hv).2.2.1
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  rw [gC, e6] at ev
  have most : value.toNat ≤ 10 ^ 17 := by
    rcases Nat.le_total nl ns with h | h
    · rw [Nat.max_eq_right h] at ev
      exact ev ▸ q2
    · rw [Nat.max_eq_left h] at ev
      exact ev ▸ r2
  have c1 : Impl.Settle.greatest long' short' ≤ t.maxContracts := by
    rw [UInt64.le_iff_toNat_le, gC]; exact Nat.max_le.mpr ⟨r1, q1⟩
  have c2 : Impl.Settle.greatest long' short' ≤ MAX_OI := by
    rw [UInt64.le_iff_toNat_le, gC, eOI]; exact Nat.max_le.mpr ⟨bl, bs⟩
  have c3 : value ≤ MAX_MKT_NOTIONAL := by rw [UInt64.le_iff_toNat_le, eN]; exact most
  rw [decide_eq_true c1, decide_eq_true c2, decide_eq_true c3]
  exact Bool.or_true _

/-- A new position stands on one side, which holds it and is within the program's limits. -/
theorem new_side {t : Terms} {long' short' : Side} {openLegs fees premium since owed long short : UInt64} {pool : Pool}
    (one : long = 0 ∨ short = 0) (inL : long.toNat ≤ long'.units.toNat) (inS : short.toNat ≤ short'.units.toNat)
    (nL : long'.contracts.toNat ≤ 10 ^ 13) (vL : long'.contracts.toNat * t.mark.toNat ≤ 10 ^ 23)
    (nS : short'.contracts.toNat ≤ 10 ^ 13) (vS : short'.contracts.toNat * t.mark.toNat ≤ 10 ^ 23) :
    let sd := sideOf ⟨long', short', pool, openLegs, fees, premium, since, owed⟩ long short
    sd.contracts.toNat ≤ 10 ^ 13 ∧ sd.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 ∧
      (long + short).toNat ≤ sd.units.toNat := by
  dsimp only
  by_cases l : long = 0
  · simp only [sideOf, pick_eq, l, ite_true, UInt64.zero_add]
    exact ⟨nS, vS, inS⟩
  · have r : short = 0 := one.resolve_left l
    simp only [sideOf, pick_eq, ite_eq_right l, r, UInt64.add_zero]
    exact ⟨nL, vL, inL⟩

/-- The market's count of positions: these two are taken off and counted again. -/
theorem count_works {openLegs a b c d : UInt64} (legs : (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) ≤
      openLegs.toNat) (most : openLegs.toNat ≤ 2 ^ 62) :
    ∃ fewer all, (checkedSub openLegs ((if a = 0 then 0 else 1) + if b = 0 then 0 else 1)).eval = .ok fewer ∧
      (checkedAdd fewer ((if c = 0 then 0 else 1) + if d = 0 then 0 else 1)).eval = .ok all := by
  have count (u : UInt64) : (if u = 0 then (0 : UInt64) else 1).toNat = if u = 0 then 0 else 1 := by
    split <;> rfl
  have le1 (u : UInt64) : (if u = 0 then (0 : UInt64) else 1).toNat ≤ 1 := by split <;> decide
  have two (u v : UInt64) : ((if u = 0 then (0 : UInt64) else 1) + if v = 0 then 0 else 1).toNat =
      (if u = 0 then (0 : UInt64) else 1).toNat + (if v = 0 then (0 : UInt64) else 1).toNat := by
    have := le1 u
    have := le1 v
    exact add_toNat (by omega)
  have fits : ((if a = 0 then (0 : UInt64) else 1) + if b = 0 then 0 else 1).toNat ≤ openLegs.toNat := by
    rw [two, count, count]; exact legs
  have h := sub_works (a := openLegs) fits
  refine ⟨_, _, h _, add_works ?_ _⟩
  rw [sub_toNat fits, two c d]
  have := le1 c
  have := le1 d
  omega

/-- The market after a fill, from its parts. -/
def booked (t : Terms) (s : Split) (slot : UInt64) (m : Book) (long short : Side) (pool : Pool) (openLegs : UInt64)
    (z : Money) : Book :=
  let change : UInt64 := if s.over + s.opens != 0 && t.feeBps != 0 then 1 else 0
  ⟨long, short, pool, openLegs, z.fees, pick change z.premium m.premium, pick change slot m.premiumSlot,
    pick change (pick (m.long.units ||| m.short.units)
      (Impl.Funding.owedAt t.premSpeed m.premium m.premiumSlot m.fundingOwed t.lastSlot slot) PREM_ZERO)
      m.fundingOwed⟩

/-- A fill succeeds if each of its steps does. -/
theorem fill_of_parts {t : Terms} {o : Order} {slot : UInt64} {m : Book} {a b : Position}
    {heldShort heldLong maxGap : UInt64}
    {pool : Pool} {x y : Impl.Settle.Trader} {debtA debtB : UInt64} {long short : Side}
    {sold bought covered shorted value fewer openLegs : UInt64} {z : Money} {a' b' : Position}
    {freedA freedB : UInt64} (s : Split) (hs : split o.qty heldShort heldLong = s) (price : UInt64)
    (hp : pick o.price o.price t.mark = price)
    (h1 : (Impl.TradeFill.worth m.short a.short).eval = .ok heldShort)
    (h2 : (Impl.TradeFill.worth m.long b.long).eval = .ok heldLong)
    (c1 : decide (0 < o.qty) = true)
    (hg : (bpsFloor t.mark (t.imBps - t.mmBps)).eval = .ok maxGap)
    (c2 : (decide (s.closes = o.qty) || !decide (maxGap < excess price t.mark + excess t.mark price)) = true)
    (c3 : (decide (s.opens = 0) || t.active) = true)
    (hb : (bookBoth t.toTerms (pick a.long m.long.k m.short.k) (pick b.long m.long.k m.short.k) m.pool
      ⟨a.lock, a.long + a.short, a.entryK, a.unpaid, 0, 0⟩ ⟨b.lock, b.long + b.short, b.entryK, b.unpaid, 0, 0⟩).eval =
      .ok (pool, x, y, debtA, debtB))
    (hl : (move m.long b.long heldLong (s.takenOff false) (s.charged true)).eval = .ok (long, sold, bought))
    (hr : (move m.short a.short heldShort (s.takenOff true) (s.charged false)).eval = .ok (short, covered, shorted))
    (hv : (mulDivCeil (Impl.Settle.greatest long.contracts short.contracts) t.mark POS_SCALE).eval = .ok value)
    (c4 : (decide (s.opens = 0) || (decide (Impl.Settle.greatest long.contracts short.contracts ≤ t.maxContracts) &&
      decide (Impl.Settle.greatest long.contracts short.contracts ≤ MAX_OI) &&
      decide (value ≤ MAX_MKT_NOTIONAL))) = true)
    (hm : (pay t s o.qty price (Impl.Settle.greatest long.contracts short.contracts) m.fees
        (Proofs.TradeFill.start t slot m s.opens (Impl.Settle.greatest long.contracts short.contracts))).eval = .ok z)
    (hf : (checkedSub m.openLegs ((if a.long + a.short = 0 then 0 else 1) +
      if b.long + b.short = 0 then 0 else 1)).eval = .ok fewer)
    (ho : (checkedAdd fewer ((if a.long + bought + (a.short - covered) = 0 then 0 else 1) +
      if b.long - sold + (b.short + shorted) = 0 then 0 else 1)).eval = .ok openLegs)
    (pa : (place t (booked t s slot m long short pool openLegs z) a.lock x.cash x.unpaid (a.long + bought)
      (a.short - covered)).eval = .ok (a', freedA))
    (pb : (place t (booked t s slot m long short pool openLegs z) b.lock y.cash y.unpaid (b.long - sold)
      (b.short + shorted)).eval = .ok (b', freedB)) :
    (fill t o slot m a b).eval = .ok (booked t s slot m long short pool openLegs z,
      (a', ⟨debtA, freedA, z.buyerGets, z.buyerPays, s.charged true != 0 ||
        (decide (maxGap < excess price t.mark + excess t.mark price) && decide (z.buyerGets < z.buyerPays))⟩),
      (b', ⟨debtB, freedB, z.sellerGets, z.sellerPays, s.charged false != 0 ||
        (decide (maxGap < excess price t.mark + excess t.mark price) && decide (z.sellerGets < z.sellerPays))⟩)) := by
  subst hs hp
  simp only [fill, near_eq, dear_eq, Scalar.eval_ok_bind, Scalar.eval_ok_require]
  exact ⟨_, h1, _, h2, (), c1, _, hg, (), c2, (), c3, _, hb, _, hl, _, hr, _, hv, (), c4, _, hm, _, hf, _, ho,
    _, pa, _, pb, rfl⟩

/-- Both sides of the market can move for this order, and what they look like afterwards. -/
structure SidesRun (t : Terms) (o : Order) (m : Book) (a b : Position) (s : Split) (heldShort heldLong : UInt64)
    (long short : Side) (sold bought covered shorted worst : UInt64) : Prop where
  parts : split o.qty heldShort heldLong = s
  whole : s.closes.toNat + s.over.toNat + s.opens.toNat = o.qty.toNat
  worthS : (Impl.TradeFill.worth m.short a.short).eval = .ok heldShort
  worthL : (Impl.TradeFill.worth m.long b.long).eval = .ok heldLong
  longs : (move m.long b.long heldLong (s.takenOff false) (s.charged true)).eval = .ok (long, sold, bought)
  shorts : (move m.short a.short heldShort (s.takenOff true) (s.charged false)).eval = .ok (short, covered, shorted)
  value : (mulDivCeil (Impl.Settle.greatest long.contracts short.contracts) t.mark POS_SCALE).eval = .ok worst
  limit : (decide (s.opens = 0) || (decide (Impl.Settle.greatest long.contracts short.contracts ≤ t.maxContracts) &&
      decide (Impl.Settle.greatest long.contracts short.contracts ≤ MAX_OI) &&
      decide (worst ≤ MAX_MKT_NOTIONAL))) = true
  small : (long.contracts.toNat ≤ 10 ^ 13 ∧ long.contracts.toNat * t.mark.toNat ≤ 10 ^ 23) ∧
    short.contracts.toNat ≤ 10 ^ 13 ∧ short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23
  charged : (s.charged true).toNat ≤ long.contracts.toNat ∧ (s.charged false).toNat ≤ short.contracts.toNat
  oneA : a.long + bought = 0 ∨ a.short - covered = 0
  oneB : b.long - sold = 0 ∨ b.short + shorted = 0
  unitsA : (a.long + bought).toNat ≤ long.units.toNat ∧ (a.short - covered).toNat ≤ short.units.toNat
  unitsB : (b.long - sold).toNat ≤ long.units.toNat ∧ (b.short + shorted).toNat ≤ short.units.toNat

theorem sides_run {t : Terms} {o : Order} {m : Book} {a b : Position} (limits : InLimits t m)
    (ok : Allowed t o m a b) : ∃ heldShort heldLong long short sold bought covered shorted value,
      SidesRun t o m a b (splitOf o m a b) heldShort heldLong long short sold bought covered shorted value := by
  obtain ⟨-, -, -, -, ⟨l1, l2, l3, l4⟩, ⟨s1, s2, s3, s4⟩⟩ := limits
  -- `omega` splits on every "or" that it sees, so those stay inside `ok` until they are used
  have some := ok.some
  have longs := ok.longs
  have shorts := ok.shorts
  have z : (0 : UInt64).toNat = 0 := rfl
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  have eOI : MAX_OI.toNat = 10 ^ 13 := rfl
  have eN : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := rfl
  -- what both hold, in contracts
  obtain ⟨heldShort, h1⟩ := worth_works (s := m.short) (units := a.short) (by omega)
  obtain ⟨heldLong, h2⟩ := worth_works (s := m.long) (units := b.long) (by omega)
  have eS := worth_ok h1
  have eL := worth_ok h2
  have fewS := move_few s1 (by omega) eS
  have fewL := move_few l1 (by omega) eL
  have parts_ : splitOf o m a b = split o.qty heldShort heldLong := by
    unfold splitOf heldOf
    rw [← eS, ← eL, UInt64.ofNat_toNat, UInt64.ofNat_toNat]
  -- the parts of the order
  have whole := (split_ok o.qty heldShort heldLong).2.2
  have closes := (split_ok o.qty heldShort heldLong).1
  have tk := takenOff_ok o.qty heldShort heldLong
  have tB := tk true
  have tS := tk false
  dsimp only at tB tS closes
  simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] at tB tS
  have kept_ := ok.kept
  have room_ := ok.room
  rw [parts_] at kept_ room_ ⊢
  generalize parts : split o.qty heldShort heldLong = s at *
  obtain ⟨qB, leB, allB, idB⟩ := tB
  obtain ⟨qS, leS, allS, idS⟩ := tS
  have leB' := leB
  have leS' := leS
  rw [UInt64.le_iff_toNat_le] at leB leS
  -- contracts on the two sides afterwards
  have after : m.long.contracts.toNat - (s.takenOff false).toNat + (s.charged true).toNat =
        m.long.contracts.toNat + s.opens.toNat - s.closes.toNat ∧
      m.short.contracts.toNat - (s.takenOff true).toNat + (s.charged false).toNat =
        m.short.contracts.toNat + s.opens.toNat - s.closes.toNat := by
    omega
  have clL : s.closes.toNat ≤ m.long.contracts.toNat := by omega
  have clS : s.closes.toNat ≤ m.short.contracts.toNat := by omega
  obtain ⟨nL, vL, rL⟩ := room_after (t := t) (opens := s.opens) (closes := s.closes) l3 l4 clL
    (room_.imp_right fun r => r _ List.mem_cons_self)
  obtain ⟨nS, vS, rS⟩ := room_after (t := t) (opens := s.opens) (closes := s.closes) s3 s4 clS
    (room_.imp_right fun r => r _ (List.mem_cons_of_mem _ List.mem_cons_self))
  -- the sides
  obtain ⟨long', sold, bought, h4⟩ := move_runs (adds := s.charged true) l1 l2 (by omega) eL leS'
    (by rw [after.1]; exact nL) (kept_.imp (fun e => by have := congrArg UInt64.toNat e; omega)
      fun r => r _ List.mem_cons_self)
  obtain ⟨short', covered, shorted, h5⟩ := move_runs (adds := s.charged false) s1 s2 (by omega) eS leB'
    (by rw [after.2]; exact nS) (kept_.imp (fun e => by have := congrArg UInt64.toNat e; omega)
      fun r => r _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have mL := TradeSides.move_ok (UInt64.le_iff_toNat_le.mpr l1) (UInt64.le_iff_toNat_le.mpr (by omega)) eL leS' h4
  have mS := TradeSides.move_ok (UInt64.le_iff_toNat_le.mpr s1) (UInt64.le_iff_toNat_le.mpr (by omega)) eS leB' h5
  have nL' : long'.contracts.toNat = m.long.contracts.toNat + s.opens.toNat - s.closes.toNat := by
    have := mL.contracts
    omega
  have nS' : short'.contracts.toNat = m.short.contracts.toNat + s.opens.toNat - s.closes.toNat := by
    have := mS.contracts
    omega
  have gC := greatest_toNat long'.contracts short'.contracts
  obtain ⟨value, h6⟩ := ceil_works (a := Impl.Settle.greatest long'.contracts short'.contracts) (b := t.mark)
    (d := POS_SCALE) (by decide) (by
      have : max long'.contracts.toNat short'.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
        rcases Nat.le_total long'.contracts.toNat short'.contracts.toNat with h | h
        · rw [Nat.max_eq_right h, nS']; exact vS
        · rw [Nat.max_eq_left h, nL']; exact vL
      rw [gC, e6]
      simp only [Proofs.Settle.ceilDiv_eq]
      omega)
  have limit := limits_pass (t := t) (opens := s.opens) nL' nS' rL rS nL nS h6
  -- the new positions
  have top : MAX_RAW.toNat = 10 ^ 16 := rfl
  have uL := mL.units
  have uS := mS.units
  have smallL := UInt64.le_iff_toNat_le.mp mL.small
  have smallS := UInt64.le_iff_toNat_le.mp mS.small
  have oL := mL.enough
  have oS := mS.enough
  have rA := sub_toNat (a := a.short) (b := covered) oS
  have rB := sub_toNat (a := b.long) (b := sold) oL
  have aL := add_toNat (a := a.long) (b := bought) (by omega)
  have bS := add_toNat (a := b.short) (b := shorted) (by omega)
  have oneA : a.long + bought = 0 ∨ a.short - covered = 0 := by
    by_cases c : s.charged true = 0
    · rw [c] at h4
      rw [TradeEffects.adds_nothing h4, UInt64.add_zero]
      refine ok.oneA.imp_right fun h => UInt64.toNat_inj.mp ?_
      rw [rA, h, z]
      omega
    · right
      rw [mS.all (by rw [← eS, allB c])]
      exact UInt64.sub_self _
  have oneB : b.long - sold = 0 ∨ b.short + shorted = 0 := by
    by_cases c : s.charged false = 0
    · rw [c] at h5
      rw [TradeEffects.adds_nothing h5, UInt64.add_zero]
      refine ok.oneB.imp_left fun h => UInt64.toNat_inj.mp ?_
      rw [rB, h, z]
      omega
    · left
      rw [mL.all (by rw [← eL, allS c])]
      exact UInt64.sub_self _
  exact ⟨heldShort, heldLong, long', short', sold, bought, covered, shorted, value, parts, whole, h1, h2, h4, h5, h6,
    limit, ⟨⟨nL' ▸ nL, nL' ▸ vL⟩, nS' ▸ nS, nS' ▸ vS⟩, ⟨by omega, by omega⟩, oneA, oneB, ⟨by omega, by omega⟩,
    by omega, by omega⟩

/-- The fill runs, whatever the margins of the new positions are. -/
theorem fill_runs {t : Terms} {o : Order} {slot : UInt64} {m : Book} {a b : Position} (limits : InLimits t m)
    (ok : Allowed t o m a b) (sums : Sums t o m a b) (lossA lossB : Nat)
    (hA : lossA = lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a))
    (hB : lossB = lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b))
    (money : m.pool.insurance.toNat + m.pool.cash.toNat + a.lock.toNat + (lossA - a.lock.toNat) + b.lock.toNat +
      (lossB - b.lock.toNat) < 2 ^ 64)
    (buyer : (costA t o m a b).toNat < 2 ^ 64) (seller : (costB t o m a b).toNat < 2 ^ 64)
    (small : gap t o.qty (pick o.price o.price t.mark) < 2 ^ 64) :
    ∃ (m' : Book) (a' : Position) (ta : Tally) (b' : Position) (tb : Tally),
      (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb)) ∧
      After (pick a.long m.long.k m.short.k) m.pool a a' ta
        a'.mm.toNat a'.im.toNat (costA t o m a b)
        ((splitOf o m a b).charged true != 0 ||
          (decide (Far t (pick o.price o.price t.mark)) && decide (0 < costA t o m a b))) ∧
      After (pick b.long m.long.k m.short.k) m.pool b b' tb
        b'.mm.toNat b'.im.toNat (costB t o m a b)
        ((splitOf o m a b).charged false != 0 ||
          (decide (Far t (pick o.price o.price t.mark)) && decide (0 < costB t o m a b))) ∧
      -- what one gets for the price
      ta.gets.toNat = (-priceDiff t o.qty (pick o.price o.price t.mark)).toNat ∧
      tb.gets.toNat = (priceDiff t o.qty (pick o.price o.price t.mark)).toNat ∧
      -- no money appears from nowhere
      ta.freed.toNat + a'.lock.toNat + tb.freed.toNat + b'.lock.toNat ≤ m.pool.insurance.toNat +
        m.pool.cash.toNat + a.lock.toNat + ta.debt.toNat + b.lock.toNat + tb.debt.toNat := by
  obtain ⟨heldShort, heldLong, long', short', sold, bought, covered, shorted, value, r⟩ := sides_run limits ok
  obtain ⟨bps, order, minimum, mark, -, -⟩ := limits
  have some := ok.some
  have fees := sums.fees
  have near := ok.near
  have active := ok.active
  unfold costA costB at *
  generalize splitOf o m a b = s at *
  -- booking
  have money' := money
  rw [hA, hB] at money'
  obtain ⟨pool, x, y, debtA, debtB, h3, dA, dB, kept, lA, lB⟩ := bookBoth_works (t := t)
    (kA := pick a.long m.long.k m.short.k) (kB := pick b.long m.long.k m.short.k) (p := m.pool) (a := asTrader a)
    (b := asTrader b) bps.2.2 sums.owed money'
  dsimp only [asTrader] at kept dA dB lA lB
  -- the money
  obtain ⟨money'', h7, gB, gS⟩ := pay_all_works (t := t) (s := s) (qty := o.qty) (price := pick o.price o.price t.mark)
    (contracts := Impl.Settle.greatest long'.contracts short'.contracts) (fees := m.fees)
    (premium := Proofs.TradeFill.start t slot m s.opens (Impl.Settle.greatest long'.contracts short'.contracts))
    sums.feeBps
    (Nat.le_trans (Nat.mul_le_mul_right _ r.charged.1) r.small.1.2)
    (Nat.le_trans (Nat.mul_le_mul_right _ r.charged.2) r.small.2.2)
    (parts_fit buyer (by omega)) (parts_fit seller (by omega)) small fees
  have paid := pay_ok r.whole h7
  -- the count of positions
  obtain ⟨fewer, openCount, h8, h9⟩ := count_works (a := a.long + a.short) (b := b.long + b.short)
    (c := a.long + bought + (a.short - covered)) (d := b.long - sold + (b.short + shorted)) sums.legs.1 sums.legs.2
  -- the two new positions
  have sdA := new_side (t := t) (long' := long') (short' := short') (openLegs := openCount) (fees := money''.fees)
    (premium := (booked t s slot m long' short' pool openCount money'').premium)
    (since := (booked t s slot m long' short' pool openCount money'').premiumSlot)
    (owed := (booked t s slot m long' short' pool openCount money'').fundingOwed) (pool :=
        pool) r.oneA r.unitsA.1 r.unitsA.2 r.small.1.1 r.small.1.2 r.small.2.1
    r.small.2.2
  have sdB := new_side (t := t) (long' := long') (short' := short') (openLegs := openCount) (fees := money''.fees)
    (premium := (booked t s slot m long' short' pool openCount money'').premium)
    (since := (booked t s slot m long' short' pool openCount money'').premiumSlot)
    (owed := (booked t s slot m long' short' pool openCount money'').fundingOwed) (pool :=
        pool) r.oneB r.unitsB.1 r.unitsB.2 r.small.1.1 r.small.1.2 r.small.2.1
    r.small.2.2
  obtain ⟨a', freedA, h10, pA, mA, iA⟩ := place_works (t := t)
    (m := booked t s slot m long' short' pool openCount money'')
    (lock := a.lock) (money := x.cash) (unpaid := x.unpaid) (long := a.long + bought)
    (short := a.short - covered) ⟨bps.1, bps.2.1⟩ minimum sdA
  obtain ⟨b', freedB, h11, pB, mB, iB⟩ := place_works (t := t)
    (m := booked t s slot m long' short' pool openCount money'')
    (lock := b.lock) (money := y.cash) (unpaid := y.unpaid) (long := b.long - sold)
    (short := b.short + shorted) ⟨bps.1, bps.2.1⟩ minimum sdB
  have lockA := pA.lock
  have lockB := pB.lock
  have qa5 := pA.freed
  have qb5 := pB.freed
  obtain ⟨maxGap, h12, eG⟩ : ∃ g, (bpsFloor t.mark (t.imBps - t.mmBps)).eval = .ok g ∧
      g.toNat = t.mark.toNat * (t.imBps - t.mmBps).toNat / BPS_DEN.toNat := by
    have le := UInt64.le_iff_toNat_le.mp order
    have d := sub_toNat le
    obtain ⟨g, h⟩ := floor_works (a := t.mark) (b := t.imBps - t.mmBps) (d := LeanSVM.Verify.BPS_SCALE)
      (by decide) (by
        have := Nat.mul_le_mul mark (show (t.imBps - t.mmBps).toNat ≤ 10000 by omega)
        rw [scale, show BPS_DEN.toNat = 10000 from rfl]
        omega)
    exact ⟨g, h, (bpsFloor_exact h).2.1⟩
  have far : decide (maxGap < excess (pick o.price o.price t.mark) t.mark +
      excess t.mark (pick o.price o.price t.mark)) = decide (Far t (pick o.price o.price t.mark)) := by
    refine decide_eq_decide.mpr ?_
    rw [UInt64.lt_iff_toNat_lt, gap_eq, eG]
    rfl
  have pays (gets pays : UInt64) (c : Int) (e : (pays.toNat : Int) - gets.toNat = c) :
      decide (gets < pays) = decide (0 < c) :=
    decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt]; omega)
  have needA := pays _ _ _ paid.buyer
  have needB := pays _ _ _ paid.seller
  have c2 : (decide (s.closes = o.qty) || !decide (maxGap < excess (pick o.price o.price t.mark) t.mark +
      excess t.mark (pick o.price o.price t.mark))) = true := by
    rcases near with h | h
    · rw [decide_eq_true h, Bool.true_or]
    · rw [far, decide_eq_false (show ¬ Far t (pick o.price o.price t.mark) from Nat.not_lt.mpr h), Bool.not_false,
        Bool.or_true]
  have c3 : (decide (s.opens = 0) || t.active) = true := by
    rcases active with h | h
    · rw [decide_eq_true h, Bool.true_or]
    · rw [h, Bool.or_true]
  have ran := fill_of_parts s r.parts _ rfl r.worthS r.worthL (decide_eq_true some) h12 c2 c3 h3 r.longs r.shorts
    r.value r.limit h7 h8 h9 h10 h11
  rw [far, needA, needB] at ran
  refine ⟨_, a', _, b', _, ran, ?_, ?_, gB, gS, ?_⟩
  · refine ⟨⟨Nat.le_refl _, mA⟩, ⟨Nat.le_refl _, iA⟩, ⟨by omega, by omega⟩, dA, ?_, paid.buyer, rfl⟩
    dsimp only [asTrader]
    omega
  · refine ⟨⟨Nat.le_refl _, mB⟩, ⟨Nat.le_refl _, iB⟩, ⟨by omega, by omega⟩, dB, ?_, paid.seller, rfl⟩
    dsimp only [asTrader]
    omega
  · dsimp only
    omega

/-- **The fill works** if the market allows it, all money fits, and whoever pays the price difference can hold it. -/
theorem fill_works {t : Terms} {o : Order} {slot : UInt64} {m : Book} {a b : Position} (limits : InLimits t m)
    (ok : Allowed t o m a b) (sums : Sums t o m a b) (lossA lossB : Nat)
    (hA : lossA = lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a))
    (hB : lossB = lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b))
    (money : m.pool.insurance.toNat + m.pool.cash.toNat + a.lock.toNat + (lossA - a.lock.toNat) + b.lock.toNat +
      (lossB - b.lock.toNat) < 2 ^ 64)
    (buyer : (costA t o m a b).toNat < 2 ^ 64) (seller : (costB t o m a b).toNat < 2 ^ 64)
    (small : gap t o.qty (pick o.price o.price t.mark) < 2 ^ 64) :
    ∃ (m' : Book) (a' : Position) (ta : Tally) (b' : Position) (tb : Tally),
      (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb)) ∧
      After (pick a.long m.long.k m.short.k) m.pool a a' ta
        (askedMargin t m (sizeA o m a) t.mmBps) (askedMargin t m (sizeA o m a) t.imBps) (costA t o m a b)
        ((splitOf o m a b).charged true != 0 ||
          (decide (Far t (pick o.price o.price t.mark)) && decide (0 < costA t o m a b))) ∧
      After (pick b.long m.long.k m.short.k) m.pool b b' tb
        (askedMargin t m (sizeB o m b) t.mmBps) (askedMargin t m (sizeB o m b) t.imBps) (costB t o m a b)
        ((splitOf o m a b).charged false != 0 ||
          (decide (Far t (pick o.price o.price t.mark)) && decide (0 < costB t o m a b))) ∧
      -- what one gets for the price
      ta.gets.toNat = (-priceDiff t o.qty (pick o.price o.price t.mark)).toNat ∧
      tb.gets.toNat = (priceDiff t o.qty (pick o.price o.price t.mark)).toNat ∧
      -- no money appears from nowhere
      ta.freed.toNat + a'.lock.toNat + tb.freed.toNat + b'.lock.toNat ≤ m.pool.insurance.toNat +
        m.pool.cash.toNat + a.lock.toNat + ta.debt.toNat + b.lock.toNat + tb.debt.toNat := by
  obtain ⟨m', a', ta, b', tb, ran, A, B, rest⟩ := fill_runs limits ok sums lossA lossB hA hB money buyer seller small
  have sound : Sound m a b := ⟨⟨UInt64.le_iff_toNat_le.mpr limits.long.1, UInt64.le_iff_toNat_le.mpr limits.short.1⟩,
    ⟨ok.oneA, ok.oneB⟩, ok.longs, ok.shorts⟩
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := fill_margins ran sound
  exact ⟨m', a', ta, b', tb, ran, { A with mm := ⟨a1, A.mm.2⟩, im := ⟨a2, A.im.2⟩ },
    { B with mm := ⟨b1, B.mm.2⟩, im := ⟨b2, B.im.2⟩ }, rest⟩

/-! ## The money checks -/

/-- After his loss, `cost` and no gain, the trader has the maintenance margins of all his positions, the traded one
    with `mm` and `im`, and the initial margins too if `initial` (`Affords` of the promise). -/
structure Pays (k : UInt64) (m : Pool) (p : Purse) (x : Position) (mm im : Nat) (cost : Int) (credit : Nat)
    (initial : Prop) : Prop where
  /-- The locks of the other positions are full. -/
  others : p.allMm.toNat + x.lock.toNat = p.locked.toNat + x.mm.toNat
  mm : (lossOf k m (asTrader x) : Int) + cost + mm ≤ p.free.toNat + x.lock.toNat
  im : initial → (lossOf k m (asTrader x) : Int) + cost + im + p.allIm.toNat ≤
    p.free.toNat + p.locked.toNat + x.im.toNat + credit

/-- The gains that the buyer and the seller have booked in this market. The seller is booked second. -/
def buyerGain (m : Book) (a : Position) : Nat := gainOf (pick a.long m.long.k m.short.k) m.pool (asTrader a)
def sellerGain (m : Book) (a b : Position) : Nat := gainOf (pick b.long m.long.k m.short.k)
  { m.pool with owed := UInt64.ofNat (m.pool.owed.toNat - a.unpaid.toNat + buyerGain m a) } (asTrader b)

/-- What a booked gain counts towards the initial margins, told before the fill: the share by the money that the market
    has now, of what it will owe after the booking. -/
def creditBefore (t : Terms) (m : Book) (a b : Position) (gain : Nat) : Nat :=
  if t.active then shareNat (fundsNat t.toTerms m.pool) gain
    (m.pool.owed.toNat - a.unpaid.toNat - b.unpaid.toNat + buyerGain m a + sellerGain m a b)
  else 0

/-- After such a fill the purse can be settled and passes the check. -/
theorem purse_pays {k : UInt64} {m : Pool} {p : Purse} {x y : Position} {n : Tally} {mm im : Nat} {cost : Int}
    {needs young : Bool} {credit : UInt64} {bonus : Nat} (c : Contains p x) (r : After k m x y n mm im cost needs)
    -- what the check is given, is worth: at least `bonus` on top of what stays of this position's money
    (worth : x.lock.toNat + n.debt.toNat + bonus ≤ n.freed.toNat + y.lock.toNat + lossOf k m (asTrader x) +
      credit.toNat ∨ credit = Impl.Settle.most)
    (can : lossOf k m (asTrader x) ≤ p.free.toNat + x.lock.toNat)
    (money : p.free.toNat + p.locked.toNat + n.freed.toNat + y.lock.toNat + n.gets.toNat <
      2 ^ 64 + n.debt.toNat + x.lock.toNat)
    (pays : needs = true ∨ 0 < cost → young = true ∧ Pays k m p x mm im cost bonus (needs = true)) :
    ∃ p1 p2, (p.add x y n).eval = .ok p1 ∧ p1.settled.eval = .ok p2 ∧
      ((topUp p2 y).1.check young credit).eval = .ok () := by
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, c6⟩ := c
  obtain ⟨⟨m1, m2⟩, ⟨i1, i2⟩, ⟨l1, l2⟩, debt, kept, paid, hneeds⟩ := r
  have z : (0 : UInt64).toNat = 0 := rfl
  have b1 := n.debt.toNat_lt
  have b2 := n.freed.toNat_lt
  have b3 := n.gets.toNat_lt
  have b4 := n.pays.toNat_lt
  have w : TradePurse.Within p [⟨x, y, n⟩] := by
    refine ⟨?_, ?_, ?_, fun x hx => List.mem_singleton.mp hx ▸ l1, ?_, ?_⟩ <;>
      simp only [TradePurse.total_cons, TradePurse.total_nil] <;> omega
  obtain ⟨p1, h1⟩ : ∃ p1, (p.add x y n).eval = .ok p1 := by
    have s1 := sub_toNat c1
    have s2 := sub_toNat c2
    have s3 := sub_toNat c3
    simp only [Purse.add, Scalar.eval_ok_bind, Scalar.eval_ok_pure, c6]
    exact ⟨_, _, add_works (by omega) _, _, add_works (by omega) _, _, add_works (by omega) _, _,
      add_works (by omega) _, _, add_works (by omega) _, _, add_works (by omega) _, _, add_works (by omega) _, rfl⟩
  obtain ⟨f, k1, k2, k3, k4, k5, k6, k7, k8⟩ := (TradePurse.add_iff (x := ⟨x, y, n⟩) w).mp h1
  simp only [TradePurse.total_cons, TradePurse.total_nil, Nat.add_zero, List.mem_singleton, exists_eq_left, c6, z,
    Nat.zero_add, Bool.false_eq_true, false_or] at k1 k2 k3 k4 k5 k6 k7 k8
  rw [hneeds] at k8
  have f' := congrArg UInt64.toNat f
  have enough : p1.sum.pays.toNat ≤ p1.free.toNat - p1.sum.debt.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
    by_cases more : 0 < cost
    · have := (pays (.inr more)).2.mm
      omega
    · omega
  obtain ⟨p2, h2, e2, h3⟩ : ∃ p2, p1.settled.eval = .ok p2 ∧ p2 = { p1 with free := p2.free } ∧
      p2.free.toNat + p1.sum.debt.toNat + p1.sum.pays.toNat =
        p1.free.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
    have s1 := sub_toNat (a := p1.free) (b := p1.sum.debt) (by omega)
    have s2 := add_toNat (a := p1.free - p1.sum.debt) (b := p1.sum.freed) (by omega)
    have s3 := add_toNat (a := p1.free - p1.sum.debt + p1.sum.freed) (b := p1.sum.gets) (by omega)
    have s4 := sub_toNat (a := p1.free - p1.sum.debt + p1.sum.freed + p1.sum.gets) (b := p1.sum.pays) (by omega)
    have e : ({ p1 with free := p1.free - p1.sum.debt + p1.sum.freed + p1.sum.gets - p1.sum.pays } : Purse).free.toNat +
        p1.sum.debt.toNat + p1.sum.pays.toNat = p1.free.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
      dsimp only
      omega
    exact ⟨_, TradePurse.settled_iff.mpr ⟨by omega, by omega, enough, rfl, e⟩, rfl, e⟩
  refine ⟨p1, p2, h1, h2, ?_⟩
  have q1 : p2.locked = p1.locked := by rw [e2]
  have q2 : p2.allMm = p1.allMm := by rw [e2]
  have q3 : p2.allIm = p1.allIm := by rw [e2]
  have q4 : p2.sum = p1.sum := by rw [e2]
  have o1 := sub_toNat l2
  have o2 := least_toNat (y.mm - y.lock) p2.free
  have o3 := sub_toNat (a := p2.free) (b := Impl.Settle.least (y.mm - y.lock) p2.free) (by omega)
  have b5 := p1.locked.toNat_lt
  have o4 := add_toNat (a := p1.locked) (b := Impl.Settle.least (y.mm - y.lock) p2.free) (by omega)
  refine TradePurse.check_iff.mpr ⟨by dsimp only [topUp]; rw [q1]; omega, fun more => ?_⟩
  dsimp only [topUp] at more
  rw [q4] at more
  have more : needs = true ∨ 0 < cost := by
    rcases more with a | a
    · exact .inl (k8.mp a)
    · exact .inr (by omega)
  obtain ⟨yes, ⟨a1, a2, a3⟩⟩ := pays more
  refine ⟨yes, ?_, fun needs => ?_⟩
  · dsimp only [topUp]
    rw [q1, q2]
    exact UInt64.toNat_inj.mp (by omega)
  · dsimp only [topUp] at needs
    rw [q4] at needs
    have a3 := a3 (k8.mp needs)
    dsimp only [topUp]
    rw [q1, q3]
    have := p1.allIm.toNat_lt
    have top : Impl.Settle.most.toNat = 2 ^ 64 - 1 := rfl
    rcases worth with w | w
    · omega
    · rw [w, top]
      omega

/-- **Every order that the market allows and both can afford works** (17): the fill and both checks succeed. Whoever
    takes on no contracts and pays nothing needs nothing but the money for their loss; who only reduces and pays inside
    the band needs maintenance margins, not initial ones. -/
theorem single_works {t : Terms} {youngA youngB : Bool} {otherA otherB : UInt64} {o : Order} {slot : UInt64} {m : Book}
    {a b : Position} {p q : Purse} (limits : InLimits t m) (ok : Allowed t o m a b) (sums : Sums t o m a b)
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat)
    -- the sums of both portfolios contain these positions, and all money is in one vault
    (partsA : Contains p a) (partsB : Contains q b)
    (money : m.pool.insurance.toNat + m.pool.cash.toNat + p.free.toNat + p.locked.toNat + q.free.toNat +
      q.locked.toNat < 2 ^ 64)
    -- both can pay their losses (`Ready`)
    (canA : lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a) ≤ p.free.toNat + a.lock.toNat)
    (canB : lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b) ≤ q.free.toNat + b.lock.toNat)
    -- who opens, takes over or pays has young prices and can afford it (`Affords`)
    (payA : (splitOf o m a b).charged true ≠ 0 ∨ 0 < costA t o m a b →
      youngA = true ∧ Pays (pick a.long m.long.k m.short.k) m.pool p a
        (askedMargin t m (sizeA o m a) t.mmBps) (askedMargin t m (sizeA o m a) t.imBps) (costA t o m a b)
        (otherA.toNat + creditBefore t m a b (buyerGain m a))
        ((splitOf o m a b).charged true ≠ 0 ∨
          Far t (pick o.price o.price t.mark) ∧ 0 < costA t o m a b))
    (payB : (splitOf o m a b).charged false ≠ 0 ∨ 0 < costB t o m a b →
      youngB = true ∧ Pays (pick b.long m.long.k m.short.k) m.pool q b
        (askedMargin t m (sizeB o m b) t.mmBps) (askedMargin t m (sizeB o m b) t.imBps) (costB t o m a b)
        (otherB.toNat + creditBefore t m a b (sellerGain m a b))
        ((splitOf o m a b).charged false ≠ 0 ∨
          Far t (pick o.price o.price t.mark) ∧ 0 < costB t o m a b)) :
    ∃ r, (single t youngA youngB otherA otherB o slot m a b p q).eval = .ok r := by
  have lA := partsA.parts.1
  have lB := partsB.parts.1
  -- whoever gets the price difference gets no more than the other one has after his loss
  have payerA : 0 < priceDiff t o.qty (pick o.price o.price t.mark) →
      lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a) + (costA t o m a b).toNat ≤
        p.free.toNat + a.lock.toNat := by
    intro h
    have := (payA (.inr (by unfold costA; omega))).2.mm
    omega
  have payerB : 0 < -priceDiff t o.qty (pick o.price o.price t.mark) →
      lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b) + (costB t o m a b).toNat ≤
        q.free.toNat + b.lock.toNat := by
    intro h
    have := (payB (.inr (by unfold costB; omega))).2.mm
    omega
  have small : gap t o.qty (pick o.price o.price t.mark) < 2 ^ 64 := by
    have cases_ : priceDiff t o.qty (pick o.price o.price t.mark) = gap t o.qty (pick o.price o.price t.mark) ∨
        priceDiff t o.qty (pick o.price o.price t.mark) = -(gap t o.qty (pick o.price o.price t.mark) : Int) := by
      unfold priceDiff
      split <;> simp
    rcases cases_ with e | e
    · by_cases h : 0 < priceDiff t o.qty (pick o.price o.price t.mark)
      · have := payerA h
        unfold costA at this
        omega
      · omega
    · by_cases h : 0 < -priceDiff t o.qty (pick o.price o.price t.mark)
      · have := payerB h
        unfold costB at this
        omega
      · omega
  have feeSmall (x : Int) (fee : Nat) (hf : fee < 2 ^ 63) (h : x ≤ 0) : (x + fee).toNat < 2 ^ 64 := by omega
  have feeA : feeOf t ((splitOf o m a b).charged true) < 2 ^ 63 ∨
      feeOf t ((splitOf o m a b).charged true) < 2 ^ 64 := .inr (by have := sums.fees; omega)
  have buyer : (costA t o m a b).toNat < 2 ^ 64 := by
    by_cases h : 0 < priceDiff t o.qty (pick o.price o.price t.mark)
    · have := payerA h
      have := p.free.toNat_lt
      omega
    · unfold costA
      have := sums.fees
      omega
  have seller : (costB t o m a b).toNat < 2 ^ 64 := by
    by_cases h : 0 < -priceDiff t o.qty (pick o.price o.price t.mark)
    · have := payerB h
      omega
    · unfold costB
      have := sums.fees
      omega
  obtain ⟨m', a', ta, b', tb, whole, redA, redB, eA, eB, room⟩ := fill_works limits ok sums _ _ rfl rfl (by omega) buyer
    seller small
  have dA := redA.debt
  have dB := redB.debt
  have kA := redA.kept
  have kB := redB.kept
  have debtA : ta.debt.toNat ≤ p.free.toNat := by omega
  have debtB : tb.debt.toNat ≤ q.free.toNat := by omega
  have partA := partsA.parts.1
  have partB := partsB.parts.1
  obtain ⟨gainA, gainB, ca, cb, eA', eB', hca, hcb, cA, cB⟩ := fill_credit whole owed (by omega)
  have sameA : gainA = buyerGain m a := eA'
  have sameB : gainB = sellerGain m a b := by rw [eB', sameA]; rfl
  subst sameA sameB
  have added (x y : UInt64) : (Impl.Settle.plus x y).toNat = min (x.toNat + y.toNat) (2 ^ 64 - 1) := by
    have top : Impl.Settle.most.toNat = 2 ^ 64 - 1 := rfl
    have := x.toNat_lt
    have s := sub_toNat (a := Impl.Settle.most) (b := x) (by omega)
    have l := least_toNat y (Impl.Settle.most - x)
    unfold Impl.Settle.plus
    rw [add_toNat (by omega)]
    omega
  have worthA : a.lock.toNat + ta.debt.toNat + (otherA.toNat + creditBefore t m a b (buyerGain m a)) ≤
      ta.freed.toNat + a'.lock.toNat + lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a) +
        (Impl.Settle.plus otherA ca).toNat ∨ Impl.Settle.plus otherA ca = Impl.Settle.most := by
    have e := added otherA ca
    have c : creditBefore t m a b (buyerGain m a) + a.lock.toNat + ta.debt.toNat ≤ ta.freed.toNat + a'.lock.toNat +
        lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a) + ca.toNat := cA
    refine (Nat.lt_or_ge (otherA.toNat + ca.toNat) (2 ^ 64 - 1)).imp (fun h => by omega) fun h => ?_
    refine UInt64.toNat_inj.mp ?_
    rw [e]
    show _ = 2 ^ 64 - 1
    omega
  have worthB : b.lock.toNat + tb.debt.toNat + (otherB.toNat + creditBefore t m a b (sellerGain m a b)) ≤
      tb.freed.toNat + b'.lock.toNat + lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b) +
        (Impl.Settle.plus otherB cb).toNat ∨ Impl.Settle.plus otherB cb = Impl.Settle.most := by
    have e := added otherB cb
    have c : creditBefore t m a b (sellerGain m a b) + b.lock.toNat + tb.debt.toNat ≤ tb.freed.toNat + b'.lock.toNat +
        lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b) + cb.toNat := cB
    refine (Nat.lt_or_ge (otherB.toNat + cb.toNat) (2 ^ 64 - 1)).imp (fun h => by omega) fun h => ?_
    refine UInt64.toNat_inj.mp ?_
    rw [e]
    show _ = 2 ^ 64 - 1
    omega
  have needs (taken : UInt64) (cost : Int) :
      (taken != 0 || (decide (Far t (pick o.price o.price t.mark)) && decide (0 < cost))) = true ↔
        taken ≠ 0 ∨ Far t (pick o.price o.price t.mark) ∧ 0 < cost := by
    simp
  obtain ⟨p1, p2, j1, j2, j3⟩ := purse_pays (credit := Impl.Settle.plus otherA ca) partsA redA worthA canA (by
    by_cases h : 0 < -priceDiff t o.qty (pick o.price o.price t.mark)
    · have := payerB h
      unfold costB at this
      omega
    · omega) (fun more => by
      obtain ⟨yes, others, mm, im⟩ := payA (more.elim (fun h => ((needs _ _).mp h).imp_right (·.2)) .inr)
      exact ⟨yes, others, mm, fun h => im ((needs _ _).mp h)⟩)
  obtain ⟨q1, q2, j4, j5, j6⟩ := purse_pays (credit := Impl.Settle.plus otherB cb) partsB redB worthB canB (by
    by_cases h : 0 < priceDiff t o.qty (pick o.price o.price t.mark)
    · have := payerA h
      unfold costA at this
      omega
    · omega) (fun more => by
      obtain ⟨yes, others, mm, im⟩ := payB (more.elim (fun h => ((needs _ _).mp h).imp_right (·.2)) .inr)
      exact ⟨yes, others, mm, fun h => im ((needs _ _).mp h)⟩)
  simp only [single, Scalar.eval_ok_bind]
  exact ⟨_, _, whole, p1, j1, q1, j4, p2, j2, q2, j5, ca, hca, cb, hcb, (), j3, (), j6, rfl⟩

/-! ## The band

A trader who only reduces and pays inside the band is asked for maintenance margins, not for initial ones. This is why
that is enough. -/

/-- The margin of a position of `size` contracts in a market that was not cut. -/
def newMargin (t : Terms) (size bps : UInt64) : Nat :=
  if size = 0 then 0
  else max t.minMargin.toNat (ceilDiv (ceilDiv (size.toNat * t.mark.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat)

/-- **Closing inside the band never makes the portfolio shorter of initial margin**: what it costs is at most the
    initial margin that it frees, if the closed part is worth a maintenance margin of at least two millionths of a unit
    of money. For a smaller close the rounding can cost up to two millionths more than it frees.

    One exception is a premise: a position whose rest stays at the minimum margin `minMargin` frees less, at most once
    (opening it again needs full initial margin). Sides that a liquidation has cut are not covered. -/
theorem close_in_band {t : Terms} {size qty price : UInt64} (part : qty ≤ size)
    (order : t.mmBps ≤ t.imBps) (bps : t.imBps.toNat ≤ 10000) (inside : ¬ Far t price)
    (rest : size - qty = 0 ∨ t.minMargin.toNat ≤
      ceilDiv (ceilDiv ((size - qty).toNat * t.mark.toNat) 1000000 * t.imBps.toNat) 10000) :
    gap t qty price + newMargin t (size - qty) t.imBps ≤ newMargin t size t.imBps + 2 ∧
    (20000 ≤ qty.toNat * t.mark.toNat / 1000000 * t.mmBps.toNat →
      gap t qty price + newMargin t (size - qty) t.imBps ≤ newMargin t size t.imBps) := by
  have le := UInt64.le_iff_toNat_le.mp part
  have left := sub_toNat le
  have mi := UInt64.le_iff_toNat_le.mp order
  have im := sub_toNat mi
  have near : (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat) ≤
      t.mark.toNat * (t.imBps.toNat - t.mmBps.toNat) / 10000 := by
    have h := Nat.not_lt.mp inside
    rwa [im] at h
  have scale : POS_SCALE.toNat = 1000000 := rfl
  have bscale : BPS_DEN.toNat = 10000 := rfl
  unfold gap newMargin
  rw [scale, bscale]
  by_cases some : size = 0
  · have zero : qty.toNat = 0 := by rw [some] at le; simpa using le
    have z : size - qty = 0 := UInt64.toNat_inj.mp (by rw [left, some, zero]; rfl)
    rw [z, some, zero]
    simp [Proofs.Settle.ceilDiv_eq]
  rw [ite_eq_right some]
  generalize hF : qty.toNat * t.mark.toNat / 1000000 = F
  -- the value of the rest is at least `F` below the value of everything
  have value : ceilDiv ((size - qty).toNat * t.mark.toNat) 1000000 + F ≤
      ceilDiv (size.toNat * t.mark.toNat) 1000000 := by
    have split : size.toNat * t.mark.toNat = (size - qty).toNat * t.mark.toNat + qty.toNat * t.mark.toNat := by
      rw [← Nat.add_mul, left, Nat.sub_add_cancel le]
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  -- what the price costs, is at most the initial margin of `F`
  have price_ : ceilDiv (qty.toNat * ((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat))) 1000000 ≤
      F * t.imBps.toNat / 10000 + 2 ∧ (20000 ≤ F * t.mmBps.toNat →
      ceilDiv (qty.toNat * ((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat))) 1000000 ≤
        F * t.imBps.toNat / 10000) := by
    have a : (price.toNat - t.mark.toNat + (t.mark.toNat - price.toNat)) * 10000 ≤
        t.mark.toNat * (t.imBps.toNat - t.mmBps.toNat) :=
      (Nat.le_div_iff_mul_le (by decide)).mp near
    have b := Nat.mul_le_mul_left qty.toNat a
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at b
    have c : qty.toNat * t.mark.toNat ≤ F * 1000000 + 999999 := by omega
    have d := Nat.mul_le_mul_right (t.imBps.toNat - t.mmBps.toNat) c
    have e : F * t.mmBps.toNat ≤ F * t.imBps.toNat := Nat.mul_le_mul_left F mi
    rw [Nat.add_mul, Nat.mul_right_comm F 1000000, Nat.mul_sub F] at d
    simp only [Proofs.Settle.ceilDiv_eq]
    exact ⟨by omega, fun _ => by omega⟩
  generalize ceilDiv (qty.toNat * ((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat))) 1000000 = cost
    at price_ ⊢
  have after : ceilDiv (ceilDiv ((size - qty).toNat * t.mark.toNat) 1000000 * t.imBps.toNat) 10000 +
      F * t.imBps.toNat / 10000 ≤ ceilDiv (ceilDiv (size.toNat * t.mark.toNat) 1000000 * t.imBps.toNat) 10000 := by
    have h := Nat.mul_le_mul_right t.imBps.toNat value
    rw [Nat.add_mul] at h
    simp only [Proofs.Settle.ceilDiv_eq] at h ⊢
    omega
  split
  · rename_i gone
    rw [gone] at after
    simp only [UInt64.toNat_zero, Nat.zero_mul] at after
    exact ⟨by omega, fun dust => by have := price_.2 dust; omega⟩
  · rename_i stays
    rcases rest with gone | above
    · exact absurd gone stays
    · rw [Nat.max_eq_right above]
      exact ⟨by omega, fun dust => by have := price_.2 dust; omega⟩

end Percolator.Core.Proofs.TradeAffords
