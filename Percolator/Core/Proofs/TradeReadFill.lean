import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.TradeRead

/-! # One fill: the calculation and the promises mean the same numbers

What closes, what is handed over and what opens, the price, the fee, the loss, the gain, the new size and its margins,
and what a gain counts. -/
namespace Percolator.Core.Proofs.TradeRead

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.PortfolioText (resultOf)
open Percolator.Core.Impl.TradeFill (Position Book Order Purse pick)
open Percolator.Core.Impl.TradeMoney (Split.charged Split.takenOff)
open Percolator.Core.Proofs.Settle (ceilDiv add_toNat sub_toNat booked accrued)
open Percolator.Core.Proofs.TradeMoney (split_ok)
open Percolator.Core.Proofs.TradeStep (gap feeOf priceDiff)
open Percolator.Core.Proofs.TradeWorks (ofNat_toNat lossOf)
open Percolator.Core.Proofs.TradeCredit (gainOf)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TradeAffords (splitOf costA costB creditBefore buyerGain sellerGain)
open Percolator.Core.Proofs.TradeEffects (heldOf)
open Percolator.Core.Proofs.TradeFill (Far)
open Percolator.Core.Proofs.CreditSafe (fundsNat shareNat)
open Percolator.Core.Proofs.PortfolioLegs (ceil_same)

variable {c : Chain} {pid dex : Pubkey} {f : Fill}

/-- The two traders and the market of a fill are what they should be, and the market allows the fill. -/
structure Real (c : Chain) (pid dex : Pubkey) (f : Fill) : Prop where
  sane : Sane c pid dex
  buyer : PortfolioOf c pid dex f.buyer
  seller : PortfolioOf c pid dex f.seller
  two : f.buyer ≠ f.seller
  market : MarketOf c pid dex f.market
  fits : f.Fits c

abbrev buyerHas (c : Chain) (f : Fill) : Position := holding (legAt c f.buyer f.market)
abbrev sellerHas (c : Chain) (f : Fill) : Position := holding (legAt c f.seller f.market)
abbrev parts (c : Chain) (f : Fill) : Impl.TradeMoney.Split :=
  splitOf (orderOf f) (bookOf (f.m c)) (buyerHas c f) (sellerHas c f)
/-- What the buyer, and the seller, can close, in contracts. -/
abbrev shortHeld (c : Chain) (f : Fill) : Nat := heldOf (bookOf (f.m c)).short (buyerHas c f).short
abbrev longHeld (c : Chain) (f : Fill) : Nat := heldOf (bookOf (f.m c)).long (sellerHas c f).long
/-- The price of the fill: 0 means the mark. -/
abbrev priceOf (c : Chain) (f : Fill) : UInt64 := pick (orderOf f).price (orderOf f).price (termsOf (f.m c)).mark

theorem heldOf_le (s : Impl.Settle.Side) (u : UInt64) : heldOf s u ≤ u.toNat := by
  unfold heldOf TradeSides.worth
  split
  · exact Nat.le_refl _
  · refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm s.units.toNat]
    exact Nat.mul_le_mul_left _ (by omega)

/-- What two hold together on a side is at most its contracts. -/
theorem heldOf_two {s : Impl.Settle.Side} {u v : UInt64} (le : s.contracts.toNat ≤ s.units.toNat)
    (within : u.toNat + v.toNat ≤ s.units.toNat) : heldOf s u + heldOf s v ≤ s.contracts.toNat := by
  unfold heldOf TradeSides.worth
  split
  · omega
  · refine Nat.le_of_mul_le_mul_right ?_ (show 0 < s.units.toNat by omega)
    have a := Nat.div_mul_le_self (u.toNat * s.contracts.toNat) s.units.toNat
    have b := Nat.div_mul_le_self (v.toNat * s.contracts.toNat) s.units.toNat
    have c := Nat.mul_le_mul_right s.contracts.toNat within
    rw [Nat.add_mul] at c ⊢
    rw [Nat.mul_comm s.contracts.toNat s.units.toNat]
    omega

theorem Real.held (r : Real c pid dex f) :
    (-position c f.buyer f.market).toNat = shortHeld c f ∧ (position c f.seller f.market).toNat = longHeld c f := by
  rw [position_eq r.sane r.buyer, position_eq r.sane r.seller]
  have zero (s : Impl.Settle.Side) := Proofs.TradeEffects.heldOf_zero s
  dsimp only [shortHeld, longHeld, buyerHas, sellerHas, Fill.m]
  unfold Proofs.TradeEffects.position
  constructor
  · rcases one_side (legAt c f.buyer f.market) with e | e
    · rw [e, zero]
      omega
    · rw [e, zero]
      omega
  · rcases one_side (legAt c f.seller f.market) with e | e
    · rw [e, zero]
      omega
    · rw [e, zero]
      omega

theorem Real.limits (r : Real c pid dex f) : Limits (f.m c) := r.sane.limits _ r.market

/-- Neither trader holds more contracts than a market may have. -/
theorem Real.small (r : Real c pid dex f) : longHeld c f ≤ 10 ^ 13 ∧ shortHeld c f ≤ 10 ^ 13 := by
  obtain ⟨h1, h2, -, -⟩ := two_inside r.sane r.buyer r.seller r.two r.market
  obtain ⟨-, long, short, l1, l2, -⟩ := r.limits
  have a := heldOf_two (s := (bookOf (f.m c)).long) (UInt64.le_iff_toNat_le.mp l1) h1
  have b := heldOf_two (s := (bookOf (f.m c)).short) (UInt64.le_iff_toNat_le.mp l2) h2
  have long : (bookOf (f.m c)).long.contracts.toNat ≤ 10 ^ 13 := UInt64.le_iff_toNat_le.mp long
  have short : (bookOf (f.m c)).short.contracts.toNat ≤ 10 ^ 13 := UInt64.le_iff_toNat_le.mp short
  exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_left ..) a) long,
    Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) b) short⟩

/-- So an order that the market allows is small too: what opens has to fit into the market. -/
theorem Real.qty_le (r : Real c pid dex f) : f.qty ≤ 4 * 10 ^ 13 := by
  obtain ⟨h1, h2⟩ := r.small
  obtain ⟨a, b⟩ := r.held
  obtain ⟨-, -, -, -, -, -, -, -, -, -, room⟩ := r.fits
  have most : MAX_OI.toNat = 10 ^ 13 := rfl
  have closes : f.bothClose c ≤ 10 ^ 13 := by
    unfold Fill.bothClose
    omega
  by_cases opens : 0 < f.bothOpen c
  · have := (room opens _ List.mem_cons_self).2.1
    rw [most] at this
    unfold Fill.bothOpen Fill.handedOver at this
    omega
  · unfold Fill.bothOpen Fill.handedOver at opens
    omega
theorem Real.qty (r : Real c pid dex f) : f.qty < 2 ^ 64 := Nat.lt_of_le_of_lt r.qty_le (by decide)
theorem Real.price (r : Real c pid dex f) : f.price < 2 ^ 64 := Nat.lt_of_le_of_lt r.fits.2.1 (by decide)

theorem Real.split (r : Real c pid dex f) : (parts c f).closes.toNat = f.bothClose c ∧
    (parts c f).over.toNat = f.handedOver c ∧ (parts c f).opens.toNat = f.bothOpen c ∧
    f.bothClose c + f.handedOver c + f.bothOpen c = f.qty := by
  obtain ⟨h1, h2, h3⟩ := split_ok (orderOf f).qty (.ofNat (shortHeld c f)) (.ofNat (longHeld c f))
  rw [ofNat_toNat (Nat.lt_of_le_of_lt (heldOf_le _ _) (UInt64.toNat_lt _)),
    ofNat_toNat (Nat.lt_of_le_of_lt (heldOf_le _ _) (UInt64.toNat_lt _))] at h1 h2
  have q : (orderOf f).qty.toNat = f.qty := ofNat_toNat r.qty
  obtain ⟨a, b⟩ := r.held
  unfold Fill.bothOpen Fill.handedOver Fill.bothClose
  rw [a, b]
  rw [q] at h1 h2 h3
  dsimp only [parts, splitOf, shortHeld, longHeld] at h1 h2 h3 ⊢
  omega

/-- The contracts that each opens or takes over. -/
theorem Real.adds (r : Real c pid dex f) : ((parts c f).charged true).toNat = f.adds c f.buyer ∧
    ((parts c f).charged false).toNat = f.adds c f.seller := by
  obtain ⟨h1, h2, h3, h4⟩ := r.split
  have small := r.qty
  have takes : (parts c f).buyerTakes = decide (f.bothClose c < (position c f.seller f.market).toNat) := by
    rw [r.held.2, ← h1]
    refine decide_eq_decide.mpr (UInt64.lt_iff_toNat_lt.trans ?_)
    rw [ofNat_toNat (Nat.lt_of_le_of_lt (heldOf_le _ _) (UInt64.toNat_lt _))]
    rfl
  have z : (0 : UInt64).toNat = 0 := rfl
  have no : ¬ f.seller = f.buyer := fun e => r.two e.symm
  unfold Split.charged Fill.adds
  rw [takes]
  by_cases h : f.bothClose c < (position c f.seller f.market).toNat
  · simp only [h, decide_true, no, ite_true, Bool.false_eq_true, ite_false, eq_iff_iff, iff_true, UInt64.add_zero]
    have both := add_toNat (a := (parts c f).opens) (b := (parts c f).over) (by omega)
    exact ⟨by omega, by omega⟩
  · simp only [h, decide_false, no, ite_true, Bool.false_eq_true, ite_false, eq_iff_iff, iff_false, not_true,
      Bool.true_eq_false, UInt64.add_zero]
    have both := add_toNat (a := (parts c f).opens) (b := (parts c f).over) (by omega)
    exact ⟨by omega, by omega⟩

theorem Real.price_eq (r : Real c pid dex f) :
    (priceOf c f).toNat = if f.price = 0 then f.mark c else f.price := by
  have p : (orderOf f).price.toNat = f.price := ofNat_toNat r.price
  unfold priceOf pick
  by_cases h : f.price = 0
  · have e : (orderOf f).price = 0 := UInt64.toNat_inj.mp (p.trans h)
    rw [ite_eq_left h, e]
    rfl
  · have e : ¬ (orderOf f).price = 0 := fun e => h (p.symm.trans (congrArg UInt64.toNat e))
    rw [ite_eq_right h, ite_eq_left (by simpa using e), p]

theorem Real.diff (r : Real c pid dex f) :
    priceDiff (termsOf (f.m c)) (orderOf f).qty (priceOf c f) = f.priceDiff c := by
  have q : (orderOf f).qty.toNat = f.qty := ofNat_toNat r.qty
  have p := r.price_eq
  have e : (termsOf (f.m c)).mark.toNat = f.mark c := rfl
  unfold priceDiff gap Fill.priceDiff Fill.far
  simp only [UInt64.le_iff_toNat_le, p, q, e, ← ceil_same (show 0 < POS_SCALE.toNat by decide)]
  by_cases h : f.price = 0
  · simp only [h, ite_true, Nat.le_refl, Nat.sub_self, Nat.add_zero, Nat.mul_zero]
    rfl
  · simp only [h, ite_false]

theorem Real.fees (r : Real c pid dex f) :
    feeOf (termsOf (f.m c)) ((parts c f).charged true) = f.fee c f.buyer ∧
    feeOf (termsOf (f.m c)) ((parts c f).charged false) = f.fee c f.seller := by
  unfold feeOf Fill.fee
  rw [r.adds.1, r.adds.2]
  simp only [← ceil_same (show 0 < POS_SCALE.toNat by decide), ← ceil_same (show 0 < BPS_DEN.toNat by decide)]
  exact ⟨rfl, rfl⟩

theorem Real.cost (r : Real c pid dex f) :
    costA (termsOf (f.m c)) (orderOf f) (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) = f.cost c f.buyer ∧
    costB (termsOf (f.m c)) (orderOf f) (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) = f.cost c f.seller := by
  have no : ¬ f.seller = f.buyer := fun e => r.two e.symm
  unfold costA costB Fill.cost
  rw [ite_eq_left rfl, ite_eq_right no, ← r.fees.1, ← r.fees.2, ← r.diff]
  exact ⟨rfl, rfl⟩

theorem Real.outside (r : Real c pid dex f) : Far (termsOf (f.m c)) (priceOf c f) ↔ f.Outside c := by
  have limits := r.sane.limits _ r.market
  have order := UInt64.le_iff_toNat_le.mp limits.2.2.2.2.2.2.2.2.1.2.1
  have d : ((termsOf (f.m c)).imBps - (termsOf (f.m c)).mmBps).toNat = (f.m c).imBps.toNat - (f.m c).mmBps.toNat :=
    sub_toNat order
  have e : (termsOf (f.m c)).mark.toNat = f.mark c := rfl
  unfold Far Fill.Outside Fill.far
  rw [r.price_eq, d, e]
  by_cases h : f.price = 0
  · simp [h]
  · simp only [h, ite_false, ne_eq, not_false_eq_true, true_and]

/-! ### What the price did since the last settling -/

theorem booked_leg (m : Rec.Market) (l : Rec.Leg) (owed : UInt64) (pool : Impl.Settle.Pool) (h : pool.owed = owed)
    (kind : (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧ (l.side = SIDE_FLAT ↔ l.rawBasis = 0)) :
    booked (pick (holding l).long (bookOf m).long.k (bookOf m).short.k) pool (asTrader (holding l)) =
      resultOf m owed.toNat l := by
  subst h
  have b1 := pool.owed.toNat_lt
  have b2 := l.posPnl.toNat_lt
  obtain ⟨side, zero⟩ := kind
  unfold resultOf booked accrued Positions.most
  rcases side with s | s | s
  · have none := zero.mp s
    have e : (asTrader (holding l)).units.toNat = 0 := by
      unfold asTrader holding
      rw [none]
      simp
    rw [ite_eq_left s, e]
    rw [Int.natCast_zero, Int.zero_mul, Int.zero_ediv]
    change max _ (min _ (2 ^ 64 - 1 - ((max pool.owed.toNat l.posPnl.toNat : Nat) : Int))) = _
    omega
  · have some : ¬ l.rawBasis = 0 := fun h => absurd (zero.mpr h) (s ▸ by decide)
    have k : pick (holding l).long (bookOf m).long.k (bookOf m).short.k = index m l.side := by
      unfold pick holding index
      simp [s, some, bookOf]
    have u : (asTrader (holding l)).units = l.rawBasis := by
      unfold asTrader holding
      have : ¬ SIDE_LONG = SIDE_SHORT := by decide
      simp [s, this]
    rw [k, u, ite_eq_right (s ▸ by decide)]
    change max _ (min ((l.rawBasis.toNat : Int) * (_ - l.entryK.toNat) / _)
      (_ - max pool.owed.toNat l.posPnl.toNat)) = _
    dsimp only
    generalize (l.rawBasis.toNat : Int) * _ / _ = x
    omega
  · have k : pick (holding l).long (bookOf m).long.k (bookOf m).short.k = index m l.side := by
      have : ¬ SIDE_SHORT = SIDE_LONG := by decide
      unfold pick holding index
      simp [s, this, bookOf]
    have u : (asTrader (holding l)).units = l.rawBasis := by
      unfold asTrader holding
      have : ¬ SIDE_SHORT = SIDE_LONG := by decide
      simp [s, this]
    rw [k, u, ite_eq_right (s ▸ by decide)]
    change max _ (min ((l.rawBasis.toNat : Int) * (_ - l.entryK.toNat) / _)
      (_ - max pool.owed.toNat l.posPnl.toNat)) = _
    dsimp only
    generalize (l.rawBasis.toNat : Int) * _ / _ = x
    omega

theorem unpaid_leg (l : Rec.Leg) : l.posPnl = (holding l).unpaid := rfl
theorem unpaid_trader (x : Position) : (asTrader x).unpaid = x.unpaid := rfl
theorem owed_pool (m : Rec.Market) : (bookOf m).pool.owed = m.totalPosPnl := rfl
theorem result_none (m : Rec.Market) (owed : Nat) : resultOf m owed noPosition = 0 := ite_eq_left rfl

/-- The accounts of a fill, without what the market allows: what the losses can be read with. -/
structure Two (c : Chain) (pid dex : Pubkey) (f : Fill) : Prop where
  sane : Sane c pid dex
  buyer : PortfolioOf c pid dex f.buyer
  seller : PortfolioOf c pid dex f.seller
  two : f.buyer ≠ f.seller
  market : MarketOf c pid dex f.market

theorem Real.accounts (r : Real c pid dex f) : Two c pid dex f := ⟨r.sane, r.buyer, r.seller, r.two, r.market⟩

/-- What `book` finds in the pool for the buyer, and for the seller, who is booked second. -/
abbrev poolOf (c : Chain) (f : Fill) : Impl.Settle.Pool := (bookOf (f.m c)).pool
theorem Two.unpaid_eq (r : Two c pid dex f) :
    unpaid c f.buyer f.market = (buyerHas c f).unpaid.toNat ∧
    unpaid c f.seller f.market = (sellerHas c f).unpaid.toNat := by
  have zero : ((noPosition.posPnl.toNat : Nat) : Int) = 0 := rfl
  unfold unpaid
  rw [legs_int r.sane r.buyer _ _ zero, legs_int r.sane r.seller _ _ zero, unpaid_leg, unpaid_leg]
  exact ⟨rfl, rfl⟩

theorem Two.gain_buyer (r : Two c pid dex f) : buyerGain (bookOf (f.m c)) (buyerHas c f) = f.gain c f.buyer ∧
    lossOf (pick (buyerHas c f).long (bookOf (f.m c)).long.k (bookOf (f.m c)).short.k) (poolOf c f)
      (asTrader (buyerHas c f)) = f.loss c f.buyer := by
  have b := booked_leg (f.m c) (legAt c f.buyer f.market) _ (poolOf c f) rfl (leg_kind r.sane r.buyer f.market)
  have e : f.result c f.buyer = resultOf (f.m c) (f.m c).totalPosPnl.toNat (legAt c f.buyer f.market) := by
    unfold Fill.result
    dsimp only
    rw [ite_eq_left rfl, legs_int r.sane r.buyer _ _ (result_none ..)]
  unfold buyerGain gainOf lossOf Fill.gain Fill.loss
  rw [r.unpaid_eq.1, e, b, unpaid_trader]
  exact ⟨rfl, rfl⟩

/-- What a trader loses does not depend on what the market owes. -/
theorem loss_pool (k : UInt64) (p p' : Impl.Settle.Pool) (x : Impl.Settle.Trader) : lossOf k p x = lossOf k p' x :=
  TradeWorks.loss_any k p p' x x.cash

theorem Two.owed (r : Two c pid dex f) :
    (buyerHas c f).unpaid.toNat + (sellerHas c f).unpaid.toNat ≤ (f.m c).totalPosPnl.toNat := by
  have h := (two_inside r.sane r.buyer r.seller r.two r.market).2.2.1
  rw [unpaid_leg, unpaid_leg] at h
  exact h

theorem Two.gain_seller (r : Two c pid dex f) :
    sellerGain (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) = f.gain c f.seller ∧
    lossOf (pick (sellerHas c f).long (bookOf (f.m c)).long.k (bookOf (f.m c)).short.k) (poolOf c f)
      (asTrader (sellerHas c f)) = f.loss c f.seller := by
  have no : ¬ f.seller = f.buyer := fun e => r.two e.symm
  have two := r.owed
  have b0 := booked_leg (f.m c) (legAt c f.buyer f.market) _ (poolOf c f) rfl (leg_kind r.sane r.buyer f.market)
  -- the gain of the buyer leaves the sum of all claims in 64 bits
  have fits : (f.m c).totalPosPnl.toNat - (buyerHas c f).unpaid.toNat +
      buyerGain (bookOf (f.m c)) (buyerHas c f) < 2 ^ 64 := by
    have := (f.m c).totalPosPnl.toNat_lt
    have := two
    unfold buyerGain gainOf booked
    rw [unpaid_trader, owed_pool]
    generalize accrued _ _ = x
    omega
  generalize hg : buyerGain (bookOf (f.m c)) (buyerHas c f) = got at fits
  have owes : (UInt64.ofNat ((f.m c).totalPosPnl.toNat - (buyerHas c f).unpaid.toNat + got)).toNat =
      (f.m c).totalPosPnl.toNat - (buyerHas c f).unpaid.toNat + got := ofNat_toNat fits
  have b := booked_leg (f.m c) (legAt c f.seller f.market) _
    { poolOf c f with owed := .ofNat ((f.m c).totalPosPnl.toNat - (buyerHas c f).unpaid.toNat + got) } rfl
    (leg_kind r.sane r.seller f.market)
  rw [owes] at b
  have e : f.result c f.seller = resultOf (f.m c) ((f.m c).totalPosPnl.toNat - (buyerHas c f).unpaid.toNat + got)
      (legAt c f.seller f.market) := by
    have first := r.gain_buyer.1
    rw [hg] at first
    have result : f.result c f.buyer = ((legsIn c f.buyer f.market).map
        (resultOf (f.m c) (f.m c).totalPosPnl.toNat)).sum := ite_eq_left rfl
    unfold Fill.gain at first
    unfold Fill.result
    dsimp only
    rw [ite_eq_right no, legs_int r.sane r.seller _ _ (result_none ..)]
    refine congrArg (fun n => resultOf (f.m c) n (legAt c f.seller f.market)) ?_
    rw [r.unpaid_eq.1] at first
    rw [r.unpaid_eq.1, ← result]
    generalize f.result c f.buyer = x at first ⊢
    generalize (buyerHas c f).unpaid.toNat = u at first two fits ⊢
    generalize (f.m c).totalPosPnl.toNat = t at two fits ⊢
    omega
  constructor
  · unfold sellerGain gainOf Fill.gain
    rw [r.unpaid_eq.2, e, hg, owed_pool, b, unpaid_trader]
  · rw [loss_pool _ (poolOf c f) { poolOf c f with owed := .ofNat ((f.m c).totalPosPnl.toNat -
      (buyerHas c f).unpaid.toNat + got) }]
    unfold lossOf Fill.loss
    rw [r.unpaid_eq.2, e, b, unpaid_trader]

theorem Real.unpaid_eq (r : Real c pid dex f) :
    unpaid c f.buyer f.market = (buyerHas c f).unpaid.toNat ∧
    unpaid c f.seller f.market = (sellerHas c f).unpaid.toNat := r.accounts.unpaid_eq

theorem Real.gain_buyer (r : Real c pid dex f) : buyerGain (bookOf (f.m c)) (buyerHas c f) = f.gain c f.buyer ∧
    lossOf (pick (buyerHas c f).long (bookOf (f.m c)).long.k (bookOf (f.m c)).short.k) (poolOf c f)
      (asTrader (buyerHas c f)) = f.loss c f.buyer := r.accounts.gain_buyer

theorem Real.owed (r : Real c pid dex f) :
    (buyerHas c f).unpaid.toNat + (sellerHas c f).unpaid.toNat ≤ (f.m c).totalPosPnl.toNat := r.accounts.owed

theorem Real.gain_seller (r : Real c pid dex f) :
    sellerGain (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) = f.gain c f.seller ∧
    lossOf (pick (sellerHas c f).long (bookOf (f.m c)).long.k (bookOf (f.m c)).short.k) (poolOf c f)
      (asTrader (sellerHas c f)) = f.loss c f.seller := r.accounts.gain_seller

end Percolator.Core.Proofs.TradeRead
