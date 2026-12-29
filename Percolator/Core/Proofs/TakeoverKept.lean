import Percolator.Core.Proofs.TakeoverBooked
import Percolator.Core.Proofs.TakeoverSigned
import Percolator.Core.Proofs.TradeSentences

/-!
# Takeover sentences 9, 10 and 12: the market stays, nobody else loses a contract, only these accounts change
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (bookOf read one_record positionOf own open1 openIn_own contracts_eq
  marketWith)

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf TradeDone.termsOf TradeDone.bookOf

/-- A side's units do not rise: the loser's part goes, and the taker never gets more than that. -/
theorem side_units_fall {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    (marketAt h.after h.market).rawBasisLong ≤ h.m.rawBasisLong ∧
      (marketAt h.after h.market).rawBasisShort ≤ h.m.rawBasisShort := by
  obtain ⟨gains, o, b, f⟩ := filled done sane
  have all := f.facts
  have fine_ := f.fine
  obtain ⟨s', took, added, hand, moved, -, fewer, -⟩ := all.hand
  have units := moved.units
  have sides := hand.sides
  have now : marketAt h.after h.market = marketWith h.m o.m := f.market.2
  rw [now, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
  change o.m.long.units.toNat ≤ h.m.rawBasisLong.toNat ∧ o.m.short.units.toNat ≤ h.m.rawBasisShort.toNat
  have longUnits : (inputOf h gains).m.long.units = h.m.rawBasisLong := by
    simp only [inputOf, TradeDone.bookOf]
  have shortUnits : (inputOf h gains).m.short.units = h.m.rawBasisShort := by
    simp only [inputOf, TradeDone.bookOf]
  rw [← longUnits, ← shortUnits]
  by_cases c : (inputOf h gains).x.long = 0
  · have at_ : TakeoverPiece.sideAt (inputOf h gains).m (inputOf h gains).x =
        (inputOf h gains).m.short := by
      unfold TakeoverPiece.sideAt
      rw [ite_eq_right (fun ne : (inputOf h gains).x.long ≠ 0 => ne c)]
    rw [ite_eq_right (show ¬ ({ (inputOf h gains).x with
      lock := (inputOf h gains).x.lock - b.fee } : Position).long ≠ 0 from fun ne => ne c)] at sides
    obtain ⟨es, el, -⟩ := sides
    rw [at_] at units
    rw [el, es]
    exact ⟨Nat.le_refl _, by omega⟩
  · have at_ : TakeoverPiece.sideAt (inputOf h gains).m (inputOf h gains).x =
        (inputOf h gains).m.long := by
      unfold TakeoverPiece.sideAt
      rw [ite_eq_left (show (inputOf h gains).x.long ≠ 0 from c)]
    rw [ite_eq_left (show ({ (inputOf h gains).x with
      lock := (inputOf h gains).x.lock - b.fee } : Position).long ≠ 0 from c)] at sides
    obtain ⟨el, es, -⟩ := sides
    rw [at_] at units
    rw [el, es]
    exact ⟨by omega, Nat.le_refl _⟩

/-- **9.** The market keeps its contracts, prices, rules and money. -/
theorem marketStays {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    h.m' = { h.m with rawBasisLong := h.m'.rawBasisLong, rawBasisShort := h.m'.rawBasisShort,
                      activeLegs := h.m'.activeLegs } ∧
    h.m'.rawBasisLong ≤ h.m.rawBasisLong ∧ h.m'.rawBasisShort ≤ h.m.rawBasisShort ∧
    h.m'.activeLegs.toNat + openIn h.before h.loser h.market + openIn h.before h.taker h.market =
      h.m.activeLegs.toNat + openIn h.after h.loser h.market + openIn h.after h.taker h.market ∧
    h.m'.rawBasisLong.toNat + onSide h.before SIDE_LONG h.market h.loser +
        onSide h.before SIDE_LONG h.market h.taker =
      h.m.rawBasisLong.toNat + onSide h.after SIDE_LONG h.market h.loser +
        onSide h.after SIDE_LONG h.market h.taker ∧
    h.m'.rawBasisShort.toNat + onSide h.before SIDE_SHORT h.market h.loser +
        onSide h.before SIDE_SHORT h.market h.taker =
      h.m.rawBasisShort.toNat + onSide h.after SIDE_SHORT h.market h.loser +
        onSide h.after SIDE_SHORT h.market h.taker := by
  have now : h.m' = marketAt h.after h.market := rfl
  rw [now]
  obtain ⟨-, rawLong, rawShort, legs, form⟩ := market_after done sane
  obtain ⟨long, short, -, open_⟩ := counted done sane
  refine ⟨by rw [form], (side_units_fall done sane).1, (side_units_fall done sane).2, ?_, long.eq, short.eq⟩
  simp only [openIn_own]
  exact open_.eq

/-- **10.** Another's position grows by at most 2 of the smallest units, never above its units. -/
theorem othersKeepTheirs {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {p : Pubkey}
    (is : PortfolioOf h.before h.pid h.dex p) (notLoser : p ≠ h.loser) (notTaker : p ≠ h.taker) :
    let old := (position h.before p h.market).natAbs; let new := (position h.after p h.market).natAbs
    old ≤ new ∧ new ≤ old + 2 ∧
      new ≤ onSide h.before SIDE_LONG h.market p + onSide h.before SIDE_SHORT h.market p := by
  intro old new
  obtain ⟨gains, o, b, f⟩ := filled done sane
  have so := sound done sane b.fee
  obtain ⟨⟨r1, a1, t1, d1, long⟩, r2, a2, t2, d2, short⟩ := Proofs.TradeEffects.sides_moved f.run so
  have isM := done.records.2.2
  have party_ : ∀ q, q = h.loser ∨ q = h.taker → PortfolioOf h.before h.pid h.dex q ∧ p ≠ q := fun q one => by
    rcases one with rfl | rfl
    · exact ⟨done.records.1, notLoser⟩
    · exact ⟨done.records.2.1, notTaker⟩
  have buyer := party_ h.buyer (buyer_is h)
  have seller := party_ h.seller (seller_is h)
  have units (q : Pubkey) (isQ : PortfolioOf h.before h.pid h.dex q) :
      onSide h.before SIDE_LONG h.market q = (read h.before q h.market).long.toNat ∧
      onSide h.before SIDE_SHORT h.market q = (read h.before q h.market).short.toNat := by
    unfold onSide TradeDone.read
    rcases one_record (k := h.market) sane isQ with e | ⟨l, e, -, -⟩
    · simp only [e, List.map_nil, List.sum_nil]
      exact ⟨rfl, rfl⟩
    · simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Positions.units,
        positionOf]
      exact ⟨by split <;> rfl, by split <;> rfl⟩
  have started (q : Pubkey) (one : q = h.loser ∨ q = h.taker) :
      (h.start b.fee q).long = (read h.before q h.market).long ∧
      (h.start b.fee q).short = (read h.before q h.market).short := by
    have loser : read h.before h.loser h.market = h.pos := by simp only [Hit.pos]
    have taker : read h.before h.taker h.market = h.tpos := by simp only [Hit.tpos]
    unfold Hit.start
    rcases one with rfl | rfl
    · rw [ite_eq_left rfl, loser]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right done.two.symm, taker]
      exact ⟨rfl, rfl⟩
  -- what `p` and one of the two hold on a side is at most its units
  have two (q : Pubkey) (isQ : PortfolioOf h.before h.pid h.dex q) (apart : p ≠ q) :
      onSide h.before SIDE_LONG h.market p + onSide h.before SIDE_LONG h.market q ≤ h.m.rawBasisLong.toNat ∧
      onSide h.before SIDE_SHORT h.market p + onSide h.before SIDE_SHORT h.market q ≤ h.m.rawBasisShort.toNat := by
    have sums := sane.1 [p, q] (by simp [apart]) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact is
      · rw [List.mem_singleton.mp hx]
        exact isQ) h.market isM
    have e (g : Rec.Leg → Nat) : heldIn h.before [p, q] h.market g =
        own h.before p h.market g + own h.before q h.market g := by
      unfold heldIn own legsIn
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have l := sums.1
    have s := sums.2.1
    rw [e] at l s
    exact ⟨l, s⟩
  have longUnits : (bookOf h.m).long.units = h.m.rawBasisLong := by simp only [TradeDone.bookOf]
  have shortUnits : (bookOf h.m).short.units = h.m.rawBasisShort := by simp only [TradeDone.bookOf]
  have wl : onSide h.before SIDE_LONG h.market p + (h.start b.fee h.seller).long.toNat ≤
      (bookOf h.m).long.units.toNat := by
    rw [(started _ (seller_is h)).1, ← (units _ seller.1).1]
    rw [longUnits]
    exact (two _ seller.1 seller.2).1
  have ws : onSide h.before SIDE_SHORT h.market p + (h.start b.fee h.buyer).short.toNat ≤
      (bookOf h.m).short.units.toNat := by
    rw [(started _ (buyer_is h)).2, ← (units _ buyer.1).2]
    rw [shortUnits]
    exact (two _ buyer.1 buyer.2).2
  have ol := long.others _ wl
  have os := short.others _ ws
  have legs : legsIn h.after p h.market = legsIn h.before p h.market := by
    have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
    have notM : p ≠ h.market := fun e => sizes (is.2.1.symm.trans (e ▸ isM.2.1))
    unfold legsIn positions
    rw [stranger done notLoser notTaker notM]
  dsimp only at ol os
  change (position h.before p h.market).natAbs ≤ (position h.after p h.market).natAbs ∧
    (position h.after p h.market).natAbs ≤ (position h.before p h.market).natAbs + 2 ∧
    (position h.after p h.market).natAbs ≤ _
  unfold position onSide at *
  rw [legs]
  rcases one_record (k := h.market) sane is with e | ⟨l, e, mem, -⟩
  · simp [e]
  have flat := ((sane.2.1 p is).2.2.2 l mem).2.2.2.1
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  have market : marketAt h.before h.market = h.m := rfl
  have market' : marketAt h.after h.market = marketWith h.m o.m := f.market.2
  simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Int.add_zero,
    Positions.units, market, market'] at ol os ⊢
  have longAfter : (bookOf (marketWith h.m o.m)).long = o.m.long := by
    have k : o.m.long.k = h.m.kLong := long.index.trans (by simp only [TradeDone.bookOf])
    simp only [TradeDone.bookOf, marketWith, ← k]
  have shortAfter : (bookOf (marketWith h.m o.m)).short = o.m.short := by
    have k : o.m.short.k = h.m.kShort := short.index.trans (by simp only [TradeDone.bookOf])
    simp only [TradeDone.bookOf, marketWith, ← k]
  have le (s : Impl.Settle.Side) : Proofs.TradeEffects.heldOf s l.rawBasis ≤ l.rawBasis.toNat := by
    unfold Proofs.TradeEffects.heldOf Proofs.TradeSides.worth
    split
    · exact Nat.le_refl _
    · exact Nat.div_le_of_le_mul (by
        rw [Nat.mul_comm s.units.toNat]
        exact Nat.mul_le_mul_left _ (by omega))
  rcases flat with side | side | side
  · simp only [side, d.1, d.2.1, ite_false]
    exact ⟨Nat.le_refl _, by omega, Nat.zero_le _⟩
  · have c (m : Rec.Market) := contracts_eq l m (.inl side)
    simp only [side, d.2.2.2, ite_true, ite_false, Nat.add_zero] at ol c ⊢
    rw [c, c, longAfter]
    simp only [Int.natAbs_natCast]
    exact ⟨ol.1, ol.2, le _⟩
  · have c (m : Rec.Market) := contracts_eq l m (.inr side)
    simp only [side, d.2.2.1, ite_true, ite_false, Nat.zero_add] at os c ⊢
    rw [c, c, shortAfter]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    exact ⟨os.1, os.2, le _⟩

/-- **12.** Only the market and the two portfolios change, and of them only the data. `once` is for the caller: no
    portfolio of the two holds a market number twice afterwards. -/
theorem onlyTheseAccounts {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex)
    (once : ∀ p ∈ [h.loser, h.taker], ((positions h.after p).map (·.marketId)).Nodup) :
    (∀ k, k ∉ [h.market, h.loser, h.taker] → h.after.acctOrEmpty k = h.before.acctOrEmpty k) ∧
    (∀ k ∈ [h.market, h.loser, h.taker], TradeDone.SameAccount h.before h.after k) ∧
    OnlySums (portfolioAt h.before h.loser) (portfolioAt h.after h.loser) ∧
    OnlySums (portfolioAt h.before h.taker) (portfolioAt h.after h.taker) ∧ Sane h.after h.pid h.dex := by
  have only : ∀ k, k ∉ [h.market, h.loser, h.taker] → h.after.acctOrEmpty k = h.before.acctOrEmpty k :=
    fun k out => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
      exact stranger done out.2.1 out.2.2 out.1
  have loser := party done (.inl rfl)
  have taker := party done (.inr rfl)
  refine ⟨only, fun k mem => ?_, loser.2.1, taker.2.1, sane_after done sane once⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact (market_after done sane).1
    · exact loser.1
    · exact taker.1

end Percolator.Core.Proofs.TakeoverDone
