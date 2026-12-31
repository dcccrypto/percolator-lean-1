import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.TakeoverAlways
import Percolator.Core.Proofs.TradeViews
import Percolator.Core.Proofs.CreditSafe

/-!
# A passed market in the first pass: what is allowed passes

For Op 11, Op 15 and Op 23. In every market of the DEX the position of an up to date portfolio passes `upToDate`, also
if it has none there (`upToDate_works`), and what the market can pay and the credit of a gain can be computed
(`funds_works`, `credit_ok`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeLooks

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Impl.TradeRecords (marketAsk upToDate creditOf isActive sideOf)
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf read one_record positionOf)
open Percolator.Core.Proofs.TakeoverDone (Numbers numbers limits_of)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)
open Percolator.Core.Proofs.CreditSafe (fundsNat shareNat)

/-! ### The money of the market -/

/-- What the pool can pay can always be counted. -/
theorem poolFunds_works {t : Impl.Settle.Terms} {p : Impl.Settle.Pool} (bps : t.lendBps.toNat ≤ 10000)
    (money : p.crossMarginBuffer.toNat + p.cash.toNat < 2 ^ 64) :
    ∃ funds, (Impl.Settle.poolFunds t p).eval = .ok funds ∧ funds.toNat = fundsNat t p := by
  have small : (TradeBook.backing p).toNat * t.lendBps.toNat / 10000 < 2 ^ 64 := by
    have := (TradeBook.backing p).toNat_lt
    have := Nat.mul_le_mul_left (TradeBook.backing p).toNat bps
    omega
  have hq := (bpsFloor_eval_ok_iff (TradeBook.backing p) t.lendBps _).mpr ⟨small, rfl, UInt64.toNat_ofNat_of_lt' small⟩
  have ql := UInt64.toNat_ofNat_of_lt' small
  generalize UInt64.ofNat ((TradeBook.backing p).toNat * t.lendBps.toNat / 10000) = l at hq ql
  have i := Settle.least_toNat p.crossMarginBuffer (Impl.Settle.excess l p.lent)
  rw [Settle.excess_toNat] at i
  have f := Settle.add_toNat (a := p.cash) (b :=
      Impl.Settle.least p.crossMarginBuffer (Impl.Settle.excess l p.lent)) (by omega)
  refine ⟨_, ?_, f.trans ?_⟩
  · simp only [Impl.Settle.poolFunds, Scalar.eval_ok_bind]
    exact ⟨l, hq, (checkedAdd_eval_ok_iff ..).mpr ⟨by omega, rfl, f⟩⟩
  · rw [i, ql, TradeBook.backing_toNat]
    rfl

/-- The terms that the first pass uses for the money of the market `d`. -/
def lends (d : ByteArray) : Impl.Settle.Terms :=
  ⟨0, 0, 0, 0, (marketAsk.eval d).word0 >>> 48, isActive (marketAsk.eval d).word0⟩

theorem lends_is (d : ByteArray) : lends d =
    ⟨0, 0, 0, 0, (Rec.Market.readBytes d).maxFrontBps.toUInt64, (Rec.Market.readBytes d).status == STATUS_ACTIVE⟩ := by
  change (⟨0, 0, 0, 0, byteArrayReadU64 d 0 >>> 48, isActive (byteArrayReadU64 d 0)⟩ : Impl.Settle.Terms) = _
  rw [TradeViews.active_is, TradeViews.top_of]
  rfl

variable {d : ByteArray} (limits : Limits (Rec.Market.readBytes d))
  (money : (Rec.Market.readBytes d).crossMarginBuffer.toNat + (Rec.Market.readBytes d).realizedPool.toNat < 2 ^ 64)
include limits money

theorem funds_works : ∃ funds, (Impl.Settle.poolFunds (lends d) (bookOf (Rec.Market.readBytes d)).pool).eval =
    .ok funds ∧ funds.toNat = Positions.funds (Rec.Market.readBytes d) := by
  have lend := (limits_of limits).bps.2.2
  rw [lends_is]
  obtain ⟨v, ok, is⟩ := poolFunds_works (t := ⟨0, 0, 0, 0, (Rec.Market.readBytes d).maxFrontBps.toUInt64,
    (Rec.Market.readBytes d).status == STATUS_ACTIVE⟩) (p := (bookOf (Rec.Market.readBytes d)).pool) lend money
  exact ⟨v, ok, is⟩

/-- The credit of a gain can be computed. -/
theorem credit_ok (u : UInt64) : ∃ v, (creditOf (marketAsk.eval d) u).eval = .ok v := by
  obtain ⟨funds, ok, -⟩ := funds_works limits money
  have lend := (limits_of limits).bps.2.2
  obtain ⟨v, is, -⟩ := CreditSafe.credit_works (t := lends d) (p := (bookOf (Rec.Market.readBytes d)).pool) (u := u) ok
    (by
      obtain ⟨w, ok', is⟩ := poolFunds_works (t := lends d) (p := (bookOf (Rec.Market.readBytes d)).pool)
        (by rw [lends_is]; exact lend) money
      cases ok.symm.trans ok'
      exact is)
  exact ⟨v, is⟩

omit limits money

/-! ### The positions -/

/-- What `upToDate` asks of a held position `y`, in the numbers of the market `m`. -/
structure Fine (m : Rec.Market) (y : Position) : Prop where
  mm : y.mm.toNat = Settle.marginNat (termsOf m).toTerms (sideAt (bookOf m) y) (y.long + y.short) (termsOf m).mmBps
  im : y.im.toNat = Settle.marginNat (termsOf m).toTerms (sideAt (bookOf m) y) (y.long + y.short) (termsOf m).imBps
  oneSide : y.long = 0 ∨ y.short = 0
  part : y.long + y.short ≤ (sideAt (bookOf m) y).units
  booked : y.long + y.short = 0 ∨ y.entryK = (sideAt (bookOf m) y).k
  lock : y.lock ≤ y.mm

/-- `upToDate` passes for a fine position whose lock is full where there is free money. -/
theorem upToDate_of {d : ByteArray} (limits : Limits (Rec.Market.readBytes d)) {y : Position} {cap : UInt64}
    (facts : Fine (Rec.Market.readBytes d) y) (full : cap ≠ 0 → y.lock = y.mm) :
    (upToDate (marketAsk.eval d) y cap).eval = .ok () := by
  have limits := limits_of limits
  obtain ⟨mmIs', imIs', oneSide, part, booked, lock⟩ := facts
  have full : cap ≠ 0 → y.lock = y.mm := full
  have z : (0 : UInt64).toNat = 0 := rfl
  -- the side of the position; if it has no units, the program takes zeros
  obtain ⟨s, side, which⟩ : ∃ s, sideOf (marketAsk.eval d) y = s ∧
      ((y.long + y.short = 0 ∧ s = ⟨0, 0, 0⟩) ∨ s = sideAt (bookOf (Rec.Market.readBytes d)) y) := by
    refine ⟨_, rfl, ?_⟩
    unfold sideOf sideAt
    simp only [TradeFill.pick_eq]
    rcases oneSide with e | e
    all_goals simp only [e, ne_eq, not_true_eq_false, ↓reduceIte, UInt64.zero_add, UInt64.add_zero]
    · by_cases f : y.short = 0
      · exact .inl ⟨f, by simp [f]⟩
      · refine .inr ?_
        simp only [f, ↓reduceIte]
        rfl
    · by_cases f : y.long = 0
      · exact .inl ⟨f, by simp [f]⟩
      · refine .inr ?_
        simp only [f, ↓reduceIte]
        rfl
  let t : Impl.Settle.Terms := { mark := (marketAsk.eval d).mark, imBps := (marketAsk.eval d).imBps
                                 mmBps := (marketAsk.eval d).mmBps, minMargin := (marketAsk.eval d).minMargin
                                 lendBps := 0, active := true }
  have small : s.contracts.toNat ≤ 10 ^ 13 ∧ s.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 ∧
      (y.long + y.short).toNat ≤ s.units.toNat := by
    rcases which with ⟨e, rfl⟩ | rfl
    · rw [e]
      exact ⟨Nat.zero_le _, by rw [z, Nat.zero_mul]; exact Nat.zero_le _, Nat.le_refl _⟩
    · refine ⟨?_, ?_, UInt64.le_iff_toNat_le.mp part⟩
      all_goals
        unfold sideAt
        split
      · exact limits.long.2.2.1
      · exact limits.short.2.2.1
      · exact limits.long.2.2.2
      · exact limits.short.2.2.2
  have margins : y.mm.toNat = Settle.marginNat t s (y.long + y.short) t.mmBps ∧
      y.im.toNat = Settle.marginNat t s (y.long + y.short) t.imBps := by
    rcases which with ⟨e, rfl⟩ | rfl
    · have a := mmIs'
      have b := imIs'
      rw [e] at a b ⊢
      unfold Settle.marginNat at a b ⊢
      rw [ite_eq_left rfl] at a b ⊢
      rw [ite_eq_left rfl]
      exact ⟨a, b⟩
    · exact ⟨mmIs', imIs'⟩
  obtain ⟨_, works, -, -⟩ := TradeWorks.setMargins_works (t := t) (s := s) (x := ⟨0, y.long + y.short, 0, 0, 0, 0⟩)
    ⟨limits.bps.1, limits.bps.2.1⟩ limits.minimum small.1 small.2.1 small.2.2
  simp only [Impl.Settle.setMargins, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at works
  obtain ⟨contracts, h1, mm, h2, im, h3, -⟩ := works
  have mmIs := Settle.marginFor_ok (Settle.contractsOf_ok h1) h2
  have imIs := Settle.marginFor_ok (Settle.contractsOf_ok h1) h3
  have fits : y.long.toNat + y.short.toNat < 2 ^ 64 := by
    have a := y.long.toNat_lt
    have b := y.short.toNat_lt
    rcases oneSide with e | e <;> rw [e, z] <;> omega
  simp only [upToDate, Scalar.eval_ok_bind, Scalar.eval_ok_require]
  rw [side]
  refine ⟨_, TradeWorks.add_works fits _, contracts, h1, mm, h2, im, h3, (), ?_, (),
    beq_iff_eq.mpr (UInt64.toNat_inj.mp (margins.1.trans mmIs.symm)), (),
    beq_iff_eq.mpr (UInt64.toNat_inj.mp (margins.2.trans imIs.symm)), (), decide_eq_true lock, ?_⟩
  · rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    rcases which with ⟨e, -⟩ | rfl
    · exact .inl e
    · exact booked
  · split
    · next some => exact (Scalar.eval_ok_require ..).mpr (beq_iff_eq.mpr (full (bne_iff_ne.mp some)))
    · rfl

/-- **An up to date portfolio passes in every market**, with a position there or without. -/
theorem upToDate_works {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (isM : MarketOf c pid dex k) (up : UpToDate c p) {cap : UInt64} (free : cap = (portfolioAt c p).capital) :
    (upToDate (marketAsk.eval (c.acctOrEmpty k).data) (read c p k) cap).eval = .ok () := by
  have n := numbers sane is isM up
  have full : cap ≠ 0 → (read c p k).lock = (read c p k).mm := by
    intro some
    unfold TradeDone.read
    rcases one_record (k := k) sane is with e | ⟨l, e, mem, -⟩
    · rw [e]
    · rw [e]
      exact (up.2.2.resolve_left (free ▸ some)) l mem
  have limits := sane.limits _ isM
  generalize read c p k = y at n full ⊢
  change Numbers (termsOf (Rec.Market.readBytes (c.acctOrEmpty k).data))
    (bookOf (Rec.Market.readBytes (c.acctOrEmpty k).data)) y at n
  change Limits (Rec.Market.readBytes (c.acctOrEmpty k).data) at limits
  generalize (c.acctOrEmpty k).data = d at n limits ⊢
  exact upToDate_of limits ⟨n.now.mm, n.now.im, n.oneSide, n.part, n.now.quiet.booked, n.lock⟩ full

end Percolator.Core.Proofs.TradeLooks
