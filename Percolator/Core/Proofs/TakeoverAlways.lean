import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.TakeoverAllowed
import Percolator.Core.Proofs.MoneyFits

/-! # Sentence 2, the part about the numbers: a takeover that is allowed is never refused -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Hit positionAt)
open Percolator.Core.Audit.TradeText (legsIn)
open Percolator.Core.Impl.TradeFill (Book Position Purse)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf positionOf read purseOf one_record)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)

/-- The margins of one position are small, and the initial one is the larger. -/
theorem small_margins {t : Impl.TradeStep.Terms} {m : Book} {x : Position} (limits : TradeReduces.InLimits t m)
    (n : Numbers t m x) : x.mm.toNat ≤ x.im.toNat ∧ x.im.toNat ≤ 2 ^ 57 := by
  have side : (sideAt m x).contracts.toNat ≤ 10 ^ 13 ∧ (sideAt m x).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
    unfold sideAt
    split
    · exact limits.long.2.2
    · exact limits.short.2.2
  obtain ⟨y, g, -, b⟩ := TradeWorks.setMargins_works (t := t.toTerms) (s := sideAt m x)
    (x := ⟨0, x.long + x.short, 0, 0, 0, 0⟩) ⟨limits.bps.1, limits.bps.2.1⟩ limits.minimum side.1 side.2
    (UInt64.le_iff_toNat_le.mp n.part)
  refine ⟨?_, ?_⟩
  · rw [n.now.mm, n.now.im]
    exact TakeoverRuns.margin_order limits.order
  · rw [n.now.im, ← (Settle.setMargins_ok g).2.2]
    exact b

/-- The sums in the header, as sums over the positions. -/
theorem purse_sums {c : Chain} {p : Pubkey} (sound : SumsExact (c.acctOrEmpty p).data) :
    (purseOf c p).allMm.toNat = ((positions c p).map fun q => q.cachedMm.toNat).sum ∧
    (purseOf c p).allIm.toNat = ((positions c p).map fun q => q.cachedIm.toNat).sum :=
  ⟨sound.2.1.trans (Proofs.PortfolioThen.active_sum (·.cachedMm) _),
    sound.2.2.1.trans (Proofs.PortfolioThen.active_sum (·.cachedIm) _)⟩

/-- So are the sums of a portfolio: it has eight places. -/
theorem small_sums {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (up : UpToDate c p) : (purseOf c p).allMm.toNat ≤ (purseOf c p).allIm.toNat ∧
      (purseOf c p).allIm.toNat ≤ 2 ^ 62 := by
  have each : ∀ l ∈ positions c p, l.cachedMm.toNat ≤ l.cachedIm.toNat ∧ l.cachedIm.toNat ≤ 2 ^ 57 := by
    intro l mem
    have isM := ((sane.2.1 p is).2.2.2 l mem).1
    have here : l ∈ legsIn c p l.market := List.mem_filter.mpr ⟨mem, decide_eq_true rfl⟩
    have e : positionAt c p l.market = l := by
      unfold positionAt
      rcases one_record (k := l.market) sane is with e | ⟨l', e, -, -⟩
      · rw [e] at here
        exact absurd here List.not_mem_nil
      · rw [e, List.mem_singleton] at here
        rw [e, here]
        rfl
    have n := small_margins (limits_of (sane.limits _ isM)) (numbers sane is isM up)
    rw [read_is, e] at n
    exact n
  obtain ⟨a, b⟩ := purse_sums (sane.2.1 p is).1
  have few : (positions c p).length ≤ 8 := by
    unfold positions
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  rw [a, b]
  have : ((positions c p).map fun q => q.cachedMm.toNat).sum ≤ ((positions c p).map fun q => q.cachedIm.toNat).sum ∧
      ((positions c p).map fun q => q.cachedIm.toNat).sum ≤ (positions c p).length * 2 ^ 57 := by
    clear a b few
    revert each
    generalize positions c p = z
    intro each
    induction z with
    | nil => exact ⟨Nat.le_refl _, Nat.zero_le _⟩
    | cons q z ih =>
      have rest := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
      have first := each q List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  omega

/-- `allowed` says yes whenever the lock is short and one of the two reasons holds. -/
theorem allowed_works {p : Purse} {x : Position} {gains : UInt64} (money : p.free.toNat + p.locked.toNat < 2 ^ 64)
    (part : x.lock.toNat ≤ p.locked.toNat) (short : x.lock < x.mm)
    (why : p.free.toNat + p.locked.toNat + gains.toNat < p.allMm.toNat ∨
      p.free.toNat + x.lock.toNat + x.unpaid.toNat < x.mm.toNat * 3 / 5) :
    (Impl.Takeover.allowed p x gains).eval = .ok true := by
  have top : Impl.Settle.most.toNat = 2 ^ 64 - 1 := rfl
  have three : (3 : UInt64).toNat = 3 := rfl
  have five : (5 : UInt64).toNat = 5 := rfl
  have b4 := x.mm.toNat_lt
  obtain ⟨limit, h3⟩ : ∃ v, (mulDivFloor x.mm 3 5).eval = .ok v :=
    ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨by decide, by rw [three, five]; omega, rfl,
      UInt64.toNat_ofNat_of_lt' (by rw [three, five]; change _ < 2 ^ 64; omega)⟩⟩
  have e3 : limit.toNat = x.mm.toNat * 3 / 5 := (mulDivFloor_exact h3).2.2.1
  have e1 := Settle.add_toNat (a := p.free) (b := p.locked) money
  have e2 := Settle.add_toNat (a := p.free) (b := x.lock) (by omega)
  have s1 := Settle.sub_toNat (a := Impl.Settle.most) (b := p.free + p.locked) (by omega)
  have s2 := Settle.sub_toNat (a := Impl.Settle.most) (b := p.free + x.lock) (by omega)
  have l1 := Settle.least_toNat gains (Impl.Settle.most - (p.free + p.locked))
  have l2 := Settle.least_toNat x.unpaid (Impl.Settle.most - (p.free + x.lock))
  have a1 := Settle.add_toNat (a := p.free + p.locked)
    (b := Impl.Settle.least gains (Impl.Settle.most - (p.free + p.locked))) (by omega)
  have a2 := Settle.add_toNat (a := p.free + x.lock)
    (b := Impl.Settle.least x.unpaid (Impl.Settle.most - (p.free + x.lock))) (by omega)
  have b3 := p.allMm.toNat_lt
  simp only [Impl.Takeover.allowed, Impl.Takeover.floorOf, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure]
  refine ⟨_, TradeWorks.add_works money _, _, TradeWorks.add_works (by omega) _, limit, h3, ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨short, why.imp ?_ ?_⟩ <;> intro k <;> rw [UInt64.lt_iff_toNat_lt] <;> omega

/-- An amount that keeps the rule about small pieces is taken. -/
theorem taken_works {held asks need smallest : UInt64} (le : need ≤ held)
    (rule : min asks.toNat need.toNat = need.toNat ∨ (smallest.toNat ≤ min asks.toNat need.toNat ∧
      smallest.toNat ≤ (held.toNat - min asks.toNat need.toNat) / 2)) :
    ∃ qty, (Impl.Takeover.taken held asks need smallest).eval = .ok qty := by
  have e := Settle.least_toNat asks need
  have le' := UInt64.le_iff_toNat_le.mp le
  have s := Settle.sub_toNat (a := held) (b := Impl.Settle.least asks need) (by omega)
  simp only [Impl.Takeover.taken, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_require, Query.Scalar.eval_ok_pure]
  refine ⟨_, (), ?_, rfl⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_div]
  refine rule.imp (fun k => UInt64.toNat_inj.mp (e.trans k)) fun k => ?_
  rw [e, s, e]
  exact k

theorem empty_read : positionOf noPosition = ⟨0, 0, 0, 0, 0, 0, 0⟩ := rfl

/-- The money of a market and two portfolios is in one vault. -/
theorem money_fits {c : Chain} {pid dex vault k a b : Pubkey} (covers : VaultCovers c pid dex vault) (two : a ≠ b)
    (isM : MarketOf c pid dex k) (isA : PortfolioOf c pid dex a) (isB : PortfolioOf c pid dex b) :
    (bookOf (marketAt c k)).pool.crossMarginBuffer.toNat + (bookOf (marketAt c k)).pool.cash.toNat +
      (purseOf c a).free.toNat + (purseOf c a).locked.toNat + (purseOf c b).free.toNat +
      (purseOf c b).locked.toNat < 2 ^ 64 := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have ka : k ≠ a := fun e => sizes (isA.2.1.symm.trans (e ▸ isM.2.1))
  have kb : k ≠ b := fun e => sizes (isB.2.1.symm.trans (e ▸ isM.2.1))
  have := MoneyFits.recorded_fits covers (ks := [k, a, b]) (by simp [ka, kb, two])
  simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Booked.owedBy_market isM,
    Booked.owedBy_portfolio isA, Booked.owedBy_portfolio isB, ite_true] at this
  change (marketAt c k).crossMarginBuffer.toNat + (marketAt c k).realizedPool.toNat + (portfolioAt c a).capital.toNat +
    (portfolioAt c a).totalLockedMm.toNat + (portfolioAt c b).capital.toNat +
    (portfolioAt c b).totalLockedMm.toNat < _
  omega

theorem legs_counted {h : Hit} (sane : Sane h.before h.pid h.dex) (is : PortfolioOf h.before h.pid h.dex h.loser)
    (isM : MarketOf h.before h.pid h.dex h.market) (some : h.x.side ≠ SIDE_FLAT) :
    1 ≤ (bookOf h.m).openLegs.toNat := by
  obtain ⟨-, -, -, count⟩ := sane.1 [h.loser] (by simp) (fun q hq => List.mem_singleton.mp hq ▸ is) _ isM
  rcases one_record (k := h.market) sane is with e | ⟨l, e, -, -⟩
  · refine absurd ?_ some
    unfold Hit.x positionAt
    rw [e]
    rfl
  · have x : h.x = l := by
      unfold Hit.x positionAt
      rw [e]
      rfl
    have mine : (positions h.before h.loser).filter (·.market = h.market) = [l] := e
    simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, mine] at count
    rw [ite_eq_right (x ▸ some)] at count
    exact count

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf TakeoverText.positionAt marketAt portfolioAt

/-- 2, the numbers: the calculation accepts whatever is allowed, if the taker has the money. -/
theorem neverRefused {h : Hit} {vault : Pubkey} (sane : Sane h.before h.pid h.dex)
    (covers : VaultCovers h.before h.pid h.dex vault) (two : h.loser ≠ h.taker)
    (is1 : PortfolioOf h.before h.pid h.dex h.loser) (is2 : PortfolioOf h.before h.pid h.dex h.taker)
    (isM : MarketOf h.before h.pid h.dex h.market) (up1 : UpToDate h.before h.loser) (priced : h.m.markPrice ≠ 0)
    (up2 : UpToDate h.before h.taker) (some : h.x.side ≠ SIDE_FLAT) (short : h.x.lockedMm < h.x.cachedMm)
    (why : let l := portfolioAt h.before h.loser
      TakeoverText.cash l + h.gains h.loser < l.totalMm.toNat ∨
        l.capital.toNat + h.x.lockedMm.toNat + h.x.posPnl.toNat < h.x.cachedMm.toNat * 3 / 5)
    (contract : 0 < h.held)
    (rule : h.qty = h.needed ∨ (h.smallest ≤ h.qty ∧ h.smallest ≤ (h.held - h.qty) / 2))
    (ready : let t := portfolioAt h.before h.taker
      h.y = noPosition ∧ t.totalLockedMm = t.totalMm ∧
        t.totalIm.toNat + h.x.cachedIm.toNat ≤ TakeoverText.cash t)
    (legs : h.m.activeLegs.toNat < 2 ^ 63) {gains other : UInt64}
    (gainsAre : gains.toNat = min (h.gains h.loser) (2 ^ 64 - 1)) :
    ∃ r, (Impl.Takeover.takeOver (termsOf h.m) h.m.liqFeeBps h.asks gains true other (bookOf h.m)
      (read h.before h.loser h.market) (read h.before h.taker h.market)
      (purseOf h.before h.loser) (purseOf h.before h.taker)).eval = .ok r := by
  have tx : Tidy h.x := tidy sane is1 _
  have ex : read h.before h.loser h.market = positionOf h.x := read_is _ _ _
  have ey : read h.before h.taker h.market = ⟨0, 0, 0, 0, 0, 0, 0⟩ :=
    (read_is _ _ _).trans ((congrArg positionOf ready.1).trans empty_read)
  have limits := limits_of (sane.limits _ isM)
  have n := numbers sane is1 isM up1
  have holds := holds_of sane is1 up1 h.market
  have sum1 := small_sums sane is1 up1
  have sum2 := small_sums sane is2 up2
  have money := money_fits covers two isM is1 is2
  have one := legs_counted sane is1 isM some
  obtain ⟨p1, p2, p3⟩ := purse_is h.before h.loser
  obtain ⟨q1, q2, q3⟩ := purse_is h.before h.taker
  have q4 : (purseOf h.before h.taker).allIm = (portfolioAt h.before h.taker).totalIm := by
    unfold TradeDone.purseOf
    rfl
  have fresh : (purseOf h.before h.taker).sum = ⟨0, 0, 0, 0, false⟩ := by
    unfold TradeDone.purseOf
    rfl
  have rate : h.m.liqFeeBps.toNat ≤ 10 ^ 4 := by
    obtain ⟨-, -, -, -, -, -, -, -, ⟨fee, order, -⟩, top, -⟩ := sane.limits _ isM
    exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans fee (UInt64.le_trans order top))
  have mark : 0 < (termsOf h.m).mark := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun e =>
    priced (UInt64.toNat_inj.mp e))
  obtain ⟨sc, su⟩ := side_of tx some h.m
  have units := units_of tx
  have raw : h.x.rawBasis ≠ 0 := fun e => some (tx.empty.mpr e)
  change Numbers (termsOf h.m) (bookOf h.m) _ at n
  rw [ex] at n holds ⊢
  rw [ey]
  have side : (⟨0, (sideAt (bookOf h.m) (positionOf h.x)).contracts, (sideAt (bookOf h.m) (positionOf h.x)).units⟩ :
      Impl.Settle.Side) = h.side := by
    rw [sc, su]
    rfl
  have words : h.held = TradeSides.worth (sideAt (bookOf h.m) (positionOf h.x)).units.toNat
      (sideAt (bookOf h.m) (positionOf h.x)).contracts.toNat
      ((positionOf h.x).long + (positionOf h.x).short).toNat := by
    rw [sc, su, units]
    exact contracts_is _
  refine TakeoverRuns.nobody_is_blocked limits mark rate ?_ n.part n.now
    ⟨⟨holds.lock, holds.mm, holds.im⟩, ⟨by omega, sum1.2⟩, holds.fresh⟩ (words ▸ contract) ?_ ?_ fresh ?_ sum2 ?_ money
    ⟨one, legs⟩
  · -- one side has units, the other has none
    intro e
    rcases n.oneSide with z | z
    · have w : (positionOf h.x).short = 0 := e ▸ z
      rw [z, w] at units
      exact raw units.symm
    · have w : (positionOf h.x).long = 0 := e.symm ▸ z
      rw [z, w] at units
      exact raw units.symm
  · refine allowed_works (by omega) holds.lock short ?_
    rw [p1, p2, p3]
    refine why.imp (fun k => ?_) id
    unfold TakeoverText.cash at k
    have := (portfolioAt h.before h.loser).totalMm.toNat_lt
    omega
  · intro s held smallest need h1 h2 h3
    have es : s = h.side := side
    rw [es] at h1 h2 h3
    rw [units] at h1
    obtain ⟨w1, w2, w3⟩ := words_of h1 h2 h3
    refine taken_works ?_ ?_
    · rw [UInt64.le_iff_toNat_le]
      rcases TakeoverPiece.needed_ok h3 with e | ⟨_, -, -, -, k⟩
      · rw [e]
        exact Nat.le_refl _
      · omega
    · have w4 : h.qty = min h.asks.toNat need.toNat := by
        unfold Hit.qty
        rw [w3]
      rw [w1, w2, w3, w4] at rule
      exact rule
  · rw [q2, q3]
    exact ready.2.1
  · rw [q1, q2, q4]
    exact ready.2.2

end Percolator.Core.Proofs.TakeoverDone
