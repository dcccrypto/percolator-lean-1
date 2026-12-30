import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.FundingArith
import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.TradeSentences
import Percolator.Core.Proofs.MarginBound

/-!
# Sentence 11 of the trade, from `Done`: nothing else changes, and `Sane` is true again
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl (Settle.Side Settle.Pool Settle.Trader TradeStep.Terms)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole)
open Percolator.Core.Proofs.TradeEffects (hasUnits)

/-! ### The market's money -/

/-- What a booking leaves of the lent insurance: nothing is made or lost between insurance and loan, a loan exists only
    while the pool is empty, and the loan does not grow. -/
structure Kept11 (p p' : Impl.Settle.Pool) : Prop where
  total : p'.insurance.toNat + p'.lent.toNat = p.insurance.toNat + p.lent.toNat
  empty : (p.cash = 0 ∨ p.lent = 0) → (p'.cash = 0 ∨ p'.lent = 0)

theorem Kept11.trans {p q r : Impl.Settle.Pool} (a : Kept11 p q) (b : Kept11 q r) : Kept11 p r :=
  ⟨b.total.trans a.total, fun h => b.empty (a.empty h)⟩

private theorem zero_of {x : UInt64} (h : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp h

theorem collect_kept {p p' : Impl.Settle.Pool} {money : UInt64} (h : (Impl.Settle.collect p money).eval = .ok p') :
    Kept11 p p' ∧ p'.lent.toNat ≤ p.lent.toNat := by
  simp only [Impl.Settle.collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨insurance, h1, cash, h2, rfl⟩ := h
  have e1 := (checkedAdd_exact h1).2.2
  have e2 := (checkedAdd_exact h2).2.2
  have least_ := Proofs.Settle.least_toNat money p.lent
  have s1 := Proofs.Settle.sub_toNat (a := p.lent) (b := Impl.Settle.least money p.lent) (by omega)
  have s2 := Proofs.Settle.sub_toNat (a := money) (b := Impl.Settle.least money p.lent) (by omega)
  refine ⟨⟨by dsimp only; omega, fun empty => ?_⟩, by dsimp only; omega⟩
  dsimp only
  by_cases all : money.toNat ≤ p.lent.toNat
  · rcases empty with z | z
    · refine .inl (zero_of ?_)
      have : p.cash.toNat = 0 := by rw [z]; rfl
      omega
    · refine .inr (zero_of ?_)
      have : p.lent.toNat = 0 := by rw [z]; rfl
      omega
  · exact .inr (zero_of (by omega))

theorem book_kept {k : UInt64} {p p' : Impl.Settle.Pool} {x x' : Impl.Settle.Trader} {debt : UInt64}
    (h : (Impl.TradeBook.book k p x).eval = .ok (p', x', debt)) :
    Kept11 p p' ∧ p'.lent.toNat ≤ p.lent.toNat := by
  simp only [Impl.TradeBook.book, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -, -⟩ := h
  simp only [Impl.Settle.settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h1
  obtain ⟨_, -, _, -, owed, -, q, h3, h1⟩ := h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, -, -⟩ := h1
  have a := collect_kept h3
  have b := collect_kept h2
  have a' : Kept11 p q := ⟨a.1.total, a.1.empty⟩
  exact ⟨a'.trans b.1, Nat.le_trans b.2 a.2⟩

/-- Paying gains: insurance may be lent, up to the market's share of all insurance. -/
theorem payGains_kept {t : Impl.Settle.Terms} {p : Impl.Settle.Pool} {x : Impl.Settle.Trader}
    {r : Impl.Settle.Pool × Impl.Settle.Trader} (h : (Impl.Settle.payGains false t p x).eval = .ok r) :
    Kept11 p r.1 ∧ r.1.lent.toNat ≤
      max p.lent.toNat ((p.insurance.toNat + p.lent.toNat) * t.lendBps.toNat / 10000) := by
  obtain ⟨limit, funds, paid, l1, l2, l3, l4, l5, -, l7⟩ := (Proofs.TradeBook.payGains_iff ..).mp h
  subst l7
  rw [Proofs.Settle.payable_full] at l3
  have share := (bpsFloor_exact l1).2.1
  have back := Proofs.TradeBook.backing_toNat p
  have most : limit.toNat ≤ (p.insurance.toNat + p.lent.toNat) * t.lendBps.toNat / 10000 := by
    rw [share]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  have covered : paid.toNat ≤ funds.toNat := by
    by_cases can : (t.active && decide (p.owed ≤ funds)) = true
    · have c := can
      rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at c
      omega
    · rw [ite_eq_right can] at l3
      rw [l3]
      exact Nat.zero_le _
  have least_ := Proofs.Settle.least_toNat paid p.cash
  have s1 := Proofs.Settle.sub_toNat (a := paid) (b := Impl.Settle.least paid p.cash) (by omega)
  have s2 := Proofs.Settle.sub_toNat (a := p.cash) (b := Impl.Settle.least paid p.cash) (by omega)
  have s3 := Proofs.Settle.sub_toNat (a := p.insurance) (b := paid - Impl.Settle.least paid p.cash) (by omega)
  have bound := p.insurance.toNat_lt
  have bound2 := p.lent.toNat_lt
  have lim := limit.toNat_lt
  have s4 := Proofs.Settle.add_toNat (a := p.lent) (b := paid - Impl.Settle.least paid p.cash) (by omega)
  unfold Proofs.TradeBook.pays
  refine ⟨⟨by dsimp only; omega, fun empty => ?_⟩, by dsimp only; omega⟩
  dsimp only
  by_cases all : paid.toNat ≤ p.cash.toNat
  · rcases empty with z | z
    · refine .inl (zero_of ?_)
      have : p.cash.toNat = 0 := by rw [z]; rfl
      omega
    · refine .inr (zero_of ?_)
      have : p.lent.toNat = 0 := by rw [z]; rfl
      omega
  · exact .inl (zero_of (by omega))

theorem bookBoth_kept {t : Impl.Settle.Terms} {kA kB : UInt64} {p p' : Impl.Settle.Pool}
    {a b a' b' : Impl.Settle.Trader} {dA dB : UInt64}
    (h : (Impl.TradeBook.bookBoth t kA kB p a b).eval = .ok (p', a', b', dA, dB)) :
    Kept11 p p' ∧ p'.lent.toNat ≤
      max p.lent.toNat ((p.insurance.toNat + p.lent.toNat) * t.lendBps.toNat / 10000) := by
  simp only [Impl.TradeBook.bookBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, a1, d1⟩, h1, ⟨p2, b1, d2⟩, h2, ⟨p3, a2, b2⟩, h3, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have x := book_kept h1
  have y := book_kept h2
  simp only [Impl.TradeBook.payBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h3
  obtain ⟨gains, -, ⟨q, z⟩, h4, _, -, _, -, h3⟩ := h3
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, -⟩ := h3
  have c := payGains_kept h4
  have before := x.1.trans y.1
  refine ⟨before.trans c.1, ?_⟩
  have total := before.total
  have le := c.2
  dsimp only at le
  rw [total] at le
  have l1 := x.2
  have l2 := y.2
  have l0 : p2.lent.toNat ≤ p.lent.toNat := Nat.le_trans l2 l1
  exact Nat.le_trans le (Nat.max_le.mpr ⟨Nat.le_trans l0 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)

/-! ### The contracts of the two sides -/

/-- A move never splits a contract into more units than before. -/
theorem move_share {s s' : Impl.Settle.Side} {had held removes adds taken added : UInt64}
    (cut : s.contracts ≤ s.units) (hadLe : had ≤ s.units)
    (heldIs : held.toNat = Proofs.TradeSides.worth s.units.toNat s.contracts.toNat had.toNat)
    (le : removes ≤ held) (h : (Impl.TradeSides.move s had held removes adds).eval = .ok (s', taken, added))
    (kept : ShareKept s.contracts.toNat s.units.toNat) : ShareKept s'.contracts.toNat s'.units.toNat := by
  have moved := Proofs.TradeSides.move_ok cut hadLe heldIs le h
  have cs := moved.contracts
  have us := moved.units
  have en := moved.enough
  have c' := UInt64.le_iff_toNat_le.mp cut
  have r' := UInt64.le_iff_toNat_le.mp le
  have h' := UInt64.le_iff_toNat_le.mp hadLe
  unfold ShareKept UNITS_PER_CONTRACT at kept ⊢
  by_cases full : s.contracts = s.units
  · have u := (moved.uncut full).1
    have := congrArg UInt64.toNat u
    omega
  have lt : s.contracts.toNat < s.units.toNat :=
    Nat.lt_of_le_of_ne c' fun e => full (UInt64.toNat_inj.mp e)
  have heldC : held.toNat ≤ s.contracts.toNat := by
    rw [heldIs, Proofs.TradeSides.worth, ite_eq_right (by omega)]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h')
  simp only [Impl.TradeSides.move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    Scalar.eval_ite] at h
  obtain ⟨a, ha, t, ht, contracts, -, units, -, -, -, h⟩ := h
  have pair := Prod.mk.inj (Prod.mk.inj h).2
  rw [pair.2] at ha
  rw [pair.1] at ht
  by_cases zero : s.contracts.toNat = 0
  · have none : adds.toNat = 0 := by
      refine Classical.byContradiction fun no => ?_
      have d : decide (adds = 0 ∨ s.units = s.contracts) = false :=
        decide_eq_false fun x => x.elim (fun e => no (by rw [e]; rfl)) fun e => full e.symm
      rw [d] at ha
      have := (mulDivFloor_exact ha).1
      omega
    exact .inl (by omega)
  have floor : added.toNat * s.contracts.toNat ≤ adds.toNat * s.units.toNat := by
    by_cases d : adds = 0 ∨ s.units = s.contracts
    · rw [decide_eq_true d] at ha
      have e : adds = added := Except.ok.inj ha
      rcases d with d | d
      · have z : added.toNat = 0 := by rw [← e, d]; rfl
        rw [z, Nat.zero_mul]
        exact Nat.zero_le _
      · exact absurd d.symm full
    · rw [decide_eq_false d] at ha
      obtain ⟨-, -, -, q, -⟩ := mulDivFloor_exact ha
      exact q
  have ceil : removes.toNat * s.units.toNat ≤ taken.toNat * s.contracts.toNat := by
    by_cases d : removes = held
    · rw [decide_eq_true d] at ht
      have e : had = taken := Except.ok.inj ht
      have q : removes.toNat = had.toNat * s.contracts.toNat / s.units.toNat := by
        rw [d, heldIs, Proofs.TradeSides.worth, ite_eq_right (by omega)]
      rw [q, ← e]
      exact Nat.div_mul_le_self _ _
    · rw [decide_eq_false d] at ht
      obtain ⟨-, -, -, q, -⟩ := mulDivCeil_exact ht
      exact q
  have key : s'.units.toNat * s.contracts.toNat ≤ s.units.toNat * s'.contracts.toNat := by
    have m1 := congrArg (· * s.contracts.toNat) us
    have m2 := congrArg (s.units.toNat * ·) cs
    rw [Nat.add_mul, Nat.add_mul] at m1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm s.units.toNat removes.toNat,
      Nat.mul_comm s.units.toNat adds.toNat] at m2
    omega
  refine .inr (Nat.le_of_mul_le_mul_right (c := s.contracts.toNat) ?_ (by omega))
  have := Nat.mul_le_mul_right s'.contracts.toNat (kept.resolve_left zero)
  calc s'.units.toNat * s.contracts.toNat ≤ s.units.toNat * s'.contracts.toNat := key
    _ ≤ 1000 * s.contracts.toNat * s'.contracts.toNat := this
    _ = 1000 * s'.contracts.toNat * s.contracts.toNat := by grind

/-! ### The market after one fill -/

theorem held_le_contracts {U C u : Nat} (cut : C ≤ U) (le : u ≤ U) : Proofs.TradeSides.worth U C u ≤ C := by
  unfold Proofs.TradeSides.worth
  split
  · omega
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ le)

/-- A fill keeps the limits of its market. -/
theorem limits_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) {m' : Book} {a' b' : Position} {ta tb : Tally}
    (run : (fill (termsOf (f.m d.before)) ⟨UInt64.ofNat f.qty, UInt64.ofNat f.price⟩ d.before.slot
      (bookOf (f.m d.before)) (read d.before f.buyer f.market) (read d.before f.seller f.market)).eval =
          .ok (m', (a', ta), (b', tb))) :
    (Limits (marketWith (f.m d.before) m') ∧ m'.premiumSlot.toNat ≤ d.before.slot.toNat) ∧
    (marketWith (f.m d.before) m').insurance.toNat + (marketWith (f.m d.before) m').insFronted.toNat =
      (f.m d.before).insurance.toNat + (f.m d.before).insFronted.toNat ∧
    (marketWith (f.m d.before) m').insFronted.toNat ≤ max (f.m d.before).insFronted.toNat
      (((f.m d.before).insurance.toNat + (f.m d.before).insFronted.toNat) * (f.m d.before).maxFrontBps.toNat /
        BPS_DEN.toNat) := by
  have so := sound done sane mem
  have header := done.header f mem
  have isM := (done.markets f mem).1
  have limits := sane.limits f.market isM
  have market : marketAt d.before f.market = f.m d.before := rfl
  have past := sane.premiumPast f.market isM
  rw [market] at limits past
  obtain ⟨balanced, oiL, oiS, cutL, cutS, -, -, notional, mmim, imb, fee, front, minm, move_, price_, premiumTop,
      owedTop,
    -, -, share, auth, numbered, lend1, lend2, ratio⟩ := limits
  have filled := Proofs.TradeFill.fill_ok run
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, book, mvL, mvS,
    paid, -, prem, cap, -, -, -, -, -, -, -, -⟩ := filled.parts
  obtain ⟨closes, opens, -, isCloses, isOpens, longs, shorts, -⟩ := Proofs.TradeEffects.moves run so
  have so1 := so.cut.1
  have so2 := so.cut.2
  have cut1 := UInt64.le_iff_toNat_le.mp so1
  have cut2 := UInt64.le_iff_toNat_le.mp so2
  have within1 := so.within.1
  have within2 := so.within.2
  have movedL := Proofs.TradeSides.move_ok so1 (UInt64.le_iff_toNat_le.mpr (by omega)) hl
    (Proofs.TradeMoney.takenOff_ok (UInt64.ofNat f.qty) heldShort heldLong false).2.1 mvL
  have movedS := Proofs.TradeSides.move_ok so2 (UInt64.le_iff_toNat_le.mpr (by omega)) hs
    (Proofs.TradeMoney.takenOff_ok (UInt64.ofNat f.qty) heldShort heldLong true).2.1 mvS
  have heldS : Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).short (read d.before f.seller f.market).short ≥ 0 :=
    Nat.zero_le _
  clear heldS
  have eS : Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).short (read d.before f.buyer f.market).short =
      heldShort.toNat := hs.symm
  have eL : Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).long (read d.before f.seller f.market).long =
      heldLong.toNat := hl.symm
  rw [eS, eL] at isCloses isOpens
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  obtain ⟨sc, so_, whole⟩ := Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) heldShort heldLong
  dsimp only at sc so_ whole isCloses isOpens longs shorts cap paid
  have opensIs : (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).opens.toNat = opens := by omega
  have longs' : m'.long.contracts.toNat + closes = (f.m d.before).oiLong.toNat + opens := longs
  have shorts' : m'.short.contracts.toNat + closes = (f.m d.before).oiShort.toNat + opens := shorts
  have heldSle : heldShort.toNat ≤ (f.m d.before).oiShort.toNat := by
    rw [hs]
    exact held_le_contracts cut2 (by omega)
  have heldLle : heldLong.toNat ≤ (f.m d.before).oiLong.toNat := by
    rw [hl]
    exact held_le_contracts cut1 (by omega)
  have maxOi : MAX_OI.toNat = 10 ^ 13 := by decide
  have pos : POS_SCALE.toNat = 1000000 := by decide
  have oiL' := UInt64.le_iff_toNat_le.mp oiL
  have oiS' := UInt64.le_iff_toNat_le.mp oiS
  have after : m'.long.contracts.toNat ≤ 10 ^ 13 ∧ m'.short.contracts.toNat ≤ 10 ^ 13 ∧
      max m'.long.contracts.toNat m'.short.contracts.toNat * (f.m d.before).markPrice.toNat ≤
        MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := by
    rcases cap with none | ⟨-, -, c1, c2, value⟩
    · have z0 : opens = 0 := by
        rw [← opensIs, none]
        rfl
      refine ⟨by omega, by omega, Nat.le_trans (Nat.mul_le_mul_right _ ?_) notional⟩
      omega
    · have c1' := UInt64.le_iff_toNat_le.mp c1
      have c2' := UInt64.le_iff_toNat_le.mp c2
      refine ⟨by omega, by omega, ?_⟩
      have e : (termsOf (f.m d.before)).mark = (f.m d.before).markPrice := rfl
      rw [e] at value
      generalize max m'.long.contracts.toNat m'.short.contracts.toNat * (f.m d.before).markPrice.toNat = v at value ⊢
      simp only [Proofs.Settle.ceilDiv_eq] at value
      rw [pos] at value ⊢
      omega
  have notZero : (f.m d.before).markPrice ≠ 0 := fun z => by
    have h0 := header.market.1
    change 0 < (marketAt d.before f.market).markPrice at h0
    change (marketAt d.before f.market).markPrice = 0 at z
    rw [z] at h0
    exact absurd h0 (by decide)
  have within : FundingArith.Bounded (marketWith (f.m d.before) m') ∧
      m'.premiumSlot.toNat ≤ d.before.slot.toNat := by
    by_cases still : ¬ Proofs.TradeFill.Moves (termsOf (f.m d.before))
        (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong)
    · have a1 := prem.premium
      have a2 := prem.since
      have a3 := prem.owed
      rw [ite_eq_right still] at a1 a2 a3
      have kept : marketWith (f.m d.before) m' = { marketWith (f.m d.before) m' with
          premiumEwma := (f.m d.before).premiumEwma, premiumSlot := (f.m d.before).premiumSlot
          fundingOwed := (f.m d.before).fundingOwed } := by
        change _ = { marketWith (f.m d.before) m' with
          premiumEwma := (bookOf (f.m d.before)).premium, premiumSlot := (bookOf (f.m d.before)).premiumSlot
          fundingOwed := (bookOf (f.m d.before)).fundingOwed }
        rw [← a1, ← a2, ← a3]
        rfl
      refine ⟨?_, by rw [a2]; exact past⟩
      rw [kept]
      exact ⟨premiumTop, owedTop⟩
    have moves := Decidable.not_not.mp still
    have maxPrice : MAX_PRICE.toNat = 10 ^ 12 := by decide
    have mv : (f.m d.before).maxMoveBps.toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp move_
    have largest := FundingArith.top_le (f.m d.before) mv
    have topIs : (termsOf (f.m d.before)).premTop.toNat = Funding.top (f.m d.before) := FundingArith.top_toNat ..
    have mk : (termsOf (f.m d.before)).mark.toNat ≤ 10 ^ 12 := by
      have := UInt64.le_iff_toNat_le.mp price_
      rw [maxPrice] at this
      exact this
    have pr : (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark).toNat ≤ 10 ^ 12 := by
      rw [Proofs.TradeFill.pick_eq]
      split
      · exact mk
      · have := header.sizes.2
        rw [maxPrice] at this
        rw [UInt64.toNat_ofNat']
        exact Nat.le_trans (Nat.mod_le _ _) this
    have some : (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).over.toNat +
        (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).opens.toNat ≠ 0 := fun none =>
      moves.1 (UInt64.toNat_inj.mp (by rw [Settle.add_toNat (by omega), none]; rfl))
    have faded := FundingArith.stored_int (f.m d.before) d.before.slot
    have small := Nat.le_trans (FundingArith.premiumAt_abs (f.m d.before) d.before.slot.toNat) premiumTop
    change ((Proofs.TradeFill.faded (termsOf (f.m d.before)) d.before.slot (bookOf (f.m d.before))).toNat : Int) -
      PREM_ZERO.toNat = _ at faded
    -- after the new contracts took their share of it
    have faded := FundingArith.thinned_int (o := (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).opens)
      (c := Impl.Settle.greatest m'.long.contracts m'.short.contracts) faded (by omega) (by omega)
    have small := Nat.le_trans (FundingArith.thinned_abs _
      (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).opens.toNat
      (Impl.Settle.greatest m'.long.contracts m'.short.contracts).toNat) small
    change ((Proofs.TradeFill.start (termsOf (f.m d.before)) d.before.slot (bookOf (f.m d.before)) _ _).toNat : Int) -
      PREM_ZERO.toNat = _ at faded
    have zero : PREM_ZERO.toNat = 4611686018427387904 := by decide
    have full : PREM_FULL.toNat = 1000000000000 := rfl
    have moved := paid.moves (by omega) pr mk (by omega) (by omega) some
    have between := moved.between
    have near : Proofs.TradeStep.distance (termsOf (f.m d.before))
        (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark) ≤
        Funding.top (f.m d.before) := by
      have cut : (termsOf (f.m d.before)).premTop.toNat / 1000000 * 1000000 ≤
          (termsOf (f.m d.before)).premTop.toNat := Nat.div_mul_le_self _ _
      unfold Proofs.TradeStep.distance
      exact Nat.le_trans (Nat.mul_le_mul_right 1000000 (Nat.min_le_right _ _)) (by omega)
    unfold Proofs.TradeStep.target at between
    have a1 := prem.premium
    have a2 := prem.since
    have a3 := prem.owed
    rw [ite_eq_left moves] at a1 a2 a3
    refine ⟨⟨?_, ?_⟩, by rw [a2]; exact Nat.le_refl _⟩
    · change ((m'.premium.toNat : Int) - PREM_ZERO.toNat).natAbs ≤ Funding.top (f.m d.before)
      rw [a1]
      split at between <;> omega
    · change ((m'.fundingOwed.toNat : Int) - PREM_ZERO.toNat).natAbs ≤ Funding.top (f.m d.before) *
        (SLOTS_PER_8H.toNat * 10 + min (SLOTS_PER_8H.toNat * 10)
          (m'.premiumSlot.toNat - (f.m d.before).lastOracleSlot.toNat))
      rw [a3, a2]
      unfold Proofs.TradeFill.owedNow
      split
      · rw [Int.sub_self]
        exact Nat.zero_le _
      have last := FundingArith.owedAt_int (f.m d.before) d.before.slot mv ⟨premiumTop, owedTop⟩
      change (((Impl.Funding.owedAt (termsOf (f.m d.before)).premSpeed (bookOf (f.m d.before)).premium
        (bookOf (f.m d.before)).premiumSlot (bookOf (f.m d.before)).fundingOwed (termsOf (f.m d.before)).lastSlot
        d.before.slot).toNat : Int) - PREM_ZERO.toNat) = _ at last
      rw [last]
      exact FundingArith.owedAt_bound (f.m d.before) _ ⟨premiumTop, owedTop⟩ past
  have shareAfter : (f.m d.before).status = STATUS_ACTIVE →
      ShareKept m'.long.contracts.toNat m'.long.units.toNat ∧
        ShareKept m'.short.contracts.toNat m'.short.units.toNat := fun active =>
    ⟨move_share so1 (UInt64.le_iff_toNat_le.mpr (by omega)) hl
        (Proofs.TradeMoney.takenOff_ok (UInt64.ofNat f.qty) heldShort heldLong false).2.1 mvL (share active).1,
      move_share so2 (UInt64.le_iff_toNat_le.mpr (by omega)) hs
        (Proofs.TradeMoney.takenOff_ok (UInt64.ofNat f.qty) heldShort heldLong true).2.1 mvS (share active).2⟩
  have kept := bookBoth_kept book
  have lendBps : (termsOf (f.m d.before)).toTerms.lendBps.toNat = (f.m d.before).maxFrontBps.toNat :=
    UInt16.toNat_toUInt64 _
  have total : m'.pool.insurance.toNat + m'.pool.lent.toNat =
      (f.m d.before).insurance.toNat + (f.m d.before).insFronted.toNat := kept.1.total
  have most : m'.pool.lent.toNat ≤ max (f.m d.before).insFronted.toNat
      (((f.m d.before).insurance.toNat + (f.m d.before).insFronted.toNat) * (f.m d.before).maxFrontBps.toNat /
        BPS_DEN.toNat) := by
    have := kept.2
    rw [lendBps] at this
    exact this
  have lendingAfter : Lending (marketWith (f.m d.before) m') := by
    refine ⟨kept.1.empty lend1, fun none => ?_, ratio⟩
    have l0 := lend2 none
    have b0 : (f.m d.before).maxFrontBps.toNat = 0 := by
      change (f.m d.before).maxFrontBps = 0 at none
      rw [none]
      rfl
    have l1 : (f.m d.before).insFronted.toNat = 0 := by rw [l0]; rfl
    rw [l1, b0, Nat.mul_zero, Nat.zero_div] at most
    exact UInt64.toNat_inj.mp (show m'.pool.lent.toNat = 0 by omega)
  refine ⟨⟨⟨fun active => ?_, UInt64.le_iff_toNat_le.mpr (show m'.long.contracts.toNat ≤ MAX_OI.toNat by omega),
    UInt64.le_iff_toNat_le.mpr (show m'.short.contracts.toNat ≤ MAX_OI.toNat by omega), movedL.less, movedS.less,
    movedL.small, movedS.small, after.2.2, mmim, imb, fee, front, minm, move_, price_, within.1.1, within.1.2,
    fun z0 => absurd z0 notZero, fun resolved => ?_, shareAfter, auth, numbered, lendingAfter⟩, within.2⟩,
    total, most⟩
  · have e := balanced active
    refine UInt64.toNat_inj.mp (show m'.long.contracts.toNat = m'.short.contracts.toNat from ?_)
    have := congrArg UInt64.toNat e
    omega
  · have r : (f.m d.before).status = STATUS_RESOLVED := resolved
    rcases header.market.2 with a | a
    · change (f.m d.before).status = STATUS_ACTIVE at a
      rw [a] at r
      exact absurd r (by decide)
    · change (f.m d.before).status = STATUS_WINDDOWN at a
      rw [a] at r
      exact absurd r (by decide)

/-! ### Which accounts are markets and portfolios -/

/-- A traded market's account stays a market account, with the same key numbers. -/
theorem traded_account {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {f : Fill} (mem : f ∈ d.fills) :
    SameAccount d.before d.after f.market ∧ ∃ m', marketAt d.after f.market = marketWith (f.m d.before) m' := by
  obtain ⟨_, _, rs, a, b, -, -, calc_, written⟩ := done.calculation
  simp only [whole, Scalar.eval_ok_bind] at calc_
  obtain ⟨-, -, _, -, _, -, run⟩ := calc_
  have e : rs.map (·.1) = d.fills.map (offerOf d) := (Proofs.TradeBatch.batch_iff.mp run).1
  obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp mem
  have len : rs.length = d.fills.length := by simpa using congrArg List.length e
  have pair : (f, rs[n]) ∈ d.fills.zip rs := by
    refine List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, ?_⟩
    rw [List.getElem_zip, at_]
  exact ⟨(written.markets _ pair).1, _, (written.markets _ pair).2⟩

/-- What one of the two records was and is. -/
theorem trader_of {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {p : Pubkey} (is : p = d.a ∨ p = d.b) :
    SameAccount d.before d.after p ∧ OnlySums (portfolioAt d.before p) (portfolioAt d.after p) ∧
    (∀ k, k ∉ d.fills.map (·.market) → legsIn d.after p k = legsIn d.before p k) ∧
    (∀ j < 8, (positionIn (d.after.acctOrEmpty p).data j).active = 0 →
      positionIn (d.after.acctOrEmpty p).data j = noPosition) ∧ SumsExact (d.after.acctOrEmpty p).data ∧
    PortfolioOf d.before d.pid d.dex p := by
  obtain ⟨_, _, rs, a, b, -, -, -, written⟩ := done.calculation
  have of (w : Purse) (ys : List Position) (t : Trader d p w ys) (rec_ : PortfolioOf d.before d.pid d.dex p) :
      SameAccount d.before d.after p ∧ OnlySums (portfolioAt d.before p) (portfolioAt d.after p) ∧
      (∀ k, k ∉ d.fills.map (·.market) → legsIn d.after p k = legsIn d.before p k) ∧
      (∀ j < 8, (positionIn (d.after.acctOrEmpty p).data j).active = 0 →
        positionIn (d.after.acctOrEmpty p).data j = noPosition) ∧ SumsExact (d.after.acctOrEmpty p).data ∧
      PortfolioOf d.before d.pid d.dex p := by
    refine ⟨t.account, ?_, t.others, t.sound.1, t.sound.2, rec_⟩
    unfold OnlySums
    rw [t.header]
  rcases is with rfl | rfl
  · exact of _ _ written.first done.records.1
  · exact of _ _ written.second done.records.2

theorem stranger_of {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {k : Pubkey}
    (a : k ≠ d.a) (b : k ≠ d.b) (m : k ∉ d.fills.map (·.market)) :
    d.after.acctOrEmpty k = d.before.acctOrEmpty k ∨
      ((d.before.acctOrEmpty k).owner ≠ d.pid ∧
        ∀ dex, ¬ MarketOf d.after d.pid dex k ∧ ¬ PortfolioOf d.after d.pid dex k) := by
  obtain ⟨_, _, rs, pa, pb, -, -, -, written⟩ := done.calculation
  by_cases other : k ∈ matcher
  · exact .inr ⟨(written.stranger k other).1, not_record_of_answer (written.stranger k other).2 d.pid⟩
  refine .inl (written.only k fun h => ?_)
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_cons.mp h with h | h
    · exact a h
    rcases List.mem_cons.mp h with h | h
    · exact b h
    exact other h
  · exact m h

/-- Records stay records of the same kind, in the same DEX, and markets keep their number and status. -/
theorem kinds_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (k : Pubkey) :
    (MarketOf d.after d.pid d.dex k ↔ MarketOf d.before d.pid d.dex k) ∧
    (PortfolioOf d.after d.pid d.dex k ↔ PortfolioOf d.before d.pid d.dex k) ∧
    (MarketOf d.before d.pid d.dex k ∨ PortfolioOf d.before d.pid d.dex k →
      (d.after.acctOrEmpty k).lamports = (d.before.acctOrEmpty k).lamports) ∧
    (MarketOf d.before d.pid d.dex k → (marketAt d.after k).marketId = (marketAt d.before k).marketId ∧
      (marketAt d.after k).status = (marketAt d.before k).status) := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    have isM := (done.markets f mem).1
    obtain ⟨same, m', now⟩ := traded_account done mem
    have after : MarketOf d.after d.pid d.dex f.market := by
      refine ⟨same.1.trans isM.1, same.2.2.1.trans isM.2.1, same.2.2.2.trans isM.2.2.1, ?_⟩
      rw [now]
      exact isM.2.2.2
    have noB : ¬ PortfolioOf d.before d.pid d.dex f.market := fun h => sizes (h.2.1.symm.trans isM.2.1)
    have noA : ¬ PortfolioOf d.after d.pid d.dex f.market := fun h => sizes (h.2.1.symm.trans after.2.1)
    refine ⟨⟨fun _ => isM, fun _ => after⟩, ⟨fun h => absurd h noA, fun h => absurd h noB⟩, fun _ => same.2.1,
      fun _ => ?_⟩
    rw [now]
    exact ⟨rfl, rfl⟩
  by_cases two : k = d.a ∨ k = d.b
  · obtain ⟨same, sums, -, -, -, isP⟩ := trader_of done two
    have dex : (portfolioAt d.after k).dex = (portfolioAt d.before k).dex := by
      unfold OnlySums at sums
      rw [sums]
    have after : PortfolioOf d.after d.pid d.dex k :=
      ⟨same.1.trans isP.1, same.2.2.1.trans isP.2.1, same.2.2.2.trans isP.2.2.1, dex.trans isP.2.2.2⟩
    have noB : ¬ MarketOf d.before d.pid d.dex k := fun h => sizes (isP.2.1.symm.trans h.2.1)
    have noA : ¬ MarketOf d.after d.pid d.dex k := fun h => sizes (after.2.1.symm.trans h.2.1)
    exact ⟨⟨fun h => absurd h noA, fun h => absurd h noB⟩, ⟨fun _ => isP, fun _ => after⟩, fun _ => same.2.1,
      fun h => absurd h noB⟩
  have ne : k ≠ d.a ∧ k ≠ d.b := ⟨fun h => two (.inl h), fun h => two (.inr h)⟩
  rcases stranger_of done ne.1 ne.2 traded with same | ⟨o1, o2⟩
  · have m : marketAt d.after k = marketAt d.before k := by unfold marketAt; rw [same]
    have p : portfolioAt d.after k = portfolioAt d.before k := by unfold portfolioAt; rw [same]
    refine ⟨?_, ?_, fun _ => by rw [same], fun _ => by rw [m]; exact ⟨rfl, rfl⟩⟩
    · unfold MarketOf
      rw [same, m]
    · unfold PortfolioOf
      rw [same, p]
  · exact ⟨⟨fun h => absurd h (o2 _).1, fun h => absurd h.1 o1⟩, ⟨fun h => absurd h (o2 _).2, fun h => absurd h.1 o1⟩,
      fun h => absurd (h.elim (·.1) (·.1)) o1, fun h => absurd h.1 o1⟩

/-- The trade does not change an account that is a DEX afterwards: it writes only markets and portfolios. -/
theorem dex_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {k : Pubkey}
    (isDex : DexOf d.after d.pid k) : d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
  have no {n : Nat} (size : (d.after.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Dex.size.toNat) : False :=
    other (size.symm.trans isDex.2.1)
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    have isM := (done.markets f mem).1
    exact (no ((traded_account done mem).1.2.2.1.trans isM.2.1) (by decide)).elim
  by_cases two : k = d.a ∨ k = d.b
  · obtain ⟨same, -, -, -, -, isP⟩ := trader_of done two
    exact (no (same.2.2.1.trans isP.2.1) (by decide)).elim
  have ne : k ≠ d.a ∧ k ≠ d.b := ⟨fun h => two (.inl h), fun h => two (.inr h)⟩
  obtain ⟨_, _, _, _, _, -, -, -, written⟩ := done.calculation
  by_cases other : k ∈ matcher
  · exact absurd ((written.stranger k other).2.symm.trans isDex.2.2) (by decide)
  refine written.only k fun h => ?_
  simp only [List.cons_append, List.mem_cons, List.mem_append] at h
  rcases h with h | h | h | h
  · exact ne.1 h
  · exact ne.2 h
  · exact other h
  · exact traded h

/-! ### What the two hold in one market -/

/-- A sum over the records of `p` in market `k`. -/
def own (c : Chain) (p k : Pubkey) (g : Rec.Leg → Nat) : Nat := ((legsIn c p k).map g).sum

/-- 1 for a record with units. -/
def open1 (l : Rec.Leg) : Nat := if l.side = SIDE_FLAT then 0 else 1

theorem openIn_own (c : Chain) (p k : Pubkey) : openIn c p k = own c p k open1 := by
  unfold openIn own open1
  induction legsIn c p k with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons, List.sum_cons, ← ih, List.filter_cons]
    by_cases h : l.side = SIDE_FLAT
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true, ite_false, List.length_cons]
      omega

/-- The four counts of the records are those of the position `y`. -/
structure Counts (c : Chain) (p k : Pubkey) (y : Position) : Prop where
  long : own c p k (units SIDE_LONG) = y.long.toNat
  short : own c p k (units SIDE_SHORT) = y.short.toNat
  unpaid : own c p k (·.posPnl.toNat) = y.unpaid.toNat
  openLegs : own c p k open1 = hasUnits y

theorem counts_of {c : Chain} {p k : Pubkey} {y : Position} (oneSide : y.long = 0 ∨ y.short = 0)
    (h : (legsIn c p k = [] ∧ y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0) ∨ ∃ l, legsIn c p k = [l] ∧
      l.side = (if y.long ≠ 0 then SIDE_LONG else if y.short ≠ 0 then SIDE_SHORT else SIDE_FLAT) ∧
      l.rawBasis = y.long + y.short ∧ l.posPnl = y.unpaid) : Counts c p k y := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT ∧
      SIDE_LONG ≠ SIDE_FLAT ∧ SIDE_SHORT ≠ SIDE_FLAT := by decide
  have z : ∀ x : UInt64, x = 0 → x.toNat = 0 := fun x h => by rw [h]; rfl
  rcases h with ⟨e, a, b, u⟩ | ⟨l, e, side, raw, pnl⟩
  · constructor <;> unfold own <;> rw [e] <;> simp only [List.map_nil, List.sum_nil]
    · exact (z _ a).symm
    · exact (z _ b).symm
    · exact (z _ u).symm
    · unfold hasUnits
      rw [a, b]
      rfl
  have one (g : Rec.Leg → Nat) : own c p k g = g l := by
    unfold own
    rw [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have cases_ : (y.long ≠ 0 ∧ y.short = 0 ∧ l.side = SIDE_LONG ∧ l.rawBasis = y.long) ∨
      (y.long = 0 ∧ y.short ≠ 0 ∧ l.side = SIDE_SHORT ∧ l.rawBasis = y.short) ∨
      (y.long = 0 ∧ y.short = 0 ∧ l.side = SIDE_FLAT ∧ l.rawBasis = 0) := by
    by_cases a : y.long = 0
    · by_cases b : y.short = 0
      · refine .inr (.inr ⟨a, b, ?_, ?_⟩)
        · rw [side, ite_eq_right (fun h => h a), ite_eq_right (fun h => h b)]
        · rw [raw, a, b]
          rfl
      · refine .inr (.inl ⟨a, b, ?_, ?_⟩)
        · rw [side, ite_eq_right (fun h => h a), ite_eq_left b]
        · rw [raw, a, UInt64.zero_add]
    · have b := oneSide.resolve_left a
      refine .inl ⟨a, b, ?_, ?_⟩
      · rw [side, ite_eq_left a]
      · rw [raw, b, UInt64.add_zero]
  have zero : (0 : UInt64).toNat = 0 := rfl
  have nz : ∀ x : UInt64, x ≠ 0 → x.toNat ≠ 0 := fun x h e => h (UInt64.toNat_inj.mp e)
  refine ⟨?_, ?_, by rw [one, pnl], ?_⟩
  · rw [one]
    unfold units
    rcases cases_ with ⟨-, -, s, r⟩ | ⟨a, -, s, -⟩ | ⟨a, -, s, -⟩
    · rw [ite_eq_left s, r]
    · rw [s, ite_eq_right d.2.2.1, a, zero]
    · rw [s, ite_eq_right d.1, a, zero]
  · rw [one]
    unfold units
    rcases cases_ with ⟨-, b, s, -⟩ | ⟨-, -, s, r⟩ | ⟨-, b, s, -⟩
    · rw [s, ite_eq_right d.2.2.2.1, b, zero]
    · rw [ite_eq_left s, r]
    · rw [s, ite_eq_right d.2.1, b, zero]
  · rw [one]
    unfold open1 hasUnits
    have sum : (y.long + y.short).toNat = 0 ↔ y.long = 0 ∧ y.short = 0 := by
      constructor
      · intro h
        rcases oneSide with a | b
        · rw [a, UInt64.zero_add] at h
          exact ⟨a, UInt64.toNat_inj.mp h⟩
        · rw [b, UInt64.add_zero] at h
          exact ⟨UInt64.toNat_inj.mp h, b⟩
      · rintro ⟨a, b⟩
        rw [a, b]
        rfl
    rcases cases_ with ⟨a, -, s, -⟩ | ⟨-, b, s, -⟩ | ⟨a, b, s, -⟩
    · have no : ¬ y.long + y.short = 0 := fun h => a (sum.mp (by rw [h]; rfl)).1
      rw [s, ite_eq_right d.2.2.2.2.1, ite_eq_right no]
    · have no : ¬ y.long + y.short = 0 := fun h => b (sum.mp (by rw [h]; rfl)).2
      rw [s, ite_eq_right d.2.2.2.2.2, ite_eq_right no]
    · have yes : y.long + y.short = 0 := by rw [a, b]; rfl
      rw [s, ite_eq_left rfl, ite_eq_left yes]

theorem counts_after {c : Chain} {p k : Pubkey} {id : UInt64} {y : Position} (stored : Stored c p k id y)
    (oneSide : y.long = 0 ∨ y.short = 0) : Counts c p k y := by
  refine counts_of oneSide ?_
  unfold Stored at stored
  split at stored
  · rename_i gone
    exact .inl ⟨stored, gone⟩
  · obtain ⟨l, e, holds⟩ := stored
    exact .inr ⟨l, e, holds.side, holds.numbers.1, holds.numbers.2.2.1⟩

theorem counts_before {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    Counts c p k (read c p k) := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, -⟩
  · have r : read c p k = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by unfold read; rw [e]
    rw [r]
    exact counts_of (.inl rfl) (.inl ⟨e, rfl, rfl, rfl⟩)
  have r : read c p k = positionOf l := by unfold read; rw [e]
  have shape := (sane.2.1 p is).2.2.2 l mem
  have flat := shape.2.2.2.1
  have empty := shape.2.2.2.2.1
  rw [r]
  rcases flat with side | side | side
  · have raw := empty.mp side
    have y : (positionOf l).long = 0 ∧ (positionOf l).short = 0 := by
      unfold positionOf
      dsimp only
      rw [side, ite_eq_right d.1, ite_eq_right d.2.1]
      exact ⟨rfl, rfl⟩
    refine counts_of (.inl y.1) (.inr ⟨l, e, ?_, ?_, rfl⟩)
    · rw [y.1, y.2, side]
      rfl
    · rw [y.1, y.2, raw]
      rfl
  · have raw : l.rawBasis ≠ 0 := fun h => d.1 (side.symm.trans (empty.mpr h)).symm
    have y : (positionOf l).long = l.rawBasis ∧ (positionOf l).short = 0 := by
      unfold positionOf
      dsimp only
      rw [ite_eq_left side, side, ite_eq_right d.2.2.2]
      exact ⟨rfl, rfl⟩
    refine counts_of (.inr y.2) (.inr ⟨l, e, ?_, ?_, rfl⟩)
    · rw [y.1, ite_eq_left raw, side]
    · rw [y.1, y.2, UInt64.add_zero]
  · have raw : l.rawBasis ≠ 0 := fun h => d.2.1 (side.symm.trans (empty.mpr h)).symm
    have y : (positionOf l).long = 0 ∧ (positionOf l).short = l.rawBasis := by
      unfold positionOf
      dsimp only
      rw [ite_eq_left side, side, ite_eq_right d.2.2.1]
      exact ⟨rfl, rfl⟩
    refine counts_of (.inl y.1) (.inr ⟨l, e, ?_, ?_, rfl⟩)
    · rw [y.1, y.2, ite_eq_right (fun h => h rfl), ite_eq_left raw, side]
    · rw [y.1, y.2, UInt64.zero_add]

/-- A market's total changes by what the two traders' records change. -/
structure Follows (d : Deal) (k : Pubkey) (g : Rec.Leg → Nat) (old new : Nat) : Prop where
  eq : new + own d.before d.a k g + own d.before d.b k g = old + own d.after d.a k g + own d.after d.b k g

/-- The four totals of a traded market. -/
theorem traded_counts {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) :
    Follows d f.market (units SIDE_LONG) (f.m d.before).rawBasisLong.toNat (f.m d.after).rawBasisLong.toNat ∧
    Follows d f.market (units SIDE_SHORT) (f.m d.before).rawBasisShort.toNat (f.m d.after).rawBasisShort.toNat ∧
    Follows d f.market (·.posPnl.toNat) (f.m d.before).totalPosPnl.toNat (f.m d.after).totalPosPnl.toNat ∧
    Follows d f.market open1 (f.m d.before).activeLegs.toNat (f.m d.after).activeLegs.toNat := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have so := sound done sane mem
  have who := (done.markets f mem).2
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have after := Proofs.TradeEffects.one_side_after fd.run so
  have pb := counts_before (k := f.market) sane isB.1
  have ps := counts_before (k := f.market) sane isB.2
  have nb : Counts d.after f.buyer f.market _ := counts_after fd.buyer after.1
  have ns : Counts d.after f.seller f.market _ := counts_after fd.seller after.2
  have n := Proofs.TradeEffects.fill_counts fd.run so
  have owed := (Proofs.TradeEffects.fill_gains fd.run).choose_spec.choose_spec.choose_spec.2.2
  have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
  rw [now]
  have o1 : (f.m d.before).rawBasisLong.toNat = (bookOf (f.m d.before)).long.units.toNat := rfl
  have o2 : (f.m d.before).rawBasisShort.toNat = (bookOf (f.m d.before)).short.units.toNat := rfl
  have o3 : (f.m d.before).totalPosPnl.toNat = (bookOf (f.m d.before)).pool.owed.toNat := rfl
  have o4 : (f.m d.before).activeLegs.toNat = (bookOf (f.m d.before)).openLegs.toNat := rfl
  have h1 := pb.long
  have h2 := pb.short
  have h3 := pb.unpaid
  have h4 := pb.openLegs
  have s1 := ps.long
  have s2 := ps.short
  have s3 := ps.unpaid
  have s4 := ps.openLegs
  have i1 := nb.long
  have i2 := nb.short
  have i3 := nb.unpaid
  have i4 := nb.openLegs
  have j1 := ns.long
  have j2 := ns.short
  have j3 := ns.unpaid
  have j4 := ns.openLegs
  change _ = a'.long.toNat at i1
  change _ = a'.short.toNat at i2
  change _ = a'.unpaid.toNat at i3
  change _ = hasUnits a' at i4
  change _ = b'.long.toNat at j1
  change _ = b'.short.toNat at j2
  change _ = b'.unpaid.toNat at j3
  change _ = hasUnits b' at j4
  dsimp only [marketWith]
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩ <;> rcases who with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2] <;> omega

/-! ### Sentence 11 -/

private theorem without {l : List Pubkey} (once : l.Nodup) (a : Pubkey) (w : Pubkey → Nat) :
    (l.map w).sum ≤ ((l.filter (· != a)).map w).sum + w a := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.nodup_cons] at once
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : x = a
    · have keep : l.filter (· != a) = l :=
        List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun e => once.1 (by rw [h, ← e]; exact hy)
      rw [ite_eq_right (by rw [h, bne_self_eq_false]; exact Bool.false_ne_true), keep, h]
      omega
    · rw [ite_eq_left (bne_iff_ne.mpr h), List.map_cons, List.sum_cons]
      have := ih once.2
      omega

/-- A sum over any portfolios stays at most the market's total. -/
theorem sum_stays {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {k : Pubkey} {g : Rec.Leg → Nat}
    {old new : Nat}
    (before : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p) →
      heldIn d.before ps k g ≤ old)
    (change : new + own d.before d.a k g + own d.before d.b k g =
      old + own d.after d.a k g + own d.after d.b k g)
    (ps : List Pubkey) (once : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf d.after d.pid d.dex p) :
    heldIn d.after ps k g ≤ new := by
  have held (c : Chain) (l : List Pubkey) : heldIn c l k g = (l.map fun p => own c p k g).sum := rfl
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = (ps.filter (· != d.a)).filter (· != d.b) := ⟨_, rfl⟩
  have mem : ∀ q ∈ qs, q ∈ ps ∧ q ≠ d.a ∧ q ≠ d.b := fun q h => by
    rw [hqs, List.mem_filter, List.mem_filter] at h
    exact ⟨h.1.1, bne_iff_ne.mp h.1.2, bne_iff_ne.mp h.2⟩
  have nodup : qs.Nodup := hqs ▸ (once.filter _).filter _
  have big := before (d.a :: d.b :: qs) (by
      rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
      exact ⟨fun h => h.elim done.two fun h => (mem _ h).2.1 rfl, fun h => (mem _ h).2.2 rfl, nodup⟩) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.1
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.2
      exact (kinds_after done p).2.1.mp (all p (mem p hp).1))
  rw [held, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at big
  have same : (qs.map fun p => own d.after p k g) = qs.map fun p => own d.before p k g := by
    refine List.map_congr_left fun q hq => ?_
    have isQ := (kinds_after done q).2.1.mp (all q (mem q hq).1)
    have acct : d.after.acctOrEmpty q = d.before.acctOrEmpty q := by
      have notM : q ∉ d.fills.map (·.market) := fun h => by
        obtain ⟨f, hf, e⟩ := List.mem_map.mp h
        have isM := (done.markets f hf).1
        rw [e] at isM
        have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
        exact sizes (isQ.2.1.symm.trans isM.2.1)
      rcases stranger_of done (mem q hq).2.1 (mem q hq).2.2 notM with h | ⟨h, -⟩
      · exact h
      · exact absurd isQ.1 h
    unfold own legsIn positions
    rw [acct]
  have a := without once d.a (fun p => own d.after p k g)
  have b := without (once.filter (· != d.a)) d.b (fun p => own d.after p k g)
  rw [← hqs, same] at b
  rw [held]
  omega

/-- `Sane` is true again. -/
theorem sane_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    Sane d.after d.pid d.dex := by
  have summed : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf d.after d.pid d.dex p) →
      ∀ k, MarketOf d.after d.pid d.dex k → let m := marketAt d.after k
        heldIn d.after ps k (units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
        heldIn d.after ps k (units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
        heldIn d.after ps k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
        heldIn d.after ps k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
    intro ps nodup all k isM
    have isM0 := (kinds_after done k).1.mp isM
    have before (ps : List Pubkey) (nodup : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p) :=
      sane.1 ps nodup all k isM0
    by_cases traded : k ∈ d.fills.map (·.market)
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      obtain ⟨c1, c2, c3, c4⟩ := traded_counts done sane mem
      exact ⟨sum_stays done (fun ps n a => (before ps n a).1) c1.eq ps nodup all,
        sum_stays done (fun ps n a => (before ps n a).2.1) c2.eq ps nodup all,
        sum_stays done (fun ps n a => (before ps n a).2.2.1) c3.eq ps nodup all,
        sum_stays done (fun ps n a => (before ps n a).2.2.2) c4.eq ps nodup all⟩
    have two : ¬ (k = d.a ∨ k = d.b) := fun h => by
      have isP := (trader_of done h).2.2.2.2.2
      have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
      exact sizes (isP.2.1.symm.trans isM0.2.1)
    have acct : marketAt d.after k = marketAt d.before k := by
      rcases stranger_of done (fun h => two (.inl h)) (fun h => two (.inr h)) traded with h | ⟨h, -⟩
      · unfold marketAt
        rw [h]
      · exact absurd isM0.1 h
    have same (g : Rec.Leg → Nat) (p : Pubkey) (is : p = d.a ∨ p = d.b) : own d.after p k g = own d.before p k g := by
      unfold own
      rw [(trader_of done is).2.2.1 k traded]
    have keep (g : Rec.Leg → Nat) (old : Nat)
        (b : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p) →
          heldIn d.before ps k g ≤ old) : heldIn d.after ps k g ≤ old :=
      sum_stays done b (by rw [same g d.a (.inl rfl), same g d.b (.inr rfl)]) ps nodup all
    dsimp only
    rw [acct]
    exact ⟨keep _ _ fun ps n a => (before ps n a).1, keep _ _ fun ps n a => (before ps n a).2.1,
      keep _ _ fun ps n a => (before ps n a).2.2.1, keep _ _ fun ps n a => (before ps n a).2.2.2⟩
  have limited : ∀ k, MarketOf d.after d.pid d.dex k →
      Limits (marketAt d.after k) ∧ (marketAt d.after k).premiumSlot.toNat ≤ d.after.slot.toNat := by
    intro k isM
    rw [done.slot]
    have isM0 := (kinds_after done k).1.mp isM
    by_cases traded : k ∈ d.fills.map (·.market)
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
      rw [fd.market]
      exact (limits_after done sane mem fd.run).1
    have two : ¬ (k = d.a ∨ k = d.b) := fun h => by
      have isP := (trader_of done h).2.2.2.2.2
      have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
      exact sizes (isP.2.1.symm.trans isM0.2.1)
    have acct : marketAt d.after k = marketAt d.before k := by
      rcases stranger_of done (fun h => two (.inl h)) (fun h => two (.inr h)) traded with h | ⟨h, -⟩
      · unfold marketAt
        rw [h]
      · exact absurd isM0.1 h
    rw [acct]
    exact ⟨sane.limits k isM0, sane.premiumPast k isM0⟩
  refine ⟨summed, fun p isP => ?_, limited, fun k is => ?_⟩
  · have isP0 := (kinds_after done p).2.1.mp isP
    have shape := sane.2.1 p isP0
    -- a market of a position keeps its number and status
    have stays (k : Pubkey) (isM : MarketOf d.before d.pid d.dex k) := (kinds_after done k).2.2.2 isM
    by_cases two : p = d.a ∨ p = d.b
    case neg =>
      have acct : d.after.acctOrEmpty p = d.before.acctOrEmpty p := by
        have notM : p ∉ d.fills.map (·.market) := fun h => by
          obtain ⟨f, hf, e⟩ := List.mem_map.mp h
          have isM := (done.markets f hf).1
          rw [e] at isM
          have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
          exact sizes (isP0.2.1.symm.trans isM.2.1)
        rcases stranger_of done (fun h => two (.inl h)) (fun h => two (.inr h)) notM with h | ⟨h, -⟩
        · exact h
        · exact absurd isP0.1 h
      have pos : positions d.after p = positions d.before p := by unfold positions; rw [acct]
      refine ⟨by rw [acct]; exact shape.1, by rw [acct]; exact shape.2.1, by rw [pos]; exact shape.2.2.1,
        fun l hl => ?_⟩
      rw [pos] at hl
      obtain ⟨m, id, rest⟩ := shape.2.2.2 l hl
      refine ⟨(kinds_after done _).1.mpr m, by rw [(stays _ m).1]; exact id, rest.1, rest.2.1, rest.2.2.1,
        fun h => by rw [(stays _ m).2]; exact rest.2.2.2.1 h, rest.2.2.2.2⟩
    case pos =>
      obtain ⟨-, -, others, free, sums, -⟩ := trader_of done two
      refine ⟨sums, free, done.once p (by simpa using two), fun l hl => ?_⟩
      have inLegs : l ∈ legsIn d.after p l.market := by
        unfold legsIn
        exact List.mem_filter.mpr ⟨hl, decide_eq_true rfl⟩
      by_cases traded : l.market ∈ d.fills.map (·.market)
      case neg =>
        rw [others _ traded] at inLegs
        unfold legsIn at inLegs
        obtain ⟨m, id, rest⟩ := shape.2.2.2 l (List.mem_filter.mp inLegs).1
        exact ⟨(kinds_after done _).1.mpr m, by rw [(stays _ m).1]; exact id, rest.1, rest.2.1, rest.2.2.1,
          fun h => by rw [(stays _ m).2]; exact rest.2.2.2.1 h, rest.2.2.2.2⟩
      case pos =>
        obtain ⟨f, mem, isF⟩ := List.mem_map.mp traded
        have isM := (done.markets f mem).1
        obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
        have so := sound done sane mem
        have header := done.header f mem
        have who := (done.markets f mem).2
        have after := Proofs.TradeEffects.one_side_after fd.run so
        have mine : ∃ y : Position, (y.long = 0 ∨ y.short = 0) ∧
            Stored d.after p f.market (f.m d.before).marketId y := by
          have side : p = f.buyer ∨ p = f.seller := by
            rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
            · exact two
            · exact two.symm
          rcases side with rfl | rfl
          · exact ⟨{ a' with lock := lockB }, after.1, fd.buyer⟩
          · exact ⟨{ b' with lock := lockS }, after.2, fd.seller⟩
        obtain ⟨y, oneSide, stored⟩ := mine
        rw [← isF] at inLegs ⊢
        unfold Stored at stored
        split at stored
        · rw [stored] at inLegs
          cases inLegs
        rename_i kept
        obtain ⟨l0, e, holds⟩ := stored
        rw [e, List.mem_singleton] at inLegs
        subst inLegs
        have counts := counts_of (c := d.after) (p := p) (k := f.market) oneSide
          (.inr ⟨l, e, holds.side, holds.numbers.1, holds.numbers.2.2.1⟩)
        have now := stays _ isM
        have d_ : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT := by decide
        have side3 : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT := by
          rw [holds.side]
          split
          · exact .inr (.inl rfl)
          split
          · exact .inr (.inr rfl)
          · exact .inl rfl
        have flatIff : l.side = SIDE_FLAT ↔ l.rawBasis = 0 := by
          rw [holds.numbers.1, holds.side]
          by_cases a : y.long = 0
          · by_cases b : y.short = 0
            · rw [ite_eq_right (fun h => h a), ite_eq_right (fun h => h b), a, b]
              exact ⟨fun _ => rfl, fun _ => rfl⟩
            · rw [ite_eq_right (fun h => h a), ite_eq_left b, a, UInt64.zero_add]
              exact ⟨fun h => absurd h.symm d_.2, fun h => absurd h b⟩
          · rw [ite_eq_left a, oneSide.resolve_left a, UInt64.add_zero]
            exact ⟨fun h => absurd h.symm d_.1, fun h => absurd h a⟩
        have small : l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 := by
          by_cases flat : l.side = SIDE_FLAT
          · obtain ⟨mm0, im0⟩ := MarginBound.flat_none sums hl flat
            rw [mm0, im0]
            exact ⟨Nat.zero_le _, Nat.zero_le _⟩
          · have inAfter := (kinds_after done _).1.mpr isM
            have held := summed [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ isP) f.market inAfter
            have own_ : f.market = l.market := holds.place.2.1.symm
            rw [own_] at held inAfter
            have inside := MarginBound.inside hl side3 flatIff held.1 held.2.1
            have bound := MarginBound.margins_le l _ (limited _ inAfter).1 inside
            have now_ := settled_after done sane p (by simpa using two) l hl flat
            rw [now_.2.1, now_.2.2]
            exact bound
        refine ⟨(kinds_after done _).1.mpr isM, ?_, ?_, side3, flatIff, fun _ => ?_, small.1, small.2⟩
        · rw [now.1]
          exact holds.place.2.2
        · by_cases flat : l.side = SIDE_FLAT
          · refine .inr ?_
            have raw := flatIff.mp flat
            rw [holds.numbers.2.2.1]
            have y0 : y.long = 0 ∧ y.short = 0 := by
              rw [holds.numbers.1] at raw
              rcases oneSide with a | b
              · rw [a, UInt64.zero_add] at raw
                exact ⟨a, raw⟩
              · rw [b, UInt64.add_zero] at raw
                exact ⟨raw, b⟩
            refine UInt64.pos_iff_ne_zero.mpr fun u => kept ⟨y0.1, y0.2, u⟩
          · exact .inl flat
        · rw [now.2]
          have m : marketAt d.before f.market = f.m d.before := rfl
          rw [m]
          intro r
          rcases header.market.2 with h | h
          · change (f.m d.before).status = STATUS_ACTIVE at h
            rw [h] at r
            exact absurd r (by decide)
          · change (f.m d.before).status = STATUS_WINDDOWN at h
            rw [h] at r
            exact absurd r (by decide)
  · rcases is with ⟨eDex, isDex⟩ | is
    · exact dex_rich (sane.2.2.2 k) eDex isDex (dex_after done isDex)
    have is0 : MarketOf d.before d.pid d.dex k ∨ PortfolioOf d.before d.pid d.dex k :=
      is.imp (kinds_after done k).1.mp (kinds_after done k).2.1.mp
    rw [(kinds_after done k).2.2.1 is0]
    exact sane.2.2.2 k (.inr is0)

/-- 11, the part about one deal. The part about the changed accounts is `Written.only`. -/
theorem nothingElseChanges {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) :
    (∀ p ∈ [d.a, d.b], OnlySums (portfolioAt d.before p) (portfolioAt d.after p) ∧
      ∀ l, l.market ∉ d.fills.map (·.market) → (l ∈ positions d.before p ↔ l ∈ positions d.after p)) ∧
    ∀ f ∈ d.fills, let m := f.m d.before; let m' := f.m d.after; let k := f.market
      m'.activeLegs.toNat + openIn d.before d.a k + openIn d.before d.b k =
        m.activeLegs.toNat + openIn d.after d.a k + openIn d.after d.b k ∧
      m'.rawBasisLong.toNat + onSide d.before SIDE_LONG k d.a + onSide d.before SIDE_LONG k d.b =
        m.rawBasisLong.toNat + onSide d.after SIDE_LONG k d.a + onSide d.after SIDE_LONG k d.b ∧
      m'.rawBasisShort.toNat + onSide d.before SIDE_SHORT k d.a + onSide d.before SIDE_SHORT k d.b =
        m.rawBasisShort.toNat + onSide d.after SIDE_SHORT k d.a + onSide d.after SIDE_SHORT k d.b ∧
      m' = { m with oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                    rawBasisShort := m'.rawBasisShort,
                    activeLegs := m'.activeLegs, rewardAccrued := m'.rewardAccrued, premiumEwma := m'.premiumEwma,
                    premiumSlot := m'.premiumSlot, fundingOwed := m'.fundingOwed,
                    realizedPool := m'.realizedPool, totalPosPnl := m'.totalPosPnl, insurance := m'.insurance,
                    insFronted := m'.insFronted } ∧
      m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat ∧
      m'.insFronted.toNat ≤ max m.insFronted.toNat
        ((m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat / BPS_DEN.toNat) := by
  refine ⟨fun p hp => ?_, fun f mem => ?_⟩
  · have two : p = d.a ∨ p = d.b := by simpa using hp
    obtain ⟨-, sums, others, -⟩ := trader_of done two
    refine ⟨sums, fun l no => ?_⟩
    have legs (c : Chain) : l ∈ positions c p ↔ l ∈ legsIn c p l.market := by
      unfold legsIn
      rw [List.mem_filter]
      exact ⟨fun h => ⟨h, decide_eq_true rfl⟩, fun h => h.1⟩
    rw [legs, legs, others _ no]
  · dsimp only
    obtain ⟨c1, c2, -, c4⟩ := traded_counts done sane mem
    obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
    have money := (limits_after done sane mem fd.run).2
    have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
    refine ⟨?_, c1.eq, c2.eq, ?_, ?_⟩
    · rw [openIn_own, openIn_own, openIn_own, openIn_own]
      exact c4.eq
    · rw [now]
      rfl
    · rw [now]
      exact money

end Percolator.Core.Proofs.TradeDone
