import Percolator.Core.Proofs.TradeSentence11
import Percolator.Core.Proofs.PortfolioUpToDate
import Percolator.Core.Proofs.PortfolioAmounts

/-!
# A gain that the market can pay is paid (6)

`payGains` pays a gain in full or leaves the pool as it is, because it cannot pay all that it owes.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle (Terms Pool payGains)

/-- If a market that cannot pay is asked for another gain, it still cannot. -/
theorem still_cannot {t : Terms} {p p' : Pool} {x x' : Impl.Settle.Trader} (h : (payGains false t p x).eval = .ok (p', x'))
    (cannot : ¬ Portfolio.CanPay t p) : ¬ Portfolio.CanPay t p' := by
  have exact_ := Portfolio.payGains_exact h
  dsimp only at exact_
  rw [ite_eq_right (show ¬ (t.active = true ∧ p.owed.toNat ≤ Portfolio.fundsOf t p) from cannot),
    ite_eq_right (show ¬ (t.active = true ∧ false = true) from fun c => Bool.false_ne_true c.2)] at exact_
  obtain ⟨-, -, -, flows, owed⟩ := exact_
  have c := flows.cash
  have i := flows.crossMarginBuffer
  have l := flows.lent
  have c' : p'.cash.toNat = p.cash.toNat := by omega
  have i' : p'.crossMarginBuffer.toNat = p.crossMarginBuffer.toNat := by omega
  have l' : p'.lent.toNat = p.lent.toNat := by omega
  unfold Portfolio.CanPay at cannot ⊢
  rw [c', i', l', show p'.owed.toNat = p.owed.toNat by omega]
  exact cannot

/-- After a fill in a market that can pay all that it owes, neither trader waits for a gain. -/
theorem fill_paid {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (can : Portfolio.CanPay t.toTerms m'.pool) :
    a'.unpaid = 0 ∧ b'.unpaid = 0 := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, -, -, -, -, -, -, both, -, -, -, -, -, -,
    pa, pb, -⟩ := (Proofs.TradeFill.fill_ok h).parts
  obtain ⟨p1, p2, p3, a1, b1, -, -, first, second⟩ := Proofs.TradeBook.bookBoth_ok both
  rw [pa.unpaid, pb.unpaid]
  rcases (Portfolio.payGains_all first).2.2.2.2 with paid | ⟨rfl, cannot⟩
  · rcases (Portfolio.payGains_all second).2.2.2.2 with paid' | ⟨rfl, cannot⟩
    · exact ⟨paid, paid'⟩
    · exact absurd can cannot
  · exact absurd can (still_cannot second cannot)

/-- What the page calls `CanPay` is what the calculation asks. -/
theorem can_pay_in_words (old : Rec.Market) (b : Book) (can : CanPay (marketWith old b)) :
    Portfolio.CanPay (termsOf old).toTerms b.pool := by
  obtain ⟨active, enough⟩ := can
  refine ⟨beq_iff_eq.mpr active, ?_⟩
  have lend : (termsOf old).lendBps.toNat = old.maxFrontBps.toNat := UInt16.toNat_toUInt64 _
  rw [lend]
  exact enough

/-- 6, last part: a market that can pay all that it owes has paid both. -/
theorem paid_if_possible {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {f : Fill} (mem : f ∈ d.fills)
    (can : CanPay (f.m d.after)) : unpaid d.after f.buyer f.market = 0 ∧ unpaid d.after f.seller f.market = 0 := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
  rw [now] at can
  obtain ⟨zeroB, zeroS⟩ := fill_paid fd.run (can_pay_in_words _ _ can)
  have afterB : unpaid d.after f.buyer f.market = (a'.unpaid.toNat : Int) :=
    unpaid_after (y := { a' with lock := lockB }) fd.buyer
  have afterS : unpaid d.after f.seller f.market = (b'.unpaid.toNat : Int) :=
    unpaid_after (y := { b' with lock := lockS }) fd.seller
  rw [afterB, afterS, zeroB, zeroS]
  exact ⟨rfl, rfl⟩

end Percolator.Core.Proofs.TradeDone

