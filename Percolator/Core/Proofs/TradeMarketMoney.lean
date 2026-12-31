import Percolator.Core.Proofs.TradeSentence11

/-!
# The money of each traded market by itself (9), and the accounts that stay (11b)

`fill_conserves` counts everything that a fill moves: the market's money and fees, and both traders' money. Taking away
what the traders' own results moved (`Kept`) and the price with the fees (`cost_in_words`) leaves the market's money.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeCredit (gainOf)
open Percolator.Core.Proofs.TradeWorks (lossOf loss_any)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TradeEffects (indexOf fill_money fill_conserves)

/-- The market owes at least what one of its traders has not been paid. -/
theorem unpaid_le_owed {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (isM : MarketOf c pid dex k) : (read c p k).unpaid.toNat ≤ (marketAt c k).totalPosPnl.toNat := by
  have owns := (sane.1 [p] (by simp) (fun q hq => List.mem_singleton.mp hq ▸ is) k isM).2.2.1
  unfold heldIn at owns
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at owns
  change ((legsIn c p k).map (·.posPnl.toNat)).sum ≤ _ at owns
  unfold read
  rcases one_record (k := k) sane is with h | ⟨l, h, -, -⟩
  · simp only [h]
    exact Nat.zero_le _
  · simpa only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, positionOf] using owns

/-- A gain depends on the market's pool only by what the market owes. -/
theorem gain_any {p q : Impl.Settle.Pool} (h : p.owed = q.owed) (k : UInt64) (y : Impl.Settle.Trader) :
    gainOf k p y = gainOf k q y := by
  unfold gainOf
  rw [Proofs.TradeCredit.booked_owed h]

/-- A loss does not depend on the market's pool. -/
theorem loss_pool (p q : Impl.Settle.Pool) (k : UInt64) (y : Impl.Settle.Trader) : lossOf k p y = lossOf k q y :=
  loss_any k p q y y.cash

/-- What the seller gains and loses in the words of the page is what the calculation books after the buyer. -/
theorem seller_in_words {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) {p1 : Impl.Settle.Pool} {x : Impl.Settle.Trader} {debt : UInt64}
    (first : (Impl.TradeBook.book (indexOf (bookOf (f.m d.before)) (read d.before f.buyer f.market))
      (bookOf (f.m d.before)).pool (asTrader (read d.before f.buyer f.market))).eval = .ok (p1, x, debt)) :
    f.gain d.before f.seller = gainOf (indexOf (bookOf (f.m d.before)) (read d.before f.seller f.market)) p1
      (asTrader (read d.before f.seller f.market)) ∧
    f.loss d.before f.seller = lossOf (indexOf (bookOf (f.m d.before)) (read d.before f.seller f.market)) p1
      (asTrader (read d.before f.seller f.market)) := by
  have words := result_in_words done sane mem
  dsimp only at words
  obtain ⟨-, gainS, lossS⟩ := words
  have isB : PortfolioOf d.before d.pid d.dex f.buyer := by
    rcases (done.markets f mem).2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact h ▸ done.records.1
    · exact h ▸ done.records.2
  have owed := Proofs.CreditSafe.book_owed first
  have own (y : Position) : (asTrader y).unpaid = y.unpaid := rfl
  have before : (bookOf (f.m d.before)).pool.owed = (f.m d.before).totalPosPnl := rfl
  rw [own, before, (Proofs.TradeCredit.book_trader first).1] at owed
  have enough : (read d.before f.buyer f.market).unpaid.toNat ≤ (f.m d.before).totalPosPnl.toNat :=
    unpaid_le_owed sane isB (done.markets f mem).1
  refine ⟨?_, lossS.trans (loss_pool _ _ _ _)⟩
  rw [gainS]
  refine gain_any (UInt64.toNat_inj.mp ?_) _ _
  change (UInt64.ofNat _).toNat = _
  rw [UInt64.toNat_ofNat']
  have small := p1.owed.toNat_lt
  omega

/-- What is left for the market when the two traders' money, the price and the fees are taken out of a fill. -/
theorem left_for_market {old : Rec.Market} {m' : Book} {a b a' b' : Position} {ta tb : Tally}
    {gA lA gB lB : Nat} {cA cB : Int}
    {fA fB : Nat} (moved : Proofs.TradeEffects.Conserved (bookOf old) m' a b a' b' ta tb)
    (keptA : Proofs.TradeEffects.Kept a a' ta gA lA) (keptB : Proofs.TradeEffects.Kept b b' tb gB lB)
    (costA : (ta.pays.toNat : Int) - ta.gets.toNat = cA) (costB : (tb.pays.toNat : Int) - tb.gets.toNat = cB)
    (fees : m'.fees.toNat = old.rewardAccrued.toNat + fA + fB) (one : cA + cB = fA + fB) :
    ((marketWith old m').realizedPool.toNat + (marketWith old m').crossMarginBuffer.toNat : Int) =
      old.realizedPool.toNat + old.crossMarginBuffer.toNat + lA + lB - (gA - a'.unpaid.toNat) - (gB - b'.unpaid.toNat)
          := by
  have p1 : (marketWith old m').realizedPool = m'.pool.cash := rfl
  have p2 : (marketWith old m').crossMarginBuffer = m'.pool.crossMarginBuffer := rfl
  have p3 : (bookOf old).pool.cash = old.realizedPool := rfl
  have p4 : (bookOf old).pool.crossMarginBuffer = old.crossMarginBuffer := rfl
  have p5 : (bookOf old).fees = old.rewardAccrued := rfl
  unfold Proofs.TradeEffects.Kept at keptA keptB
  unfold Proofs.TradeEffects.Conserved at moved
  rw [p3, p4, p5] at moved
  rw [p1, p2]
  omega

/-- The price difference goes from one to the other, so both costs together are the fees. -/
theorem costs_are_fees (f : Fill) (c : Chain) (two : f.seller ≠ f.buyer) :
    f.cost c f.buyer + f.cost c f.seller = f.fee c f.buyer + f.fee c f.seller := by
  unfold Fill.cost
  rw [ite_eq_left rfl, ite_eq_right two]
  omega

/-- 9. In each traded market, pool and cross-margin buffer together get the two traders' losses in it and pay the gains
    in it
that are paid now. -/
theorem market_money {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) :
    ((f.m d.after).realizedPool.toNat + (f.m d.after).crossMarginBuffer.toNat : Int) =
      (f.m d.before).realizedPool.toNat + (f.m d.before).crossMarginBuffer.toNat +
      f.loss d.before f.buyer + f.loss d.before f.seller -
      (f.gain d.before f.buyer - unpaid d.after f.buyer f.market) -
      (f.gain d.before f.seller - unpaid d.after f.seller f.market) := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have words := result_in_words done sane mem
  dsimp only at words
  obtain ⟨⟨gainB, lossB⟩, -⟩ := words
  obtain ⟨p1, x, debt, first, keptB, keptS⟩ := fill_money fd.run
  obtain ⟨gainS, lossS⟩ := seller_in_words done sane mem first
  obtain ⟨costB, costS, fees, -⟩ := cost_in_words done sane mem fd.run
  have two : f.seller ≠ f.buyer := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 ▸ h2 ▸ done.two.symm
    · exact h1 ▸ h2 ▸ done.two
  have afterB : unpaid d.after f.buyer f.market = (a'.unpaid.toNat : Int) :=
    unpaid_after (y := { a' with lock := lockB }) fd.buyer
  have afterS : unpaid d.after f.seller f.market = (b'.unpaid.toNat : Int) :=
    unpaid_after (y := { b' with lock := lockS }) fd.seller
  have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
  rw [now, afterB, afterS, gainB, lossB, gainS, lossS]
  exact left_for_market (fill_conserves fd.run) keptB keptS costB costS fees (costs_are_fees f d.before two)

/-- 11b. The two portfolios and the traded markets keep their owner, their size and their SOL. -/
theorem accounts_stay {d : Deal} {matcher : List Pubkey} (done : Done d matcher) :
    ∀ k ∈ d.a :: d.b :: d.fills.map (·.market),
      (d.after.acctOrEmpty k).owner = (d.before.acctOrEmpty k).owner ∧
      (d.after.acctOrEmpty k).data.size = (d.before.acctOrEmpty k).data.size ∧
      (d.after.acctOrEmpty k).lamports = (d.before.acctOrEmpty k).lamports := by
  have turn {k : Pubkey} (same : SameAccount d.before d.after k) := And.intro same.1 (And.intro same.2.2.1 same.2.1)
  intro k listed
  rcases List.mem_cons.mp listed with rfl | listed
  · exact turn (trader_of done (.inl rfl)).1
  rcases List.mem_cons.mp listed with rfl | listed
  · exact turn (trader_of done (.inr rfl)).1
  obtain ⟨f, mem, rfl⟩ := List.mem_map.mp listed
  exact turn (traded_account done mem).1

end Percolator.Core.Proofs.TradeDone
