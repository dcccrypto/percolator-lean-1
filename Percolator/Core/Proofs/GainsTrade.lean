import Percolator.Core.Proofs.GainsPortfolio
import Percolator.Core.Proofs.TradeLock
import Percolator.Core.Proofs.TradeBook
import Percolator.Core.Proofs.TradeCounts
import Percolator.Core.Proofs.TakeoverSane

/-!
# The money behind gains: trades

In a traded market both traders are paid in full, or neither. Then the market can still pay the others what it owes
them, and if it pays neither, it can pay no less than before.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NoRug

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.NoRugText
open Percolator.Core.Audit.TradeText (Deal legsIn)
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.Settle (Terms Pool Trader payGains)
open Percolator.Core.Impl.TradeBook (book bookBoth)
open Percolator.Core.Proofs.Portfolio (Flows fundsOf settle_exact collect_flows payGains_exact)

/-! ### Any number of traders of one market are touched -/

theorem touched {a b : Chain} {pid dex k : Pubkey} {ps qs : List Pubkey} (sane : Sane a pid dex)
    (market : MarketOf a pid dex k) (once : ps.Nodup) (are : ∀ p ∈ ps, PortfolioOf a pid dex p)
    (onceQ : qs.Nodup) (areQ : ∀ p ∈ qs, PortfolioOf a pid dex p)
    (others : ∀ p ∈ ps, p ∉ qs → unpaidIn b k p = unpaidIn a k p)
    (safe : min (funds (marketAt a k)) ((marketAt a k).totalPosPnl.toNat - (qs.map (unpaidIn a k)).sum) ≤
      funds (marketAt b k))
    (either : funds (marketAt a k) ≤ funds (marketAt b k) ∨ ∀ q ∈ qs, q ∈ ps → unpaidIn b k q = 0) :
    backed a k ps ≤ backed b k ps + (ps.map fun p => paid a b k p + lost a b k p).sum := by
  rcases either with more | none
  · exact backed_of_funds sane market once are (Nat.le_trans (Nat.min_le_right _ _) more)
  have perm := List.filter_append_perm (fun p => decide (p ∈ qs)) ps
  generalize ins : ps.filter (fun p => decide (p ∈ qs)) = inside at perm
  generalize outs : ps.filter (fun p => !decide (p ∈ qs)) = outside at perm
  have isIn : ∀ p ∈ inside, p ∈ ps ∧ p ∈ qs := fun p m => by
    rw [← ins] at m
    exact ⟨(List.mem_filter.mp m).1, of_decide_eq_true (List.mem_filter.mp m).2⟩
  have isOut : ∀ p ∈ outside, p ∈ ps ∧ p ∉ qs := fun p m => by
    rw [← outs] at m
    refine ⟨(List.mem_filter.mp m).1, fun has => ?_⟩
    have := (List.mem_filter.mp m).2
    rw [decide_eq_true has] at this
    exact absurd this (by decide)
  have gone_ : (outside.map (unpaidIn b k)).sum = (outside.map (unpaidIn a k)).sum :=
    congrArg List.sum (List.map_congr_left fun p m => others p (isOut p m).1 (isOut p m).2)
  have nothing : ∀ l : List Pubkey, (∀ p ∈ l, unpaidIn b k p = 0) → (l.map (unpaidIn b k)).sum = 0 := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons p rest ih =>
      intro all
      rw [List.map_cons, List.sum_cons, all p List.mem_cons_self, ih fun x m => all x (List.mem_cons_of_mem _ m)]
  have zero := nothing inside fun p m => none p (isIn p m).2 (isIn p m).1
  have covers : (qs.map (unpaidIn a k)).sum + (outside.map (unpaidIn a k)).sum ≤
      (marketAt a k).totalPosPnl.toNat := by
    have nodup : (qs ++ outside).Nodup := by
      refine List.nodup_append.mpr ⟨onceQ, ?_, fun x mx y my e => (isOut y my).2 (e ▸ mx)⟩
      rw [← outs]
      exact once.filter _
    have := owed_covers sane market nodup fun p m => by
      rcases List.mem_append.mp m with h | h
      · exact areQ p h
      · exact are p (isOut p h).1
    rwa [List.map_append, List.sum_append_nat] at this
  have took := gone_covers a b k inside
  unfold backed
  rw [← (perm.map (unpaidIn a k)).sum_nat, ← (perm.map (unpaidIn b k)).sum_nat,
    ← (perm.map fun p => paid a b k p + lost a b k p).sum_nat]
  simp only [List.map_append, List.sum_append_nat]
  omega

/-! ### The money of a booking -/

theorem book_money {t : Terms} {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (book k p x).eval = .ok (p', x', debt)) :
    fundsOf t p ≤ fundsOf t p' ∧ p'.owed.toNat + x.unpaid.toNat = p.owed.toNat + x'.unpaid.toNat := by
  simp only [book, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d1⟩, settled, p2, collected, rfl, rfl, rfl⟩ := h
  obtain ⟨unpaid, -, -, flows, owed, -⟩ := settle_exact settled
  obtain ⟨more, same⟩ := collect_flows collected
  refine ⟨Nat.le_trans (Proofs.GainsBacked.in_keeps flows) (Proofs.GainsBacked.in_keeps more), ?_⟩
  rw [same, unpaid]
  exact owed

/-- Both are paid in full, or neither. Somebody else who is owed something can still be paid. -/
theorem bookBoth_money {t : Terms} {kA kB : UInt64} {p p' : Pool} {a b a' b' : Trader} {debtA debtB : UInt64}
    (h : (bookBoth t kA kB p a b).eval = .ok (p', a', b', debtA, debtB))
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ p.owed.toNat) :
    min (fundsOf t p) (p.owed.toNat - (a.unpaid.toNat + b.unpaid.toNat)) ≤ fundsOf t p' ∧
      (fundsOf t p ≤ fundsOf t p' ∨ (a'.unpaid = 0 ∧ b'.unpaid = 0)) := by
  obtain ⟨p1, p2, p3, a1, b1, h1, h2, h3, h4⟩ := Proofs.TradeBook.bookBoth_ok h
  obtain ⟨in1, owed1⟩ := book_money (t := t) h1
  obtain ⟨in2, owed2⟩ := book_money (t := t) h2
  obtain ⟨-, -, unpaidA, flowsA, leftA⟩ := payGains_exact h3
  obtain ⟨-, -, unpaidB, flowsB, leftB⟩ := payGains_exact h4
  have outA := Proofs.GainsBacked.out_takes (t := t) flowsA
  have outB := Proofs.GainsBacked.out_takes (t := t) flowsB
  have zero (v : UInt64) (z : v.toNat = 0) : v = 0 := UInt64.toNat_inj.mp z
  by_cases full : t.active = true ∧ p2.owed.toNat ≤ fundsOf t p2
  · rw [ite_eq_left full] at outA leftA unpaidA
    have next : t.active = true ∧ p3.owed.toNat ≤ fundsOf t p3 := ⟨full.1, by omega⟩
    rw [ite_eq_left next] at outB leftB unpaidB
    exact ⟨by omega, .inr ⟨zero _ (by omega), zero _ (by omega)⟩⟩
  · have no : ¬(false = true) := by decide
    have none : ¬(t.active = true ∧ false = true) := fun x => no x.2
    rw [ite_eq_right full, ite_eq_right none] at outA leftA flowsA
    have same : fundsOf t p3 = fundsOf t p2 := by
      obtain ⟨cash, held, lent⟩ := flowsA
      unfold fundsOf
      have c : p3.cash.toNat = p2.cash.toNat := by omega
      have i : p3.crossMarginBuffer.toNat = p2.crossMarginBuffer.toNat := by omega
      have l : p3.lent.toNat = p2.lent.toNat := by omega
      rw [c, i, l]
    have next : ¬(t.active = true ∧ p3.owed.toNat ≤ fundsOf t p3) := fun x =>
      full ⟨x.1, by omega⟩
    rw [ite_eq_right next, ite_eq_right none] at outB
    have more : fundsOf t p ≤ fundsOf t p' := by omega
    exact ⟨Nat.le_trans (Nat.min_le_left _ _) more, .inl more⟩

/-! ### Trades -/

theorem funds_terms (m : Rec.Market) (t : Terms) (limit : t.lendBps = m.maxFrontBps.toUInt64) :
    funds m = fundsOf t ⟨m.realizedPool, m.crossMarginBuffer, m.totalPosPnl, m.crossMarginLent⟩ := by
  rw [funds_is]
  unfold fundsOf
  rw [limit]

open Percolator.Core.Proofs.TradeDone in
theorem stored_unpaid {c : Chain} {p k : Pubkey} {id : UInt64} {y : Impl.TradeFill.Position}
    (stored : Stored c p k id y) : unpaidIn c k p = y.unpaid.toNat := by
  unfold Stored at stored
  unfold unpaidIn
  split at stored
  · rename_i gone
    rw [stored, gone.2.2]
    rfl
  · obtain ⟨l, one, holds⟩ := stored
    rw [one]
    exact (Nat.add_zero _).trans (congrArg UInt64.toNat holds.numbers.2.2.1)

open Percolator.Core.Proofs.TradeDone in
theorem read_unpaid {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    unpaidIn c k p = (TradeDone.read c p k).unpaid.toNat := by
  unfold unpaidIn TradeDone.read
  rcases one_record (k := k) sane is with none | ⟨l, one, -⟩
  · rw [none]
    rfl
  · rw [one]
    exact Nat.add_zero _

open Percolator.Core.Proofs.TradeDone in
theorem trade_gains {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {k : Pubkey} {ps : List Pubkey} (market : MarketOf d.before d.pid d.dex k) (once : ps.Nodup)
    (are : ∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p) :
    backed d.before k ps ≤ backed d.after k ps + (ps.map fun p => paid d.before d.after k p +
      lost d.before d.after k p).sum := by
  have different : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have notTrader (q : Pubkey) (is : PortfolioOf d.before d.pid d.dex q) : k ≠ q := fun e =>
    different (is.2.1.symm.trans (e ▸ market.2.1))
  by_cases traded : k ∈ d.fills.map (·.market)
  rotate_left
  · have same := kept done (.inl market.1) (notTrader d.a done.records.1) (notTrader d.b done.records.2) traded
    refine backed_of_funds sane market once are ?_
    unfold marketAt
    rw [same]
    exact Nat.min_le_right _ _
  obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, -, -, -, -, -, -, booked, -, -, -, -, -, -,
    pa, pb, -⟩ := (Proofs.TradeFill.fill_ok fd.run).parts
  have who : (f.buyer = d.a ∧ f.seller = d.b) ∨ (f.buyer = d.b ∧ f.seller = d.a) := (done.markets f mem).2
  have isB : PortfolioOf d.before d.pid d.dex f.buyer := by
    rcases who with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact done.records.1
    · exact done.records.2
  have isS : PortfolioOf d.before d.pid d.dex f.seller := by
    rcases who with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact done.records.2
    · exact done.records.1
  have two : [f.buyer, f.seller].Nodup := by
    have ne : f.buyer ≠ f.seller := by
      rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact done.two
      · exact done.two.symm
    exact List.nodup_cons.mpr ⟨fun m => ne (List.mem_singleton.mp m),
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  have areQ : ∀ p ∈ [f.buyer, f.seller], PortfolioOf d.before d.pid d.dex p := fun p m => by
    rcases List.mem_cons.mp m with h | h
    · exact h ▸ isB
    · exact List.mem_singleton.mp h ▸ isS
  have unpaidB := read_unpaid (k := f.market) sane isB
  have unpaidS := read_unpaid (k := f.market) sane isS
  have owed : (TradeDone.read d.before f.buyer f.market).unpaid.toNat +
      (TradeDone.read d.before f.seller f.market).unpaid.toNat ≤
      (f.m d.before).totalPosPnl.toNat := by
    have covers := owed_covers sane market two areQ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at covers
    rwa [unpaidB, unpaidS] at covers
  generalize TradeDone.read d.before f.buyer f.market = A at booked owed unpaidB pa
  generalize TradeDone.read d.before f.seller f.market = B at booked owed unpaidS pb
  have pool := bookBoth_money booked owed
  have before : funds (marketAt d.before f.market) =
      fundsOf (termsOf (f.m d.before)).toTerms (bookOf (f.m d.before)).pool :=
    funds_terms (f.m d.before) _ rfl
  have after : funds (marketAt d.after f.market) = fundsOf (termsOf (f.m d.before)).toTerms m'.pool := by
    rw [fd.market]
    exact funds_terms (marketWith (f.m d.before) m') _ rfl
  have unpaidB' : unpaidIn d.after f.market f.buyer = x.unpaid.toNat :=
    (stored_unpaid fd.buyer).trans (congrArg UInt64.toNat pa.unpaid)
  have unpaidS' : unpaidIn d.after f.market f.seller = y.unpaid.toNat :=
    (stored_unpaid fd.seller).trans (congrArg UInt64.toNat pb.unpaid)
  refine touched sane market once are two areQ (fun p isP out => ?_) ?_ ?_
  · have isP' := are p isP
    have out' : p ≠ d.a ∧ p ≠ d.b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
      rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at out
      · exact out
      · exact ⟨out.2, out.1⟩
    have notTraded : p ∉ d.fills.map (·.market) := fun m => by
      obtain ⟨g, gm, rfl⟩ := List.mem_map.mp m
      exact different (isP'.2.1.symm.trans (done.markets g gm).1.2.1)
    unfold unpaidIn legsIn positions
    rw [kept done (.inl isP'.1) out'.1 out'.2 notTraded]
  · rw [before, after]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, unpaidB, unpaidS]
    exact pool.1
  · rw [before, after]
    refine pool.2.imp id fun none q m _ => ?_
    rcases List.mem_cons.mp m with h | h
    · rw [h, unpaidB', none.1]
      rfl
    · rw [List.mem_singleton.mp h, unpaidS', none.2]
      rfl

/-! ### Takeovers -/

/-- A takeover moves no money of the market. -/
theorem takeover_gains {h : Hit} (done : Proofs.TakeoverDone.Done h) {dex k : Pubkey} {ps : List Pubkey}
    (sane : Sane h.before h.pid dex) (market : MarketOf h.before h.pid dex k) (once : ps.Nodup)
    (are : ∀ p ∈ ps, PortfolioOf h.before h.pid dex p) :
    backed h.before k ps ≤ backed h.after k ps + (ps.map fun p => paid h.before h.after k p +
      lost h.before h.after k p).sum := by
  refine backed_of_funds sane market once are (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_eq ?_))
  have different : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  by_cases here : k = h.market
  · have home : dex = h.dex := Proofs.OtherDexes.one_dex (.inl market) (.inl (here ▸ done.records.2.2))
    obtain ⟨-, rawLong, rawShort, legs, after⟩ := Proofs.TakeoverDone.market_after done (home ▸ sane)
    rw [here, after]
    rfl
  · have notTrader (q : Pubkey) (is : PortfolioOf h.before h.pid h.dex q) : k ≠ q := fun e =>
      different (is.2.1.symm.trans (e ▸ market.2.1))
    unfold marketAt
    rw [Proofs.TakeoverDone.stranger done (notTrader _ done.records.1) (notTrader _ done.records.2.1) here]

end Percolator.Core.Proofs.NoRug
