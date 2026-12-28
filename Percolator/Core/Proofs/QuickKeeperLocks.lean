import Percolator.Core.Proofs.LateKeeper
import Percolator.Core.Proofs.TradePage

/-! # What one instruction leaves of the locks of a market (percolator-lean#450)

At most two portfolios change in one instruction. A position that changed in an uncut market is settled, and it has a
full lock, or it is a part of what was there. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.QuickKeeper
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lent (held)
open Percolator.Core.Proofs.LateKeeper (Step g3_call g3_portfolios g3_committed g3_back g4_same settles_by_rest
  settles_by_others g6_other_price)

/-- A settled position in an uncut market with a full lock, or with no more units than there were on its side. -/
structure Kept (a b : Chain) (k p : Pubkey) (l' : Rec.Leg) : Prop where
  settled : l'.entryK = index (marketAt b k) l'.side
  margin : l'.cachedMm.toNat = mm l' (marketAt b k)
  uncut : Uncut (marketAt b k)
  lock : l'.cachedMm ≤ l'.lockedMm ∨ ∃ l ∈ held a p k, l'.side = l.side ∧ l'.rawBasis.toNat ≤ l.rawBasis.toNat

/-- Every position of the market is as it was, except for those of at most two portfolios, and those are `Kept`. -/
def Few (a b : Chain) (pid dex k : Pubkey) : Prop :=
  ∃ two : List Pubkey, two.length = 2 ∧ ∀ p, PortfolioOf b pid dex p → held b p k = [] ∨ PortfolioOf a pid dex p ∧
    ((∀ l ∈ held b p k, l ∈ held a p k) ∨ p ∈ two ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ Kept a b k p l)

theorem held_same {a b : Chain} {k p : Pubkey} (same : positions b p = positions a p) : held b p k = held a p k := by
  unfold held sided
  rw [same]

theorem portfolio_same {a b : Chain} {pid dex p : Pubkey} (same : b.acctOrEmpty p = a.acctOrEmpty p)
    (is : PortfolioOf b pid dex p) : PortfolioOf a pid dex p := by
  unfold PortfolioOf portfolioAt at is ⊢
  rwa [same] at is

theorem account_same {a b : Chain} {k p : Pubkey} (same : b.acctOrEmpty p = a.acctOrEmpty p) :
    held b p k = held a p k := held_same (by unfold positions; rw [same])

theorem mem_held {c : Chain} {p k : Pubkey} {l : Rec.Leg} :
    l ∈ held c p k ↔ l ∈ positions c p ∧ l.side ≠ SIDE_FLAT ∧ l.market = k := by
  unfold held sided
  rw [List.mem_filter, List.mem_filter]
  simp only [decide_eq_true_eq, and_assoc, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]

/-! ### Trades -/

open Percolator.Core.Audit.TradeText in
/-- A record of an uncut side stands for its units. -/
theorem position_uncut {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (uncut : Uncut (marketAt c k)) {l : Rec.Leg} (mem : l ∈ held c p k) :
    (l.side = SIDE_LONG ∧ position c p k = l.rawBasis.toNat ∨ l.side = SIDE_SHORT ∧
      position c p k = -(l.rawBasis.toNat : Int)) ∧ 0 < l.rawBasis.toNat := by
  obtain ⟨inside, side, at_⟩ := mem_held.mp mem
  have shape := (sane.2.1 p is).2.2.2 l inside
  have one : legsIn c p k = [l] := by
    rcases TradeDone.one_record (k := k) sane is with none_ | ⟨q, one_, q_mem, q_market⟩
    · have : l ∈ legsIn c p k := List.mem_filter.mpr ⟨inside, decide_eq_true at_⟩
      rw [none_] at this
      exact absurd this List.not_mem_nil
    · rw [one_, Lock.one_per_market sane is inside q_mem (q_market.trans at_.symm)]
  have worth : contracts l (marketAt c k) = l.rawBasis.toNat := by
    unfold contracts sideUnits sideContracts
    refine ite_eq_left ?_
    split
    · rw [uncut.1]
      exact UInt64.le_refl _
    · rw [uncut.2]
      exact UInt64.le_refl _
  have pos : 0 < l.rawBasis.toNat := by
    rcases Nat.eq_zero_or_pos l.rawBasis.toNat with z | z
    · exact absurd (shape.2.2.2.2.1.mpr (UInt64.toNat_inj.mp z)) side
    · exact z
  have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
  refine ⟨?_, pos⟩
  unfold position
  rw [one]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, worth]
  rcases shape.2.2.2.1 with flat | long | short
  · exact absurd flat side
  · exact .inl ⟨long, ite_eq_left long⟩
  · refine .inr ⟨short, ?_⟩
    rw [ite_eq_right (by rw [short]; exact ne), ite_eq_left short]

open Percolator.Core.Audit.TradeText in
/-- Who comes out with more than before on that side, or on the other side, has added something. -/
theorem grown_adds (f : Fill) (c : Chain) (p : Pubkey) (now : Int) (two : f.buyer ≠ f.seller)
    (who : p = f.buyer ∧ now = position c p f.market + f.qty ∨ p = f.seller ∧ now = position c p f.market - f.qty)
    (more : 0 < now ∧ position c p f.market < now ∨ now < 0 ∧ now < position c p f.market) : 0 < f.adds c p := by
  have calc_ (B S q : Nat) (first : Bool) (h : if first then B < q else S < q) :
      0 < (q - min q (min B S) - min (q - min q (min B S)) (max B S - min q (min B S))) +
        if first = decide (min q (min B S) < S) then min (q - min q (min B S)) (max B S - min q (min B S)) else 0 := by
    have small : min q (min B S) = min B S ∧ min q (min B S) < q := by
      cases first <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;> omega
    obtain ⟨least, less⟩ := small
    rw [least] at less ⊢
    cases first <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h
    · split
      · omega
      · rename_i c
        have : min B S < S := by simpa using c
        omega
    · split
      · omega
      · rename_i c
        have : ¬ min B S < S := by simpa using c
        omega
  unfold Fill.adds Fill.bothOpen Fill.handedOver Fill.bothClose
  rcases who with ⟨rfl, now_⟩ | ⟨rfl, now_⟩
  · have := calc_ (-position c f.buyer f.market).toNat (position c f.seller f.market).toNat f.qty true (by
      simp only [ite_true]
      omega)
    simpa using this
  · have ne : ¬ f.seller = f.buyer := fun e => two e.symm
    have := calc_ (-position c f.buyer f.market).toNat (position c f.seller f.market).toNat f.qty false (by
      simp only [Bool.false_eq_true, ite_false]
      omega)
    simpa [ne] using this

open Percolator.Core.Audit.TradeText in
theorem trade_kept {d : Deal} {matcher : List Pubkey} (done : TradeDone.Done d matcher)
    (sane : Sane d.before d.pid d.dex) (saneAfter : Sane d.after d.pid d.dex) (k p : Pubkey) (one : p = d.a ∨ p = d.b)
    (uncut : Uncut (marketAt d.before k)) : ∀ l ∈ held d.after p k, l ∈ held d.before p k ∨
      Kept d.before d.after k p l := by
  intro l mem
  obtain ⟨was, is, others⟩ := TradeDone.trader done one
  obtain ⟨inside, side, at_⟩ := mem_held.mp mem
  by_cases traded : k ∈ d.fills.map (·.market)
  rotate_left
  · left
    have : l ∈ legsIn d.after p k := List.mem_filter.mpr ⟨inside, decide_eq_true at_⟩
    rw [others k traded] at this
    exact mem_held.mpr ⟨(List.mem_filter.mp this).1, side, at_⟩
  right
  obtain ⟨f, fmem, rfl⟩ := List.mem_map.mp traded
  have mine : p ∈ [d.a, d.b] := by simpa using one
  have settled := TradeDone.settled_after done sane p mine l inside side
  rw [at_] at settled
  have uncut' : Uncut (marketAt d.after f.market) := TradeDone.stays_uncut done sane f fmem uncut
  refine ⟨settled.1, settled.2.1, uncut', ?_⟩
  obtain ⟨e, g, mb, ms, -, -, zero⟩ := (TradeDone.contracts_moved done sane fmem).moved
  obtain ⟨rfl, rfl⟩ := zero uncut
  rw [Int.add_zero] at mb ms
  have two : f.buyer ≠ f.seller := by
    have ab := done.two
    rcases (done.markets f fmem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ab
    · exact ab.symm
  have who : p = f.buyer ∧ position d.after p f.market = position d.before p f.market + f.qty ∨
      p = f.seller ∧ position d.after p f.market = position d.before p f.market - f.qty := by
    rcases (done.markets f fmem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases one with rfl | rfl
    · exact .inl ⟨h1.symm, h1 ▸ mb⟩
    · exact .inr ⟨h2.symm, h2 ▸ ms⟩
    · exact .inr ⟨h2.symm, h2 ▸ ms⟩
    · exact .inl ⟨h1.symm, h1 ▸ mb⟩
  obtain ⟨now, pos⟩ := position_uncut saneAfter is uncut' mem
  by_cases more : 0 < position d.after p f.market ∧ position d.before p f.market < position d.after p f.market ∨
      position d.after p f.market < 0 ∧ position d.after p f.market < position d.before p f.market
  · left
    have adds := grown_adds f d.before p _ two who more
    exact ((TradeDone.moreNeedsAll done sane p mine).1 (.inl ⟨f, fmem, .inl adds⟩)).2.2 l inside
  right
  -- there was a position on the same side, at least as large
  have some : position d.before p f.market ≠ 0 := by omega
  obtain ⟨q, legs, q_mem, q_at⟩ : ∃ q, legsIn d.before p f.market = [q] ∧ q ∈ positions d.before p ∧
      q.market = f.market := by
    rcases TradeDone.one_record (k := f.market) sane was with none_ | h
    · refine absurd ?_ some
      unfold position
      rw [none_]
      rfl
    · exact h
  have q_side : q.side ≠ SIDE_FLAT := fun flat => some (by
    unfold position
    rw [legs]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, flat]
    rfl)
  have q_held : q ∈ held d.before p f.market := mem_held.mpr ⟨q_mem, q_side, q_at⟩
  obtain ⟨old, posOld⟩ := position_uncut sane was uncut q_held
  refine ⟨q, q_held, ?_⟩
  rcases now with ⟨s, n⟩ | ⟨s, n⟩ <;> rcases old with ⟨s', n'⟩ | ⟨s', n'⟩ <;>
    first
    | exact ⟨s.trans s'.symm, by omega⟩
    | omega

theorem few_trade {op : UInt8} {run : Ptr → SolanaM Unit} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Trades d) (sane : ∀ x, Sane d.c d.pid x) (after : ∀ x, Sane d.committed d.pid x)
    (dex k : Pubkey) (uncut : Uncut (marketAt d.c k)) : Few d.c d.committed d.pid dex k := by
  obtain ⟨home, others, there⟩ := shows
  obtain ⟨t, matcher, rfl, is⟩ := there (sane home)
  obtain ⟨still, done, -⟩ := is.over ok
  refine ⟨[t.a, t.b], rfl, fun p isP => .inr ?_⟩
  by_cases here : dex = t.dex
  rotate_left
  · have same := others dex p here (.inr (.inr (.inl (still.1 ▸ isP))))
    rw [still.1] at same
    exact ⟨portfolio_same same isP, .inl fun l mem => by rwa [account_same same] at mem⟩
  subst here
  have was : PortfolioOf d.c d.pid t.dex p := (TradeDone.kinds_after done p).2.1.mp isP
  refine ⟨was, ?_⟩
  by_cases one : p = t.a ∨ p = t.b
  · exact .inr ⟨by simpa using one, trade_kept done (sane _) (after _) k p one uncut⟩
  · refine .inl fun l mem => ?_
    have same : held d.committed p k = held d.c p k :=
      held_same (TradeDone.untouched done was (fun e => one (.inl e)) fun e => one (.inr e)).1
    exact same ▸ mem

/-! ### Takeover -/

open Percolator.Core.Audit.TakeoverText (Hit positionAt) in
theorem takeover_kept {h : Hit} (done : TakeoverDone.Done h) (sane : Sane h.before h.pid h.dex)
    (saneAfter : Sane h.after h.pid h.dex) (k p : Pubkey) (one : p = h.loser ∨ p = h.taker)
    (uncut : Uncut (marketAt h.before k)) : ∀ l ∈ held h.after p k, l ∈ held h.before p k ∨
      Kept h.before h.after k p l := by
  intro l mem
  obtain ⟨-, -, others, -, -, was⟩ := TakeoverDone.party done one
  obtain ⟨inside, side, at_⟩ := mem_held.mp mem
  have leg : l ∈ TradeText.legsIn h.after p k := List.mem_filter.mpr ⟨inside, decide_eq_true at_⟩
  by_cases traded : k = h.market
  rotate_left
  · left
    rw [others k traded] at leg
    exact mem_held.mpr ⟨(List.mem_filter.mp leg).1, side, at_⟩
  right
  subst traded
  have mine : p ∈ [h.loser, h.taker] := by simpa using one
  have settled := TakeoverDone.settled_after done sane p mine l inside side
  rw [at_] at settled
  have limits := (saneAfter.2.2.1 _ ((TakeoverDone.kinds_after done sane h.market).1.mpr done.records.2.2)).1
  have uncut' : Uncut (marketAt h.after h.market) := by
    have m := TakeoverDone.marketStays done sane
    have oiL : h.m'.oiLong = h.m.oiLong := by rw [m.1]
    have oiS : h.m'.oiShort = h.m.oiShort := by rw [m.1]
    have a : h.m'.oiLong ≤ h.m'.rawBasisLong := limits.2.2.2.1
    have b : h.m'.oiShort ≤ h.m'.rawBasisShort := limits.2.2.2.2.1
    refine ⟨UInt64.le_antisymm a ?_, UInt64.le_antisymm b ?_⟩
    · refine UInt64.le_trans m.2.1 ?_
      rw [show (marketAt h.after h.market).oiLong = h.m.oiLong from oiL]
      exact uncut.1 ▸ UInt64.le_refl _
    · refine UInt64.le_trans m.2.2.1 ?_
      rw [show (marketAt h.after h.market).oiShort = h.m.oiShort from oiS]
      exact uncut.2 ▸ UInt64.le_refl _
  refine ⟨settled.1, settled.2.1, uncut', ?_⟩
  obtain ⟨gains, o, b, op⟩ := TakeoverDone.opened done sane
  obtain ⟨nx, ny, -, s, s', took, added, see, -⟩ := TakeoverDone.seen done sane op
  have only : ∀ {c : Chain} {x : Pubkey} {l : Rec.Leg}, TradeText.legsIn c x h.market = [l] →
      positionAt c x h.market = l := fun e => by
    unfold positionAt
    rw [e]
    rfl
  have here : positionAt h.after p h.market = l := by
    refine only ?_
    have is := (TakeoverDone.kinds_after done sane p).2.1.mpr was
    rcases TradeDone.one_record (k := h.market) saneAfter is with none_ | ⟨q, legs, -, -⟩
    · rw [none_] at leg
      exact absurd leg List.not_mem_nil
    · rw [legs, List.mem_singleton] at leg
      rw [legs, leg]
  rcases one with rfl | rfl
  · right
    have eq : h.x' = l := here
    have sx := see.sideX
    rw [eq] at sx
    have rx := see.rawX
    rw [eq] at rx
    have sidex : l.side = h.x.side := by
      rw [sx]
      refine ite_eq_right fun z => side ?_
      rw [sx, ite_eq_left z]
    refine ⟨h.x, ?_, sidex, by omega⟩
    rcases TradeDone.one_record (k := h.market) sane was with none_ | ⟨q, legs, q_mem, q_at⟩
    · refine absurd ?_ see.some
      unfold Hit.x positionAt
      rw [none_]
      rfl
    · have qx : h.x = q := only legs
      rw [qx]
      exact mem_held.mpr ⟨q_mem, qx ▸ see.some, q_at⟩
  · left
    have eq : h.y' = l := here
    have full := (TakeoverDone.locks op.fine op.steps op.facts).2
    obtain ⟨-, -, mm_, -, lock⟩ := ny.numbers
    rw [eq] at mm_ lock
    rw [mm_, lock, full]
    exact UInt64.le_refl _

theorem few_takeover {op : UInt8} {run : Ptr → SolanaM Unit} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Takes d) (sane : ∀ x, Sane d.c d.pid x) (after : ∀ x, Sane d.committed d.pid x)
    (dex k : Pubkey) (uncut : Uncut (marketAt d.c k)) : Few d.c d.committed d.pid dex k := by
  obtain ⟨home, others, there⟩ := shows
  obtain ⟨h, rfl, is⟩ := there (sane home)
  obtain ⟨still, done, -⟩ := is.over ok
  refine ⟨[h.loser, h.taker], rfl, fun p isP => .inr ?_⟩
  by_cases here : dex = h.dex
  rotate_left
  · have same := others dex p here (.inr (.inr (.inl (still.1 ▸ isP))))
    rw [still.1] at same
    exact ⟨portfolio_same same isP, .inl fun l mem => by rwa [account_same same] at mem⟩
  subst here
  have was : PortfolioOf d.c d.pid h.dex p := (TakeoverDone.kinds_after done (sane _) p).2.1.mp isP
  refine ⟨was, ?_⟩
  by_cases one : p = h.loser ∨ p = h.taker
  · exact .inr ⟨by simpa using one, takeover_kept done (sane _) (after _) k p one uncut⟩
  · refine .inl fun l mem => ?_
    have notM : p ≠ h.market := fun e => by
      have m := done.records.2.2
      have size : Rec.Portfolio.accountSize.toNat = Rec.Market.size.toNat := was.2.1.symm.trans (e ▸ m.2.1)
      exact absurd size (by decide)
    have same : held d.committed p k = held d.c p k :=
      account_same (TakeoverDone.stranger done (fun e => one (.inl e)) (fun e => one (.inr e)) notM)
    exact same ▸ mem

/-! ### Refresh and closing -/

theorem few_portfolio {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (dex k : Pubkey) (after : Sane r.committed r.pid dex) (uncut : Uncut (marketAt r.c k)) :
    Few r.c r.committed r.pid dex k := by
  refine ⟨[r.portfolio.key, r.portfolio.key], rfl, fun p isP => .inr ?_⟩
  obtain ⟨was, unchanged | ⟨mine, -⟩⟩ := g3_portfolios r which h dex p isP
  · exact ⟨was, .inl fun l mem => by rwa [account_same unchanged] at mem⟩
  subst mine
  refine ⟨was, .inr ⟨List.mem_cons_self, fun l' mem => .inr ?_⟩⟩
  have same := g3_committed r which h.1
  have sameP : positions r.committed r.portfolio.key = positions r.after r.portfolio.key := by
    unfold positions
    rw [same]
  have sameM : marketAt r.committed k = marketAt r.after k := by
    unfold marketAt
    rw [same]
  obtain ⟨inside, side, at_⟩ := mem_held.mp mem
  rw [sameP] at inside
  have settled := (Proofs.PortfolioThen.upToDateAfterwards r which h).1 l' inside side
  rw [at_, ← sameM] at settled
  have once := (after.2.1 _ isP).2.2.1
  rw [sameP] at once
  obtain ⟨l, l_mem, -, market, sides, units, moved⟩ := g3_back r which h once l' inside
  have here : l.market = k := market.symm.trans at_
  refine ⟨settled.1, settled.2.1, ?_, .inr ⟨l, mem_held.mpr ⟨l_mem, sides ▸ side, here⟩, sides,
    Nat.le_of_eq (congrArg UInt64.toNat units)⟩⟩
  rw [sameM]
  unfold OnlyMoneyMoved at moved
  rw [here] at moved
  rw [moved]
  change Uncut (marketAt r.c l.market)
  rw [here]
  exact uncut

/-! ### Every instruction -/

theorem few (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (quiet : ¬ UpdatesPrice k e) (uncut : Uncut (marketAt a k)) : Few a b dep.progId dex k := by
  cases e with
  | other q =>
    refine ⟨[k, k], rfl, fun p is => .inr ?_⟩
    have h := settles_by_others dep dex k a b q s p is
    exact ⟨h.1, .inl fun l mem => h.2.1 ▸ mem⟩
  | ours metas sg data calls =>
    have saneA := (Never.reached_sane Never.opsStep s.reached).2
    have saneB := (Never.reached_sane Never.opsStep (LateKeeper.g6_reached_after dep a b _ s.reached s.step)).2
    have entry : dep.entrypoint = Percolator.Core.program := s.reached.1
    by_cases portfolio : byteArrayRead data 0 = IxOp.refreshLeg ∨ byteArrayRead data 0 = IxOp.liquidate
    · refine g3_call dep dex k a b metas sg data calls s portfolio (Q := fun b' => b' = b → Few a b' dep.progId dex k)
        (fun r which h pid same _ now => ?_) rfl
      have := few_portfolio r which h dex k (by rw [pid, now]; exact saneB dex) (by rw [same]; exact uncut)
      rwa [pid, same] at this
    have each : ∀ (op : UInt8) (run : Ptr → SolanaM Unit), Attempt.Routes Percolator.Core.program op run →
        byteArrayRead data 0 = op →
        (∀ d : Attempt run op 0, d.ok → (∀ x, Sane d.c d.pid x) → (∀ x, Sane d.committed d.pid x) →
          Uncut (marketAt d.c k) → Few d.c d.committed d.pid dex k) → Few a b dep.progId dex k :=
      fun op run routed byte goal => Pays.of_call routed (Q := fun b' => b' = b → Few a b' dep.progId dex k) entry byte
        s.step (fun d ok pid same _ _ now => by
          have := goal d ok (fun x => by rw [pid, same]; exact saneA x) (fun x => by rw [pid, now]; exact saneB x)
            (by rw [same]; exact uncut)
          rwa [pid, same] at this) rfl
    by_cases trade : byteArrayRead data 0 = IxOp.trade
    · exact each _ _ Percolator.Core.itself trade fun d ok h h' u =>
        few_trade d ok (TradeSignedAttempts.trades d ok) h h' dex k u
    by_cases matched : byteArrayRead data 0 = IxOp.tradeWithMatcher
    · exact each _ _ Percolator.Core.itself matched fun d ok h h' u =>
        few_trade d ok (TradeWithMatcherAttempts.trades d ok) h h' dex k u
    by_cases takeover : byteArrayRead data 0 = IxOp.takeover
    · exact each _ _ Percolator.Core.itself takeover fun d ok h h' u =>
        few_takeover d ok (TakeoverAttempts.takes d ok) h h' dex k u
    by_cases price : byteArrayRead data 0 = IxOp.updateOracle
    · have unnamed : ∀ m ∈ metas, m.key ≠ k := fun m inMetas e =>
        quiet (by simpa [UpdatesPrice, price] using ⟨m, inMetas, e⟩)
      have h := (g6_other_price dep dex k a b metas sg data calls s price unnamed).2
      exact ⟨[k, k], rfl, fun p is => .inr ⟨(h p is).1, .inl fun l mem => (h p is).2 ▸ mem⟩⟩
    refine ⟨[k, k], rfl, fun p is => ?_⟩
    rcases settles_by_rest dep dex k a b metas sg data calls s (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at portfolio ⊢
      exact ⟨portfolio.1, portfolio.2, trade, matched, takeover, price⟩) p is with none_ | ⟨was, old⟩
    · exact .inl none_
    · exact .inr ⟨was, .inl old⟩

end Percolator.Core.Proofs.QuickKeeper
