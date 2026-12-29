import Percolator.Core.Proofs.TradeAfter
import Percolator.Core.Proofs.TradeSentences

/-!
# The checks on one fill of an accepted trade

`header_ok`: what the program checked of a fill, in the words of the promises (`TradeDone.Header`).
`young_for_one`: if somebody adds contracts, the check of that trader wanted young prices.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeHeader

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Position Purse Tally worth)
open Percolator.Core.Proofs.TradeBatch (Offer Result takers lps batch batch_iff run_ok)
open Percolator.Core.Proofs.TradePurse (addAll topAll)
open Percolator.Core.Proofs.TradeEffects (heldOf more_needs_all)
open Percolator.Core.Proofs.TradeDone (Header YoungFor read bookOf termsOf offerOf)
open Percolator.Core.Proofs.TradeDone (position_before sound_of heldOf_nothing)

/-! ### Who adds contracts needs young prices -/

theorem needs_kept : ∀ {l : List TradePurse.Fill} {p r : Purse}, (addAll p l).eval = .ok r →
    (p.sum.needsInitial = true ∨ ∃ x ∈ l, x.tally.needsInitial = true) → r.sum.needsInitial = true
  | [], p, r, ok, need => by
    simp only [addAll, Scalar.eval_ok_pure] at ok
    subst ok
    exact need.resolve_right fun ⟨_, no, _⟩ => List.not_mem_nil no
  | x :: l, p, r, ok, need => by
    simp only [addAll, Scalar.eval_ok_bind] at ok
    obtain ⟨q, one, rest⟩ := ok
    refine needs_kept rest ?_
    simp only [Purse.add, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at one
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := one
    dsimp only
    rw [Bool.or_eq_true]
    rcases need with need | ⟨y, hy, need⟩
    · exact .inl (.inl need)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl (.inr need)
      · exact .inr ⟨y, hy, need⟩

theorem settled_sum {p r : Purse} (ok : p.settled.eval = .ok r) : r.sum = p.sum := by
  simp only [Purse.settled, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at ok
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := ok
  rfl

theorem topAll_sum : ∀ {l : List Position} {p : Purse}, (topAll p l).1.sum = p.sum
  | [], _ => rfl
  | _ :: l, _ => topAll_sum (l := l)

theorem young_for_one {yT yL : Bool} {p q : Purse} {l : List Offer} {rs : List (Offer × Result)}
    {x y : Purse × List Position} (ok : (batch yT yL p q l).eval = .ok (rs, x, y)) {r : Offer × Result}
    (hr : r ∈ rs) : (r.2.taker.needsInitial = true → yT = true) ∧ (r.2.lp.needsInitial = true → yL = true) := by
  obtain ⟨-, -, ⟨p1, p2, h1, h2, rfl, c1⟩, q1, q2, k1, k2, rfl, c2⟩ := batch_iff.mp ok
  constructor
  · intro need
    refine (more_needs_all c1 (.inl ?_)).1
    rw [topAll_sum, settled_sum h2]
    exact needs_kept h1 (.inr ⟨_, List.mem_map_of_mem hr, need⟩)
  · intro need
    refine (more_needs_all c2 (.inl ?_)).1
    rw [topAll_sum, settled_sum k2]
    exact needs_kept k1 (.inr ⟨_, List.mem_map_of_mem hr, need⟩)

/-! ### One fill -/

/-- What an operation checks of a fill. `x` is the buyer's position, `y` the seller's. -/
structure Checks (f : Fill) (m : Rec.Market) (x y : Position) : Prop where
  sizes : f.qty < 2 ^ 64 ∧ f.price ≤ MAX_PRICE.toNat
  market : m.markPrice ≠ 0 ∧ (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN)
  buyer : f.buyerOnlyReduces = true →
    ∃ held, (worth (bookOf m).short x.short).eval = .ok held ∧ f.qty ≤ held.toNat
  seller : f.sellerOnlyReduces = true →
    ∃ held, (worth (bookOf m).long y.long).eval = .ok held ∧ f.qty ≤ held.toNat

variable {d : Deal} {f : Fill}

/-- **The header checks.** `young`: unless both only close, somebody needs initial margin. -/
theorem header_ok (sane : Sane d.before d.pid d.dex)
    (records : PortfolioOf d.before d.pid d.dex d.a ∧ PortfolioOf d.before d.pid d.dex d.b) (two : d.a ≠ d.b)
    (isM : MarketOf d.before d.pid d.dex f.market)
    (sides : f.buyer = d.a ∧ f.seller = d.b ∨ f.buyer = d.b ∧ f.seller = d.a)
    (checks : Checks f (f.m d.before) (read d.before f.buyer f.market) (read d.before f.seller f.market))
    {r : Result} (run : (offerOf d f).run.eval = .ok r)
    (young : r.taker.needsInitial = true ∨ r.lp.needsInitial = true →
      (f.m d.before).status = STATUS_ACTIVE → Young d.before (f.m d.before)) : Header d.before f := by
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller ∧
      f.buyer ≠ f.seller := by
    rcases sides with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact ⟨records.1, records.2, two⟩
    · rw [h1, h2]
      exact ⟨records.2, records.1, two.symm⟩
  have sound := sound_of sane isB.1 isB.2.1 isB.2.2 isM
  -- the fill, with the buyer first
  obtain ⟨m', a', b', ta, tb, filled, needs⟩ : ∃ m' a' b' ta tb, TradeFill.Filled (termsOf (f.m d.before))
      ⟨UInt64.ofNat f.qty, UInt64.ofNat f.price⟩ d.before.slot (bookOf (f.m d.before)) m'
          (read d.before f.buyer f.market)
      (read d.before f.seller f.market) a' b' ta tb ∧ (ta.needsInitial = true ∨ tb.needsInitial = true →
        r.taker.needsInitial = true ∨ r.lp.needsInitial = true) := by
    have ok := run_ok run
    unfold offerOf at ok
    dsimp only at ok
    rcases sides with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left (decide_eq_true h1)] at ok
      rw [h1, h2]
      exact ⟨_, _, _, _, _, ok, id⟩
    · rw [ite_eq_right (by rw [h1]; simpa using two.symm)] at ok
      rw [h1, h2]
      exact ⟨_, _, _, _, _, ok, Or.symm⟩
  obtain ⟨short, long, -, -, -, -, -, -, -, hs, hl, pos, -, -, more, -⟩ := filled.parts
  have hs : short.toNat = heldOf (bookOf (f.m d.before)).short (read d.before f.buyer f.market).short := hs
  have hl : long.toNat = heldOf (bookOf (f.m d.before)).long (read d.before f.seller f.market).long := hl
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := UInt64.toNat_ofNat_of_lt' checks.sizes.1
  have pos := UInt64.lt_iff_toNat_lt.mp pos
  dsimp only at pos
  rw [qty] at pos
  have zero : (0 : UInt64).toNat = 0 := rfl
  have market : marketAt d.before f.market = f.m d.before := rfl
  have buyerAt := position_before (k := f.market) sane isB.1
  have sellerAt := position_before (k := f.market) sane isB.2.1
  rw [market] at buyerAt sellerAt
  unfold Proofs.TradeEffects.position at buyerAt sellerAt
  have one := sound.oneSide
  have buyerShort : (-position d.before f.buyer f.market).toNat = short.toNat := by
    rw [buyerAt, hs]
    rcases one.1 with z | z
    · rw [z, heldOf_nothing]
      omega
    · rw [z, heldOf_nothing]
      omega
  have sellerLong : (position d.before f.seller f.market).toNat = long.toNat := by
    rw [sellerAt, hl]
    rcases one.2 with z | z
    · rw [z, heldOf_nothing]
      omega
    · rw [z, heldOf_nothing]
      omega
  refine ⟨checks.sizes, ⟨?_, checks.market.2⟩, ⟨fun only => ?_, fun only => ?_⟩, fun opens active => ?_⟩
  · have := checks.market.1
    refine UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun z => this (UInt64.toNat_inj.mp z))
  · obtain ⟨held, is, le⟩ := checks.buyer only
    have : held.toNat = heldOf (bookOf (f.m d.before)).short (read d.before f.buyer f.market).short :=
      TradeFill.worth_ok is
    omega
  · obtain ⟨held, is, le⟩ := checks.seller only
    have : held.toNat = heldOf (bookOf (f.m d.before)).long (read d.before f.seller f.market).long :=
      TradeFill.worth_ok is
    omega
  · refine young (needs (more.resolve_left fun all => ?_)) active
    have closes := (TradeMoney.split_ok (UInt64.ofNat f.qty) short long).1
    dsimp only at all
    rw [all, qty] at closes
    unfold Fill.bothClose at opens
    rw [buyerShort, sellerLong] at opens
    omega

end Percolator.Core.Proofs.TradeHeader
