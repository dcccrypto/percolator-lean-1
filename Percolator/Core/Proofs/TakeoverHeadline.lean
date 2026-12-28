import Percolator.Core.Proofs.LockRows
import Percolator.Core.Proofs.PaysRows
import Percolator.Core.Proofs.UntouchedRows
import Percolator.Core.Proofs.TakeoverBooked
import Percolator.Core.Proofs.TakeoverSigned

/-!
# A takeover and the promises of the front page: 2a, 2b and 4c
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.Headline
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (termsOf bookOf read purseOf one_record positionOf Stored SameAccount)
open Percolator.Core.Proofs.Settle (sub_toNat)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)

/-! ### 2a and 2b -/

/-- **2b for a takeover**: no market's money falls. -/
theorem paysOnlyItsOwn {h : Hit} (done : Done h) {dex k : Pubkey} (sane : Sane h.before h.pid dex)
    (is : MarketOf h.before h.pid dex k)
    (falls : owedBy h.after h.pid dex k < owedBy h.before h.pid dex k) : False := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  by_cases traded : k = h.market
  · have here : dex = h.dex := is.2.2.2.symm.trans (traded ▸ done.records.2.2.2.2.2)
    rw [here] at sane
    rw [traded, market_money done sane dex] at falls
    exact Nat.lt_irrefl _ falls
  have no (p : Pubkey) (was : PortfolioOf h.before h.pid h.dex p) : k ≠ p := fun e =>
    sizes (was.2.1.symm.trans (e ▸ is.2.1))
  have same := stranger done (no _ done.records.1) (no _ done.records.2.1) traded
  simp only [owedBy, MarketOf, PortfolioOf, marketAt, portfolioAt, same] at falls
  exact Nat.lt_irrefl _ falls

/-- **2a for a takeover**: whoever is not the taker and has nothing in this market is left as before. The one who is
    taken over has a position in it, and the call passes that market. -/
theorem untouched {h : Hit} (done : Done h) {dex p : Pubkey} (sane : Sane h.before h.pid dex)
    (is : PortfolioOf h.before h.pid dex p) (taker : p ≠ h.taker) (out : h.market ∉ marketKeys h.before p) :
    Untouch.Left h.before h.after p := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have loser : p ≠ h.loser := fun e => by
    have here : dex = h.dex := OtherDexes.one_dex (.inr is) (.inr (e ▸ done.records.1))
    rw [here] at sane
    obtain ⟨gains, o, b, f⟩ := filled done sane
    refine out (e ▸ ?_)
    have some : legsIn h.before h.loser h.market ≠ [] := fun none_ => by
      have zero : h.pos.long + h.pos.short = 0 := by
        unfold Hit.pos TradeDone.read
        rw [none_]
        rfl
      have all := f.facts
      have held := all.held
      have pos := UInt64.lt_iff_toNat_lt.mp f.steps.held.2
      have z : (0 : UInt64).toNat = 0 := rfl
      have x : (inputOf h gains).x = h.pos := by simp only [inputOf, Hit.pos]
      rw [x, zero, z, TakeoverPiece.worth_zero] at held
      rw [held, z] at pos
      exact Nat.lt_irrefl 0 pos
    obtain ⟨l, inside⟩ := List.exists_mem_of_ne_nil _ some
    obtain ⟨mine, at_⟩ := List.mem_filter.mp inside
    exact List.mem_map.mpr ⟨l, mine, of_decide_eq_true at_⟩
  have notM : p ≠ h.market := fun e => sizes (is.2.1.symm.trans (e ▸ done.records.2.2.2.1))
  exact Untouch.same_data (by rw [stranger done loser taker notM])

/-- **2a from the premises of the row**: somebody who did not sign and whose markets are not passed stays. -/
theorem untouched_signed {h : Hit} {dex p : Pubkey} {metas sg data calls} (done : Done h)
    (signed : Signed h (.ours metas sg data calls)) (sane : Sane h.before h.pid dex)
    (is : PortfolioOf h.before h.pid dex p) (owner : (portfolioAt h.before p).owner ∉ sg)
    (keys : ∀ k ∈ marketKeys h.before p, ∀ m ∈ metas, m.key ≠ k) : Untouch.Left h.before h.after p := by
  obtain ⟨metas', sg', data', calls', same, taker, named⟩ := signed.named
  cases same
  refine untouched done sane is (fun e => owner (e ▸ taker)) fun inside => ?_
  obtain ⟨m, mem, key⟩ := named h.market (by simp)
  exact keys _ inside m mem key

/-! ### 4c -/

/-- Lock that stays is at least the share of the units that stay. -/
theorem share_stays {lock had took fee new mm : Nat} (_le : took ≤ had) (fee_ : fee ≤ lock * took / had)
    (stays : min (lock - fee) mm ≤ new) : min (lock * (had - took) / had) mm ≤ new := by
  have part : lock * (had - took) / had ≤ lock - fee := by
    have q : lock * took / had * had ≤ lock * took := Nat.div_mul_le_self _ _
    have : lock * (had - took) / had ≤ lock - lock * took / had := by
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm had lock,
        Nat.mul_comm had (lock * took / had)]
      omega
    omega
  omega

/-- What is left of the loser's position, and what the fee may be. -/
theorem taken_share {i : Input} {o : Output} {b : Between} (fine : TakeoverMoney.Fine i)
    (all : TakeoverMoney.Facts i o b) : ∃ took : UInt64,
    took.toNat ≤ (i.x.long + i.x.short).toNat ∧
    b.x.long.toNat + b.x.short.toNat = (i.x.long + i.x.short).toNat - took.toNat ∧
    b.fee.toNat ≤ i.x.lock.toNat * took.toNat / (i.x.long + i.x.short).toNat := by
  obtain ⟨s', took, added, hand, moved, -, -, fee⟩ := all.hand
  have enough := moved.enough
  have z : (0 : UInt64).toNat = 0 := rfl
  refine ⟨took, enough, ?_, by omega⟩
  have after := hand.sides
  by_cases c : i.x.long = 0
  · rw [ite_eq_right (show ¬ ({ i.x with lock := i.x.lock - b.fee } : Position).long ≠ 0 from fun ne => ne c)]
      at after
    obtain ⟨-, -, es, el, -⟩ := after
    have le : took.toNat ≤ i.x.short.toNat := by
      rw [c, UInt64.zero_add] at enough
      exact enough
    rw [el, es, z, Nat.zero_add, c, UInt64.zero_add]
    exact sub_toNat le
  · rw [ite_eq_left (show ({ i.x with lock := i.x.lock - b.fee } : Position).long ≠ 0 from c)] at after
    obtain ⟨-, -, el, es, -⟩ := after
    have sh := fine.loser.oneSide.resolve_left c
    have le : took.toNat ≤ i.x.long.toNat := by
      rw [sh, UInt64.add_zero] at enough
      exact enough
    rw [el, es, z, Nat.add_zero, sh, UInt64.add_zero]
    exact sub_toNat le

/-- After a takeover the loser keeps the share of their lock that stays with their units, and the taker's lock is
    full. -/
theorem locks {i : Input} {o : Output} {b : Between} (fine : TakeoverMoney.Fine i) (s : Steps i o b)
    (all : TakeoverMoney.Facts i o b) :
    min (i.x.lock.toNat * (o.x.long.toNat + o.x.short.toNat) / (i.x.long + i.x.short).toNat) o.x.mm.toNat ≤
      o.x.lock.toNat ∧ o.y.lock = o.y.mm := by
  obtain ⟨took, le, units, fee⟩ := taken_share fine all
  obtain ⟨s', took', added, hand, -⟩ := all.hand
  have lx := all.loser.same
  have l1 := all.loser.lock.1
  have calm := hand.loser.lock
  dsimp only at calm
  have paid := sub_toNat all.fee
  refine ⟨?_, ?_⟩
  · have e1 : o.x.long = b.x.long := by rw [lx]
    have e2 : o.x.short = b.x.short := by rw [lx]
    have e3 : o.x.mm = b.x.mm := by rw [lx]
    rw [e1, e2, e3, units]
    refine share_stays le fee ?_
    rw [paid] at calm
    omega
  · have y1 := all.taker.locked
    have y2 := all.taker.allMm
    have y3 := all.taker.lock.2.1
    have ymm : o.y.mm = b.y.mm := by rw [all.taker.same]
    have full : o.q.locked = o.q.allMm := (TakeoverPiece.canCarry_iff.mp s.carries).2.1
    have others := fine.q.others
    have f := congrArg UInt64.toNat full
    refine UInt64.toNat_inj.mp ?_
    have m := congrArg UInt64.toNat ymm
    omega

/-- **4c for a takeover.** -/
theorem lockStaysWithUnits {h : Hit} (done : Done h) {dex p : Pubkey} (sane : Sane h.before h.pid dex)
    (is : PortfolioOf h.before h.pid dex p) : Lock.Holds h.before h.after p := by
  intro l first l' second market same
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have inBefore := (List.mem_filter.mp first).1
  have inAfter := (List.mem_filter.mp second).1
  -- a record that is as before keeps its lock
  have keep (held : l' ∈ positions h.before p) :
      min ((l.lockedMm.toNat - (-(booked h.before l)).toNat) * l'.rawBasis.toNat / l.rawBasis.toNat)
        l'.cachedMm.toNat ≤ l'.lockedMm.toNat := by
    have eq := Lock.one_per_market sane is inBefore held market
    subst eq
    refine Nat.le_trans (Nat.min_le_left _ _) (Nat.div_le_of_le_mul ?_)
    rw [Nat.mul_comm l'.rawBasis.toNat]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  by_cases party_ : p = h.loser ∨ p = h.taker
  rotate_left
  · have notM : p ≠ h.market := fun e => sizes (is.2.1.symm.trans (e ▸ done.records.2.2.2.1))
    have acct := stranger done (fun e => party_ (.inl e)) (fun e => party_ (.inr e)) notM
    refine keep ?_
    unfold positions at inAfter ⊢
    rwa [acct] at inAfter
  obtain ⟨-, -, others, -, -, was⟩ := party done party_
  have here : dex = h.dex := OtherDexes.one_dex (.inr is) (.inr was)
  rw [here] at sane
  by_cases traded : l.market = h.market
  rotate_left
  · have legs := others l.market traded
    have held : l' ∈ positions h.before p := by
      have : l' ∈ legsIn h.after p l.market := List.mem_filter.mpr ⟨inAfter, decide_eq_true market⟩
      rw [legs] at this
      exact (List.mem_filter.mp this).1
    exact keep held
  obtain ⟨gains, o, b, f⟩ := filled done sane
  have fine_ := f.fine
  have all := f.facts
  have both := locks fine_ f.steps all
  have legOne : legsIn h.before p h.market = [l] := by
    rcases one_record (k := h.market) sane was with none_ | ⟨q, one_, q_mem, q_market⟩
    · have : l ∈ legsIn h.before p h.market := List.mem_filter.mpr ⟨inBefore, decide_eq_true traded⟩
      rw [none_] at this
      exact absurd this List.not_mem_nil
    · rw [one_, Lock.one_per_market sane was inBefore q_mem (q_market.trans traded.symm)]
  have readIs : TradeDone.read h.before p h.market = positionOf l := by
    unfold TradeDone.read
    rw [legOne]
  have after : l' ∈ legsIn h.after p h.market :=
    List.mem_filter.mpr ⟨inAfter, decide_eq_true (market.trans traded)⟩
  have record (y : Position) (stored : Stored h.after p h.market h.m.marketId y) :
      l'.rawBasis = y.long + y.short ∧ l'.cachedMm = y.mm ∧ l'.lockedMm = y.lock := by
    unfold Stored at stored
    split at stored
    · rw [stored] at after
      exact absurd after List.not_mem_nil
    obtain ⟨q, q_is, holds⟩ := stored
    rw [q_is, List.mem_singleton] at after
    subst after
    obtain ⟨raw, -, -, cmm, -, locked⟩ := holds.numbers
    exact ⟨raw, cmm, locked⟩
  by_cases loser : p = h.loser
  rotate_left
  · have taker : p = h.taker := party_.resolve_left loser
    subst taker
    obtain ⟨-, cmm, locked⟩ := record o.y f.taker.here
    refine Nat.le_trans (Nat.min_le_right _ _) ?_
    rw [cmm, locked, both.2]
    exact Nat.le_refl _
  subst loser
  obtain ⟨raw, cmm, locked⟩ := record o.x f.loser.here
  have ix : (inputOf h gains).x = positionOf l := by
    rw [← readIs]
    simp only [inputOf]
  have key := both.1
  rw [ix] at key
  have oneSide : o.x.long = 0 ∨ o.x.short = 0 := by
    obtain ⟨y, side, st, -⟩ := stored done sane f (.inl rfl)
    have r1 := (record y st).1
    have so := sound done sane b.fee
    have both_ := Proofs.TradeEffects.one_side_after f.run so
    have bx : b.x.long = 0 ∨ b.x.short = 0 := by
      by_cases c : h.pos.long = 0
      · simp only [c, ↓reduceIte] at both_
        exact both_.1
      · simp only [c, ↓reduceIte] at both_
        exact both_.2
    rw [all.loser.same]
    exact bx
  have units : l'.rawBasis.toNat = o.x.long.toNat + o.x.short.toNat := by
    rw [raw]
    rcases oneSide with z | z <;> rw [z]
    · rw [UInt64.zero_add]
      exact (Nat.zero_add _).symm
    · rw [UInt64.add_zero]
      rfl
  have sideNow : l.side ≠ SIDE_FLAT := of_decide_eq_true (List.mem_filter.mp first).2
  have shape := (sane.2.1 _ was).2.2.2 l inBefore
  have old : ((positionOf l).long + (positionOf l).short) = l.rawBasis := by
    have d : SIDE_LONG ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG := by decide
    rcases shape.2.2.2.1 with flat | long | short
    · exact absurd flat sideNow
    · simp only [positionOf, long, d.1, ite_true, ite_false, UInt64.add_zero]
    · simp only [positionOf, short, d.2, ite_true, ite_false, UInt64.zero_add]
  rw [old] at key
  rw [cmm, locked, units]
  have lock : (positionOf l).lock = l.lockedMm := rfl
  rw [lock] at key
  refine Nat.le_trans ?_ key
  have le : (l.lockedMm.toNat - (-(booked h.before l)).toNat) * (o.x.long.toNat + o.x.short.toNat) /
      l.rawBasis.toNat ≤ l.lockedMm.toNat * (o.x.long.toNat + o.x.short.toNat) / l.rawBasis.toNat :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have sum : (o.x.long + o.x.short).toNat = o.x.long.toNat + o.x.short.toNat := by
    rw [← raw]
    exact units
  omega

end Percolator.Core.Proofs.TakeoverDone
