import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.DexSol
import Percolator.Core.Audit.ExactCounts
import Percolator.Core.Proofs.ExactCounts
import Percolator.Core.Proofs.GrowthStep
import Percolator.Core.Proofs.TradeKeeps
import Percolator.Core.Proofs.TakeoverSane
import Percolator.Core.Proofs.TakeoverTaker
import Percolator.Core.Proofs.MarginBound

/-!
# What a takeover owes the histories, from `TakeoverDone.Done`

`Sane` in every DEX and the rules of lent cross-margin buffer (`keepsSane`), `ExactCounts`, and only the taker's
position can grow (`growth`). That a market stays one is in `MarketTrade.lean`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Never
open Percolator.Core.Audit.Resolve (Covered)
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (read own open1 counts_of one_record positionOf Stored SameAccount)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)
open LeanSVM.Verify.DslArith LeanSVM.Verify.Query
open Percolator.Core.Proofs.Settle (sub_toNat)

/-! ### `Sane` -/

/-- `Sane` is true again. `once`: no portfolio of the two holds a market number twice afterwards. -/
theorem sane_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex)
    (once : ∀ p ∈ [h.loser, h.taker], ((positions h.after p).map (·.marketId)).Nodup) :
    Sane h.after h.pid h.dex := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have summed : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf h.after h.pid h.dex p) →
      ∀ k, MarketOf h.after h.pid h.dex k → let m := marketAt h.after k
        heldIn h.after ps k (units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
        heldIn h.after ps k (units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
        heldIn h.after ps k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
        heldIn h.after ps k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
    intro ps nodup all k isM
    have isM0 := (kinds_after done sane k).1.mp isM
    have before (ps : List Pubkey) (nodup : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf h.before h.pid h.dex p) :=
      sane.1 ps nodup all k isM0
    by_cases traded : k = h.market
    · subst traded
      obtain ⟨c1, c2, c3, c4⟩ := counted done sane
      exact ⟨sum_stays done sane (fun ps n a => (before ps n a).1) c1 ps nodup all,
        sum_stays done sane (fun ps n a => (before ps n a).2.1) c2 ps nodup all,
        sum_stays done sane (fun ps n a => (before ps n a).2.2.1) c3 ps nodup all,
        sum_stays done sane (fun ps n a => (before ps n a).2.2.2) c4 ps nodup all⟩
    have two : ¬ (k = h.loser ∨ k = h.taker) := fun x => by
      have isP := (party done x).2.2.2.2.2
      exact sizes (isP.2.1.symm.trans isM0.2.1)
    have acct := stranger done (fun e => two (.inl e)) (fun e => two (.inr e)) traded
    have m : marketAt h.after k = marketAt h.before k := by
      unfold marketAt
      rw [acct]
    have same (g : Rec.Leg → Nat) : heldIn h.after ps k g ≤ heldIn h.before
        (ps.filter fun _ => true) k g := by
      rw [List.filter_eq_self.mpr fun _ _ => rfl]
      refine Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun p hp => ?_))
      have isP := (kinds_after done sane p).2.1.mp (all p hp)
      by_cases x : p = h.loser ∨ p = h.taker
      · show (((positions h.after p).filter (·.market = k)).map g).sum =
          (((positions h.before p).filter (·.market = k)).map g).sum
        have keep := (party done x).2.2.1 k traded
        unfold legsIn at keep
        rw [keep]
      · have notM : p ≠ h.market := fun e => by
          have isM := done.records.2.2
          rw [← e] at isM
          exact sizes (isP.2.1.symm.trans isM.2.1)
        have acct := stranger done (fun e => x (.inl e)) (fun e => x (.inr e)) notM
        unfold positions
        rw [acct]
    have old : ∀ p ∈ ps, PortfolioOf h.before h.pid h.dex p := fun p hp =>
      (kinds_after done sane p).2.1.mp (all p hp)
    have b := before ps nodup old
    have all_ : (ps.filter fun _ => true) = ps := List.filter_eq_self.mpr fun _ _ => rfl
    rw [all_] at same
    dsimp only
    rw [m]
    exact ⟨Nat.le_trans (same _) b.1, Nat.le_trans (same _) b.2.1, Nat.le_trans (same _) b.2.2.1,
      Nat.le_trans (same _) b.2.2.2⟩
  have limited : ∀ k, MarketOf h.after h.pid h.dex k →
      Limits (marketAt h.after k) ∧ (marketAt h.after k).premiumSlot.toNat ≤ h.after.slot.toNat := by
    intro k isM
    rw [done.slot]
    have isM0 := (kinds_after done sane k).1.mp isM
    by_cases traded : k = h.market
    · subst traded
      exact ⟨limits_after done sane, by rw [premiumSlot_after done sane]; exact sane.premiumPast _ isM0⟩
    have two : ¬ (k = h.loser ∨ k = h.taker) := fun x => by
      have isP := (party done x).2.2.2.2.2
      exact sizes (isP.2.1.symm.trans isM0.2.1)
    have acct := stranger done (fun e => two (.inl e)) (fun e => two (.inr e)) traded
    have m : marketAt h.after k = marketAt h.before k := by
      unfold marketAt
      rw [acct]
    rw [m]
    exact ⟨sane.limits k isM0, sane.premiumPast k isM0⟩
  refine ⟨summed, fun p isP => ?_, limited, fun k is => ?_⟩
  · have isP0 := (kinds_after done sane p).2.1.mp isP
    have shape := sane.2.1 p isP0
    have stays (k : Pubkey) (isM : MarketOf h.before h.pid h.dex k) := (kinds_after done sane k).2.2.2 isM
    have old (l : Rec.Leg) (mem : l ∈ positions h.before p) :
        MarketOf h.after h.pid h.dex l.market ∧ l.marketId = (marketAt h.after l.market).marketId ∧
        (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧ (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
        (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
        (l.side ≠ SIDE_FLAT → (marketAt h.after l.market).status ≠ STATUS_RESOLVED) ∧
        l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 := by
      obtain ⟨m, id, rest⟩ := shape.2.2.2 l mem
      exact ⟨(kinds_after done sane _).1.mpr m, by rw [(stays _ m).1]; exact id, rest.1, rest.2.1, rest.2.2.1,
        fun x => by rw [(stays _ m).2]; exact rest.2.2.2.1 x, rest.2.2.2.2⟩
    by_cases two : p = h.loser ∨ p = h.taker
    case neg =>
      have notM : p ≠ h.market := fun e => by
        have isM := done.records.2.2
        rw [← e] at isM
        exact sizes (isP0.2.1.symm.trans isM.2.1)
      have acct := stranger done (fun e => two (.inl e)) (fun e => two (.inr e)) notM
      have pos : positions h.after p = positions h.before p := by
        unfold positions
        rw [acct]
      refine ⟨by rw [acct]; exact shape.1, by rw [acct]; exact shape.2.1, by rw [pos]; exact shape.2.2.1,
        fun l hl => ?_⟩
      rw [pos] at hl
      exact old l hl
    case pos =>
      obtain ⟨-, -, others, free, sums, -⟩ := party done two
      refine ⟨sums, free, once p (by simpa using two), fun l hl => ?_⟩
      have inLegs : l ∈ legsIn h.after p l.market := by
        unfold legsIn
        exact List.mem_filter.mpr ⟨hl, decide_eq_true rfl⟩
      by_cases traded : l.market = h.market
      case neg =>
        rw [others _ traded] at inLegs
        unfold legsIn at inLegs
        exact old l (List.mem_filter.mp inLegs).1
      case pos =>
        obtain ⟨gains, other, o, b, f⟩ := filled done sane
        obtain ⟨y, oneSide, stored, -⟩ := stored done sane f two
        rw [traded] at inLegs ⊢
        have isM := done.records.2.2
        unfold Stored at stored
        split at stored
        · rw [stored] at inLegs
          cases inLegs
        rename_i kept
        obtain ⟨l0, e, holds⟩ := stored
        rw [e, List.mem_singleton] at inLegs
        subst inLegs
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
            · rw [ite_eq_right (fun x => x a), ite_eq_right (fun x => x b), a, b]
              exact ⟨fun _ => rfl, fun _ => rfl⟩
            · rw [ite_eq_right (fun x => x a), ite_eq_left b, a, UInt64.zero_add]
              exact ⟨fun x => absurd x.symm d_.2, fun x => absurd x b⟩
          · rw [ite_eq_left a, oneSide.resolve_left a, UInt64.add_zero]
            exact ⟨fun x => absurd x.symm d_.1, fun x => absurd x a⟩
        have small : l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 := by
          by_cases flat : l.side = SIDE_FLAT
          · obtain ⟨mm0, im0⟩ := MarginBound.flat_none sums hl flat
            rw [mm0, im0]
            exact ⟨Nat.zero_le _, Nat.zero_le _⟩
          · have inAfter := (kinds_after done sane _).1.mpr isM
            have held := summed [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ isP) h.market inAfter
            have own_ : h.market = l.market := holds.place.2.1.symm
            rw [own_] at held inAfter
            have inside := MarginBound.inside hl side3 flatIff held.1 held.2.1
            have bound := MarginBound.margins_le l _ (limited _ inAfter).1 inside
            have now_ := settled_after done sane p (by simpa using two) l hl flat
            rw [now_.2.1, now_.2.2]
            exact bound
        refine ⟨(kinds_after done sane _).1.mpr isM, ?_, ?_, side3, flatIff, fun _ => ?_, small.1, small.2⟩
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
          intro r
          have active : (marketAt h.before h.market).status = STATUS_ACTIVE := done.active.1
          rw [active] at r
          exact absurd r (by decide)
  · rcases is with ⟨eDex, isDex⟩ | is
    · exact dex_rich (sane.2.2.2 k) eDex isDex (dex_after done sane isDex)
    have is0 : MarketOf h.before h.pid h.dex k ∨ PortfolioOf h.before h.pid h.dex k :=
      is.imp (kinds_after done sane k).1.mp (kinds_after done sane k).2.1.mp
    rw [(kinds_after done sane k).2.2.1 is0]
    exact sane.2.2.2 k (.inr is0)

/-! ### Every DEX -/

/-- A takeover changes no market and no portfolio of another DEX. -/
theorem other_dex {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {dex : Pubkey} (ne : dex ≠ h.dex)
    (k : Pubkey) :
    (MarketOf h.after h.pid dex k ∨ MarketOf h.before h.pid dex k ∨ PortfolioOf h.after h.pid dex k ∨
      PortfolioOf h.before h.pid dex k) → h.after.acctOrEmpty k = h.before.acctOrEmpty k := by
  intro any
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have notRecord (rec_ : MarketOf h.before h.pid h.dex k ∨ PortfolioOf h.before h.pid h.dex k) : False := by
    have after : MarketOf h.after h.pid h.dex k ∨ PortfolioOf h.after h.pid h.dex k :=
      rec_.imp (kinds_after done sane k).1.mpr (kinds_after done sane k).2.1.mpr
    rcases any with x | x | x | x
    · rcases after with a | a
      · exact ne (x.2.2.2.symm.trans a.2.2.2)
      · exact sizes (a.2.1.symm.trans x.2.1)
    · rcases rec_ with a | a
      · exact ne (x.2.2.2.symm.trans a.2.2.2)
      · exact sizes (a.2.1.symm.trans x.2.1)
    · rcases after with a | a
      · exact sizes (x.2.1.symm.trans a.2.1)
      · exact ne (x.2.2.2.symm.trans a.2.2.2)
    · rcases rec_ with a | a
      · exact sizes (x.2.1.symm.trans a.2.1)
      · exact ne (x.2.2.2.symm.trans a.2.2.2)
  exact stranger done (fun e => notRecord (e ▸ .inr done.records.1)) (fun e => notRecord (e ▸ .inr done.records.2.1))
    (fun e => notRecord (e ▸ .inl done.records.2.2))

/-- What is true in another DEX stays true. -/
theorem sane_other {h : Hit} (done : Done h) (sane0 : Sane h.before h.pid h.dex) {dex : Pubkey} (ne : dex ≠ h.dex)
    (sane : Sane h.before h.pid dex) : Sane h.after h.pid dex := by
  have keep := other_dex done sane0 ne
  have market (k : Pubkey) : MarketOf h.after h.pid dex k ↔ MarketOf h.before h.pid dex k := by
    constructor <;> intro h
    · have e := keep k (.inl h)
      unfold MarketOf marketAt at h ⊢
      rwa [e] at h
    · have e := keep k (.inr (.inl h))
      unfold MarketOf marketAt at h ⊢
      rwa [e]
  have portfolio (k : Pubkey) : PortfolioOf h.after h.pid dex k ↔ PortfolioOf h.before h.pid dex k := by
    constructor <;> intro h
    · have e := keep k (.inr (.inr (.inl h)))
      unfold PortfolioOf portfolioAt at h ⊢
      rwa [e] at h
    · have e := keep k (.inr (.inr (.inr h)))
      unfold PortfolioOf portfolioAt at h ⊢
      rwa [e]
  have marketSame (k : Pubkey) (isM : MarketOf h.before h.pid dex k) : marketAt h.after k = marketAt h.before k := by
    unfold marketAt
    rw [keep k (.inr (.inl isM))]
  refine ⟨fun ps nodup all k isM => ?_, fun p isP => ?_, fun k isM => ?_, fun k is => ?_⟩
  · have isM0 := (market k).mp isM
    have all0 : ∀ p ∈ ps, PortfolioOf h.before h.pid dex p := fun p hp => (portfolio p).mp (all p hp)
    have held (g : Rec.Leg → Nat) : heldIn h.after ps k g = heldIn h.before ps k g := by
      unfold heldIn
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      unfold positions
      rw [keep p (.inr (.inr (.inr (all0 p hp))))]
    dsimp only
    rw [marketSame k isM0, held, held, held, held]
    exact sane.1 ps nodup all0 k isM0
  · have isP0 := (portfolio p).mp isP
    have acct := keep p (.inr (.inr (.inr isP0)))
    have pos : positions h.after p = positions h.before p := by unfold positions; rw [acct]
    have shape := sane.2.1 p isP0
    refine ⟨by rw [acct]; exact shape.1, by rw [acct]; exact shape.2.1, by rw [pos]; exact shape.2.2.1,
      fun l hl => ?_⟩
    rw [pos] at hl
    obtain ⟨m, rest⟩ := shape.2.2.2 l hl
    exact ⟨(market _).mpr m, by rw [marketSame _ m]; exact rest⟩
  · have isM0 := (market k).mp isM
    rw [marketSame k isM0, done.slot]
    exact ⟨sane.limits k isM0, sane.premiumPast k isM0⟩
  · rcases is with ⟨eDex, isDex⟩ | is
    · exact dex_rich (sane.2.2.2 k) eDex isDex (dex_after done sane0 isDex)
    have is0 : MarketOf h.before h.pid dex k ∨ PortfolioOf h.before h.pid dex k :=
      is.imp (market k).mp (portfolio k).mp
    rw [keep k (is0.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h))))]
    exact sane.2.2.2 k (.inr is0)

/-- **A takeover keeps what is always true**, in every DEX, and the rules of lent cross-margin buffer. `once`: no
    portfolio of the two holds a market number twice afterwards. -/
theorem keepsSane {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex)
    (once : ∀ p ∈ [h.loser, h.taker], ((positions h.after p).map (·.marketId)).Nodup) :
    (∀ dex, Sane h.before h.pid dex → Sane h.after h.pid dex) ∧
    (∀ dex, (∀ k, MarketOf h.before h.pid dex k → Lending (marketAt h.before k)) →
      ∀ k, MarketOf h.after h.pid dex k → Lending (marketAt h.after k)) := by
  refine ⟨fun dex s => ?_, fun dex old k isM => ?_⟩
  · by_cases e : dex = h.dex
    · rw [e]
      exact sane_after done sane once
    · exact sane_other done sane e s
  by_cases traded : k = h.market
  · subst traded
    have isM0 := done.records.2.2
    have same : dex = h.dex := isM.2.2.2.symm.trans ((kinds_after done sane h.market).1.mpr isM0).2.2.2
    exact lending_after done sane (old _ (same ▸ isM0))
  have keep : h.after.acctOrEmpty k = h.before.acctOrEmpty k := by
    by_cases e : dex = h.dex
    · subst e
      have isM0 := (kinds_after done sane k).1.mp isM
      have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
      have a : k ≠ h.loser := fun x => sizes ((x ▸ done.records.1).2.1.symm.trans isM0.2.1)
      have b : k ≠ h.taker := fun x => sizes ((x ▸ done.records.2.1).2.1.symm.trans isM0.2.1)
      exact stranger done a b traded
    · exact other_dex done sane e k (.inl isM)
  have m : marketAt h.after k = marketAt h.before k := by
    unfold marketAt
    rw [keep]
  rw [m]
  refine old k ?_
  unfold MarketOf marketAt at isM ⊢
  rwa [keep] at isM

/-- Taking one portfolio out of a list with no double. -/
private theorem sum_without (g : Pubkey → Nat) (p : Pubkey) : ∀ ps : List Pubkey, ps.Nodup → (p ∉ ps → g p = 0) →
    (ps.map g).sum = g p + ((ps.filter (· ≠ p)).map g).sum := by
  intro ps once zero
  by_cases mem : p ∈ ps
  · induction ps with
    | nil => cases mem
    | cons q qs ih =>
      obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
      by_cases same : q = p
      · have all : qs.filter (· ≠ p) = qs :=
          List.filter_eq_self.mpr fun x has => decide_eq_true fun (e : x = p) => fresh (same ▸ e ▸ has)
        have out : (q :: qs).filter (· ≠ p) = qs := by
          rw [List.filter_cons_of_neg (by simp [same]), all]
        rw [out, List.map_cons, List.sum_cons, same]
      · have inside : p ∈ qs := (List.mem_cons.mp mem).resolve_left fun e => same e.symm
        have keep : (q :: qs).filter (· ≠ p) = q :: qs.filter (· ≠ p) := by
          simp only [List.filter_cons, ne_eq, same, not_false_eq_true, decide_true, ite_true]
        rw [keep, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
          ih once (fun out => absurd inside out) inside]
        omega
  · have all : ps.filter (· ≠ p) = ps :=
      List.filter_eq_self.mpr fun x has => decide_eq_true fun (e : x = p) => mem (e ▸ has)
    rw [all, zero mem, Nat.zero_add]

/-! ### The histories -/

/-- Units only fall on the side of who is taken over. -/
theorem units_fall {i : Input} {o : Output} {b : Between} (limits : Proofs.TradeReduces.InLimits i.t i.m)
    (part : i.x.long + i.x.short ≤ (TakeoverPiece.sideAt i.m i.x).units) (one : i.x.long = 0 ∨ i.x.short = 0)
    (facts : TakeoverMoney.Facts i o b) : b.x.long.toNat ≤ i.x.long.toNat ∧ b.x.short.toNat ≤ i.x.short.toNat := by
  obtain ⟨s', took, added, hand, -⟩ := facts.hand
  have sides : (TakeoverPiece.sideAt i.m i.x).contracts.toNat ≤ (TakeoverPiece.sideAt i.m i.x).units.toNat := by
    unfold TakeoverPiece.sideAt
    split
    · exact limits.long.1
    · exact limits.short.1
  have moved := Proofs.TradeSides.move_ok (UInt64.le_iff_toNat_le.mpr sides) part facts.held facts.qty.2.1 hand.moved
  have enough := moved.enough
  have z : (0 : UInt64).toNat = 0 := rfl
  have sides := hand.sides
  by_cases c : i.x.long = 0
  · rw [ite_eq_right (show ¬ ({ i.x with lock := i.x.lock - b.fee } : Position).long ≠ 0 from fun ne => ne c)] at sides
    obtain ⟨-, -, es, el, -⟩ := sides
    have le : took.toNat ≤ i.x.short.toNat := by
      rw [c, UInt64.zero_add] at enough
      exact enough
    refine ⟨by rw [el, z]; exact Nat.zero_le _, ?_⟩
    rw [es]
    change (i.x.short - took).toNat ≤ _
    rw [sub_toNat le]
    exact Nat.sub_le _ _
  · rw [ite_eq_left (show ({ i.x with lock := i.x.lock - b.fee } : Position).long ≠ 0 from c)] at sides
    obtain ⟨-, -, el, es, -⟩ := sides
    have le : took.toNat ≤ i.x.long.toNat := by
      rw [one.resolve_left c, UInt64.add_zero] at enough
      exact enough
    refine ⟨?_, by rw [es, z]; exact Nat.zero_le _⟩
    rw [el]
    change (i.x.long - took).toNat ≤ _
    rw [sub_toNat le]
    exact Nat.sub_le _ _

/-- Whoever is taken over gets no unit that they did not hold, and no turned side. -/
theorem loser_no_growth {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    ¬ Grew h.before h.after h.loser := by
  rintro ⟨l', mem, side, none_⟩
  have inLegs : l' ∈ legsIn h.after h.loser l'.market := by
    unfold legsIn
    exact List.mem_filter.mpr ⟨mem, decide_eq_true rfl⟩
  obtain ⟨-, -, others, -, -, was⟩ := party done (.inl rfl)
  by_cases traded : l'.market = h.market
  case neg =>
    rw [others _ traded] at inLegs
    unfold legsIn at inLegs
    exact none_ ⟨l', (List.mem_filter.mp inLegs).1, rfl, rfl, rfl, Nat.le_refl _⟩
  obtain ⟨gains, other, o, b, f⟩ := filled done sane
  obtain ⟨y, oneSide, stored_, long, short, -⟩ := stored done sane f (.inl rfl)
  rw [ite_eq_left rfl] at long short
  have less : b.x.long.toNat ≤ h.pos.long.toNat ∧ b.x.short.toNat ≤ h.pos.short.toNat := by
    have key (i : Input) (limits : Proofs.TradeReduces.InLimits i.t i.m)
        (part : i.x.long + i.x.short ≤ (TakeoverPiece.sideAt i.m i.x).units) (one : i.x.long = 0 ∨ i.x.short = 0)
        (all : TakeoverMoney.Facts i o b) (x : Position) (is : i.x = x) :
        b.x.long.toNat ≤ x.long.toNat ∧ b.x.short.toNat ≤ x.short.toNat := is ▸ units_fall limits part one all
    have all := f.fine
    exact key (inputOf h gains other) all.limits all.loser.part all.loser.oneSide (f.facts) h.pos
      (by simp only [inputOf, Hit.pos])
  rw [traded] at inLegs
  unfold Stored at stored_
  split at stored_
  · rw [stored_] at inLegs
    cases inLegs
  obtain ⟨l0, e, holds⟩ := stored_
  rw [e, List.mem_singleton] at inLegs
  subst inLegs
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG := by decide
  have some : y.long ≠ 0 ∨ y.short ≠ 0 := by
    by_cases a : y.long = 0
    · refine .inr fun c => side ?_
      rw [holds.side, ite_eq_right (fun x => x a), ite_eq_right (fun x => x c)]
    · exact .inl a
  have now := (kinds_after done sane h.market).2.2.2 done.records.2.2
  have z : (0 : UInt64).toNat = 0 := rfl
  have pos (u : UInt64) (ne : u ≠ 0) : 0 < u.toNat := Nat.pos_of_ne_zero fun c => ne (UInt64.toNat_inj.mp c)
  have xpos : h.pos.long ≠ 0 ∨ h.pos.short ≠ 0 := by
    rcases some with a | a
    · refine .inl fun c => ?_
      have := pos _ a
      rw [long] at this
      have le := less.1
      rw [c, z] at le
      omega
    · refine .inr fun c => ?_
      have := pos _ a
      rw [short] at this
      have le := less.2
      rw [c, z] at le
      omega
  obtain ⟨l, el, lmem, lk⟩ : ∃ l, h.pos = positionOf l ∧ l ∈ positions h.before h.loser ∧ l.market = h.market := by
    unfold Hit.pos TradeDone.read at xpos ⊢
    rcases one_record (k := h.market) sane was with e0 | ⟨l, e0, lmem, lk⟩
    · rw [e0] at xpos
      exact (xpos.elim (fun a => a rfl) (fun a => a rfl)).elim
    · rw [e0]
      exact ⟨l, rfl, lmem, lk⟩
  have shape := (sane.2.1 _ was).2.2.2 l lmem
  have number : l.marketId = l'.marketId := by
    rw [shape.2.1, lk, holds.place.2.2]
    rfl
  have sides : l'.side = l.side ∧ l'.rawBasis.toNat ≤ l.rawBasis.toNat := by
    have raw := holds.numbers.1
    have hx : h.pos.long = 0 ∨ h.pos.short = 0 := (numbers_of done sane (.inl rfl)).oneSide
    have lx : (positionOf l).long = if l.side = SIDE_LONG then l.rawBasis else 0 := rfl
    have sx : (positionOf l).short = if l.side = SIDE_SHORT then l.rawBasis else 0 := rfl
    rw [el, lx, sx] at less xpos hx
    rcases shape.2.2.2.1 with flat | isLong | isShort
    · rw [flat, ite_eq_right d.1, ite_eq_right d.2.1] at xpos
      exact (xpos.elim (fun a => a rfl) (fun a => a rfl)).elim
    · rw [isLong, ite_eq_left rfl, ite_eq_right d.2.2.symm] at less
      have s0 : y.short = 0 := by
        rw [short]
        exact UInt64.toNat_inj.mp (by rw [z]; exact Nat.le_zero.mp less.2)
      have l1 : y.long ≠ 0 := some.resolve_right fun a => a s0
      refine ⟨by rw [holds.side, ite_eq_left l1, isLong], ?_⟩
      rw [raw, s0, UInt64.add_zero, long]
      exact less.1
    · rw [isShort, ite_eq_right d.2.2, ite_eq_left rfl] at less
      have l0 : y.long = 0 := by
        rw [long]
        exact UInt64.toNat_inj.mp (by rw [z]; exact Nat.le_zero.mp less.1)
      have s1 : y.short ≠ 0 := some.resolve_left fun a => a l0
      refine ⟨by rw [holds.side, ite_eq_right (fun x => x l0), ite_eq_left s1, isShort], ?_⟩
      rw [raw, l0, UInt64.zero_add, short]
      exact less.2
  exact none_ ⟨l, lmem, lk.trans traded.symm, number, sides.1.symm, sides.2⟩


/-- A market before or after the call is the taken one, or it is left as it was. -/
theorem traded_or_kept {h : Hit} (done : Done h) {k : Pubkey}
    (long : (h.before.acctOrEmpty k).data.size = Rec.Market.size.toNat ∨
      (h.after.acctOrEmpty k).data.size = Rec.Market.size.toNat) :
    k = h.market ∨ h.after.acctOrEmpty k = h.before.acctOrEmpty k := by
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  by_cases traded : k = h.market
  · exact .inl traded
  have no : ∀ p, p = h.loser ∨ p = h.taker → k ≠ p := by
    intro p one eq
    subst eq
    obtain ⟨same, -, -, -, -, was⟩ := party done one
    rcases long with x | x
    · exact apart (was.2.1.symm.trans x)
    · exact apart (was.2.1.symm.trans (same.2.2.1.symm.trans x))
  exact .inr (stranger done (no _ (.inl rfl)) (no _ (.inr rfl)) traded)

/-- The call makes no market. -/
theorem was_market {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {dex k : Pubkey}
    (is : MarketOf h.after h.pid dex k) : MarketOf h.before h.pid dex k := by
  rcases traded_or_kept done (.inr is.2.1) with traded | same
  · subst traded
    have was := done.records.2.2
    obtain ⟨-, rl, rs, legs, now⟩ := market_after done sane
    have d : h.dex = dex := by
      have e := is.2.2.2
      rw [now] at e
      exact was.2.2.2.symm.trans e
    exact d ▸ was
  · unfold MarketOf marketAt at is ⊢
    rwa [same] at is

/-- **Sentence 6 for a takeover.** Only the taker's position can grow, and the taker consented. -/
theorem growth {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {e : TxEntry}
    (consent : Consented h.before h.taker e) : Proofs.Never.GrowthAllowed h.pid h.before h.after e := by
  intro dex p is grew
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have party_ (two : p = h.loser ∨ p = h.taker) : PortfolioOf h.before h.pid dex p := by
    obtain ⟨same, sums, -, -, -, was⟩ := party done two
    have now : PortfolioOf h.after h.pid h.dex p := (kinds_after done sane p).2.1.mpr was
    have d : h.dex = dex := now.2.2.2.symm.trans is.2.2.2
    exact d ▸ was
  by_cases taker : p = h.taker
  · subst taker
    exact ⟨party_ (.inr rfl), consent⟩
  by_cases loser : p = h.loser
  · subst loser
    refine absurd grew (loser_no_growth done sane)
  have view : h.after.acctOrEmpty p = h.before.acctOrEmpty p := by
    refine stranger done loser taker fun x => ?_
    subst x
    obtain ⟨account, -⟩ := market_after done sane
    exact apart (is.2.1.symm.trans (account.2.2.1.trans done.records.2.2.2.1))
  refine absurd grew (Proofs.Never.not_grew ?_)
  unfold positions
  rw [view]

theorem exactCounts {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex)
    (was : ExactCounts h.before h.pid h.dex) : ExactCounts h.after h.pid h.dex := by
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  obtain ⟨⟨ps, once, are, all, counted_⟩, resolved⟩ := was
  have both : ∀ p, p = h.loser ∨ p = h.taker → PortfolioOf h.before h.pid h.dex p ∧ PortfolioOf h.after h.pid h.dex p ∧
      ∀ k, k ≠ h.market → legsIn h.after p k = legsIn h.before p k := fun p one => by
    obtain ⟨-, -, others, -, -, was⟩ := party done one
    exact ⟨was, (kinds_after done sane p).2.1.mpr was, others⟩
  have others : ∀ p, p ≠ h.loser → p ≠ h.taker →
      PortfolioOf h.before h.pid h.dex p ∨ PortfolioOf h.after h.pid h.dex p →
      h.after.acctOrEmpty p = h.before.acctOrEmpty p := by
    intro p a b is
    have was : PortfolioOf h.before h.pid h.dex p := is.elim id (kinds_after done sane p).2.1.mp
    refine stranger done a b fun x => ?_
    have isM := done.records.2.2
    rw [← x] at isM
    exact apart (was.2.1.symm.trans isM.2.1)
  have same : ∀ p, h.after.acctOrEmpty p = h.before.acctOrEmpty p →
      (PortfolioOf h.after h.pid h.dex p ↔ PortfolioOf h.before h.pid h.dex p) ∧
        positions h.after p = positions h.before p := by
    intro p eq
    unfold PortfolioOf portfolioAt positions
    rw [eq]
    exact ⟨Iff.rfl, rfl⟩
  let rest := (ps.filter (· ≠ h.loser)).filter (· ≠ h.taker)
  have rest_mem : ∀ p ∈ rest, p ∈ ps ∧ p ≠ h.loser ∧ p ≠ h.taker := fun p has => by
    simp only [rest, List.mem_filter, decide_eq_true_eq] at has
    exact ⟨has.1.1, has.1.2, has.2⟩
  have nodup : (h.loser :: h.taker :: rest).Nodup := by
    refine List.nodup_cons.mpr ⟨fun has => ?_, List.nodup_cons.mpr ⟨fun has => ?_, (once.filter _).filter _⟩⟩
    · rcases List.mem_cons.mp has with eq | has
      · exact done.two eq
      · exact (rest_mem _ has).2.1 rfl
    · exact (rest_mem _ has).2.2 rfl
  refine ⟨⟨h.loser :: h.taker :: rest, nodup, fun p has => ?_, fun p is full => ?_, fun k is => ?_⟩, fun k is now => ?_⟩
  · rcases List.mem_cons.mp has with eq | has
    · exact (both p (.inl eq)).2.1
    rcases List.mem_cons.mp has with eq | has
    · exact (both p (.inr eq)).2.1
    obtain ⟨mem, a, b⟩ := rest_mem p has
    exact (same p (others p a b (.inl (are p mem)))).1.mpr (are p mem)
  · by_cases a : p = h.loser
    · exact a ▸ List.mem_cons_self
    by_cases b : p = h.taker
    · exact b ▸ List.mem_cons_of_mem _ List.mem_cons_self
    have eq := others p a b (.inr is)
    have held := all p ((same p eq).1.mp is) ((same p eq).2 ▸ full)
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    simp only [rest, List.mem_filter, decide_eq_true_eq]
    exact ⟨⟨held, a⟩, b⟩
  · -- the market was one before, and the sums change by what the two portfolios change
    have isBefore := was_market done sane is
    have split : ∀ f : Rec.Leg → Nat,
        heldIn h.before ps k f =
            Proofs.Exact.share h.before h.loser k f + Proofs.Exact.share h.before h.taker k f +
              heldIn h.before rest k f ∧
        heldIn h.after (h.loser :: h.taker :: rest) k f =
          Proofs.Exact.share h.after h.loser k f + Proofs.Exact.share h.after h.taker k f +
            heldIn h.before rest k f := by
      intro f
      have empty : ∀ p, PortfolioOf h.before h.pid h.dex p → p ∉ ps → Proofs.Exact.share h.before p k f = 0 := by
        intro p is out
        have none : positions h.before p = [] := Classical.byContradiction fun full => out (all p is full)
        unfold Proofs.Exact.share
        rw [none]
        rfl
      have unchanged : heldIn h.after rest k f = heldIn h.before rest k f := by
        refine congrArg List.sum (List.map_congr_left fun p has => ?_)
        obtain ⟨mem, a, b⟩ := rest_mem p has
        rw [(same p (others p a b (.inl (are p mem)))).2]
      constructor
      · have first := sum_without (fun p => Proofs.Exact.share h.before p k f) h.loser ps once
          (empty h.loser done.records.1)
        have second := sum_without (fun p => Proofs.Exact.share h.before p k f) h.taker (ps.filter (· ≠ h.loser))
          (once.filter _)
          (fun out => empty h.taker done.records.2.1 fun mem =>
            out (List.mem_filter.mpr ⟨mem, decide_eq_true done.two.symm⟩))
        have e : heldIn h.before ps k f = (ps.map fun p => Proofs.Exact.share h.before p k f).sum := rfl
        have e' : heldIn h.before rest k f = (rest.map fun p => Proofs.Exact.share h.before p k f).sum := rfl
        rw [e, e', first, second, Nat.add_assoc]
      · rw [← unchanged]
        change Proofs.Exact.share h.after h.loser k f +
          (Proofs.Exact.share h.after h.taker k f + heldIn h.after rest k f) = _
        rw [Nat.add_assoc]
    have old := counted_ k isBefore
    unfold Counted at old ⊢
    dsimp only at old ⊢
    rw [(split _).1, (split _).1, (split _).1, (split _).1] at old
    rw [(split _).2, (split _).2, (split _).2, (split _).2]
    by_cases traded : k = h.market
    · subst traded
      obtain ⟨c1, c2, c3, c4⟩ := counted done sane
      have g := c3.eq
      have l := c1.eq
      have s := c2.eq
      have n := c4.eq
      have e (p : Pubkey) (c : Chain) (g : Rec.Leg → Nat) :
          own c p h.market g = Proofs.Exact.share c p h.market g := rfl
      simp only [e] at g l s n
      change _ = (marketAt h.before h.market).totalPosPnl.toNat + _ + _ at g
      change _ = (marketAt h.before h.market).rawBasisLong.toNat + _ + _ at l
      change _ = (marketAt h.before h.market).rawBasisShort.toNat + _ + _ at s
      change _ = (marketAt h.before h.market).activeLegs.toNat + _ + _ at n
      have o : open1 = fun l => if l.side = SIDE_FLAT then 0 else 1 := rfl
      rw [o] at n
      omega
    · have view : h.after.acctOrEmpty k = h.before.acctOrEmpty k :=
        (traded_or_kept done (.inl isBefore.2.1)).resolve_left traded
      have market : marketAt h.after k = marketAt h.before k := by
        unfold marketAt
        rw [view]
      have mine : ∀ (p : Pubkey), p = h.loser ∨ p = h.taker → ∀ f : Rec.Leg → Nat,
          Proofs.Exact.share h.after p k f = Proofs.Exact.share h.before p k f :=
        fun p one f => by
          show ((legsIn h.after p k).map f).sum = ((legsIn h.before p k).map f).sum
          rw [(both p one).2.2 k traded]
      rw [market, mine h.loser (.inl rfl), mine h.loser (.inl rfl), mine h.loser (.inl rfl), mine h.loser (.inl rfl),
        mine h.taker (.inr rfl), mine h.taker (.inr rfl), mine h.taker (.inr rfl), mine h.taker (.inr rfl)]
      exact old
  · have old := was_market done sane is
    by_cases traded : k = h.market
    · subst traded
      obtain ⟨-, rl, rs, legs, eq⟩ := market_after done sane
      rw [eq] at now
      have active : (marketAt h.before h.market).status = STATUS_ACTIVE := done.active.1
      have before : (marketAt h.before h.market).status = STATUS_RESOLVED := now
      exact absurd (active.symm.trans before) (by decide)
    · have view : h.after.acctOrEmpty k = h.before.acctOrEmpty k :=
        (traded_or_kept done (.inl old.2.1)).resolve_left traded
      have market : marketAt h.after k = marketAt h.before k := by
        unfold marketAt
        rw [view]
      rw [market] at now ⊢
      exact resolved k old now

end Percolator.Core.Proofs.TakeoverDone
