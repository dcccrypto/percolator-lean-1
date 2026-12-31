import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.TakeoverKeeps

/-!
# A takeover keeps `Sane` in every DEX and the rules of lent cross-margin buffer
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith read Stored SameAccount own open1 Counts counts_of
  counts_before counts_after)
open Percolator.Core.Proofs.TradeEffects (Sound heldOf hasUnits)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)

/-! ### The accounts -/

/-- What one of the two portfolios was and is. -/
theorem party {h : Hit} (done : Done h) {p : Pubkey} (is : p = h.loser ∨ p = h.taker) :
    SameAccount h.before h.after p ∧ OnlySums (portfolioAt h.before p) (portfolioAt h.after p) ∧
    (∀ k, k ≠ h.market → legsIn h.after p k = legsIn h.before p k) ∧
    (∀ j < 8, (positionIn (h.after.acctOrEmpty p).data j).active = 0 →
      positionIn (h.after.acctOrEmpty p).data j = noPosition) ∧ SumsExact (h.after.acctOrEmpty p).data ∧
    PortfolioOf h.before h.pid h.dex p := by
  obtain ⟨_, _, m', x', y', p', q', -, -, -, -, -, first, second, -⟩ := done.calculation
  have of (w : Purse) (y : Position) (s : Side h p w y) (rec_ : PortfolioOf h.before h.pid h.dex p) :
      SameAccount h.before h.after p ∧ OnlySums (portfolioAt h.before p) (portfolioAt h.after p) ∧
      (∀ k, k ≠ h.market → legsIn h.after p k = legsIn h.before p k) ∧
      (∀ j < 8, (positionIn (h.after.acctOrEmpty p).data j).active = 0 →
        positionIn (h.after.acctOrEmpty p).data j = noPosition) ∧ SumsExact (h.after.acctOrEmpty p).data ∧
      PortfolioOf h.before h.pid h.dex p := by
    refine ⟨s.account, ?_, s.others, s.sound.1, s.sound.2, rec_⟩
    unfold OnlySums
    rw [s.header]
  rcases is with rfl | rfl
  · exact of _ _ first done.records.1
  · exact of _ _ second done.records.2.1

theorem stranger {h : Hit} (done : Done h) {k : Pubkey} (a : k ≠ h.loser) (b : k ≠ h.taker) (m : k ≠ h.market) :
    h.after.acctOrEmpty k = h.before.acctOrEmpty k := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, only⟩ := done.calculation
  refine only k fun has => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with e | e | e
  · exact m e
  · exact a e
  · exact b e

/-- The market's account stays a market account; of its record only units and the count of positions change. -/
theorem market_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    SameAccount h.before h.after h.market ∧ ∃ rawLong rawShort legs : UInt64, marketAt h.after h.market =
      { h.m with rawBasisLong := rawLong, rawBasisShort := rawShort, activeLegs := legs } := by
  obtain ⟨gains, other, o, b, f⟩ := filled done sane
  refine ⟨f.market.1, o.m.long.units, o.m.short.units, o.m.openLegs, ?_⟩
  rw [f.market.2]
  exact marketWith_kept (market_kept done sane f)

/-- The takeover does not change an account that is a DEX afterwards: it writes only a market and two portfolios. -/
theorem dex_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {k : Pubkey}
    (isDex : DexOf h.after h.pid k) : h.after.acctOrEmpty k = h.before.acctOrEmpty k := by
  have no {n : Nat} (size : (h.after.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Dex.size.toNat) : False :=
    other (size.symm.trans isDex.2.1)
  have two : ¬ (k = h.loser ∨ k = h.taker) := fun x => by
    obtain ⟨same, -, -, -, -, isP⟩ := party done x
    exact no (same.2.2.1.trans isP.2.1) (by decide)
  have market : k ≠ h.market := fun e => by
    subst e
    exact no ((market_after done sane).1.2.2.1.trans done.records.2.2.2.1) (by decide)
  exact stranger done (fun e => two (.inl e)) (fun e => two (.inr e)) market

/-- Records stay records of the same kind, in the same DEX, and markets keep their number and status. -/
theorem kinds_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (k : Pubkey) :
    (MarketOf h.after h.pid h.dex k ↔ MarketOf h.before h.pid h.dex k) ∧
    (PortfolioOf h.after h.pid h.dex k ↔ PortfolioOf h.before h.pid h.dex k) ∧
    (MarketOf h.before h.pid h.dex k ∨ PortfolioOf h.before h.pid h.dex k →
      (h.after.acctOrEmpty k).lamports = (h.before.acctOrEmpty k).lamports) ∧
    (MarketOf h.before h.pid h.dex k → (marketAt h.after k).marketId = (marketAt h.before k).marketId ∧
      (marketAt h.after k).status = (marketAt h.before k).status) := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  by_cases traded : k = h.market
  · subst traded
    have isM := done.records.2.2
    obtain ⟨same, rl, rs, legs, now⟩ := market_after done sane
    have dex : (marketAt h.after h.market).dex = (marketAt h.before h.market).dex := by rw [now]; rfl
    have number : (marketAt h.after h.market).marketId = (marketAt h.before h.market).marketId := by rw [now]; rfl
    have status : (marketAt h.after h.market).status = (marketAt h.before h.market).status := by rw [now]; rfl
    have after : MarketOf h.after h.pid h.dex h.market :=
      ⟨same.1.trans isM.1, same.2.2.1.trans isM.2.1, same.2.2.2.trans isM.2.2.1, dex.trans isM.2.2.2⟩
    have noB : ¬ PortfolioOf h.before h.pid h.dex h.market := fun x => sizes (x.2.1.symm.trans isM.2.1)
    have noA : ¬ PortfolioOf h.after h.pid h.dex h.market := fun x => sizes (x.2.1.symm.trans after.2.1)
    exact ⟨⟨fun _ => isM, fun _ => after⟩, ⟨fun x => absurd x noA, fun x => absurd x noB⟩, fun _ => same.2.1,
      fun _ => ⟨number, status⟩⟩
  by_cases two : k = h.loser ∨ k = h.taker
  · obtain ⟨same, sums, -, -, -, isP⟩ := party done two
    have dex : (portfolioAt h.after k).dex = (portfolioAt h.before k).dex := by
      unfold OnlySums at sums
      rw [sums]
    have after : PortfolioOf h.after h.pid h.dex k :=
      ⟨same.1.trans isP.1, same.2.2.1.trans isP.2.1, same.2.2.2.trans isP.2.2.1, dex.trans isP.2.2.2⟩
    have noB : ¬ MarketOf h.before h.pid h.dex k := fun x => sizes (isP.2.1.symm.trans x.2.1)
    have noA : ¬ MarketOf h.after h.pid h.dex k := fun x => sizes (after.2.1.symm.trans x.2.1)
    exact ⟨⟨fun x => absurd x noA, fun x => absurd x noB⟩, ⟨fun _ => isP, fun _ => after⟩, fun _ => same.2.1,
      fun x => absurd x noB⟩
  have same := stranger done (fun e => two (.inl e)) (fun e => two (.inr e)) traded
  have m : marketAt h.after k = marketAt h.before k := by unfold marketAt; rw [same]
  have p : portfolioAt h.after k = portfolioAt h.before k := by unfold portfolioAt; rw [same]
  refine ⟨?_, ?_, fun _ => by rw [same], fun _ => by rw [m]; exact ⟨rfl, rfl⟩⟩
  · unfold MarketOf
    rw [same, m]
  · unfold PortfolioOf
    rw [same, p]

/-! ### What is stored in the traded market -/

/-- The two positions after the takeover are those of the fill, but for the lock. -/
theorem stored {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64} {o : Output}
    {b : Between} (f : Filled h gains other o b) {p : Pubkey} (is : p = h.loser ∨ p = h.taker) :
    ∃ y : Position, (y.long = 0 ∨ y.short = 0) ∧ Stored h.after p h.market h.m.marketId y ∧
      y.long = (if p = h.loser then b.x else b.y).long ∧ y.short = (if p = h.loser then b.x else b.y).short ∧
      y.unpaid = (if p = h.loser then b.x else b.y).unpaid := by
  have so := sound done sane b.fee
  have sides := Proofs.TradeEffects.one_side_after f.run so
  have both : (b.x.long = 0 ∨ b.x.short = 0) ∧ (b.y.long = 0 ∨ b.y.short = 0) := by
    by_cases c : h.pos.long = 0
    · simp only [c, ↓reduceIte] at sides
      exact sides
    · simp only [c, ↓reduceIte] at sides
      exact sides.symm
  have lx : o.x = { b.x with lock := o.x.lock } := by
    have e : o.x = (topUp b.p2 b.x).2 := congrArg Prod.snd f.steps.loser.2.2
    rw [e]
    rfl
  have ly : o.y = { b.y with lock := o.y.lock } := by
    have e : o.y = (topUp b.q2 b.y).2 := congrArg Prod.snd f.steps.taker.2.2
    rw [e]
    rfl
  by_cases c : p = h.loser
  · subst c
    rw [ite_eq_left rfl]
    refine ⟨o.x, ?_, f.loser.here, ?_, ?_, ?_⟩
    all_goals rw [lx]
    exact both.1
  · have t : p = h.taker := is.resolve_left c
    subst t
    rw [ite_eq_right c]
    refine ⟨o.y, ?_, f.taker.here, ?_, ?_, ?_⟩
    all_goals rw [ly]
    exact both.2

/-- A total of a market follows what the two hold in it. -/
structure Follows (h : Hit) (g : Rec.Leg → Nat) (old new : Nat) : Prop where
  eq : new + own h.before h.loser h.market g + own h.before h.taker h.market g =
    old + own h.after h.loser h.market g + own h.after h.taker h.market g

/-- A number of the two positions that the fill starts from, added up, is that of the two records. -/
theorem of_starts {h : Hit} (done : Done h) (fee : UInt64) (g : Position → Nat)
    (free : ∀ (p : Position) (l : UInt64), g { p with lock := l } = g p) :
    g (h.start fee h.buyer) + g (h.start fee h.seller) = g h.pos + g h.tpos := by
  have l : g (h.start fee h.loser) = g h.pos := by
    unfold Hit.start
    rw [ite_eq_left rfl, free]
  have t : g (h.start fee h.taker) = g h.tpos := by
    unfold Hit.start
    rw [ite_eq_right done.two.symm]
  rcases (buyer_seller done).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, l, t]
  exact Nat.add_comm _ _

theorem of_ends (c : Prop) [Decidable c] (u v : Position) (g : Position → Nat) :
    g (if c then u else v) + g (if c then v else u) = g u + g v := by
  split
  · rfl
  · exact Nat.add_comm _ _

theorem add_eq {a b c d a' b' c' d' n m : Nat} (fill_ : n + a + b = m + c + d) (starts : a + b = a' + b')
    (ends : c + d = c' + d') : n + a' + b' = m + c' + d' := by
  omega

/-- The four totals of the market. -/
theorem counted {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    Follows h (units SIDE_LONG) h.m.rawBasisLong.toNat (marketAt h.after h.market).rawBasisLong.toNat ∧
    Follows h (units SIDE_SHORT) h.m.rawBasisShort.toNat (marketAt h.after h.market).rawBasisShort.toNat ∧
    Follows h (·.posPnl.toNat) h.m.totalPosPnl.toNat (marketAt h.after h.market).totalPosPnl.toNat ∧
    Follows h open1 h.m.activeLegs.toNat (marketAt h.after h.market).activeLegs.toNat := by
  obtain ⟨gains, other, o, b, f⟩ := filled done sane
  have so := sound done sane b.fee
  have n := Proofs.TradeEffects.fill_counts f.run so
  have owed := (Proofs.TradeEffects.fill_gains f.run).choose_spec.choose_spec.choose_spec.2.2
  have now : marketAt h.after h.market = marketWith h.m o.m := f.market.2
  obtain ⟨u, uSide, uStored, uL, uS, uU⟩ := stored done sane f (.inl rfl)
  obtain ⟨v, vSide, vStored, vL, vS, vU⟩ := stored done sane f (.inr rfl)
  rw [ite_eq_left rfl] at uL uS uU
  rw [ite_eq_right done.two.symm] at vL vS vU
  have nu := counts_after uStored uSide
  have nv := counts_after vStored vSide
  have pu : Counts h.before h.loser h.market h.pos := counts_before sane (done.parties (.inl rfl)).1
  have pv : Counts h.before h.taker h.market h.tpos := counts_before sane (done.parties (.inr rfl)).1
  have long := add_eq n.2.1 (of_starts done b.fee (·.long.toNat) fun _ _ => rfl)
    (of_ends (h.pos.long = 0) b.x b.y (·.long.toNat))
  have short := add_eq n.2.2 (of_starts done b.fee (·.short.toNat) fun _ _ => rfl)
    (of_ends (h.pos.long = 0) b.x b.y (·.short.toNat))
  have legs := add_eq n.1 (of_starts done b.fee hasUnits fun _ _ => rfl) (of_ends (h.pos.long = 0) b.x b.y hasUnits)
  have unpaid := add_eq owed (of_starts done b.fee (·.unpaid.toNat) fun _ _ => rfl)
    (of_ends (h.pos.long = 0) b.x b.y (·.unpaid.toNat))
  have i1 : own h.after h.loser h.market (units SIDE_LONG) = b.x.long.toNat := nu.long.trans (by rw [uL])
  have i2 : own h.after h.loser h.market (units SIDE_SHORT) = b.x.short.toNat := nu.short.trans (by rw [uS])
  have i3 : own h.after h.loser h.market (·.posPnl.toNat) = b.x.unpaid.toNat := nu.unpaid.trans (by rw [uU])
  have i4 : own h.after h.loser h.market open1 = hasUnits b.x := nu.openLegs.trans (by unfold hasUnits; rw [uL, uS])
  have j1 : own h.after h.taker h.market (units SIDE_LONG) = b.y.long.toNat := nv.long.trans (by rw [vL])
  have j2 : own h.after h.taker h.market (units SIDE_SHORT) = b.y.short.toNat := nv.short.trans (by rw [vS])
  have j3 : own h.after h.taker h.market (·.posPnl.toNat) = b.y.unpaid.toNat := nv.unpaid.trans (by rw [vU])
  have j4 : own h.after h.taker h.market open1 = hasUnits b.y := nv.openLegs.trans (by unfold hasUnits; rw [vL, vS])
  rw [now]
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · rw [pu.long, pv.long, i1, j1]
    exact long
  · rw [pu.short, pv.short, i2, j2]
    exact short
  · rw [pu.unpaid, pv.unpaid, i3, j3]
    exact unpaid
  · rw [pu.openLegs, pv.openLegs, i4, j4]
    exact legs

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
theorem sum_stays {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {g : Rec.Leg → Nat} {old new : Nat}
    (before : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf h.before h.pid h.dex p) →
      heldIn h.before ps h.market g ≤ old)
    (change : Follows h g old new)
    (ps : List Pubkey) (once : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf h.after h.pid h.dex p) :
    heldIn h.after ps h.market g ≤ new := by
  have change := change.eq
  have held (c : Chain) (l : List Pubkey) : heldIn c l h.market g = (l.map fun p => own c p h.market g).sum := rfl
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = (ps.filter (· != h.loser)).filter (· != h.taker) := ⟨_, rfl⟩
  have mem : ∀ q ∈ qs, q ∈ ps ∧ q ≠ h.loser ∧ q ≠ h.taker := fun q has => by
    rw [hqs, List.mem_filter, List.mem_filter] at has
    exact ⟨has.1.1, bne_iff_ne.mp has.1.2, bne_iff_ne.mp has.2⟩
  have nodup : qs.Nodup := hqs ▸ (once.filter _).filter _
  have big := before (h.loser :: h.taker :: qs) (by
      rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
      exact ⟨fun x => x.elim done.two fun x => (mem _ x).2.1 rfl, fun x => (mem _ x).2.2 rfl, nodup⟩) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.1
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.2.1
      exact (kinds_after done sane p).2.1.mp (all p (mem p hp).1))
  rw [held, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at big
  have same : (qs.map fun p => own h.after p h.market g) = qs.map fun p => own h.before p h.market g := by
    refine List.map_congr_left fun q hq => ?_
    have isQ := (kinds_after done sane q).2.1.mp (all q (mem q hq).1)
    have notM : q ≠ h.market := fun e => by
      have isM := done.records.2.2
      rw [← e] at isM
      have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
      exact sizes (isQ.2.1.symm.trans isM.2.1)
    have acct := stranger done (mem q hq).2.1 (mem q hq).2.2 notM
    unfold own legsIn positions
    rw [acct]
  have a := without once h.loser (fun p => own h.after p h.market g)
  have b := without (once.filter (· != h.loser)) h.taker (fun p => own h.after p h.market g)
  rw [← hqs, same] at b
  rw [held]
  omega

/-! ### `Sane` is true again -/

/-- The market's limits still hold: its contracts stay, and each side keeps at least as many units. -/
theorem limits_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    Limits (marketAt h.after h.market) := by
  obtain ⟨gains, other, o, b, f⟩ := filled done sane
  have so := sound done sane b.fee
  have kept := market_kept done sane f
  have limits := sane.limits h.market done.records.2.2
  change Limits h.m at limits
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, -, mvL, mvS, -⟩ :=
    (Proofs.TradeFill.fill_ok f.run).parts
  have so1 := so.cut.1
  have so2 := so.cut.2
  have cut1 := UInt64.le_iff_toNat_le.mp so1
  have cut2 := UInt64.le_iff_toNat_le.mp so2
  have within1 := so.within.1
  have within2 := so.within.2
  have l1 := kept.cut.1
  have s1 := kept.cut.2
  rw [kept.long] at l1
  rw [kept.short] at s1
  rw [f.market.2, marketWith_kept kept]
  obtain ⟨balanced, oiL, oiS, -, -, -, -, notional, mmim, imb, fee, front, minm, move_, price_, prem1, prem2,
    -, -, share, auth, lend⟩ := limits
  have active : h.m.status = STATUS_ACTIVE := done.active.1
  have shareAfter : h.m.status = STATUS_ACTIVE →
      ShareKept o.m.long.contracts.toNat o.m.long.units.toNat ∧
        ShareKept o.m.short.contracts.toNat o.m.short.units.toNat := fun active =>
    ⟨TradeDone.move_share so1 (UInt64.le_iff_toNat_le.mpr (by omega)) hl
        (Proofs.TradeMoney.takenOff_ok _ heldShort heldLong false).2.1 mvL (share active).1,
      TradeDone.move_share so2 (UInt64.le_iff_toNat_le.mpr (by omega)) hs
        (Proofs.TradeMoney.takenOff_ok _ heldShort heldLong true).2.1 mvS (share active).2⟩
  have shares := shareAfter active
  rw [kept.long, kept.short] at shares
  refine ⟨balanced, oiL, oiS, l1, s1, kept.small.1, kept.small.2, notional, mmim, imb, fee, front, minm, move_, price_,
    prem1, prem2, fun zero => ?_, fun resolved => ?_, fun _ => shares, auth, lend⟩
  · exact (f.young.1.1 zero).elim
  · change h.m.status = STATUS_RESOLVED at resolved
    rw [active] at resolved
    exact absurd resolved (by decide)

/-- The takeover does not touch the premium's slot. -/
theorem premiumSlot_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    (marketAt h.after h.market).premiumSlot = (marketAt h.before h.market).premiumSlot := by
  obtain ⟨gains, other, o, b, f⟩ := filled done sane
  rw [f.market.2, marketWith_kept (market_kept done sane f)]
  rfl

/-- Lent cross-margin buffer: the takeover moves no money of the market. -/
theorem lending_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (old : Lending h.m) :
    Lending (marketAt h.after h.market) := by
  obtain ⟨-, rl, rs, legs, now⟩ := market_after done sane
  rw [now]
  exact old

end Percolator.Core.Proofs.TakeoverDone
