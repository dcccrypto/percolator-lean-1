import Percolator.Core.Audit.FundingCeiling
import Percolator.Core.Proofs.FundingRows
import Percolator.Core.Proofs.LateKeeper
import Percolator.Core.Proofs.QuietPrices

/-!
# Funding has a ceiling, over every history

One measure carries it: what is owed now, without its sign. Time adds at most the cap for each slot. A trade writes it
down and starts to count again. A price update takes from it what it charges, rounded up, and gives a coin that much
funding, rounded down. So what was charged and what is still owed stay below what was owed at the start and the cap for
the time that passed.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.FundingCeiling

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Funding Percolator.Core.Audit.Cranks
open Percolator.Core.Proofs.FundingArith (added owedAt_added sum_le eighty_page)
open Percolator.Core.Proofs.LateKeeper (Step still_there call_limits g2_price_call)
open Percolator.Core.Proofs.Never (path_append)

/-! ### What is owed, over time -/

/-- A sign makes nothing larger. -/
theorem signed_le (x : Int) (n : Nat) : (x.sign * (n : Int)).natAbs ≤ n := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_of_eq (Nat.one_mul _))
  rcases Int.lt_trichotomy x 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    decide
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h]
    decide

/-- Later slots add at most the premium each. -/
theorem added_later (m : Rec.Market) (s t : Nat) (later : s ≤ t) : ∃ more, added m t = added m s + more ∧
    more ≤ (counted m t - counted m s) * (premium m).natAbs := by
  have mono : counted m s ≤ counted m t := by
    unfold counted
    omega
  unfold added
  dsimp only
  generalize max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat = first
  obtain ⟨d, len, small⟩ : ∃ d, counted m t - m.premiumSlot.toNat - first =
      (counted m s - m.premiumSlot.toNat - first) + d ∧ d ≤ counted m t - counted m s :=
    ⟨(counted m t - m.premiumSlot.toNat - first) - (counted m s - m.premiumSlot.toNat - first), by omega, by omega⟩
  rw [len, ← List.range'_append (step := 1), List.map_append, List.sum_append]
  refine ⟨_, rfl, Nat.le_trans (sum_le _ _ (premium m).natAbs fun j => by unfold size; omega) ?_⟩
  rw [List.length_range']
  exact Nat.mul_le_mul_right _ small

/-- What is owed grows by at most the cap for each counted slot. -/
theorem owed_later (m : Rec.Market) (s t : Nat) (later : s ≤ t) (within : (premium m).natAbs ≤ top m) :
    (owedAt m t).natAbs ≤ (owedAt m s).natAbs + top m * (counted m t - counted m s) := by
  obtain ⟨more, sum, small⟩ := added_later m s t later
  have cap : more ≤ top m * (counted m t - counted m s) := by
    rw [Nat.mul_comm]
    exact Nat.le_trans small (Nat.mul_le_mul_left _ within)
  have split_ : owedAt m t = owedAt m s + (premium m).sign * (more : Int) := by
    rw [owedAt_added, owedAt_added, sum, Int.natCast_add, Int.mul_add, Int.add_assoc]
  rw [split_]
  have := Int.natAbs_add_le (owedAt m s) ((premium m).sign * (more : Int))
  have := signed_le (premium m) more
  omega

/-- Right after a price update or a trade that set the premium, what is owed is what is written down. -/
theorem owed_now (m : Rec.Market) (slot : Nat) (now : m.premiumSlot.toNat = slot ∨ m.lastOracleSlot.toNat = slot) :
    owedAt m slot = owed m := by
  have none_ : added m slot = 0 := by
    unfold added
    dsimp only
    have zero : counted m slot - m.premiumSlot.toNat -
        (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat) = 0 := by
      unfold counted
      omega
    rw [zero]
    rfl
  rw [owedAt_added, none_]
  simp

/-- The largest premium is a rule of the market. -/
theorem top_same {m n : Rec.Market} (rules : Audit.Never.OnlyMarketCounters m n) : top n = top m := by
  unfold Audit.Never.OnlyMarketCounters at rules
  rw [rules]
  rfl

/-- What is owed is counted from six numbers. -/
theorem owed_same {m n : Rec.Market} (rules : Audit.Never.OnlyMarketCounters m n) (slot : Nat)
    (last : n.lastOracleSlot = m.lastOracleSlot) (words : FundingRows.Same m n) : owedAt n slot = owedAt m slot := by
  unfold Audit.Never.OnlyMarketCounters at rules
  obtain ⟨p, since, down⟩ := words
  have cfg : n.fundingCfg = m.fundingCfg := by rw [rules]
  have move : n.maxMoveBps = m.maxMoveBps := by rw [rules]
  unfold owedAt counted size speed top capBps fadeSlots premium owed
  rw [last, p, since, down, cfg, move]

/-! ### One price update -/

/-- On a side that is not cut the index moves by exactly the step. -/
theorem exact_uncut (d : Price) (wins : Bool) (raw k rem : UInt64) :
    d.exact wins raw raw k rem / ((max 1 raw.toNat : Nat) : Int) = k.toNat + (if wins then 1 else -1) * d.step := by
  have contracts : (if raw = 0 ∨ (wins ∧ raw < raw) then max 1 raw.toNat else raw.toNat) = max 1 raw.toNat := by
    split
    · rfl
    · rename_i some
      have : raw.toNat ≠ 0 := fun zero => some (.inl (UInt64.toNat_inj.mp zero))
      omega
  unfold Price.exact
  dsimp only
  rw [contracts]
  have pos : 0 < max 1 raw.toNat := by omega
  generalize max 1 raw.toNat = units at pos ⊢
  have rest : min rem.toNat (units - 1) < units := by omega
  generalize min rem.toNat (units - 1) = r at rest ⊢
  have whole : ((units * k.toNat + r : Nat) : Int) + (if wins then 1 else -1) * ((units * d.step : Nat) : Int) =
      (r : Int) + (units : Int) * ((k.toNat : Int) + (if wins then 1 else -1) * d.step) := by
    rw [Int.mul_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.mul_left_comm]
    omega
  rw [whole, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]

/-- Both indices after a price update where no side is cut: the mark's move and the funding, nothing else. -/
theorem price_uncut (d : Price) (lim : Limits d.mkt.before) (ok : d.ok) (uncut : Uncut d.mkt.before) :
    longsGot d.mkt.before d.mkt.after = -(d.owed.sign * d.funding) ∧
    shortsGot d.mkt.before d.mkt.after = d.owed.sign * d.funding := by
  have allowed := (price_works d lim).mp ok
  unfold Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, nonneg, nonnegS, fitsL, fitsS⟩ := allowed
  have long : d.kLong = d.mkt.before.kLong.toNat + d.gain := by
    unfold Price.kLong Price.long
    dsimp only
    rw [uncut.1, exact_uncut]
    unfold Price.step
    by_cases h : 0 ≤ d.gain
    · rw [decide_eq_true h, ite_eq_left rfl]
      omega
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]
      omega
  have short : d.kShort = d.mkt.before.kShort.toNat - d.gain := by
    unfold Price.kShort Price.short
    dsimp only
    rw [uncut.2, exact_uncut]
    unfold Price.step
    by_cases h : d.gain < 0
    · rw [decide_eq_true h, ite_eq_left rfl]
      omega
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]
      omega
  have kL : (d.mkt.after.kLong.toNat : Int) = d.kLong := by
    rw [(price_effect d lim ok).1]
    change ((UInt64.ofNat d.kLong.toNat).toNat : Int) = _
    rw [UInt64.toNat_ofNat_of_lt' fitsL, Int.toNat_of_nonneg nonneg]
  have kS : (d.mkt.after.kShort.toNat : Int) = d.kShort := by
    rw [(price_effect d lim ok).1]
    change ((UInt64.ofNat d.kShort.toNat).toNat : Int) = _
    rw [UInt64.toNat_ofNat_of_lt' fitsS, Int.toNat_of_nonneg nonnegS]
  have mark : d.mkt.after.markPrice = d.new := by
    rw [(price_effect d lim ok).1]
  unfold longsGot shortsGot
  rw [kL, kS, mark, long, short]
  unfold Price.gain
  omega

/-- What was funded is paid for by what was charged. -/
theorem funded_le (d : Price) : d.funding * Price.perUnit ≤ d.charged * d.mkt.before.markPrice.toNat := by
  have most := funding_le d
  unfold Price.charged
  dsimp only
  generalize d.mkt.before.markPrice.toNat = mark at most ⊢
  generalize Price.perUnit = unit at most ⊢
  rcases Nat.eq_zero_or_pos mark with zero | pos
  · subst zero
    rw [Nat.mul_zero, Nat.zero_div] at most
    rw [Nat.le_zero.mp most, Nat.zero_mul]
    exact Nat.zero_le _
  · generalize d.funding * unit = f
    have whole := Nat.div_add_mod (f + mark - 1) mark
    have rest := Nat.mod_lt (f + mark - 1) pos
    rw [Nat.mul_comm]
    omega

theorem left_charged (d : Price) : d.left.natAbs + d.charged ≤ d.owed.natAbs := by
  have charged := PriceArith.charged_le d
  unfold Price.left
  split
  · simpa using charged
  · have := signed_le d.owed (min (d.owed.natAbs - d.charged) (top d.mkt.before * (SLOTS_PER_8H.toNat * 10)))
    omega

/-- What stays owed is what the market has written down. -/
theorem owed_left (d : Price) (lim : Limits d.mkt.before) (ok : d.ok) :
    owedAt d.mkt.after d.c.slot.toNat = d.left := by
  have after := (price_effect d lim ok).1
  have last : d.mkt.after.lastOracleSlot = d.c.slot := by rw [after]
  rw [owed_now _ _ (.inr (congrArg UInt64.toNat last))]
  unfold owed
  rw [after]
  exact PriceArith.stored_owed d.left (Nat.le_trans (PriceArith.left_le d) (PriceArith.cap_le_word lim))

/-! ### Every step -/

/-- What a history does to the funding of the market: `m` at slot `s` became `n` at slot `t`. -/
structure Moved (most : Nat) (m : Rec.Market) (s : Nat) (n : Rec.Market) (t : Nat) : Prop where
  time : s ≤ t
  top : top n = top m
  both : longsGot m n + shortsGot m n = 0
  capped : (longsGot m n).natAbs * Price.perUnit + most * (owedAt n t).natAbs ≤
    most * ((owedAt m s).natAbs + Funding.top m * (t - s))

theorem Moved.trans {most : Nat} {a b c : Rec.Market} {s t u : Nat} (one : Moved most a s b t)
    (two : Moved most b t c u) : Moved most a s c u := by
  have scale : K_SCALE.toNat = 10000 := rfl
  have adds : longsGot a c = longsGot a b + longsGot b c ∧ shortsGot a c = shortsGot a b + shortsGot b c := by
    unfold longsGot shortsGot
    rw [scale]
    omega
  refine ⟨Nat.le_trans one.time two.time, two.top.trans one.top, ?_, ?_⟩
  · have := one.both
    have := two.both
    omega
  · have first := one.capped
    have second := two.capped
    rw [one.top] at second
    have slots : Funding.top a * (u - s) = Funding.top a * (t - s) + Funding.top a * (u - t) := by
      rw [← Nat.mul_add]
      congr 1
      have := one.time
      have := two.time
      omega
    have sum := Nat.mul_le_mul_right Price.perUnit (Int.natAbs_add_le (longsGot a b) (longsGot b c))
    rw [Nat.add_mul] at sum
    rw [adds.1, slots]
    simp only [Nat.mul_add] at first second ⊢
    omega

/-- Between two price updates. `m` at slot `s` became `n` at slot `t`. -/
structure Waited (m : Rec.Market) (s : Nat) (n : Rec.Market) (t : Nat) : Prop where
  time : s ≤ t
  top : top n = top m
  last : n.lastOracleSlot = m.lastOracleSlot
  capped : (owedAt n t).natAbs ≤ (owedAt m s).natAbs + Funding.top m * (counted m t - counted m s)

theorem counted_mono (m : Rec.Market) {s t : Nat} (later : s ≤ t) : counted m s ≤ counted m t := by
  unfold counted
  omega

theorem counted_same {m n : Rec.Market} (last : n.lastOracleSlot = m.lastOracleSlot) (slot : Nat) :
    counted n slot = counted m slot := by
  unfold counted
  rw [last]

theorem Waited.trans {a b c : Rec.Market} {s t u : Nat} (one : Waited a s b t) (two : Waited b t c u) :
    Waited a s c u := by
  refine ⟨Nat.le_trans one.time two.time, two.top.trans one.top, two.last.trans one.last, ?_⟩
  have first := one.capped
  have second := two.capped
  rw [one.top, counted_same one.last, counted_same one.last] at second
  have slots : Funding.top a * (counted a u - counted a s) =
      Funding.top a * (counted a t - counted a s) + Funding.top a * (counted a u - counted a t) := by
    rw [← Nat.mul_add]
    congr 1
    have := counted_mono a one.time
    have := counted_mono a two.time
    omega
  omega

/-- Without a price update the indices and the mark stay, so a wait takes no funding. -/
theorem Waited.moved {most : Nat} {m n : Rec.Market} {s t : Nat} (wait : Waited m s n t)
    (prices : Lend.SamePrices m n) : Moved most m s n t := by
  obtain ⟨mark, -, long, short⟩ := prices
  have none_ : longsGot m n = 0 ∧ shortsGot m n = 0 := by
    unfold longsGot shortsGot
    rw [mark, long, short]
    omega
  refine ⟨wait.time, wait.top, by rw [none_.1, none_.2]; rfl, ?_⟩
  rw [none_.1, Int.natAbs_zero, Nat.zero_mul, Nat.zero_add]
  refine Nat.mul_le_mul_left _ (Nat.le_trans wait.capped (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _))
  have := wait.time
  unfold counted
  omega

/-- The market stays as it is, and time passes. -/
theorem waited_time {m : Rec.Market} (lim : Limits m) {s t : Nat} (later : s ≤ t) : Waited m s m t :=
  ⟨later, rfl, rfl, owed_later m s t later (PriceArith.within lim).1.1⟩

/-- An instruction does not move the clock. -/
theorem same_clock {dep : Deployment} {a b : Chain} {e : TxEntry} (step : EntryStep dep a e b) : b.slot = a.slot := by
  cases step with
  | ours => rfl
  | other _ _ clock => rw [clock]

/-- **Every instruction but a price update of this market**: nothing is charged, and no more is owed than before. -/
theorem waited_step {dep : Deployment} {dex k : Pubkey} {a b : Chain} {e : TxEntry} (s : Step dep dex k a e b)
    (quiet : ¬ UpdatesPrice k e) : Lend.SamePrices (marketAt a k) (marketAt b k) ∧
      Waited (marketAt a k) a.slot.toNat (marketAt b k) b.slot.toNat := by
  have live := ((Never.reached_numbered Never.opsStep s.reached).markets dex k s.before).1
  have next : Audit.Never.Next dep dex a e b := ⟨s.reached, live.1, s.step⟩
  have clock := same_clock s.step
  have limits := (((Never.reached_sane Never.opsStep s.reached).2 dex).2.2.1 k s.before).1
  have still : marketAt b k = marketAt a k → Lend.SamePrices (marketAt a k) (marketAt b k) ∧
      Waited (marketAt a k) a.slot.toNat (marketAt b k) b.slot.toNat := fun same => by
    rw [same, clock]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, waited_time limits (Nat.le_refl _)⟩
  obtain ⟨prices, rules⟩ := QuietPrices.stay next s.before s.after quiet
  rcases FundingRows.step next s.before s.after with words | ⟨metas, sg, data, calls, rfl, byte⟩
  rotate_left
  · exact still (QuietPrices.unnamed s.step (QuietPrices.other_update quiet byte))
  have last := prices.2.1
  refine ⟨prices, Nat.le_of_eq (congrArg UInt64.toNat clock.symm), top_same rules, last, ?_⟩
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  rw [clock]
  rcases words s.after.2.1 with same | ⟨since, less⟩
  · rw [owed_same rules _ last same]
    exact Nat.le_refl _
  · rw [owed_now _ _ (.inl (congrArg UInt64.toNat since))]
    exact less

/-- **A price update**, where no side is cut and the mark was at most `most`. -/
theorem moved_price {dep : Deployment} {dex k : Pubkey} {a b : Chain} {e : TxEntry} {most : Nat}
    (s : Step dep dex k a e b) (price : UpdatesPrice k e) (uncut : Uncut (marketAt a k))
    (below : (marketAt a k).markPrice.toNat ≤ most) :
    Moved most (marketAt a k) a.slot.toNat (marketAt b k) b.slot.toNat := by
  have limits := (((Never.reached_sane Never.opsStep s.reached).2 dex).2.2.1 k s.before).1
  have clock := same_clock s.step
  rcases g2_price_call dep dex k a b e s price with same | ⟨d, ok, at_, pid, key, now⟩
  · rw [same, clock]
    exact (waited_time limits (Nat.le_refl _)).moved ⟨rfl, rfl, rfl, rfl⟩
  have before : d.mkt.before = marketAt a k := by
    rw [← at_, ← key]
    rfl
  have lim := call_limits dep s.reached d at_ pid ok
  have slot : d.c.slot = a.slot := congrArg Chain.slot at_
  have rules : top d.mkt.after = top d.mkt.before := by
    rw [(price_effect d lim ok).1]
    rfl
  obtain ⟨long, short⟩ := price_uncut d lim ok (before.symm ▸ uncut)
  have owed_ := owed_left d lim ok
  rw [slot] at owed_
  have start : owedAt d.mkt.before a.slot.toNat = d.owed := by
    unfold Price.owed
    rw [slot]
  rw [← before] at below
  rw [now, clock, ← before]
  refine ⟨Nat.le_refl _, rules, by rw [long, short]; omega, ?_⟩
  rw [long, owed_, start, Nat.sub_self, Nat.mul_zero, Nat.add_zero, Int.natAbs_neg]
  have paid := Nat.mul_le_mul_right Price.perUnit (signed_le d.owed d.funding)
  have funded := funded_le d
  have charged := Nat.mul_le_mul_left d.charged below
  have rest := Nat.mul_le_mul_left most (left_charged d)
  rw [Nat.mul_add, Nat.mul_comm most d.charged] at rest
  omega

/-! ### Every history -/

/-- What every step does, and time and the removal of empty accounts, a whole history does. -/
theorem along {R : Chain → TxEntry → Chain → Prop} {Q : Rec.Market → Nat → Rec.Market → Nat → Prop}
    {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {es : List TxEntry}
    (plain : ∀ a e b, R a e b → EntryStep dep a e b)
    (trans : ∀ {l m n : Rec.Market} {s t u : Nat}, Q l s m t → Q m t n u → Q l s n u)
    (each : ∀ a e b, R a e b → Step dep dex k a e b →
      Q (marketAt a k) a.slot.toNat (marketAt b k) b.slot.toNat)
    (wait : ∀ (m : Rec.Market) (s t : Nat), Limits m → s ≤ t → Q m s m t)
    (reached : Reached Percolator.Core.program dep c) (market : MarketOf c dep.progId dex k)
    (path : HistoryPath R c es c') (end_ : MarketOf c' dep.progId dex k)
    (sameId : (marketAt c' k).marketId = (marketAt c k).marketId) (open_ : (marketAt c' k).status ≠ STATUS_RESOLVED) :
    Q (marketAt c k) c.slot.toNat (marketAt c' k) c'.slot.toNat := by
  have simple : ∀ {a b fs}, HistoryPath R a fs b → HistoryPath (EntryStep dep) a fs b := by
    intro a b fs h
    induction h with
    | nil => exact .nil _
    | entry step _ ih => exact .entry (plain _ _ _ step) ih
    | reap _ ih => exact .reap ih
    | time slot accts _ ih => exact .time slot accts ih
  have reached_ : ∀ {a gone}, HistoryPath (EntryStep dep) c gone a → Reached Percolator.Core.program dep a := by
    intro a gone before
    obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
    exact ⟨entry, ne, c₀, _, fresh, path_append old before⟩
  have limits : ∀ {a}, Reached Percolator.Core.program dep a → MarketOf a dep.progId dex k → Limits (marketAt a k) :=
    fun r is => (((Never.reached_sane Never.opsStep r).2 dex).2.2.1 k is).1
  -- a quiet moment leaves the record
  have still : ∀ {a b : Chain}, Reached Percolator.Core.program dep a → Never.Quiet dep.progId a b →
      MarketOf a dep.progId dex k → MarketOf b dep.progId dex k → marketAt b k = marketAt a k := by
    intro a b _ quiet was is
    unfold marketAt
    rw [quiet.data k was.1 is.1]
  suffices all : ∀ a fs b, HistoryPath R a fs b → b = c' → ∀ gone, HistoryPath (EntryStep dep) c gone a →
      Q (marketAt a k) a.slot.toNat (marketAt b k) b.slot.toNat from all c es c' path rfl [] (.nil _)
  intro a fs b run
  induction run with
  | nil a =>
    intro isEnd gone before
    subst isEnd
    exact wait _ _ _ (limits (reached_ before) end_) (Nat.le_refl _)
  | @entry a mid b e fs one rest ih =>
    intro isEnd gone before
    have after : HistoryPath (EntryStep dep) c (gone ++ [e]) mid :=
      path_append before (.entry (plain _ _ _ one) (.nil _))
    have thereA := still_there dep dex k c a c' gone _ reached before (simple (isEnd ▸ HistoryPath.entry one rest))
      market end_ sameId open_
    have thereB := still_there dep dex k c mid c' _ _ reached after (simple (isEnd ▸ rest)) market end_ sameId open_
    exact trans (each a e mid one ⟨reached_ before, plain _ _ _ one, thereA.1, thereB.1,
      thereB.2.1.trans thereA.2.1.symm, thereB.2.2.1⟩) (ih isEnd _ after)
  | @reap a b fs rest ih =>
    intro isEnd gone before
    have after : HistoryPath (EntryStep dep) c gone (reapZeroLamportAccounts a) := by
      simpa using path_append before (.reap (.nil _))
    have thereA := still_there dep dex k c a c' gone _ reached before (simple (isEnd ▸ HistoryPath.reap rest))
      market end_ sameId open_
    have thereB := still_there dep dex k c _ c' gone _ reached after (simple (isEnd ▸ rest)) market end_ sameId open_
    have now := still (reached_ before) (Never.quiet_reap reached.2.1) thereA.1 thereB.1
    have done := ih isEnd gone after
    rw [now] at done
    exact done
  | @time a mid b fs slot accts rest ih =>
    intro isEnd gone before
    have after : HistoryPath (EntryStep dep) c gone mid := by
      simpa using path_append before (.time slot accts (.nil _))
    have thereA := still_there dep dex k c a c' gone _ reached before
      (simple (isEnd ▸ HistoryPath.time slot accts rest))
      market end_ sameId open_
    have thereB := still_there dep dex k c mid c' gone _ reached after (simple (isEnd ▸ rest)) market end_ sameId open_
    have now := still (reached_ before) (Never.quiet_time accts) thereA.1 thereB.1
    have done := ih isEnd gone after
    rw [now] at done
    exact trans (wait _ _ _ (limits (reached_ before) thereA.1) slot) done

theorem moved {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {es : List TxEntry} {most : Nat}
    (reached : Reached Percolator.Core.program dep c) (market : MarketOf c dep.progId dex k)
    (path : HistoryPath (StepBelow dep k most) c es c') (end_ : MarketOf c' dep.progId dex k)
    (sameId : (marketAt c' k).marketId = (marketAt c k).marketId) (open_ : (marketAt c' k).status ≠ STATUS_RESOLVED) :
    Moved most (marketAt c k) c.slot.toNat (marketAt c' k) c'.slot.toNat :=
  along (Q := Moved most) (fun _ _ _ one => one.1) Moved.trans
    (fun a e b one s => by
      by_cases price : UpdatesPrice k e
      · exact moved_price s price (one.2 price).1 (one.2 price).2
      · have := waited_step s price
        exact this.2.moved this.1)
    (fun _ _ _ lim later => (waited_time lim later).moved ⟨rfl, rfl, rfl, rfl⟩) reached market path end_ sameId open_

/-- **Sentence 1.** -/
theorem neverAboveTheCap : NeverAboveTheCap := by
  intro dep dex k c c' es most reached market m m' path end_ sameId open_
  have capped := (moved reached market path end_ sameId open_).capped
  have unit : PREM_FULL.toNat * SLOTS_PER_8H.toNat = Price.perUnit * K_SCALE.toNat := by decide
  rw [unit, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_right _ _) capped)

/-- **Sentence 2.** -/
theorem oneSidePaysTheOther : OneSidePaysTheOther := by
  intro dep dex k c c' es most reached market m m' path end_ sameId open_
  exact (moved reached market path end_ sameId open_).both

/-- **Sentence 3.** -/
theorem silenceIsCapped : SilenceIsCapped := by
  intro dep dex k c c' es reached market m m' path silent end_ sameId open_
  have quiet : ∀ {a b fs}, HistoryPath (EntryStep dep) a fs b → (∀ e ∈ fs, ¬ UpdatesPrice k e) →
      HistoryPath (fun a e b => EntryStep dep a e b ∧ ¬ UpdatesPrice k e) a fs b := by
    intro a b fs h
    induction h with
    | nil => exact fun _ => .nil _
    | entry step _ ih =>
      exact fun no => .entry ⟨step, no _ List.mem_cons_self⟩ (ih fun e h => no e (List.mem_cons_of_mem _ h))
    | reap _ ih => exact fun no => .reap (ih no)
    | time slot accts _ ih => exact fun no => .time slot accts (ih no)
  have waited : Waited m c.slot.toNat m' c'.slot.toNat :=
    along (Q := Waited) (fun _ _ _ one => one.1) Waited.trans (fun a e b one s => (waited_step s one.2).2)
      (fun _ _ _ lim later => waited_time lim later) reached market (quiet path silent) end_ sameId open_
  refine Nat.le_trans waited.capped (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  have := waited.time
  unfold counted
  omega

/-- **Sentence 4.** -/
theorem oneStepForBoth : OneStepForBoth := by
  intro d lim ok held
  have allowed := (price_works d lim).mp ok
  unfold Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, step, -⟩ := allowed
  have less := Nat.mul_le_mul_right K_SCALE.toNat (step.resolve_left held).2.1
  have room := funding_room d
  unfold Price.room at room
  rw [ite_eq_right held, Nat.sub_mul] at room
  omega

end Percolator.Core.Proofs.FundingCeiling

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.FundingCeiling."
