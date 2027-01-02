import Percolator.Core.Proofs.CrossMarginRefresh

/-!
# Cross margin in full: below 2^64 - 1 no gain is cut

Where every trader's paid money covers that trader's losses, the positive results that are not booked yet are backed by
the tokens in the vault and the market's ROUNDING WON. So a market never reaches 2^64 - 1 if what it owes its winners,
the tokens and the rounding won fit below it together.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- The result of a position at the current price, before any cap. -/
def rawResult (c : Chain) (l : Rec.Leg) : Int :=
  if l.side = SIDE_FLAT then 0 else
    (l.qty.toNat : Int) * moved l (index (marketAt c l.market) l.side) /
      (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS)

def openResult (c : Chain) (l : Rec.Leg) : Nat := (rawResult c l).toNat

/-- No market reaches 2^64 - 1 when these portfolios book what they win. -/
def NoGainCap (c : Chain) (pid dex : Pubkey) (todo : List Pubkey) : Prop :=
  ∀ k, MarketOf c pid dex k →
    (marketAt c k).totalPosPnl.toNat + heldIn c todo k (openResult c) ≤ most

/-- `moved` never rounds a position's result up. -/
private theorem moved_le (l : Rec.Leg) (i : UInt64) (some : 0 < l.factor.toNat) :
    moved l i * (l.factor.toNat : Int) ≤ ((i.toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) := by
  have one : (Audit.FACTOR_ONE : Nat) = 1000000000000000000 := by decide +kernel
  unfold moved
  have pos : (0 : Int) < l.factor.toNat := by omega
  have down := Int.ediv_mul_le (((i.toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat)) (Int.ne_of_gt pos)
  have low : -(2 ^ 128 : Int) ≤
      ((i.toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) / (l.factor.toNat : Int) := by
    refine (Int.le_ediv_iff_mul_le pos).mpr ?_
    have := l.entryK.toNat_lt
    have far : -(2 ^ 64 : Int) * (Audit.FACTOR_ONE : Nat) ≤
        ((i.toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    rw [one] at far ⊢
    omega
  generalize ((i.toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) / (l.factor.toNat : Int) = q at down low ⊢
  dsimp only
  split
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right low (Int.le_of_lt pos)) down
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.min_le_left _ _) (Int.le_of_lt pos)) down

/-- The rounded result is at most what is not booked, not rounded. -/
private theorem raw_le_open {c : Chain} {l : Rec.Leg} (live : l.side ≠ SIDE_FLAT) (some : 0 < l.factor.toNat) :
    (rawResult c l : Rat) ≤ Lent.open_ (marketAt c l.market) l := by
  have down := moved_le l (index (marketAt c l.market) l.side) some
  have scale : (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS : Nat) = 10000000000000000 := by decide
  have floor : rawResult c l * (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS : Nat) ≤
      (l.qty.toNat : Int) * moved l (index (marketAt c l.market) l.side) := by
    unfold rawResult
    rw [ite_eq_right live]
    push_cast
    exact Int.ediv_mul_le _ (by decide)
  have all : rawResult c l * (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS : Nat) * (l.factor.toNat : Int) ≤
      (l.qty.toNat : Int) * (Audit.FACTOR_ONE : Nat) *
        (((index (marketAt c l.market) l.side).toNat : Int) - l.entryK.toNat) := by
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_right floor (Int.natCast_nonneg _)) ?_
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (Audit.FACTOR_ONE : Int)]
    exact Int.mul_le_mul_of_nonneg_left down (Int.natCast_nonneg _)
  have cast := Rat.intCast_le_intCast.mpr all
  have factor : (0 : Rat) < l.factor.toNat := Rat.natCast_pos.mpr some
  have scaled : (0 : Rat) < (POS_SCALE.toNat : Rat) * K_SCALE.toNat * Audit.PARTS :=
    Rat.mul_pos (Rat.mul_pos (Rat.natCast_pos.mpr (by decide)) (Rat.natCast_pos.mpr (by decide)))
      (Rat.natCast_pos.mpr (by decide))
  simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul] at cast
  refine Rat.le_of_mul_le_mul_right ?_ (Rat.mul_pos scaled factor)
  have cancel : Lent.open_ (marketAt c l.market) l *
        ((POS_SCALE.toNat : Rat) * K_SCALE.toNat * Audit.PARTS * l.factor.toNat) =
      (l.qty.toNat : Rat) * (Audit.FACTOR_ONE : Nat) *
        ((((index (marketAt c l.market) l.side).toNat : Int) - l.entryK.toNat : Int) : Rat) := by
    unfold Lent.open_
    rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt scaled), Rat.mul_assoc,
      Rat.mul_comm _ (l.factor.toNat : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt factor)]
  rw [cancel, ← Rat.mul_assoc]
  exact cast

/-- One position's unbooked gain is backed by what is not booked and by what already pays for its losses. -/
private theorem leg_backed {c : Chain} {l : Rec.Leg} (live : l.side ≠ SIDE_FLAT) (some : 0 < l.factor.toNat)
    (fit : -(most : Int) ≤ rawResult c l) :
    (openResult c l : Rat) ≤
      Lent.open_ (marketAt c l.market) l + (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Nat) := by
  have below := raw_le_open (c := c) live some
  have nonneg : (0 : Rat) ≤ (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Nat) := Rat.natCast_nonneg
  unfold openResult
  by_cases gain : 0 ≤ rawResult c l
  · have same : ((rawResult c l).toNat : Rat) = (rawResult c l : Rat) := by
      rw [← Rat.intCast_natCast, Int.toNat_of_nonneg gain]
    rw [same]
    exact Rat.le_trans below (by
      have := Rat.add_le_add_left (c := Lent.open_ (marketAt c l.market) l).mpr nonneg
      rwa [Rat.add_zero] at this)
  · have booked_ : result c l = rawResult c l := by
      have raw : rawResult c l = (l.qty.toNat : Int) * moved l (index (marketAt c l.market) l.side) /
          (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS) := ite_eq_right live
      unfold result PortfolioText.resultOf
      rw [ite_eq_right live, raw]
      rw [raw] at fit gain
      dsimp only
      change max (-(most : Int)) (min _ _) = _
      omega
    have paid : -(rawResult c l) ≤ (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Nat) := by
      unfold shortBy booked
      rw [booked_]
      omega
    have cast := Rat.intCast_le_intCast.mpr paid
    rw [Rat.intCast_neg, Rat.intCast_natCast] at cast
    rw [show (rawResult c l).toNat = 0 from Int.toNat_of_nonpos (by omega), show ((0 : Nat) : Rat) = 0 from rfl]
    grind

private theorem sum_backed {α : Type} (f g : α → Nat) (o : α → Rat) :
    ∀ (ls : List α), (∀ x ∈ ls, (f x : Rat) ≤ o x + g x) →
      (((ls.map f).sum : Nat) : Rat) ≤ (ls.map o).sum + (((ls.map g).sum : Nat) : Rat)
  | [], _ => by simp [Rat.add_zero]
  | x :: ls, each => by
    have head := each x List.mem_cons_self
    have rest := sum_backed f g o ls fun y m => each y (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons, Rat.natCast_add]
    grind

private theorem sum_split {α : Type} (f g h : α → Nat) (ls : List α) :
    (ls.map fun x => f x + g x + h x).sum = (ls.map f).sum + (ls.map g).sum + (ls.map h).sum := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A flat position counts for nothing. -/
private theorem held_open (c : Chain) (k : Pubkey) (ls : List Rec.Leg) :
    ((ls.filter (·.market = k)).map (openResult c)).sum =
      (((ls.filter (·.side ≠ SIDE_FLAT)).filter (·.market = k)).map (openResult c)).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases flat : l.side = SIDE_FLAT
    · have zero : openResult c l = 0 := by
        unfold openResult rawResult
        rw [ite_eq_left flat]
        rfl
      rw [List.filter_cons_of_neg (p := fun x : Rec.Leg => decide (x.side ≠ SIDE_FLAT)) (by simp [flat]),
        List.filter_cons]
      split
      · rw [List.map_cons, List.sum_cons, zero, Nat.zero_add]
        exact ih
      · exact ih
    · rw [List.filter_cons_of_pos (p := fun x : Rec.Leg => decide (x.side ≠ SIDE_FLAT)) (by simp [flat]),
        List.filter_cons, List.filter_cons]
      split
      · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      · exact ih

/-- What one trader can win in one market, not booked yet, is backed by the trader's money and what is booked. -/
private theorem portfolio_backed {c : Chain} {pid dex k q : Pubkey} (sane : Sane c pid dex)
    (isQ : PortfolioOf c pid dex q) (pays : PaysOwnLosses c q)
    (fit : ∀ l ∈ positions c q, LossesFit c pid dex l.market) :
    (((((positions c q).filter (·.market = k)).map (openResult c)).sum : Nat) : Rat) ≤
      Lent.due c q k + ((money c q + (((positions c q).filter (·.market = k)).map (·.posPnl.toNat)).sum : Nat) : Rat)
    := by
  have each : ∀ l ∈ Lent.held c q k, (openResult c l : Rat) ≤
      Lent.open_ (marketAt c k) l + (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Nat) := by
    intro l mem
    obtain ⟨sidedMem, here⟩ := List.mem_filter.mp mem
    have here : l.market = k := of_decide_eq_true here
    obtain ⟨member, live⟩ := List.mem_filter.mp sidedMem
    have live : l.side ≠ SIDE_FLAT := of_decide_eq_true live
    have written := ((sane.2.1 q isQ).2.2.2 l member).2.2.2.2.2.1 live
    have fits : -(most : Int) ≤ rawResult c l := by
      have kept := fit l member q isQ l sidedMem rfl
      rw [show Impl.Settle.most.toNat = most from by decide] at kept
      unfold rawResult
      rwa [ite_eq_right live]
    have one := leg_backed live (UInt64.lt_iff_toNat_lt.mp written.1) fits
    rwa [here] at one
  have all := sum_backed (openResult c) (fun l => shortBy c l + l.lockedMm.toNat + l.posPnl.toNat)
    (Lent.open_ (marketAt c k)) _ each
  rw [sum_split (shortBy c) (·.lockedMm.toNat) (·.posPnl.toNat)] at all
  have only : ∀ f : Rec.Leg → Nat, ((Lent.held c q k).map f).sum ≤ ((positions c q).map f).sum := fun f =>
    Nat.le_trans (sum_filter_le f _ _) (sum_filter_le f _ _)
  have short : ((Lent.held c q k).map (shortBy c)).sum ≤ (portfolioAt c q).capital.toNat :=
    Nat.le_trans (only _) pays
  have locks : ((Lent.held c q k).map (·.lockedMm.toNat)).sum ≤ (portfolioAt c q).totalLockedMm.toNat := by
    have exact_ := (sane.2.1 q isQ).1.1
    rw [Proofs.PortfolioThen.active_sum] at exact_
    exact Nat.le_trans (only _) (Nat.le_of_eq exact_.symm)
  have pnl : ((Lent.held c q k).map (·.posPnl.toNat)).sum ≤
      (((positions c q).filter (·.market = k)).map (·.posPnl.toNat)).sum := by
    change ((((positions c q).filter (·.side ≠ SIDE_FLAT)).filter (·.market = k)).map (·.posPnl.toNat)).sum ≤ _
    rw [List.filter_filter, show (fun x : Rec.Leg => decide (x.market = k) && decide (x.side ≠ SIDE_FLAT)) =
      (fun x => decide (x.side ≠ SIDE_FLAT) && decide (x.market = k)) from funext fun _ => Bool.and_comm _ _,
      ← List.filter_filter]
    exact sum_filter_le _ _ _
  rw [held_open c k (positions c q)]
  change (((((Lent.held c q k).map (openResult c)).sum : Nat)) : Rat) ≤ _
  refine Rat.le_trans all ?_
  refine Rat.add_le_add_left.mpr (Rat.natCast_le_natCast.mpr ?_)
  unfold money
  omega

/-- The same for all traders. -/
private theorem traders_backed {c : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex) :
    ∀ (ps : List Pubkey), (∀ q ∈ ps, PortfolioOf c pid dex q) → (∀ q ∈ ps, PaysOwnLosses c q) →
      (∀ q ∈ ps, ∀ l ∈ positions c q, LossesFit c pid dex l.market) →
      ((heldIn c ps k (openResult c) : Nat) : Rat) ≤
        Lent.dues c ps k + (((ps.map (money c)).sum + heldIn c ps k (·.posPnl.toNat) : Nat) : Rat)
  | [], _, _, _ => by simp [heldIn, Lent.dues, Rat.add_zero]
  | q :: ps, are, pays, fit => by
    have head := portfolio_backed (k := k) sane (are q List.mem_cons_self) (pays q List.mem_cons_self)
      (fit q List.mem_cons_self)
    have rest := traders_backed (k := k) sane ps (fun x m => are x (List.mem_cons_of_mem _ m))
      (fun x m => pays x (List.mem_cons_of_mem _ m)) (fun x m => fit x (List.mem_cons_of_mem _ m))
    simp only [heldIn, Lent.dues, List.map_cons, List.sum_cons, Rat.natCast_add] at head rest ⊢
    grind

/-- The market's pool and the traders' money are in the vault. -/
private theorem vault_covers {c : Chain} {pid dex vault k : Pubkey} {traders : List Pubkey}
    (backed : VaultCovers c pid dex vault) (mk : MarketOf c pid dex k)
    (once : traders.Nodup) (are : ∀ q ∈ traders, PortfolioOf c pid dex q) :
    (marketAt c k).realizedPool.toNat + (traders.map (money c)).sum ≤ tokens c vault := by
  have other : k ∉ traders := fun member => market_ne_portfolio mk (are k member) rfl
  have all := backed (k :: traders) (List.nodup_cons.mpr ⟨other, once⟩)
  have pool : (marketAt c k).realizedPool.toNat ≤ owedBy c pid dex k := by
    unfold owedBy
    dsimp only
    rw [ite_eq_left mk]
    omega
  have moneys : ∀ ps : List Pubkey, (∀ q ∈ ps, PortfolioOf c pid dex q) →
      (ps.map (money c)).sum ≤ (ps.map (owedBy c pid dex)).sum := by
    intro ps
    induction ps with
    | nil => exact fun _ => Nat.le_refl _
    | cons q ps ih =>
      intro are
      have isQ := are q List.mem_cons_self
      have one : money c q ≤ owedBy c pid dex q := by
        have no : ¬ MarketOf c pid dex q := fun m => market_ne_portfolio m isQ rfl
        unfold owedBy money
        dsimp only
        rw [ite_eq_right no, ite_eq_left isQ]
        exact Nat.le_refl _
      have rest := ih fun x m => are x (List.mem_cons_of_mem _ m)
      simp only [List.map_cons, List.sum_cons]
      omega
  have traders_ := moneys traders are
  unfold owedByAll at all
  rw [List.map_cons, List.sum_cons] at all
  omega

theorem balanced_noGainCap {c : Chain} {pid dex vault : Pubkey} {traders : List Pubkey} {w : Pubkey → Rat}
    (sane : Sane c pid dex) (backed : VaultCovers c pid dex vault) (once : traders.Nodup)
    (are : ∀ q ∈ traders, PortfolioOf c pid dex q)
    (allTraders : ∀ p, PortfolioOf c pid dex p → positions c p ≠ [] → p ∈ traders)
    (pays : ∀ q ∈ traders, PaysOwnLosses c q)
    (good : ∀ q ∈ traders, ∀ l ∈ positions c q, (marketAt c l.market).status = STATUS_ACTIVE ∧
      LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market (w l.market))
    (cap : ∀ p ∈ traders, ∀ l ∈ positions c p,
      ((marketAt c l.market).totalPosPnl.toNat : Rat) + tokens c vault + max (w l.market) 0 ≤ most) :
    NoGainCap c pid dex traders := by
  intro k mk
  by_cases held_ : ∃ p ∈ traders, ∃ l ∈ positions c p, l.market = k
  rotate_left 1
  · have zero : ∀ ps : List Pubkey, (∀ p ∈ ps, p ∈ traders) → heldIn c ps k (openResult c) = 0 := by
      intro ps
      induction ps with
      | nil => exact fun _ => rfl
      | cons p ps ih =>
        intro sub
        have none_ : (positions c p).filter (·.market = k) = [] :=
          List.filter_eq_nil_iff.mpr fun l member here =>
            held_ ⟨p, sub p List.mem_cons_self, l, member, of_decide_eq_true here⟩
        have rest := ih fun x m => sub x (List.mem_cons_of_mem _ m)
        unfold heldIn at rest ⊢
        rw [List.map_cons, List.sum_cons, none_, rest]
        rfl
    rw [zero traders fun _ m => m, Nat.add_zero]
    have := (marketAt c k).totalPosPnl.toNat_lt
    unfold most
    omega
  obtain ⟨p, trader, l, member, here⟩ := held_
  have active := good p trader l member
  have limit := cap p trader l member
  rw [here] at active limit
  obtain ⟨on, -, owes⟩ := active
  obtain ⟨ps, nodup, portfolios, unbooked, balance⟩ := owes.active mk on
  have same : Lent.dues c traders k = Lent.dues c ps k := by
    refine Lent.sums_agree once nodup (fun a m due_ => unbooked a (are a m) due_) (fun a m due_ => ?_)
    exact allTraders a (portfolios a m) fun none_ => due_ (Lent.due_none fun x mem => by
      rw [none_] at mem
      exact absurd mem List.not_mem_nil)
  have fits : ∀ q ∈ traders, ∀ x ∈ positions c q, LossesFit c pid dex x.market :=
    fun q m x mem => (good q m x mem).2.1
  have sum := traders_backed (k := k) sane traders are pays fits
  have booked_ : heldIn c traders k (·.posPnl.toNat) ≤ (marketAt c k).totalPosPnl.toNat :=
    (sane.1 traders once are k mk).2.2.2.2.1
  have vaulted := vault_covers backed mk once are
  rw [same] at sum
  have room : Lent.room (marketAt c k) ≤
      ((marketAt c k).realizedPool.toNat : Rat) - ((marketAt c k).totalPosPnl.toNat : Rat) := by
    have whole : ((marketAt c k).realizedPool.toNat : Int) - (marketAt c k).crossMarginLent.toNat -
        (marketAt c k).totalPosPnl.toNat ≤
        ((marketAt c k).realizedPool.toNat : Int) - (marketAt c k).totalPosPnl.toNat := by omega
    have cast := Rat.intCast_le_intCast.mpr whole
    rw [Rat.intCast_sub ((marketAt c k).realizedPool.toNat : Int) ((marketAt c k).totalPosPnl.toNat : Int),
      Rat.intCast_natCast, Rat.intCast_natCast] at cast
    exact cast
  have pnl := Rat.natCast_le_natCast.mpr booked_
  have vault_ := Rat.natCast_le_natCast.mpr vaulted
  have won : w k ≤ max (w k) 0 := by
    rw [Rat.max_def]
    split
    · assumption
    · exact Rat.le_refl
  refine Rat.natCast_le_natCast.mp ?_
  rw [Rat.natCast_add] at vault_ sum ⊢
  grind

end Percolator.Core.Proofs.CrossMarginFull

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.CrossMarginFull.balanced_noGainCap"
