import Percolator.Core.Proofs.CoveredStays
import Percolator.Core.Proofs.CrossMargin
import Percolator.Core.Proofs.TakeoverAllowed
import Percolator.Core.Proofs.TradeCounts

/-!
# Headline 1a for the trades and the takeover: nobody takes what is covered

A trade changes positions only of the two traders, and each of them signed or has a matcher. A takeover of a covered
portfolio with no gain waiting is refused: it is up to date, so its worth now is its paid money, and the takeover's own
rule does not allow it (`covered_up_to_date_is_not_taken`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Covered

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline (NoGainWaits marginNow worthNow money booked result)

/-- **Ops 11 and 23.** A trade keeps the positions of everybody but the two traders. -/
theorem trade {d : TradeText.Deal} {matcher : List Pubkey} (done : TradeDone.Done d matcher) {dex p : Pubkey}
    (is : PortfolioOf d.before d.pid dex p) (notA : p ≠ d.a) (notB : p ≠ d.b) : Stays d.before d.after p := by
  refine .account (TradeDone.kept done (.inl is.1) notA notB fun traded => ?_)
  obtain ⟨f, mem, here⟩ := List.mem_map.mp traded
  exact absurd here.symm (not_size is (done.markets f mem).1.2.1 sizes.2.1)

/-- Settled: nothing is left to book. -/
private theorem no_result {c : Chain} {p : Pubkey} (settled : Settled c p) {l : Rec.Leg} (mem : l ∈ positions c p) :
    result c l = 0 := by
  unfold result PortfolioText.resultOf
  split
  · rfl
  rename_i held
  have same : l.entryK = index (marketAt c l.market) l.side := (settled l mem held).1
  dsimp only
  rw [same, Int.sub_self, Int.mul_zero, Int.zero_ediv]
  omega

/-- Up to date and no gain waiting: no gain is unpaid, so the worth now is the paid money. -/
private theorem worth_is_paid {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (up : UpToDate c p) (free : NoGainWaits c p) : worthNow c p = money c p := by
  have none_ : ∀ l ∈ positions c p, booked c l = 0 := by
    intro l mem
    have value : booked c l = l.posPnl.toNat := by
      unfold booked
      rw [no_result up.1 mem, Int.add_zero]
    by_cases zero : l.posPnl = 0
    · rw [value, zero]
      rfl
    have positive : 0 < l.posPnl.toNat := Nat.pos_of_ne_zero fun e => zero (UInt64.toNat_inj.mp e)
    have can := free l mem (by omega)
    have held : l.posPnl.toNat ≤ (marketAt c l.market).totalPosPnl.toNat := by
      have mk := ((sane.2.1 _ is).2.2.2 l mem).1
      have sum := (sane.1 [p] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
        (fun q listed => (List.mem_singleton.mp listed) ▸ is) l.market mk).2.2.1
      refine Nat.le_trans ?_ sum
      simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact Proofs.PortfolioMoney.le_sum (f := fun x : Rec.Leg => x.posPnl.toNat) (List.mem_filter.mpr ⟨mem, by simp⟩)
    have owed : UInt64.ofNat ((marketAt c l.market).totalPosPnl.toNat - l.posPnl.toNat + (booked c l).toNat) =
        (marketAt c l.market).totalPosPnl := by
      rw [value, Int.toNat_natCast, Nat.sub_add_cancel held, UInt64.ofNat_toNat]
    dsimp only at can
    rw [owed] at can
    have nothing := (up.2.1 l mem).1
    unfold Positions.payable at nothing
    rw [ite_eq_right (not_not_intro can.1), ite_eq_left can.2] at nothing
    exact absurd (UInt64.toNat_inj.mp nothing) zero
  unfold worthNow
  rw [List.map_congr_left none_, List.map_const', List.sum_replicate_int, Int.mul_zero, Int.add_zero]

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf TakeoverText.positionAt marketAt portfolioAt in
/-- The takeover's rule says no. -/
private theorem not_allowed {h : TakeoverText.Hit} {gains : UInt64} (sane : Sane h.before h.pid h.dex)
    (is : PortfolioOf h.before h.pid h.dex h.loser) (up : UpToDate h.before h.loser)
    (covered : marginNow h.before h.loser ≤ money h.before h.loser) (mem : h.x ∈ positions h.before h.loser)
    (allowed : (Impl.Takeover.allowed (TakeoverDone.inputOf h gains).p (TakeoverDone.inputOf h gains).x
      (TakeoverDone.inputOf h gains).gains).eval = .ok true) : False := by
  obtain ⟨p1, p2, p3⟩ := TakeoverDone.purse_is h.before h.loser
  have ex : (TakeoverDone.inputOf h gains).x = TradeDone.positionOf h.x := TakeoverDone.read_is _ _ _
  have ep : (TakeoverDone.inputOf h gains).p = TradeDone.purseOf h.before h.loser := rfl
  rw [ex, ep] at allowed
  exact CrossMargin.covered_up_to_date_is_not_taken sane is up covered h.x mem _ _ p1 p2 p3 rfl rfl _ allowed

/-- **Op 15.** -/
theorem takeover {h : TakeoverText.Hit} (done : TakeoverDone.Done h) {sg : List Pubkey} {dex p : Pubkey}
    (signed : (portfolioAt h.before h.taker).owner ∈ sg) (sane : Sane h.before h.pid dex)
    (is : PortfolioOf h.before h.pid dex p) (unsigned : (portfolioAt h.before p).owner ∉ sg)
    (free : NoGainWaits h.before p) (covered : (marginNow h.before p : Int) ≤ worthNow h.before p) :
    Stays h.before h.after p := by
  have notTaker : p ≠ h.taker := fun same => unsigned (same ▸ signed)
  by_cases mine : p = h.loser
  · subst mine
    have here : dex = h.dex := is.2.2.2.symm.trans done.records.1.2.2.2
    subst here
    have up := done.upToDate.1
    rw [worth_is_paid sane is up free] at covered
    obtain ⟨gains, o, b, op⟩ := TakeoverDone.opened done sane
    obtain ⟨-, -, -, ⟨live, -⟩, -⟩ := TakeoverDone.onlyIf done sane
    have mem : h.x ∈ positions h.before h.loser := by
      unfold TakeoverText.Hit.x TakeoverText.positionAt at live ⊢
      rcases TradeDone.one_record (k := h.market) sane is with none_ | ⟨l, one, mem, -⟩
      · rw [none_] at live
        exact absurd rfl live
      · rw [one]
        exact mem
    exact (not_allowed sane is up (Int.ofNat_le.mp covered) mem op.steps.allowed).elim
  · obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, rest⟩ := done.calculation
    refine .account (rest p ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨not_size is done.records.2.2.2.1 sizes.2.1, mine, notTaker⟩

end Percolator.Core.Proofs.Covered

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Covered."
