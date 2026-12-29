import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.TakeoverMoney
import Percolator.Core.Proofs.TradeSentences

/-! # From `Done` to the facts

`opened`: in a sane DEX an accepted takeover (`Done`) is one run of the calculation on numbers that meet all premises
(`Fine`), with everything that it does (`Facts`), and the records afterwards hold its results. The sentences start here.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill (Book Position Purse)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith read purseOf positionOf Stored
  SameAccount sum_split sum_read)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps steps_iff)
open Percolator.Core.Proofs.TakeoverMoney (Holds Fine Facts facts)

/-- The purse read from the header has the position in this market in its sums. No other lock is above its margin. -/
theorem holds_of {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (up : UpToDate c p) (k : Pubkey) : Holds (purseOf c p) (read c p k) := by
  have split (field : Rec.Leg → UInt64) (got : Position → UInt64) (same : ∀ q, got (positionOf q) = field q)
      (none : got ⟨0, 0, 0, 0, 0, 0, 0⟩ = 0) : sumOf field (c.acctOrEmpty p).data = (got (read c p k)).toNat +
        (((positions c p).filter (·.market ∉ [k])).map fun q => (field q).toNat).sum := by
    rw [Proofs.PortfolioThen.active_sum]
    unfold Audit.PortfolioText.Call.sum
    have pos : List.filter (fun x => decide (x.active ≠ 0))
        (List.map (positionIn (c.acctOrEmpty p).data) (List.range 8)) = positions c p := rfl
    rw [pos, sum_split (fun q => (field q).toNat) [k] (by simp) (positions c p), List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, sum_read sane is field got same none k]
  have locks : sumOf Rec.Leg.lockedMm (c.acctOrEmpty p).data = (read c p k).lock.toNat +
      (((positions c p).filter (·.market ∉ [k])).map fun q => q.lockedMm.toNat).sum :=
    split _ (·.lock) (fun _ => rfl) rfl
  have mms : sumOf Rec.Leg.cachedMm (c.acctOrEmpty p).data = (read c p k).mm.toNat +
      (((positions c p).filter (·.market ∉ [k])).map fun q => q.cachedMm.toNat).sum :=
    split _ (·.mm) (fun _ => rfl) rfl
  have ims : sumOf Rec.Leg.cachedIm (c.acctOrEmpty p).data = (read c p k).im.toNat +
      (((positions c p).filter (·.market ∉ [k])).map fun q => q.cachedIm.toNat).sum :=
    split _ (·.im) (fun _ => rfl) rfl
  have rest : (((positions c p).filter (·.market ∉ [k])).map fun q => q.lockedMm.toNat).sum ≤
      (((positions c p).filter (·.market ∉ [k])).map fun q => q.cachedMm.toNat).sum := by
    have each : ∀ q ∈ (positions c p).filter (·.market ∉ [k]), q.lockedMm.toNat ≤ q.cachedMm.toNat := fun q hq =>
      UInt64.le_iff_toNat_le.mp (up.2.1 q (List.mem_filter.mp hq).1).2
    revert each
    generalize (positions c p).filter (·.market ∉ [k]) = l
    intro each
    induction l with
    | nil => exact Nat.le_refl _
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (each q List.mem_cons_self) (ih fun z hz => each z (List.mem_cons_of_mem _ hz))
  obtain ⟨h1, h2, h3, -⟩ := (sane.2.1 p is).1
  have e1 : (purseOf c p).locked.toNat = sumOf Rec.Leg.lockedMm (c.acctOrEmpty p).data := h1
  have e2 : (purseOf c p).allMm.toNat = sumOf Rec.Leg.cachedMm (c.acctOrEmpty p).data := h2
  have e3 : (purseOf c p).allIm.toNat = sumOf Rec.Leg.cachedIm (c.acctOrEmpty p).data := h3
  exact ⟨rfl, by omega, by omega, by omega, by omega⟩

theorem mark_of (m : Rec.Market) : (termsOf m).mark = m.markPrice := rfl

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf TradeDone.termsOf TradeDone.bookOf

open Classical in
/-- What the calculation is called with. -/
noncomputable def inputOf (h : Hit) (gains : UInt64) : Input where
  t := termsOf h.m
  feeBps := h.m.liqFeeBps
  asks := h.asks
  gains := gains
  young := decide (Young h.before h.m ∧ Priced h.before h.taker)
  m := bookOf h.m
  x := read h.before h.loser h.market
  y := read h.before h.taker h.market
  p := purseOf h.before h.loser
  q := purseOf h.before h.taker

/-- An accepted takeover, opened: the run and its results. -/
structure Opened (h : Hit) (gains : UInt64) (o : Output) (b : Between) : Prop where
  gainsAre : gains.toNat = min (h.gains h.loser) (2 ^ 64 - 1)
  steps : Steps (inputOf h gains) o b
  young : Young h.before h.m ∧ Priced h.before h.taker
  fine : Fine (inputOf h gains)
  facts : Facts (inputOf h gains) o b
  market : SameAccount h.before h.after h.market ∧ marketAt h.after h.market = marketWith h.m o.m
  loser : Side h h.loser o.p o.x
  taker : Side h h.taker o.q o.y
  only : ∀ k, k ∉ [h.market, h.loser, h.taker] → h.after.acctOrEmpty k = h.before.acctOrEmpty k

/-- The premises of the calculation, from the records. -/
theorem fine_of {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (priced : h.m.markPrice ≠ 0)
    (gains : UInt64) : Fine (inputOf h gains) := by
  obtain ⟨is1, is2, isM⟩ := done.records
  obtain ⟨up1, up2⟩ := done.upToDate
  have a1 := limits_of (sane.limits _ isM)
  have a2 : 0 < (termsOf h.m).mark := mark_of h.m ▸ UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun e =>
    priced (UInt64.toNat_inj.mp e))
  have a3 := numbers sane is1 isM up1
  have a4 := numbers sane is2 isM up2
  have a5 := holds_of sane is1 up1 h.market
  have a6 := holds_of sane is2 up2 h.market
  clear done sane is1 is2 isM up1 up2
  unfold inputOf
  exact ⟨a1, a2, a3, a4, a5, a6⟩

open Classical in
theorem opened {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    ∃ gains o b, Opened h gains o b := by
  obtain ⟨gains, m', x', y', p', q', e1, run, same, market, loser, taker, only⟩ := done.calculation
  obtain ⟨b, steps⟩ : ∃ b, Steps (inputOf h gains) ⟨m', x', p', y', q'⟩ b := by
    refine steps_iff.mp ?_
    unfold inputOf
    exact run
  have young : Young h.before h.m ∧ Priced h.before h.taker := by
    have := steps.young
    unfold inputOf at this
    exact of_decide_eq_true this
  have fine := fine_of done sane young.1.1 gains
  exact ⟨gains, ⟨m', x', p', y', q'⟩, b,
    ⟨e1, steps, young, fine, facts fine steps, ⟨same, market⟩, loser, taker, only⟩⟩

end Percolator.Core.Proofs.TakeoverDone
