import Percolator.Core.Proofs.CrossMarginRoundTwo
import Percolator.Core.Proofs.LentSteps

/-!
# Cross margin in full (5): `EveryGainBecomesCash` (`Audit/Headline.lean`)
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exit (Unsigned)

/-- What the proof reads from a chain that the program can reach. -/
private theorem ready_of_reached {dep : Deployment} {c : Chain} {dex : Pubkey}
    (reached : Reached Percolator.Core.program dep c) (there : DexOf c dep.progId dex)
    (only : OnlyItSigns dep (dexAt c dex).vaultPda) (few : tokens c (dexAt c dex).vaultPda < most)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    Exit.Ready c dep.progId dex (dexAt c dex).vaultPda ∧ (c.acctOrEmpty dex).lamports ≠ 0 ∧
      Exit.Numbers c dep.progId dex := by
  have sane := Proofs.HistoryMoneyAll.staysSane Proofs.Never.opsStep dep c dex reached there
  have usable := sane.2 only
  have exact_ := Proofs.Exact.reached_exact_of Proofs.Never.opsStep reached dex
  exact ⟨⟨sane.1, exact_, usable.2, usable.1.1.2.1, few, sizes⟩, sane.1.2.2.2 dex (Or.inl ⟨rfl, there⟩),
    fun _ market => Percolator.DexSol.numbered sane.1 market⟩

theorem everyGainBecomesCash : EveryGainBecomesCash := by
  intro dep c dex traders w reached there vault only few sizes once are allTraders good cap
  obtain ⟨ready, lives, numbers⟩ := ready_of_reached reached there only few sizes
  have trader : ∀ q, PortfolioOf c dep.progId dex q → ∀ l ∈ positions c q, q ∈ traders :=
    fun q is l inside => allTraders q is (List.ne_nil_of_mem inside)
  have start : Good c dep.progId dex w := by
    intro q is l inside
    obtain ⟨active, ⟨_, history⟩, fit⟩ := (good q (trader q is l inside)).2 l inside
    have market : MarketOf c dep.progId dex l.market := ((ready.sane.2.1 q is).2.2.2 l inside).1
    exact ⟨active, fit, (Proofs.Lent.owes_history history).2 active⟩
  have room : NoGainCap c dep.progId dex traders :=
    balanced_noGainCap ready.sane ready.backed once are allTraders (fun q m => (good q m).1)
      (fun q m l inside => start q (are q m) l inside) cap
  have elsewhere : ∀ q, PortfolioOf c dep.progId dex q → q ∉ traders → SettledAt c q :=
    fun q is outside l inside => absurd (trader q is l (List.mem_filter.mp inside).1) outside
  obtain ⟨n1, c1, few1, -, path1, kept1, settled1, worth1, -⟩ := round_one traders once ready there lives numbers
    (fun p m => ⟨are p m, (good p m).1⟩) elsewhere start room
  obtain ⟨n2, c2, few2, -, path2, kept2, settled2, upToDate, -, worth2⟩ := round_two traders kept1.ready kept1.there
    kept1.lives kept1.numbers (fun p m => (kept1.portfolios p).mpr (are p m)) settled1 kept1.good
  have kept := kept1.trans kept2
  have path : Unsigned dep.progId c (n1 + (n2 + 0)) c2 := path1 _ _ (path2 0 c2 (Unsigned.done c2))
  refine ⟨n1 + (n2 + 0), c2, by omega, path, fun p member => ?_⟩
  have isP := are p member
  have isP1 := (kept1.portfolios p).mpr isP
  have isP2 := (kept.portfolios p).mpr isP
  refine ⟨upToDate p member, by rw [worth2 p isP1]; exact worth1 p member, fun l inside => ?_, kept.stayFwd p isP⟩
  obtain ⟨active, -, owes⟩ := kept.good p isP2 l inside
  have market : MarketOf c2 dep.progId dex l.market := ((kept.ready.sane.2.1 p isP2).2.2.2 l inside).1
  obtain ⟨ps, -, portfolios, -, sum⟩ := owes.active market active
  have nothing : Proofs.Lent.dues c2 ps l.market = 0 := Proofs.Lent.sum_zero _ _ fun q m =>
    Proofs.Lent.due_settled fun x mem here => here ▸ settled2 q (portfolios q m) x mem
  rw [nothing] at sum
  have short : ((marketAt c2 l.market).totalPosPnl.toNat : Rat) ≤
      (marketAt c2 l.market).realizedPool.toNat + w l.market := by
    have lent : (0 : Rat) ≤ (marketAt c2 l.market).crossMarginLent.toNat := Rat.natCast_nonneg
    unfold Proofs.Lent.room at sum
    rw [Rat.intCast_sub, Rat.intCast_sub] at sum
    simp only [Rat.intCast_natCast] at sum
    grind
  refine ⟨Rat.le_trans short (Rat.add_le_add_left.mpr (by grind)), fun none_ => ?_⟩
  have full : (marketAt c2 l.market).totalPosPnl.toNat ≤ funds (marketAt c2 l.market) := by
    have : (marketAt c2 l.market).totalPosPnl.toNat ≤ (marketAt c2 l.market).realizedPool.toNat :=
      Rat.natCast_le_natCast.mp (by grind)
    unfold funds
    omega
  have none := ((upToDate p member).2.1 l inside).1
  unfold payable at none
  rw [ite_eq_right (not_not_intro active), ite_eq_left full] at none
  exact UInt64.toNat_inj.mp none

end Percolator.Core.Proofs.CrossMarginFull

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.CrossMarginFull."
