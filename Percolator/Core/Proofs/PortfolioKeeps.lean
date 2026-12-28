import Percolator.Core.Proofs.PortfolioAfter

/-!
# Refresh and mode 0 (Ops 10 and 12): the whole call with its positions
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioKeeps
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit (positionIn)
open Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.PortfolioAttempt Percolator.Core.Proofs.PortfolioBooked
open Percolator.Core.Proofs.PortfolioLegs Percolator.Core.Proofs.PortfolioTable Percolator.Core.Proofs.PortfolioAfter
open Percolator.Core.Proofs.PortfolioMarkets
open Percolator.Core.Impl.PortfolioWalk (walk Seen Place Written refresh closeBroken pay payOrClose)

theorem not_closed {q q' : Position} (h : (Portfolio.closeIfBroke q).eval = .ok q') (stays : closes q = false) :
    q' = q := by
  rcases last_cases h with ⟨-, same⟩ | ⟨goes, -⟩
  · exact same
  · exact absurd (stays.symm.trans goes) (by decide)

variable {entry : Ptr → SolanaM Unit} {op : UInt8}

/-! ### The whole call with its positions -/

theorem refresh_did (wf : refresh.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∃ s1 s2 settled u r after,
      Did pay (refresh.decide 0) refresh.step.accWords Scalar.pure (fun _ => false) d s1 s2 settled u r after ∧
      (refreshAll (portfolioAt d.c (d.key 1)).capital (mine d)).eval =
        .ok ((portfolioAt d.after (d.key 1)).capital, r) := by
  obtain ⟨s1, s2, settled, u, r, after, h⟩ := did pay_turn (fun h => by
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨_, -, rfl⟩ := h
    rfl) wf d ran ok sane
  refine ⟨s1, s2, settled, u, r, after, h, Portfolio.refreshWalk_iff.mp ?_⟩
  have decided := h.decided
  obtain ⟨_, second⟩ := h.second
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at decided
  obtain ⟨_, covers, is⟩ := decided
  rw [← is] at second
  simp only [Portfolio.refreshWalk, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, h.first, _, covers, _, second, rfl⟩

/-- The markets are still markets. -/
theorem refresh_marker (wf : refresh.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∀ a ∈ d.passed Rec.Market.readBytes,
      byteArrayReadU32 a.new.data 0 = Rec.Market.marker := by
  intro a member
  obtain ⟨_, _, _, _, _, _, h, -⟩ := refresh_did wf d ran ok sane
  obtain ⟨p, lt, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨_, v, -, new, -⟩ := h.each p lt (h.lengths.1.symm ▸ lt) (h.lengths.2.1.symm ▸ lt) (h.lengths.2.2.symm ▸ lt)
  have facts := ((facts wf d ran).1.market _ member).1
  obtain ⟨_, -, -, isAt⟩ := mem_passed member
  rw [new, Words.afterWrites_eq]
  rw [isAt] at facts ⊢
  exact Words.set_marker facts.2.1 facts.2.2.1 [.realizedPool v.cash, .insurance v.insurance, .totalPosPnl v.owed,
    .insFronted v.lent] rfl

theorem close_did (wf : closeBroken.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∃ s1 s2 settled u r after,
      Did payOrClose (closeBroken.decide 0) closeBroken.step.accWords Portfolio.closeIfBroke
        Portfolio.closes d s1 s2 settled u r after ∧
      (closeAll (portfolioAt d.c (d.key 1)).capital (mine d)).eval =
        .ok ((portfolioAt d.after (d.key 1)).capital, r) ∧ ∃ left, (payAll s1.a settled).eval = .ok (left, u) := by
  obtain ⟨s1, s2, settled, u, r, after, h⟩ := did payOrClose_turn (fun h => by
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨_, -, rfl⟩ := h
    rfl) wf d ran ok sane
  have decided := h.decided
  obtain ⟨_, before⟩ := h.before
  obtain ⟨_, second⟩ := h.second
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at decided
  obtain ⟨_, broke, is⟩ := decided
  rw [← is] at before second
  refine ⟨s1, s2, settled, u, r, after, h, Portfolio.closeWalk_iff.mp ?_, ?_⟩
  · simp only [Portfolio.closeWalk, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, h.first, _, broke, _, second, rfl⟩
  · have none : excess s1.a s1.b = 0 := Portfolio.eq_zero (by
      have := UInt64.le_iff_toNat_le.mp (Portfolio.require_ok broke)
      rw [Settle.excess_toNat]
      omega)
    obtain ⟨t, paid, -, same⟩ := (Portfolio.walk_iff h.first).mp before
    dsimp only at same
    rw [none, Portfolio.fillLocks_zero, Portfolio.each_pure] at same
    obtain rfl : t = u := Except.ok.inj same
    exact ⟨_, paid⟩

theorem close_marker (wf : closeBroken.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∀ a ∈ d.passed Rec.Market.readBytes,
      byteArrayReadU32 a.new.data 0 = Rec.Market.marker := by
  intro a member
  obtain ⟨_, _, _, _, _, _, h, -⟩ := close_did wf d ran ok sane
  obtain ⟨p, lt, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨_, v, ⟨-, -, _, _, w⟩, new, -⟩ :=
    h.each p lt (h.lengths.1.symm ▸ lt) (h.lengths.2.1.symm ▸ lt) (h.lengths.2.2.symm ▸ lt)
  have facts := ((facts wf d ran).1.market _ member).1
  obtain ⟨_, -, -, isAt⟩ := mem_passed member
  have size : (d.passed Rec.Market.readBytes)[p].old.data.size = Rec.Market.size.toNat := by
    rw [isAt] at facts ⊢
    exact facts.2.1
  have tag : byteArrayReadU32 (d.passed Rec.Market.readBytes)[p].old.data 0 = Rec.Market.marker := by
    rw [isAt] at facts ⊢
    exact facts.2.2.1
  rw [new, Words.afterWrites_eq]
  generalize (d.passed Rec.Market.readBytes)[p] = a at *
  have word : ∃ st, v.word0 = setByte (byteArrayReadU64 a.old.data 0) 4 st := by
    have word := w.status
    split at word
    · exact ⟨_, word⟩
    · exact ⟨_, word.trans (setByte_same _).symm⟩
  obtain ⟨_, word⟩ := word
  exact Words.set_marker size tag _ (words_eq tag word)

end Percolator.Core.Proofs.PortfolioKeeps
