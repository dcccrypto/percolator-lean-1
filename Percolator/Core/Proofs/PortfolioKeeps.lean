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

variable {entry : Ptr → SolanaM Unit} {op : UInt8}

/-! ### The whole call with its positions -/

/-- The refresh leaves no mark. -/
theorem no_mark : (fun (_ : State) (next : LeanSVM.Writes) => next) = markIf (fun _ => false) :=
  funext fun _ => funext fun _ => rfl

theorem refresh_did (wf : refresh.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∃ s1 state settled u r after,
      Did pay (refresh.decide 0) refresh.step.accWords (·.c) (fun _ => false) PortfolioWritten.lastPay
        PortfolioBooked.noTally d s1 state settled u r after ∧ r = u ∧
      (refreshAll (portfolioAt d.c (d.key 1)).capital (mine d)).eval =
        .ok ((portfolioAt d.after (d.key 1)).capital, r) := by
  unfold Impl.PortfolioWalk.refresh at wf ran
  rw [no_mark] at wf ran
  obtain ⟨s1, state, settled, u, r, after, h⟩ := did (cap := (·.c)) (marks := fun _ => false) pay_turn (fun h => by
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨_, -, rfl⟩ := h
    rfl) wf d ran ok sane
  have unchanged : r = u := by
    refine List.ext_getElem (h.lengths.2.1.trans h.lengths.1.symm) fun p hr hu => ?_
    have lt : p < (d.passed Rec.Market.readBytes).length := h.lengths.1 ▸ hu
    obtain ⟨_, ⟨-, ⟨_, _, done, -⟩, -⟩, -⟩ := h.each p lt hu hr (h.lengths.2.2.symm ▸ lt)
    exact (Prod.mk.inj (Except.ok.inj done)).1.symm
  refine ⟨s1, state, settled, u, r, after, h, unchanged, Portfolio.refreshWalk_iff.mp ?_⟩
  have decided := h.decided
  obtain ⟨_, before⟩ := h.before
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at decided
  obtain ⟨_, covers, is⟩ := decided
  rw [← is] at before
  simp only [Portfolio.refreshWalk, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, h.first, _, covers, _, unchanged ▸ before, rfl⟩

/-- The markets are still markets. -/
theorem refresh_marker (wf : refresh.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∀ a ∈ d.passed Rec.Market.readBytes,
      byteArrayReadU32 a.new.data 0 = Rec.Market.marker := by
  intro a member
  obtain ⟨_, _, _, _, _, _, h, -⟩ := refresh_did wf d ran ok sane
  obtain ⟨p, lt, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨v, -, -, new, -⟩ := h.each p lt (h.lengths.1.symm ▸ lt) (h.lengths.2.1.symm ▸ lt) (h.lengths.2.2.symm ▸ lt)
  have facts := ((facts (cap := (·.c)) (mk := fun _ next => next) wf d ran).1.market _ member).1
  obtain ⟨_, -, -, isAt⟩ := mem_passed member
  rw [new, Words.afterWrites_eq]
  rw [isAt] at facts ⊢
  exact Words.set_marker facts.2.1 facts.2.2.1 [.realizedPool v.cash, .crossMarginBuffer v.crossMarginBuffer,
      .totalPosPnl v.owed,
    .crossMarginLent v.lent] rfl

theorem close_did (wf : closeBroken.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∃ s1 state settled u r after,
      Did payOrClose (closeBroken.decide 0) closeBroken.step.accWords (fun _ => 0) (·.c != 0)
        PortfolioWritten.lastClose PortfolioBooked.closeTally d s1 state settled u r after ∧ (state 0).c = 0 ∧
      (∃ left, (payAll s1.a settled).eval = .ok (left, u)) ∧ (portfolioAt d.after (d.key 1)).capital = 0 := by
  obtain ⟨s1, state, settled, u, r, after, h⟩ := did (cap := fun _ => 0) (marks := (·.c != 0)) payOrClose_turn
      (fun h => by
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨_, -, rfl⟩ := h
    rfl) wf d ran ok sane
  have decided := h.decided
  obtain ⟨_, before⟩ := h.before
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at decided
  obtain ⟨_, -, is⟩ := decided
  rw [← is] at before
  refine ⟨s1, state, settled, u, r, after, h, by rw [← is], ?_⟩
  obtain ⟨t, paid, capital, same⟩ := (Portfolio.walk_iff h.first).mp before
  rw [Portfolio.fillLocks_zero] at capital same
  rw [Portfolio.each_pure] at same
  obtain rfl : t = u := Except.ok.inj same
  exact ⟨⟨_, paid⟩, capital.symm⟩

theorem close_marker (wf : closeBroken.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∀ a ∈ d.passed Rec.Market.readBytes,
      byteArrayReadU32 a.new.data 0 = Rec.Market.marker := by
  intro a member
  obtain ⟨_, _, _, _, _, _, h, -⟩ := close_did wf d ran ok sane
  obtain ⟨p, lt, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨v, ⟨-, ⟨_, _, -, w⟩, -⟩, -, new, -⟩ :=
    h.each p lt (h.lengths.1.symm ▸ lt) (h.lengths.2.1.symm ▸ lt) (h.lengths.2.2.symm ▸ lt)
  have facts := ((facts (cap := fun _ => 0) (mk := markIf (·.c != 0)) wf d ran).1.market _ member).1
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
