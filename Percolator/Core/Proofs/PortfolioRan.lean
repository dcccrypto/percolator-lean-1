import Percolator.Core.Audit.Portfolio
import Percolator.Core.Proofs.PortfolioAttempt
import Percolator.Core.Proofs.Program

/-! # Refresh and Op 12: which calls succeed, and with which accounts -/
namespace Percolator.Core.Proofs.PortfolioRan
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText
open Percolator.Core.Proofs.PortfolioAttempt

/-! ### The sentences -/
open Percolator.Core.Impl.PortfolioProgram

theorem refresh_routed : Attempt.Routes Percolator.Core.program IxOp.refreshLeg refresh.entry :=
  Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem close_routed : Attempt.Routes Percolator.Core.program IxOp.liquidate closeBroken.entry :=
  Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem refresh_ran {n : Nat} {d : Attempt Percolator.Core.program IxOp.refreshLeg n} (h : d.ok) :
    RanCalling (Percolator.Core.Impl.PortfolioWalk.refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls :=
  refresh.entry_eq ▸ d.ran_routed refresh_routed h

theorem close_ran {n : Nat} {d : Attempt Percolator.Core.program IxOp.liquidate n} (h : d.ok) :
    RanCalling (Percolator.Core.Impl.PortfolioWalk.closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid
      d.committed d.calls :=
  closeBroken.entry_eq ▸ d.ran_routed close_routed h

/-- A call that succeeded has the dex and the portfolio. -/
theorem refresh_count {n : Nat} {d : Attempt Percolator.Core.program IxOp.refreshLeg n} (h : d.ok) :
    Accounts.count ≤ d.metas.length := by
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := refresh_ran h
  exact (Impl.PortfolioWalk.refresh.ran refresh.wellFormed d.fits ⟨st, post, same, stack, now, run, done⟩).1

theorem close_count {n : Nat} {d : Attempt Percolator.Core.program IxOp.liquidate n} (h : d.ok) :
    Accounts.count ≤ d.metas.length := by
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := close_ran h
  exact (Impl.PortfolioWalk.closeBroken.ran closeBroken.wellFormed d.fits ⟨st, post, same, stack, now, run, done⟩).1

theorem refresh_start {d : Call IxOp.refreshLeg} : Percolator.Core.program ACC_MEM_LO d.start =
    Percolator.Core.Impl.PortfolioWalk.refresh.entry getClockSlot ACC_MEM_LO d.start :=
  (d.at_start refresh_routed).trans (by rw [refresh.entry_eq])

theorem close_start {d : Call IxOp.liquidate} : Percolator.Core.program ACC_MEM_LO d.start =
    Percolator.Core.Impl.PortfolioWalk.closeBroken.entry getClockSlot ACC_MEM_LO d.start :=
  (d.at_start close_routed).trans (by rw [closeBroken.entry_eq])

theorem ix_small {op : UInt8} (r : Call op) : r.ix.size < 2 ^ 64 := by
  have := r.fits.2.2
  omega

theorem bytes_eq {a b : ByteArray} (size : a.size = b.size)
    (each : ∀ i < b.size, byteArrayRead a i = byteArrayRead b i) :
    a = b := by
  refine ByteArray.ext (Array.ext size fun i h h' => ?_)
  have := each i h'
  unfold byteArrayRead at this
  rw [dite_eq_left (show i < a.size from h), dite_eq_left (show i < b.size from h')] at this
  exact this

/-- A successful call of byte 12 to this handler is `[12]`. -/
theorem close_data {r : Call IxOp.liquidate} (ok : r.ok) : r.ix = ⟨#[IxOp.liquidate]⟩ := by
  obtain ⟨-, data⟩ := facts (cap := fun _ => 0) (mk := Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0))
      closeBroken.wellFormed r (close_ran ok)
  have size : UInt64.ofNat r.ix.size = 1 := by
    by_cases one : UInt64.ofNat r.ix.size = 1
    · exact one
    · simp [Query.check, Query.ixLen, query_bind] at data
      exact data
  refine bytes_eq (size_eq (ix_small r) size) fun i h => ?_
  have zero : i = 0 := Nat.lt_one_iff.mp h
  exact zero ▸ r.opcode.2

theorem onlyTheseCalls : OnlyTheseCalls := by
  intro op r ok
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h
    obtain ⟨-, data⟩ := facts (cap := (·.c)) (mk := fun _ next => next) refresh.wellFormed r (refresh_ran ok)
    have size : UInt64.ofNat r.ix.size = 1 := by
      by_cases one : UInt64.ofNat r.ix.size = 1
      · exact one
      · simp [Query.check, Query.ixLen, query_bind] at data
        exact data
    refine bytes_eq (size_eq (ix_small r) size) fun i h => ?_
    have zero : i = 0 := Nat.lt_one_iff.mp h
    exact zero ▸ r.opcode.2
  · cases h
    exact close_data ok

theorem wholePortfolio : WholePortfolio := by
  intro op r which happened
  obtain ⟨ok, sane⟩ := happened
  rcases which with h | h
  · cases h
    obtain ⟨f, -⟩ := facts (cap := (·.c)) (mk := fun _ next => next) refresh.wellFormed r (refresh_ran ok)
    exact ⟨f.dex, f.pfl, markets_perm (cap := (·.c)) (mk := fun _ next => next) refresh.wellFormed r (refresh_ran ok)
        sane, f.rising,
      fun a m => ⟨(f.market a m).1.1, (f.market a m).1.2.2.2⟩⟩
  · cases h
    obtain ⟨f, -⟩ := facts (cap := fun _ => 0) (mk := Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0))
        closeBroken.wellFormed r (close_ran ok)
    exact ⟨f.dex, f.pfl, markets_perm (cap := fun _ => 0) (mk := Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c !=
        0)) closeBroken.wellFormed r (close_ran ok) sane, f.rising,
      fun a m => ⟨(f.market a m).1.1, (f.market a m).1.2.2.2⟩⟩

theorem onlyTheseAccounts : OnlyTheseAccounts := by
  intro op r which ok
  rcases which with h | h
  · cases h
    exact only_these (cap := (·.c)) (mk := fun _ next => next) refresh.wellFormed r (refresh_ran ok) ok
  · cases h
    exact only_these (cap := fun _ => 0) (mk := Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0))
        closeBroken.wellFormed r (close_ran ok) ok

theorem onlyTheStateDecides : OnlyTheStateDecides := by
  intro op r s which hr hs _ pfl _ chain
  rcases which with h | h
  · cases h
    exact state_decides (cap := (·.c)) (mk := fun _ next => next) refresh.wellFormed r s (refresh_ran hr.1) (refresh_ran
        hs.1) hr.2 hs.2 chain pfl hr.1 hs.1
  · cases h
    exact state_decides (cap := fun _ => 0) (mk := Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0))
        closeBroken.wellFormed r s (close_ran hr.1) (close_ran hs.1) hr.2 hs.2 chain pfl hr.1 hs.1

end Percolator.Core.Proofs.PortfolioRan
