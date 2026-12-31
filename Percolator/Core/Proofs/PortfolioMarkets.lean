import Percolator.Core.Proofs.ClearPositionRecords
import Percolator.Core.Proofs.MarketWrites
import Percolator.Core.Proofs.PortfolioBooked

/-! # What the markets hold after a refresh -/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioMarkets
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslSubWordAndSize LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Audit Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.Words Percolator.Core.Proofs.PortfolioAttempt Percolator.Core.Proofs.PortfolioBooked
open Percolator.Core.Proofs.ClearPosition (clear_of apart_of)
open Percolator.Core.Impl.PortfolioWalk (Written poolWords refresh)

/-- The market `m` with the money `p`. -/
def withPool (m : Rec.Market) (p : Pool) : Rec.Market :=
  { m with realizedPool := p.cash, crossMarginBuffer := p.crossMarginBuffer,
           totalPosPnl := p.owed, crossMarginLent := p.lent }

/-- The four words of the refresh change only the market's money. -/
theorem market_pool {d : ByteArray} (size : d.size = Rec.Market.size.toNat) (w : Written) :
    Rec.Market.readBytes (put d (poolWords w .nil).words) =
      withPool (Rec.Market.readBytes d) ⟨w.cash, w.crossMarginBuffer, w.owed, w.lent⟩ :=
  set_market size [.realizedPool w.cash, .crossMarginBuffer w.crossMarginBuffer, .totalPosPnl w.owed,
      .crossMarginLent w.lent] rfl

/-- If the market reads the same afterwards, not a single byte has changed. -/
theorem market_still {d : ByteArray} (size : d.size = Rec.Market.size.toNat) {w : Written}
    (same : Rec.Market.readBytes (put d (poolWords w .nil).words) = Rec.Market.readBytes d) :
    put d (poolWords w .nil).words = d := by
  rw [market_pool size] at same
  refine put_still fun x m => ?_
  change x ∈ [(Rec.Market.realizedPoolOff, w.cash), (Rec.Market.crossMarginBufferOff, w.crossMarginBuffer),
      (Rec.Market.totalPosPnlOff,
    w.owed),
    (Rec.Market.crossMarginLentOff, w.lent)] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact congrArg Rec.Market.realizedPool same
  · exact congrArg Rec.Market.crossMarginBuffer same
  · exact congrArg Rec.Market.totalPosPnl same
  · exact congrArg Rec.Market.crossMarginLent same

variable {entry : Ptr → SolanaM Unit} {op : UInt8}

/-- **What a successful refresh computes and what the markets then hold.** The call reads one position for each passed
    market (`mine`). `refreshAll` succeeds for them, and each market holds the money that it gives. Nothing else of a
    market changes. -/
theorem refresh_markets (wf : refresh.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok) :
    ∃ free r, (refreshAll (portfolioAt d.c (d.key 1)).capital (mine d)).eval = .ok (free, r) ∧
      r.length = (d.passed Rec.Market.readBytes).length ∧
      ∀ (p : Nat) (lt : p < (d.passed Rec.Market.readBytes).length) (lt' : p < r.length),
        let k := (d.passed Rec.Market.readBytes)[p].key
        marketAt d.after k = withPool (marketAt d.c k) r[p].pool := by
  obtain ⟨s1, state, settled, free, spare, u, r, first, -, decided, before, -, -, lu, length, each⟩ :=
    booked (cap := (·.c)) (mk := fun _ next => next) pay_turn (fun h => by
      simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
      obtain ⟨_, -, rfl⟩ := h
      rfl) wf d ran ok
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at decided
  obtain ⟨_, covers, is⟩ := decided
  rw [← is] at before
  -- a refresh does nothing with a position after it paid its debt
  have unchanged : r = u := by
    refine List.ext_getElem (length.trans lu.symm) fun p hr hu => ?_
    obtain ⟨_, ⟨-, ⟨_, _, done, -⟩, -⟩, -⟩ := each p (by omega) hu hr
    exact (Prod.mk.inj (Except.ok.inj done)).1.symm
  refine ⟨spare, r, Portfolio.refreshWalk_iff.mp ?_, length, fun p lt lt' => ?_⟩
  · simp only [Portfolio.refreshWalk, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, first, _, covers, _, unchanged ▸ before, rfl⟩
  · obtain ⟨v, ⟨-, ⟨_, _, -, written⟩, -⟩, -, new⟩ := each p lt (by omega) lt'
    obtain ⟨facts, -⟩ := facts (cap := (·.c)) (mk := fun _ next => next) wf d ran
    have member := List.getElem_mem lt
    have size := (facts.market _ member).1.2.1
    obtain ⟨m, -, -, isAt⟩ := mem_passed member
    have data := congrArg (fun a : ChainAcct => Rec.Market.readBytes a.data) new
    dsimp only at data ⊢
    rw [afterWrites_eq, market_pool (by rw [isAt]; rw [isAt] at size; exact size), ← written.pool] at data
    rw [isAt] at data ⊢
    exact data

end Percolator.Core.Proofs.PortfolioMarkets
