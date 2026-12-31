import Percolator.Core.Proofs.NeverStep
import Percolator.Core.Proofs.PortfolioKeeps
import Percolator.Core.Proofs.OtherDexes
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.WithdrawSane
import Percolator.Core.Proofs.ClearPositionWorks

/-!
# Ops 10, 12 and 13: their step of a history

These need what is always true (`Sane`), so it is a premise here, and each theorem gives it back for the chain
afterwards. It is said for every address, so that an induction over a history can carry it.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Never
open Percolator.Core.Impl
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler

/-! ### `Sane` of a chain after a call -/

/-- Accounts that keep their SOL are not removed when the transaction ends. -/
theorem committed_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    (ok : d.ok) {keys : List Pubkey} (only : d.OnlyChanges keys)
    (rich : ∀ k ∈ keys, (d.after.acctOrEmpty k).lamports ≠ 0) (k : Pubkey) :
    d.committed.acctOrEmpty k = d.after.acctOrEmpty k := by
  have now := d.after_eq ok
  cases get : d.committed.accts k with
  | none =>
    have none_ : d.after.accts k = none := by
      rw [now]
      simp [removeEmptied, get]
    simp [Chain.acctOrEmpty, get, none_]
  | some a =>
    have stays : d.after.accts k = some a := by
      rw [now]
      simp only [removeEmptied, get]
      refine ite_eq_right fun gone => ?_
      by_cases member : k ∈ keys
      · refine rich k member ?_
        have removed : d.after.accts k = none := by
          rw [now]
          simp only [removeEmptied, get, ite_eq_left gone]
        simp [Chain.acctOrEmpty, removed]
      · refine gone.2 ?_
        rw [only k member]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp [Chain.acctOrEmpty, get, stays]

/-! ### Every other DEX -/

open LeanSVM.Verify.Query Percolator.Core.Proofs.OtherDexes Percolator.Core.Proofs.PortfolioAttempt in
/-- A walk over the markets of a portfolio, if what it writes into a market leaves the name of the DEX alone. -/
theorem walk_others {len : UInt64} {chk : Query (Fin 2) len.toNat Unit}
    {dec : PassedWalk.State → Scalar PassedWalk.State}
    {comp : PassedWalk.State → PortfolioWalk.Seen → PortfolioWalk.Place → Scalar PortfolioWalk.Written}
    {words : PortfolioWalk.Written → LeanSVM.Writes} {cap : PassedWalk.State → UInt64}
    {marks : PassedWalk.State → Bool} {entry : Ptr → SolanaM Unit} {op : UInt8}
    (wf : (PortfolioWalk.walk len chk dec comp words cap (markIf marks)).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((PortfolioWalk.walk len chk dec comp words cap (markIf marks)).entry getClockSlot) d.c d.metas
        d.sg d.ix d.pid
      d.committed d.calls) (ok : d.ok) (clear : ∀ v, Words.Clear (words v).words 8 96) :
    OthersStay d.c d.after d.pid (d.key 0) := by
  obtain ⟨facts, -⟩ := facts wf d ran
  obtain ⟨only, -, -⟩ := only_these wf d ran ok
  obtain ⟨_, _, _, -, -, now⟩ := PortfolioTable.table_after wf d ran ok
  obtain ⟨_, _, _, header, -⟩ := now.header
  refine others_of fun k => ?_
  by_cases listed : k ∈ d.key 1 :: (d.passed Rec.Market.readBytes).map (·.key)
  rotate_left
  · exact .inl (d.after_of_onlyChanges ok only listed)
  right
  left
  rcases List.mem_cons.mp listed with rfl | market
  · exact ⟨.inr facts.pfl, .inr ⟨now.size.trans facts.pfl.2.1.symm,
      fun long => absurd (long.symm.trans facts.pfl.2.1) (by decide), fun _ => (congrArg Rec.Portfolio.dex header :)⟩⟩
  · obtain ⟨a, member, rfl⟩ := List.mem_map.mp market
    obtain ⟨v, new, -⟩ := (PortfolioWalk.walk len chk dec comp words cap (markIf marks)).attempt_passed wf d ran ok _
        member
    obtain ⟨_, -, -, is⟩ := mem_passed member
    have old : d.c.acctOrEmpty a.key = a.old := by rw [is]; rfl
    have after : d.after.acctOrEmpty a.key = a.new := by rw [is]; rfl
    refine ⟨.inl (facts.market a member).1, .inr ?_⟩
    rw [old, after, new, Words.afterWrites_eq]
    exact names_put (clear v)

/-! ### Ops 10 and 12 -/

open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.PortfolioSane in
/-- The accounts that a portfolio call may change are records of its DEX, before and after. -/
theorem portfolio_records {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened) :
    ∀ k ∈ r.portfolio.key :: r.markets.map (·.key),
      (MarketOf r.c r.pid r.dex.key k ∨ PortfolioOf r.c r.pid r.dex.key k) ∧
      (MarketOf r.after r.pid r.dex.key k ∨ PortfolioOf r.after r.pid r.dex.key k) := by
  have isP := PortfolioThen.is_portfolio which h
  have market : ∀ k ∈ r.markets.map (·.key), MarketOf r.c r.pid r.dex.key k := by
    intro k member
    obtain ⟨-, -, perm, -⟩ := PortfolioRan.wholePortfolio r which h
    obtain ⟨l, m, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp member)
    exact ((h.2.2.1 _ isP).2.2.2 l m).1
  intro k member
  rcases List.mem_cons.mp member with rfl | listed
  · exact ⟨.inr isP, .inr ((portfolio_iff which h _).mpr isP)⟩
  · exact ⟨.inl (market k listed), .inl ((market_iff which h k).mpr (market k listed))⟩

/-- What Op 10 and 12 write into a market does not touch the name of its DEX. -/
private theorem market_clear (w : PortfolioWalk.Written) :
    Words.Clear (PortfolioWalk.poolWords w .nil).words 8 96 ∧
    Words.Clear (PortfolioWalk.poolWords w (PortfolioWalk.sideWords w)).words 8 96 := by
  constructor
  · exact ClearPosition.clear_of (offs := [360, 368, 376, 384]) rfl (by decide)
  · by_cases long : (w.side == SIDE_LONG) = true
    · refine ClearPosition.clear_of (offs := [360, 368, 376, 384, 0, 456, 392, 352, 320, 336, 328]) ?_ (by decide)
      unfold PortfolioWalk.sideWords
      simp only [ite_eq_left long]
      rfl
    · refine ClearPosition.clear_of (offs := [360, 368, 376, 384, 0, 456, 392, 352, 328, 344, 320]) ?_ (by decide)
      unfold PortfolioWalk.sideWords
      simp only [ite_eq_right long]
      rfl

open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.PortfolioSane Percolator.Core.Proofs.PortfolioAttempt in
/-- A successful portfolio call writes only records of its DEX. -/
theorem portfolio_others {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok) :
    OtherDexes.OthersStay r.c r.after r.pid r.dex.key := by
  rcases which with is | is
  all_goals cases is
  · have wf := PortfolioProgram.refresh.wellFormed
    have ran := PortfolioRan.refresh_ran ok
    unfold Impl.PortfolioWalk.refresh at wf ran
    rw [PortfolioKeeps.no_mark] at wf ran
    exact walk_others (cap := (·.c)) (marks := fun _ => false) wf r ran ok fun v => (market_clear v).1
  · exact walk_others (cap := fun _ => 0) (marks := (·.c != 0)) PortfolioProgram.closeBroken.wellFormed r
      (PortfolioRan.close_ran ok) ok fun v => (market_clear v).2

open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.PortfolioSane in
/-- A successful portfolio call in a sane DEX: a step, and every DEX is sane afterwards. -/
theorem portfolio_step {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (numbered : Numbered r.c r.pid) (sane : ∀ dex, Sane r.c r.pid dex) :
    Step r.pid r.c r.committed ∧ ∀ dex, Sane r.committed r.pid dex := by
  have h : r.Happened := ⟨ok, sane _⟩
  have isP := PortfolioThen.is_portfolio which h
  obtain ⟨only, mine, markets⟩ := PortfolioRan.onlyTheseAccounts r which ok
  have records := portfolio_records r which h
  have funded : ∀ k ∈ r.portfolio.key :: r.markets.map (·.key), (r.c.acctOrEmpty k).lamports ≠ 0 :=
    fun k member => h.2.2.2.2 k (.inr (records k member).1)
  have rich : ∀ k ∈ r.portfolio.key :: r.markets.map (·.key), (r.after.acctOrEmpty k).lamports ≠ 0 := by
    intro k member
    rcases List.mem_cons.mp member with rfl | listed
    · change r.portfolio.new.lamports ≠ 0
      rw [mine.2.1]
      exact funded _ member
    · obtain ⟨a, is, rfl⟩ := List.mem_map.mp listed
      have shown : a.new = r.after.acctOrEmpty a.key := by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp (show a ∈ (r.metas.drop _).map _ from is)
        rfl
      have old : a.old = r.c.acctOrEmpty a.key := by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp (show a ∈ (r.metas.drop _).map _ from is)
        rfl
      rw [← shown, (markets a is).2.1]
      change a.old.lamports ≠ 0
      rw [old]
      exact funded _ member
  have same := committed_after r ok only rich
  exact ⟨step_of_call r ok (portfolio_kept r which h funded)
    (noRemains_of r ok only fun k member => .inl (rich k member)) (numbered.portfolios _ _ isP), fun dex =>
      Withdraw.sane_records (later := Percolator.DexSol.after_committed r ok)
        (OtherDexes.sane_all (Percolator.DexSol.later r ok) (portfolio_others r which ok)
          (fun _ => sane_after which h) dex (sane dex)) fun k _ => same k⟩

/-- Op 10, over a history. -/
theorem refresh_step (d : Attempt Percolator.Core.program IxOp.refreshLeg 0) (ok : d.ok)
    (numbered : Numbered d.c d.pid) (sane : ∀ dex, Sane d.c d.pid dex) :
    Step d.pid d.c d.committed ∧ ∀ dex, Sane d.committed d.pid dex :=
  portfolio_step { d with enough := PortfolioRan.refresh_count ok } (.inl rfl) ok numbered sane

/-- Op 12, over a history. -/
theorem closeBroken_step (d : Attempt Percolator.Core.program IxOp.liquidate 0) (ok : d.ok)
    (numbered : Numbered d.c d.pid) (sane : ∀ dex, Sane d.c d.pid dex) :
    Step d.pid d.c d.committed ∧ ∀ dex, Sane d.committed d.pid dex :=
  let r : PortfolioText.Call IxOp.liquidate := { d with enough := PortfolioRan.close_count ok }
  portfolio_step r (.inr rfl) ok numbered sane

/-! ### Op 13 -/

/-- A successful call writes only records of the DEX of its portfolio. This needs that DEX to be sane: the program
    compares the market with the one that the position names, and does not look which DEX the market is of. -/
theorem clear_others (r : Audit.ClearPosition.Call) (happened : r.Happened) :
    OtherDexes.OthersStay r.c r.after r.pid r.dex := by
  have isPfl := Proofs.ClearPosition.is_portfolio r happened.1
  obtain ⟨⟨l, only, -⟩, market, portfolio, -, -, rest, -⟩ := Proofs.ClearPosition.closesOnePosition r happened
  refine OtherDexes.others_of fun k => ?_
  by_cases mine : k ∈ [r.mkt.key, r.pfl.key]
  rotate_left
  · exact .inl (r.after_of_onlyChanges happened.1 rest mine)
  right
  left
  rcases List.mem_cons.mp mine with rfl | mine
  · exact ⟨.inl only.2.1, .inr ⟨market.2.1.trans only.2.1.2.1.symm, fun _ => market.2.2.2.trans only.2.1.2.2.2.symm,
      fun long => absurd (long.symm.trans only.2.1.2.1) (by decide)⟩⟩
  obtain rfl := List.mem_singleton.mp mine
  exact ⟨.inr isPfl, .inr ⟨portfolio.2.1.trans isPfl.2.1.symm,
    fun long => absurd (long.symm.trans isPfl.2.1) (by decide), fun _ => portfolio.2.2.2.trans isPfl.2.2.2.symm⟩⟩

/-- Op 13, over a history. -/
theorem clear_step (d : Attempt Percolator.Core.program IxOp.clearDeadLeg 0) (ok : d.ok)
    (numbered : Numbered d.c d.pid) (sane : ∀ dex, Sane d.c d.pid dex) :
    Step d.pid d.c d.committed ∧ ∀ dex, Sane d.committed d.pid dex := by
  let r : Audit.ClearPosition.Call :=
    { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
  have happened : r.Happened := ⟨ok, sane _⟩
  have isPfl := Proofs.ClearPosition.is_portfolio r ok
  have same : ∀ k, d.committed.acctOrEmpty k = r.after.acctOrEmpty k := Proofs.ClearPosition.committed_same r ok
  obtain ⟨⟨l, only, -⟩, market, portfolio, dataMkt, dataPfl, rest, after⟩ :=
    Proofs.ClearPosition.closesOnePosition r happened
  have records : ∀ k ∈ [r.mkt.key, r.pfl.key], (MarketOf r.c r.pid r.dex k ∨ PortfolioOf r.c r.pid r.dex k) ∧
      (MarketOf r.after r.pid r.dex k ∨ PortfolioOf r.after r.pid r.dex k) := by
    intro k mine
    rcases List.mem_cons.mp mine with rfl | mine
    · exact ⟨.inl only.2.1, .inl market⟩
    obtain rfl := List.mem_singleton.mp mine
    exact ⟨.inr isPfl, .inr portfolio⟩
  have rich : ∀ k ∈ [r.mkt.key, r.pfl.key], (r.after.acctOrEmpty k).lamports ≠ 0 := fun k mine =>
    after.2.2.2 k (.inr (records k mine).2)
  exact ⟨step_of_call r ok (clear_kept r happened) (noRemains_of r ok rest fun k mine => .inl (rich k mine))
    (numbered.portfolios _ _ isPfl), fun dex =>
      Withdraw.sane_records (later := Percolator.DexSol.after_committed r happened.1)
        (OtherDexes.sane_all (Percolator.DexSol.later r happened.1) (clear_others r happened) (fun _ => after) dex
          (sane dex)) fun k _ => same k⟩

/-! ### The three, as the induction over histories takes them -/

theorem saneOpStep_refresh : SaneOpStep IxOp.refreshLeg :=
  saneOpStep_of_handler Percolator.Core.itself
    fun _ d ok _ _ numbered sane => refresh_step d ok numbered sane

theorem saneOpStep_liquidate : SaneOpStep IxOp.liquidate :=
  saneOpStep_of_handler Percolator.Core.itself
    fun _ d ok _ _ numbered sane => closeBroken_step d ok numbered sane

theorem saneOpStep_clearDeadLeg : SaneOpStep IxOp.clearDeadLeg :=
  saneOpStep_of_handler Percolator.Core.itself
    fun _ d ok _ _ numbered sane => clear_step d ok numbered sane

end Percolator.Core.Proofs.Never
