import Percolator.Core.Audit.NoRug
import Percolator.Core.Proofs.HistoryRun
import Percolator.Core.Proofs.LockStep

/-!
# `NoRug` over whole histories (percolator-lean#478)

Both history sentences, from what one successful call of the program does. A passage of time and an instruction of
another program leave the records as they are.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NoRug

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.NoRugText Percolator.Core.Proofs.Never

/-! ### Time and other programs -/

/-- A record of the program, alive, stays as it is. -/
def Kept (pid : Pubkey) (a b : Chain) : Prop := ∀ k, (a.acctOrEmpty k).owner = pid → (a.acctOrEmpty k).lamports ≠ 0 →
  (b.acctOrEmpty k).owner = pid ∧ (b.acctOrEmpty k).data = (a.acctOrEmpty k).data ∧ (b.acctOrEmpty k).lamports ≠ 0

theorem between_kept {dep : Deployment} (ours : dep.progId ≠ Pubkey.zero) {a b : Chain} {es : List TxEntry}
    (time : HistoryPath (EntryStep dep) a es b) : es = [] → Kept dep.progId a b := by
  induction time with
  | nil => exact fun _ k owned alive => ⟨owned, rfl, alive⟩
  | entry _ _ _ => exact fun none => nomatch none
  | reap _ ih =>
    intro none k owned alive
    obtain ⟨o, d, l⟩ := (quiet_reap ours).stays k owned alive
    obtain ⟨o', d', l'⟩ := ih none k o l
    exact ⟨o', d'.trans d, l'⟩
  | time _ accts _ ih =>
    intro none k owned alive
    obtain ⟨o, d, l⟩ := (quiet_time (pid := dep.progId) accts).stays k owned alive
    obtain ⟨o', d', l'⟩ := ih none k o l
    exact ⟨o', d'.trans d, l'⟩

theorem reached_next {dep : Deployment} {a b : Chain} {es : List TxEntry}
    (reached : Reached Percolator.Core.program dep a) (path : HistoryPath (EntryStep dep) a es b) :
    Reached Percolator.Core.program dep b := by
  obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
  exact ⟨entry, ne, c₀, _, fresh, path_append before path⟩

theorem positions_kept {a b : Chain} {p : Pubkey} (data : (b.acctOrEmpty p).data = (a.acctOrEmpty p).data) :
    positions b p = positions a p := by
  unfold positions
  rw [data]

/-! ### The lock -/

/-- What one successful call does to the positions of `p`: a position that stays on its side is left as it was, or it
is settled, at the index its market had. -/
def Settles (a b : Chain) (p : Pubkey) : Prop := ∀ l ∈ sided a p, ∀ l' ∈ sided b p,
  l'.market = l.market → l'.side = l.side → l' = l ∨ l'.entryK = index (marketAt a l.market) l.side

/-- Every successful call settles what it touches. -/
def SettlesEach : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  Headline.Call dep dex c metas sg c' → PortfolioOf c dep.progId dex p → Settles c c' p

/-- A portfolio holds one position of a market, if it holds any. -/
theorem legs_one {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = k) : TradeText.legsIn c p k = [l] := by
  have nodup : (positions c p).Nodup := List.Pairwise.of_map (·.marketId) (fun _ _ ne e => ne (e ▸ rfl))
    (sane.2.1 p is).2.2.1
  have all : ∀ x ∈ TradeText.legsIn c p k, x = l := fun x member => by
    obtain ⟨m, at_⟩ := List.mem_filter.mp member
    exact Proofs.Lock.one_per_market sane is inside m ((of_decide_eq_true at_).trans here.symm)
  have mine : l ∈ TradeText.legsIn c p k := List.mem_filter.mpr ⟨inside, decide_eq_true here⟩
  have once : (TradeText.legsIn c p k).Nodup := nodup.filter _
  generalize TradeText.legsIn c p k = ls at all mine once
  match ls, all, mine, once with
  | [x], all, _, _ => rw [all x List.mem_cons_self]
  | x :: y :: _, all, _, once =>
    have same : x = y := (all x List.mem_cons_self).trans (all y (List.mem_cons_of_mem _ List.mem_cons_self)).symm
    exact absurd (same ▸ List.mem_cons_self) (List.nodup_cons.mp once).1

/-- A position that was not settled since its index has no result. -/
theorem result_settled {c : Chain} {l : Rec.Leg} (same : l.entryK = index (marketAt c l.market) l.side) :
    0 ≤ booked c l := by
  have zero : result c l = 0 := by
    unfold result PortfolioText.resultOf
    rw [← same, Int.sub_self, Int.mul_zero, Int.zero_ediv]
    split
    · rfl
    · have small : (0 : Int) ≤ ((Positions.most - max (marketAt c l.market).totalPosPnl.toNat l.posPnl.toNat :
          Nat) : Int) := Int.natCast_nonneg _
      dsimp only
      rw [Int.min_eq_left small, Int.max_eq_right (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))]
  unfold booked
  omega

/-- One call: the lock of the position falls at most to `floor`, or by its booked loss. -/
theorem lock_call (h4c : LockStaysWithUnits) (each : SettlesEach) {dep : Deployment} {dex k p : Pubkey} {a b : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {floor : Nat} (call : Headline.Call dep dex a metas sg b)
    (saneB : Sane b dep.progId dex) (is : PortfolioOf a dep.progId dex p)
    (has : ∃ l ∈ sided a p, l.market = k ∧ floor ≤ l.cachedMm.toNat)
    (keep : NotSmaller dep.progId dex k p floor a b) :
    min (lockIn a k p) floor ≤ lockIn b k p + lockLoss a b k p ∧
      ∃ l ∈ sided b p, l.market = k ∧ floor ≤ l.cachedMm.toNat := by
  have sane := call.2.1
  obtain ⟨l, member, here, -⟩ := has
  obtain ⟨-, -, isB, forward⟩ := keep
  obtain ⟨l', member', here', side, units, margin⟩ := forward l member here
  refine ⟨?_, l', member', here', margin⟩
  have inA : l ∈ positions a p := (List.mem_filter.mp member).1
  have inB : l' ∈ positions b p := (List.mem_filter.mp member').1
  have market : l'.market = l.market := here'.trans here.symm
  unfold lockIn lockLoss
  rw [legs_one sane is inA here, legs_one saneB isB inB here']
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have sided_ : l.side ≠ SIDE_FLAT := of_decide_eq_true (List.mem_filter.mp member).2
  have some : 0 < l.rawBasis.toNat := by
    have flat := (((sane.2.1 p is).2.2.2 l inA).2.2.2.2.1)
    refine Nat.pos_of_ne_zero fun zero => sided_ (flat.mpr ?_)
    exact UInt64.toNat_inj.mp zero
  have more : l.rawBasis.toNat ≤ l'.rawBasis.toNat := UInt64.le_iff_toNat_le.mp units
  rcases each dep dex p a b metas sg call is l member l' member' market side with same | settled
  · subst same
    omega
  have bound := h4c dep dex p a b metas sg call is l member l' member' market side
  have grown (x : Nat) : x ≤ x * l'.rawBasis.toNat / l.rawBasis.toNat := by
    refine (Nat.le_div_iff_mul_le some).mpr (Nat.mul_le_mul_left _ more)
  have booked_ : (-(bookedBy a b p l)).toNat = (-(booked a l)).toNat := by
    unfold bookedBy
    split
    · rename_i found
      obtain ⟨x, inX, mx, kx⟩ := found
      have only : x = l' := Proofs.Lock.one_per_market saneB isB inB inX (mx.trans market.symm)
      have : 0 ≤ booked a l := result_settled (kx.symm.trans (only ▸ settled))
      omega
    · rfl
  rw [booked_]
  have := grown (l.lockedMm.toNat - (-(booked a l)).toNat)
  omega

/-- **No rug, 1.** -/
theorem lockStays (ops : OpsStep) (h4c : LockStaysWithUnits) (each : SettlesEach) : LockStays := by
  intro dep dex k p floor c c' gone reached market is has history
  induction history with
  | done c => omega
  | @entry a b c' e n step kept rest ih =>
    have later := reached_next reached (.entry step (.nil _))
    have keeps := kept
    obtain ⟨marketB, -, isB, -⟩ := keeps
    have ours : dep.progId ≠ Pubkey.zero := reached.2.1
    have one : min (lockIn a k p) floor ≤ lockIn b k p + lockLoss a b k p ∧
        ∃ l ∈ sided b p, l.market = k ∧ floor ≤ l.cachedMm.toNat := by
      cases e with
      | ours metas sg data calls =>
        exact lock_call h4c each ⟨reached.1, (reached_sane ops reached).2 dex, data, calls, step⟩
          ((reached_sane ops later).2 dex) is has kept
      | other _ =>
        have live := (reached_sane ops reached).2 dex
        have record := (quiet_other ours step).stays p is.1 (live.2.2.2 p (.inr (.inr is)))
        have same := positions_kept record.2.1
        refine ⟨?_, by unfold sided at has ⊢; rwa [same]⟩
        have locks : lockIn b k p = lockIn a k p := by
          unfold lockIn TradeText.legsIn
          rw [same]
        omega
    have rest_ := ih later marketB isB one.2
    omega
  | @between a b c' n time rest ih =>
    have later := reached_next reached time
    have live := (reached_sane ops reached).2 dex
    have kept := between_kept reached.2.1 time rfl
    have m := kept k market.1 (live.2.2.2 k (.inr (.inl market)))
    have q := kept p is.1 (live.2.2.2 p (.inr (.inr is)))
    have same := positions_kept q.2.1
    have marketB : MarketOf b dep.progId dex k := by
      unfold MarketOf marketAt
      rw [m.2.1]
      exact ⟨m.1, market.2⟩
    have isB : PortfolioOf b dep.progId dex p := by
      unfold PortfolioOf portfolioAt
      rw [q.2.1]
      exact ⟨q.1, is.2⟩
    have locks : lockIn b k p = lockIn a k p := by
      unfold lockIn TradeText.legsIn
      rw [same]
    rw [← locks]
    exact ih later marketB isB (by unfold sided at has ⊢; rwa [same])

/-! ### The money behind unpaid gains -/

/-- What one successful call must show. -/
def GainsCall : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (ps : List Pubkey) (c c' : Chain) metas sg,
  Headline.Call dep dex c metas sg c' → (∀ x, Sane c dep.progId x) → MarketOf c dep.progId dex k →
  (marketAt c k).status ≠ STATUS_RESOLVED → ps.Nodup → (∀ p ∈ ps, PortfolioOf c dep.progId dex p) →
  StillLive dep.progId dex k ps c c' →
  Sane c' dep.progId dex →
  backed c k ps ≤ backed c' k ps + (ps.map fun p => paid c c' k p + lost c c' k p).sum

/-- **No rug, 3.** -/
theorem gainsStayBacked (ops : OpsStep) (each : GainsCall) : GainsStayBacked := by
  intro dep dex k ps c c' gone reached market open_ once are history
  have same_backed {a b : Chain} (m : marketAt b k = marketAt a k)
      (q : ∀ p ∈ ps, positions b p = positions a p) : backed b k ps = backed a k ps := by
    have sums : (ps.map (unpaidIn b k)).sum = (ps.map (unpaidIn a k)).sum := by
      refine congrArg List.sum (List.map_congr_left fun p inside => ?_)
      unfold unpaidIn TradeText.legsIn
      rw [q p inside]
    unfold backed
    rw [m, sums]
  have quiet {a b : Chain} (live : Sane a dep.progId dex) (m : MarketOf a dep.progId dex k)
      (q : ∀ p ∈ ps, PortfolioOf a dep.progId dex p) (kept : Kept dep.progId a b) :
      MarketOf b dep.progId dex k ∧ marketAt b k = marketAt a k ∧ (∀ p ∈ ps, PortfolioOf b dep.progId dex p) ∧
      ∀ p ∈ ps, positions b p = positions a p := by
    have mk := kept k m.1 (live.2.2.2 k (.inr (.inl m)))
    have data : marketAt b k = marketAt a k := by
      unfold marketAt
      rw [mk.2.1]
    have pf := fun p inside => kept p (q p inside).1 (live.2.2.2 p (.inr (.inr (q p inside))))
    refine ⟨?_, data, fun p inside => ?_, fun p inside => positions_kept (pf p inside).2.1⟩
    · unfold MarketOf marketAt
      rw [mk.2.1]
      exact ⟨mk.1, m.2⟩
    · unfold PortfolioOf portfolioAt
      rw [(pf p inside).2.1]
      exact ⟨(pf p inside).1, (q p inside).2⟩
  induction history with
  | done c => omega
  | @entry a b c' e n step kept rest ih =>
    have later := reached_next reached (.entry step (.nil _))
    have keeps := kept
    obtain ⟨marketB, -, ⟨openB, -⟩, areB⟩ := keeps
    have ours : dep.progId ≠ Pubkey.zero := reached.2.1
    have one : backed a k ps ≤ backed b k ps + (ps.map fun p => paid a b k p + lost a b k p).sum := by
      cases e with
      | ours metas sg data calls =>
        exact each dep dex k ps a b metas sg ⟨reached.1, (reached_sane ops reached).2 dex, data, calls, step⟩
          (reached_sane ops reached).2 market open_ once are kept ((reached_sane ops later).2 dex)
      | other _ =>
        have q := quiet ((reached_sane ops reached).2 dex) market are (quiet_other ours step).stays
        rw [same_backed q.2.1 q.2.2.2]
        exact Nat.le_add_right _ _
    have rest_ := ih later marketB openB areB
    omega
  | @between a b c' n time rest ih =>
    have later := reached_next reached time
    have q := quiet ((reached_sane ops reached).2 dex) market are (between_kept reached.2.1 time rfl)
    rw [← same_backed q.2.1 q.2.2.2]
    exact ih later q.1 (q.2.1 ▸ open_) q.2.2.1

end Percolator.Core.Proofs.NoRug
