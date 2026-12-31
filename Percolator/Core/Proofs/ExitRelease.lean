import Percolator.Core.Proofs.ExitForms
import Percolator.Core.Proofs.CoveredStays
import Percolator.Core.Proofs.Holder
import Percolator.Core.Proofs.Exit
import Percolator.Core.Proofs.PortfolioSteps
import Percolator.Core.Proofs.PortfolioThen
import Percolator.Core.Proofs.PortfolioTotals
import Percolator.Core.Proofs.PortfolioAgain
import Percolator.Core.Proofs.PortfolioWorkable
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.ClearPositionWorks
import Percolator.Core.Proofs.ClearPositionSane
import Percolator.Core.Proofs.ExactHistory
import Percolator.Core.Proofs.ExactPortfolio
import Percolator.Core.Proofs.ExactEach
import Percolator.Core.Proofs.HistoryMoneyAll

/-! # The way out, the holders: each is settled and its position in the market closed -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Exit Percolator.Core.Audit.PortfolioText ConstructiveChainAuto

/-- Every market of the portfolio can be settled and closed: it winds down, is resolved, or has a young price. -/
def Settles (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p,
  (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
  ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))

/-- What a portfolio holds after a call for it, in one market: nothing that is open, and no locked money. -/
def Freed (c : Chain) (mkt p : Pubkey) : Prop :=
  ∀ l ∈ positions c p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0

/-- What the calls for one portfolio do to its money and to what a winding market owes it. -/
structure Paid (c c' : Chain) (mkt p : Pubkey) : Prop where
  money : Headline.money c p ≤ Headline.money c' p + lossNow c p + lockAtRisk c p
  gain : gainKept c' mkt p = gainNow c mkt p
  owed : (marketAt c' mkt).totalPosPnl.toNat + gainKept c mkt p =
    (marketAt c mkt).totalPosPnl.toNat + gainKept c' mkt p
  pool : (marketAt c mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat

private theorem sum_here (ls : List Rec.Leg) (mkt : Pubkey) (f : Rec.Leg → Nat) :
    ((ls.filter (·.market = mkt)).map f).sum = (ls.map fun l => if l.market = mkt then f l else 0).sum := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    by_cases here : a.market = mkt
    · simp [here, ih]
    · simp [here, ih]

/-- A call takes at most `lockAtRisk` from the locks: a refresh nothing, and Op 12 for a broke portfolio a part of
it. -/
theorem forfeit_le {op : UInt8} {c : Chain} {p : Pubkey} (r : Call op) (atC : r.c = c) (atP : r.portfolio.key = p)
    (needs : r.isRefresh ∨ ∃ l ∈ r.mine, r.Broke l) : Audit.PortfolioText.Call.sum r.forfeit r.mine ≤ lockAtRisk c p
        := by
  subst atC atP
  rcases needs with refresh | ⟨b, mine, broke⟩
  · have none : Audit.PortfolioText.Call.sum r.forfeit r.mine = 0 := by
      unfold Audit.PortfolioText.Call.sum
      refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun x m => ?_
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp m
      refine ite_eq_right fun spent => ?_
      exact absurd (refresh.symm.trans spent.1) (by decide)
    omega
  have short : ¬ ((positions r.c r.portfolio.key).map fun l =>
      (-(Headline.booked r.c l)).toNat - l.lockedMm.toNat).sum ≤
      (portfolioAt r.c r.portfolio.key).capital.toNat := fun covered => by
    change Audit.PortfolioText.Call.sum r.debt r.mine ≤ r.h.capital.toNat at covered
    have one := Covered.with_one r.debt (fun x => decide (x.marketId < b.marketId)) (x := b)
      (decide_eq_false (UInt64.lt_irrefl _)) mine
    have free : r.h.capital.toNat ≤ r.free := Nat.le_add_right ..
    unfold Call.Broke Call.missing Call.older at broke
    unfold Audit.PortfolioText.Call.sum at covered broke
    omega
  unfold lockAtRisk
  rw [ite_eq_right short]
  change (r.mine.map r.forfeit).sum ≤ ((r.mine.filter _).map _).sum
  induction r.mine with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
    have one : r.forfeit l ≤ if (r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l) then
        l.rawBasis.toNat * (r.m l).markPrice.toNat / POS_SCALE.toNat *
          min (r.m l).liqFeeBps.toNat (r.m l).maxMoveBps.toNat / BPS_DEN.toNat else 0 := by
      unfold Call.forfeit
      split
      · next spent =>
          obtain ⟨-, ⟨-, -, -, thin, active, young⟩, -⟩ := spent
          rw [ite_eq_left ⟨active, young⟩]
          have units : contractsUp l (r.m l) ≤ l.rawBasis.toNat := by
            unfold contractsUp
            dsimp only
            split
            · exact Nat.zero_le _
            split
            · exact Nat.le_refl _
            next none lt =>
              have le := Nat.mul_le_mul_left l.rawBasis.toNat (Nat.le_of_lt (Nat.lt_of_not_le lt))
              unfold divUp
              split
              · exact Nat.zero_le _
              next some =>
                have pos : 0 < (sideUnits l (r.m l)).toNat := by omega
                refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr ?_)
                rw [Nat.succ_mul]
                omega
          have least : r.least l ≤ l.rawBasis.toNat * (r.m l).markPrice.toNat / POS_SCALE.toNat *
              min (r.m l).liqFeeBps.toNat (r.m l).maxMoveBps.toNat / BPS_DEN.toNat :=
            Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ units)))
          omega
      · exact Nat.zero_le _
    by_cases here : (r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l)
    · rw [ite_eq_left here] at one
      rw [List.filter_cons_of_pos (by exact decide_eq_true here)]
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add one ih
    · rw [ite_eq_right here] at one
      rw [List.filter_cons_of_neg (by simpa [Call.m] using here)]
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.le_zero.mp one, Nat.zero_add]
      exact ih

/-- `lockAtRisk` does not grow when the portfolio and the indexes stay, and every market that is active with a young
price afterwards was so before, at the same price and rates. -/
theorem lockAtRisk_mono {c c' : Chain} {p : Pubkey} (same : positions c' p = positions c p)
    (header : portfolioAt c' p = portfolioAt c p)
    (each : ∀ l ∈ positions c p, index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side ∧
      ((marketAt c' l.market).status = STATUS_ACTIVE ∧ Young c' (marketAt c' l.market) →
        ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market)) ∧
        (marketAt c' l.market).markPrice = (marketAt c l.market).markPrice ∧
        (marketAt c' l.market).liqFeeBps = (marketAt c l.market).liqFeeBps ∧
        (marketAt c' l.market).maxMoveBps = (marketAt c l.market).maxMoveBps)) :
    lockAtRisk c' p ≤ lockAtRisk c p := by
  have loss : ((positions c' p).map fun l => (-(Headline.booked c' l)).toNat - l.lockedMm.toNat) =
      (positions c p).map fun l => (-(Headline.booked c l)).toNat - l.lockedMm.toNat := by
    rw [same]
    refine List.map_congr_left fun l m => ?_
    unfold Headline.booked Headline.result
    rw [loss_of_price (marketAt c l.market) (marketAt c' l.market) (marketAt c l.market).totalPosPnl.toNat _ l
      (each l m).1]
  unfold lockAtRisk
  rw [loss, header, same]
  split
  · exact Nat.zero_le _
  revert each
  generalize positions c p = ls
  induction ls with
  | nil => exact fun _ => Nat.le_refl _
  | cons l ls ih =>
    intro each
    have tail := ih fun x m => each x (List.mem_cons_of_mem _ m)
    have old := (each l (List.mem_cons_self ..)).2
    by_cases here : (marketAt c' l.market).status = STATUS_ACTIVE ∧ Young c' (marketAt c' l.market)
    · obtain ⟨was, price, fee, step⟩ := old here
      rw [List.filter_cons_of_pos (by exact decide_eq_true here),
        List.filter_cons_of_pos (by exact decide_eq_true was)]
      simp only [List.map_cons, List.sum_cons]
      rw [price, fee, step]
      exact Nat.add_le_add_left tail _
    · rw [List.filter_cons_of_neg (by simpa using here)]
      refine Nat.le_trans tail ?_
      by_cases was : (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market)
      · rw [List.filter_cons_of_pos (by exact decide_eq_true was)]
        simp only [List.map_cons, List.sum_cons]
        exact Nat.le_add_left ..
      · rw [List.filter_cons_of_neg (by simpa using was)]
        exact Nat.le_refl _

/-- A call for `p` does not raise what another portfolio can lose this way. -/
theorem lockAtRisk_le {c c' : Chain} {pid dex vault p q : Pubkey} (h : Holder c pid dex vault q)
    (move : Move c c' pid dex p) (ne : q ≠ p) : lockAtRisk c' q ≤ lockAtRisk c q := by
  have account := move.others q ne h.is
  refine lockAtRisk_mono (by unfold positions; rw [account]) (by unfold portfolioAt; rw [account]) fun l m => ?_
  have is := (h.leg m).1
  obtain ⟨-, price, time, stale, -, status, index_⟩ := move.market l.market is
  obtain ⟨fee, step⟩ := move.rates l.market is
  refine ⟨index_ l.side, fun ⟨active, young⟩ => ⟨⟨?_, ?_⟩, price, fee, step⟩⟩
  · rcases status with kept | down
    · exact kept.symm.trans active
    · exact absurd (down.symm.trans active) (by decide)
  · unfold Young at young ⊢
    rwa [price, time, stale, move.slot] at young

/-- A portfolio whose positions are all in a market with no young price, or none that is active, has nothing at risk. -/
theorem lockAtRisk_dead {c : Chain} {p mkt : Pubkey} (only : ∀ l ∈ positions c p, l.market = mkt)
    (dead : ¬ ((marketAt c mkt).status = STATUS_ACTIVE ∧ Young c (marketAt c mkt))) : lockAtRisk c p = 0 := by
  unfold lockAtRisk
  split
  · rfl
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro l m
    rw [only l m]
    simpa using dead

/-- What a successful refresh or mode 0 does, as far as the way out needs it. -/
theorem moved {op : UInt8} (keeps : KeepsCounts) {c : Chain} {pid dex vault p : Pubkey}
    (h : Holder c pid dex vault p) (r : Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (atC : r.c = c) (atPid : r.pid = pid) (atDex : r.dex.key = dex) (atP : r.portfolio.key = p)
    (atKeys : r.markets.map (·.key) = keysOf c p)
    (needs : r.isRefresh ∨ ∃ l ∈ r.mine, r.Broke l) :
    Ready r.after pid dex vault ∧ Move c r.after pid dex p ∧ Legs r.after p ∧
      Headline.money c p ≤ Headline.money r.after p + lossNow c p + lockAtRisk c p ∧
      (∀ mkt, MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_WINDDOWN → Paid c r.after mkt p) := by
  obtain ⟨ready, move, legs⟩ := moved_state keeps h r which ok atC atPid atDex atP atKeys
  subst atC atPid atDex atP
  have happ : r.Happened := ⟨ok, h.ready.sane⟩
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have out : ∀ k, k ≠ r.portfolio.key → k ∉ r.markets.map (·.key) →
      r.after.acctOrEmpty k = r.c.acctOrEmpty k := fun k a b =>
    r.after_of_onlyChanges ok only fun m => (List.mem_cons.mp m).elim a b
  obtain ⟨L, A, table⟩ := Proofs.PortfolioThen.table which happ
  have money : Headline.money r.c r.portfolio.key ≤
      Headline.money r.after r.portfolio.key + lossNow r.c r.portfolio.key + lockAtRisk r.c r.portfolio.key := by
    have forfeit := forfeit_le r rfl rfl needs
    have all := (table.money which happ).2.2
    have before : Headline.money r.c r.portfolio.key = r.h.capital.toNat + r.h.totalLockedMm.toNat := rfl
    have now : Headline.money r.after r.portfolio.key = r.h'.capital.toNat + r.h'.totalLockedMm.toNat := rfl
    have loss : lossNow r.c r.portfolio.key = Audit.PortfolioText.Call.sum r.loss r.mine := rfl
    rw [before, now, loss]
    omega
  have paid : ∀ mkt, MarketOf r.c r.pid r.dex.key mkt → (marketAt r.c mkt).status = STATUS_WINDDOWN →
      Paid r.c r.after mkt r.portfolio.key := by
    intro mkt isM winding
    have now : gainKept r.after mkt r.portfolio.key =
        Audit.PortfolioText.Call.sum (fun l => if l.market = mkt then r.gain l - r.paid l else 0) r.mine := by
      refine (sum_here r.mine' mkt _).trans (table.sum_now (f := fun l => if l.market = mkt then l.posPnl.toNat else 0)
        (by simp [noPosition]) (fun l m g => ?_) fun l _ _ l' n => ?_)
      · have none := (Proofs.PortfolioThen.gone_nothing which happ table m g).2
        split
        · exact none
        · rfl
      · change (if l'.market = mkt then l'.posPnl.toNat else 0) = _
        rw [← n.id.2.1, n.unpaid]
    have nothing : ∀ l ∈ r.mine, l.market = mkt → r.paid l = 0 := fun l _ here => by
      have down : (r.m l).status = STATUS_WINDDOWN := by
        change (marketAt r.c l.market).status = _
        rw [here]
        exact winding
      unfold Call.paid Positions.payable
      dsimp only
      rw [down]
      exact ite_eq_left (by decide)
    have gain : gainKept r.after mkt r.portfolio.key = gainNow r.c mkt r.portfolio.key := by
      rw [now]
      refine Eq.trans ?_ (sum_here r.mine mkt fun l => (Headline.booked r.c l).toNat).symm
      refine congrArg List.sum (List.map_congr_left fun l m => ?_)
      split
      · next here =>
          rw [nothing l m here]
          rfl
      · rfl
    by_cases held : ∃ l ∈ r.mine, l.market = mkt
    · obtain ⟨l, inside, here⟩ := held
      have one := one_here h.ready.sane isM h.is inside here
      have before : gainKept r.c mkt r.portfolio.key = l.posPnl.toNat := by
        unfold gainKept
        rw [one]
        simp
      have after : gainKept r.after mkt r.portfolio.key = r.gain l := by
        rw [gain]
        unfold gainNow
        rw [one]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rfl
      have owed := (Proofs.PortfolioMoney.marketMoney r which happ l inside).2.2.2.2.2
      have pool := (Proofs.PortfolioMoney.marketMoney r which happ l inside).1
      rw [nothing l inside here, Nat.sub_zero] at pool
      change (marketAt r.after l.market).realizedPool.toNat = (marketAt r.c l.market).realizedPool.toNat + _ at pool
      rw [here] at pool
      refine ⟨money, gain, ?_, pool ▸ Nat.le_add_right ..⟩
      rw [nothing l inside here, Nat.sub_zero] at owed
      change (marketAt r.after l.market).totalPosPnl.toNat + l.posPnl.toNat =
        (marketAt r.c l.market).totalPosPnl.toNat + r.gain l at owed
      rw [here] at owed
      rw [before, after]
      exact owed
    · have empty : (positions r.c r.portfolio.key).filter (·.market = mkt) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x m => ?_
        simp only [decide_eq_true_eq]
        exact fun here => held ⟨x, m, here⟩
      have zero : gainKept r.c mkt r.portfolio.key = 0 ∧ gainNow r.c mkt r.portfolio.key = 0 := by
        unfold gainKept gainNow
        rw [empty]
        exact ⟨rfl, rfl⟩
      have same : marketAt r.after mkt = marketAt r.c mkt := by
        unfold marketAt
        rw [out mkt (fun e => absurd (isM.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)) fun m => by
          obtain ⟨l, inside, its⟩ := h.mem_keys (atKeys ▸ m)
          exact held ⟨l, inside, its⟩]
      exact ⟨money, gain, by rw [same, gain, zero.1, zero.2], by rw [same]; exact Nat.le_refl _⟩
  exact ⟨ready, move, legs, money, paid⟩
/-- And it leaves the rest alone. -/
theorem moved_kept {op : UInt8} {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (r : Call op)
    (which : r.isRefresh ∨ r.isClose) (ok : r.ok) (atC : r.c = c) (atPid : r.pid = pid) (atDex : r.dex.key = dex)
    (atP : r.portfolio.key = p) (atKeys : r.markets.map (·.key) = keysOf c p) : Kept c r.after pid dex := by
  subst atC atPid atDex atP
  have happ : r.Happened := ⟨ok, h.ready.sane⟩
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  refine Kept.of_mine (mine := r.portfolio.key :: r.markets.map (·.key)) (slot_after r ok)
    (fun k no => r.after_of_onlyChanges ok only no) fun k m => ?_
  rcases List.mem_cons.mp m with rfl | rest
  · refine .inr ⟨h.is, (Proofs.PortfolioSane.portfolio_iff which happ _).mpr h.is,
      (congrArg (·.owner) (Proofs.PortfolioSane.headerStays r which happ).1 :), fun l' inside => ?_⟩
    have onceAfter := ((Proofs.PortfolioSane.sane_after which happ).2.1 _
      ((Proofs.PortfolioSane.portfolio_iff which happ _).mpr h.is)).2.2.1
    obtain ⟨l, mine, number, sound, stays, unspent⟩ :=
      (Proofs.PortfolioThen.positionsStay r which happ).2 l' inside
    obtain ⟨l2, inside2, made⟩ :=
      ((Proofs.PortfolioThen.positionsStay r which happ).1 l mine sound unspent).2 stays
    have same : l2 = l' := same_leg onceAfter inside2 inside (by rw [made]; exact number)
    exact ⟨l, mine, by rw [← same, made]⟩
  · obtain ⟨l, inside, rfl⟩ := h.mem_keys (atKeys ▸ rest)
    have is := (h.leg inside).1
    exact .inl ⟨is, (Proofs.PortfolioSane.market_iff which happ _).mpr is⟩

/-- **A refresh or mode 0 works** for a portfolio whose markets can all be settled, and leaves it up to date. -/
theorem settle (keeps : KeepsCounts) {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p)
    (can : Settles c p) : ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Ready c' pid dex vault ∧ Move c c' pid dex p ∧ Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + lossNow c p + lockAtRisk c p ∧
      (∀ mkt, MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_WINDDOWN → Paid c c' mkt p) ∧
      Kept c c' pid dex := by
  have writableAll : ∀ (op : UInt8) (ix : ByteArray) (small : ix.size ≤ 2) (long : (0 : UInt64).toNat < ix.size)
      (byte : byteArrayRead ix 0 = op), let r := h.call op ix small long byte
      r.portfolio.writable ∧ (∀ m ∈ r.markets, m.writable ∧ (marketAt r.c m.key).marketId ≠ 0) ∧
      r.markets.map (·.key) = keysOf c p := by
    intro op ix small long byte r
    have can_ : ∀ k, k = p ∨ k ∈ keysOf c p → metaIsWritable (metasOf c dex p) k = true := fun k is => by
      rcases is with rfl | is <;> simp [metaIsWritable, metasOf, writable, *]
    have keys : r.markets.map (·.key) = keysOf c p := by
      change (((metasOf c dex p).drop 2).map _).map _ = _
      simp [metasOf, writable, List.map_map, Function.comp_def, Attempt.accountAt]
    refine ⟨can_ p (.inl rfl), fun m inside => ?_, keys⟩
    have mine : m.key ∈ keysOf c p := keys ▸ List.mem_map_of_mem inside
    refine ⟨?_, ?_⟩
    · obtain ⟨am, -, rfl⟩ := List.mem_map.mp (show m ∈ (r.metas.drop _).map _ from inside)
      exact can_ am.key (.inr mine)
    · obtain ⟨l, inL, same⟩ := h.mem_keys mine
      exact h.numbered _ (same ▸ (h.leg inL).1)
  have works : ∀ (op : UInt8) (ix : ByteArray) (small : ix.size ≤ 2) (long : (0 : UInt64).toNat < ix.size)
      (byte : byteArrayRead ix 0 = op), let r := h.call op ix small long byte
      (ix = ⟨#[IxOp.refreshLeg]⟩ → (∀ l ∈ r.mine, ¬ r.Broke l) → r.ok) ∧
      (ix = ⟨#[IxOp.liquidate]⟩ → (∃ l ∈ r.mine, r.Broke l) → (∀ l ∈ r.mine, r.Broke l →
        (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l))) → r.ok) := by
    intro op ix small long byte r
    obtain ⟨up, each, keys⟩ := writableAll op ix small long byte
    refine Proofs.PortfolioWorkable.oneOfThemWorks r vault h.ready.sane h.ready.backed h.ready.few h.there
      h.is ?_ ?_ up fun m mem => (each m mem).1
    · rw [keys]
      exact Holder.keys_perm c p
    · have rising := h.rising
      rw [← keys, List.map_map] at rising
      exact rising
  let r0 := h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ (by decide) (by decide) (by decide)
  let r1 := h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ (by decide) (by decide) (by decide)
  by_cases broke : ∃ l ∈ positions c p, r1.Broke l
  · have ok : r1.ok := by
      refine (works _ _ (by decide) (by decide) (by decide)).2 rfl broke fun l inside isBroke => ?_
      rcases can l inside with down | resolved | active
      · exact .inl down
      · have open_ : l.side ≠ SIDE_FLAT := fun flat => flat_not_broke r1 flat isBroke
        exact absurd resolved (((h.ready.sane.2.1 p h.is).2.2.2 l inside).2.2.2.2.2.1 open_)
      · exact .inr active
    obtain ⟨ready, move, rest'⟩ := moved keeps h r1 (.inr rfl) ok rfl rfl rfl rfl
      (writableAll _ _ (by decide) (by decide) (by decide)).2.2 (.inr broke)
    obtain ⟨legs, money, paid⟩ := rest'
    exact ⟨r1.after, fun _ _ rest => of_call Percolator.Core.itself r1 rfl ok rest, ready, move, legs, money, paid,
      moved_kept h r1 (.inr rfl) ok rfl rfl rfl rfl (writableAll _ _ (by decide) (by decide) (by decide)).2.2⟩
  · have ok : r0.ok := by
      refine (works _ _ (by decide) (by decide) (by decide)).1 rfl fun l inside isBroke => ?_
      exact broke ⟨l, inside, (broke_same r0 r1 rfl rfl l).mp isBroke⟩
    obtain ⟨ready, move, rest'⟩ := moved keeps h r0 (.inl rfl) ok rfl rfl rfl rfl
      (writableAll _ _ (by decide) (by decide) (by decide)).2.2 (.inl rfl)
    obtain ⟨legs, money, paid⟩ := rest'
    exact ⟨r0.after, fun _ _ rest => of_call Percolator.Core.itself r0 rfl ok rest, ready, move, legs, money, paid,
      moved_kept h r0 (.inl rfl) ok rfl rfl rfl rfl (writableAll _ _ (by decide) (by decide) (by decide)).2.2⟩

/-! ### Then ClearPosition, if a position is still open in the market -/

theorem clear {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (winding : (marketAt c mkt).status = STATUS_WINDDOWN) (legs : Legs c p)
    {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt) (open_ : l.side ≠ SIDE_FLAT) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Freed c' mkt p ∧ Headline.money c' p = Headline.money c p ∧
      gainKept c' mkt p = gainKept c mkt p ∧
      (marketAt c' mkt).totalPosPnl = (marketAt c mkt).totalPosPnl ∧
      (marketAt c' mkt).realizedPool = (marketAt c mkt).realizedPool ∧ Kept c c' pid dex := by
  have different : mkt ≠ p := fun e => absurd (is.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
  have nodup : ([writable mkt, writable p].map TxAccMeta.key).Nodup := by
    simp [writable, different]
  have fits : AgaveTxBounds c [writable mkt, writable p] [] ⟨#[IxOp.clearDeadLeg]⟩ :=
    LocalTxSetup.bounds (progId := pid) ⟨fun _ _ => h.ready.sizes _, by
      change 2 ≤ MAX_TX_ACCOUNTS
      decide, by
      change 1 ≤ PACKET_DATA_SIZE
      decide, nodup⟩
  have entry : l.entryK = index (marketAt c mkt) l.side := here ▸ (legs l inside).2 open_
  let r : Audit.ClearPosition.Call :=
    { c := c, pid := pid, sg := [], ix := ⟨#[IxOp.clearDeadLeg]⟩, metas := [writable mkt, writable p],
      cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := Nat.le_refl _, fits := fits,
      opcode := by
        change (0 : UInt64).toNat < 1 ∧ byteArrayRead ⟨#[IxOp.clearDeadLeg]⟩ 0 = IxOp.clearDeadLeg
        decide,
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  have dexIs : r.dex = dex := h.is.2.2.2
  have saneNow : Sane r.c r.pid r.dex := dexIs ▸ h.ready.sane
  have w0 : metaIsWritable [writable mkt, writable p] mkt = true := by simp [metaIsWritable, writable]
  have w1 : metaIsWritable [writable mkt, writable p] p = true := by simp [metaIsWritable, writable]
  have ok : r.ok := Proofs.ClearPosition.itWorks r l vault rfl w0 w1 saneNow (dexIs ▸ h.ready.backed) (dexIs ▸ h.is)
    ⟨rfl, dexIs ▸ is, inside, here, open_, entry, .inl winding⟩
  have done : r.Happened := ⟨ok, saneNow⟩
  obtain ⟨⟨l', only, money, others⟩, market', portfolio', -, -, rest, sane⟩ :=
    Proofs.ClearPosition.closesOnePosition r done
  have booked := Proofs.ClearPosition.moneyIsThere r done
  have counts : ExactCounts r.after pid r.dex := Proofs.Exact.clear_keeps r done (dexIs ▸ h.ready.exact)
  rw [dexIs] at market' portfolio' sane counts
  have outside : ∀ k ∉ [mkt, p], r.after.acctOrEmpty k = c.acctOrEmpty k := fun k no =>
    r.after_of_onlyChanges ok rest no
  have marketIff : ∀ k, MarketOf r.after pid dex k ↔ MarketOf c pid dex k := fun k => by
    by_cases mine : k ∈ [mkt, p]
    · rcases List.mem_cons.mp mine with rfl | mine
      · exact ⟨fun _ => is, fun _ => market'⟩
      · have eq : k = p := List.mem_singleton.mp mine
        refine ⟨fun m => ?_, fun m => ?_⟩
        · exact absurd (m.2.1.symm.trans (show (r.after.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat from
          eq ▸ portfolio'.2.1)) (by decide)
        · exact absurd (m.2.1.symm.trans (eq ▸ h.is.2.1 : (c.acctOrEmpty k).data.size = _)) (by decide)
    · unfold MarketOf marketAt
      rw [outside k mine]
  have portfolioIff : ∀ k, PortfolioOf r.after pid dex k ↔ PortfolioOf c pid dex k := fun k => by
    by_cases mine : k ∈ [mkt, p]
    · rcases List.mem_cons.mp mine with first | mine
      · refine ⟨fun x => ?_, fun x => ?_⟩
        · exact absurd (x.2.1.symm.trans (show (r.after.acctOrEmpty k).data.size = Rec.Market.size.toNat from
          first ▸ market'.2.1)) (by decide)
        · exact absurd (x.2.1.symm.trans (first ▸ is.2.1 : (c.acctOrEmpty k).data.size = _)) (by decide)
      · have eq : k = p := List.mem_singleton.mp mine
        exact ⟨fun _ => eq ▸ h.is, fun _ => eq ▸ portfolio'⟩
    · unfold PortfolioOf portfolioAt
      rw [outside k mine]
  have ready : Ready r.after pid dex vault := by
    have notVault : vault ∉ [mkt, p] := fun m => by
      have size := h.ready.token
      rcases List.mem_cons.mp m with first | m
      · exact absurd (size.symm.trans (first ▸ is.2.1 : (c.acctOrEmpty vault).data.size = _)) (by decide)
      · exact absurd (size.symm.trans (List.mem_singleton.mp m ▸ h.is.2.1 :
          (c.acctOrEmpty vault).data.size = _)) (by decide)
    refine h.ready.step (mine := [mkt, p]) (by simp [different]) (fun k m => ?_)
      outside (fun k m => ?_) ?_ ?_ ?_
    · rcases List.mem_cons.mp m with first | m
      · exact .inl (first ▸ is)
      · exact .inr (List.mem_singleton.mp m ▸ h.is)
    · rcases List.mem_cons.mp m with first | m
      · subst first
        exact ((marketIff k).mpr is).2.1.trans is.2.1.symm
      · have eq : k = p := List.mem_singleton.mp m
        subst eq
        exact ((portfolioIff k).mpr h.is).2.1.trans h.is.2.1.symm
    · exact sane
    · exact counts
    · exact booked dex vault notVault
  have gone : ∀ k, k ≠ mkt → k ≠ p → r.after.acctOrEmpty k = c.acctOrEmpty k := fun k a b =>
    outside k (by simp [a, b])
  have rates : ∀ k, MarketOf c pid dex k →
      (marketAt r.after k).liqFeeBps = (marketAt c k).liqFeeBps ∧
      (marketAt r.after k).maxMoveBps = (marketAt c k).maxMoveBps := fun k x => by
    by_cases first : k = mkt
    · have eq : marketAt r.after k = r.m' := by
        rw [first]
        rfl
      have shape := others.1
      change r.m' = _ at shape
      have before : r.m = marketAt c k := by
        rw [first]
        rfl
      rw [eq, ← before]
      exact ⟨(congrArg (·.liqFeeBps) shape :), (congrArg (·.maxMoveBps) shape :)⟩
    · unfold marketAt
      rw [gone k first fun e => absurd (x.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)]
      exact ⟨rfl, rfl⟩
  have move : Move c r.after pid dex p := by
    refine ⟨slot_after r ok, fun k x => ⟨(marketIff k).mpr x, ?_⟩, fun k => (marketIff k).mp, portfolioIff,
      fun q ne x => ?_, ?_, fun k x _ => ?_, rates⟩
    rotate_left 3
    · by_cases first : k = mkt
      · have eq : marketAt r.after k = r.m' := by
          rw [first]
          rfl
        have shape := others.1
        change r.m' = _ at shape
        have before : r.m = marketAt c k := by
          rw [first]
          rfl
        rw [eq, ← before]
        exact ⟨(congrArg (·.status) shape :), (congrArg (·.windDownSlot) shape :)⟩
      · unfold marketAt
        rw [gone k first fun e => absurd (x.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)]
        exact ⟨rfl, rfl⟩
    · by_cases first : k = mkt
      · have eq : marketAt r.after k = r.m' := by
          rw [first]
          rfl
        have shape := others.1
        change r.m' = _ at shape
        have before : r.m = marketAt c k := by
          rw [first]
          rfl
        rw [eq, ← before]
        exact ⟨(congrArg (·.markPrice) shape :), (congrArg (·.lastOracleSlot) shape :),
          (congrArg (·.maxStaleness) shape :), (congrArg (·.marketId) shape :),
          .inl (congrArg (·.status) shape :), fun side => by
            unfold index
            rw [show r.m'.kLong = r.m.kLong from (congrArg (·.kLong) shape :),
              show r.m'.kShort = r.m.kShort from (congrArg (·.kShort) shape :)]⟩
      · have eq : marketAt r.after k = marketAt c k := by
          unfold marketAt
          rw [gone k first fun e => absurd (x.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)]
        rw [eq]
        exact Calm.refl _
    · exact gone q (fun e => absurd (x.2.1.symm.trans (e ▸ is.2.1)) (by decide)) ne
    · refine gone _ (fun e => ?_) (fun e => ?_)
      · exact absurd (h.there.2.1.symm.trans (e ▸ is.2.1)) (by decide)
      · exact absurd (h.there.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
  have shape := others.1
  change r.m' = _ at shape
  have owed : (marketAt r.after mkt).totalPosPnl = (marketAt c mkt).totalPosPnl :=
    (congrArg (·.totalPosPnl) shape :)
  have pool : (marketAt r.after mkt).realizedPool = (marketAt c mkt).realizedPool :=
    (congrArg (·.realizedPool) shape :)
  have mine : Headline.money r.after p = Headline.money c p := by
    have notVault : vault ∉ [mkt, p] := fun m => by
      have size := h.ready.token
      rcases List.mem_cons.mp m with first | m
      · exact absurd (size.symm.trans (first ▸ is.2.1 : (c.acctOrEmpty vault).data.size = _)) (by decide)
      · exact absurd (size.symm.trans (List.mem_singleton.mp m ▸ h.is.2.1 :
          (c.acctOrEmpty vault).data.size = _)) (by decide)
    have books := (booked dex vault notVault).1
    have tokensSame : tokens r.after vault = tokens c vault := by
      unfold tokens
      rw [outside vault notVault]
    have market : owedBy r.after pid dex mkt = owedBy c pid dex mkt := by
      refine (ite_eq_left ((marketIff mkt).mpr is)).trans (Eq.trans ?_ (ite_eq_left is).symm)
      change (marketAt r.after mkt).realizedPool.toNat + (marketAt r.after mkt).crossMarginBuffer.toNat +
        (marketAt r.after mkt).rewardAccrued.toNat + (marketAt r.after mkt).bankruptcyBuffer.toNat = _
      rw [show (marketAt r.after mkt).realizedPool = (marketAt c mkt).realizedPool from
          (congrArg (·.realizedPool) shape :),
        show (marketAt r.after mkt).crossMarginBuffer =
            (marketAt c mkt).crossMarginBuffer from (congrArg (·.crossMarginBuffer) shape :),
        show (marketAt r.after mkt).rewardAccrued = (marketAt c mkt).rewardAccrued from
          (congrArg (·.rewardAccrued) shape :),
        show (marketAt r.after mkt).bankruptcyBuffer =
            (marketAt c mkt).bankruptcyBuffer from (congrArg (·.bankruptcyBuffer) shape :)]
    have one : ∀ d : Chain, PortfolioOf d pid dex p → owedBy d pid dex p = Headline.money d p := fun d x =>
      (Booked.owedBy_portfolio x).trans (ite_eq_left rfl)
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at books
    have now := one r.after ((portfolioIff p).mpr h.is)
    have was := one c h.is
    change owedBy r.after pid dex mkt + (owedBy r.after pid dex p + 0) + tokens c vault =
      owedBy c pid dex mkt + (owedBy c pid dex p + 0) + tokens r.after vault at books
    omega
  have positive : ∀ x, x ∈ positions r.after p →
      (x ∈ positions c p ∧ x.marketId ≠ l'.marketId) ∨
        (x = { l' with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 } ∧
          0 < l'.posPnl) := fun x m => (money.2.2 x).mp m
  have gain : gainKept r.after mkt p = gainKept c mkt p := by
    have first : l' ∈ positions c p := only.2.2.1
    have its : l'.market = mkt := only.2.2.2.1
    have was : gainKept c mkt p = l'.posPnl.toNat := by
      unfold gainKept
      rw [one_here h.ready.sane is h.is first its]
      simp
    have gone : ∀ x ∈ positions r.after p, x.market = mkt →
        x = { l' with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 } ∧
          0 < l'.posPnl := fun x m here => by
      rcases positive x m with ⟨old, apart⟩ | flat
      · exact absurd (by rw [(h.leg old).2, (h.leg first).2, here, its]) apart
      · exact flat
    rw [was]
    unfold gainKept
    by_cases some : 0 < l'.posPnl
    · have flat : { l' with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 } ∈
          positions r.after p := (money.2.2 _).mpr (.inr ⟨rfl, some⟩)
      rw [one_here sane ((marketIff mkt).mpr is) ((portfolioIff p).mpr h.is) flat its]
      simp
    · have empty : (positions r.after p).filter (·.market = mkt) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x m => ?_
        simp only [decide_eq_true_eq]
        exact fun here => some (gone x m here).2
      have zero : l'.posPnl.toNat = 0 := by
        have small := fun lt => some (UInt64.lt_iff_toNat_lt.mpr lt)
        change ¬ 0 < l'.posPnl.toNat at small
        omega
      rw [empty, zero]
      rfl
  have stays : Kept c r.after pid dex := by
    refine Kept.of_mine (mine := [mkt, p]) (slot_after r ok) outside fun k m => ?_
    rcases List.mem_cons.mp m with first | m
    · exact .inl (first ▸ ⟨is, market'⟩)
    obtain rfl := List.mem_singleton.mp m
    refine .inr ⟨h.is, portfolio', (congrArg (·.owner) money.2.1 :), fun x member => ?_⟩
    rcases positive x member with ⟨old, -⟩ | ⟨flat, -⟩
    · exact ⟨x, old, rfl⟩
    · exact ⟨l', only.2.2.1, by rw [flat]⟩
  refine ⟨r.after, fun m c'' next => ?_, ready, move, fun x member inMkt => ?_, mine, gain, owed, pool, stays⟩
  · exact of_call Percolator.Core.itself r
      rfl ok next
  rcases (money.2.2 x).mp member with ⟨old, apart⟩ | ⟨flat, -⟩
  · exfalso
    have first : l' ∈ positions c p := only.2.2.1
    have its : l'.market = mkt := only.2.2.2.1
    have number : x.marketId = l'.marketId := by
      rw [(h.leg old).2, (h.leg first).2, inMkt, its]
    exact apart number
  · rw [flat]
    exact ⟨rfl, rfl⟩

/-! ### One holder, then all of them -/

/-- What the raw results of one portfolio in one market could add to what the market owes. -/
def rawRise (c : Chain) (mkt p : Pubkey) : Nat :=
  (((positions c p).filter (·.market = mkt)).map fun l => (rawResult (marketAt c mkt) l).toNat).sum

/-- Every market of a DEX has a number that is not 0. -/
def Numbers (c : Chain) (pid dex : Pubkey) : Prop := ∀ k, MarketOf c pid dex k → (marketAt c k).marketId ≠ 0

theorem Holder.move {c c' : Chain} {pid dex vault p q : Pubkey} (h : Holder c pid dex vault p)
    (ready : Ready c' pid dex vault) (move : Move c c' pid dex p) (is : PortfolioOf c pid dex q) :
    Holder c' pid dex vault q := by
  refine ⟨ready, (move.portfolio q).mpr is, ?_, move.dexSame ▸ h.lives, fun k x => ?_⟩
  · unfold DexOf
    rw [move.dexSame]
    exact h.there
  · have old := move.back k x
    rw [(move.market k old).2.2.2.2.1]
    exact h.numbered k old

/-- What a call for another portfolio leaves to `q`: its positions, and markets that can still be settled. -/
theorem Move.keeps {c c' : Chain} {pid dex vault p q : Pubkey} (h : Holder c pid dex vault q)
    (move : Move c c' pid dex p) (ne : q ≠ p) : positions c' q = positions c q ∧ (Settles c q → Settles c' q) := by
  have same : positions c' q = positions c q := by
    unfold positions
    rw [move.others q ne h.is]
  refine ⟨same, fun can l inside => ?_⟩
  rw [same] at inside
  obtain ⟨-, price, time, stale, -, status, -⟩ := move.market l.market (h.leg inside).1
  rcases status with kept | down
  · rcases can l inside with w | resolved | ⟨active, young⟩
    · exact .inl (kept.trans w)
    · exact .inr (.inl (kept.trans resolved))
    · refine .inr (.inr ⟨kept.trans active, ?_⟩)
      unfold Young at young ⊢
      rw [price, time, stale, move.slot]
      exact young
  · exact .inl down

/-- **Every holder's position in a market that winds down can be closed by anybody**, two calls each at most. -/
theorem release (keeps : KeepsCounts) {pid dex vault mkt : Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 → Numbers c pid dex →
    MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_WINDDOWN →
    (∀ p ∈ todo, PortfolioOf c pid dex p ∧ Settles c p) →
    ∃ n c', n ≤ 2 * todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ (marketAt c' mkt).status = STATUS_WINDDOWN ∧
      Kept c c' pid dex ∧ (marketAt c' mkt).windDownSlot = (marketAt c mkt).windDownSlot ∧
      (∀ p ∈ todo, Freed c' mkt p) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ p ∈ todo, Headline.money c p ≤ Headline.money c' p + lossNow c p + lockAtRisk c p) ∧
      (NoGainCut c mkt todo → ∀ p ∈ todo, gainKept c' mkt p = gainNow c mkt p) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt todo → (marketAt c' mkt).totalPosPnl.toNat + (todo.map (gainKept c mkt)).sum =
        (marketAt c mkt).totalPosPnl.toNat + (todo.map (gainNow c mkt)).sum) := by
  intro todo
  induction todo with
  | nil =>
    intro c _ ready _ _ _ is winding _
    exact ⟨0, c, Nat.le_refl _, fun m c'' rest => (Nat.zero_add m).symm ▸ rest, ready, is, winding,
      .refl .., rfl, fun p x => absurd x List.not_mem_nil, fun _ _ _ => rfl, fun p x => absurd x List.not_mem_nil,
      fun _ p x => absurd x List.not_mem_nil, Nat.le_refl _, fun _ => by simp only [List.map_nil]⟩
  | cons p rest ih =>
    intro c once ready there lives numbers is winding each
    obtain ⟨isP, can⟩ := each p (List.mem_cons_self ..)
    have h : Holder c pid dex vault p := ⟨ready, isP, there, lives, numbers⟩
    -- the two calls for `p`
    have two : ∃ n c1, n ≤ 2 ∧ (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'') ∧
        Ready c1 pid dex vault ∧ Move c c1 pid dex p ∧ Freed c1 mkt p ∧ Paid c c1 mkt p ∧ Kept c c1 pid dex := by
      obtain ⟨c1, path, ready1, move1, legs, -, paid, stays1⟩ := settle keeps h can
      have paid := paid mkt is winding
      obtain ⟨is1, calm⟩ := move1.market mkt is
      have winding1 : (marketAt c1 mkt).status = STATUS_WINDDOWN := by
        rcases calm.2.2.2.2 with kept | down
        · exact kept.trans winding
        · exact down
      have h1 := h.move ready1 move1 isP
      by_cases still : ∃ l ∈ positions c1 p, l.market = mkt ∧ l.side ≠ SIDE_FLAT
      · obtain ⟨l, inside, here, open_⟩ := still
        obtain ⟨c2, path2, ready2, move2, freed, money, gain, owed, pool, stays2⟩ :=
          clear h1 is1 winding1 legs inside here open_
        refine ⟨2, c2, Nat.le_refl _, fun m c'' next => ?_, ready2, move1.trans move2, freed,
          ⟨money ▸ paid.money, gain.trans paid.gain, by rw [owed, gain]; exact paid.owed, pool ▸ paid.pool⟩,
          stays1.trans stays2⟩
        exact (Nat.add_comm m 2) ▸ path (m + 1) c'' (path2 m c'' next)
      · refine ⟨1, c1, by omega, fun m c'' next => (Nat.add_comm m 1) ▸ path m c'' next, ready1, move1,
          fun l inside here => ?_, paid, stays1⟩
        have flat : l.side = SIDE_FLAT := Decidable.byContradiction fun open_ =>
          still ⟨l, inside, here, open_⟩
        exact ⟨flat, (legs l inside).1 flat⟩
    obtain ⟨n, c1, small, path, ready1, move1, freed, paid, stays⟩ := two
    obtain ⟨is1, calm⟩ := move1.market mkt is
    have winding1 : (marketAt c1 mkt).status = STATUS_WINDDOWN := by
      rcases calm.2.2.2.2 with kept | down
      · exact kept.trans winding
      · exact down
    have h1 := h.move ready1 move1 isP
    have apart := List.nodup_cons.mp once
    have others : ∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ Settles c1 q := fun q member => by
      obtain ⟨isQ, canQ⟩ := each q (List.mem_cons_of_mem _ member)
      have hq : Holder c pid dex vault q := ⟨ready, isQ, there, lives, numbers⟩
      exact ⟨(move1.portfolio q).mpr isQ, (move1.keeps hq fun e => apart.1 (e ▸ member)).2 canQ⟩
    have date1 := (move1.settled mkt is (winding ▸ by decide)).2
    obtain ⟨n', c', small', path', ready', is', winding', portfolios, date', done, untouched, money', gains', pool',
      owed'⟩ := ih apart.2 ready1 h1.there h1.lives h1.numbered is1 winding1 others
    have headMoney : Headline.money c' p = Headline.money c1 p := by
      unfold Headline.money portfolioAt
      rw [untouched p apart.1 ((move1.portfolio p).mpr isP)]
    have headGain : gainKept c' mkt p = gainKept c1 mkt p := by
      unfold gainKept positions
      rw [untouched p apart.1 ((move1.portfolio p).mpr isP)]
    -- what `p`'s calls leave to the others
    have restSame : ∀ q ∈ rest, positions c1 q = positions c q ∧ Headline.money c1 q = Headline.money c q ∧
        (∀ l ∈ positions c q, ∀ side, index (marketAt c1 l.market) side = index (marketAt c l.market) side) ∧
        lossNow c1 q = lossNow c q ∧ PortfolioOf c pid dex q := fun q member => by
      have ne : q ≠ p := fun e => apart.1 (e ▸ member)
      have isQ := (each q (List.mem_cons_of_mem _ member)).1
      have hq : Holder c pid dex vault q := ⟨ready, isQ, there, lives, numbers⟩
      have positionsSame := (move1.keeps hq ne).1
      have price : ∀ l ∈ positions c q, ∀ side,
          index (marketAt c1 l.market) side = index (marketAt c l.market) side :=
        fun l m => (move1.market l.market (hq.leg m).1).2.2.2.2.2.2
      refine ⟨positionsSame, ?_, price, lossNow_same positionsSame fun l m => price l m l.side, isQ⟩
      unfold Headline.money portfolioAt
      rw [move1.others q ne isQ]
    have facts : NoGainCut c mkt (p :: rest) → NoGainCut c1 mkt rest ∧ (∀ q ∈ rest, gainNow c1 mkt q =
        gainNow c mkt q) := fun room => by
      have total : (marketAt c mkt).totalPosPnl.toNat + rawRise c mkt p + (rest.map (rawRise c mkt)).sum ≤
          most := by
        have all : (marketAt c mkt).totalPosPnl.toNat + (rawRise c mkt p + (rest.map (rawRise c mkt)).sum) ≤
            most := room
        omega
      have riseSame : ∀ q ∈ rest, rawRise c1 mkt q = rawRise c mkt q := fun q member => by
        have same := restSame q member
        unfold rawRise
        rw [same.1]
        refine congrArg List.sum (List.map_congr_left fun l m => ?_)
        obtain ⟨has, here⟩ := List.mem_filter.mp m
        have here : l.market = mkt := by simpa using here
        unfold rawResult
        have price := same.2.2.1 l has l.side
        rw [here] at price
        rw [price]
      have grows : gainNow c mkt p ≤ gainKept c mkt p + rawRise c mkt p := by
        unfold gainNow gainKept rawRise
        have each : ∀ ls : List Rec.Leg, (∀ l ∈ ls, l.market = mkt) →
            (ls.map fun l => (Headline.booked c l).toNat).sum ≤
              (ls.map (·.posPnl.toNat)).sum + (ls.map fun l => (rawResult (marketAt c mkt) l).toNat).sum := by
          intro ls here
          induction ls with
          | nil => exact Nat.le_refl _
          | cons a ls ih =>
            have tail := ih fun l m => here l (List.mem_cons_of_mem _ m)
            have one : (Headline.booked c a).toNat ≤ a.posPnl.toNat + (rawResult (marketAt c mkt) a).toNat := by
              have le := result_le_raw (marketAt c a.market) (marketAt c a.market).totalPosPnl.toNat a
              rw [here a (List.mem_cons_self ..)] at le
              unfold Headline.booked Headline.result
              rw [here a (List.mem_cons_self ..)]
              omega
            simp only [List.map_cons, List.sum_cons]
            omega
        refine each _ fun l m => ?_
        simpa using (List.mem_filter.mp m).2
      have after : (marketAt c1 mkt).totalPosPnl.toNat + (rest.map (rawRise c1 mkt)).sum ≤ most := by
        rw [List.map_congr_left riseSame]
        have owed := paid.owed
        have gain := paid.gain
        omega
      have roomRest : NoGainCut c1 mkt rest := after
      refine ⟨roomRest, fun q member => ?_⟩
      have same := restSame q member
      have isQ := same.2.2.2.2
      unfold gainNow
      rw [same.1]
      refine congrArg List.sum (List.map_congr_left fun l m => ?_)
      obtain ⟨has, here⟩ := List.mem_filter.mp m
      have here : l.market = mkt := by simpa using here
      have one := one_here ready.sane is isQ has here
      have raw : rawRise c mkt q = (rawResult (marketAt c mkt) l).toNat := by
        unfold rawRise
        rw [one]
        simp
      have mine : l.posPnl.toNat ≤ (marketAt c mkt).totalPosPnl.toNat := by
        have le := gainKept_le ready.sane is isQ
        unfold gainKept at le
        rw [one] at le
        simpa using le
      have mine1 : l.posPnl.toNat ≤ (marketAt c1 mkt).totalPosPnl.toNat := by
        have le := gainKept_le ready1.sane is1 ((move1.portfolio q).mpr isQ)
        unfold gainKept at le
        rw [same.1, one] at le
        simpa using le
      have inRest : (rest.map (rawRise c1 mkt)).sum ≥ rawRise c1 mkt q := by
        have le : ∀ (ks : List Pubkey), q ∈ ks → rawRise c1 mkt q ≤ (ks.map (rawRise c1 mkt)).sum := by
          intro ks
          induction ks with
          | nil => exact fun m => absurd m List.not_mem_nil
          | cons a ks ih =>
            intro m
            rw [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp m with rfl | m
            · exact Nat.le_add_right ..
            · exact Nat.le_trans (ih m) (Nat.le_add_left ..)
        exact le rest member
      have inAll : rawRise c mkt q ≤ (rest.map (rawRise c mkt)).sum := by
        rw [← List.map_congr_left riseSame, ← riseSame q member]
        exact inRest
      have price : ∀ side, index (marketAt c1 mkt) side = index (marketAt c mkt) side := fun side => by
        have moved := same.2.2.1 l has side
        rwa [here] at moved
      have rawSame : rawResult (marketAt c1 mkt) l = rawResult (marketAt c mkt) l := by
        unfold rawResult
        rw [price]
      have old := uncut (marketAt c mkt) (marketAt c mkt).totalPosPnl.toNat l (by omega) mine
      have new := uncut (marketAt c1 mkt) (marketAt c1 mkt).totalPosPnl.toNat l (by
        rw [rawSame, ← raw, ← riseSame q member]
        omega) mine1
      unfold Headline.booked Headline.result
      rw [here]
      rw [rawSame] at new
      rcases old with old | ⟨flat, old⟩
      · rcases new with new | ⟨flat, new⟩
        · rw [old, new]
        · have none : resultOf (marketAt c mkt) (marketAt c mkt).totalPosPnl.toNat l = 0 := ite_eq_left flat
          rw [new, none]
      · have none : resultOf (marketAt c1 mkt) (marketAt c1 mkt).totalPosPnl.toNat l = 0 := ite_eq_left flat
        rw [old, none]
    refine ⟨n + n', c', ?_, fun m c'' next => ?_, ready', is', winding',
      stays.trans portfolios, date'.trans date1, fun q member => ?_, fun q no isQ => ?_,
      fun q member => ?_, fun room => ?_, Nat.le_trans paid.pool pool', fun room => ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [Nat.add_assoc]
      exact path _ _ (path' m c'' next)
    · rcases List.mem_cons.mp member with first | member
      · subst first
        have eq : c'.acctOrEmpty q = c1.acctOrEmpty q := untouched q apart.1 ((move1.portfolio q).mpr isP)
        unfold Freed positions
        rw [eq]
        exact freed
      · exact done q member
    · have ne : q ≠ p := fun e => no (e ▸ List.mem_cons_self ..)
      exact (untouched q (fun m => no (List.mem_cons_of_mem _ m)) ((move1.portfolio q).mpr isQ)).trans
        (move1.others q ne isQ)
    · rcases List.mem_cons.mp member with first | member
      · subst first
        rw [headMoney]
        exact paid.money
      · have same := restSame q member
        have ne : q ≠ p := fun e => apart.1 (e ▸ member)
        have le := lockAtRisk_le (vault := vault)
          ⟨ready, (each q (List.mem_cons_of_mem _ member)).1, there, lives, numbers⟩ move1 ne
        have now := money' q member
        rw [same.2.1, same.2.2.2.1] at now
        omega
    · obtain ⟨roomRest, same⟩ := facts room
      intro q member
      rcases List.mem_cons.mp member with first | member
      · subst first
        rw [headGain]
        exact paid.gain
      · rw [gains' roomRest q member]
        exact same q member
    · obtain ⟨roomRest, same⟩ := facts room
      have kept : rest.map (gainKept c1 mkt) = rest.map (gainKept c mkt) := List.map_congr_left fun q member => by
        unfold gainKept
        rw [(restSame q member).1]
      have now := owed' roomRest
      rw [kept, List.map_congr_left same] at now
      have mine := paid.owed
      have gain := paid.gain
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The wind-down, if the market still needs one: it changes no money and no price, and it lets `p` be settled. -/
theorem windsDown {c : Chain} {pid dex vault mkt p : Pubkey} (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Numbers c pid dex) (is : MarketOf c pid dex mkt)
    (state : (marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
      (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat))
    (isP : PortfolioOf c pid dex p)
    (others : ∀ l ∈ positions c p, l.market ≠ mkt →
      (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
      ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))) :
    ∃ n c1, n ≤ 1 ∧ (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'') ∧
      Ready c1 pid dex vault ∧ MarketOf c1 pid dex mkt ∧ (marketAt c1 mkt).status = STATUS_WINDDOWN ∧
      DexOf c1 pid dex ∧ (c1.acctOrEmpty dex).lamports ≠ 0 ∧ Numbers c1 pid dex ∧ PortfolioOf c1 pid dex p ∧
      Settles c1 p ∧ Headline.money c1 p = Headline.money c p ∧ lossNow c1 p = lossNow c p ∧
      gainNow c1 mkt p = gainNow c mkt p ∧ (NoGainCut c mkt [p] → NoGainCut c1 mkt [p]) ∧
      lockAtRisk c1 p ≤ lockAtRisk c p := by
  rcases state with winding | ⟨active, stale⟩
  · refine ⟨0, c, by omega, fun m c'' next => (Nat.zero_add m).symm ▸ next, ready, is, winding, there, lives, numbers,
      isP, fun l inside => ?_, rfl, rfl, rfl, id, Nat.le_refl _⟩
    by_cases here : l.market = mkt
    · exact .inl (here ▸ winding)
    · exact others l inside here
  obtain ⟨d, atC, atPid, nobody, ok, ready1, slot, is1, after, rest⟩ := windDown ready is active stale
  have apart : ∀ k, PortfolioOf c pid dex k → k ≠ mkt := fun k x e =>
    absurd (x.2.1.symm.trans (e ▸ is.2.1)) (by decide)
  have dexSame : d.after.acctOrEmpty dex = c.acctOrEmpty dex :=
    rest dex fun e => absurd (there.2.1.symm.trans (e ▸ is.2.1)) (by decide)
  have mine : d.after.acctOrEmpty p = c.acctOrEmpty p := rest p (apart p isP)
  have positionsSame : positions d.after p = positions c p := by
    unfold positions
    rw [mine]
  have price : ∀ k side, index (marketAt d.after k) side = index (marketAt c k) side := fun k side => by
    by_cases here : k = mkt
    · rw [here, after]
      rfl
    · unfold marketAt
      rw [rest k here]
  have owed : ∀ k, (marketAt d.after k).totalPosPnl = (marketAt c k).totalPosPnl := fun k => by
    by_cases here : k = mkt
    · rw [here, after]
    · unfold marketAt
      rw [rest k here]
  have numbers1 : Numbers d.after pid dex := fun k x => by
    by_cases eq : k = mkt
    · subst eq
      rw [after]
      exact numbers k is
    · have same := rest k eq
      have old : MarketOf c pid dex k := by
        unfold MarketOf marketAt at x ⊢
        rwa [same] at x
      unfold marketAt
      rw [same]
      exact numbers k old
  refine ⟨1, d.after, Nat.le_refl _, fun m c'' next => ?_, ready1, is1, by rw [after], ?_, dexSame ▸ lives,
    numbers1, ?_,
    fun l inside => ?_, ?_, lossNow_same positionsSame fun l _ => price _ _, ?_, fun fits => ?_, ?_⟩
  rotate_right
  · refine lockAtRisk_mono positionsSame (by unfold portfolioAt; rw [mine]) fun l _ => ⟨price _ _, fun ⟨on, young⟩ =>
      ?_⟩
    have here : l.market ≠ mkt := fun e => by
      rw [e, after] at on
      exact absurd (show STATUS_WINDDOWN = STATUS_ACTIVE from on) (by decide)
    have marketSame : marketAt d.after l.market = marketAt c l.market := by
      unfold marketAt
      rw [rest _ here]
    rw [marketSame] at on young ⊢
    refine ⟨⟨on, ?_⟩, rfl, rfl, rfl⟩
    unfold Young at young ⊢
    rwa [slot] at young
  · have step := of_call Percolator.Core.itself d
      nobody ok (atPid ▸ next)
    rw [atC, atPid] at step
    exact (Nat.add_comm m 1) ▸ step
  · unfold DexOf
    rw [dexSame]
    exact there
  · unfold PortfolioOf portfolioAt at isP ⊢
    rwa [mine]
  · rw [positionsSame] at inside
    by_cases here : l.market = mkt
    · exact .inl (by rw [here, after])
    have marketSame : marketAt d.after l.market = marketAt c l.market := by
      unfold marketAt
      rw [rest _ here]
    rw [marketSame]
    rcases others l inside here with w | resolved | ⟨act, young⟩
    · exact .inl w
    · exact .inr (.inl resolved)
    · refine .inr (.inr ⟨act, ?_⟩)
      unfold Young at young ⊢
      rw [slot]
      exact young
  · unfold Headline.money portfolioAt
    rw [mine]
  · unfold gainNow
    rw [positionsSame]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    have result : Headline.result d.after l = Headline.result c l := by
      unfold Headline.result resultOf
      rw [price l.market l.side, owed]
    unfold Headline.booked
    rw [result]
  · have rise : rawRise d.after mkt p = rawRise c mkt p := by
      unfold rawRise
      rw [positionsSame]
      refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
      unfold rawResult
      rw [price]
    have was : (marketAt c mkt).totalPosPnl.toNat + (rawRise c mkt p + 0) ≤ most := fits
    change (marketAt d.after mkt).totalPosPnl.toNat + (rawRise d.after mkt p + 0) ≤ _
    rw [owed, rise]
    exact was

/-- **Nobody's money gets stuck**, with what each holder keeps, once the refresh and mode 0 are shown to keep the counts
    exact. At most one call now, which starts the wind-down, and the rest in the slot `later`. -/
theorem wayOut (keeps : KeepsCounts) (c : Chain) (pid dex mkt vault : Pubkey) (holders : List Pubkey)
    (sane : Sane c pid dex) (exact_ : ExactCounts c pid dex) (backed : VaultCovers c pid dex vault)
    (token : (c.acctOrEmpty vault).data.size = 165) (few : tokens c vault < most) (there : DexOf c pid dex)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) (is : MarketOf c pid dex mkt)
    (state : (marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
      (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat))
    (once : holders.Nodup) (each : ∀ p ∈ holders, PortfolioOf c pid dex p)
    (covered : ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ holders)
    (later : UInt64) (le : c.slot ≤ later) (gap : c.slot < later ∨ WoundDownBefore c mkt)
    (dated : (marketAt c mkt).status = STATUS_WINDDOWN → (marketAt c mkt).windDownSlot ≤ c.slot)
    (others : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market ≠ mkt →
      (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
      ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young { c with slot := later } (marketAt c l.market))) :
    ∃ first calls c₀ c', first ≤ 1 ∧ first + calls ≤ 2 + 3 * holders.length ∧ Unsigned pid c first c₀ ∧
      Unsigned pid { c₀ with slot := later } calls c' ∧ Ready c' pid dex vault ∧
      Kept { c with slot := later } c' pid dex ∧ MarketOf c' pid dex mkt ∧
      (marketAt c' mkt).status = STATUS_RESOLVED ∧
      (∀ p, PortfolioOf c' pid dex p → ∀ l ∈ positions c' p, l.market ≠ mkt) ∧
      (marketAt c' mkt).resolvedNum ≤ (marketAt c' mkt).resolvedDen ∧
      (NoGainCut c mkt holders →
        let owed := (marketAt c mkt).totalPosPnl.toNat + (holders.map (gainNow c mkt)).sum -
          (holders.map (gainKept c mkt)).sum
        (marketAt c' mkt).resolvedDen.toNat = owed ∧
        min (marketAt c mkt).realizedPool.toNat owed ≤ (marketAt c' mkt).resolvedNum.toNat) ∧
      (NoGainCut c mkt holders → ∀ p ∈ holders,
        Headline.money c p + gainNow c mkt p * (marketAt c' mkt).resolvedNum.toNat /
          (marketAt c' mkt).resolvedDen.toNat ≤ Headline.money c' p + lossNow c p + lockAtRisk c p) := by
  have lives := sane.2.2.2 dex (.inl ⟨rfl, there⟩)
  have numbers : Numbers c pid dex := fun _ is => numbered sane is
  have ready : Ready c pid dex vault := ⟨sane, exact_, backed, token, few, sizes⟩
  -- wind the market down, unless it winds down already
  have down : ∃ n c1, n ≤ 1 ∧ (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'') ∧
      Ready c1 pid dex vault ∧ MarketOf c1 pid dex mkt ∧ (marketAt c1 mkt).status = STATUS_WINDDOWN ∧
      DexOf c1 pid dex ∧ (c1.acctOrEmpty dex).lamports ≠ 0 ∧ Numbers c1 pid dex ∧
      (∀ k, PortfolioOf c1 pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ p, PortfolioOf c pid dex p → positions c1 p = positions c p) ∧
      (∀ k, k ≠ mkt → marketAt c1 k = marketAt c k) ∧ c1.slot = c.slot ∧ (marketAt c1 mkt).windDownSlot < later ∧
      (∀ p, PortfolioOf c pid dex p → Headline.money c1 p = Headline.money c p ∧ lossNow c1 p = lossNow c p ∧
        gainNow c1 mkt p = gainNow c mkt p ∧ rawRise c1 mkt p = rawRise c mkt p ∧
        gainKept c1 mkt p = gainKept c mkt p) ∧
      (∀ p, PortfolioOf c pid dex p → portfolioAt c1 p = portfolioAt c p) ∧
      (∀ k side, index (marketAt c1 k) side = index (marketAt c k) side) ∧
      (marketAt c1 mkt).totalPosPnl = (marketAt c mkt).totalPosPnl ∧
      (marketAt c1 mkt).realizedPool = (marketAt c mkt).realizedPool ∧ Kept c c1 pid dex := by
    rcases state with winding | ⟨active, stale⟩
    · have before : (marketAt c mkt).windDownSlot < later := by
        rcases gap with next | ⟨-, was⟩
        · exact UInt64.lt_of_le_of_lt (dated winding) next
        · exact UInt64.lt_of_lt_of_le was le
      exact ⟨0, c, by omega, fun m c'' next => (Nat.zero_add m).symm ▸ next, ready, is, winding, there, lives,
        numbers, fun _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, before,
        fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, .refl ..⟩
    obtain ⟨d, atC, atPid, nobody, ok, ready1, slot, is1, after, rest⟩ := windDown ready is active stale
    have dexSame : d.after.acctOrEmpty dex = c.acctOrEmpty dex :=
      rest dex fun e => absurd (there.2.1.symm.trans (e ▸ is.2.1)) (by decide)
    have portfolioSame : ∀ k, PortfolioOf d.after pid dex k ∨ PortfolioOf c pid dex k →
        d.after.acctOrEmpty k = c.acctOrEmpty k := fun k x => rest k fun e => by
      subst e
      rcases x with x | x
      · exact absurd (x.2.1.symm.trans is1.2.1) (by decide)
      · exact absurd (x.2.1.symm.trans is.2.1) (by decide)
    have portfolios : ∀ k, PortfolioOf d.after pid dex k ↔ PortfolioOf c pid dex k := fun k => by
      refine ⟨fun x => ?_, fun x => ?_⟩
      · have eq := portfolioSame k (.inl x)
        unfold PortfolioOf portfolioAt at x ⊢
        rwa [eq] at x
      · have eq := portfolioSame k (.inr x)
        unfold PortfolioOf portfolioAt at x ⊢
        rwa [eq]
    have positionsSame : ∀ p, PortfolioOf c pid dex p → positions d.after p = positions c p := fun p x => by
      unfold positions
      rw [portfolioSame p (.inr x)]
    have numbers1 : Numbers d.after pid dex := fun k x => by
      by_cases eq : k = mkt
      · subst eq
        rw [after]
        exact numbers k is
      · have same := rest k eq
        have old : MarketOf c pid dex k := by
          unfold MarketOf marketAt at x ⊢
          rwa [same] at x
        unfold marketAt
        rw [same]
        exact numbers k old
    -- the wind-down changes no money and no price
    have price : ∀ k side, index (marketAt d.after k) side = index (marketAt c k) side := fun k side => by
      by_cases here : k = mkt
      · rw [here, after]
        rfl
      · unfold marketAt
        rw [rest k here]
    refine ⟨1, d.after, Nat.le_refl _, fun m c'' next => ?_, ready1, is1, by rw [after], ?_, dexSame ▸ lives, numbers1,
      portfolios, positionsSame, fun k ne => ?_, slot, ?_, fun p x => ?_,
      fun p x => by unfold portfolioAt; rw [portfolioSame p (.inr x)], fun k side => ?_, by rw [after], by rw [after],
      .of_mine (mine := [mkt]) slot (fun k no => rest k (by simpa using no))
        fun k m => .inl (List.mem_singleton.mp m ▸ ⟨is, is1⟩)⟩
    · have step := of_call Percolator.Core.itself d
        nobody ok (atPid ▸ next)
      rw [atC, atPid] at step
      exact (Nat.add_comm m 1) ▸ step
    · unfold DexOf
      rw [dexSame]
      exact there
    · unfold marketAt
      rw [rest k ne]
    · rw [after]
      rcases gap with next | ⟨winding, -⟩
      · exact next
      · exact absurd (active.symm.trans winding) (by decide)
    have owed : ∀ k, (marketAt d.after k).totalPosPnl = (marketAt c k).totalPosPnl := fun k => by
      by_cases here : k = mkt
      · rw [here, after]
      · unfold marketAt
        rw [rest k here]
    refine ⟨?_, lossNow_same (positionsSame p x) fun l _ => price _ _, ?_, ?_, by
      unfold gainKept
      rw [positionsSame p x]⟩
    · unfold Headline.money portfolioAt
      rw [portfolioSame p (.inr x)]
    · unfold gainNow
      rw [positionsSame p x]
      refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
      have idx := price l.market l.side
      have result : Headline.result d.after l = Headline.result c l := by
        unfold Headline.result resultOf
        rw [idx, owed]
      unfold Headline.booked
      rw [result]
    · unfold rawRise
      rw [positionsSame p x]
      refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
      unfold rawResult
      rw [price]
    · exact price k side
  obtain ⟨n0, c1, small0, path0, ready1, is1, winding1, there1, lives1, numbers1, portfolios1, positions1,
    markets1, slot1, date1, same1, header1, index1, owed1, pool1, stays1⟩ := down
  -- the later slot
  obtain ⟨e, shifted⟩ : ∃ e, e = { c1 with slot := later } := ⟨_, rfl⟩
  have readyE : Ready e pid dex vault := shifted ▸ ready1.later (slot1 ▸ le)
  have can1 : ∀ p ∈ holders, Settles e p := fun p member l inside => by
    have inside : l ∈ positions c p := by
      rw [← positions1 p (each p member), show positions c1 p = positions e p by rw [shifted]; rfl]
      exact inside
    have view : marketAt e l.market = marketAt c1 l.market := by
      rw [shifted]
      rfl
    by_cases here : l.market = mkt
    · exact .inl (by rw [view, here]; exact winding1)
    have same := markets1 _ here
    rw [view, same]
    rcases others p member l inside here with w | resolved | ⟨act, young⟩
    · exact .inl w
    · exact .inr (.inl resolved)
    · refine .inr (.inr ⟨act, ?_⟩)
      rw [shifted]
      exact young
  have stays0 : Kept { c with slot := later } e pid dex := by
    rw [shifted]
    exact ⟨rfl, stays1.market, stays1.portfolio, stays1.others, stays1.owner, stays1.legs⟩
  have there1 : DexOf e pid dex := by rw [shifted]; exact there1
  have lives1 : (e.acctOrEmpty dex).lamports ≠ 0 := by rw [shifted]; exact lives1
  have numbers1 : Numbers e pid dex := by rw [shifted]; exact numbers1
  have is1 : MarketOf e pid dex mkt := by rw [shifted]; exact is1
  have winding1 : (marketAt e mkt).status = STATUS_WINDDOWN := by rw [shifted]; exact winding1
  have date1 : (marketAt e mkt).windDownSlot < e.slot := by rw [shifted]; exact date1
  have portfolios1 : ∀ k, PortfolioOf e pid dex k ↔ PortfolioOf c pid dex k := by rw [shifted]; exact portfolios1
  have positions1 : ∀ p, PortfolioOf c pid dex p → positions e p = positions c p := by
    rw [shifted]; exact positions1
  have same1 : ∀ p, PortfolioOf c pid dex p → Headline.money e p = Headline.money c p ∧
      lossNow e p = lossNow c p ∧ gainNow e mkt p = gainNow c mkt p ∧ rawRise e mkt p = rawRise c mkt p ∧
      gainKept e mkt p = gainKept c mkt p := by rw [shifted]; exact same1
  have owed1 : (marketAt e mkt).totalPosPnl = (marketAt c mkt).totalPosPnl := by rw [shifted]; exact owed1
  have pool1 : (marketAt e mkt).realizedPool = (marketAt c mkt).realizedPool := by rw [shifted]; exact pool1
  have risk : ∀ p, PortfolioOf c pid dex p → lockAtRisk e p ≤ lockAtRisk c p := fun p x => by
    have header : portfolioAt e p = portfolioAt c p := by
      rw [← header1 p x, shifted]
      rfl
    refine lockAtRisk_mono (positions1 p x) header fun l _ => ?_
    have view : marketAt e l.market = marketAt c1 l.market := by
      rw [shifted]
      rfl
    refine ⟨by rw [view]; exact index1 _ _, fun ⟨on, young⟩ => ?_⟩
    have here : l.market ≠ mkt := fun h => by
      rw [h, winding1] at on
      exact absurd (show STATUS_WINDDOWN = STATUS_ACTIVE from on) (by decide)
    rw [view, markets1 _ here] at on young ⊢
    refine ⟨⟨on, ?_⟩, rfl, rfl, rfl⟩
    unfold Young at young ⊢
    refine ⟨young.1, Nat.le_trans ?_ young.2⟩
    rw [shifted]
    exact UInt64.le_iff_toNat_le.mp le
  -- close every holder's position
  obtain ⟨n1, c2, small1, path1, ready2, is2, winding2, portfolios2, date2, freed, untouched, money2, gains2,
    pool2, owed2⟩ :=
    release keeps holders once readyE there1 lives1 numbers1 is1 winding1
      fun p member => ⟨(portfolios1 p).mpr (each p member), can1 p member⟩
  have flat : ∀ p, PortfolioOf c2 pid dex p → ∀ l ∈ positions c2 p, l.market = mkt →
      l.side = SIDE_FLAT ∧ l.lockedMm = 0 := fun p x l inside here => by
    by_cases member : p ∈ holders
    · exact freed p member l inside here
    have x1 : PortfolioOf e pid dex p := (portfolios2.portfolio p).mp x
    have x0 : PortfolioOf c pid dex p := (portfolios1 p).mp x1
    have same : positions c2 p = positions c p := by
      rw [← positions1 p x0]
      unfold positions
      rw [untouched p member x1]
    exact absurd (covered p x0 ⟨l, same ▸ inside, here⟩) member
  have holdersCover : ∀ p, PortfolioOf c2 pid dex p → (∃ l ∈ positions c2 p, l.market = mkt) → p ∈ holders :=
    fun p x ⟨l, inside, here⟩ => by
      by_cases member : p ∈ holders
      · exact member
      have x1 : PortfolioOf e pid dex p := (portfolios2.portfolio p).mp x
      have x0 : PortfolioOf c pid dex p := (portfolios1 p).mp x1
      have same : positions c2 p = positions c p := by
        rw [← positions1 p x0]
        unfold positions
        rw [untouched p member x1]
      exact covered p x0 ⟨l, same ▸ inside, here⟩
  -- resolve, then every gain is claimed
  obtain ⟨d, atC, atPid, nobody, ok, ready3, is3, resolved, ratio, fixed, rest⟩ :=
    resolve ready2 is2 winding2 (by rw [date2, portfolios2.slot]; exact date1) holders holdersCover
      fun p x l inside here => (flat p x l inside here).1
  have portfolioSame : ∀ k, PortfolioOf d.after pid dex k → d.after.acctOrEmpty k = c2.acctOrEmpty k := fun k x =>
    rest k fun e => by
      subst e
      exact absurd (x.2.1.symm.trans is3.2.1) (by decide)
  have flat3 : ∀ p, PortfolioOf d.after pid dex p → (PortfolioOf c2 pid dex p ∧ positions d.after p = positions c2 p) :=
    fun p x => by
      have same := portfolioSame p x
      refine ⟨?_, by unfold positions; rw [same]⟩
      unfold PortfolioOf portfolioAt at x ⊢
      rwa [same] at x
  have isThen : ∀ p ∈ holders, PortfolioOf d.after pid dex p := fun p member => by
    have x2 : PortfolioOf c2 pid dex p := (portfolios2.portfolio p).mpr ((portfolios1 p).mpr (each p member))
    have same : d.after.acctOrEmpty p = c2.acctOrEmpty p :=
      rest p fun e => absurd (is2.2.1.symm.trans (e ▸ x2.2.1)) (by decide)
    unfold PortfolioOf portfolioAt at x2 ⊢
    rwa [same]
  obtain ⟨n2, c4, small2, path2, is4, resolved4, gone, num, den, paid, -, ready4, stays4⟩ :=
    claims holders ready3 is3 resolved
      (fun p x h => by
        obtain ⟨old, same⟩ := flat3 p x
        exact holdersCover p old (same ▸ h))
      (fun p x l inside here => by
        obtain ⟨old, same⟩ := flat3 p x
        exact flat p old l (same ▸ inside) here)
      once isThen
  have step := of_call Percolator.Core.itself d
    nobody ok (atPid ▸ path2)
  rw [atC, atPid] at step
  have roomed : NoGainCut c mkt holders → NoGainCut e mkt holders := fun room => by
    have all : (marketAt c mkt).totalPosPnl.toNat + (holders.map (rawRise c mkt)).sum ≤ most := room
    change (marketAt e mkt).totalPosPnl.toNat + (holders.map (rawRise e mkt)).sum ≤ most
    rw [owed1, List.map_congr_left fun q m => (same1 q (each q m)).2.2.2.1]
    exact all
  have stays3 : Kept c2 d.after pid dex :=
    .of_mine (mine := [mkt]) (atC ▸ slot_after d ok) (fun k no => rest k (by simpa using no))
      fun k m => .inl (List.mem_singleton.mp m ▸ ⟨is2, is3⟩)
  refine ⟨n0, n1 + (n2 + 1), c1, c4, small0, by omega, path0 0 c1 (.done c1), shifted ▸ path1 _ _ step, ready4,
    stays0.trans (portfolios2.trans (stays3.trans stays4)), is4, resolved4, gone,
    by rw [num, den]; exact ratio, fun room => ?_, fun room p member => ?_⟩
  · have now := owed2 (roomed room)
    have kept : holders.map (gainKept e mkt) = holders.map (gainKept c mkt) :=
      List.map_congr_left fun q m => (same1 q (each q m)).2.2.2.2
    have gains : holders.map (gainNow e mkt) = holders.map (gainNow c mkt) :=
      List.map_congr_left fun q m => (same1 q (each q m)).2.2.1
    rw [kept, gains, owed1] at now
    have den2 : (marketAt c4 mkt).resolvedDen.toNat = (marketAt c mkt).totalPosPnl.toNat +
        (holders.map (gainNow c mkt)).sum - (holders.map (gainKept c mkt)).sum := by
      rw [den, fixed.2]
      omega
    refine ⟨den2, ?_⟩
    have pool : (marketAt c mkt).realizedPool.toNat ≤ (marketAt c2 mkt).realizedPool.toNat := pool1 ▸ pool2
    rw [← den2, num, den, fixed.1, fixed.2, UInt64.min_def]
    split
    · next le => omega
    · exact Nat.min_le_right ..
  have isP := each p member
  have room1 := roomed room
  obtain ⟨portfolio3, -⟩ := flat3 p (isThen p member)
  have account : d.after.acctOrEmpty p = c2.acctOrEmpty p := portfolioSame p (isThen p member)
  have before : Headline.money d.after p = Headline.money c2 p := by
    unfold Headline.money portfolioAt
    rw [account]
  have gain : gainKept d.after mkt p = gainNow c mkt p := by
    have same : gainKept d.after mkt p = gainKept c2 mkt p := by
      unfold gainKept positions
      rw [account]
    rw [same, gains2 room1 p member, (same1 p isP).2.2.1]
  have low := money2 p member
  rw [(same1 p isP).1, (same1 p isP).2.1] at low
  have least := risk p isP
  rw [num, den, paid p member, before, gain]
  omega


/-- **My own way out** needs nobody: at most 3 calls. -/
theorem ownExit : OwnExit := by
  intro c pid dex mkt vault p sane exact_ backed _ token few there sizes is state isP others
  have lives := sane.2.2.2 dex (.inl ⟨rfl, there⟩)
  have numbers : Numbers c pid dex := fun _ is => numbered sane is
  have ready : Ready c pid dex vault := ⟨sane, exact_, backed, token, few, sizes⟩
  have down : ∃ n c1, n ≤ 1 ∧ (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'') ∧
      Ready c1 pid dex vault ∧ MarketOf c1 pid dex mkt ∧ (marketAt c1 mkt).status = STATUS_WINDDOWN ∧
      DexOf c1 pid dex ∧ (c1.acctOrEmpty dex).lamports ≠ 0 ∧ Numbers c1 pid dex ∧ PortfolioOf c1 pid dex p ∧
      Settles c1 p ∧ Headline.money c1 p = Headline.money c p ∧ lossNow c1 p = lossNow c p ∧
      gainNow c1 mkt p = gainNow c mkt p ∧ (NoGainCut c mkt [p] → NoGainCut c1 mkt [p]) ∧
      lockAtRisk c1 p ≤ lockAtRisk c p :=
    windsDown ready there lives numbers is state isP others
  obtain ⟨n0, c1, small0, path0, ready1, is1, winding1, there1, lives1, numbers1, isP1, can1, money, loss, gain,
      room, risk⟩ :=
    down
  obtain ⟨n1, c2, small1, path1, -, -, -, -, -, freed, -, low, kept, -, -⟩ :=
    release keepsCounts [p] (by simp) ready1 there1 lives1 numbers1 is1 winding1
      fun q m => List.mem_singleton.mp m ▸ ⟨isP1, can1⟩
  have mine := List.mem_singleton.mpr (rfl : p = p)
  refine ⟨n0 + n1, c2, by simp at small1; omega, path0 _ _ (path1 0 c2 (.done c2)), freed p mine, ?_, fun fits => ?_⟩
  · have := low p mine
    rw [money, loss] at this
    omega
  · rw [kept (room fits) p mine, gain]

/-- What the sentences about every history need of one: every operation is a step of a history (`OpsStep`), and every
    market of a history has one of the three statuses. -/
def Statuses : Prop := ∀ (dep : Deployment) (c : Chain), Reached Percolator.Core.program dep c →
  ∀ dex k, MarketOf c dep.progId dex k → (marketAt c k).status ≤ STATUS_RESOLVED

/-- In a history, a wind-down that has started is dated, not later than now. -/
def Dates : Prop := ∀ (dep : Deployment) (c : Chain), Reached Percolator.Core.program dep c →
  ∀ dex k, MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_WINDDOWN →
    (marketAt c k).windDownSlot ≤ c.slot

/-- Slots pass in a history. -/
theorem reached_later {dep : Deployment} {c : Chain} {later : UInt64}
    (reached : Reached Percolator.Core.program dep c) (le : c.slot ≤ later) :
    Reached Percolator.Core.program dep { c with slot := later } := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  exact ⟨entry, ne, c₀, _, fresh, Proofs.Never.path_append path
    (.time (c' := { c with slot := later }) (UInt64.le_iff_toNat_le.mp le) rfl (.nil _))⟩


/-- In a history, a market of a holder that is not active can be settled too. -/
theorem reachedSettles (statuses : Statuses) {dep : Deployment} {c : Chain} {dex vault mkt p : Pubkey}
    (reached : Reached Percolator.Core.program dep c) (ready : Ready c dep.progId dex vault)
    (isP : PortfolioOf c dep.progId dex p) (young : ∀ l ∈ positions c p, l.market ≠ mkt →
      (marketAt c l.market).status = STATUS_ACTIVE → Young c (marketAt c l.market)) :
    ∀ l ∈ positions c p, l.market ≠ mkt → (marketAt c l.market).status = STATUS_WINDDOWN ∨
      (marketAt c l.market).status = STATUS_RESOLVED ∨
      ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market)) := by
  intro l inside elsewhere
  have was : MarketOf c dep.progId dex l.market := ((ready.sane.2.1 p isP).2.2.2 l inside).1
  have three : ∀ x : UInt8, x ≤ STATUS_RESOLVED →
      x = STATUS_WINDDOWN ∨ x = STATUS_RESOLVED ∨ x = STATUS_ACTIVE := fun x small => by
    have low : x.toNat < 3 := Nat.lt_succ_of_le (UInt8.le_iff_toNat_le.mp small)
    rcases (show x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 by omega) with h | h | h
    · exact .inr (.inr (UInt8.toNat_inj.mp h))
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (.inl (UInt8.toNat_inj.mp h))
  rcases three _ (statuses dep c reached dex _ was) with winding | resolved | active
  · exact .inl winding
  · exact .inr (.inl resolved)
  · exact .inr (.inr ⟨active, young l inside elsewhere active⟩)

/-- **Nobody's money gets stuck**, in every history: the sentence of the exit page. -/
theorem nobodyStuckEver (ops : Proofs.Never.OpsStep) (statuses : Statuses) (dates : Dates) :
    Audit.Exit.NobodyStuckEver := by
  intro dep c dex mkt holders later ⟨reached, there, only, few, sizes, is, state⟩ ⟨once, each, covered⟩ le gap others
  have ready := reachedReady ops reached there only few sizes
  have others' : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market ≠ mkt → (marketAt c l.market).status =
      STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
      ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young { c with slot := later } (marketAt c l.market)) :=
    fun p held => reachedSettles statuses (reached_later reached le) (ready.later le) (each p held) (others p held)
  obtain ⟨first, calls, c₀, c', one, small, run, after, -, -, isM, resolved, gone, ratio, fixed, floor⟩ :=
    wayOut keepsCounts c dep.progId dex mkt _ holders ready.sane ready.exact ready.backed ready.token few there sizes
      is state once each covered later le gap (dates dep c reached dex mkt is) others'
  exact ⟨first, calls, c₀, c', one, small, run, after, ⟨isM, resolved, gone⟩,
    fun room => ⟨(fixed room).1, (fixed room).2, ratio, floor room⟩⟩

theorem ownExitEver (ops : Proofs.Never.OpsStep) (statuses : Statuses) : OwnExitEver := by
  intro dep c dex mkt p reached there vault only few sizes is state isP others
  have ready := reachedReady ops reached there only few sizes
  exact ownExit c dep.progId dex mkt vault p ready.sane ready.exact ready.backed rfl ready.token few there sizes is
    state isP (reachedSettles statuses reached ready isP others)

end Percolator.Core.Proofs.Exit
