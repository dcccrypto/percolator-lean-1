import Percolator.Core.Audit.CloseThin
import Percolator.Core.Proofs.Holder
import Percolator.Core.Proofs.ThinLock
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.CoveredStays

/-! Proof of `CloseThinText.NoFreeRide` (`Audit/CloseThin.lean`). If Op 12 is allowed, that one call leaves no free
rider. Otherwise money is free: the refresh works and fills the locks. If it used up the free money, the portfolio is
up to date with nothing free, so Op 12 is allowed. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NoFreeRide
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Exit Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit.Headline Percolator.Core.Proofs.Exit

/-- What holds of a position that is not a free rider. -/
def AtStake (c : Chain) (k : Pubkey) (l : Rec.Leg) : Prop :=
  0 < l.posPnl ∨ (0 < l.lockedMm.toNat ∧ leastOf (marketAt c k) l ≤ l.lockedMm.toNat) ∨
  (marketAt c k).bankruptcyBuffer.toNat + l.lockedMm.toNat = 0

/-- No money is left free: what Op 12 asks. -/
def Short (r : Call IxOp.liquidate) : Prop := r.free ≤ PortfolioText.Call.sum r.debt r.mine

/-- What Op 12 asks does not depend on the opcode of the call: only on the chain and the portfolio. -/
private theorem same_money {a b : UInt8} (r1 : Call a) (r2 : Call b) (c : r1.c = r2.c)
    (p : r1.portfolio.key = r2.portfolio.key) :
    r1.free = r2.free ∧ PortfolioText.Call.sum r1.debt r1.mine = PortfolioText.Call.sum r2.debt r2.mine := by
  have mine : r1.mine = r2.mine := by unfold Call.mine; rw [c, p]
  have left : r1.left = r2.left := by funext l; unfold Call.left Call.loss Call.result Call.m; rw [c]
  have kept : r1.kept = r2.kept := by funext l; unfold Call.kept Call.m; rw [left, c]
  have paid : r1.paid = r2.paid := by funext l; unfold Call.paid Call.gain Call.result Call.m; rw [c]
  have debt : r1.debt = r2.debt := by funext l; unfold Call.debt Call.loss Call.result Call.m; rw [c]
  refine ⟨?_, by rw [debt, mine]⟩
  change (portfolioAt r1.c r1.portfolio.key).capital.toNat + _ =
    (portfolioAt r2.c r2.portfolio.key).capital.toNat + _
  rw [mine, left, kept, paid, c, p]

/-- My positions in other markets let the calls through. -/
def Open_ (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, l.side ≠ SIDE_FLAT →
  (marketAt c l.market).status = STATUS_WINDDOWN ∨
  ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))

private theorem same_number {ls : List Rec.Leg} (once : (ls.map (·.marketId)).Nodup) {a b : Rec.Leg}
    (ha : a ∈ ls) (hb : b ∈ ls) (same : a.marketId = b.marketId) : a = b := by
  induction ls with
  | nil => exact absurd ha List.not_mem_nil
  | cons x ls ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at once
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd same.symm (once.1 b hb')
    · exact absurd same (once.1 a ha')
    · exact ih once.2 ha' hb'

/-- The call of a holder, with what the two calls need. -/
private theorem ready {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8)
    (ix : ByteArray) (small : ix.size ≤ 2) (long : (0 : UInt64).toNat < ix.size) (byte : byteArrayRead ix 0 = op) :
    let r := h.call op ix small long byte
    PortfolioWorkable.Good r vault ∧ r.markets.map (·.key) = keysOf c p := by
  intro r
  have keys : r.markets.map (·.key) = keysOf c p := by
    change (((metasOf c dex p).drop 2).map _).map _ = _
    simp [metasOf, writable, List.map_map, Function.comp_def, Attempt.accountAt]
  have can : ∀ k, k = p ∨ k ∈ keysOf c p → metaIsWritable (metasOf c dex p) k = true := fun k is => by
    rcases is with rfl | is <;> simp [metaIsWritable, metasOf, writable, *]
  have perm : (r.markets.map (·.key)).Perm (r.mine.map (·.market)) := by
    rw [keys]
    exact Holder.keys_perm c p
  have up : (r.markets.map fun k => (marketAt r.c k.key).marketId.toNat).Pairwise (· < ·) := by
    have rising := h.rising
    rw [← keys, List.map_map] at rising
    exact rising
  have each : ∀ m ∈ r.markets, m.writable ∧ (marketAt r.c m.key).marketId ≠ 0 := by
    intro m inside
    have mine : m.key ∈ keysOf c p := keys ▸ List.mem_map_of_mem inside
    refine ⟨?_, ?_⟩
    · obtain ⟨am, -, rfl⟩ := List.mem_map.mp (show m ∈ (r.metas.drop _).map _ from inside)
      exact can am.key (.inr mine)
    · obtain ⟨l, inL, same⟩ := h.mem_keys mine
      exact h.numbered _ (same ▸ (h.leg inL).1)
  exact ⟨⟨⟨h.ready.sane, h.there, h.lives, h.is, can p (.inl rfl), perm, up, fun m mem => (each m mem).1,
    fun a m => (each a m).2⟩, h.ready.backed, h.ready.few⟩, keys⟩

/-- **If Op 12 is allowed, it leaves no free rider.** -/
private theorem closes {c : Chain} {pid dex vault p k : Pubkey} (h : Holder c pid dex vault p)
    (short : Short (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ (by decide) (by decide) (by decide)))
    (through : Open_ c p) (active : (marketAt c k).status = STATUS_ACTIVE)
    (young : Young c (marketAt c k)) :
    ∃ c', Unsigned pid c 1 c' ∧ ∀ l ∈ sided c' p, l.market = k → AtStake c' k l := by
  obtain ⟨g, -⟩ := ready h IxOp.liquidate ⟨#[IxOp.liquidate]⟩ (by decide) (by decide) (by decide)
  revert short g
  generalize made : h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ (by decide) (by decide) (by decide) = r
  intro short g
  have rc : r.c = c := by rw [← made]; rfl
  have rp : r.portfolio.key = p := by rw [← made]; rfl
  have mine : r.mine = positions c p := by unfold Call.mine; rw [rc, rp]
  have ok : r.ok := by
    refine PortfolioWorkable.close_works g (by rw [← made]; rfl) short fun l m broke => ?_
    have live : l.side ≠ SIDE_FLAT := fun flat => flat_not_broke r flat broke
    unfold Call.m
    rw [rc]
    exact through l (mine ▸ m) live
  have happ : r.Happened := ⟨ok, g.ready.sane⟩
  have isC : r.isClose := rfl
  have which : r.isRefresh ∨ r.isClose := .inr isC
  unfold Short at short
  have unsigned : Unsigned pid r.c 1 r.after := by
    have := of_call Percolator.Core.itself r (by rw [← made]; rfl) ok (.done r.after)
    rwa [show r.pid = pid by rw [← made]; rfl] at this
  refine ⟨r.after, rc ▸ unsigned, fun l' inside here => ?_⟩
  obtain ⟨inMine', live'⟩ := List.mem_filter.mp inside
  have inMine' : l' ∈ r.mine' := by unfold Call.mine'; rw [rp]; exact inMine'
  have live' : l'.side ≠ SIDE_FLAT := by simpa using live'
  have stay := PortfolioThen.positionsStay r which happ
  obtain ⟨l, inL, number, whole, notDone, unspent⟩ := stay.2 l' inMine'
  obtain ⟨money, keeps⟩ := stay.1 l inL whole unspent
  obtain ⟨l2, in2, made2⟩ := keeps notDone
  have saneAfter := PortfolioSane.sane_after which happ
  have isAfter := (PortfolioSane.portfolio_iff which happ _).mpr g.ready.pfl
  have once' : (r.mine'.map (·.marketId)).Nodup := (saneAfter.2.1 _ isAfter).2.2.1
  have eq : l2 = l' := same_number once' in2 inMine' (by rw [made2]; exact number)
  rw [eq] at made2
  have once : (r.mine.map (·.marketId)).Nodup := (g.ready.sane.2.1 _ g.ready.pfl).2.2.1
  have lock : l'.lockedMm.toNat = r.kept l := by
    obtain ⟨x, inX, same, value⟩ := (PortfolioThen.locksAreSeparate r which happ).1 l' inMine'
    rw [same_number once inX inL (same.trans number.symm)] at value
    have none : r.spare = 0 := by
      unfold Call.spare
      omega
    rw [value, none, Nat.zero_sub, Nat.min_zero, Nat.add_zero]
  have unpaid : l'.posPnl.toNat = r.gain l - r.paid l := by
    obtain ⟨x, inX, same, value⟩ := PortfolioThen.gainsPaidOrKept r which happ l' inMine'
    rw [same_number once inX inL (same.trans number.symm)] at value
    exact value
  have side : l.side ≠ SIDE_FLAT := by rw [made2] at live'; exact live'
  have market : l.market = k := by rw [made2] at here; exact here
  have nothing : r.missing l = 0 := by
    unfold Call.Broke at whole
    omega
  have at_k : r.m l = marketAt c k := by unfold Call.m; rw [rc, market]
  have after : OnlyMoneyMoved (r.m l) (marketAt r.after k) := market ▸ money
  unfold OnlyMoneyMoved at after
  have least : leastOf (marketAt r.after k) l' = r.least l := by
    unfold Call.least PortfolioText.leastOf contractsUp
    rw [after, made2]
    rfl
  have stays : (marketAt r.after k).bankruptcyBuffer.toNat + l'.lockedMm.toNat ≠ 0 ↔ r.MarketStays l := by
    unfold Call.MarketStays
    rw [lock, after]
  by_cases none : l'.posPnl = 0
  rotate_left
  · refine .inl (UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun zero => none ?_))
    exact UInt64.toNat_inj.mp zero
  have paid : r.gain l = r.paid l := by
    have zero : l'.posPnl.toNat = 0 := by rw [none]; rfl
    have le := PortfolioThen.paid_le_gain r l
    omega
  by_cases thin : r.kept l = 0 ∨ r.kept l < r.least l
  · refine .inr (.inr (Classical.byContradiction fun held => unspent ⟨isC, ⟨side, nothing, paid, thin, ?_, ?_⟩,
      stays.mp held⟩))
    · rw [at_k]; exact active
    · rw [at_k, rc]; exact young
  · refine .inr (.inl ?_)
    rw [lock, least]
    omega

/-- A refresh that leaves every lock full leaves no free rider. -/
private theorem full_locks {c : Chain} {pid dex vault p k : Pubkey} (h : Holder c pid dex vault p)
    (r : Call IxOp.refreshLeg) (ok : r.ok) (rc : r.c = c) (rp : r.portfolio.key = p) (rd : r.dex.key = dex)
    (rid : r.pid = pid) (enough : PortfolioText.Call.sum r.lacks r.mine ≤ r.spare) :
    ∀ l' ∈ sided r.after p, l'.market = k → AtStake r.after k l' := by
  intro l' inside here
  subst rc rp rd rid
  have happ : r.Happened := ⟨ok, h.ready.sane⟩
  have which : r.isRefresh ∨ r.isClose := .inl rfl
  obtain ⟨inMine', live'⟩ := List.mem_filter.mp inside
  have live' : l'.side ≠ SIDE_FLAT := by simpa using live'
  have stay := PortfolioThen.positionsStay r which happ
  obtain ⟨l, inL, number, whole, notDone, unspent⟩ := stay.2 l' inMine'
  obtain ⟨money, keeps⟩ := stay.1 l inL whole unspent
  obtain ⟨l2, in2, made2⟩ := keeps notDone
  have saneAfter := PortfolioSane.sane_after which happ
  have isAfter := (PortfolioSane.portfolio_iff which happ _).mpr h.is
  have once' : (r.mine'.map (·.marketId)).Nodup := (saneAfter.2.1 _ isAfter).2.2.1
  have eq : l2 = l' := same_number once' in2 inMine' (by rw [made2]; exact number)
  rw [eq] at made2
  have once : (r.mine.map (·.marketId)).Nodup := h.once
  have side : l.side ≠ SIDE_FLAT := by rw [made2] at live'; exact live'
  have market : l.market = k := by rw [made2] at here; exact here
  have lock : l'.lockedMm.toNat = mm l (r.m l) := by
    obtain ⟨x, inX, same, value⟩ := (PortfolioThen.locksAreSeparate r which happ).1 l' inMine'
    rw [same_number once inX inL (same.trans number.symm)] at value
    have one := Covered.with_one r.lacks (fun x => decide (x.marketId < l.marketId)) (x := l)
      (decide_eq_false (UInt64.lt_irrefl _)) inL
    have small : r.kept l ≤ mm l (r.m l) := Nat.min_le_right _ _
    unfold PortfolioText.Call.sum at value enough
    unfold Call.older at value
    have whole : r.lacks l = mm l (r.m l) - r.kept l := rfl
    omega
  have facts := (h.ready.sane.2.1 _ h.is).2.2.2 l inL
  have limits := (h.ready.sane.2.2.1 l.market facts.1).1
  obtain ⟨-, -, -, -, -, -, -, -, ⟨fee, -, least, -⟩, -⟩ := limits
  have held : l.rawBasis ≠ 0 := fun none => side (facts.2.2.2.2.1.mpr none)
  have positive : 0 < mm l (r.m l) := by
    change 0 < marginNeeded l (r.m l) (r.m l).mmBps
    unfold marginNeeded
    rw [ite_eq_right held]
    exact Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp least) (Nat.le_max_right _ _)
  have covered : PortfolioText.leastOf (r.m l) l ≤ mm l (r.m l) := by
    refine Nat.le_of_not_lt fun above => ?_
    exact Nat.lt_irrefl _ (Thin.thin_is_below_margin (r.m l) l _ (UInt64.le_iff_toNat_le.mp fee)
      (UInt64.lt_iff_toNat_lt.mp least) held (.inr above))
  have after : OnlyMoneyMoved (r.m l) (marketAt r.after k) := market ▸ money
  unfold OnlyMoneyMoved at after
  have same : leastOf (marketAt r.after k) l' = PortfolioText.leastOf (r.m l) l := by
    unfold PortfolioText.leastOf contractsUp
    rw [after, made2]
    rfl
  refine .inr (.inl ?_)
  rw [lock, same]
  exact ⟨positive, covered⟩

theorem noFreeRideOf (ops : Proofs.Never.OpsStep) : CloseThinText.NoFreeRide := by
  intro dep dex k p c reached there only few sizes isM isP active young through
  have held := reachedReady ops reached there only few sizes
  have h : Holder c dep.progId dex (dexAt c dex).vaultPda p :=
    ⟨held, isP, there, held.sane.2.2.2 dex (.inl ⟨rfl, there⟩), fun _ is => numbered held.sane is⟩
  by_cases short : Short (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ (by decide) (by decide) (by decide))
  · obtain ⟨c', path, stake⟩ := closes h short through active young
    exact ⟨1, c', by decide, path, stake⟩
  obtain ⟨g, keys⟩ := ready h IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ (by decide) (by decide) (by decide)
  revert g keys
  generalize made : h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ (by decide) (by decide) (by decide) = r
  intro g keys
  have money : PortfolioText.Call.sum r.debt r.mine < r.free := by
    have same := same_money (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ (by decide) (by decide) (by decide)) r
      (by rw [← made]; rfl) (by rw [← made]; rfl)
    refine Nat.lt_of_not_le fun no => short ?_
    unfold Short
    rw [same.1, same.2]
    exact no
  have rc : r.c = c := by rw [← made]; rfl
  have rp : r.portfolio.key = p := by rw [← made]; rfl
  have rd : r.dex.key = dex := by rw [← made]; rfl
  have rid : r.pid = dep.progId := by rw [← made]; rfl
  have ok : r.ok := by
    refine PortfolioWorkable.refresh_works g (by rw [← made]; rfl) fun l m broke => ?_
    have one := Covered.with_one r.debt (fun x => decide (x.marketId < l.marketId)) (x := l)
      (decide_eq_false (UInt64.lt_irrefl _)) m
    unfold Call.Broke Call.missing Call.older PortfolioText.Call.sum at broke
    unfold PortfolioText.Call.sum at money
    omega
  have first : Unsigned dep.progId c 1 r.after := by
    have := of_call Percolator.Core.itself r (by rw [← made]; rfl) ok (.done r.after)
    rwa [rc, rid] at this
  by_cases full : PortfolioText.Call.sum r.lacks r.mine ≤ r.spare
  · exact ⟨1, r.after, by decide, first, full_locks h r ok rc rp rd rid full⟩
  have happ : r.Happened := ⟨ok, g.ready.sane⟩
  obtain ⟨next, move, -⟩ := moved_state keepsCounts h r (.inl rfl) ok rc rid rd rp keys
  have thereAfter : DexOf r.after dep.progId dex := by
    unfold DexOf
    rw [move.dexSame]
    exact there
  have isAfter := (move.portfolio p).mpr isP
  have h' : Holder r.after dep.progId dex (dexAt c dex).vaultPda p :=
    ⟨next, isAfter, thereAfter, move.dexSame ▸ h.lives, fun _ is => numbered next.sane is⟩
  have nothing : r.h'.capital.toNat = 0 := by
    have rest := (PortfolioThen.locksAreSeparate r (.inl rfl) happ).2
    omega
  have up : UpToDate r.after p := rp ▸ PortfolioThen.upToDateAfterwards r (.inl rfl) happ
  have young' : ∀ m, MarketOf c dep.progId dex m → Young c (marketAt c m) → Young r.after (marketAt r.after m) := by
    intro m is was
    obtain ⟨price, slot, stale, -⟩ := (move.market m is).2
    unfold Young at was ⊢
    rw [price, slot, stale, move.slot]
    exact was
  have still : Open_ r.after p := by
    intro l' mem live
    have inMine' : l' ∈ r.mine' := by unfold Call.mine'; rw [rp]; exact mem
    have stay := PortfolioThen.positionsStay r (.inl rfl) happ
    obtain ⟨l, inL, number, whole, notDone, unspent⟩ := stay.2 l' inMine'
    obtain ⟨-, keeps⟩ := stay.1 l inL whole unspent
    obtain ⟨l2, in2, made2⟩ := keeps notDone
    have once' : (r.mine'.map (·.marketId)).Nodup := by
      have := (next.sane.2.1 _ isAfter).2.2.1
      unfold Call.mine'
      rwa [rp]
    have eq : l2 = l' := same_number once' in2 inMine' (by rw [made2]; exact number)
    rw [eq] at made2
    have inC : l ∈ positions c p := by
      unfold Call.mine at inL
      rwa [rc, rp] at inL
    have same : l'.market = l.market ∧ l'.side = l.side := by rw [made2]; exact ⟨rfl, rfl⟩
    have is := (h.leg inC).1
    rw [same.1]
    rcases through l inC (same.2 ▸ live) with down | ⟨on, was⟩
    · have over : (marketAt c l.market).status ≠ STATUS_ACTIVE := by rw [down]; decide
      exact .inl ((move.settled _ is over).1.trans down)
    · rcases (move.market _ is).2.2.2.2.2.1 with kept | down
      · exact .inr ⟨kept.trans on, young' _ is was⟩
      · exact .inl down
  have activeAfter : (marketAt r.after k).status = STATUS_ACTIVE := by
    by_cases mine : ∃ l ∈ r.mine, l.market = k
    · obtain ⟨l, inL, here⟩ := mine
      have unspent : ¬ r.Spent l := fun s => absurd s.1 (show IxOp.refreshLeg ≠ IxOp.liquidate by decide)
      have money := ((PortfolioThen.positionsStay r (.inl rfl) happ).1 l inL
        (Proofs.PortfolioMoney.brokeIsRefused r rfl happ l inL) unspent).1
      rw [here] at money
      rw [money]
      change (r.m l).status = STATUS_ACTIVE
      unfold Call.m
      rw [rc, here]
      exact active
    · have same : r.after.acctOrEmpty k = c.acctOrEmpty k := by
        have only := (Proofs.PortfolioRan.onlyTheseAccounts r (.inl rfl) ok).1
        rw [← rc]
        refine r.after_of_onlyChanges ok only fun m => ?_
        rcases List.mem_cons.mp m with first | listed
        · rw [rp] at first
          exact absurd (isM.2.1.symm.trans (first ▸ isP.2.1)) (by decide)
        · rw [keys] at listed
          obtain ⟨l, inC, here⟩ := h.mem_keys listed
          refine mine ⟨l, ?_, here⟩
          unfold Call.mine
          rwa [rc, rp]
      unfold marketAt at active ⊢
      rw [same]
      exact active
  have youngAfter : Young r.after (marketAt r.after k) := young' k isM young
  have short' : Short (h'.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ (by decide) (by decide) (by decide)) := by
    generalize made' : h'.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ (by decide) (by decide) (by decide) = r'
    unfold Short
    have rc' : r'.c = r.after := by rw [← made']; rfl
    have rp' : r'.portfolio.key = p := by rw [← made']; rfl
    have rd' : r'.dex.key = dex := by rw [← made']; rfl
    have rid' : r'.pid = dep.progId := by rw [← made']; rfl
    have saneNow : Sane r'.c r'.pid r'.dex.key := by rw [rc', rid', rd']; exact next.sane
    have isNow : PortfolioOf r'.c r'.pid r'.dex.key r'.portfolio.key := by rw [rc', rid', rd', rp']; exact isAfter
    have upNow : UpToDate r'.c r'.portfolio.key := by rw [rc', rp']; exact up
    have quiet := fun l (m : l ∈ r'.mine) => PortfolioAgain.quiet (r := r') saneNow isNow upNow m
    have none : r'.free = 0 := by
      have capital : r'.h.capital.toNat = 0 := by
        change (portfolioAt r'.c r'.portfolio.key).capital.toNat = 0
        rw [rc', rp']
        rw [← rp]
        exact nothing
      have empty : PortfolioText.Call.sum (fun l => r'.left l - r'.kept l + r'.paid l) r'.mine = 0 := by
        unfold PortfolioText.Call.sum
        refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun x m => ?_
        obtain ⟨l, mem, rfl⟩ := List.mem_map.mp m
        have q := quiet l mem
        unfold Call.left
        rw [q.loss, q.kept, q.paid]
        omega
      unfold Call.free
      omega
    omega
  obtain ⟨c', path, stake⟩ := closes h' short' still activeAfter youngAfter
  refine ⟨2, c', by decide, ?_, stake⟩
  have := of_call Percolator.Core.itself r (by rw [← made]; rfl) ok (rid ▸ path)
  rwa [rc, rid] at this

theorem noFreeRide : CloseThinText.NoFreeRide := noFreeRideOf Proofs.Never.opsStep

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.NoFreeRide."

end Percolator.Core.Proofs.NoFreeRide
