import Percolator.Core.Proofs.EverybodyOutDexWind

/-! # A whole DEX closes: one holder is settled

What the one call that settles a holder books, and what one ClearPosition leaves (percolator-lean#442). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOutDex
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exit
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Proofs.Exit (writable)
open Percolator.Core.Audit.Exact
open ConstructiveChainAuto

/-! ### Step 2: one holder is settled, and all their positions are closed

One refresh or Op 12, then one ClearPosition per open position, at most 8. -/

/-- The one call that settles `p`: a refresh, or Op 12 if a position is broke. (`Proofs.Exit.settle` makes it too, but
does not give it out.) -/
theorem refresh_call {c : Chain} {pid dex vault p : Pubkey} (h : Proofs.Exit.Holder c pid dex vault p)
    (can : Proofs.Exit.Settles c p) :
    ∃ (op : UInt8) (r : PortfolioText.Call op), (r.isRefresh ∨ r.isClose) ∧ r.ok ∧ r.sg = [] ∧ r.c = c ∧
      r.pid = pid ∧ r.dex.key = dex ∧ r.portfolio.key = p ∧ r.markets.map (·.key) = Proofs.Exit.keysOf c p ∧
      (r.isRefresh ∨ ∃ l ∈ r.mine, r.Broke l) := by
  have writableAll : ∀ (op : UInt8) (ix : ByteArray) (small : ix.size ≤ 2) (long : (0 : UInt64).toNat < ix.size)
      (byte : byteArrayRead ix 0 = op), let r := h.call op ix small long byte
      r.portfolio.writable ∧ (∀ m ∈ r.markets, m.writable ∧ (marketAt r.c m.key).marketId ≠ 0) ∧
      r.markets.map (·.key) = Proofs.Exit.keysOf c p := by
    intro op ix small long byte r
    have can_ : ∀ k, k = p ∨ k ∈ Proofs.Exit.keysOf c p → metaIsWritable (Proofs.Exit.metasOf c dex p) k = true :=
      fun k is => by
        rcases is with rfl | is <;> simp [metaIsWritable, Proofs.Exit.metasOf, writable, *]
    have keys : r.markets.map (·.key) = Proofs.Exit.keysOf c p := by
      change (((Proofs.Exit.metasOf c dex p).drop 2).map _).map _ = _
      simp [Proofs.Exit.metasOf, writable, List.map_map, Function.comp_def, Attempt.accountAt]
    refine ⟨can_ p (.inl rfl), fun m inside => ?_, keys⟩
    have mine : m.key ∈ Proofs.Exit.keysOf c p := keys ▸ List.mem_map_of_mem inside
    refine ⟨?_, ?_⟩
    · obtain ⟨am, -, rfl⟩ := List.mem_map.mp (show m ∈ (r.metas.drop _).map _ from inside)
      exact can_ am.key (.inr mine)
    · obtain ⟨l, inL, same⟩ := h.mem_keys mine
      exact h.numbered _ (same ▸ (h.leg inL).1)
  have works : ∀ (op : UInt8) (ix : ByteArray) (small : ix.size ≤ 2) (long : (0 : UInt64).toNat < ix.size)
      (byte : byteArrayRead ix 0 = op), let r := h.call op ix small long byte
      (ix = ⟨#[IxOp.refreshLeg]⟩ → (∀ l ∈ r.mine, ¬ r.Broke l) → r.ok) ∧
      (ix = ⟨#[IxOp.liquidate]⟩ → (∃ l ∈ r.mine, r.Broke l) → (∀ l ∈ r.mine, r.Broke l →
        (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Audit.Positions.Young r.c (r.m l))) →
        r.ok) := by
    intro op ix small long byte r
    obtain ⟨up, each, keys⟩ := writableAll op ix small long byte
    refine Proofs.PortfolioWorkable.oneOfThemWorks r vault h.ready.sane h.ready.backed h.ready.few h.there
      h.is ?_ ?_ up fun m mem => (each m mem).1
    · rw [keys]
      exact Proofs.Exit.Holder.keys_perm c p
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
      · have open_ : l.side ≠ SIDE_FLAT := fun flat => Proofs.Exit.flat_not_broke r1 flat isBroke
        exact absurd resolved (((h.ready.sane.2.1 p h.is).2.2.2 l inside).2.2.2.2.2.1 open_)
      · exact .inr active
    exact ⟨_, r1, .inr rfl, ok, rfl, rfl, rfl, rfl, rfl,
      (writableAll _ _ (by decide) (by decide) (by decide)).2.2, .inr broke⟩
  · have ok : r0.ok := by
      refine (works _ _ (by decide) (by decide) (by decide)).1 rfl fun l inside isBroke => ?_
      exact broke ⟨l, inside, (Proofs.Exit.broke_same r0 r1 rfl rfl l).mp isBroke⟩
    exact ⟨_, r0, .inl rfl, ok, rfl, rfl, rfl, rfl, rfl,
      (writableAll _ _ (by decide) (by decide) (by decide)).2.2, .inl rfl⟩

theorem sum_here (ls : List Rec.Leg) (mkt : Pubkey) (f : Rec.Leg → Nat) :
    ((ls.filter (·.market = mkt)).map f).sum = (ls.map fun l => if l.market = mkt then f l else 0).sum := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    by_cases here : a.market = mkt
    · simp [here, ih]
    · simp [here, ih]

theorem same_leg {ls : List Rec.Leg} (once : (ls.map (·.marketId)).Nodup) {a b : Rec.Leg}
    (ha : a ∈ ls) (hb : b ∈ ls) (same : a.marketId = b.marketId) : a = b := by
  induction ls with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at once
    rcases List.mem_cons.mp ha with first | inA
    · rcases List.mem_cons.mp hb with second | inB
      · exact first.trans second.symm
      · exact absurd (first ▸ same).symm (once.1 b inB)
    · rcases List.mem_cons.mp hb with second | inB
      · exact absurd (second ▸ same) (once.1 a inA)
      · exact ih once.2 inA inB

/-! #### The refresh books the gain in a resolved market too

As for a winding market, nothing is paid out: a refresh pays only in an active market. -/
theorem resolved_paid {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    {vault mkt : Pubkey} (h : Proofs.Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Proofs.Exit.keysOf r.c r.portfolio.key)
    (isM : MarketOf r.c r.pid r.dex.key mkt) (resolved : (marketAt r.c mkt).status = STATUS_RESOLVED) :
    gainKept r.after mkt r.portfolio.key = gainNow r.c mkt r.portfolio.key ∧
    (marketAt r.after mkt).totalPosPnl.toNat + gainKept r.c mkt r.portfolio.key =
      (marketAt r.c mkt).totalPosPnl.toNat + gainKept r.after mkt r.portfolio.key ∧
    (marketAt r.c mkt).realizedPool.toNat ≤ (marketAt r.after mkt).realizedPool.toNat := by
  have happ : r.Happened := ⟨ok, h.ready.sane⟩
  have out : ∀ k, k ≠ r.portfolio.key → k ∉ r.markets.map (·.key) →
      r.after.acctOrEmpty k = r.c.acctOrEmpty k := by
    obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
    exact fun k a b => r.after_of_onlyChanges ok only fun m => (List.mem_cons.mp m).elim a b
  obtain ⟨L, A, table⟩ := Proofs.PortfolioThen.table which happ
  have paid : ∀ mkt, MarketOf r.c r.pid r.dex.key mkt → (marketAt r.c mkt).status = STATUS_RESOLVED →
      gainKept r.after mkt r.portfolio.key = gainNow r.c mkt r.portfolio.key ∧
      (marketAt r.after mkt).totalPosPnl.toNat + gainKept r.c mkt r.portfolio.key =
        (marketAt r.c mkt).totalPosPnl.toNat + gainKept r.after mkt r.portfolio.key ∧
      (marketAt r.c mkt).realizedPool.toNat ≤ (marketAt r.after mkt).realizedPool.toNat := by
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
      have down : (r.m l).status = STATUS_RESOLVED := by
        change (marketAt r.c l.market).status = _
        rw [here]
        exact winding
      unfold PortfolioText.Call.paid Positions.payable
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
      have one := Proofs.Exit.one_here h.ready.sane isM h.is inside here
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
      refine ⟨gain, ?_, pool ▸ Nat.le_add_right ..⟩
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
      exact ⟨gain, by rw [same, gain, zero.1, zero.2], by rw [same]; exact Nat.le_refl _⟩
  exact paid mkt isM resolved

/-! #### What one ClearPosition leaves to the money and to the market -/

theorem clear_market (r : Audit.ClearPosition.Call) (happ : r.Happened) {vault : Pubkey}
    (h : Proofs.Exit.Holder r.c r.pid r.dex vault r.pfl.key) (isM : MarketOf r.c r.pid r.dex r.mkt.key) :
    Headline.money r.after r.pfl.key = Headline.money r.c r.pfl.key ∧
    (marketAt r.after r.mkt.key).status = (marketAt r.c r.mkt.key).status ∧
    (∀ side, index (marketAt r.after r.mkt.key) side = index (marketAt r.c r.mkt.key) side) ∧
    (marketAt r.after r.mkt.key).totalPosPnl = (marketAt r.c r.mkt.key).totalPosPnl ∧
    (marketAt r.after r.mkt.key).realizedPool = (marketAt r.c r.mkt.key).realizedPool ∧
    (marketAt r.after r.mkt.key).windDownSlot = (marketAt r.c r.mkt.key).windDownSlot := by
  obtain ⟨⟨l', only, money, others⟩, market', portfolio', -, -, rest, sane⟩ :=
    Proofs.ClearPosition.closesOnePosition r happ
  have booked := Proofs.ClearPosition.moneyIsThere r happ
  have shape := others.1
  change r.m' = _ at shape
  have m' : marketAt r.after r.mkt.key = r.m' := rfl
  have m : marketAt r.c r.mkt.key = r.m := rfl
  refine ⟨?_, ?_, fun side => ?_, ?_, ?_, ?_⟩
  rotate_left
  · rw [m', m]; exact (congrArg (·.status) shape :)
  · unfold index
    rw [m', m, show r.m'.kLong = r.m.kLong from (congrArg (·.kLong) shape :),
      show r.m'.kShort = r.m.kShort from (congrArg (·.kShort) shape :)]
  · rw [m', m]; exact (congrArg (·.totalPosPnl) shape :)
  · rw [m', m]; exact (congrArg (·.realizedPool) shape :)
  · rw [m', m]; exact (congrArg (·.windDownSlot) shape :)
  have ok := happ.1
  have outside : ∀ k ∉ [r.mkt.key, r.pfl.key], r.after.acctOrEmpty k = r.c.acctOrEmpty k := fun k no =>
    r.after_of_onlyChanges ok rest no
  have different : r.mkt.key ≠ r.pfl.key := fun e => absurd (isM.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
  have notVault : vault ∉ [r.mkt.key, r.pfl.key] := fun x => by
    have size := h.ready.token
    rcases List.mem_cons.mp x with first | x
    · exact absurd (size.symm.trans (first ▸ isM.2.1 : (r.c.acctOrEmpty vault).data.size = _)) (by decide)
    · exact absurd (size.symm.trans (List.mem_singleton.mp x ▸ h.is.2.1 :
        (r.c.acctOrEmpty vault).data.size = _)) (by decide)
  have books := (booked r.dex vault notVault).1
  have tokensSame : tokens r.after vault = tokens r.c vault := by
    unfold tokens
    rw [outside vault notVault]
  have isAfter : PortfolioOf r.after r.pid r.dex r.pfl.key := portfolio'
  have mktAfter : MarketOf r.after r.pid r.dex r.mkt.key := market'
  have market : owedBy r.after r.pid r.dex r.mkt.key = owedBy r.c r.pid r.dex r.mkt.key := by
    refine (ite_eq_left mktAfter).trans (Eq.trans ?_ (ite_eq_left isM).symm)
    change (marketAt r.after r.mkt.key).realizedPool.toNat + (marketAt r.after r.mkt.key).crossMarginBuffer.toNat +
      (marketAt r.after r.mkt.key).rewardAccrued.toNat + (marketAt r.after r.mkt.key).bankruptcyBuffer.toNat = _
    rw [m', m, show r.m'.realizedPool = r.m.realizedPool from (congrArg (·.realizedPool) shape :),
      show r.m'.crossMarginBuffer = r.m.crossMarginBuffer from (congrArg (·.crossMarginBuffer) shape :),
      show r.m'.rewardAccrued = r.m.rewardAccrued from (congrArg (·.rewardAccrued) shape :),
      show r.m'.bankruptcyBuffer = r.m.bankruptcyBuffer from (congrArg (·.bankruptcyBuffer) shape :)]
  have one : ∀ d : Chain, PortfolioOf d r.pid r.dex r.pfl.key →
      owedBy d r.pid r.dex r.pfl.key = Headline.money d r.pfl.key := fun d x =>
    (Booked.owedBy_portfolio x).trans (ite_eq_left rfl)
  simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at books
  have now := one r.after isAfter
  have was := one r.c h.is
  omega

/-! #### What one ClearPosition leaves to the positions -/

theorem clear_positions (r : Audit.ClearPosition.Call) (happ : r.Happened) {vault : Pubkey}
    (h : Proofs.Exit.Holder r.c r.pid r.dex vault r.pfl.key) (isM : MarketOf r.c r.pid r.dex r.mkt.key) :
    (∀ x ∈ positions r.after r.pfl.key, x.market ≠ r.mkt.key → x ∈ positions r.c r.pfl.key) ∧
    (∀ x ∈ positions r.after r.pfl.key, x.market = r.mkt.key → x.side = SIDE_FLAT ∧ x.lockedMm = 0) ∧
    ∀ m, MarketOf r.c r.pid r.dex m → gainKept r.after m r.pfl.key = gainKept r.c m r.pfl.key := by
  obtain ⟨⟨l', only, money, -⟩, market', portfolio', -, -, rest, sane⟩ :=
    Proofs.ClearPosition.closesOnePosition r happ
  have ok := happ.1
  have first : l' ∈ positions r.c r.pfl.key := only.2.2.1
  have its : l'.market = r.mkt.key := only.2.2.2.1
  have positive : ∀ x, x ∈ positions r.after r.pfl.key →
      (x ∈ positions r.c r.pfl.key ∧ x.marketId ≠ l'.marketId) ∨
        (x = { l' with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 } ∧
          0 < l'.posPnl) := fun x m => (money.2.2 x).mp m
  have old : ∀ x ∈ positions r.after r.pfl.key, x.market ≠ r.mkt.key → x ∈ positions r.c r.pfl.key := by
    intro x member other
    rcases positive x member with ⟨was, -⟩ | ⟨flat, -⟩
    · exact was
    · exact absurd (by rw [flat]; exact its) other
  have flat : ∀ x ∈ positions r.after r.pfl.key, x.market = r.mkt.key → x.side = SIDE_FLAT ∧ x.lockedMm = 0 := by
    intro x member here
    rcases positive x member with ⟨was, apart⟩ | ⟨flat, -⟩
    · exact absurd (by rw [(h.leg was).2, (h.leg first).2, here, its]) apart
    · rw [flat]; exact ⟨rfl, rfl⟩
  refine ⟨old, flat, fun m isOf => ?_⟩
  by_cases same : m = r.mkt.key
  · subst same
    have was : gainKept r.c r.mkt.key r.pfl.key = l'.posPnl.toNat := by
      unfold gainKept
      rw [Proofs.Exit.one_here h.ready.sane isM h.is first its]
      simp
    have mine : ∀ x ∈ positions r.after r.pfl.key, x.market = r.mkt.key →
        x = { l' with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 } ∧
          0 < l'.posPnl := fun x member here => by
      rcases positive x member with ⟨old_, apart⟩ | flat_
      · exact absurd (by rw [(h.leg old_).2, (h.leg first).2, here, its]) apart
      · exact flat_
    rw [was]
    unfold gainKept
    by_cases some : 0 < l'.posPnl
    · have made : { l' with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 } ∈
          positions r.after r.pfl.key := (money.2.2 _).mpr (.inr ⟨rfl, some⟩)
      rw [Proofs.Exit.one_here sane market' portfolio' made its]
      simp
    · have empty : (positions r.after r.pfl.key).filter (·.market = r.mkt.key) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x member => ?_
        simp only [decide_eq_true_eq]
        exact fun here => some (mine x member here).2
      have zero : l'.posPnl.toNat = 0 := by
        have small := fun lt => some (UInt64.lt_iff_toNat_lt.mpr lt)
        change ¬ 0 < l'.posPnl.toNat at small
        omega
      rw [empty, zero]
      rfl
  · have acct : r.after.acctOrEmpty m = r.c.acctOrEmpty m := by
      refine r.after_of_onlyChanges ok rest fun inside => ?_
      rcases List.mem_cons.mp inside with a | inside
      · exact same a
      · exact absurd (isOf.2.1.symm.trans (List.mem_singleton.mp inside ▸ h.is.2.1)) (by decide)
    have isNow : MarketOf r.after r.pid r.dex m := by
      unfold MarketOf marketAt
      rw [acct]
      exact isOf
    by_cases has : ∃ x ∈ positions r.c r.pfl.key, x.market = m
    · obtain ⟨x, member, at_⟩ := has
      have stays : x ∈ positions r.after r.pfl.key := by
        refine (money.2.2 x).mpr (.inl ⟨member, fun e => same ?_⟩)
        have eq : x = l' := same_leg (h.ready.sane.2.1 _ h.is).2.2.1 member first e
        rw [← at_, eq, its]
      unfold gainKept
      rw [Proofs.Exit.one_here h.ready.sane isOf h.is member at_,
        Proofs.Exit.one_here sane isNow portfolio' stays at_]
    · have none : (positions r.c r.pfl.key).filter (·.market = m) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x member => ?_
        simp only [decide_eq_true_eq]
        exact fun e => has ⟨x, member, e⟩
      have noneAfter : (positions r.after r.pfl.key).filter (·.market = m) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x member => ?_
        simp only [decide_eq_true_eq]
        exact fun e => has ⟨x, old x member (e ▸ same), e⟩
      unfold gainKept
      rw [none, noneAfter]

end Percolator.Core.Proofs.EverybodyOutDex

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.EverybodyOutDex."
