import Percolator.Core.Proofs.DeadSide
import Percolator.Core.Proofs.ExitRelease
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.RowTables

/-!
# A market without contracts opens again: anybody can clear what is left in it

The sentence is `MarketOpensAgain` (`Audit/Exit.lean`). A position in such a market is worth no contract, so
`ClearPosition` may close it; a side on which nobody has a position has no units
(`DeadSide.nobody_left_of`). Each holder takes at most two calls: a refresh or Op 12, then a clearing.
`ExitRelease.lean` does the same for a market that winds down.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.DeadSideEnds
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Exit (Unsigned OthersAreYoung lossNow NoContracts UnitHolders Reopened WindsDown
  MarketOpensAgain)
open Percolator.Core.Audit.PortfolioText (Call)
open Percolator.Core.Proofs.Exit LeanSVM.Verify.ConstructiveChainAuto

/-- A position in a market without contracts is worth no contract, so `ClearPosition` may close it. -/
theorem worthless {l : Rec.Leg} {m : Rec.Market} (none : NoContracts m) (units : sideUnits l m ≠ 0) :
    contracts l m = 0 := by
  have zero : sideContracts l m = 0 := by
    unfold sideContracts
    split
    · exact none.2.1
    · exact none.2.2
  unfold contracts
  rw [zero, ite_eq_right fun le => units (UInt64.le_antisymm le (UInt64.zero_le))]
  simp

/-! ### One call -/

/-- A refresh or Op 12 leaves a market without contracts without contracts, and it winds down only
with an empty bankruptcy buffer. -/
theorem stays_or_winds {op : UInt8} (r : Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (mkt : Pubkey) (is : MarketOf r.c r.pid r.dex.key mkt) (none : NoContracts (marketAt r.c mkt)) :
    NoContracts (marketAt r.after mkt) ∨ WindsDown r.after mkt := by
  by_cases held : ∃ l ∈ r.mine, l.market = mkt
  rotate_left
  · have isP : PortfolioOf r.c r.pid r.dex.key r.portfolio.key :=
      (Proofs.PortfolioRan.wholePortfolio r which h).2.1
    have same : marketAt r.after mkt = marketAt r.c mkt := by
      unfold marketAt
      rcases Proofs.PortfolioSane.kinds which h mkt with eq | mine | same
      · exact absurd (is.2.1.symm.trans (eq ▸ isP.2.1)) (by decide)
      · exact absurd mine held
      · rw [same]
    exact .inl (same ▸ none)
  obtain ⟨l, inside, here⟩ := held
  have before : r.m l = marketAt r.c mkt := by
    unfold Call.m
    rw [here]
  by_cases goes : r.Goes l
  rotate_left
  · have money := ((Proofs.PortfolioThen.positionsStay r which h).1 l inside
      (fun b => goes (.inl
        ⟨which.resolve_left fun refresh => Proofs.PortfolioMoney.brokeIsRefused r refresh h l inside b, b⟩))
      (fun s => goes (.inr s))).1
    unfold OnlyMoneyMoved at money
    rw [before, here] at money
    refine .inl ⟨?_, ?_, ?_⟩
    · rw [money]
      exact none.1
    · rw [money]
      exact none.2.1
    · rw [money]
      exact none.2.2
  have close : r.isClose := goes.elim (·.1) (·.1)
  have all := Proofs.PortfolioMoney.othersInTheMarket r close h l inside goes
  dsimp only at all
  rw [before, here] at all
  obtain ⟨-, -, status, -, down, -, -, on, -⟩ := all
  by_cases winds : (marketAt r.after mkt).status = STATUS_WINDDOWN
  · refine .inr ⟨winds, ?_⟩
    rcases down.mp winds with was | empty
    · exact absurd (none.1.symm.trans was) (by decide)
    · exact empty
  · have active : (marketAt r.after mkt).status = STATUS_ACTIVE := (status.resolve_right winds).trans none.1
    obtain ⟨long, short⟩ := on active
    have zero : (if l.side = SIDE_LONG then (marketAt r.c mkt).oiLong else (marketAt r.c mkt).oiShort) = 0 := by
      split
      · exact none.2.1
      · exact none.2.2
    refine .inl ⟨active, UInt64.toNat_inj.mp (long.trans ?_), UInt64.toNat_inj.mp (short.trans ?_)⟩ <;>
      simp [zero]

/-- A settled position in a market without contracts can be cleared by anybody. -/
theorem clear_worthless {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) (legs : Legs c p)
    {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt) (open_ : l.side ≠ SIDE_FLAT) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Freed c' mkt p ∧ Headline.money c' p = Headline.money c p ∧
      NoContracts (marketAt c' mkt) := by
  have different : mkt ≠ p := fun e => absurd (is.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
  have nodup : ([writable mkt, writable p].map TxAccMeta.key).Nodup := by
    simp [writable, different]
  have fits : AgaveTxBounds c [writable mkt, writable p] [] ⟨#[IxOp.clearDeadLeg]⟩ :=
    LocalTxSetup.bounds (progId := pid) ⟨fun _ _ => h.ready.sizes _, by
      change 2 ≤ MAX_TX_ACCOUNTS
      decide, by
      change 1 ≤ PACKET_DATA_SIZE
      decide, nodup⟩
  have units : sideUnits l (marketAt c mkt) ≠ 0 := by
    have counted := h.ready.sane.1 [p] (by simp) (by simpa using h.is) mkt is
    have held : ∀ side, l.side = side → l.rawBasis.toNat ≤ heldIn c [p] mkt (Positions.units side) := by
      intro side same
      have le := Proofs.PortfolioMoney.le_sum (f := Positions.units side)
        (l := (positions c p).filter (·.market = mkt)) (List.mem_filter.mpr ⟨inside, decide_eq_true here⟩)
      unfold heldIn
      simpa [Positions.units, same] using le
    have sides := (h.ready.sane.2.1 p h.is).2.2.2 l inside
    have positive : l.rawBasis.toNat ≠ 0 := fun zero =>
      open_ (sides.2.2.2.2.1.mpr (UInt64.toNat_inj.mp zero))
    intro zero
    unfold sideUnits at zero
    rcases sides.2.2.2.1 with flat | long | short
    · exact open_ flat
    · rw [long] at zero
      have le := Nat.le_trans (held _ long) counted.1
      simp at zero
      rw [zero] at le
      exact positive (Nat.le_zero.mp le)
    · rw [short] at zero
      have le := Nat.le_trans (held _ short) counted.2.1
      simp [show (SIDE_SHORT == SIDE_LONG) = false by decide] at zero
      rw [zero] at le
      exact positive (Nat.le_zero.mp le)
  have entry : l.entryK = index (marketAt c mkt) l.side := here ▸ (legs l inside).2 open_
  let r : Audit.ClearPosition.Call :=
    { c := c, pid := pid, sg := [], ix := ⟨#[IxOp.clearDeadLeg]⟩, metas := [writable mkt, writable p],
      cpi := defaultCpiHandler, linked := [], returns := fun _ _ => Option.none, enough := Nat.le_refl _, fits := fits,
      opcode := by
        change (0 : UInt64).toNat < 1 ∧ byteArrayRead ⟨#[IxOp.clearDeadLeg]⟩ 0 = IxOp.clearDeadLeg
        decide,
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  have dexIs : r.dex = dex := h.is.2.2.2
  have saneNow : Sane r.c r.pid r.dex := dexIs ▸ h.ready.sane
  have w0 : metaIsWritable [writable mkt, writable p] mkt = true := by simp [metaIsWritable, writable]
  have w1 : metaIsWritable [writable mkt, writable p] p = true := by simp [metaIsWritable, writable]
  have ok : r.ok := Proofs.ClearPosition.itWorks r l vault rfl w0 w1 saneNow (dexIs ▸ h.ready.backed) (dexIs ▸ h.is)
    ⟨rfl, dexIs ▸ is, inside, here, open_, entry, .inr ⟨none.1, worthless none units⟩⟩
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
  have still : NoContracts (marketAt r.after mkt) := by
    have status : r.m'.status = r.m.status := (congrArg (·.status) shape :)
    have active : r.m.status = STATUS_ACTIVE := none.1
    have kept := others.2.2
    rw [ite_eq_right (show r.m.status ≠ STATUS_WINDDOWN by rw [active]; decide)] at kept
    refine ⟨status.trans active, ?_⟩
    change r.m'.oiLong = 0 ∧ r.m'.oiShort = 0
    have zeroLong : r.m.oiLong = 0 := none.2.1
    have zeroShort : r.m.oiShort = 0 := none.2.2
    split at kept
    · obtain ⟨long, -, short, -⟩ := kept
      exact ⟨UInt64.toNat_inj.mp ((Nat.add_zero _).symm.trans (long.trans (by rw [zeroLong]))), short.trans zeroShort⟩
    · obtain ⟨short, -, long, -⟩ := kept
      exact ⟨long.trans zeroLong, UInt64.toNat_inj.mp ((Nat.add_zero _).symm.trans (short.trans (by rw [zeroShort])))⟩
  refine ⟨r.after, fun m c'' next => ?_, ready, move, fun x member inMkt => ?_, mine, still⟩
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

/-- `settle`, which also says what its one call leaves of a market without contracts. -/
theorem settle_dead {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p) (can : Settles c p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Legs c' p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p + Audit.Exit.lockAtRisk
          c p ∧
      (NoContracts (marketAt c' mkt) ∨ WindsDown c' mkt) := by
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
    obtain ⟨ready, move, rest'⟩ := moved Proofs.Exit.keepsCounts h r1 (.inr rfl) ok rfl rfl rfl rfl
      (writableAll _ _ (by decide) (by decide) (by decide)).2.2 (.inr broke)
    exact ⟨r1.after, fun _ _ rest => of_call Percolator.Core.itself r1 rfl ok rest, ready, move, rest'.1, rest'.2.1,
      stays_or_winds r1 (.inr rfl) ⟨ok, h.ready.sane⟩ mkt is none⟩
  · have ok : r0.ok := by
      refine (works _ _ (by decide) (by decide) (by decide)).1 rfl fun l inside isBroke => ?_
      exact broke ⟨l, inside, (broke_same r0 r1 rfl rfl l).mp isBroke⟩
    obtain ⟨ready, move, rest'⟩ := moved Proofs.Exit.keepsCounts h r0 (.inl rfl) ok rfl rfl rfl rfl
      (writableAll _ _ (by decide) (by decide) (by decide)).2.2 (.inl rfl)
    exact ⟨r0.after, fun _ _ rest => of_call Percolator.Core.itself r0 rfl ok rest, ready, move, rest'.1, rest'.2.1,
      stays_or_winds r0 (.inl rfl) ⟨ok, h.ready.sane⟩ mkt is none⟩

/-! ### One holder, then all of them -/

/-- At most two calls for one holder. -/
theorem one_holder {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p) (can : Settles c p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p + Audit.Exit.lockAtRisk c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  obtain ⟨c1, path, ready1, move1, legs, money, state⟩ := settle_dead h can is none
  rcases state with none1 | down
  rotate_left
  · exact ⟨1, c1, by omega, fun m c'' next => (Nat.add_comm m 1) ▸ path m c'' next, ready1, move1, money, .inr down⟩
  by_cases still : ∃ l ∈ positions c1 p, l.market = mkt ∧ l.side ≠ SIDE_FLAT
  · obtain ⟨l, inside, here, open_⟩ := still
    obtain ⟨c2, path2, ready2, move2, freed, same, none2⟩ :=
      clear_worthless (h.move ready1 move1 h.is) (move1.market mkt is).1 none1 legs inside here open_
    refine ⟨2, c2, Nat.le_refl _, fun m c'' next => ?_, ready2, move1.trans move2, same ▸ money, .inl ⟨none2, freed⟩⟩
    exact (Nat.add_comm m 2) ▸ path (m + 1) c'' (path2 m c'' next)
  · refine ⟨1, c1, by omega, fun m c'' next => (Nat.add_comm m 1) ▸ path m c'' next, ready1, move1, money,
      .inl ⟨none1, fun l inside here => ?_⟩⟩
    have flat : l.side = SIDE_FLAT := Decidable.byContradiction fun open_ => still ⟨l, inside, here, open_⟩
    exact ⟨flat, (legs l inside).1 flat⟩

/-- The holders one after another, until the market winds down. -/
theorem reopen {pid dex vault mkt : Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
    MarketOf c pid dex mkt → NoContracts (marketAt c mkt) → Young c (marketAt c mkt) →
    (∀ p ∈ todo, PortfolioOf c pid dex p ∧ Settles c p) →
    ∃ n c', n ≤ 2 * todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ p ∈ todo, Headline.money c p ≤ Headline.money c' p + lossNow c p + Audit.Exit.lockAtRisk c p) ∧
      ((NoContracts (marketAt c' mkt) ∧ Young c' (marketAt c' mkt) ∧ ∀ p ∈ todo, Freed c' mkt p) ∨
        WindsDown c' mkt) := by
  intro todo
  induction todo with
  | nil =>
    intro c _ ready _ _ is none young _
    exact ⟨0, c, Nat.le_refl _, fun m c'' rest => (Nat.zero_add m).symm ▸ rest, ready, is, fun _ => Iff.rfl,
      fun _ _ _ => rfl, fun p x => absurd x List.not_mem_nil, .inl ⟨none, young, fun p x => absurd x List.not_mem_nil⟩⟩
  | cons p rest ih =>
    intro c once ready there lives is none young each
    have numbers : Numbers c pid dex := fun _ x => Percolator.DexSol.numbered ready.sane x
    obtain ⟨isP, can⟩ := each p (List.mem_cons_self ..)
    have h : Holder c pid dex vault p := ⟨ready, isP, there, lives, numbers⟩
    obtain ⟨n, c1, small, path, ready1, move1, money, state⟩ := one_holder h can is none
    have apart := List.nodup_cons.mp once
    obtain ⟨is1, calm⟩ := move1.market mkt is
    have untouched1 : ∀ q, q ≠ p → PortfolioOf c pid dex q →
        Headline.money c1 q = Headline.money c q ∧ lossNow c1 q = lossNow c q := fun q ne isQ => by
      have hq : Holder c pid dex vault q := ⟨ready, isQ, there, lives, numbers⟩
      refine ⟨?_, lossNow_same (move1.keeps hq ne).1 fun l inside => ?_⟩
      · unfold Headline.money portfolioAt
        rw [move1.others q ne isQ]
      · exact (move1.market _ (hq.leg inside).1).2.2.2.2.2.2 _
    rcases state with ⟨none1, freed⟩ | down
    rotate_left
    · refine ⟨n, c1, by simp only [List.length_cons]; omega, path, ready1, is1, move1.portfolio,
        fun q no isQ => move1.others q (fun e => no (e ▸ List.mem_cons_self ..)) isQ, fun q member => ?_,
        .inr down⟩
      by_cases eq : q = p
      · exact eq ▸ money
      · have same := untouched1 q eq (each q member).1
        rw [same.1]
        omega
    have h1 := h.move ready1 move1 isP
    have young1 : Young c1 (marketAt c1 mkt) := by
      unfold Young at young ⊢
      rw [calm.1, calm.2.1, calm.2.2.1, move1.slot]
      exact young
    have others : ∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ Settles c1 q := fun q member => by
      obtain ⟨isQ, canQ⟩ := each q (List.mem_cons_of_mem _ member)
      have hq : Holder c pid dex vault q := ⟨ready, isQ, there, lives, numbers⟩
      exact ⟨(move1.portfolio q).mpr isQ, (move1.keeps hq fun e => apart.1 (e ▸ member)).2 canQ⟩
    obtain ⟨n', c', small', path', ready', is', portfolios, untouched, money', last⟩ :=
      ih apart.2 ready1 h1.there h1.lives is1 none1 young1 others
    have headSame : c'.acctOrEmpty p = c1.acctOrEmpty p := untouched p apart.1 ((move1.portfolio p).mpr isP)
    refine ⟨n + n', c', by simp only [List.length_cons]; omega, fun m c'' next => ?_, ready', is',
      fun k => (portfolios k).trans (move1.portfolio k), fun q no isQ => ?_, fun q member => ?_, ?_⟩
    · exact (Nat.add_assoc n n' m).symm ▸ path (n' + m) c'' (path' m c'' next)
    · have ne : q ≠ p := fun e => no (e ▸ List.mem_cons_self ..)
      exact (untouched q (fun x => no (List.mem_cons_of_mem _ x)) ((move1.portfolio q).mpr isQ)).trans
        (move1.others q ne isQ)
    · rcases List.mem_cons.mp member with eq | inRest
      · subst eq
        have same : Headline.money c' q = Headline.money c1 q := by
          unfold Headline.money portfolioAt
          rw [headSame]
        rw [same]
        exact money
      · have ne : q ≠ p := fun e => apart.1 (e ▸ inRest)
        have same := untouched1 q ne (each q member).1
        have le := lockAtRisk_le (vault := vault) ⟨ready, (each q member).1, there, lives, numbers⟩ move1 ne
        have later := money' q inRest
        rw [same.1, same.2] at later
        omega
    · rcases last with ⟨none', young', freed'⟩ | down
      · refine .inl ⟨none', young', fun q member => ?_⟩
        rcases List.mem_cons.mp member with eq | inRest
        · subst eq
          intro l inside
          unfold positions at inside
          rw [headSame] at inside
          exact freed l inside
        · exact freed' q inRest
      · exact .inr down

theorem marketOpensAgain : MarketOpensAgain := by
  intro dep c dex mkt holders reached there vault only few sizes is none young units others
  have ready := reachedReady Proofs.Never.opsStep reached there only few sizes
  have lives := ready.sane.2.2.2 dex (.inl ⟨rfl, there⟩)
  obtain ⟨once, each, covered⟩ := units
  have settles : ∀ p ∈ holders, PortfolioOf c dep.progId dex p ∧ Settles c p := fun p held => by
    refine ⟨each p held, fun l inside => ?_⟩
    by_cases here : l.market = mkt
    · rw [here]
      exact .inr (.inr ⟨none.1, young⟩)
    · exact reachedSettles (fun _ _ x => Proofs.Never.reached_statuses Proofs.MarketEach.marketOpSteps x) reached
        ready (each p held) (others p held) l inside here
  obtain ⟨n, c', small, path, ready', is', portfolios, untouched, money, last⟩ :=
    reopen holders once ready there lives is none young settles
  refine ⟨n, c', small, path 0 c' (.done c'), ?_, money⟩
  rcases last with ⟨none', young', freed⟩ | down
  rotate_left
  · exact .inr down
  have flat : ∀ p, PortfolioOf c' dep.progId dex p → ∀ l ∈ positions c' p, l.market = mkt → l.side = SIDE_FLAT := by
    intro p isP l inside here
    by_cases member : p ∈ holders
    · exact (freed p member l inside here).1
    have was := (portfolios p).mp isP
    unfold positions at inside
    rw [untouched p member was] at inside
    exact Decidable.byContradiction fun open_ => member (covered p was ⟨l, inside, here, open_⟩)
  have empty (side : UInt8) (open_ : SIDE_FLAT ≠ side) := DeadSide.nobody_left_of ready'.exact is' side
    fun p isP l inside here same => open_ ((flat p isP l inside here).symm.trans same)
  exact .inl ⟨none'.1, young', (empty SIDE_LONG (by decide)).1 rfl, (empty SIDE_SHORT (by decide)).2 rfl⟩

end Percolator.Core.Proofs.DeadSideEnds
