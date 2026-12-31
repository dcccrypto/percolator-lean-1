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

/-! # The two portfolio calls for one owner, built from a chain: their accounts, data and the state they leave -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Exit Percolator.Core.Audit.PortfolioText ConstructiveChainAuto

/-- The markets of a portfolio, in ascending number. -/
def keysOf (c : Chain) (p : Pubkey) : List Pubkey :=
  ((positions c p).mergeSort (fun a b => decide (a.marketId.toNat ≤ b.marketId.toNat))).map (·.market)

def metasOf (c : Chain) (dex p : Pubkey) : List TxAccMeta :=
  ⟨dex, false⟩ :: writable p :: (keysOf c p).map writable

/-- What the two calls need of the chain and of the portfolio. -/
structure Holder (c : Chain) (pid dex vault p : Pubkey) : Prop where
  ready : Ready c pid dex vault
  is : PortfolioOf c pid dex p
  there : DexOf c pid dex
  lives : (c.acctOrEmpty dex).lamports ≠ 0
  numbered : ∀ k, MarketOf c pid dex k → (marketAt c k).marketId ≠ 0

namespace Holder
variable {c : Chain} {pid dex vault p : Pubkey}

theorem keys_perm (c : Chain) (p : Pubkey) : (keysOf c p).Perm ((positions c p).map (·.market)) :=
  (List.mergeSort_perm _ _).map _

theorem leg (h : Holder c pid dex vault p) {l : Rec.Leg} (m : l ∈ positions c p) :
    MarketOf c pid dex l.market ∧ l.marketId = (marketAt c l.market).marketId :=
  have all := ((h.ready.sane.2.1 p h.is).2.2.2 l m)
  ⟨all.1, all.2.1⟩

theorem once (h : Holder c pid dex vault p) : ((positions c p).map (·.marketId)).Nodup :=
  (h.ready.sane.2.1 p h.is).2.2.1

theorem mem_keys (_h : Holder c pid dex vault p) {k : Pubkey} (m : k ∈ keysOf c p) :
    ∃ l ∈ positions c p, l.market = k :=
  List.mem_map.mp ((keys_perm c p).mem_iff.mp m)

theorem rising (h : Holder c pid dex vault p) :
    ((keysOf c p).map fun k => (marketAt c k).marketId.toNat).Pairwise (· < ·) := by
  let le : Rec.Leg → Rec.Leg → Bool := fun a b => decide (a.marketId.toNat ≤ b.marketId.toNat)
  obtain ⟨sorted, made⟩ : ∃ s, s = (positions c p).mergeSort le := ⟨_, rfl⟩
  have perm : sorted.Perm (positions c p) := by
    rw [made]
    exact List.mergeSort_perm _ _
  have ordered : sorted.Pairwise (fun a b => le a b = true) := by
    rw [made]
    refine List.pairwise_mergeSort (le := le) (fun a b d x y => ?_) (fun a b => ?_) _
    · simp only [le, decide_eq_true_eq] at x y ⊢
      omega
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      omega
  have numbers : (sorted.map fun l : Rec.Leg => l.marketId).Nodup := by
    have was := h.once
    exact List.Perm.nodup (List.Perm.map (fun l : Rec.Leg => l.marketId) perm).symm was
  have apart : sorted.Pairwise (fun a b => a.marketId ≠ b.marketId) := List.pairwise_map.mp numbers
  have eq : (keysOf c p).map (fun k => (marketAt c k).marketId.toNat) = sorted.map (·.marketId.toNat) := by
    change (((positions c p).mergeSort le).map (·.market)).map _ = _
    rw [← made, List.map_map]
    refine List.map_congr_left fun l m => ?_
    change (marketAt c l.market).marketId.toNat = l.marketId.toNat
    rw [(h.leg (perm.mem_iff.mp m)).2]
  rw [eq]
  refine List.pairwise_map.mpr ((ordered.and apart).imp fun {a b} ⟨x, y⟩ => ?_)
  simp only [le, decide_eq_true_eq] at x
  exact Nat.lt_of_le_of_ne x fun same => y (UInt64.toNat_inj.mp same)

theorem nodup (h : Holder c pid dex vault p) : ((metasOf c dex p).map TxAccMeta.key).Nodup := by
  have keys : (metasOf c dex p).map TxAccMeta.key = dex :: p :: keysOf c p := by
    simp [metasOf, writable, List.map_map, Function.comp_def]
  rw [keys]
  have marketSize : ∀ k ∈ keysOf c p, (c.acctOrEmpty k).data.size = Rec.Market.size.toNat := fun k m => by
    obtain ⟨l, inside, rfl⟩ := h.mem_keys m
    exact (h.leg inside).1.2.1
  have keysOnce : (keysOf c p).Nodup := by
    refine List.Pairwise.of_map (fun k => (marketAt c k).marketId.toNat) (fun a b lt same => ?_) h.rising
    subst same
    exact Nat.lt_irrefl _ lt
  refine List.nodup_cons.mpr ⟨fun m => ?_, List.nodup_cons.mpr ⟨fun m => ?_, keysOnce⟩⟩
  · rcases List.mem_cons.mp m with eq | m
    · exact absurd (h.there.2.1.symm.trans (eq ▸ h.is.2.1)) (by decide)
    · exact absurd (h.there.2.1.symm.trans (marketSize dex m)) (by decide)
  · exact absurd (h.is.2.1.symm.trans (marketSize p m)) (by decide)

theorem fits (h : Holder c pid dex vault p) (ix : ByteArray) (small : ix.size ≤ 2) :
    AgaveTxBounds c (metasOf c dex p) [] ix := by
  have eight : (positions c p).length ≤ 8 := by
    unfold positions
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have length : (metasOf c dex p).length = (positions c p).length + 2 := by
    simp [metasOf, keysOf, List.length_mergeSort]
  exact LocalTxSetup.bounds (progId := pid)
    ⟨fun _ _ => h.ready.sizes _, by rw [length]; exact Nat.le_trans (Nat.add_le_add_right eight 2) (by decide),
      Nat.le_trans small (by decide), h.nodup⟩

def call (h : Holder c pid dex vault p) (op : UInt8) (ix : ByteArray) (small : ix.size ≤ 2)
    (long : (0 : UInt64).toNat < ix.size) (byte : byteArrayRead ix 0 = op) : Call op :=
  { c := c, pid := pid, sg := [], ix := ix, metas := metasOf c dex p, cpi := defaultCpiHandler, linked := [],
    returns := fun _ _ => none, enough := by simp [metasOf]; exact Nat.le_add_left _ _, fits := h.fits ix small,
    opcode := ⟨long, byte⟩, policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }

end Holder


/-- A call keeps the price of a market, and it can only start to wind it down. -/
def Calm (m m' : Rec.Market) : Prop :=
  m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.maxStaleness = m.maxStaleness ∧
  m'.marketId = m.marketId ∧ (m'.status = m.status ∨ m'.status = STATUS_WINDDOWN) ∧
  ∀ side, index m' side = index m side

/-- What a call for the portfolio `p` leaves to everybody else. -/
structure Move (c c' : Chain) (pid dex p : Pubkey) : Prop where
  slot : c'.slot = c.slot
  market : ∀ k, MarketOf c pid dex k → MarketOf c' pid dex k ∧ Calm (marketAt c k) (marketAt c' k)
  back : ∀ k, MarketOf c' pid dex k → MarketOf c pid dex k
  portfolio : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k
  others : ∀ q, q ≠ p → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q
  dexSame : c'.acctOrEmpty dex = c.acctOrEmpty dex
  /-- A market that is not active keeps its status and the slot of its wind-down. -/
  settled : ∀ k, MarketOf c pid dex k → (marketAt c k).status ≠ STATUS_ACTIVE →
    (marketAt c' k).status = (marketAt c k).status ∧ (marketAt c' k).windDownSlot = (marketAt c k).windDownSlot
  /-- The fee of a takeover and the largest price step of a market stay. -/
  rates : ∀ k, MarketOf c pid dex k →
    (marketAt c' k).liqFeeBps = (marketAt c k).liqFeeBps ∧ (marketAt c' k).maxMoveBps = (marketAt c k).maxMoveBps

theorem Calm.refl (m : Rec.Market) : Calm m m := ⟨rfl, rfl, rfl, rfl, .inl rfl, fun _ => rfl⟩

theorem Calm.trans {a b c : Rec.Market} (x : Calm a b) (y : Calm b c) : Calm a c := by
  obtain ⟨p1, t1, s1, i1, w1, k1⟩ := x
  obtain ⟨p2, t2, s2, i2, w2, k2⟩ := y
  refine ⟨p2.trans p1, t2.trans t1, s2.trans s1, i2.trans i1, ?_, fun side => (k2 side).trans (k1 side)⟩
  rcases w2 with same | down
  · rcases w1 with first | first
    · exact .inl (same.trans first)
    · exact .inr (same.trans first)
  · exact .inr down

theorem Move.refl (c : Chain) (pid dex p : Pubkey) : Move c c pid dex p :=
  ⟨rfl, fun _ is => ⟨is, Calm.refl _⟩, fun _ is => is, fun _ => Iff.rfl, fun _ _ _ => rfl, rfl,
    fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Move.trans {a b c : Chain} {pid dex p : Pubkey} (x : Move a b pid dex p) (y : Move b c pid dex p) :
    Move a c pid dex p := by
  refine ⟨y.slot.trans x.slot, fun k is => ?_, fun k is => x.back k (y.back k is),
    fun k => (y.portfolio k).trans (x.portfolio k), fun q ne is => ?_,
    y.dexSame.trans x.dexSame, fun k is over => ?_, fun k is =>
    ⟨(y.rates k (x.market k is).1).1.trans (x.rates k is).1,
      (y.rates k (x.market k is).1).2.trans (x.rates k is).2⟩⟩
  rotate_left 2
  · have first := x.settled k is over
    have then_ := y.settled k (x.market k is).1 (first.1 ▸ over)
    exact ⟨then_.1.trans first.1, then_.2.trans first.2⟩
  · obtain ⟨is1, calm1⟩ := x.market k is
    obtain ⟨is2, calm2⟩ := y.market k is1
    exact ⟨is2, calm1.trans calm2⟩
  · exact (y.others q ne ((x.portfolio q).mpr is)).trans (x.others q ne is)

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

/-! ### The call of a refresh, or of mode 0, for one portfolio -/

/-- What the refresh and mode 0 must show about the counts. -/
def KeepsCounts : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  ExactCounts r.c r.pid r.dex.key → ExactCounts r.after r.pid r.dex.key

/-- A flat position owes nothing, so it is never broke. -/
theorem flat_not_broke {op : UInt8} (r : Call op) {l : Rec.Leg} (flat : l.side = SIDE_FLAT) : ¬ r.Broke l := by
  intro broke
  have none : r.result l = 0 := ite_eq_left flat
  have loss : r.loss l = 0 := by
    unfold Call.loss
    rw [none]
    omega
  have debt : r.debt l = 0 := by
    unfold Call.debt
    rw [loss, Nat.zero_sub]
  unfold Call.Broke Call.missing at broke
  omega

/-- Which positions are broke does not depend on the call, only on the chain and the portfolio. -/
theorem broke_same {x y : UInt8} (a : Call x) (b : Call y) (c : a.c = b.c) (p : a.portfolio.key = b.portfolio.key)
    (l : Rec.Leg) : a.Broke l ↔ b.Broke l := by
  have header : a.h = b.h := by
    change Rec.Portfolio.readBytes (a.c.acctOrEmpty a.portfolio.key).data =
      Rec.Portfolio.readBytes (b.c.acctOrEmpty b.portfolio.key).data
    rw [c, p]
  have market : a.m = b.m := funext fun l => by unfold Call.m; rw [c]
  have mine : a.mine = b.mine := by unfold Call.mine; rw [c, p]
  have result : a.result = b.result := funext fun l => by unfold Call.result; rw [market]
  have gain : a.gain = b.gain := funext fun l => by unfold Call.gain; rw [result]
  have loss : a.loss = b.loss := funext fun l => by unfold Call.loss; rw [result]
  have left : a.left = b.left := funext fun l => by unfold Call.left; rw [loss]
  have kept : a.kept = b.kept := funext fun l => by unfold Call.kept; rw [left, market]
  have debt : a.debt = b.debt := funext fun l => by unfold Call.debt; rw [loss]
  have paid : a.paid = b.paid := funext fun l => by unfold Call.paid; rw [market, gain]
  have older : a.older = b.older := funext fun l => by unfold Call.older; rw [mine]
  have free : a.free = b.free := by unfold Call.free; rw [header, left, kept, paid, mine]
  unfold Call.Broke Call.missing
  rw [free, debt, older]

/-- What the calls for one portfolio leave. -/
def Legs (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p,
  (l.side = SIDE_FLAT → l.lockedMm = 0) ∧ (l.side ≠ SIDE_FLAT → l.entryK = index (marketAt c l.market) l.side)

/-- The state after a successful refresh or mode 0: still usable, and what `Move` and `Legs` say. -/
theorem moved_state {op : UInt8} (keeps : KeepsCounts) {c : Chain} {pid dex vault p : Pubkey}
    (h : Holder c pid dex vault p) (r : Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (atC : r.c = c) (atPid : r.pid = pid) (atDex : r.dex.key = dex) (atP : r.portfolio.key = p)
    (atKeys : r.markets.map (·.key) = keysOf c p) :
    Ready r.after pid dex vault ∧ Move c r.after pid dex p ∧ Legs r.after p := by
  subst atC atPid atDex atP
  have happ : r.Happened := ⟨ok, h.ready.sane⟩
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have sane := Proofs.PortfolioSane.sane_after which happ
  have market := fun k => Proofs.PortfolioSane.market_iff which happ k
  have portfolio := fun k => Proofs.PortfolioSane.portfolio_iff which happ k
  have keyMarket : ∀ k ∈ r.markets.map (·.key), MarketOf r.c r.pid r.dex.key k := fun k m => by
    obtain ⟨l, inside, rfl⟩ := h.mem_keys (atKeys ▸ m)
    exact (h.leg inside).1
  have out : ∀ k, k ≠ r.portfolio.key → k ∉ r.markets.map (·.key) →
      r.after.acctOrEmpty k = r.c.acctOrEmpty k := fun k a b =>
    r.after_of_onlyChanges ok only fun m => (List.mem_cons.mp m).elim a b
  have records : ∀ k ∈ r.portfolio.key :: r.markets.map (·.key),
      MarketOf r.c r.pid r.dex.key k ∨ PortfolioOf r.c r.pid r.dex.key k := fun k m => by
    rcases List.mem_cons.mp m with first | rest
    · exact .inr (first ▸ h.is)
    · exact .inl (keyMarket k rest)
  have once : (r.portfolio.key :: r.markets.map (·.key)).Nodup := by
    have all := h.nodup
    have keys : (metasOf r.c r.dex.key r.portfolio.key).map TxAccMeta.key =
        r.dex.key :: r.portfolio.key :: keysOf r.c r.portfolio.key := by
      simp [metasOf, writable, List.map_map, Function.comp_def]
    rw [keys] at all
    rw [atKeys]
    exact (List.nodup_cons.mp all).2
  have ready : Ready r.after r.pid r.dex.key vault := by
    have notVault : vault ∉ r.portfolio.key :: r.markets.map (·.key) := fun m => by
      have size := h.ready.token
      rcases records vault m with is | is
      · exact absurd (size.symm.trans is.2.1) (by decide)
      · exact absurd (size.symm.trans is.2.1) (by decide)
    refine h.ready.step once records (fun k no => out k (fun e => no (e ▸ List.mem_cons_self ..))
      (fun m => no (List.mem_cons_of_mem _ m))) (fun k m => ?_) sane (keeps r which happ h.ready.exact)
      (Proofs.PortfolioAgain.moneyIsThere r which happ r.dex.key vault notVault)
    rcases records k m with is | is
    · exact ((market k).mpr is).2.1.trans is.2.1.symm
    · exact ((portfolio k).mpr is).2.1.trans is.2.1.symm
  have rates : ∀ k, MarketOf r.c r.pid r.dex.key k →
      (marketAt r.after k).liqFeeBps = (marketAt r.c k).liqFeeBps ∧
      (marketAt r.after k).maxMoveBps = (marketAt r.c k).maxMoveBps := fun k is => by
    by_cases mine : k ∈ r.markets.map (·.key)
    · obtain ⟨l, inside, rfl⟩ := h.mem_keys (atKeys ▸ mine)
      by_cases goes : r.Goes l
      · have close : r.isClose := goes.elim (·.1) (·.1)
        have shape := (Proofs.PortfolioMoney.othersInTheMarket r close happ l inside goes).1
        unfold OnlyMoneyAndSides at shape
        exact ⟨congrArg (·.liqFeeBps) shape, congrArg (·.maxMoveBps) shape⟩
      · have money := ((Proofs.PortfolioThen.positionsStay r which happ).1 l inside
          (fun b => goes (.inl
            ⟨which.resolve_left fun refresh => Proofs.PortfolioMoney.brokeIsRefused r refresh happ l inside b, b⟩))
          (fun s => goes (.inr s))).1
        unfold OnlyMoneyMoved at money
        exact ⟨congrArg (·.liqFeeBps) money, congrArg (·.maxMoveBps) money⟩
    · have notP : k ≠ r.portfolio.key := fun e => absurd (is.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
      unfold marketAt
      rw [out k notP mine]
      exact ⟨rfl, rfl⟩
  have move : Move r.c r.after r.pid r.dex.key r.portfolio.key := by
    refine ⟨slot_after r ok, fun k is => ⟨(market k).mpr is, ?_⟩, fun k => (market k).mp,
      portfolio, fun q ne is => ?_, ?_, fun k is over => ?_, rates⟩
    rotate_left 3
    · by_cases mine : k ∈ r.markets.map (·.key)
      · obtain ⟨l, inside, rfl⟩ := h.mem_keys (atKeys ▸ mine)
        by_cases goes : r.Goes l
        · have close : r.isClose := goes.elim (·.1) (·.1)
          obtain ⟨-, -, status, date, -⟩ := Proofs.PortfolioMoney.othersInTheMarket r close happ l inside goes
          have young : (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l)) :=
            goes.elim (fun broke => Proofs.PortfolioMoney.closedAtAYoungPrice r close happ l inside broke.2)
              (fun spent => .inr ⟨spent.2.1.2.2.2.2.1, spent.2.1.2.2.2.2.2⟩)
          have winding : (r.m l).status = STATUS_WINDDOWN := young.resolve_right fun a => over a.1
          exact ⟨status.elim id fun down => down.trans winding.symm,
            date.trans (ite_eq_right fun ⟨active, _⟩ => over active)⟩
        · have money := ((Proofs.PortfolioThen.positionsStay r which happ).1 l inside
            (fun b => goes (.inl
              ⟨which.resolve_left fun refresh => Proofs.PortfolioMoney.brokeIsRefused r refresh happ l inside b, b⟩))
            (fun s => goes (.inr s))).1
          exact ⟨congrArg (·.status) money, congrArg (·.windDownSlot) money⟩
      · have notP : k ≠ r.portfolio.key := fun e => absurd (is.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
        unfold marketAt
        rw [out k notP mine]
        exact ⟨rfl, rfl⟩
    · have notP : k ≠ r.portfolio.key := fun e =>
        absurd (is.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
      by_cases mine : k ∈ r.markets.map (·.key)
      · obtain ⟨l, inside, rfl⟩ := h.mem_keys (atKeys ▸ mine)
        by_cases goes : r.Goes l
        · have close : r.isClose := goes.elim (·.1) (·.1)
          obtain ⟨moneyAndSides, -, status, -⟩ :=
            Proofs.PortfolioMoney.othersInTheMarket r close happ l inside goes
          unfold OnlyMoneyAndSides at moneyAndSides
          exact ⟨congrArg (·.markPrice) moneyAndSides, congrArg (·.lastOracleSlot) moneyAndSides,
            congrArg (·.maxStaleness) moneyAndSides, congrArg (·.marketId) moneyAndSides, status, fun side => by
              unfold index
              rw [show (marketAt r.after l.market).kLong = (r.m l).kLong from congrArg (·.kLong) moneyAndSides,
                show (marketAt r.after l.market).kShort = (r.m l).kShort from congrArg (·.kShort) moneyAndSides]
              rfl⟩
        · have money := ((Proofs.PortfolioThen.positionsStay r which happ).1 l inside
            (fun b => goes (.inl
              ⟨which.resolve_left fun refresh => Proofs.PortfolioMoney.brokeIsRefused r refresh happ l inside b, b⟩))
            (fun s => goes (.inr s))).1
          unfold OnlyMoneyMoved at money
          exact ⟨congrArg (·.markPrice) money, congrArg (·.lastOracleSlot) money,
            congrArg (·.maxStaleness) money, congrArg (·.marketId) money, .inl (congrArg (·.status) money),
            fun side => by
              unfold index
              rw [show (marketAt r.after l.market).kLong = (r.m l).kLong from congrArg (·.kLong) money,
                show (marketAt r.after l.market).kShort = (r.m l).kShort from congrArg (·.kShort) money]
              rfl⟩
      · have same : marketAt r.after k = marketAt r.c k := by
          unfold marketAt
          rw [out k notP mine]
        rw [same]
        exact Calm.refl _
    · refine out q ne fun m => ?_
      exact absurd (is.2.1.symm.trans (keyMarket q m).2.1) (by decide)
    · refine out _ (fun e => absurd (h.there.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)) fun m => ?_
      exact absurd (h.there.2.1.symm.trans (keyMarket _ m).2.1) (by decide)
  refine ⟨ready, move, fun l' inside => ?_⟩
  have isAfter : PortfolioOf r.after r.pid r.dex.key r.portfolio.key := (portfolio _).mpr h.is
  have onceAfter := (sane.2.1 _ isAfter).2.2.1
  refine ⟨fun flat => ?_, fun open_ => ?_⟩
  · obtain ⟨l, mine, number, locked⟩ := (Proofs.PortfolioThen.locksAreSeparate r which happ).1 l' inside
    obtain ⟨l2, mine2, number2, sound, stays, unspent⟩ :=
      (Proofs.PortfolioThen.positionsStay r which happ).2 l' inside
    obtain ⟨l3, inside3, made⟩ :=
      ((Proofs.PortfolioThen.positionsStay r which happ).1 l2 mine2 sound unspent).2 stays
    have eq3 : l3 = l' := same_leg onceAfter inside3 inside (by rw [made]; exact number2)
    have eq2 : l2 = l := same_leg h.once mine2 mine (number2.trans number.symm)
    have side : l.side = SIDE_FLAT := by
      rw [← eq2, ← flat, ← eq3, made]
    have basis : l.rawBasis = 0 := ((h.ready.sane.2.1 _ h.is).2.2.2 l mine).2.2.2.2.1.mp side
    have zero : mm l (r.m l) = 0 := ite_eq_left basis
    have kept : r.kept l = 0 := by
      unfold Call.kept
      rw [zero, Nat.min_zero]
    have lacks : r.lacks l = 0 := by
      unfold Call.lacks
      rw [zero, Nat.zero_sub]
    rw [kept, lacks, Nat.zero_min] at locked
    exact UInt64.toNat_inj.mp locked
  · exact ((Proofs.PortfolioThen.upToDateAfterwards r which happ).1 l' inside open_).1


theorem keepsCounts : KeepsCounts := fun r which h was => Proofs.Exact.portfolio_keeps r which h was

/-- A state of a history has what the way out needs of a chain. -/
theorem reachedReady (ops : Proofs.Never.OpsStep) {dep : Deployment} {c : Chain} {dex : Pubkey}
    (reached : Reached Percolator.Core.program dep c) (there : DexOf c dep.progId dex)
    (only : OnlyItSigns dep (dexAt c dex).vaultPda) (few : tokens c (dexAt c dex).vaultPda < most)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    Ready c dep.progId dex (dexAt c dex).vaultPda := by
  obtain ⟨sane, usable⟩ := Proofs.HistoryMoneyAll.staysSane ops dep c dex reached there
  obtain ⟨ready, backed⟩ := usable only
  exact ⟨sane, Proofs.Exact.reached_exact_of ops reached dex, backed, ready.1.2.1, few, sizes⟩

end Percolator.Core.Proofs.Exit
