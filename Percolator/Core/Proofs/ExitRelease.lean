import Percolator.Core.Proofs.ExitForms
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

/-- A call keeps the price of a market, and it can only start to wind it down. -/
def Calm (m m' : Rec.Market) : Prop :=
  m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.maxStaleness = m.maxStaleness ∧
  (m'.marketId = m.marketId ∧ m'.maxMoveBps = m.maxMoveBps) ∧ (m'.status = m.status ∨ m'.status = STATUS_WINDDOWN) ∧
  ∀ side, index m' side = index m side

/-- What a call for the portfolio `p` leaves to everybody else. -/
structure Move (c c' : Chain) (pid dex p : Pubkey) : Prop where
  slot : c'.slot = c.slot
  market : ∀ k, MarketOf c pid dex k → MarketOf c' pid dex k ∧ Calm (marketAt c k) (marketAt c' k)
  back : ∀ k, MarketOf c' pid dex k → MarketOf c pid dex k
  portfolio : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k
  others : ∀ q, q ≠ p → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q
  dexSame : c'.acctOrEmpty dex = c.acctOrEmpty dex

theorem Calm.refl (m : Rec.Market) : Calm m m := ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, .inl rfl, fun _ => rfl⟩

theorem Calm.trans {a b c : Rec.Market} (x : Calm a b) (y : Calm b c) : Calm a c := by
  obtain ⟨p1, t1, s1, i1, w1, k1⟩ := x
  obtain ⟨p2, t2, s2, i2, w2, k2⟩ := y
  refine ⟨p2.trans p1, t2.trans t1, s2.trans s1, ⟨i2.1.trans i1.1, i2.2.trans i1.2⟩, ?_,
    fun side => (k2 side).trans (k1 side)⟩
  rcases w2 with same | down
  · rcases w1 with first | first
    · exact .inl (same.trans first)
    · exact .inr (same.trans first)
  · exact .inr down

/-- What a spent position can cost does not grow. -/
theorem Calm.step {c c' : Chain} {l : Rec.Leg} (slot : c'.slot = c.slot)
    (calm : Calm (marketAt c l.market) (marketAt c' l.market)) : spentStep c' l ≤ spentStep c l := by
  obtain ⟨price, time, stale, ⟨-, step⟩, status, -⟩ := calm
  by_cases now : (marketAt c' l.market).status = STATUS_ACTIVE ∧ Young c' (marketAt c' l.market)
  · have was : (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market) := by
      refine ⟨?_, ?_⟩
      · rcases status with same | down
        · exact same.symm.trans now.1
        · exact absurd (down.symm.trans now.1) (by decide)
      · have young := now.2
        unfold Young at young ⊢
        rwa [price, time, stale, slot] at young
    have most_ (d : Chain) (is : (marketAt d l.market).status = STATUS_ACTIVE ∧ Young d (marketAt d l.market)) :
        spentStep d l = l.rawBasis.toNat * (marketAt d l.market).markPrice.toNat / 10 ^ 6 *
          (marketAt d l.market).maxMoveBps.toNat / 10 ^ 4 := ite_eq_left is
    rw [most_ c' now, most_ c was, price, step]
    exact Nat.le_refl _
  · rw [show spentStep c' l = 0 from ite_eq_right now]
    exact Nat.zero_le _

/-- In a market that is not active nothing is spent. -/
theorem step_none {c : Chain} {l : Rec.Leg} (idle : (marketAt c l.market).status ≠ STATUS_ACTIVE) : spentStep c l = 0 :=
  ite_eq_right fun is => idle is.1

/-- What `p` can lose does not grow while others are settled. -/
theorem lossNow_le {c c' : Chain} {p : Pubkey} (account : c'.acctOrEmpty p = c.acctOrEmpty p)
    (price : ∀ l ∈ positions c p, index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side)
    (step : ∀ l ∈ positions c p, spentStep c' l ≤ spentStep c l) : lossNow c' p ≤ lossNow c p := by
  have same : positions c' p = positions c p := by
    unfold positions
    rw [account]
  have loss : ∀ l ∈ positions c p, (-(Headline.booked c' l)).toNat = (-(Headline.booked c l)).toNat := fun l m => by
    unfold Headline.booked Headline.result
    exact loss_of_price _ _ _ _ l (price l m)
  have short : (positions c p).map (Headline.shortBy c') = (positions c p).map (Headline.shortBy c) :=
    List.map_congr_left fun l m => by
      unfold Headline.shortBy
      rw [loss l m]
  have steps := Proofs.PortfolioWorkable.sum_le _ step
  unfold lossNow stepsNow portfolioAt
  rw [same, account, short, List.map_congr_left loss]
  refine Nat.add_le_add_left ?_ _
  split
  · exact steps
  · exact Nat.le_refl _

/-- What Op 12 takes from a spent position is at most one price step of its value. -/
theorem toBuffer_le {op : UInt8} (r : Call op) (l : Rec.Leg) : r.toBuffer l ≤ spentStep r.c l := by
  by_cases goes : r.isClose ∧ r.Spent l
  · obtain ⟨-, active, young, -, low, -⟩ := id goes
    have few : contracts l (r.m l) ≤ l.rawBasis.toNat := by
      unfold contracts
      split
      · exact Nat.le_refl _
      · next cut =>
        rw [UInt64.le_iff_toNat_le] at cut
        refine Nat.div_le_of_le_mul ?_
        rw [Nat.mul_comm (sideUnits l (r.m l)).toNat]
        exact Nat.mul_le_mul_left _ (by omega)
    have step : contracts l (r.m l) * (r.m l).markPrice.toNat / 10 ^ 6 * (r.m l).maxMoveBps.toNat / 10 ^ 4 ≤
        l.rawBasis.toNat * (r.m l).markPrice.toNat / 10 ^ 6 * (r.m l).maxMoveBps.toNat / 10 ^ 4 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ few)))
    have most_ : spentStep r.c l =
        l.rawBasis.toNat * (r.m l).markPrice.toNat / 10 ^ 6 * (r.m l).maxMoveBps.toNat / 10 ^ 4 :=
      ite_eq_left ⟨active, young⟩
    rw [most_, show r.toBuffer l = r.kept l from ite_eq_left goes]
    refine Nat.le_trans ?_ step
    unfold leastOwn at low
    dsimp only at low
    generalize contracts l (r.m l) * (r.m l).markPrice.toNat / 10 ^ 6 * (r.m l).liqFeeBps.toNat / 10 ^ 4 = fee at low
    generalize contracts l (r.m l) * (r.m l).markPrice.toNat / 10 ^ 6 * (r.m l).maxMoveBps.toNat / 10 ^ 4 = x at low ⊢
    omega
  · rw [show r.toBuffer l = 0 from ite_eq_right goes]
    exact Nat.zero_le _

/-- A refresh or Op 12 takes no more from the portfolio than `lossNow`. -/
theorem money_low {op : UInt8} (r : Call op) (which : r.isRefresh ∨ r.isClose) (happ : r.Happened) :
    Headline.money r.c r.portfolio.key ≤
      Headline.money r.after r.portfolio.key + lossNow r.c r.portfolio.key := by
  obtain ⟨L, A, table⟩ := Proofs.PortfolioThen.table which happ
  have all := (table.money which happ).2.2
  have before : Headline.money r.c r.portfolio.key = r.h.capital.toNat + r.h.totalLockedMm.toNat := rfl
  have now : Headline.money r.after r.portfolio.key = r.h'.capital.toNat + r.h'.totalLockedMm.toNat := rfl
  have loss : lossNow r.c r.portfolio.key =
      Audit.PortfolioText.Call.sum r.loss r.mine + stepsNow r.c r.portfolio.key := rfl
  have steps : Audit.PortfolioText.Call.sum r.toBuffer r.mine ≤ stepsNow r.c r.portfolio.key := by
    have each := Proofs.PortfolioWorkable.sum_le r.mine fun l _ => toBuffer_le r l
    by_cases isC : r.isClose
    · have none : r.spare = 0 := by
        obtain ⟨rfl, -⟩ := id isC
        exact Proofs.PortfolioThen.spare_none happ isC
      have free : r.free ≤ Audit.PortfolioText.Call.sum r.debt r.mine := by
        unfold Call.spare at none
        omega
      have low : (portfolioAt r.c r.portfolio.key).capital.toNat ≤
          ((positions r.c r.portfolio.key).map (Headline.shortBy r.c)).sum :=
        Nat.le_trans (Nat.le_add_right _ _) free
      unfold stepsNow
      rw [ite_eq_left low]
      exact each
    · have zero : ∀ ls : List Rec.Leg, Audit.PortfolioText.Call.sum r.toBuffer ls = 0 := fun ls => by
        induction ls with
        | nil => rfl
        | cons a ls ih =>
          have one : r.toBuffer a = 0 := ite_eq_right fun x => isC x.1
          unfold Audit.PortfolioText.Call.sum at ih ⊢
          rw [List.map_cons, List.sum_cons, ih, one]
      rw [zero]
      exact Nat.zero_le _
  rw [before, now, loss]
  omega

theorem Move.refl (c : Chain) (pid dex p : Pubkey) : Move c c pid dex p :=
  ⟨rfl, fun _ is => ⟨is, Calm.refl _⟩, fun _ is => is, fun _ => Iff.rfl, fun _ _ _ => rfl, rfl⟩

theorem Move.trans {a b c : Chain} {pid dex p : Pubkey} (x : Move a b pid dex p) (y : Move b c pid dex p) :
    Move a c pid dex p := by
  refine ⟨y.slot.trans x.slot, fun k is => ?_, fun k is => x.back k (y.back k is),
    fun k => (y.portfolio k).trans (x.portfolio k), fun q ne is => ?_,
    y.dexSame.trans x.dexSame⟩
  · obtain ⟨is1, calm1⟩ := x.market k is
    obtain ⟨is2, calm2⟩ := y.market k is1
    exact ⟨is2, calm1.trans calm2⟩
  · exact (y.others q ne ((x.portfolio q).mpr is)).trans (x.others q ne is)

/-- Every market of the portfolio can be settled and closed: it winds down, is resolved, or has a young price. -/
def Settles (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p,
  (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
  ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))

/-- What a portfolio holds after a call for it, in one market: nothing that is open, and no locked money. -/
def Freed (c : Chain) (mkt p : Pubkey) : Prop :=
  ∀ l ∈ positions c p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0

private theorem same_leg {ls : List Rec.Leg} (once : (ls.map (·.marketId)).Nodup) {a b : Rec.Leg}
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

/-- What the calls for one portfolio do to its money and to what a winding market owes it. -/
structure Paid (c c' : Chain) (mkt p : Pubkey) : Prop where
  money : Headline.money c p ≤ Headline.money c' p + lossNow c p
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

/-- What a successful refresh or mode 0 does, as far as the way out needs it. -/
theorem moved {op : UInt8} (keeps : KeepsCounts) {c : Chain} {pid dex vault p : Pubkey}
    (h : Holder c pid dex vault p) (r : Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (atC : r.c = c) (atPid : r.pid = pid) (atDex : r.dex.key = dex) (atP : r.portfolio.key = p)
    (atKeys : r.markets.map (·.key) = keysOf c p) :
    Ready r.after pid dex vault ∧ Move c r.after pid dex p ∧ Legs r.after p ∧
      Headline.money c p ≤ Headline.money r.after p + lossNow c p ∧
      (∀ mkt, MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_WINDDOWN → Paid c r.after mkt p) := by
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
  have move : Move r.c r.after r.pid r.dex.key r.portfolio.key := by
    refine ⟨slot_after r ok, fun k is => ⟨(market k).mpr is, ?_⟩, fun k => (market k).mp,
      portfolio, fun q ne is => ?_, ?_⟩
    · have notP : k ≠ r.portfolio.key := fun e =>
        absurd (is.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
      by_cases mine : k ∈ r.markets.map (·.key)
      · obtain ⟨l, inside, rfl⟩ := h.mem_keys (atKeys ▸ mine)
        by_cases broke : r.Closes l
        · have close : r.isClose := Proofs.PortfolioMoney.is_close which happ inside broke
          obtain ⟨moneyAndSides, -, status, -⟩ :=
            Proofs.PortfolioMoney.othersInTheMarket r close happ l inside broke
          unfold OnlyMoneyAndSides at moneyAndSides
          exact ⟨congrArg (·.markPrice) moneyAndSides, congrArg (·.lastOracleSlot) moneyAndSides,
            congrArg (·.maxStaleness) moneyAndSides, ⟨congrArg (·.marketId) moneyAndSides,
              congrArg (·.maxMoveBps) moneyAndSides⟩, status, fun side => by
              unfold index
              rw [show (marketAt r.after l.market).kLong = (r.m l).kLong from congrArg (·.kLong) moneyAndSides,
                show (marketAt r.after l.market).kShort = (r.m l).kShort from congrArg (·.kShort) moneyAndSides]
              rfl⟩
        · have money := ((Proofs.PortfolioThen.positionsStay r which happ).1 l inside broke).1
          unfold OnlyMoneyMoved at money
          exact ⟨congrArg (·.markPrice) money, congrArg (·.lastOracleSlot) money,
            congrArg (·.maxStaleness) money, ⟨congrArg (·.marketId) money, congrArg (·.maxMoveBps) money⟩,
            .inl (congrArg (·.status) money),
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
  obtain ⟨L, A, table⟩ := Proofs.PortfolioThen.table which happ
  have money : Headline.money r.c r.portfolio.key ≤
      Headline.money r.after r.portfolio.key + lossNow r.c r.portfolio.key := money_low r which happ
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
      have owed := (Proofs.PortfolioMoney.marketMoney r which happ l inside).2.2.2.2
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
  refine ⟨ready, move, fun l' inside => ?_, money, paid⟩
  have isAfter : PortfolioOf r.after r.pid r.dex.key r.portfolio.key := (portfolio _).mpr h.is
  have onceAfter := (sane.2.1 _ isAfter).2.2.1
  refine ⟨fun flat => ?_, fun open_ => ?_⟩
  · obtain ⟨l, mine, number, locked⟩ := (Proofs.PortfolioThen.locksAreSeparate r which happ).1 l' inside
    obtain ⟨l2, mine2, number2, sound, stays⟩ := (Proofs.PortfolioThen.positionsStay r which happ).2 l' inside
    obtain ⟨l3, inside3, made⟩ :=
      ((Proofs.PortfolioThen.positionsStay r which happ).1 l2 mine2 sound).2 stays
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
    obtain ⟨l, mine, number, sound, stays⟩ := (Proofs.PortfolioThen.positionsStay r which happ).2 l' inside
    obtain ⟨l2, inside2, made⟩ := ((Proofs.PortfolioThen.positionsStay r which happ).1 l mine sound).2 stays
    have same : l2 = l' := same_leg onceAfter inside2 inside (by rw [made]; exact number)
    exact ⟨l, mine, by rw [← same, made]⟩
  · obtain ⟨l, inside, rfl⟩ := h.mem_keys (atKeys ▸ rest)
    have is := (h.leg inside).1
    exact .inl ⟨is, (Proofs.PortfolioSane.market_iff which happ _).mpr is⟩

/-- **A refresh or mode 0 works** for a portfolio whose markets can all be settled, and leaves it up to date. -/
theorem settle (keeps : KeepsCounts) {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p)
    (can : Settles c p) : ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Ready c' pid dex vault ∧ Move c c' pid dex p ∧ Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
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
      (ix = ⟨#[IxOp.liquidate]⟩ → (∃ l ∈ r.mine, r.Broke l) ∨ r.spare = 0 → (∀ l ∈ r.mine, r.Broke l →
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
      refine (works _ _ (by decide) (by decide) (by decide)).2 rfl (.inl broke) fun l inside isBroke => ?_
      rcases can l inside with down | resolved | active
      · exact .inl down
      · have open_ : l.side ≠ SIDE_FLAT := fun flat => flat_not_broke r1 flat isBroke
        exact absurd resolved (((h.ready.sane.2.1 p h.is).2.2.2 l inside).2.2.2.2.2.1 open_)
      · exact .inr active
    obtain ⟨ready, move, rest'⟩ := moved keeps h r1 (.inr rfl) ok rfl rfl rfl rfl
      (writableAll _ _ (by decide) (by decide) (by decide)).2.2
    obtain ⟨legs, money, paid⟩ := rest'
    exact ⟨r1.after, fun _ _ rest => of_call Percolator.Core.itself r1 rfl ok rest, ready, move, legs, money, paid,
      moved_kept h r1 (.inr rfl) ok rfl rfl rfl rfl (writableAll _ _ (by decide) (by decide) (by decide)).2.2⟩
  · have ok : r0.ok := by
      refine (works _ _ (by decide) (by decide) (by decide)).1 rfl fun l inside isBroke => ?_
      exact broke ⟨l, inside, (broke_same r0 r1 rfl rfl l).mp isBroke⟩
    obtain ⟨ready, move, rest'⟩ := moved keeps h r0 (.inl rfl) ok rfl rfl rfl rfl
      (writableAll _ _ (by decide) (by decide) (by decide)).2.2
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
  have move : Move c r.after pid dex p := by
    refine ⟨slot_after r ok, fun k x => ⟨(marketIff k).mpr x, ?_⟩, fun k => (marketIff k).mp, portfolioIff,
      fun q ne x => ?_, ?_⟩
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
          (congrArg (·.maxStaleness) shape :), ⟨(congrArg (·.marketId) shape :), (congrArg (·.maxMoveBps) shape :)⟩,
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
      change (marketAt r.after mkt).realizedPool.toNat + (marketAt r.after mkt).insurance.toNat +
        (marketAt r.after mkt).rewardAccrued.toNat + (marketAt r.after mkt).buffer.toNat = _
      rw [show (marketAt r.after mkt).realizedPool = (marketAt c mkt).realizedPool from
          (congrArg (·.realizedPool) shape :),
        show (marketAt r.after mkt).insurance = (marketAt c mkt).insurance from (congrArg (·.insurance) shape :),
        show (marketAt r.after mkt).rewardAccrued = (marketAt c mkt).rewardAccrued from
          (congrArg (·.rewardAccrued) shape :),
        show (marketAt r.after mkt).buffer = (marketAt c mkt).buffer from (congrArg (·.buffer) shape :)]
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
    rw [(move.market k old).2.2.2.2.1.1]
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
      Kept c c' pid dex ∧ (∀ p ∈ todo, Freed c' mkt p) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ p ∈ todo, Headline.money c p ≤ Headline.money c' p + lossNow c p) ∧
      (NoGainCut c mkt todo → ∀ p ∈ todo, gainKept c' mkt p = gainNow c mkt p) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt todo → (marketAt c' mkt).totalPosPnl.toNat + (todo.map (gainKept c mkt)).sum =
        (marketAt c mkt).totalPosPnl.toNat + (todo.map (gainNow c mkt)).sum) := by
  intro todo
  induction todo with
  | nil =>
    intro c _ ready _ _ _ is winding _
    exact ⟨0, c, Nat.le_refl _, fun m c'' rest => (Nat.zero_add m).symm ▸ rest, ready, is, winding,
      .refl .., fun p x => absurd x List.not_mem_nil, fun _ _ _ => rfl, fun p x => absurd x List.not_mem_nil,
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
    obtain ⟨n', c', small', path', ready', is', winding', portfolios, done, untouched, money', gains', pool', owed'⟩ :=
      ih apart.2 ready1 h1.there h1.lives h1.numbered is1 winding1 others
    have headMoney : Headline.money c' p = Headline.money c1 p := by
      unfold Headline.money portfolioAt
      rw [untouched p apart.1 ((move1.portfolio p).mpr isP)]
    have headGain : gainKept c' mkt p = gainKept c1 mkt p := by
      unfold gainKept positions
      rw [untouched p apart.1 ((move1.portfolio p).mpr isP)]
    -- what `p`'s calls leave to the others
    have restSame : ∀ q ∈ rest, positions c1 q = positions c q ∧ Headline.money c1 q = Headline.money c q ∧
        (∀ l ∈ positions c q, ∀ side, index (marketAt c1 l.market) side = index (marketAt c l.market) side) ∧
        lossNow c1 q ≤ lossNow c q ∧ PortfolioOf c pid dex q := fun q member => by
      have ne : q ≠ p := fun e => apart.1 (e ▸ member)
      have isQ := (each q (List.mem_cons_of_mem _ member)).1
      have hq : Holder c pid dex vault q := ⟨ready, isQ, there, lives, numbers⟩
      have positionsSame := (move1.keeps hq ne).1
      have price : ∀ l ∈ positions c q, ∀ side,
          index (marketAt c1 l.market) side = index (marketAt c l.market) side :=
        fun l m => (move1.market l.market (hq.leg m).1).2.2.2.2.2.2
      refine ⟨positionsSame, ?_, price, lossNow_le (move1.others q ne isQ) (fun l m => price l m l.side)
        fun l m => (move1.market l.market (hq.leg m).1).2.step move1.slot, isQ⟩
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
      stays.trans portfolios, fun q member => ?_, fun q no isQ => ?_,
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
        rw [← same.2.1]
        exact Nat.le_trans (money' q member) (Nat.add_le_add_left same.2.2.2.1 _)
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
      Settles c1 p ∧ Headline.money c1 p = Headline.money c p ∧ lossNow c1 p ≤ lossNow c p ∧
      gainNow c1 mkt p = gainNow c mkt p ∧ (NoGainCut c mkt [p] → NoGainCut c1 mkt [p]) := by
  rcases state with winding | ⟨active, stale⟩
  · refine ⟨0, c, by omega, fun m c'' next => (Nat.zero_add m).symm ▸ next, ready, is, winding, there, lives, numbers,
      isP, fun l inside => ?_, rfl, Nat.le_refl _, rfl, id⟩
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
  have calm : ∀ k, Calm (marketAt c k) (marketAt d.after k) := fun k => by
    by_cases here : k = mkt
    · rw [here, after]
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, .inr rfl, fun _ => rfl⟩
    · unfold marketAt
      rw [rest k here]
      exact Calm.refl _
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
    fun l inside => ?_, ?_, lossNow_le mine (fun l _ => price _ _) (fun l _ => (calm l.market).step slot), ?_,
    fun fits => ?_⟩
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
    exact. -/
theorem wayOut (keeps : KeepsCounts) (c : Chain) (pid dex mkt vault : Pubkey) (holders : List Pubkey)
    (sane : Sane c pid dex) (exact_ : ExactCounts c pid dex) (backed : VaultCovers c pid dex vault)
    (token : (c.acctOrEmpty vault).data.size = 165) (few : tokens c vault < most) (there : DexOf c pid dex)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) (is : MarketOf c pid dex mkt)
    (state : (marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
      (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat))
    (once : holders.Nodup) (each : ∀ p ∈ holders, PortfolioOf c pid dex p)
    (covered : ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ holders)
    (others : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market ≠ mkt →
      (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
      ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))) :
    ∃ calls c', calls ≤ 2 + 3 * holders.length ∧ Unsigned pid c calls c' ∧ Ready c' pid dex vault ∧
      Kept c c' pid dex ∧ MarketOf c' pid dex mkt ∧ (marketAt c' mkt).status = STATUS_RESOLVED ∧
      (∀ p, PortfolioOf c' pid dex p → ∀ l ∈ positions c' p, l.market ≠ mkt) ∧
      (marketAt c' mkt).resolvedNum ≤ (marketAt c' mkt).resolvedDen ∧
      (NoGainCut c mkt holders →
        let owed := (marketAt c mkt).totalPosPnl.toNat + (holders.map (gainNow c mkt)).sum -
          (holders.map (gainKept c mkt)).sum
        (marketAt c' mkt).resolvedDen.toNat = owed ∧
        min (marketAt c mkt).realizedPool.toNat owed ≤ (marketAt c' mkt).resolvedNum.toNat) ∧
      (NoGainCut c mkt holders → ∀ p ∈ holders,
        Headline.money c p + gainNow c mkt p * (marketAt c' mkt).resolvedNum.toNat /
          (marketAt c' mkt).resolvedDen.toNat ≤ Headline.money c' p + lossNow c p) := by
  have lives := sane.2.2.2 dex (.inl ⟨rfl, there⟩)
  have numbers : Numbers c pid dex := fun _ is => numbered sane is
  have ready : Ready c pid dex vault := ⟨sane, exact_, backed, token, few, sizes⟩
  have canC : ∀ p ∈ holders, (marketAt c mkt).status = STATUS_WINDDOWN → Settles c p :=
    fun p member winding l inside => by
    by_cases here : l.market = mkt
    · exact .inl (here ▸ winding)
    · exact others p member l inside here
  -- wind the market down, unless it winds down already
  have down : ∃ n c1, n ≤ 1 ∧ (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'') ∧
      Ready c1 pid dex vault ∧ MarketOf c1 pid dex mkt ∧ (marketAt c1 mkt).status = STATUS_WINDDOWN ∧
      DexOf c1 pid dex ∧ (c1.acctOrEmpty dex).lamports ≠ 0 ∧ Numbers c1 pid dex ∧
      (∀ k, PortfolioOf c1 pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ p, PortfolioOf c pid dex p → positions c1 p = positions c p) ∧ (∀ p ∈ holders, Settles c1 p) ∧
      (∀ p, PortfolioOf c pid dex p → Headline.money c1 p = Headline.money c p ∧ lossNow c1 p ≤ lossNow c p ∧
        gainNow c1 mkt p = gainNow c mkt p ∧ rawRise c1 mkt p = rawRise c mkt p ∧
        gainKept c1 mkt p = gainKept c mkt p) ∧
      (marketAt c1 mkt).totalPosPnl = (marketAt c mkt).totalPosPnl ∧
      (marketAt c1 mkt).realizedPool = (marketAt c mkt).realizedPool ∧ Kept c c1 pid dex := by
    rcases state with winding | ⟨active, stale⟩
    · exact ⟨0, c, by omega, fun m c'' next => (Nat.zero_add m).symm ▸ next, ready, is, winding, there, lives,
        numbers, fun _ => Iff.rfl, fun _ _ => rfl, fun p member => canC p member winding,
        fun _ _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩, rfl, rfl, .refl ..⟩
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
    refine ⟨1, d.after, Nat.le_refl _, fun m c'' next => ?_, ready1, is1, by rw [after], ?_, dexSame ▸ lives, numbers1,
      portfolios, positionsSame, fun p member l inside => ?_, fun p x => ?_, by rw [after], by rw [after],
      .of_mine (mine := [mkt]) slot (fun k no => rest k (by simpa using no))
        fun k m => .inl (List.mem_singleton.mp m ▸ ⟨is, is1⟩)⟩
    · have step := of_call Percolator.Core.itself d
        nobody ok (atPid ▸ next)
      rw [atC, atPid] at step
      exact (Nat.add_comm m 1) ▸ step
    · unfold DexOf
      rw [dexSame]
      exact there
    rw [positionsSame p (each p member)] at inside
    by_cases here : l.market = mkt
    · exact .inl (by rw [here, after])
    have marketSame : marketAt d.after l.market = marketAt c l.market := by
      unfold marketAt
      rw [rest _ here]
    rw [marketSame]
    rcases others p member l inside here with w | resolved | ⟨act, young⟩
    · exact .inl w
    · exact .inr (.inl resolved)
    · refine .inr (.inr ⟨act, ?_⟩)
      unfold Young at young ⊢
      rw [slot]
      exact young
    -- the wind-down changes no money and no price
    have price : ∀ k side, index (marketAt d.after k) side = index (marketAt c k) side := fun k side => by
      by_cases here : k = mkt
      · rw [here, after]
        rfl
      · unfold marketAt
        rw [rest k here]
    have calm : ∀ k, Calm (marketAt c k) (marketAt d.after k) := fun k => by
      by_cases here : k = mkt
      · rw [here, after]
        exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, .inr rfl, fun _ => rfl⟩
      · unfold marketAt
        rw [rest k here]
        exact Calm.refl _
    have owed : ∀ k, (marketAt d.after k).totalPosPnl = (marketAt c k).totalPosPnl := fun k => by
      by_cases here : k = mkt
      · rw [here, after]
      · unfold marketAt
        rw [rest k here]
    refine ⟨?_, lossNow_le (portfolioSame p (.inr x)) (fun l _ => price _ _)
      (fun l _ => (calm l.market).step slot), ?_, ?_, by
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
  obtain ⟨n0, c1, small0, path0, ready1, is1, winding1, there1, lives1, numbers1, portfolios1, positions1, can1,
    same1, owed1, pool1, stays1⟩ := down
  -- close every holder's position
  obtain ⟨n1, c2, small1, path1, ready2, is2, winding2, portfolios2, freed, untouched, money2, gains2, pool2,
    owed2⟩ :=
    release keeps holders once ready1 there1 lives1 numbers1 is1 winding1
      fun p member => ⟨(portfolios1 p).mpr (each p member), can1 p member⟩
  have flat : ∀ p, PortfolioOf c2 pid dex p → ∀ l ∈ positions c2 p, l.market = mkt →
      l.side = SIDE_FLAT ∧ l.lockedMm = 0 := fun p x l inside here => by
    by_cases member : p ∈ holders
    · exact freed p member l inside here
    have x1 : PortfolioOf c1 pid dex p := (portfolios2.portfolio p).mp x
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
      have x1 : PortfolioOf c1 pid dex p := (portfolios2.portfolio p).mp x
      have x0 : PortfolioOf c pid dex p := (portfolios1 p).mp x1
      have same : positions c2 p = positions c p := by
        rw [← positions1 p x0]
        unfold positions
        rw [untouched p member x1]
      exact covered p x0 ⟨l, same ▸ inside, here⟩
  -- resolve, then every gain is claimed
  obtain ⟨d, atC, atPid, nobody, ok, ready3, is3, resolved, ratio, fixed, rest⟩ :=
    resolve ready2 is2 winding2 holders holdersCover fun p x l inside here => (flat p x l inside here).1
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
  have roomed : NoGainCut c mkt holders → NoGainCut c1 mkt holders := fun room => by
    have all : (marketAt c mkt).totalPosPnl.toNat + (holders.map (rawRise c mkt)).sum ≤ most := room
    change (marketAt c1 mkt).totalPosPnl.toNat + (holders.map (rawRise c1 mkt)).sum ≤ most
    rw [owed1, List.map_congr_left fun q m => (same1 q (each q m)).2.2.2.1]
    exact all
  have stays3 : Kept c2 d.after pid dex :=
    .of_mine (mine := [mkt]) (atC ▸ slot_after d ok) (fun k no => rest k (by simpa using no))
      fun k m => .inl (List.mem_singleton.mp m ▸ ⟨is2, is3⟩)
  refine ⟨n0 + (n1 + (n2 + 1)), c4, by omega, path0 _ _ (path1 _ _ step), ready4,
    stays1.trans (portfolios2.trans (stays3.trans stays4)), is4, resolved4, gone,
    by rw [num, den]; exact ratio, fun room => ?_, fun room p member => ?_⟩
  · have now := owed2 (roomed room)
    have kept : holders.map (gainKept c1 mkt) = holders.map (gainKept c mkt) :=
      List.map_congr_left fun q m => (same1 q (each q m)).2.2.2.2
    have gains : holders.map (gainNow c1 mkt) = holders.map (gainNow c mkt) :=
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
  rw [(same1 p isP).1] at low
  have less := (same1 p isP).2.1
  rw [num, den, paid p member, before, gain]
  omega

theorem nobodyStuck_of (keeps : KeepsCounts) : NobodyStuck := by
  intro c pid dex mkt vault holders sane exact_ backed _ token few there sizes is state once each covered others
  obtain ⟨calls, c', small, run, -, -, isM, resolved, gone, -⟩ := wayOut keeps c pid dex mkt vault holders sane exact_ backed
    token few there sizes is state once each covered others
  exact ⟨calls, c', small, run, isM, resolved, gone⟩

theorem keepsCounts : KeepsCounts := fun r which h was => Proofs.Exact.portfolio_keeps r which h was

/-- **Nobody's money gets stuck.** -/
theorem nobodyStuck : NobodyStuck := nobodyStuck_of keepsCounts

/-- **Each holder keeps this much.** -/
theorem keepsTheirMoney : KeepsTheirMoney := by
  intro c pid dex mkt vault holders sane exact_ backed _ token few there sizes is state once each covered others room
  obtain ⟨calls, c', small, run, -, -, isM, resolved, gone, ratio, fixed, floor⟩ :=
    wayOut keepsCounts c pid dex mkt vault holders sane exact_ backed token few there sizes is state once each covered
      others
  exact ⟨calls, c', small, run, isM, resolved, gone, (fixed room).1, (fixed room).2, ratio, floor room⟩

/-- **My own way out** needs nobody: at most 3 calls. -/
theorem ownExit : OwnExit := by
  intro c pid dex mkt vault p sane exact_ backed _ token few there sizes is state isP others
  have lives := sane.2.2.2 dex (.inl ⟨rfl, there⟩)
  have numbers : Numbers c pid dex := fun _ is => numbered sane is
  have ready : Ready c pid dex vault := ⟨sane, exact_, backed, token, few, sizes⟩
  have down : ∃ n c1, n ≤ 1 ∧ (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'') ∧
      Ready c1 pid dex vault ∧ MarketOf c1 pid dex mkt ∧ (marketAt c1 mkt).status = STATUS_WINDDOWN ∧
      DexOf c1 pid dex ∧ (c1.acctOrEmpty dex).lamports ≠ 0 ∧ Numbers c1 pid dex ∧ PortfolioOf c1 pid dex p ∧
      Settles c1 p ∧ Headline.money c1 p = Headline.money c p ∧ lossNow c1 p ≤ lossNow c p ∧
      gainNow c1 mkt p = gainNow c mkt p ∧ (NoGainCut c mkt [p] → NoGainCut c1 mkt [p]) :=
    windsDown ready there lives numbers is state isP others
  obtain ⟨n0, c1, small0, path0, ready1, is1, winding1, there1, lives1, numbers1, isP1, can1, money, loss, gain,
      room⟩ :=
    down
  obtain ⟨n1, c2, small1, path1, -, -, -, -, freed, -, low, kept, -, -⟩ :=
    release keepsCounts [p] (by simp) ready1 there1 lives1 numbers1 is1 winding1
      fun q m => List.mem_singleton.mp m ▸ ⟨isP1, can1⟩
  have mine := List.mem_singleton.mpr (rfl : p = p)
  refine ⟨n0 + n1, c2, by simp at small1; omega, path0 _ _ (path1 0 c2 (.done c2)), freed p mine, ?_, fun fits => ?_⟩
  · have := low p mine
    rw [money] at this
    exact Nat.le_trans this (Nat.add_le_add_left loss _)
  · rw [kept (room fits) p mine, gain]

/-- What the sentences about every history need of one: every operation is a step of a history (`OpsStep`), and every
    market of a history has one of the three statuses. -/
def Statuses : Prop := ∀ (dep : Deployment) (c : Chain), Reached Percolator.Core.program dep c →
  ∀ dex k, MarketOf c dep.progId dex k → (marketAt c k).status ≤ STATUS_RESOLVED

/-- A state of a history has what the way out needs of a chain. -/
theorem reachedReady (ops : Proofs.Never.OpsStep) {dep : Deployment} {c : Chain} {dex : Pubkey}
    (reached : Reached Percolator.Core.program dep c) (there : DexOf c dep.progId dex)
    (only : OnlyItSigns dep (dexAt c dex).vaultPda) (few : tokens c (dexAt c dex).vaultPda < most)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    Ready c dep.progId dex (dexAt c dex).vaultPda := by
  obtain ⟨sane, usable⟩ := Proofs.HistoryMoneyAll.staysSane ops dep c dex reached there
  obtain ⟨ready, backed⟩ := usable only
  exact ⟨sane, Proofs.Exact.reached_exact_of ops reached dex, backed, ready.1.2.1, few, sizes⟩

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

/-- The same in every history. -/
theorem nobodyStuckEver (ops : Proofs.Never.OpsStep) (statuses : Statuses) : NobodyStuckEver := by
  intro dep c dex mkt holders reached there vault only few sizes is state once each covered others
  have ready := reachedReady ops reached there only few sizes
  exact nobodyStuck c dep.progId dex mkt vault holders ready.sane ready.exact ready.backed rfl ready.token few there
    sizes is state once each covered fun p held =>
      reachedSettles statuses reached ready (each p held) (others p held)

theorem ownExitEver (ops : Proofs.Never.OpsStep) (statuses : Statuses) : OwnExitEver := by
  intro dep c dex mkt p reached there vault only few sizes is state isP others
  have ready := reachedReady ops reached there only few sizes
  exact ownExit c dep.progId dex mkt vault p ready.sane ready.exact ready.backed rfl ready.token few there sizes is
    state isP (reachedSettles statuses reached ready isP others)

theorem keepsTheirMoneyEver (ops : Proofs.Never.OpsStep) (statuses : Statuses) : KeepsTheirMoneyEver := by
  intro dep c dex mkt holders reached there vault only few sizes is state once each covered others room
  have ready := reachedReady ops reached there only few sizes
  exact keepsTheirMoney c dep.progId dex mkt vault holders ready.sane ready.exact ready.backed rfl ready.token few there
    sizes is state once each covered
    (fun p held => reachedSettles statuses reached ready (each p held) (others p held)) room

end Percolator.Core.Proofs.Exit
