import Percolator.Core.Impl.TakeoverProgram
import Percolator.Core.Proofs.TradeViews
import Percolator.Core.Proofs.TakeoverSigned
import Percolator.Core.Proofs.TakeoverRecords
import Percolator.Core.Proofs.TradeSentences
import LeanSVM.Verify.OfferCallModel

/-!
# An accepted `TakeoverProgram.call` is a takeover

What `call.before`, `call.after` and the runtime's writes give, in the words of `TakeoverDone.Done` and `Signed`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverRan

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TakeoverProgram

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What the handler reads. -/
abbrev inp (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (count : 4 ≤ ms.length) : Query.Inputs (Fin 4) :=
  trailingInputs c ms sg ix pid (prefixIndex 4 count) 4

variable (count : 4 ≤ ms.length)

theorem read_eval {a : Read} (h : call.reads.read.eval (inp c ms sg ix pid count) = .ok a) :
    let x := inp c ms sg ix pid count
    x.signer 3 = true ∧ byteArrayReadPubkey (x.acct 1).data Rec.Portfolio.dexOff.toNat = x.key 0 ∧
      byteArrayReadPubkey (x.acct 2).data Rec.Portfolio.dexOff.toNat = x.key 0 ∧
      byteArrayReadPubkey (x.acct 2).data Rec.Portfolio.ownerOff.toNat = x.key 3 ∧
      a.capT = byteArrayReadU64 (x.acct 2).data Rec.Portfolio.capitalOff.toNat ∧
      a.lockT = byteArrayReadU64 (x.acct 2).data Rec.Portfolio.totalLockedMmOff.toNat ∧
      a.mmT = byteArrayReadU64 (x.acct 2).data Rec.Portfolio.totalMmOff.toNat ∧
      a.imT = byteArrayReadU64 (x.acct 2).data Rec.Portfolio.totalImOff.toNat ∧
      a.capL = byteArrayReadU64 (x.acct 1).data Rec.Portfolio.capitalOff.toNat ∧
      a.lockL = byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalLockedMmOff.toNat ∧
      a.mmL = byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalMmOff.toNat ∧
      a.imL = byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalImOff.toNat ∧
      a.len = UInt64.ofNat x.ix.size := by
  intro x
  change _ = Except.ok a at h
  simp only [call, reads, query_bind, query_pure, Query.signer, Query.same, Query.check, Query.word, Query.ixLen,
    Key.get, Except.ok.injEq, exists_eq_left', succeeds_test] at h
  obtain ⟨_, ⟨h1, -⟩, _, ⟨h2, -⟩, _, ⟨h3, -⟩, _, ⟨h4, -⟩, rfl⟩ := h
  exact ⟨h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- A passed market: what `admit` asks of it. -/
theorem entry_ok (bounds : AgaveTxBounds c ms sg ix) {e : TrailEntry} (mem : e ∈ (inp c ms sg ix pid count).rest)
    (ok : call.admit (inp c ms sg ix pid count) e = .ok ()) :
    e.acct = c.acctOrEmpty e.key ∧ (∃ m ∈ ms, m.key = e.key) ∧
      MarketOf c pid ((inp c ms sg ix pid count).key 0) e.key := by
  have bound := bounds.2.1
  obtain ⟨j, -, rfl⟩ := mem_trailingEntries mem
  unfold OfferCall.admit at ok
  simp only [call, reads] at ok
  split at ok
  · cases ok
  obtain ⟨⟨⟩, checked, ok⟩ := Join.bind_ok.mp ok
  have sat := (VerifiedHandler.AccountSpec.check_eval_ok_iff _ _ _).mp checked
  simp only [List.forIn_cons, List.forIn_nil] at ok
  split at ok
  · cases ok
  rename_i dex
  rw [Bool.not_eq_true, bne_eq_false_iff_eq] at dex
  have owner : (c.acctOrEmpty (ms[j].key)).owner = pid := sat.owner
  have size : UInt64.ofNat (c.acctOrEmpty (ms[j].key)).data.size = Rec.Market.size := sat.exactSize _ rfl
  have tag : byteArrayReadU32 (c.acctOrEmpty (ms[j].key)).data 0 = Rec.Market.marker := sat.tag 0 _ rfl
  refine ⟨rfl, ⟨ms[j], List.getElem_mem .., rfl⟩, owner, ?_, tag, dex⟩
  have := congrArg UInt64.toNat size
  have small : (c.acctOrEmpty (ms[j].key)).data.size < 2 ^ 64 := by
    have := bound ms[j] (List.getElem_mem ..)
    omega
  rwa [UInt64.toNat_ofNat_of_lt' small] at this

/-- One of the two portfolio accounts. -/
theorem portfolio_ok (bounds : AgaveTxBounds c ms sg ix) (i : Fin 4)
    (sat : VerifiedHandler.AccountSpec.Sat (inp c ms sg ix pid count) i Impl.TradeRecords.portfolioSpec)
    (dex : byteArrayReadPubkey ((inp c ms sg ix pid count).acct i).data Rec.Portfolio.dexOff.toNat =
      (inp c ms sg ix pid count).key 0) :
    PortfolioOf c pid ((inp c ms sg ix pid count).key 0) ((inp c ms sg ix pid count).key i) := by
  have owner : (c.acctOrEmpty ((inp c ms sg ix pid count).key i)).owner = pid := sat.owner
  have size : UInt64.ofNat (c.acctOrEmpty ((inp c ms sg ix pid count).key i)).data.size = Rec.Portfolio.accountSize :=
    sat.exactSize _ rfl
  have tag : byteArrayReadU32 (c.acctOrEmpty ((inp c ms sg ix pid count).key i)).data 0 = Rec.Portfolio.marker :=
    sat.tag 0 _ rfl
  refine ⟨owner, ?_, tag, dex⟩
  have small : (c.acctOrEmpty ((inp c ms sg ix pid count).key i)).data.size < 2 ^ 64 := by
    have := bounds.2.1 ms[(prefixIndex 4 count i).val] (List.getElem_mem ..)
    change (c.acctOrEmpty ms[(prefixIndex 4 count i).val].key).data.size < 2 ^ 64
    omega
  have := congrArg UInt64.toNat size
  rwa [UInt64.toNat_ofNat_of_lt' small] at this

theorem all_in : ∀ (l u : List Nat), l.Nodup → l ⊆ u → u.length ≤ l.length → ∀ x ∈ u, x ∈ l
  | [], u, _, _, le, x, mx => by
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp le)] at mx
    exact nomatch mx
  | y :: l, u, nd, sub, le, x, mx => by
    by_cases same : x = y
    · exact same ▸ List.mem_cons_self
    rw [List.nodup_cons] at nd
    have yu : y ∈ u := sub List.mem_cons_self
    refine List.mem_cons_of_mem _ (all_in l (u.erase y) nd.2 (fun z mz => ?_) ?_ x ((List.mem_erase_of_ne same).mpr mx))
    · exact (List.mem_erase_of_ne fun h : z = y => nd.1 (h ▸ mz)).mpr (sub (List.mem_cons_of_mem _ mz))
    · rw [List.length_erase_of_mem yu]
      rw [List.length_cons] at le
      omega

/-- **Covered**: every used record of a table belongs to one of the passed markets. -/
theorem all_found (a : Fin 4) (x : Query.Inputs (Fin 4))
    (l : List TrailEntry) (nodup : (l.map call.idOf).Nodup)
    (count_ : l.countP (Join.recorded call x (Impl.TradeRecords.holdings a)) =
      Join.usedIn x (Impl.TradeRecords.holdings a)) (j : Nat) (lt : j < 8)
    (used : (positionIn (x.acct a).data j).active ≠ 0) :
    ∃ e ∈ l, call.find (Impl.TradeRecords.holdings a) (x.acct a).data (call.idOf e) e.key = .ok (some j) := by
  let found : TrailEntry → Option Nat := fun e =>
    match call.find (Impl.TradeRecords.holdings a) (x.acct a).data (call.idOf e) e.key with
    | .ok r => r
    | .error _ => none
  have finds : ∀ e i, found e = some i →
      call.find (Impl.TradeRecords.holdings a) (x.acct a).data (call.idOf e) e.key = .ok (some i) := by
    intro e i h
    simp only [found] at h
    split at h
    · rename_i r eq
      rw [eq, h]
    · cases h
  have len : (l.filterMap found).length = l.countP (Join.recorded call x (Impl.TradeRecords.holdings a)) := by
    rw [List.length_filterMap_eq_countP]
    refine List.countP_congr fun e _ => ?_
    change (found e).isSome = true ↔
      Join.isFound (call.find (Impl.TradeRecords.holdings a) (x.acct a).data (call.idOf e) e.key) = true
    simp only [found]
    rcases call.find (Impl.TradeRecords.holdings a) (x.acct a).data (call.idOf e) e.key with _ | _ | _
    all_goals exact Iff.rfl
  have once : (l.filterMap found).Nodup := by
    have apart : l.Pairwise fun e f => call.idOf e ≠ call.idOf f := List.pairwise_map.mp nodup
    refine List.pairwise_filterMap.mpr (apart.imp fun ne i hi k hk same => ne ?_)
    subst same
    exact (TradeTable.find_some (finds _ _ hi)).2.2.1.symm.trans (TradeTable.find_some (finds _ _ hk)).2.2.1
  have sub : l.filterMap found ⊆
      (List.range 8).filter (OfferCall.OfferCall.inUse (Impl.TradeRecords.holdings a) (x.acct a).data) := by
    intro i mem
    obtain ⟨e, -, h⟩ := List.mem_filterMap.mp mem
    have f := TradeTable.find_some (finds _ _ h)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr f.1, TradeTable.inUse_iff.mpr f.2.1⟩
  have mem : j ∈ l.filterMap found :=
    all_in _ _ once sub (Nat.le_of_eq (by
        rw [len, count_, ← List.countP_eq_length_filter]
        rfl)) j
      (List.mem_filter.mpr ⟨List.mem_range.mpr lt, TradeTable.inUse_iff.mpr used⟩)
  obtain ⟨e, at_, h⟩ := List.mem_filterMap.mp mem
  exact ⟨e, at_, finds _ _ h⟩

/-- The id that the program takes from a passed market is the market's number. -/
theorem id_is {e : TrailEntry} (acct : e.acct = c.acctOrEmpty e.key) : call.idOf e = (marketAt c e.key).marketId := by
  unfold OfferCall.idOf
  rw [acct]
  rfl

/-- The record that the program finds for a passed market is the position that the promises read. -/
theorem read_is {pid' dex p : Pubkey} (sane : Positions.Sane c pid' dex) (is : PortfolioOf c pid' dex p)
    {e : TrailEntry} (acct : e.acct = c.acctOrEmpty e.key) (a : Fin 4) {r : Option Nat}
    (found : call.find (Impl.TradeRecords.holdings a) (c.acctOrEmpty p).data (call.idOf e) e.key = .ok r) :
    call.positionAt (Impl.TradeRecords.holdings a) (c.acctOrEmpty p).data r = TradeDone.read c p e.key ∧
      (∀ j, r = some j → j < 8 ∧ TradeText.legsIn c p e.key = [positionIn (c.acctOrEmpty p).data j]) ∧
      (r = none → TradeText.legsIn c p e.key = []) := by
  have held : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active ≠ 0 →
      positionIn (c.acctOrEmpty p).data j ∈ Positions.positions c p := fun j lt used =>
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr lt, rfl⟩, decide_eq_true used⟩
  have one := TradeDone.one_record (k := e.key) sane is
  cases r with
  | some j =>
    have f := TradeTable.find_some found
    have legs : TradeText.legsIn c p e.key = [positionIn (c.acctOrEmpty p).data j] := by
      have mem : positionIn (c.acctOrEmpty p).data j ∈ TradeText.legsIn c p e.key :=
        List.mem_filter.mpr ⟨held j f.1 f.2.1, decide_eq_true f.2.2.2⟩
      rcases one with h | ⟨l, h, -, -⟩
      · rw [h] at mem
        cases mem
      · rw [h] at mem ⊢
        rw [List.mem_singleton.mp mem]
    refine ⟨?_, fun i h => by cases h; exact ⟨f.1, legs⟩, nofun⟩
    unfold OfferCall.positionAt TradeDone.read
    rw [legs]
    exact TradeViews.position_eval a _ j
  | none =>
    have legs : TradeText.legsIn c p e.key = [] := by
      rcases one with h | ⟨l, h, mem, of⟩
      · exact h
      exfalso
      obtain ⟨mapped, used⟩ := List.mem_filter.mp mem
      obtain ⟨j, lt, rfl⟩ := List.mem_map.mp mapped
      have number := ((sane.2.1 p is).2.2.2 _ mem).2.1
      rw [of, ← id_is acct] at number
      exact TradeTable.find_none found j (List.mem_range.mp lt) (of_decide_eq_true used) number
    refine ⟨?_, nofun, fun _ => legs⟩
    unfold OfferCall.positionAt TradeDone.read
    rw [legs]
    exact TradeViews.position_zeros

/-! ### The first pass -/

/-- The market of a passed account, and whether its price is young. -/
abbrev mkt (c : Chain) (e : TrailEntry) : Rec.Market := marketAt c e.key

def youngM (c : Chain) (m : Rec.Market) : Bool :=
  Impl.Portfolio.young m.markPrice c.slot m.lastOracleSlot m.maxStaleness

/-- What one passed market adds to the loser's gains. -/
def gainOf (c : Chain) (q : Pubkey) (e : TrailEntry) : Nat :=
  if (mkt c e).status == STATUS_ACTIVE && youngM c (mkt c e) then (TradeDone.read c q e.key).unpaid.toNat else 0

/-- What one passed market adds to the taker's credit, if nothing is asked for in it. -/
noncomputable def creditAt (c : Chain) (p : Pubkey) (e : TrailEntry) : Nat :=
  TradeText.share (mkt c e) (TradeDone.read c p e.key).unpaid.toNat (mkt c e).totalPosPnl.toNat

/-- The taker holds contracts here, and there is no young price. -/
def staleAt (c : Chain) (p : Pubkey) (e : TrailEntry) : Bool :=
  (mkt c e).status == STATUS_ACTIVE && !youngM c (mkt c e) &&
    ((TradeDone.read c p e.key).long ||| (TradeDone.read c p e.key).short) != 0

/-- What the program checked in one passed market. -/
structure Looked (c : Chain) (p q : Pubkey) (capT capL : UInt64) (e : TrailEntry) : Prop where
  taker : (Impl.TradeRecords.upToDate (Impl.TradeRecords.marketAsk.eval e.acct.data) (TradeDone.read c p e.key)
    capT).eval = .ok ()
  loser : (Impl.TradeRecords.upToDate (Impl.TradeRecords.marketAsk.eval e.acct.data) (TradeDone.read c q e.key)
    capL).eval = .ok ()
  paid : (noPayableGain (Impl.TradeRecords.marketAsk.eval e.acct.data) (TradeDone.read c p e.key).unpaid
    (TradeDone.read c q e.key).unpaid).eval = .ok ()

/-- What one entry does to what is carried. `asks` is what the data asks for here. -/
structure Step (c : Chain) (p q : Pubkey) (a : Read) (asks : UInt64) (e : TrailEntry) (s s' : St) : Prop where
  looked : Looked c p q a.capT a.capL e
  same : s' = { s with gains := s'.gains, other := s'.other, flags := s'.flags }
  gains : s'.gains.toNat = min (s.gains.toNat + gainOf c q e) (2 ^ 64 - 1)
  other : s'.other.toNat = min (s.other.toNat + if asks = 0 then creditAt c p e else 0) (2 ^ 64 - 1)
  flags : s'.flags = (s.flags + 65536) ||| (if staleAt c p e then 0x100000000 else 0)

theorem plus_min (x y : UInt64) (n : Nat) (h : y.toNat = n) :
    (Impl.Settle.plus x y).toNat = min (x.toNat + n) (2 ^ 64 - 1) := h ▸ TradeBatch.plus_toNat x y

/-- `creditOf` gives the share that the promises count. -/
theorem credit_is (d : ByteArray) {u cr : UInt64}
    (ran : (Impl.TradeRecords.creditOf (Impl.TradeRecords.marketAsk.eval d) u).eval = .ok cr) :
    cr.toNat = TradeText.share (Rec.Market.readBytes d) u.toNat (Rec.Market.readBytes d).totalPosPnl.toNat := by
  have a := TradeViews.active_is d
  have l := TradeViews.top_of d 0
  have is : Impl.TradeRecords.creditOf (Impl.TradeRecords.marketAsk.eval d) u =
      Impl.Settle.credit (TradeDone.termsOf (Rec.Market.readBytes d)).toTerms
        (TradeDone.bookOf (Rec.Market.readBytes d)).pool u := by
    change Impl.Settle.credit
      { mark := 0, imBps := 0, mmBps := 0, minMargin := 0, lendBps := byteArrayReadU64 d 0 >>> 48,
        active := Impl.TradeRecords.isActive (byteArrayReadU64 d 0) }
      ⟨(Rec.Market.readBytes d).realizedPool, (Rec.Market.readBytes d).crossMarginBuffer,
        (Rec.Market.readBytes d).totalPosPnl, (Rec.Market.readBytes d).crossMarginLent⟩ u = _
    rw [a, l]
    rfl
  rw [is] at ran
  exact TradeDone.credit_share (m' := TradeDone.bookOf (Rec.Market.readBytes d)) ran

theorem ask_step {pid' dex p q : Pubkey} (sane : Positions.Sane c pid' dex) (isP : PortfolioOf c pid' dex p)
    (isQ : PortfolioOf c pid' dex q) (x : Query.Inputs (Fin 4)) (tp : (x.acct 2).data = (c.acctOrEmpty p).data)
    (mq : (x.acct 1).data = (c.acctOrEmpty q).data) {e : TrailEntry} (acct : e.acct = c.acctOrEmpty e.key)
    {b b' : OfferCall.Asked Read St} {i : Nat} (slot : b.state.slot = c.slot)
    (ran : call.askOne x b (e, i) = .ok b') :
    b'.read = b.read ∧ Step c p q b.read (call.legOf x i) e b.state b'.state := by
  unfold OfferCall.askOne at ran
  obtain ⟨r, found, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨rq, foundQ, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨s, looked, ran⟩ := Join.bind_ok.mp ran
  have rest : b'.read = b.read ∧ b'.state = s := by
    split at ran
    · obtain ⟨w, -, ran⟩ := Join.bind_ok.mp ran
      cases ran
      exact ⟨rfl, rfl⟩
    · cases ran
      exact ⟨rfl, rfl⟩
  obtain ⟨keep, rfl⟩ := rest
  refine ⟨keep, ?_⟩
  change call.find (Impl.TradeRecords.holdings 2) (x.acct 2).data (call.idOf e) e.key = .ok r at found
  change call.find (Impl.TradeRecords.holdings 1) (x.acct 1).data (call.idOf e) e.key = .ok rq at foundQ
  rw [tp] at found
  rw [mq] at foundQ
  have P := (read_is sane isP acct 2 found).1
  have Q := (read_is sane isQ acct 1 foundQ).1
  change (asks.look b.state b.read (call.legOf x i) (Impl.TradeRecords.marketAsk.eval e.acct.data)
    (call.positionAt (Impl.TradeRecords.holdings 2) (x.acct 2).data r)
    (call.positionAt (Impl.TradeRecords.holdings 1) (x.acct 1).data rq)).eval = .ok b'.state at looked
  rw [tp, mq, P, Q] at looked
  simp only [asks, lookCalc, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at looked
  obtain ⟨⟨g, o, f⟩, ⟨⟨⟩, upP, ⟨⟩, upQ, ⟨⟩, paid, cr, credit, value⟩, result⟩ := looked
  simp only [Prod.mk.injEq] at value
  obtain ⟨rfl, rfl, rfl⟩ := value
  have act : Impl.TradeRecords.isActive (Impl.TradeRecords.marketAsk.eval e.acct.data).word0 =
      ((mkt c e).status == STATUS_ACTIVE) := by
    change Impl.TradeRecords.isActive (byteArrayReadU64 e.acct.data 0) = _
    rw [TradeViews.active_is, acct]
    rfl
  have young : Impl.Portfolio.young (Impl.TradeRecords.marketAsk.eval e.acct.data).mark b.state.slot
      (Impl.TradeRecords.marketAsk.eval e.acct.data).lastSlot
      (Impl.TradeRecords.marketAsk.eval e.acct.data).maxStale = youngM c (mkt c e) := by
    rw [slot]
    unfold youngM mkt
    rw [acct]
    rfl
  rw [← result]
  refine ⟨⟨upP, upQ, paid⟩, rfl, ?_, ?_, ?_⟩
  · refine plus_min _ _ _ ?_
    unfold gainOf
    rw [act, young]
    split <;> rfl
  · refine plus_min _ _ _ ?_
    have share := credit_is e.acct.data credit
    rw [acct] at share
    simp only [beq_iff_eq]
    split
    · exact share
    · rfl
  · unfold staleAt
    rw [act, young]

/-- The first pass over the passed markets, from position `k` on. -/
structure Passed (c : Chain) (p q : Pubkey) (x : Query.Inputs (Fin 4)) (a : Read) (l : List TrailEntry) (k : Nat)
    (s s' : St) : Prop where
  looked : ∀ e ∈ l, Looked c p q a.capT a.capL e
  same : s' = { s with gains := s'.gains, other := s'.other, flags := s'.flags }
  gains : s.gains.toNat ≤ 2 ^ 64 - 1 → s'.gains.toNat = min (s.gains.toNat + (l.map (gainOf c q)).sum) (2 ^ 64 - 1)
  other : s.other.toNat ≤ 2 ^ 64 - 1 → s'.other.toNat = min (s.other.toNat +
    ((l.zipIdx k).map fun y => if call.legOf x y.2 = 0 then creditAt c p y.1 else 0).sum) (2 ^ 64 - 1)
  flags : s'.flags = l.foldl (fun f e => (f + 65536) ||| (if staleAt c p e then 0x100000000 else 0)) s.flags

theorem ask_fold {pid' dex p q : Pubkey} (sane : Positions.Sane c pid' dex) (isP : PortfolioOf c pid' dex p)
    (isQ : PortfolioOf c pid' dex q) (x : Query.Inputs (Fin 4)) (tp : (x.acct 2).data = (c.acctOrEmpty p).data)
    (mq : (x.acct 1).data = (c.acctOrEmpty q).data) : ∀ (l : List TrailEntry) (k : Nat)
    (b b' : OfferCall.Asked Read St), (∀ e ∈ l, e.acct = c.acctOrEmpty e.key) → b.state.slot = c.slot →
    (l.zipIdx k).foldlM (call.askOne x) b = .ok b' →
    b'.read = b.read ∧ Passed c p q x b.read l k b.state b'.state := by
  intro l
  induction l with
  | nil =>
    intro k b b' _ _ ran
    cases ran
    refine ⟨rfl, nofun, rfl, fun h => ?_, fun h => ?_, rfl⟩
    all_goals simpa using (Nat.min_eq_left h).symm
  | cons e l ih =>
    intro k b b' accts slot ran
    rw [List.zipIdx_cons, List.foldlM_cons] at ran
    obtain ⟨m, one, rest⟩ := Join.bind_ok.mp ran
    have S := ask_step sane isP isQ x tp mq (accts e List.mem_cons_self) slot one
    have slot' : m.state.slot = c.slot := by
      rw [S.2.same]
      exact slot
    have R := ih (k + 1) m b' (fun f h => accts f (List.mem_cons_of_mem _ h)) slot' rest
    rw [S.1] at R
    refine ⟨R.1, fun f h => ?_, ?_, fun h => ?_, fun h => ?_, ?_⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact S.2.looked
      · exact R.2.looked f h
    · refine R.2.same.trans ?_
      rw [S.2.same]
    · rw [R.2.gains (by rw [S.2.gains]; omega), S.2.gains, List.map_cons, List.sum_cons]
      omega
    · rw [R.2.other (by rw [S.2.other]; omega), S.2.other, List.zipIdx_cons, List.map_cons, List.sum_cons]
      dsimp only
      generalize (if call.legOf x k = 0 then creditAt c p e else 0) = first
      generalize ((l.zipIdx (k + 1)).map fun y => if call.legOf x y.2 = 0 then creditAt c p y.1 else 0).sum = tail
      omega
    · rw [R.2.flags, S.2.flags, List.foldl_cons]

/-! ### Everything before the call -/

/-- What the accepted checks and the first pass give. `p` is the taker, `q` the loser. -/
structure Before (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (pid dex p q : Pubkey)
    (x : Query.Inputs (Fin 4)) (b : OfferCall.Asked Read St) : Prop where
  two : q ≠ p
  taker : PortfolioOf c pid dex p
  loser : PortfolioOf c pid dex q
  owner : (portfolioAt c p).owner ∈ sg
  read : b.read.capT = (portfolioAt c p).capital ∧ b.read.lockT = (portfolioAt c p).totalLockedMm ∧
    b.read.mmT = (portfolioAt c p).totalMm ∧ b.read.imT = (portfolioAt c p).totalIm ∧
    b.read.capL = (portfolioAt c q).capital ∧ b.read.lockL = (portfolioAt c q).totalLockedMm ∧
    b.read.mmL = (portfolioAt c q).totalMm ∧ b.read.imL = (portfolioAt c q).totalIm
  len : b.read.len = UInt64.ofNat x.ix.size
  accts : ∀ e ∈ x.rest, e.acct = c.acctOrEmpty e.key
  named : ∀ e ∈ x.rest, ∃ m ∈ ms, m.key = e.key
  market : ∀ e ∈ x.rest, MarketOf c pid dex e.key
  rising : (x.rest.map call.idOf).Pairwise fun u v : UInt64 => u.toNat < v.toNat
  short : x.rest.length ≤ 16
  coveredT : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active ≠ 0 →
    ∃ e ∈ x.rest, call.find (Impl.TradeRecords.holdings 2) (c.acctOrEmpty p).data (call.idOf e) e.key = .ok (some j)
  coveredL : ∀ j < 8, (positionIn (c.acctOrEmpty q).data j).active ≠ 0 →
    ∃ e ∈ x.rest, call.find (Impl.TradeRecords.holdings 1) (c.acctOrEmpty q).data (call.idOf e) e.key = .ok (some j)
  passed : Passed c p q x b.read x.rest 0 (call.asks.start b.read c.slot) b.state

theorem before_facts (bounds : AgaveTxBounds c ms sg ix) {b : OfferCall.Asked Read St}
    (sane : Positions.Sane c pid ((inp c ms sg ix pid count).key 0))
    (did : call.before (inp c ms sg ix pid count) c.slot = .ok b) :
    Before c ms sg pid ((inp c ms sg ix pid count).key 0) ((inp c ms sg ix pid count).key 2)
      ((inp c ms sg ix pid count).key 1) (inp c ms sg ix pid count) b := by
  obtain ⟨a, pre, admits, ⟨-, rising⟩, coverT, coverM, fold, -⟩ := (Join.before_iff call _ _ _).mp did
  unfold OfferCall.Rep.preEval at pre
  split at pre
  · cases pre
  rename_i few
  split at pre
  · cases pre
  obtain ⟨specs, distinct, read⟩ := (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ _ _).mp
    pre
  have portfolios := read_eval count read
  dsimp only at portfolios
  obtain ⟨signed, dexL, dexT, ownerT, capT, lockT, mmT, imT, capL, lockL, mmL, imL, len⟩ := portfolios
  have isT := portfolio_ok count bounds 2 (specs (2, Impl.TradeRecords.portfolioSpec) (by simp [call, reads])) dexT
  have isQ := portfolio_ok count bounds 1 (specs (1, Impl.TradeRecords.portfolioSpec) (by simp [call, reads])) dexL
  have entries := fun e (mem : e ∈ (inp c ms sg ix pid count).rest) => entry_ok count bounds mem (admits e mem)
  have accts := fun e mem => (entries e mem).1
  have finds := Join.askFold_finds call (inp c ms sg ix pid count) _ 0 _ _ fold
  have nodup : ((inp c ms sg ix pid count).rest.map call.idOf).Nodup :=
    rising.imp fun {u v} (lt : u.toNat < v.toNat) (same : u = v) => Nat.lt_irrefl v.toNat (same ▸ lt)
  have passed := ask_fold sane isT isQ (inp c ms sg ix pid count) rfl rfl _ 0 _ b accts rfl fold
  obtain ⟨same, passed⟩ := passed
  dsimp only at same passed
  subst same
  refine
    { two := distinct (1, 2) (by simp [call, reads])
      taker := isT
      loser := isQ
      owner := ?_
      read := ⟨capT, lockT, mmT, imT, capL, lockL, mmL, imL⟩
      len := len
      accts := accts
      named := fun e mem => (entries e mem).2.1
      market := fun e mem => (entries e mem).2.2
      rising := rising
      short := Nat.le_of_not_lt few
      coveredT := fun j lt used => all_found 2 (inp c ms sg ix pid count) _ nodup
        ((Join.covered_ok call fun e mem => (finds e mem).1).mp (coverT rfl)) j lt used
      coveredL := fun j lt used => all_found 1 (inp c ms sg ix pid count) _ nodup
        ((Join.covered_ok call fun e mem => (finds e mem).2).mp (coverM rfl)) j lt used
      passed := passed }
  have key : (portfolioAt c ((inp c ms sg ix pid count).key 2)).owner = (inp c ms sg ix pid count).key 3 := ownerT
  rw [key]
  exact of_decide_eq_true signed

/-! ### The counters -/

/-- `n` markets passed, `k` asked for, and whether the taker has a position at an old price. -/
def flagsOf (n k : Nat) (stale : Bool) : UInt64 :=
  UInt64.ofNat (65536 * n + k + if stale then 2 ^ 32 else 0)

theorem flags_toNat {n k : Nat} {s : Bool} (hn : n ≤ 16) (hk : k ≤ 16) :
    (flagsOf n k s).toNat = 65536 * n + k + if s then 2 ^ 32 else 0 := by
  unfold flagsOf
  have : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_ofNat_of_lt']
  split <;> omega

theorem flags_pass : ∀ n : Fin 16, ∀ s t : Bool,
    (flagsOf n.val 0 s + 65536) ||| (if t then 0x100000000 else 0) = flagsOf (n.val + 1) 0 (s || t) := by
  decide

theorem flags_passed (c : Chain) (p : Pubkey) : ∀ (l : List TrailEntry) (n : Nat) (s : Bool), n + l.length ≤ 16 →
    l.foldl (fun f e => (f + 65536) ||| (if staleAt c p e then 0x100000000 else 0)) (flagsOf n 0 s) =
      flagsOf (n + l.length) 0 (s || l.any (staleAt c p))
  | [], n, s, _ => by simp
  | e :: l, n, s, le => by
    rw [List.length_cons] at le
    rw [List.foldl_cons, flags_pass ⟨n, by omega⟩, flags_passed c p l (n + 1) _ (by omega), List.length_cons,
      List.any_cons, Bool.or_assoc, Nat.add_assoc, Nat.add_comm 1]

theorem flags_read : ∀ n : Fin 17, ∀ k : Fin 17, ∀ s : Bool,
    flagsOf n.val k.val s &&& 0xFFFF = UInt64.ofNat k.val ∧
      (((flagsOf n.val k.val s >>> 32) &&& 1) == 0) = !s := by
  decide

theorem flags_add : ∀ n : Fin 17, ∀ k : Fin 16, ∀ s : Bool,
    flagsOf n.val k.val s + 1 = flagsOf n.val (k.val + 1) s := by
  decide

theorem flags_len : ∀ n : Fin 17, ∀ k : Fin 16, ∀ s : Bool,
    flagsOf n.val k.val s >>> 16 &&& 65535 = UInt64.ofNat n.val := by
  decide

/-! ### After the call -/

theorem fold_filter {α β ε : Type} {f : β → α → Except ε β} {p : α → Bool}
    (skip : ∀ d a, p a = false → f d a = .ok d) : ∀ (l : List α) (d : β), l.foldlM f d = (l.filter p).foldlM f d
  | [], _ => rfl
  | a :: l, d => by
    cases h : p a
    · rw [List.filter_cons_of_neg (by simp [h]), List.foldlM_cons, skip d a h]
      exact fold_filter skip l d
    · rw [List.filter_cons_of_pos h, List.foldlM_cons, List.foldlM_cons]
      cases f d a with
      | error _ => rfl
      | ok d' => exact fold_filter skip l d'

/-- What one asked market does: `j`, `k` are the places of the taker's and the loser's record. -/
structure Took1 (x : Query.Inputs (Fin 4)) (d : OfferCall.Done St) (e : TrailEntry) (i : Nat)
    (d' : OfferCall.Done St) : Prop where
  ran : ∃ (j : Nat) (T : ByteArray) (k : Nat) (M : ByteArray) (v : Stepped),
    call.place (Impl.TradeRecords.holdings (2 : Fin 4)) d.taker (call.idOf e) e.key = .ok (j, T) ∧
    call.place (Impl.TradeRecords.holdings (1 : Fin 4)) d.maker (call.idOf e) e.key = .ok (k, M) ∧
    (stepCalc d.state (call.legOf x i) (row.eval e.acct.data)
      (Impl.TradeRecords.position.eval (OfferCall.record (Impl.TradeRecords.holdings (2 : Fin 4)) T j))
      (Impl.TradeRecords.position.eval (OfferCall.record (Impl.TradeRecords.holdings (1 : Fin 4)) M k))).eval = .ok v ∧
    d' = { taker := OfferCall.put T (136 + j * 96) (Impl.TradeRecords.positionWords v.took.y)
           maker := OfferCall.put M (136 + k * 96) (Impl.TradeRecords.positionWords v.took.x)
           markets := d.markets ++ [(e.key, OfferCall.put e.acct.data 0 (Impl.TradeRecords.bookWords v.took.book))]
           used := d.used + 1, state := v.next }

theorem step_one {x : Query.Inputs (Fin 4)} {d d' : OfferCall.Done St} {e : TrailEntry} {i : Nat}
    (asked : call.traded x i = true) (ran : call.stepOne x x () d (e, i) = .ok d') : Took1 x d e i d' := by
  unfold OfferCall.stepOne at ran
  simp only [asked, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
  obtain ⟨⟨j, T⟩, placedT, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨⟨k, M⟩, placedM, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨v, step, ran⟩ := Join.bind_ok.mp ran
  refine ⟨j, T, k, M, v, placedT, placedM, step, ?_⟩
  simp only [call, perAnswer, Pure.pure, Except.pure, Except.ok.injEq] at ran
  rw [← ran]
  rfl

theorem step_counts {x : Query.Inputs (Fin 4)} {e : TrailEntry} {i : Nat} {d d' : OfferCall.Done St}
    (t : Took1 x d e i d') : d'.state.flags = d.state.flags + 1 := by
  obtain ⟨j, T, k, M, v, -, -, step, rfl⟩ := t.ran
  simp only [stepCalc, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at step
  obtain ⟨w, -, rfl⟩ := step
  rfl

theorem steps_count (x : Query.Inputs (Fin 4)) (n : Nat) (s : Bool) (hn : n ≤ 16) :
    ∀ (l : List (TrailEntry × Nat)) (k : Nat) (d d' : OfferCall.Done St), k + l.length ≤ 16 →
      (∀ a ∈ l, call.traded x a.2 = true) → d.state.flags = flagsOf n k s →
      l.foldlM (call.stepOne x x ()) d = .ok d' → d'.state.flags = flagsOf n (k + l.length) s
  | [], k, d, d', _, _, flags, ran => by
    cases ran
    simpa using flags
  | a :: l, k, d, d', le, all, flags, ran => by
    rw [List.length_cons] at le
    rw [List.foldlM_cons] at ran
    obtain ⟨m, one, rest⟩ := Join.bind_ok.mp ran
    have next := step_counts (step_one (e := a.1) (i := a.2) (all a List.mem_cons_self) one)
    rw [flags, flags_add ⟨n, by omega⟩ ⟨k, by omega⟩] at next
    rw [steps_count x n s hn l (k + 1) m d' (by omega) (fun b h => all b (List.mem_cons_of_mem _ h)) next rest,
      List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem step_skip (x : Query.Inputs (Fin 4)) (d : OfferCall.Done St) (a : TrailEntry × Nat)
    (no : call.traded x a.2 = false) : call.stepOne x x () d a = .ok d := by
  obtain ⟨e, i⟩ := a
  unfold OfferCall.stepOne
  simp only [show call.traded x i = false from no, Bool.not_false, ↓reduceIte]
  rfl

theorem top_skip (x : Query.Inputs (Fin 4)) (d : OfferCall.Done St) (a : TrailEntry × Nat)
    (no : call.traded x a.2 = false) : call.topBoth topUp x d a = .ok d := by
  obtain ⟨e, i⟩ := a
  unfold OfferCall.topBoth
  simp only [show call.traded x i = false from no, Bool.not_false, ↓reduceIte]
  rfl

/-- What the top-up leaves of the record in place `j`: an empty record is erased, any other stays. -/
def cleared (t : ByteArray) (j : Nat) : ByteArray :=
  let h := topUp.view.eval (OfferCall.record (Impl.TradeRecords.holdings (2 : Fin 4)) t j)
  if h.lock == 0 && h.raw == 0 && h.unpaid == 0 then
    (List.range 96).foldl (fun d k => d.set! (136 + j * 96 + k) 0) t
  else t

theorem top_record {a : Fin 4} {m : Bool} {d d' : ByteArray} {s s' : St} {id : UInt64} {key : Pubkey}
    (ran : call.topOne topUp m (Impl.TradeRecords.holdings a) d s id key = .ok (d', s')) :
    s' = s ∧ ∃ r, call.find (Impl.TradeRecords.holdings a) d id key = .ok r ∧
      (∀ j, r = some j → d' = cleared d j) := by
  unfold OfferCall.topOne at ran
  obtain ⟨r, found, ran⟩ := Join.bind_ok.mp ran
  cases r with
  | none =>
    cases ran
    exact ⟨rfl, none, found, nofun⟩
  | some j =>
    obtain ⟨v, computed, ran⟩ := Join.bind_ok.mp ran
    change Except.ok _ = Except.ok v at computed
    cases computed
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    refine ⟨ran.2.symm, some j, found, fun i h => ?_⟩
    cases h
    rw [← ran.1]
    rfl

/-- What the top-up does to the two records of the asked market. -/
structure Topped (x : Query.Inputs (Fin 4)) (d : OfferCall.Done St) (e : TrailEntry) (d' : OfferCall.Done St) :
    Prop where
  ran : ∃ (T M : ByteArray) (s s' : St),
    call.topOne topUp false (Impl.TradeRecords.holdings (2 : Fin 4)) d.taker d.state (call.idOf e) e.key = .ok (T, s) ∧
    call.topOne topUp true (Impl.TradeRecords.holdings (1 : Fin 4)) d.maker s (call.idOf e) e.key = .ok (M, s') ∧
    d' = { d with taker := T, maker := M, state := s' }

theorem top_one {x : Query.Inputs (Fin 4)} {d d' : OfferCall.Done St} {e : TrailEntry} {i : Nat}
    (asked : call.traded x i = true) (ran : call.topBoth topUp x d (e, i) = .ok d') : Topped x d e d' := by
  unfold OfferCall.topBoth at ran
  simp only [asked, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
  obtain ⟨⟨T, s⟩, taker, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨⟨M, s'⟩, maker, ran⟩ := Join.bind_ok.mp ran
  refine ⟨T, M, s, s', taker, maker, ?_⟩
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
  rw [← ran]

/-- A call that was accepted asked for exactly one passed market. -/
structure After (x : Query.Inputs (Fin 4)) (b : OfferCall.Asked Read St) (out : List (Pubkey × ByteArray))
    (n : Nat) (e : TrailEntry) (i : Nat) : Prop where
  len : b.read.len = 1 + 8 * UInt64.ofNat n
  at_ : (e, i) ∈ x.rest.zipIdx
  asked : call.legOf x i ≠ 0
  only : x.rest.zipIdx.filter (fun a => call.traded x a.2) = [(e, i)]
  after : ∃ (d1 d3 : OfferCall.Done St) (lockT mmT imT lockL mmL imL : UInt64),
    Took1 x ⟨(x.acct 2).data, (x.acct 1).data, [], 0, b.state⟩ e i d1 ∧ Topped x d1 e d3 ∧
    d1.state.capT = d3.state.capT ∧
    OfferCall.sumOf (Impl.TradeRecords.holdings (2 : Fin 4)) d3.taker 88 = .ok lockT ∧
    OfferCall.sumOf (Impl.TradeRecords.holdings (2 : Fin 4)) d3.taker 72 = .ok mmT ∧
    OfferCall.sumOf (Impl.TradeRecords.holdings (2 : Fin 4)) d3.taker 80 = .ok imT ∧
    OfferCall.sumOf (Impl.TradeRecords.holdings (1 : Fin 4)) d3.maker 88 = .ok lockL ∧
    OfferCall.sumOf (Impl.TradeRecords.holdings (1 : Fin 4)) d3.maker 72 = .ok mmL ∧
    OfferCall.sumOf (Impl.TradeRecords.holdings (1 : Fin 4)) d3.maker 80 = .ok imL ∧
    out = d3.markets ++
      [(x.key 2, OfferCall.put d3.taker 0 (atEnd.takerHead ⟨d3.state.capT, lockT, mmT, imT,
          d3.state.capL, lockL, mmL, imL⟩)),
        (x.key 1, OfferCall.put d3.maker 0 (atEnd.makerHead ⟨d3.state.capT, lockT, mmT, imT,
          d3.state.capL, lockL, mmL, imL⟩))]

theorem after_ok {x : Query.Inputs (Fin 4)} {b : OfferCall.Asked Read St} {out : List (Pubkey × ByteArray)}
    {n : Nat} {stale : Bool} (short : x.rest.length ≤ 16) (hn : n ≤ 16) (flags : b.state.flags = flagsOf n 0 stale)
    (ran : call.after x x b () = .ok out) : ∃ e i, After x b out n e i := by
  unfold OfferCall.after at ran
  dsimp only at ran
  obtain ⟨d1, stepped, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨s, settled, ran⟩ := Join.bind_ok.mp ran
  simp only [call, atEnd] at settled
  have kept : s = d1.state := (Except.ok.inj (show Except.ok d1.state = Except.ok s from settled)).symm
  rw [kept] at ran
  obtain ⟨d3, topped, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨takerSums, taker, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨makerSums, maker, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨v, checked, ran⟩ := Join.bind_ok.mp ran
  change x.rest.zipIdx.foldlM (call.stepOne x x ()) ⟨_, _, [], 0, b.state⟩ = .ok d1 at stepped
  change x.rest.zipIdx.foldlM (call.topBoth topUp x) d1 = .ok d3 at topped
  have skipped := fold_filter (f := call.stepOne x x ()) (p := fun a : TrailEntry × Nat => call.traded x a.2)
    (step_skip x)
  have passed_by := fold_filter (f := call.topBoth topUp x) (p := fun a : TrailEntry × Nat => call.traded x a.2)
    (top_skip x)
  rw [skipped] at stepped
  rw [passed_by] at topped
  have few : (x.rest.zipIdx.filter fun a => call.traded x a.2).length ≤ 16 :=
    Nat.le_trans (List.length_filter_le ..) (by rwa [List.length_zipIdx])
  have count_ := steps_count x n stale hn (x.rest.zipIdx.filter fun a => call.traded x a.2) 0 _ _
    (by rwa [Nat.zero_add]) (fun a h => (List.mem_filter.mp h).2) flags stepped
  rw [Nat.zero_add] at count_
  generalize found : x.rest.zipIdx.filter (fun a => call.traded x a.2) = F at *
  have keeps : ∀ (l : List (TrailEntry × Nat)) (d d' : OfferCall.Done St), (∀ a ∈ l, call.traded x a.2 = true) →
      l.foldlM (call.topBoth topUp x) d = .ok d' → d'.state = d.state := by
    intro l
    induction l with
    | nil =>
      intro d d' _ ran
      cases ran
      rfl
    | cons a l ih =>
      intro d d' all ran
      rw [List.foldlM_cons] at ran
      obtain ⟨m, one, rest⟩ := Join.bind_ok.mp ran
      obtain ⟨T, M, s1, s2, taker_, maker_, rfl⟩ :=
        (top_one (e := a.1) (i := a.2) (all a List.mem_cons_self) one).ran
      rw [ih _ _ (fun b h => all b (List.mem_cons_of_mem _ h)) rest]
      exact (top_record maker_).1.trans (top_record taker_).1
  have traded_ : ∀ a ∈ F, call.traded x a.2 = true := by
    intro a h
    rw [← found] at h
    exact (List.mem_filter.mp h).2
  have same : d3.state = d1.state := keeps F _ _ traded_ topped
  have three : ∀ (f : Nat → Except UInt64 UInt64) (l : List UInt64), List.mapM f [88, 72, 80] = .ok l →
      ∃ u v w, f 88 = .ok u ∧ f 72 = .ok v ∧ f 80 = .ok w ∧ l = [u, v, w] := by
    intro f l h
    simp only [List.mapM_cons, List.mapM_nil] at h
    cases h1 : f 88 with
    | error e => rw [h1] at h; cases h
    | ok u =>
      cases h2 : f 72 with
      | error e => rw [h1, h2] at h; cases h
      | ok v =>
        cases h3 : f 80 with
        | error e => rw [h1, h2, h3] at h; cases h
        | ok w =>
          rw [h1, h2, h3] at h
          exact ⟨u, v, w, rfl, rfl, rfl, (Except.ok.inj h).symm⟩
  obtain ⟨lockT, mmT, imT, t1, t2, t3, rfl⟩ := three _ _
    (show List.mapM (OfferCall.sumOf (Impl.TradeRecords.holdings (2 : Fin 4)) d3.taker) [88, 72, 80] =
      .ok takerSums from taker)
  obtain ⟨lockL, mmL, imL, m1, m2, m3, rfl⟩ := three _ _
    (show List.mapM (OfferCall.sumOf (Impl.TradeRecords.holdings (1 : Fin 4)) d3.maker) [88, 72, 80] =
      .ok makerSums from maker)
  simp only [call, atEnd, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure] at checked
  obtain ⟨_, one, _, length, value⟩ := checked
  have low := (flags_read ⟨n, by omega⟩ ⟨F.length, by omega⟩ stale).1
  dsimp only at low
  rw [← count_, ← same, beq_iff_eq.mp one] at low
  have single : F.length = 1 := by
    have := congrArg UInt64.toNat low
    rw [UInt64.toNat_ofNat_of_lt' (show F.length < 2 ^ 64 by omega)] at this
    exact this.symm
  obtain ⟨⟨e, i⟩, rfl⟩ := List.length_eq_one_iff.mp single
  have asked : call.traded x i = true := traded_ (e, i) List.mem_cons_self
  rw [List.foldlM_cons] at stepped topped
  obtain ⟨m1', step_, rest⟩ := Join.bind_ok.mp stepped
  cases rest
  obtain ⟨m2', top_, rest⟩ := Join.bind_ok.mp topped
  cases rest
  have len : b.read.len = 1 + 8 * UInt64.ofNat n := by
    have passed_ := flags_len ⟨n, by omega⟩ 1 stale
    have one_ : d1.state.flags = flagsOf n 1 stale := count_
    dsimp only at passed_
    rw [show ((1 : Fin 16).val) = 1 from rfl, ← one_, ← same] at passed_
    rw [← passed_]
    exact beq_iff_eq.mp length
  refine ⟨e, i, len, ?_, ?_, found, d1, d3, lockT, mmT, imT, lockL, mmL, imL, step_one asked step_, top_one asked top_,
    (congrArg St.capT same).symm, t1, t2, t3, m1, m2, m3, ?_⟩
  · have : (e, i) ∈ x.rest.zipIdx.filter fun a => call.traded x a.2 := by
      rw [found]
      exact List.mem_cons_self
    exact (List.mem_filter.mp this).1
  · exact bne_iff_ne.mp asked
  obtain ⟨u, check, ran⟩ := Join.bind_ok.mp ran
  have is : u = ⟨d3.state.capT, lockT, mmT, imT, d3.state.capL, lockL, mmL, imL⟩ := by
    simp only [call, atEnd, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure] at check
    obtain ⟨_, -, _, -, value⟩ := check
    exact value.symm
  rw [← is]
  exact (Except.ok.inj ran).symm

/-! ### Up to date -/

/-- A passed market is covered for each of the positions of the two. -/
theorem covered_position {p : Pubkey} {a : Fin 4} {x : Query.Inputs (Fin 4)}
    (accts : ∀ e ∈ x.rest, e.acct = c.acctOrEmpty e.key)
    (covered : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active ≠ 0 →
      ∃ e ∈ x.rest, call.find (Impl.TradeRecords.holdings a) (c.acctOrEmpty p).data (call.idOf e) e.key = .ok (some j))
    {l : Rec.Leg} (mem : l ∈ Positions.positions c p) :
    ∃ e ∈ x.rest, e.key = l.market ∧ e.acct.data = (c.acctOrEmpty l.market).data ∧ call.idOf e = l.marketId := by
  obtain ⟨mapped, used⟩ := List.mem_filter.mp mem
  obtain ⟨j, lt, rfl⟩ := List.mem_map.mp mapped
  obtain ⟨e, at_, found⟩ := covered j (List.mem_range.mp lt) (of_decide_eq_true used)
  have f := TradeTable.find_some found
  refine ⟨e, at_, f.2.2.2.symm, ?_, f.2.2.1.symm⟩
  rw [f.2.2.2, accts e at_]

theorem read_one {pid' dex p : Pubkey} (sane : Positions.Sane c pid' dex) (is : PortfolioOf c pid' dex p)
    {l : Rec.Leg} (mem : l ∈ Positions.positions c p) :
    TradeText.legsIn c p l.market = [l] ∧ TradeDone.read c p l.market = TradeDone.positionOf l := by
  have at_ : l ∈ TradeText.legsIn c p l.market := List.mem_filter.mpr ⟨mem, decide_eq_true rfl⟩
  have legs : TradeText.legsIn c p l.market = [l] := by
    rcases TradeDone.one_record (k := l.market) sane is with h | ⟨l', h, -, -⟩
    · rw [h] at at_
      cases at_
    · rw [h] at at_ ⊢
      rw [List.mem_singleton.mp at_]
  refine ⟨legs, ?_⟩
  unfold TradeDone.read
  rw [legs]

/-- A position that passed the first pass is settled and its lock is within its margin. -/
theorem settled_of {pid' dex p : Pubkey} (sane : Positions.Sane c pid' dex) (is : PortfolioOf c pid' dex p)
    {l : Rec.Leg} (mem : l ∈ Positions.positions c p) {d : ByteArray} (data : d = (c.acctOrEmpty l.market).data)
    {cap : UInt64}
    (up : (Impl.TradeRecords.upToDate (Impl.TradeRecords.marketAsk.eval d)
      (TradeDone.positionOf l) cap).eval = .ok ()) :
    (l.side ≠ SIDE_FLAT → l.entryK = Positions.index (marketAt c l.market) l.side ∧
      l.cachedMm.toNat = Positions.mm l (marketAt c l.market) ∧
      l.cachedIm.toNat = Positions.im l (marketAt c l.market)) ∧
      l.lockedMm ≤ l.cachedMm ∧ (cap ≠ 0 → l.lockedMm = l.cachedMm) := by
  unfold Impl.TradeRecords.upToDate at up
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_require] at up
  obtain ⟨units, hu, n, hn, mm, hmm, im, him, _, entry, _, mmIs, _, imIs, _, lock, full⟩ := up
  have mmEq : l.cachedMm = mm := beq_iff_eq.mp mmIs
  have imEq : l.cachedIm = im := beq_iff_eq.mp imIs
  have lock : l.lockedMm ≤ l.cachedMm := of_decide_eq_true lock
  have filled : cap ≠ 0 → l.lockedMm = l.cachedMm := fun free => by
    rw [ite_eq_left (bne_iff_ne.mpr free), Scalar.eval_ok_require] at full
    exact beq_iff_eq.mp full
  refine ⟨fun notFlat => ?_, lock, filled⟩
  have d2 : SIDE_LONG ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG := by decide
  have rules := (sane.2.1 p is).2.2.2 l mem
  have units_ : l.rawBasis ≠ 0 := fun e => notFlat (rules.2.2.2.2.1.mpr e)
  have tidy : TakeoverDone.Tidy l := ⟨rules.2.2.2.1, rules.2.2.2.2.1⟩
  have sum : (TradeDone.positionOf l).long + (TradeDone.positionOf l).short = l.rawBasis := TakeoverDone.units_of tidy
  have which : ((TradeDone.positionOf l).long = l.rawBasis ∧ (TradeDone.positionOf l).short = 0 ∧ l.side = SIDE_LONG) ∨
      ((TradeDone.positionOf l).long = 0 ∧ (TradeDone.positionOf l).short = l.rawBasis ∧ l.side = SIDE_SHORT) := by
    rcases rules.2.2.2.1 with flat | long | short
    · exact absurd flat notFlat
    · exact .inl ⟨by simp [TradeDone.positionOf, long], by simp [TradeDone.positionOf, long, d2.1], long⟩
    · exact .inr ⟨by simp [TradeDone.positionOf, short, d2.2], by simp [TradeDone.positionOf, short], short⟩
  have sides : Impl.TradeRecords.sideOf (Impl.TradeRecords.marketAsk.eval d) (TradeDone.positionOf l) =
      Proofs.TradeFill.sideOf (TradeDone.bookOf (marketAt c l.market)) (TradeDone.positionOf l).long
        (TradeDone.positionOf l).short := by
    subst data
    unfold Impl.TradeRecords.sideOf Proofs.TradeFill.sideOf
    simp only [Proofs.TradeFill.pick_eq]
    rcases which with ⟨a, b, -⟩ | ⟨a, b, -⟩
    · simp only [a, units_, ↓reduceIte]
      rfl
    · simp only [a, b, units_, ↓reduceIte]
      rfl
  have room : (TradeDone.positionOf l).long.toNat ≤ (marketAt c l.market).rawBasisLong.toNat ∧
      (TradeDone.positionOf l).short.toNat ≤ (marketAt c l.market).rawBasisShort.toNat := by
    have sums := sane.1 [p] (by simp) (fun q hq => List.mem_singleton.mp hq ▸ is) l.market rules.1
    have mine : (Positions.positions c p).filter (·.market = l.market) = [l] := (read_one sane is mem).1
    simp only [Positions.heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, mine] at sums
    obtain ⟨sL, sS, -⟩ := sums
    rcases which with ⟨a, b, side⟩ | ⟨a, b, side⟩
    · simp only [Positions.units, side, ite_true] at sL
      rw [a, b]
      exact ⟨sL, Nat.zero_le _⟩
    · simp only [Positions.units, side, ite_true] at sS
      rw [a, b]
      exact ⟨Nat.zero_le _, sS⟩
  have units_is := (DslArith.checkedAdd_exact hu).2.1
  have entryIs : l.entryK =
      (Impl.TradeRecords.sideOf (Impl.TradeRecords.marketAsk.eval d) (TradeDone.positionOf l)).k := by
    have held : units ≠ 0 := by rwa [units_is, sum]
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at entry
    exact entry.resolve_left held
  have contracts_ := Proofs.Settle.contractsOf_ok hn
  have margin := Proofs.Settle.marginFor_ok contracts_ hmm
  have initial := Proofs.Settle.marginFor_ok contracts_ him
  rw [sides, units_is] at margin initial
  rw [sides] at entryIs
  have holds : TradeDone.Holds l l.market l.marketId (TradeDone.positionOf l) := by
    refine ⟨⟨of_decide_eq_true (List.mem_filter.mp mem).2, rfl, rfl⟩, ?_, sum.symm, rfl, rfl, rfl, rfl, rfl⟩
    rcases which with ⟨a, b, side⟩ | ⟨a, b, side⟩
    · rw [a, ite_eq_left units_, side]
    · rw [a, b, ite_eq_right (by simp), ite_eq_left units_, side]
  subst data
  exact TradeDone.settled_record (t := TradeDone.termsOf (marketAt c l.market)) (old := marketAt c l.market)
    (m' := TradeDone.bookOf (marketAt c l.market)) holds notFlat
    (by rcases which with ⟨-, b, -⟩ | ⟨a, -, -⟩
        · exact .inr b
        · exact .inl a) rfl rfl room rfl entryIs
          (by change l.cachedMm.toNat = _; rw [mmEq]; exact margin)
          (by change l.cachedIm.toNat = _; rw [imEq]; exact initial)

theorem or_zero {a b : UInt64} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_or] at this
  exact ⟨UInt64.toNat_inj.mp (Nat.or_eq_zero_iff.mp this).1, UInt64.toNat_inj.mp (Nat.or_eq_zero_iff.mp this).2⟩

/-- What the takeover computes as payable is what the promises count. -/
theorem payable_is (d : ByteArray) {money : UInt64}
    (funds_is : money.toNat = Positions.funds (Rec.Market.readBytes d)) (u : UInt64) :
    (Impl.Settle.payable true (Impl.TradeRecords.isActive (byteArrayReadU64 d 0))
      (TradeDone.bookOf (Rec.Market.readBytes d)).pool money u).toNat =
    Positions.payable (Rec.Market.readBytes d) (Rec.Market.readBytes d).totalPosPnl.toNat u.toNat := by
  have a := TradeViews.active_is d
  rw [Proofs.Settle.payable_toNat, funds_is, a]
  have owed : (TradeDone.bookOf (Rec.Market.readBytes d)).pool.owed.toNat =
      (Rec.Market.readBytes d).totalPosPnl.toNat := rfl
  have pool : (TradeDone.bookOf (Rec.Market.readBytes d)).pool.cash.toNat =
      (Rec.Market.readBytes d).realizedPool.toNat := rfl
  rw [owed, pool]
  unfold Positions.payable
  by_cases active : (Rec.Market.readBytes d).status = STATUS_ACTIVE
  · have no : ¬ (Rec.Market.readBytes d).status ≠ STATUS_ACTIVE := fun c => c active
    simp only [beq_iff_eq.mpr active, true_and, no, ite_false, ite_true]
  · simp only [beq_eq_false_iff_ne.mpr active, Bool.false_eq_true, false_and, ite_false, ne_eq, active,
      not_false_eq_true, ite_true]

/-- The funds that `noPayableGain` computes. -/
theorem funds_is (d : ByteArray) {money : UInt64}
    (funds_ : (Impl.Settle.poolFunds ⟨0, 0, 0, 0, byteArrayReadU64 d 0 >>> 48,
      Impl.TradeRecords.isActive (byteArrayReadU64 d 0)⟩ (TradeDone.bookOf (Rec.Market.readBytes d)).pool).eval =
      .ok money) : money.toNat = Positions.funds (Rec.Market.readBytes d) := by
  have l := TradeViews.top_of d 0
  rw [TradeDone.poolFunds_toNat funds_]
  unfold Proofs.CreditSafe.fundsNat Positions.funds Positions.most
  dsimp only [TradeDone.bookOf]
  rw [l, UInt16.toNat_toUInt64]
  rfl

/-- What passed `noPayableGain`: nothing of either gain is payable. -/
theorem unpayable (d : ByteArray) {a b : UInt64}
    (ran : (noPayableGain (Impl.TradeRecords.marketAsk.eval d) a b).eval = .ok ()) :
    Positions.payable (Rec.Market.readBytes d) (Rec.Market.readBytes d).totalPosPnl.toNat a.toNat = 0 ∧
    Positions.payable (Rec.Market.readBytes d) (Rec.Market.readBytes d).totalPosPnl.toNat b.toNat = 0 := by
  unfold noPayableGain at ran
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_require] at ran
  obtain ⟨money, funds_, paid⟩ := ran
  change (Impl.Settle.poolFunds ⟨0, 0, 0, 0, byteArrayReadU64 d 0 >>> 48,
    Impl.TradeRecords.isActive (byteArrayReadU64 d 0)⟩ (TradeDone.bookOf (Rec.Market.readBytes d)).pool).eval =
      .ok money at funds_
  change (Impl.Settle.payable true (Impl.TradeRecords.isActive (byteArrayReadU64 d 0))
      (TradeDone.bookOf (Rec.Market.readBytes d)).pool money a |||
    Impl.Settle.payable true (Impl.TradeRecords.isActive (byteArrayReadU64 d 0))
      (TradeDone.bookOf (Rec.Market.readBytes d)).pool money b) == 0 at paid
  have one (u : UInt64) (zero : Impl.Settle.payable true (Impl.TradeRecords.isActive (byteArrayReadU64 d 0))
      (TradeDone.bookOf (Rec.Market.readBytes d)).pool money u = 0) :
      Positions.payable (Rec.Market.readBytes d) (Rec.Market.readBytes d).totalPosPnl.toNat u.toNat = 0 := by
    rw [← payable_is d (funds_is d funds_), zero]
    rfl
  obtain ⟨x, y⟩ := or_zero (beq_iff_eq.mp paid)
  exact ⟨one a x, one b y⟩

theorem up_to_date {pid' dex p : Pubkey} (sane : Positions.Sane c pid' dex) (is : PortfolioOf c pid' dex p)
    {x : Query.Inputs (Fin 4)} {a : Fin 4} {cap : UInt64} (capIs : cap = (portfolioAt c p).capital)
    (accts : ∀ e ∈ x.rest, e.acct = c.acctOrEmpty e.key)
    (covered : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active ≠ 0 →
      ∃ e ∈ x.rest, call.find (Impl.TradeRecords.holdings a) (c.acctOrEmpty p).data (call.idOf e) e.key = .ok (some j))
    (checked : ∀ e ∈ x.rest, (Impl.TradeRecords.upToDate (Impl.TradeRecords.marketAsk.eval e.acct.data)
        (TradeDone.read c p e.key) cap).eval = .ok () ∧
      Positions.payable (Rec.Market.readBytes e.acct.data) (Rec.Market.readBytes e.acct.data).totalPosPnl.toNat
        (TradeDone.read c p e.key).unpaid.toNat = 0) :
    Positions.UpToDate c p := by
  have each : ∀ l ∈ Positions.positions c p,
      ((l.side ≠ SIDE_FLAT → l.entryK = Positions.index (marketAt c l.market) l.side ∧
        l.cachedMm.toNat = Positions.mm l (marketAt c l.market) ∧
        l.cachedIm.toNat = Positions.im l (marketAt c l.market)) ∧
        l.lockedMm ≤ l.cachedMm ∧ (cap ≠ 0 → l.lockedMm = l.cachedMm)) ∧
      Positions.payable (marketAt c l.market) (marketAt c l.market).totalPosPnl.toNat l.posPnl.toNat = 0 := by
    intro l mem
    obtain ⟨e, at_, key, data, -⟩ := covered_position accts covered mem
    obtain ⟨up, paid⟩ := checked e at_
    have y : TradeDone.read c p e.key = TradeDone.positionOf l := key ▸ (read_one sane is mem).2
    rw [y] at up paid
    refine ⟨settled_of sane is mem data up, ?_⟩
    rw [data] at paid
    exact paid
  refine ⟨fun l mem notFlat => (each l mem).1.1 notFlat,
    fun l mem => ⟨(each l mem).2, (each l mem).1.2.1⟩, ?_⟩
  by_cases zero : (portfolioAt c p).capital = 0
  · exact .inl zero
  · exact .inr fun l mem => (each l mem).1.2.2 (capIs ▸ zero)

/-! ### The sums over the positions, and the age of the prices -/

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf marketAt portfolioAt

/-- A sum over the positions is the sum over the passed markets. -/
theorem sum_passed {pid' dex p : Pubkey} (sane : Positions.Sane c pid' dex) (is : PortfolioOf c pid' dex p)
    {x : Query.Inputs (Fin 4)} {a : Fin 4} (accts : ∀ e ∈ x.rest, e.acct = c.acctOrEmpty e.key)
    (once : (x.rest.map (·.key)).Nodup)
    (covered : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active ≠ 0 →
      ∃ e ∈ x.rest, call.find (Impl.TradeRecords.holdings a) (c.acctOrEmpty p).data (call.idOf e) e.key = .ok (some j))
    (F : Pubkey → UInt64 → Nat) (none_ : ∀ k, F k 0 = 0) :
    (x.rest.map fun e => F e.key (TradeDone.read c p e.key).unpaid).sum =
      ((Positions.positions c p).map fun l => F l.market l.posPnl).sum := by
  have outside : (Positions.positions c p).filter (·.market ∉ x.rest.map (·.key)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun l mem out => ?_
    obtain ⟨e, at_, key, -⟩ := covered_position accts covered mem
    exact of_decide_eq_true out (key ▸ List.mem_map_of_mem at_)
  rw [TradeDone.sum_split (fun l => F l.market l.posPnl) _ once, outside, List.map_nil, List.sum_nil, Nat.add_zero,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  dsimp only [Function.comp]
  rcases TradeDone.one_record (k := e.key) sane is with h | ⟨l, h, -, key⟩
  · have none' : (Positions.positions c p).filter (fun l => decide (l.market = e.key)) = [] := h
    have zero : (TradeDone.read c p e.key).unpaid = 0 := by
      unfold TradeDone.read
      rw [h]
    rw [none', zero, none_]
    rfl
  · have one' : (Positions.positions c p).filter (fun l => decide (l.market = e.key)) = [l] := h
    have is_ : (TradeDone.read c p e.key).unpaid = l.posPnl := by
      unfold TradeDone.read
      rw [h]
      rfl
    rw [one', is_, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, key]

theorem young_iff (m : Rec.Market) : youngM c m = true ↔ Positions.Young c m := by
  have gap : (Impl.Settle.excess c.slot m.lastOracleSlot).toNat = c.slot.toNat - m.lastOracleSlot.toNat := by
    unfold Impl.Settle.excess
    split
    · next h => exact UInt64.toNat_sub_of_le _ _ h
    · next h =>
      rw [UInt64.le_iff_toNat_le] at h
      change 0 = _
      omega
  unfold youngM Impl.Portfolio.young Positions.Young
  rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.le_iff_toNat_le, gap]
  exact and_congr_right fun _ => by omega

theorem priced_iff {pid' dex p : Pubkey} (sane : Positions.Sane c pid' dex) (is : PortfolioOf c pid' dex p)
    {x : Query.Inputs (Fin 4)} {a : Fin 4} (accts : ∀ e ∈ x.rest, e.acct = c.acctOrEmpty e.key)
    (covered : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active ≠ 0 →
      ∃ e ∈ x.rest, call.find (Impl.TradeRecords.holdings a) (c.acctOrEmpty p).data (call.idOf e) e.key =
        .ok (some j)) :
    x.rest.any (staleAt c p) = false ↔ Positions.Priced c p := by
  have d : SIDE_LONG ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG := by decide
  -- a position that is not flat has contracts, and the other way round
  have open_ : ∀ l ∈ Positions.positions c p,
      (l.side ≠ SIDE_FLAT ↔ (TradeDone.positionOf l).long ||| (TradeDone.positionOf l).short ≠ 0) := by
    intro l mem
    have rules := (sane.2.1 p is).2.2.2 l mem
    have sum : (TradeDone.positionOf l).long + (TradeDone.positionOf l).short = l.rawBasis :=
      TakeoverDone.units_of ⟨rules.2.2.2.1, rules.2.2.2.2.1⟩
    constructor
    · intro notFlat zero
      have z := or_zero zero
      rw [z.1, z.2] at sum
      exact notFlat (rules.2.2.2.2.1.mpr (sum.symm.trans (UInt64.add_zero 0)))
    · intro some_ flat
      apply some_
      have raw := rules.2.2.2.2.1.mp flat
      rcases rules.2.2.2.1 with f | long | short
      · have flat_ne : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT := by decide
        simp [TradeDone.positionOf, f, flat_ne.1, flat_ne.2]
      · simp [TradeDone.positionOf, long, d.1, raw]
      · simp [TradeDone.positionOf, short, d.2, raw]
  rw [List.any_eq_false]
  constructor
  · intro fresh l mem notFlat m active
    obtain ⟨e, at_, key, -⟩ := covered_position accts covered mem
    have y : TradeDone.read c p e.key = TradeDone.positionOf l := key ▸ (read_one sane is mem).2
    have no := fresh e at_
    unfold staleAt mkt at no
    rw [y, key, beq_iff_eq.mpr active, bne_iff_ne.mpr ((open_ l mem).mp notFlat)] at no
    refine (young_iff _).mp ?_
    simpa using no
  · intro priced e at_ stale
    unfold staleAt mkt at stale
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at stale
    obtain ⟨⟨active, old⟩, units⟩ := stale
    unfold TradeDone.read at units
    rcases TradeDone.one_record (k := e.key) sane is with h | ⟨l, h, mem, key⟩
    · rw [h] at units
      exact units rfl
    · rw [h] at units
      have young := priced l mem ((open_ l mem).mpr units)
      rw [key] at young
      rw [(young_iff _).mpr (young active)] at old
      exact Bool.noConfusion old

/-! ### The accepted call -/

/-- The place that the program takes for a passed market holds what the promises read there. -/
theorem placed_read {pid' dex p : Pubkey} (sane : Positions.Sane c pid' dex) (is : PortfolioOf c pid' dex p)
    {e : TrailEntry} (acct : e.acct = c.acctOrEmpty e.key) (a : Fin 4) {j : Nat} {T : ByteArray}
    (ok : call.place (Impl.TradeRecords.holdings a) (c.acctOrEmpty p).data (call.idOf e) e.key = .ok (j, T)) :
    Impl.TradeRecords.position.eval (OfferCall.record (Impl.TradeRecords.holdings a) T j) =
      TradeDone.read c p e.key := by
  have size : (c.acctOrEmpty p).data.size = 904 := is.2.1
  rw [TradeViews.position_eval]
  rcases TradeTable.placed size ok with ⟨found, rfl⟩ | ⟨found, lt', free', upd⟩
  · rw [← (read_is sane is acct a found).1]
    exact (TradeViews.position_eval a _ j).symm
  · rw [upd.now, (sane.2.1 p is).2.1 j lt' free', TradeRows.opened_position, ← (read_is sane is acct a found).1]
    exact TradeViews.position_zeros.symm

theorem inj_of_nodup {α β : Type} {g : α → β} : ∀ (l : List α), (l.map g).Nodup → ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b
  | [], _, _, ha, _, _, _ => nomatch ha
  | y :: l, nd, a, ha, b, hb, same => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp ha with ea | ea <;> rcases List.mem_cons.mp hb with eb | eb
    · rw [ea, eb]
    · exact absurd (List.mem_map.mpr ⟨b, eb, (ea ▸ same).symm⟩) nd.1
    · exact absurd (List.mem_map.mpr ⟨a, ea, eb ▸ same⟩) nd.1
    · exact inj_of_nodup l nd.2 a ea b eb same

theorem rows_ok {pid' dex p : Pubkey} (sane : Positions.Sane c pid' dex) (is : PortfolioOf c pid' dex p) :
    TradeRows.Good (c.acctOrEmpty p).data := by
  have each := sane.2.1 p is
  refine ⟨is.2.1, each.2.1, fun i hi j hj ui uj same => ?_⟩
  have once := each.2.2.1
  unfold Positions.positions at once
  rw [List.filter_map, List.map_map] at once
  exact inj_of_nodup _ once i (List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true ui⟩) j
    (List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true uj⟩) same

theorem sum_without {l : List Rec.Leg} (k : Pubkey) (g : Rec.Leg → Nat) :
    (l.map fun q => if q.market = k then 0 else g q).sum = ((l.filter (·.market ∉ [k])).map g).sum := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    by_cases h : q.market = k
    · rw [List.map_cons, List.sum_cons, ite_eq_left h, Nat.zero_add, ih, List.filter_cons_of_neg (by simp [h])]
    · rw [List.map_cons, List.sum_cons, ite_eq_right h, ih, List.filter_cons_of_pos (by simp [h]), List.map_cons,
        List.sum_cons]

end Percolator.Core.Proofs.TakeoverRan
