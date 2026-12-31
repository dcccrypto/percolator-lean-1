import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.BeforeWorks
import Percolator.Core.Proofs.TradeWithMatcherRun

/-!
# The first pass of an allowed Op 23 succeeds

`before_ok`: a call that is `Allowed` passes everything that the program checks before it asks the matcher.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherBefore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (Call)
open Percolator.Core.Impl.TradeWithMatcher (call offerCalc)
open Percolator.Core.Impl.TradeRecords (marketAsk sideOf upToDate)
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Proofs.TradeFolds (idAt)
open Percolator.Core.Proofs.TradeFirstPass (idOf_eq)
open Percolator.Core.Proofs.TradeRows (held)
open Percolator.Core.Proofs.TradeWithMatcherAfter (isLook)
open Percolator.Core.Proofs.TradeWithMatcherRun (seen lineOf orders_are rest_keys)
open Percolator.Core.Proofs.CheckedCall (Listed)

/-! ### One row of the request -/

/-- A position that is up to date has a number of contracts, rounded down too. -/
theorem worth_ok {m : Impl.TradeRecords.MarketAsk} {q : Position} {cap : UInt64}
    (fresh : (upToDate m q cap).eval = .ok ()) : ∃ had contracts, (checkedAdd q.long q.short).eval = .ok had ∧
      (Impl.TradeFill.worth (sideOf m q) had).eval = .ok contracts := by
  simp only [upToDate, Scalar.eval_ok_bind] at fresh
  obtain ⟨had, sum, up, ceil, -⟩ := fresh
  refine ⟨had, ?_⟩
  unfold Impl.Settle.contractsOf at ceil
  unfold Impl.TradeFill.worth
  rw [Scalar.eval_ite] at ceil ⊢
  split
  · exact ⟨had, sum, rfl⟩
  · next no =>
    rw [ite_eq_right no] at ceil
    obtain ⟨some, small, -⟩ := (mulDivCeil_eval_ok_iff ..).mp ceil
    have floor : had.toNat * (sideOf m q).contracts.toNat / (sideOf m q).units.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_div_right (by omega)) small
    obtain ⟨v, ok⟩ := TradeWorks.floor_works some floor
    exact ⟨v, sum, ok⟩

theorem row_works {d : ByteArray} (limits : Limits (Rec.Market.readBytes d)) {buys : UInt8} {qty limit slot : UInt64}
    {q : Position} {cap : UInt64} (some : limit ≠ 0) (fresh : (upToDate (marketAsk.eval d) q cap).eval = .ok ()) :
    ∃ r, (offerCalc buys qty limit slot (marketAsk.eval d) q).eval = .ok r := by
  obtain ⟨had, contracts, sum, worth⟩ := worth_ok fresh
  have le : (marketAsk.eval d).mmBps ≤ (marketAsk.eval d).imBps := by
    rw [TradeLook.ask_eval]
    exact limits.2.2.2.2.2.2.2.2.1.2.1
  have sub := (checkedSub_eval_ok_iff (marketAsk.eval d).imBps (marketAsk.eval d).mmBps Err.arithmeticOverflow
    _).mpr ⟨UInt64.le_iff_toNat_le.mp le, rfl, Settle.sub_toNat (UInt64.le_iff_toNat_le.mp le)⟩
  simp only [offerCalc, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, bne_iff_ne]
  exact ⟨_, (), some, had, sum, contracts, worth, _, sub, rfl⟩

/-- One market: if `look` succeeds, and in a traded market the row for the quoter after it, then the market passes. -/
theorem askOne_works {n : Nat} {len : UInt64} {la : Nat} {L A γ o : Type} {h : TradeFolds.Trade n len la L A γ o}
    {a b : Fin n} {both : Bool} (is : TradeFirstPass.IsLook h a b both) {x : Query.Inputs (Fin n)}
    (goodT : TradeRows.Good (x.acct a).data) (goodM : TradeRows.Good (x.acct b).data)
    (T : Listed h (x.acct a).data x.rest) (M : Listed h (x.acct b).data x.rest)
    {c : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St} {p : TrailEntry × Nat} (mem : p.1 ∈ x.rest)
    {s : Impl.TradeRecords.St} (looked : (h.asks.look c.state c.read (h.legOf x p.2) (marketAsk.eval p.1.acct.data)
      (held (x.acct a).data (idAt p.1)) (held (x.acct b).data (idAt p.1))).eval = .ok s)
    (offer : h.traded x p.2 = true → ∃ w, (h.asks.offer s c.read (h.legOf x p.2) (marketAsk.eval p.1.acct.data)
      (held (x.acct a).data (idAt p.1)) (held (x.acct b).data (idAt p.1))).eval = .ok w) :
    ∃ c', h.askOne x c p = .ok c' := by
  obtain ⟨e, i⟩ := p
  obtain ⟨r1, f1⟩ := T.find_ok (a := a) mem
  obtain ⟨r2, f2⟩ := M.find_ok (a := b) mem
  have s1 := (TradeFirstPass.seen is.position goodT f1).1
  have s2 := (TradeFirstPass.seen is.position goodM f2).1
  rw [idOf_eq is] at f1 f2 s1 s2
  have tAcc : (Impl.TradeRecords.holdings a).acc = a := rfl
  have mAcc : (Impl.TradeRecords.holdings b).acc = b := rfl
  unfold OfferCall.askOne
  simp only [is.taker, is.maker, is.row, idOf_eq is, tAcc, mAcc, f1, f2, Bind.bind, Except.bind]
  rw [s1, s2, looked]
  dsimp only
  by_cases t : h.traded x i = true
  · rw [ite_eq_left t]
    obtain ⟨w, ok⟩ := offer t
    exact ⟨_, by rw [ok]; rfl⟩
  · rw [ite_eq_right t]
    exact ⟨_, rfl⟩

/-! ### The accounts -/

/-- What has to be true of the world, as far as the first pass asks. -/
structure Ready23 (t : Call) (vault : Pubkey) : Prop where
  accounts : t.Accounts
  sane : Sane t.c t.pid t.dex.key
  backed : VaultCovers t.c t.pid t.dex.key vault
  once : (t.metas.map (·.key)).Nodup
  taker : Fresh t.c t.taker.key (t.orders.map (·.market))
  maker : Fresh t.c t.maker.key []
  limits : ∀ o ∈ t.orders, o.price ≠ 0
  few : t.orders.length ≤ 8

variable {t : Call} {vault : Pubkey}

/-- The seven named accounts pass the checks. -/
theorem read_works (g : Ready23 t vault) (count : 7 ≤ t.metas.length) :
    ∃ a, (guardedRead call.reads.specs Err.invalidAccountData call.reads.distinct call.reads.read).eval
        (seen t count) = .ok a ∧
      a.capT = (portfolioAt t.c t.taker.key).capital ∧ a.capM = (portfolioAt t.c t.maker.key).capital := by
  obtain ⟨two, -, wA, wB, wC, -, -, dex, isA, isB, signA, ownA, ownB, ctx, some, ctxOwner, live, size, -, token,
    token22, sysvar, -⟩ := g.accounts
  have solA := g.sane.2.2.2 t.taker.key (.inr (.inr isA))
  have solB := g.sane.2.2.2 t.maker.key (.inr (.inr isB))
  have small : ((seen t count).acct 5).data.size < 2 ^ 64 := (TradeChain.from_inputs t.pid t.fits count).small.1 5
  have specs : ∀ p ∈ call.reads.specs, p.2.Sat (seen t count) p.1 := by
    intro p hp
    change p ∈ [(0, Impl.TradeRecords.dexSpec), (1, Impl.TradeRecords.portfolioSpec),
      (3, Impl.TradeRecords.portfolioSpec),
      (5, { writable := true, minSize := UInt64.ofNat MatcherAnswerAt.size })] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact CheckedCall.dex_ok (x := seen t count) (i := 0) dex rfl
        (g.sane.2.2.2 _ (.inl ⟨rfl, dex.1, dex.2.1, dex.2.2⟩))
    · exact CheckedCall.portfolio_ok (x := seen t count) (i := 1) (dex := t.dex.key) isA rfl solA wA
    · exact CheckedCall.portfolio_ok (x := seen t count) (i := 3) (dex := t.dex.key) isB rfl solB wB
    · refine ⟨fun _ => wC, nofun, trivial, fun _ => ?_, nofun, nofun, nofun, nofun⟩
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' small]
      exact size
  refine ⟨⟨(portfolioAt t.c t.taker.key).capital, (portfolioAt t.c t.maker.key).capital,
    byteArrayReadU64 ((seen t count).acct 5).data (UInt64.ofNat MatcherAnswerAt.number).toNat⟩, ?_, rfl, rfl⟩
  refine (guardedRead_eval_ok_iff ..).mpr ⟨specs, fun p hp => ?_, ?_⟩
  · change p ∈ [(1, 3)] at hp
    rw [List.mem_singleton.mp hp]
    exact two
  change (Impl.TradeWithMatcher.reads.read).eval (seen t count) = .ok _
  unfold Impl.TradeWithMatcher.reads Impl.requireNotTokenProgram Impl.requireInstructionsSysvar
  dsimp only
  have check (b : Bool) (e : UInt64) (yes : b = true) :
      (Query.check (ι := Fin 7) (l := (1 : UInt64).toNat) b e).eval (seen t count) = .ok () := by
    rw [yes]
    rfl
  have s2 : (seen t count).signer 2 = true := decide_eq_true signA
  have key : byteArrayReadPubkey ((seen t count).acct 3).data Rec.Portfolio.matcherCtxOff.toNat = t.ctx.key := ctx
  have differ {k k' : Pubkey} (ne : k ≠ k') : (Impl.keyDiff k k' != 0) = true := by
    refine bne_iff_ne.mpr fun zero => ne ?_
    unfold Impl.keyDiff at zero
    simp only [TradeFirstPass.or_zero, UInt64.xor_eq_zero_iff] at zero
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := zero
    cases k
    cases k'
    dsimp only at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
  have sys : (seen t count).key 6 = DslIxSysvar.sysvarInstructionsId := sysvar
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ s2, ?_⟩⟩
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ (decide_eq_true isA.2.2.2), ?_⟩⟩
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ (decide_eq_true isB.2.2.2), ?_⟩⟩
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ (decide_eq_true ownA), ?_⟩⟩
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ ?_, ?_⟩⟩
  · rw [Bool.not_eq_true', decide_eq_false_iff_not]
    exact ownB
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨_, rfl,
    query_bind.mpr ⟨(), check _ _ ?_, ?_⟩⟩⟩⟩⟩
  · rw [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro zero
    simp only [TradeFirstPass.or_zero] at zero
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := zero
    refine some (key.symm.trans ?_)
    unfold byteArrayReadPubkey Pubkey.zero
    rw [Pubkey.mk.injEq]
    exact ⟨h0, h1, h2, h3⟩
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ (decide_eq_true ctx), ?_⟩⟩
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ (decide_eq_true ctxOwner), ?_⟩⟩
  refine query_bind.mpr ⟨(), (Query.requireLamports_eval_ok_iff ..).mpr live, ?_⟩
  refine query_bind.mpr ⟨(), query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ (differ token),
    check _ _ (differ token22)⟩⟩, ?_⟩
  refine query_bind.mpr ⟨(), query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ ?_, query_bind.mpr ⟨(), check _ _ ?_,
    query_bind.mpr ⟨(), check _ _ ?_, check _ _ ?_⟩⟩⟩⟩, ?_⟩
  · exact beq_iff_eq.mpr (congrArg Pubkey.w0 sys)
  · exact beq_iff_eq.mpr (congrArg Pubkey.w1 sys)
  · exact beq_iff_eq.mpr (congrArg Pubkey.w2 sys)
  · exact beq_iff_eq.mpr (congrArg Pubkey.w3 sys)
  exact query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨_, rfl, rfl⟩⟩⟩

/-- A passed account: what it holds, a market of this DEX with its own number. -/
structure Entry (t : Call) (count : 7 ≤ t.metas.length) (e : TrailEntry) : Prop where
  acct : e.acct = t.c.acctOrEmpty e.key
  market : MarketOf t.c t.pid t.dex.key e.key
  number : (marketAt t.c e.key).marketId ≠ 0
  fresh : e.dup = false
  written : e.writable = true

theorem entries (g : Ready23 t vault) (count : 7 ≤ t.metas.length) :
    ∀ e ∈ (seen t count).rest, Entry t count e := by
  intro e mem
  obtain ⟨j, late, is⟩ := mem_trailingEntries mem
  have key : e.key = t.metas[j].key := by rw [is]; rfl
  have listed : e.key ∈ t.keys := by
    rw [← rest_keys t count]
    exact List.mem_map_of_mem mem
  obtain ⟨-, -, -, -, -, written, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, passed⟩ := g.accounts
  obtain ⟨m, inMarkets, same⟩ := List.mem_map.mp listed
  refine ⟨by rw [is]; rfl, (passed.2.1 _ listed).1, (passed.2.1 _ listed).2, ?_, ?_⟩
  · rw [is]
    refine decide_eq_false fun taken => ?_
    obtain ⟨meta_, at_, eq⟩ := List.mem_map.mp taken
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp at_
    have small : i < t.metas.length := by omega
    have : i = j.val := (List.Nodup.getElem_inj g.once (hi := by simpa using small)
      (hj := by simp)).mp (by
        rw [List.getElem_map, List.getElem_map]
        exact eq)
    omega
  · have w := written m inMarkets
    rw [is] at same ⊢
    obtain ⟨meta_, inMetas, rfl⟩ := List.mem_map.mp inMarkets
    change metaIsWritable t.metas _ = true
    change metaIsWritable t.metas meta_.key = true at w
    change metaIsWritable t.metas t.metas[j].key = true
    rw [show t.metas[j].key = meta_.key from same.symm]
    exact w

/-- **The first pass succeeds.** -/
theorem before_ok (g : Ready23 t vault) (count : 7 ≤ t.metas.length) :
    ∃ asked, call.before (seen t count) t.c.slot = .ok asked := by
  obtain ⟨a, read, capT, capM⟩ := read_works g count
  have each := entries g count
  obtain ⟨-, -, -, -, -, -, size, -, isA, isB, -, -, -, -, -, -, -, -, -, -, -, -, passed⟩ := g.accounts
  obtain ⟨atMost, -, ascending, all⟩ := passed
  have keys := rest_keys t count
  have length : (seen t count).rest.length = t.keys.length := by rw [← keys, List.length_map]
  have idIs : ∀ e ∈ (seen t count).rest, idAt e = (marketAt t.c e.key).marketId := by
    intro e mem
    unfold idAt
    rw [(each e mem).acct]
    rfl
  have numbers : ((seen t count).rest.map idAt).map UInt64.toNat =
      t.keys.map fun k => (marketAt t.c k).marketId.toNat := by
    rw [← keys, List.map_map, List.map_map]
    exact List.map_congr_left fun e mem => congrArg UInt64.toNat (idIs e mem)
  have up : ((seen t count).rest.map idAt).Pairwise (fun a b => a.toNat < b.toNat) :=
    List.pairwise_map.mp (numbers ▸ ascending)
  have ids : ((seen t count).rest.map idAt).Nodup := up.imp fun lt eq => by
    rw [eq] at lt
    omega
  have records (p : Pubkey) (isP : PortfolioOf t.c t.pid t.dex.key p) (hp : p ∈ [t.taker.key, t.maker.key]) :
      Listed call (t.c.acctOrEmpty p).data (seen t count).rest := by
    refine BeforeWorks.listed_of isLook g.sane isP ids (fun e mem => (each e mem).acct) fun r mine => ?_
    have := all p hp r mine
    change r.market ∈ t.keys at this
    rw [← keys] at this
    exact List.mem_map.mp this
  have A := records t.taker.key isA List.mem_cons_self
  have B := records t.maker.key isB (List.mem_cons_of_mem _ List.mem_cons_self)
  -- the money of the passed markets fits, so both credits do
  have nodup : t.keys.Nodup := (List.pairwise_map.mp ascending).imp fun lt e => by
    rw [e] at lt
    exact Nat.lt_irrefl _ lt
  have money := BeforeWorks.money_fits g.backed nodup fun k hk => by
    rw [← keys] at hk
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hk
    exact (each e mem).market
  rw [← keys, List.map_map] at money
  have one (e : TrailEntry) (mem : e ∈ (seen t count).rest) :
      (marketAt t.c e.key).crossMarginBuffer.toNat + (marketAt t.c e.key).realizedPool.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (PortfolioMoney.le_sum (f := fun e : TrailEntry =>
      (marketAt t.c e.key).crossMarginBuffer.toNat + (marketAt t.c e.key).realizedPool.toNat) mem) money
  have fits (p : Pubkey) (isP : PortfolioOf t.c t.pid t.dex.key p)
      (L : Listed call (t.c.acctOrEmpty p).data (seen t count).rest) :
      BeforeWorks.credits call (seen t count) (t.c.acctOrEmpty p).data (seen t count).rest.zipIdx < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt ?_ money
    have firsts : (seen t count).rest.zipIdx.map (·.1) = (seen t count).rest := List.zipIdx_map_fst ..
    have dropped (q : TrailEntry × Nat → Bool) (g : TrailEntry × Nat → Nat) : ∀ l : List (TrailEntry × Nat),
        ((l.filter q).map g).sum ≤ (l.map g).sum := fun l => by
      induction l with
      | nil => exact Nat.le_refl _
      | cons x l ih =>
        rw [List.filter_cons]
        split <;> simp only [List.map_cons, List.sum_cons] <;> omega
    refine Nat.le_trans (dropped _ _ _) ?_
    refine Nat.le_trans (TradeCalls.sum_mono (g := fun p : TrailEntry × Nat =>
      (marketAt t.c p.1.key).crossMarginBuffer.toNat + (marketAt t.c p.1.key).realizedPool.toNat) fun q hq => ?_) ?_
    · have mem : q.1 ∈ (seen t count).rest := firsts ▸ List.mem_map_of_mem hq
      exact BeforeWorks.credit_le g.sane isP (each _ mem).acct (each _ mem).market
        fun j lt used id => L.key mem lt used id
    · rw [show (fun p : TrailEntry × Nat => (marketAt t.c p.1.key).crossMarginBuffer.toNat +
          (marketAt t.c p.1.key).realizedPool.toNat) = (fun e : TrailEntry =>
          (marketAt t.c e.key).crossMarginBuffer.toNat + (marketAt t.c e.key).realizedPool.toNat) ∘ (·.1) from rfl,
        ← List.map_map, firsts]
      exact Nat.le_refl _
  -- a market that is not traded is not in one of the orders
  have untraded (e : TrailEntry) (i : Nat) (mem : (e, i) ∈ (seen t count).rest.zipIdx)
      (no : call.traded (seen t count) i = false) : e.key ∉ t.orders.map (·.market) := by
    intro listed
    rw [orders_are t count, List.map_map] at listed
    obtain ⟨⟨f, k⟩, traded, same⟩ := List.mem_map.mp listed
    obtain ⟨inside, yes⟩ := List.mem_filter.mp traded
    have at_ (e : TrailEntry) (i : Nat) (m : (e, i) ∈ (seen t count).rest.zipIdx) :
        ∃ h : i < t.keys.length, t.keys[i] = e.key := by
      obtain ⟨lt, is⟩ := List.mem_zipIdx' m
      refine ⟨by omega, ?_⟩
      simp only [← keys, List.getElem_map, ← is]
    obtain ⟨h1, e1⟩ := at_ e i mem
    obtain ⟨h2, e2⟩ := at_ f k inside
    have : k = i := (List.Nodup.getElem_inj nodup (hi := h2) (hj := h1)).mp (by
      rw [e1, e2]
      exact same)
    subst this
    rw [no] at yes
    cases yes
  have few : ((seen t count).rest.zipIdx.filter fun p => call.traded (seen t count) p.2).length ≤ 8 := by
    have := g.few
    rwa [orders_are t count, List.length_map] at this
  refine BeforeWorks.before_works isLook ⟨rfl, rfl⟩ (x := seen t count) (slot := t.c.slot) (r := a) ?_ ?_ read
    (fun e mem => ?_) (fun e mem => ?_) up ?_ ?_ A B ?_ (fits _ isA A) (fits _ isB B) few
  · change (seen t count).rest.length ≤ 16
    omega
  · change 1 + (seen t count).rest.length * 18 ≤ t.ix.size
    have : t.markets.length = t.keys.length := (List.length_map ..).symm
    omega
  · have f := each e mem
    exact CheckedCall.admit_ok (d := 0) rfl rfl f.acct f.fresh f.written f.market
      (g.sane.2.2.2 _ (.inr (.inl f.market)))
  · rw [idIs e mem]
    exact (each e mem).number
  · exact BeforeWorks.good_of g.sane isA
  · exact BeforeWorks.good_of g.sane isB
  -- one market
  intro p mem c readIs room
  obtain ⟨e, i⟩ := p
  have inRest : e ∈ (seen t count).rest := by
    obtain ⟨lt, is⟩ := List.mem_zipIdx' mem
    exact is ▸ List.getElem_mem _
  have f := each e inRest
  have goodA := BeforeWorks.good_of g.sane isA
  have goodB := BeforeWorks.good_of g.sane isB
  have up (p : Pubkey) (isP : PortfolioOf t.c t.pid t.dex.key p)
      (L : Listed call (t.c.acctOrEmpty p).data (seen t count).rest) (cap : UInt64)
      (free : cap = (portfolioAt t.c p).capital) {except : List Pubkey} (fresh : Fresh t.c p except)
      (out : e.key ∉ except) :=
    BeforeWorks.fresh_held g.sane isP f.acct f.market (fun j lt used id => L.key inRest lt used id)
      (fun l mine at_ => by
        have h := fresh l mine (at_ ▸ out)
        exact ⟨h.1, h.2.1, h.2.2⟩) free
  have upB := up _ isB B c.read.capM (by rw [readIs, capM]) g.maker List.not_mem_nil
  have look : ∃ v, (Impl.TradeWithMatcher.lookCalc c.read.capT c.read.capM (call.legOf (seen t count) i).qty
      c.state.slot c.state.counts c.state.credT c.state.credM (marketAsk.eval e.acct.data)
      (held (t.c.acctOrEmpty t.taker.key).data (idAt e))
      (held (t.c.acctOrEmpty t.maker.key).data (idAt e))).eval = .ok v := by
    unfold Impl.TradeWithMatcher.lookCalc
    by_cases none : (call.legOf (seen t count) i).qty = 0
    · have no : call.traded (seen t count) i = false := by
        change ((call.legOf (seen t count) i).qty != 0) = false
        rw [none]
        rfl
      have upA := up _ isA A c.read.capT (by rw [readIs, capT]) g.taker (untraded e i mem no)
      obtain ⟨x, okX, isX⟩ := BeforeWorks.look_credit g.sane f.acct f.market (one e inRest)
        (t.c.acctOrEmpty t.taker.key).data
      obtain ⟨y, okY, isY⟩ := BeforeWorks.look_credit g.sane f.acct f.market (one e inRest)
        (t.c.acctOrEmpty t.maker.key).data
      have fit := room no
      have addX : c.state.credT.toNat + x.toNat < 2 ^ 64 := by rw [isX]; exact fit.1
      have addY : c.state.credM.toNat + y.toNat < 2 ^ 64 := by rw [isY]; exact fit.2
      rw [ite_eq_left (beq_iff_eq.mpr none)]
      simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨_, (), upB, (), upA, x, okX, y, okY,
        _, (checkedAdd_eval_ok_iff ..).mpr ⟨addX, rfl, Settle.add_toNat addX⟩,
        _, (checkedAdd_eval_ok_iff ..).mpr ⟨addY, rfl, Settle.add_toNat addY⟩, rfl⟩
    · rw [ite_eq_right fun h => none (beq_iff_eq.mp h)]
      simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨_, (), upB, rfl⟩
  obtain ⟨v, looked⟩ := look
  let s : Impl.TradeRecords.St := { c.state with counts := v.1, credT := v.2.1, credM := v.2.2 }
  have lookOk : (call.asks.look c.state c.read (call.legOf (seen t count) i) (marketAsk.eval e.acct.data)
      (held (t.c.acctOrEmpty t.taker.key).data (idAt e))
      (held (t.c.acctOrEmpty t.maker.key).data (idAt e))).eval = .ok s := by
    change ((Impl.TradeWithMatcher.lookCalc _ _ _ _ _ _ _ _ _ _ >>= fun v => Pure.pure _) :
      Scalar Impl.TradeRecords.St).eval = .ok s
    rw [Scalar.eval_ok_bind]
    exact ⟨v, looked, rfl⟩
  have offer (yes : call.traded (seen t count) i = true) : ∃ w, (offerCalc (call.legOf (seen t count) i).buys
      (call.legOf (seen t count) i).qty (call.legOf (seen t count) i).limit s.slot (marketAsk.eval e.acct.data)
      (held (t.c.acctOrEmpty t.maker.key).data (idAt e))).eval = .ok w := by
    refine row_works ?_ ?_ upB
    · have limits := g.sane.limits _ f.market
      unfold marketAt at limits
      rwa [← f.acct] at limits
    · refine g.limits (lineOf (seen t count) (e, i)) ?_
      rw [orders_are t count]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, yes⟩)
  exact askOne_works isLook (x := seen t count) goodA goodB A B (p := (e, i)) inRest lookOk offer

end Percolator.Core.Proofs.TradeWithMatcherBefore

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherBefore."
