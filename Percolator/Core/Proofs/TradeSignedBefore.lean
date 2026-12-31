import Percolator.Core.Proofs.BeforeWorks
import Percolator.Core.Proofs.TradeSignedDone

/-!
# The first pass of an allowed Op 11 succeeds

`before_ok`: the accounts and the data are what `Audit` asks (`Accounts`), both are up to date outside the traded
markets (`Fresh`), and at most 8 markets are traded. Then `call.before` succeeds.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedBefore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp11 (Call)
open Percolator.Core.Impl.Trade (call)
open Percolator.Core.Impl.TradeRecords (holdings marketAsk creditOf)
open Percolator.Core.Proofs.TradeFolds (idAt)
open Percolator.Core.Proofs.TradeFirstPass (creditIn)
open Percolator.Core.Proofs.TradeRows (held)
open Percolator.Core.Proofs.TradeSignedDone (seen fillOf fills_are rest_keys)
open Percolator.Core.Proofs.TradeSignedAfter (isLook)
open Percolator.Core.Proofs.CheckedCall (Listed)

/-- What has to be true of the world, as far as the first pass asks. -/
structure Ready11 (t : Call) (vault : Pubkey) : Prop where
  accounts : t.Accounts
  sane : Sane t.c t.pid t.dex.key
  backed : VaultCovers t.c t.pid t.dex.key vault
  once : (t.metas.map (·.key)).Nodup
  fresh : ∀ p ∈ [t.buyer.key, t.seller.key], Fresh t.c p (t.fills.map (·.market))
  few : t.fills.length ≤ 8

variable {t : Call} {vault : Pubkey}

/-- The five named accounts pass the checks. -/
theorem read_works (g : Ready11 t vault) (count : 5 ≤ t.metas.length) :
    ∃ a, (guardedRead call.reads.specs Err.invalidAccountData call.reads.distinct call.reads.read).eval
        (seen t count) = .ok a ∧
      a.capT = (portfolioAt t.c t.buyer.key).capital ∧ a.capM = (portfolioAt t.c t.seller.key).capital := by
  obtain ⟨two, people, -, wA, wB, -, -, dex, isA, isB, signA, ownA, signB, ownB, -⟩ := g.accounts
  have solA := g.sane.2.2.2 t.buyer.key (.inr (.inr isA))
  have solB := g.sane.2.2.2 t.seller.key (.inr (.inr isB))
  have specs : ∀ p ∈ call.reads.specs, p.2.Sat (seen t count) p.1 := by
    intro p hp
    change p ∈ [(0, Impl.TradeRecords.dexSpec), (1, Impl.TradeRecords.portfolioSpec),
      (2, Impl.TradeRecords.portfolioSpec)] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact CheckedCall.dex_ok (x := seen t count) (i := 0) dex rfl
        (g.sane.2.2.2 _ (.inl ⟨rfl, dex.1, dex.2.1, dex.2.2⟩))
    · exact CheckedCall.portfolio_ok (x := seen t count) (i := 1) (dex := t.dex.key) isA rfl solA wA
    · exact CheckedCall.portfolio_ok (x := seen t count) (i := 2) (dex := t.dex.key) isB rfl solB wB
  refine ⟨⟨(portfolioAt t.c t.buyer.key).capital, (portfolioAt t.c t.seller.key).capital, 0⟩, ?_, rfl, rfl⟩
  refine (guardedRead_eval_ok_iff ..).mpr ⟨specs, fun p hp => ?_, ?_⟩
  · change p ∈ [(1, 2)] at hp
    rw [List.mem_singleton.mp hp]
    exact two
  change (Impl.Trade.reads.read).eval (seen t count) = .ok _
  unfold Impl.Trade.reads
  dsimp only
  have check (b : Bool) (e : UInt64) (yes : b = true) :
      (Query.check (ι := Fin 5) (l := (1 : UInt64).toNat) b e).eval (seen t count) = .ok () := by
    rw [yes]
    rfl
  have s3 : (seen t count).signer 3 = true := decide_eq_true signA
  have s4 : (seen t count).signer 4 = true := decide_eq_true signB
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ s3, ?_⟩⟩
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ s4, ?_⟩⟩
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ ?_, ?_⟩⟩
  · rw [Bool.not_eq_true', decide_eq_false_iff_not]
    exact people
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ (decide_eq_true isA.2.2.2), ?_⟩⟩
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ (decide_eq_true isB.2.2.2), ?_⟩⟩
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ (decide_eq_true ownA), ?_⟩⟩
  refine query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨(), check _ _ (decide_eq_true ownB), ?_⟩⟩
  exact query_bind.mpr ⟨_, rfl, query_bind.mpr ⟨_, rfl, rfl⟩⟩

/-- A passed account: what it holds, a market of this DEX with its own number. -/
structure Entry (t : Call) (count : 5 ≤ t.metas.length) (e : TrailEntry) : Prop where
  acct : e.acct = t.c.acctOrEmpty e.key
  market : MarketOf t.c t.pid t.dex.key e.key
  number : (marketAt t.c e.key).marketId ≠ 0
  fresh : e.dup = false
  written : e.writable = true

theorem entries (g : Ready11 t vault) (count : 5 ≤ t.metas.length) :
    ∀ e ∈ (seen t count).rest, Entry t count e := by
  intro e mem
  obtain ⟨j, late, is⟩ := mem_trailingEntries mem
  have key : e.key = t.metas[j].key := by rw [is]; rfl
  have listed : e.key ∈ t.keys := by
    rw [← rest_keys t count]
    exact List.mem_map_of_mem mem
  obtain ⟨-, -, -, -, -, written, -, -, -, -, -, -, -, -, passed⟩ := g.accounts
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
theorem before_ok (g : Ready11 t vault) (count : 5 ≤ t.metas.length) :
    ∃ asked, call.before (seen t count) t.c.slot = .ok asked := by
  obtain ⟨a, read, capT, capM⟩ := read_works g count
  have each := entries g count
  obtain ⟨-, -, -, -, -, -, size, -, isA, isB, -, -, -, -, passed⟩ := g.accounts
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
  have records (p : Pubkey) (isP : PortfolioOf t.c t.pid t.dex.key p) (hp : p ∈ [t.buyer.key, t.seller.key]) :
      Listed call (t.c.acctOrEmpty p).data (seen t count).rest := by
    refine BeforeWorks.listed_of isLook g.sane isP ids (fun e mem => (each e mem).acct) fun r mine => ?_
    have := all p hp r mine
    change r.market ∈ t.keys at this
    rw [← keys] at this
    exact List.mem_map.mp this
  have A := records t.buyer.key isA List.mem_cons_self
  have B := records t.seller.key isB (List.mem_cons_of_mem _ List.mem_cons_self)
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
  -- a market that is not traded is not one of the fills
  have untraded (e : TrailEntry) (i : Nat) (mem : (e, i) ∈ (seen t count).rest.zipIdx)
      (no : call.traded (seen t count) i = false) : e.key ∉ t.fills.map (·.market) := by
    intro listed
    rw [fills_are t count, List.map_map] at listed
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
    rwa [fills_are t count, List.length_map] at this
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
  refine BeforeWorks.askOne_works isLook (BeforeWorks.good_of g.sane isA) (BeforeWorks.good_of g.sane isB) A B
    inRest ?_ (fun _ _ _ _ _ => ⟨(), rfl⟩)
  change ∃ s, ((Impl.Trade.lookCalc c.read.capT c.read.capM (call.legOf (seen t count) i).qty c.state.slot
      c.state.counts c.state.credT c.state.credM (marketAsk.eval e.acct.data)
      (held (t.c.acctOrEmpty t.buyer.key).data (idAt e)) (held (t.c.acctOrEmpty t.seller.key).data (idAt e)) >>=
    fun v => Pure.pure { c.state with counts := v.1, credT := v.2.1, credM := v.2.2 }) :
      Scalar Impl.TradeRecords.St).eval = .ok s
  suffices h : ∃ v, (Impl.Trade.lookCalc c.read.capT c.read.capM (call.legOf (seen t count) i).qty c.state.slot
      c.state.counts c.state.credT c.state.credM (marketAsk.eval e.acct.data)
      (held (t.c.acctOrEmpty t.buyer.key).data (idAt e))
      (held (t.c.acctOrEmpty t.seller.key).data (idAt e))).eval = .ok v by
    obtain ⟨v, ok⟩ := h
    exact ⟨_, by rw [Scalar.eval_ok_bind]; exact ⟨v, ok, rfl⟩⟩
  unfold Impl.Trade.lookCalc
  by_cases none : (call.legOf (seen t count) i).qty = 0
  · have no : call.traded (seen t count) i = false := by
      change ((call.legOf (seen t count) i).qty != 0) = false
      rw [none]
      rfl
    have out := untraded e i mem no
    have up (p : Pubkey) (isP : PortfolioOf t.c t.pid t.dex.key p) (hp : p ∈ [t.buyer.key, t.seller.key])
        (L : Listed call (t.c.acctOrEmpty p).data (seen t count).rest) (cap : UInt64)
        (free : cap = (portfolioAt t.c p).capital) :=
      BeforeWorks.fresh_held g.sane isP f.acct f.market (fun j lt used id => L.key inRest lt used id)
        (fun l mine at_ => by
          have h := g.fresh p hp l mine (at_ ▸ out)
          exact ⟨h.1, h.2.1, h.2.2⟩) free
    have upA := up _ isA List.mem_cons_self A c.read.capT (by rw [readIs, capT])
    have upB := up _ isB (List.mem_cons_of_mem _ List.mem_cons_self) B c.read.capM (by rw [readIs, capM])
    obtain ⟨x, okX, isX⟩ := BeforeWorks.look_credit g.sane f.acct f.market (one e inRest)
      (t.c.acctOrEmpty t.buyer.key).data
    obtain ⟨y, okY, isY⟩ := BeforeWorks.look_credit g.sane f.acct f.market (one e inRest)
      (t.c.acctOrEmpty t.seller.key).data
    have fit := room no
    have addX : c.state.credT.toNat + x.toNat < 2 ^ 64 := by rw [isX]; exact fit.1
    have addY : c.state.credM.toNat + y.toNat < 2 ^ 64 := by rw [isY]; exact fit.2
    rw [ite_eq_left (beq_iff_eq.mpr none)]
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, (), upA, (), upB, x, okX, y, okY,
      _, (checkedAdd_eval_ok_iff ..).mpr ⟨addX, rfl, Settle.add_toNat addX⟩,
      _, (checkedAdd_eval_ok_iff ..).mpr ⟨addY, rfl, Settle.add_toNat addY⟩, rfl⟩
  · rw [ite_eq_right fun h => none (beq_iff_eq.mp h)]
    exact ⟨_, rfl⟩

end Percolator.Core.Proofs.TradeSignedBefore
