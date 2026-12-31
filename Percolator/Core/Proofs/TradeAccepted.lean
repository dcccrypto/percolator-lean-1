import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.TradeHeader
import Percolator.Core.Proofs.TradeSide
import Percolator.Core.Proofs.TradeCame
import Percolator.Core.Proofs.TradeFine
import Percolator.Core.Proofs.MarginBound

/-!
# An accepted trade is `Done`, for Op 11 and Op 23

`done`: from the first pass (`TradeBefore`), everything after the call (`TradeAfter`) and the accounts that are written
(`TradeCame`). An operation supplies `Trades` (how its program is built and how it reads its fills) and `Accepted`
(what its named accounts are, and what its call did).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeAccepted

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.OfferCall (OfferCall)
open LeanSVM.Verify.OfferCall.OfferCall (Replied)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Position Purse)
open Percolator.Core.Proofs.TradeBatch (Offer Result)
open Percolator.Core.Proofs.TradeFolds (Trade IsTrade One idAt)
open Percolator.Core.Proofs.TradeRows (Rows Reads sumRec held)
open Percolator.Core.Proofs.TradeAfter (Runs Came MarketFine PurseOf SoundFor after_ok answerAt offerAt map_zipIdx)
open Percolator.Core.Proofs.TradeFirstPass (IsLook Walked flags flags_nat old)
open Percolator.Core.Proofs.TradeBefore (Checked before_ok)
open Percolator.Core.Proofs.TradeChain (FromChain Markets market_ok)
open Percolator.Core.Proofs.TradeSide (Passed Side tradedKeys)
open Percolator.Core.Proofs.TradeDone (Done YoungFor purseOf offerOf otherCredit read)
open Percolator.Core.Proofs.TradeHeader (Checks header_ok young_for_one)

/-! ### What an operation supplies -/

/-- How an operation reads its fills: `fill l q k` is the fill of the order `l` with the answer `q` in market `k`. `A`
and `B` are the two portfolios. -/
structure Means {L A : Type} (Good : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position →
      Impl.TradeRecords.Filled → Prop)
    (offer : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Offer) (a b : Pubkey)
    (fill : L → A → Pubkey → Fill) : Prop where
  market : ∀ l q k, (fill l q k).market = k
  sides : ∀ l q k, (fill l q k).buyer = a ∧ (fill l q k).seller = b ∨ (fill l q k).buyer = b ∧ (fill l q k).seller = a
  offer : ∀ sl l q k w x y, offer sl l q w x y = ⟨Impl.TradeRecords.termsOf w,
    ⟨UInt64.ofNat (fill l q k).qty, UInt64.ofNat (fill l q k).price⟩, sl, Impl.TradeRecords.bookOf w,
    decide ((fill l q k).buyer = a), x, y⟩
  good : ∀ sl l q k d x y v, Good sl l q (Impl.TradeRecords.market.eval d) x y v →
    Checks (fill l q k) (Rec.Market.readBytes d) (if (fill l q k).buyer = a then x else y)
      (if (fill l q k).buyer = a then y else x)

variable {n : Nat} {len : UInt64} {la : Nat} {L A o : Type}

/-- The fills of a call: one for each traded market, in the order of the passed ones. -/
def fillsOf (h : Trade n len la L A Unit o) (fill : L → A → Pubkey → Fill) (x y : Query.Inputs (Fin n)) : List Fill :=
  (x.rest.zipIdx.filter fun p => h.traded x p.2).zipIdx.map fun p =>
    fill (h.legOf x p.1.2) (answerAt h y p.2) p.1.1.key

/-- How the program of an operation is built. Account `dex` is the DEX, `a` and `b` the two portfolios. -/
structure Trades (h : Trade n len la L A Unit o) (dex a b : Fin n) (both : Bool)
    (Good : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Impl.TradeRecords.Filled → Prop)
    (offer : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Offer) : Prop where
  trade : IsTrade h a b Good
  look : IsLook h a b both
  runs : ∀ slot, Runs (Good slot) (offer slot)
  markets : Markets h dex
  atEnd : h.atEnd = Impl.TradeRecords.atEnd
  all : h.reads.takerAll = true ∧ h.reads.makerAll = true

/-- `after` is the chain `mid`, which the program left, without the accounts that it changed and left without
lamports. -/
structure Ended (before mid after : Chain) : Prop where
  found : ∀ k a, mid.accts k = some a → a.lamports ≠ 0 → after.accts k = some a
  same : ∀ k, (mid.acctOrEmpty k).lamports ≠ 0 ∨ mid.acctOrEmpty k = before.acctOrEmpty k →
    after.acctOrEmpty k = mid.acctOrEmpty k
  slot : after.slot = mid.slot

/-- What an accepted call has shown of itself. `x` is what the program read before the call to the matcher, `y` what
it read after it, `c₂` the chain that this call left. -/
structure Accepted (h : Trade n len la L A Unit o) (dex a b : Fin n) (d : Deal) (matcher : List Pubkey)
    (x y : Query.Inputs (Fin n)) (c₂ : Chain) : Prop where
  chain : FromChain d.before x
  pid : x.pid = d.pid
  keys : x.key dex = d.dex ∧ x.key a = d.a ∧ x.key b = d.b
  two : d.a ≠ d.b
  records : PortfolioOf d.before d.pid d.dex d.a ∧ PortfolioOf d.before d.pid d.dex d.b
  ran : ∃ asked out, h.before x d.before.slot = .ok asked ∧
    asked.read.capT = (portfolioAt d.before d.a).capital ∧ asked.read.capM = (portfolioAt d.before d.b).capital ∧
    h.after x y asked () = .ok out ∧
    ∃ mid, Replied d.before c₂ mid d.pid out ∧ Ended d.before mid d.after
  /-- The call to the matcher changes only the matcher's account. -/
  quiet : ∀ k, k ∉ matcher → c₂.acctOrEmpty k = d.before.acctOrEmpty k
  /-- That one is another program's, no token account, and no passed account; afterwards it holds an answer. -/
  matcher : ∀ k ∈ matcher, (d.before.acctOrEmpty k).owner ≠ d.pid ∧
    (d.before.acctOrEmpty k).owner ≠ splTokenProgId ∧ (d.before.acctOrEmpty k).owner ≠ splToken2022ProgId ∧
    byteArrayReadU32 (c₂.acctOrEmpty k).data 0 = MAGIC_MRET ∧ (c₂.acctOrEmpty k).lamports ≠ 0 ∧
    (c₂.acctOrEmpty k).data.size ≤ (d.before.acctOrEmpty k).data.size + 10240

/-! ### The purses before -/

theorem purse_ok {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    PurseOf (purseOf c p) (portfolioAt c p).capital (c.acctOrEmpty p).data := by
  have good := TradeBridge.good_of sane is
  have sums := (sane.2.1 p is).1
  have small := MarginBound.header_small sane is
  exact ⟨rfl, rfl, sums.1.trans (TradeCame.sumOf_eq good rfl),
    ⟨sums.2.1.trans (TradeCame.sumOf_eq good rfl), small.1⟩,
    ⟨sums.2.2.1.trans (TradeCame.sumOf_eq good rfl), small.2⟩⟩

/-! ### The passed markets -/

theorem within_of {c : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex) (isM : MarketOf c pid dex k) :
    TradeFine.Within (TradeDone.termsOf (marketAt c k)) (TradeDone.bookOf (marketAt c k)) := by
  obtain ⟨-, oiL, oiS, -, -, -, -, notional, mmim, imb, -, -, minm, -⟩ := sane.limits k isM
  have maxOi : MAX_OI.toNat = 10 ^ 13 := by decide
  have most : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := by decide
  have pos : POS_SCALE.toNat = 1000000 := by decide
  have bps : BPS_DEN.toNat = 10000 := by decide
  have l := UInt64.le_iff_toNat_le.mp oiL
  have s := UInt64.le_iff_toNat_le.mp oiS
  have mm := UInt64.le_iff_toNat_le.mp minm
  have i := UInt64.le_iff_toNat_le.mp imb
  have m := UInt64.le_iff_toNat_le.mp mmim.2.1
  rw [most, pos] at notional
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by change (marketAt c k).oiLong.toNat ≤ _; omega, by change (marketAt c k).oiShort.toNat ≤ _; omega⟩
  · exact notional
  · change (marketAt c k).minMm.toNat ≤ _
    omega
  · exact ⟨by change (marketAt c k).mmBps.toNat ≤ _; omega, by change (marketAt c k).imBps.toNat ≤ _; omega⟩

section
variable {h : Trade n len la L A Unit o} {dex a b : Fin n} {both : Bool}
  {Good : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Impl.TradeRecords.Filled → Prop}
  {offer : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Offer} {fill : L → A → Pubkey → Fill}
  {d : Deal} {matcher : List Pubkey} {x y : Query.Inputs (Fin n)} {c₂ : Chain}
  {slot : UInt64} {asked : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}

theorem passed_ok (t : Trades h dex a b both Good offer) (acc : Accepted h dex a b d matcher x y c₂)
    (checked : Checked h a b both x slot asked) : Passed d.before d.pid d.dex x.rest := by
  have each := fun e he => market_ok t.markets acc.chain he (checked.admitted e he)
  have apart := acc.chain.apart fun e he => (each e he).1
  refine ⟨acc.chain.rest, fun e he => ?_, apart.1, checked.nodup⟩
  have := (each e he).2.2
  rwa [acc.pid, acc.keys.1] at this

theorem side_a (sane : Sane d.before d.pid d.dex) (t : Trades h dex a b both Good offer)
    (acc : Accepted h dex a b d matcher x y c₂) (checked : Checked h a b both x slot asked)
    (cap : asked.read.capT = (portfolioAt d.before d.a).capital) :
    Side d.before d.pid d.dex d.a x.rest fun i => !h.traded x i := by
  have at_ : x.acct a = d.before.acctOrEmpty d.a := by rw [acc.chain.acct, acc.keys.2.1]
  refine ⟨sane, acc.records.1, passed_ok t acc checked, ?_, fun q hq => ?_⟩
  · rw [← at_]
    exact checked.first
  · rw [← at_, ← cap]
    exact checked.walked.first q hq

theorem side_b (sane : Sane d.before d.pid d.dex) (t : Trades h dex a b both Good offer)
    (acc : Accepted h dex a b d matcher x y c₂) (checked : Checked h a b both x slot asked)
    (cap : asked.read.capM = (portfolioAt d.before d.b).capital) :
    Side d.before d.pid d.dex d.b x.rest fun i => !h.traded x i || both := by
  have at_ : x.acct b = d.before.acctOrEmpty d.b := by rw [acc.chain.acct, acc.keys.2.2]
  refine ⟨sane, acc.records.2, passed_ok t acc checked, ?_, fun q hq => ?_⟩
  · rw [← at_]
    exact checked.second
  · rw [← at_, ← cap]
    exact checked.walked.second q hq

/-- A fill in a passed market, as the calculation takes it. -/
theorem offer_is (means : Means Good offer d.a d.b fill) {must must' : Nat → Bool}
    (sa : Side d.before d.pid d.dex d.a x.rest must) (sb : Side d.before d.pid d.dex d.b x.rest must')
    {e : TrailEntry} (he : e ∈ x.rest) (l : L) (q : A) :
    offer d.before.slot l q (Impl.TradeRecords.market.eval e.acct.data) (held (d.before.acctOrEmpty d.a).data (idAt e))
      (held (d.before.acctOrEmpty d.b).data (idAt e)) = offerOf d (fill l q e.key) := by
  have m : Rec.Market.readBytes e.acct.data = (fill l q e.key).m d.before := by
    unfold Fill.m marketAt
    rw [means.market, sa.passed.acct e he]
  rw [means.offer d.before.slot l q e.key, TradeViews.terms_eval, TradeViews.book_eval, m, sa.held_is he, sb.held_is he]
  unfold offerOf
  rw [means.market]

/-- What `after_ok` asks of a passed market. -/
theorem fine_ok (sane : Sane d.before d.pid d.dex) (means : Means Good offer d.a d.b fill)
    (records : PortfolioOf d.before d.pid d.dex d.a ∧ PortfolioOf d.before d.pid d.dex d.b) (two : d.a ≠ d.b)
    {must must' : Nat → Bool} (sa : Side d.before d.pid d.dex d.a x.rest must)
    (sb : Side d.before d.pid d.dex d.b x.rest must') {e : TrailEntry} (he : e ∈ x.rest) :
    MarketFine (offer d.before.slot) (d.before.acctOrEmpty d.a).data (d.before.acctOrEmpty d.b).data e := by
  have isM := sa.passed.market e he
  have m (l : L) (q : A) : (fill l q e.key).m d.before = marketAt d.before e.key := by
    unfold Fill.m
    rw [means.market]
  have sound (l : L) (q : A) : SoundFor (offerOf d (fill l q e.key)) := by
    unfold SoundFor offerOf
    dsimp only
    rw [m, means.market]
    split
    · exact TradeDone.sound_of sane records.1 records.2 two isM
    · exact TradeDone.sound_of sane records.2 records.1 two.symm isM
  have within := within_of sane isM
  refine ⟨fun l q => ?_, fun l q r run => ?_⟩
  · rw [offer_is means sa sb he]
    exact sound l q
  · rw [offer_is means sa sb he] at run
    have so := sound l q
    generalize hf : offerOf d (fill l q e.key) = f at run so
    have book : f.terms = TradeDone.termsOf (marketAt d.before e.key) ∧
        f.book = TradeDone.bookOf (marketAt d.before e.key) := by
      rw [← hf, ← m l q]
      exact ⟨rfl, rfl⟩
    rw [← book.1, ← book.2] at within
    simp only [Offer.run, TradeFill.fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at run
    obtain ⟨_, ⟨⟨m', a', b'⟩, filled, rfl⟩, rfl⟩ := run
    unfold SoundFor at so
    cases buys : f.buys
    · simp only [buys, Bool.false_eq_true, ite_false] at filled so ⊢
      exact (TradeFine.small filled so within).symm
    · simp only [buys, ite_true] at filled so ⊢
      exact TradeFine.small filled so within
/-! ### The positions after the trade -/

theorem numbers_once {f : Nat → Rec.Leg} : ∀ {l : List Nat}, l.Nodup →
    (∀ i ∈ l, ∀ j ∈ l, (f i).active ≠ 0 → (f j).active ≠ 0 → (f i).marketId = (f j).marketId → i = j) →
    (((l.map f).filter (·.active ≠ 0)).map (·.marketId)).Nodup
  | [], _, _ => List.nodup_nil
  | i :: l, nodup, once => by
    obtain ⟨new, nodup⟩ := List.nodup_cons.mp nodup
    have rest := numbers_once nodup fun a ha b hb =>
      once a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons]
    by_cases u : (f i).active ≠ 0
    · rw [List.filter_cons_of_pos (by simpa using u), List.map_cons, List.nodup_cons]
      refine ⟨fun again => ?_, rest⟩
      obtain ⟨z, hz, same⟩ := List.mem_map.mp again
      obtain ⟨hz, uz⟩ := List.mem_filter.mp hz
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
      exact new (once i List.mem_cons_self k (List.mem_cons_of_mem _ hk) u (by simpa using uz) same.symm ▸ hk)
    · rw [List.filter_cons_of_neg (by simpa using u)]
      exact rest

theorem once_after {c' : Chain} {p : Pubkey} {T T' : ByteArray} {rows : List TradeRows.Row} {w : Purse} {z : ChainAcct}
    (rows_ : Rows T T' rows)
    (now : c'.acctOrEmpty p = { z with data := OfferCall.put T' 0 (TradeCamePut.headWords w) }) :
    ((positions c' p).map (·.marketId)).Nodup := by
  unfold positions
  rw [List.map_congr_left fun j _ => TradeCame.pos_after now (by
    intro k hk
    rw [TradeCamePut.headOffs] at hk
    revert k
    decide) j]
  exact numbers_once List.nodup_range fun i hi j hj =>
    rows_.once i (List.mem_range.mp hi) j (List.mem_range.mp hj)

/-! ### Together -/

open Classical in
/-- **An accepted trade is `Done`.** `asks`: only the operation that calls a matcher has a matcher's account, and it
looks at the maker in all markets. After the transaction the matcher's account is as the matcher left it, and every
answer was good. -/
theorem done (sane : Sane d.before d.pid d.dex)
    (t : Trades h dex a b both Good offer) (means : Means Good offer d.a d.b fill)
    (acc : Accepted h dex a b d matcher x y c₂) (fills : d.fills = fillsOf h fill x y)
    (asks : matcher ≠ [] → both = true) :
    Done d matcher ∧ (∀ k ∈ matcher, d.after.acctOrEmpty k = c₂.acctOrEmpty k) ∧
      ∀ p ∈ (x.rest.zipIdx.filter fun p => h.traded x p.2).zipIdx, ∃ w X Y v,
        Good d.before.slot (h.legOf x p.1.2) (answerAt h y p.2) w X Y v := by
  obtain ⟨asked, out, before, capT, capM, after, mid, left, ended⟩ := acc.ran
  have ata : x.acct a = d.before.acctOrEmpty d.a := by rw [acc.chain.acct, acc.keys.2.1]
  have atb : x.acct b = d.before.acctOrEmpty d.b := by rw [acc.chain.acct, acc.keys.2.2]
  have goodA := TradeBridge.good_of sane acc.records.1
  have goodB := TradeBridge.good_of sane acc.records.2
  have checked := before_ok t.look t.all (ata ▸ goodA) (atb ▸ goodB) before
  have sa := side_a sane t acc checked capT
  have sb := side_b sane t acc checked capM
  have passed := sa.passed
  -- the fills, named by the passed markets
  have names : d.fills.map (·.market) = tradedKeys x.rest (h.traded x) := by
    rw [fills, fillsOf, List.map_map, tradedKeys, ← map_zipIdx (fun q : TrailEntry × Nat => q.1.key) _ 0]
    exact List.map_congr_left fun p _ => means.market ..
  have walked := checked.walked
  rw [ata, atb] at walked
  have counts := (congrArg UInt64.toNat (walked.counts false false rfl)).trans (flags_nat ..)
  rw [Bool.false_or, Bool.false_or] at counts
  have flagA := sa.young names
  have flagB := sb.young names
  have atSlot : asked.state.slot = d.before.slot := by rw [walked.state]
  have ran := after_ok (p := purseOf d.before d.a) (q := purseOf d.before d.b) t.trade t.atEnd t.runs (ata ▸ goodA)
    (atb ▸ goodB) checked.nodup checked.few
    (by
      rw [ata, atb, atSlot]
      exact fun e he => fine_ok sane means acc.records acc.two sa sb he)
    (by
      rw [ata, capT]
      exact purse_ok sane acc.records.1)
    (by
      rw [atb, capM]
      exact purse_ok sane acc.records.2)
    (by
      rw [walked.state]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    counts after
  rw [ata, atb, atSlot] at ran
  obtain ⟨ones, X, Y, TA, TB, came⟩ := ran
  have member : ∀ z ∈ ones, z.e ∈ x.rest := fun z hz =>
    List.fst_mem_of_mem_zipIdx
      (List.mem_filter.mp (came.which ▸ List.mem_map_of_mem (f := fun z : One => (z.e, z.i)) hz)).1
  have fillsAre : d.fills = ones.zipIdx.map fun p =>
      fill (h.legOf x p.1.i) (answerAt h y p.2) p.1.e.key := by
    rw [fills, fillsOf, ← came.which, List.zipIdx_map, List.map_map]
    rfl
  have offerIs : ∀ p ∈ ones.zipIdx, offerAt h (offer d.before.slot) x y (d.before.acctOrEmpty d.a).data
      (d.before.acctOrEmpty d.b).data p = offerOf d (fill (h.legOf x p.1.i) (answerAt h y p.2) p.1.e.key) :=
    fun p hp => offer_is means sa sb (member _ (List.fst_mem_of_mem_zipIdx hp)) _ _
  have offers : ones.zipIdx.map (offerAt h (offer d.before.slot) x y (d.before.acctOrEmpty d.a).data
      (d.before.acctOrEmpty d.b).data) = d.fills.map (offerOf d) := by
    rw [fillsAre, List.map_map]
    exact List.map_congr_left offerIs
  have whole := came.whole
  rw [offers, flagA, flagB, Bool.not_not, Bool.not_not] at whole
  -- the records afterwards
  have ms : TradeCame.Markets d (x.rest.map (·.key)) ones := by
    refine ⟨?_, fun z hz => ?_, fun m hm => ?_, fun m hm m' hm' same => ?_⟩
    · rw [fillsAre, List.map_map, ← map_zipIdx (fun z : One => z.e.key) _ 0]
      exact List.map_congr_left fun p _ => means.market ..
    · have he := member z hz
      exact ⟨List.mem_map_of_mem he, passed.acct _ he, passed.id_eq he⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      exact passed.market e he
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm'
      rw [passed.number he he' same]
  have quietM : ∀ k ∈ matcher, k ∉ x.rest.map (·.key) ∧ k ≠ d.a ∧ k ≠ d.b := fun k hk => by
    have other := (acc.matcher k hk).1
    refine ⟨fun mem => ?_, fun same => ?_, fun same => ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
      exact other (passed.market e he).1
    · exact other (same ▸ acc.records.1.1)
    · exact other (same ▸ acc.records.2.1)
  have all {p : Pubkey} {must : Nat → Bool} (s : Side d.before d.pid d.dex p x.rest must) :
      ∀ l ∈ positions d.before p, l.market ∈ x.rest.map (·.key) := fun l hl => by
    obtain ⟨q, hq, isKey, -⟩ := s.place hl
    exact isKey ▸ List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx hq)
  -- nothing that is written has lost its lamports, so it is still there when the transaction ends
  have outs : ∀ w ∈ out, w.1 ∈ x.rest.map (·.key) ∨ w.1 = d.a ∨ w.1 = d.b := fun w mem => by
    rw [came.out, acc.keys.2.1, acc.keys.2.2] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
      exact .inl (List.mem_map_of_mem (member z hz))
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr (.inl rfl)
      · rw [List.mem_singleton.mp mem]
        exact .inr (.inr rfl)
  have replied : Replied d.before c₂ d.after d.pid out := by
    refine ⟨left.owned, fun w mem z found => ?_, fun k no long => ?_, ended.slot.trans left.slot⟩
    · refine ended.found _ _ (left.written w mem z found) ?_
      have is : MarketOf d.before d.pid d.dex w.1 ∨ PortfolioOf d.before d.pid d.dex w.1 := by
        rcases outs w mem with h | h | h
        · exact .inl (ms.of _ h)
        · exact .inr (h ▸ acc.records.1)
        · exact .inr (h ▸ acc.records.2)
      have free : w.1 ∉ matcher := fun hk => by
        obtain ⟨n1, n2, n3⟩ := quietM _ hk
        rcases outs w mem with h | h | h
        · exact n1 h
        · exact n2 h
        · exact n3 h
      have alive := sane.2.2.2 w.1 (.inr is)
      rw [← acc.quiet _ free] at alive
      unfold Chain.acctOrEmpty at alive
      rwa [found] at alive
    · have same := left.others k no long
      rw [ended.same k ?_, same]
      by_cases hk : k ∈ matcher
      · exact .inl (same ▸ (acc.matcher k hk).2.2.2.2.1)
      · exact .inr (same.trans (acc.quiet k hk))
  have answers : ∀ k ∈ matcher, d.after.acctOrEmpty k = c₂.acctOrEmpty k := fun k hk => by
    refine replied.others k (fun mem => ?_) (acc.matcher k hk).2.2.2.2.2
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
    obtain ⟨n1, n2, n3⟩ := quietM _ hk
    rcases outs w hw with h | h | h
    · exact n1 h
    · exact n2 h
    · exact n3 h
  have wrote : TradeCame.Wrote d matcher ones c₂ out X.1 Y.1 TA TB := by
    refine ⟨replied, ?_, acc.quiet⟩
    rw [came.out, acc.keys.2.1, acc.keys.2.2]
    rfl
  have written := TradeCame.written sane ms acc.two
    ⟨acc.records.1, came.lengths.1, came.rowsA, came.sumsA, came.fine.1⟩
    ⟨acc.records.2, came.lengths.2, came.rowsB, came.sumsB, came.fine.2⟩ (all sa) (all sb)
    (rs := ones.zipIdx.map fun p => (offerAt h (offer d.before.slot) x y (d.before.acctOrEmpty d.a).data
      (d.before.acctOrEmpty d.b).data p, TradeSums.resultOf p.1.v))
    (by
      rw [List.map_map]
      exact map_zipIdx (fun z : One => z.v.book) ones 0)
    quietM (fun k hk => ⟨(acc.matcher k hk).1, answers k hk ▸ (acc.matcher k hk).2.2.2.1⟩) wrote
  have nowAt {p : Pubkey} {w : Purse} {T : ByteArray} (is : PortfolioOf d.before d.pid d.dex p)
      (mem : (p, OfferCall.put T 0 (TradeCamePut.headWords w)) ∈ out) (no : p ∉ matcher) :=
    TradeCame.wrote_at wrote mem no (by
      rw [is.2.1]
      decide)
  refine ⟨?_, answers, fun p hp => ?_⟩
  rotate_left
  · rw [← came.which, List.zipIdx_map] at hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    exact ⟨_, _, _, _, came.good z hz⟩
  refine ⟨acc.two, ?_, ?_, replied.slot, acc.records, fun f hf => ?_, fun p hp => ?_,
    fun k hk => ⟨(acc.matcher k hk).2.1, (acc.matcher k hk).2.2.1⟩, fun f hf => ?_, ⟨?_, ?_⟩, fun some => ?_,
    asked.state.credT, asked.state.credM, _, X, Y, ?_, ?_, whole, written⟩
  · rw [names, tradedKeys]
    refine List.Nodup.sublist (List.filter_sublist.map _) ?_
    rw [map_zipIdx (fun e : TrailEntry => e.key)]
    exact passed.keys
  · rw [fills, fillsOf, List.length_map, List.length_zipIdx]
    exact checked.few
  · rw [fillsAre] at hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    refine ⟨?_, means.sides ..⟩
    rw [means.market]
    exact passed.market _ (member _ (List.fst_mem_of_mem_zipIdx hp))
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact once_after came.rowsA (nowAt (w := X.1) acc.records.1 (by rw [wrote.out]; simp)
        fun m => (quietM _ m).2.1 rfl)
    · rw [List.mem_singleton] at hp
      subst hp
      exact once_after came.rowsB (nowAt (w := Y.1) acc.records.2 (by rw [wrote.out]; simp)
        fun m => (quietM _ m).2.2 rfl)
  · have mem := hf
    rw [fillsAre] at hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    have he := member _ (List.fst_mem_of_mem_zipIdx hp)
    have good := came.good p hp
    have run := ((t.runs d.before.slot).run _ _ _ _ _ _ good).1
    have isOffer := offerIs p hp
    unfold offerAt at isOffer
    rw [isOffer] at run
    have checks := means.good _ _ _ p.1.e.key _ _ _ _ good
    have m : Rec.Market.readBytes p.1.e.acct.data =
        (fill (h.legOf x p.1.i) (answerAt h y p.2) p.1.e.key).m d.before := by
      unfold Fill.m marketAt
      rw [means.market, passed.acct _ he]
    rw [m, sa.held_is he, sb.held_is he] at checks
    have sides := means.sides (h.legOf x p.1.i) (answerAt h y p.2) p.1.e.key
    refine header_ok sane acc.records acc.two ?_ sides ?_ run fun need active => ?_
    · rw [means.market]
      exact passed.market _ he
    · rw [means.market]
      rcases sides with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, ite_eq_left h1] at checks
        rw [h1, h2]
        exact checks
      · have ne : ¬ (fill (h.legOf x p.1.i) (answerAt h y p.2) p.1.e.key).buyer = d.a := by
          rw [h1]
          exact acc.two.symm
        rw [ite_eq_right ne, ite_eq_right ne] at checks
        rw [h1, h2]
        exact checks
    · have one := young_for_one whole (List.mem_map_of_mem hp)
      rcases need with need | need
      · exact (of_decide_eq_true (one.1 need)).2 _ mem active
      · exact (of_decide_eq_true (one.2 need)).2 _ mem active
  · refine sa.fresh fun q hq other => ?_
    rw [names, passed.traded_iff hq] at other
    simpa using other
  · refine sb.fresh fun q hq other => ?_
    rw [names, passed.traded_iff hq] at other
    simp [other]
  · exact sb.fresh fun q _ _ => by rw [asks some, Bool.or_true]
  · have sum : asked.state.credT.toNat = 0 + _ := walked.credT
    have lt := asked.state.credT.toNat_lt
    rw [names, ← sa.credit]
    omega
  · have sum : asked.state.credM.toNat = 0 + _ := walked.credM
    have lt := asked.state.credM.toNat_lt
    rw [names, ← sb.credit]
    omega
end

end Percolator.Core.Proofs.TradeAccepted
