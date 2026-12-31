import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.TakeoverAccepted
import Percolator.Core.Proofs.CheckedCall
import Percolator.Core.Proofs.TradeLooks
import LeanSVM.Verify.OfferCallChecked

/-!
# An allowed takeover passes the checks before the calculation

`Ready` is sentence 2's premises, said of what the program reads. `before_works`: then everything before the takeover
itself succeeds.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverRan

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Impl.TakeoverProgram
open Percolator.Core.Proofs.CheckedCall (Listed)

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What the accounts and the data have to be. `x` is what the program reads. -/
structure Ready (c : Chain) (ms : List TxAccMeta) (ix : ByteArray) (pid vault : Pubkey) (x : Query.Inputs (Fin 4))
    (e : TrailEntry) (i : Nat) : Prop where
  sane : Sane c pid (x.key 0)
  covers : VaultCovers c pid (x.key 0) vault
  distinct : (ms.map TxAccMeta.key).Nodup
  dex : DexOf c pid (x.key 0)
  two : x.key 1 ≠ x.key 2
  loser : PortfolioOf c pid (x.key 0) (x.key 1)
  taker : PortfolioOf c pid (x.key 0) (x.key 2)
  writable : x.writable 1 = true ∧ x.writable 2 = true
  signed : x.signer 3 = true
  owner : (portfolioAt c (x.key 2)).owner = x.key 3
  few : x.rest.length ≤ 16
  data : ix.size = 1 + 8 * x.rest.length
  markets : ∀ f ∈ x.rest, MarketOf c pid (x.key 0) f.key ∧ f.writable = true
  rising : (x.rest.map fun f => (marketAt c f.key).marketId.toNat).Pairwise (· < ·)
  passed : ∀ p ∈ [x.key 1, x.key 2], ∀ l ∈ positions c p, ∃ f ∈ x.rest, f.key = l.market
  /-- One market is asked for. -/
  asked : x.rest.zipIdx.filter (fun a => call.traded x a.2) = [(e, i)]
  upToDate : UpToDate c (x.key 1) ∧ UpToDate c (x.key 2)

/-! ### What the program sees of the accounts -/

theorem rest_entry (count : 4 ≤ ms.length) (distinct : (ms.map TxAccMeta.key).Nodup) {f : TrailEntry}
    (mem : f ∈ (inp c ms sg ix pid count).rest) : f.acct = c.acctOrEmpty f.key ∧ f.dup = false := by
  obtain ⟨j, -, rfl⟩ := mem_trailingEntries mem
  refine ⟨rfl, decide_eq_false fun again => ?_⟩
  obtain ⟨n, lt, eq⟩ := List.mem_iff_getElem.mp again
  rw [List.length_map, List.length_take] at lt
  rw [List.getElem_map, List.getElem_take] at eq
  have apart := List.pairwise_iff_getElem.mp distinct n j.val (by rw [List.length_map]; omega)
    (by rw [List.length_map]; exact j.isLt) (by omega)
  rw [List.getElem_map, List.getElem_map] at apart
  exact apart eq

theorem fold_works {α β ε : Type} {f : β → α → Except ε β} {I : β → Prop} : ∀ {l : List α},
    (∀ a ∈ l, ∀ b, I b → ∃ b', f b a = .ok b' ∧ I b') → ∀ b, I b → ∃ b', l.foldlM f b = .ok b'
  | [], _, b, _ => ⟨b, rfl⟩
  | a :: l, each, b, is => by
    obtain ⟨m, one, still⟩ := each a List.mem_cons_self b is
    obtain ⟨b', rest⟩ := fold_works (l := l) (fun a mem => each a (List.mem_cons_of_mem _ mem)) m still
    refine ⟨b', ?_⟩
    rw [List.foldlM_cons, one]
    exact rest

variable (count : 4 ≤ ms.length) {vault : Pubkey} {e : TrailEntry} {i : Nat}

section
variable (R : Ready c ms ix pid vault (inp c ms sg ix pid count) e i)
include R

theorem Ready.acct {f : TrailEntry} (mem : f ∈ (inp c ms sg ix pid count).rest) : f.acct = c.acctOrEmpty f.key :=
  (rest_entry count R.distinct mem).1

theorem Ready.ids : ((inp c ms sg ix pid count).rest.map call.idOf).Pairwise fun u v : UInt64 => u.toNat < v.toNat := by
  refine List.pairwise_map.mpr ((List.pairwise_map.mp R.rising).imp_of_mem fun {f g} mf mg lt => ?_)
  rw [id_is (R.acct count mf), id_is (R.acct count mg)]
  exact lt

/-- Both portfolios have positions only in passed markets. -/
theorem Ready.listed {p : Pubkey} (mem : p ∈ [(inp c ms sg ix pid count).key 1, (inp c ms sg ix pid count).key 2])
    (is : PortfolioOf c pid ((inp c ms sg ix pid count).key 0) p) :
    Listed call (c.acctOrEmpty p).data (inp c ms sg ix pid count).rest := by
  have good := rows_ok R.sane is
  refine ⟨(R.ids count).imp fun {u v} (lt : u.toNat < v.toNat) (same : u = v) => Nat.lt_irrefl v.toNat (same ▸ lt),
    good.once, fun j lt used => ?_⟩
  have held : positionIn (c.acctOrEmpty p).data j ∈ positions c p :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr lt, rfl⟩, decide_eq_true used⟩
  obtain ⟨f, at_, key⟩ := R.passed p mem _ held
  refine ⟨f, at_, ?_, key.symm⟩
  rw [id_is (R.acct count at_), key]
  exact ((R.sane.2.1 p is).2.2.2 _ held).2.1

/-- The money of a market is in the vault. -/
theorem Ready.money {k : Pubkey} (is : MarketOf c pid ((inp c ms sg ix pid count).key 0) k) :
    (marketAt c k).crossMarginBuffer.toNat + (marketAt c k).realizedPool.toNat < 2 ^ 64 := by
  have := TakeoverDone.money_fits R.covers R.two is R.loser R.taker
  change (marketAt c k).crossMarginBuffer.toNat + (marketAt c k).realizedPool.toNat + _ + _ + _ + _ < _ at this
  omega

/-! ### The first pass -/

theorem Ready.quiet {f : TrailEntry} {p : Pubkey}
    (is : PortfolioOf c pid ((inp c ms sg ix pid count).key 0) p) (up : UpToDate c p) :
    Positions.payable (marketAt c f.key) (marketAt c f.key).totalPosPnl.toNat
      (TradeDone.read c p f.key).unpaid.toNat = 0 := by
  unfold TradeDone.read
  rcases TradeDone.one_record (k := f.key) R.sane is with h | ⟨l, h, at_, key⟩
  · rw [h]
    exact PortfolioThen.payable_zero _ _
  · rw [h, ← key]
    exact (up.2.1 l at_).1

/-- A refresh would pay neither of the two a gain. -/
theorem Ready.unpaid {f : TrailEntry} (mem : f ∈ (inp c ms sg ix pid count).rest) :
    (noPayableGain (Impl.TradeRecords.marketAsk.eval (c.acctOrEmpty f.key).data)
      (TradeDone.read c ((inp c ms sg ix pid count).key 2) f.key).unpaid
      (TradeDone.read c ((inp c ms sg ix pid count).key 1) f.key).unpaid).eval = .ok () := by
  have isM := (R.markets f mem).1
  have a := R.quiet count (f := f) R.taker R.upToDate.2
  have b := R.quiet count (f := f) R.loser R.upToDate.1
  obtain ⟨funds, ok, value⟩ := TradeLooks.funds_works (d := (c.acctOrEmpty f.key).data) (R.sane.limits _ isM)
    (R.money count isM)
  unfold noPayableGain
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_require]
  refine ⟨funds, ok, ?_⟩
  change (Impl.Settle.payable true (Impl.TradeRecords.isActive (byteArrayReadU64 (c.acctOrEmpty f.key).data 0))
      (TradeDone.bookOf (marketAt c f.key)).pool funds
        (TradeDone.read c ((inp c ms sg ix pid count).key 2) f.key).unpaid |||
    Impl.Settle.payable true (Impl.TradeRecords.isActive (byteArrayReadU64 (c.acctOrEmpty f.key).data 0))
      (TradeDone.bookOf (marketAt c f.key)).pool funds
        (TradeDone.read c ((inp c ms sg ix pid count).key 1) f.key).unpaid) == 0
  have zero (u : UInt64) (none : Positions.payable (marketAt c f.key) (marketAt c f.key).totalPosPnl.toNat u.toNat = 0) :
      Impl.Settle.payable true (Impl.TradeRecords.isActive (byteArrayReadU64 (c.acctOrEmpty f.key).data 0))
        (TradeDone.bookOf (marketAt c f.key)).pool funds u = 0 :=
    UInt64.toNat_inj.mp ((payable_is _ value u).trans none)
  rw [zero _ a, zero _ b]
  rfl

theorem Ready.looks {f : TrailEntry} {k : Nat} (mem : (f, k) ∈ (inp c ms sg ix pid count).rest.zipIdx)
    {b : OfferCall.Asked Read St} (capT : b.read.capT = (portfolioAt c ((inp c ms sg ix pid count).key 2)).capital)
    (capL : b.read.capL = (portfolioAt c ((inp c ms sg ix pid count).key 1)).capital) :
    ∃ b', call.askOne (inp c ms sg ix pid count) b (f, k) = .ok b' ∧ b'.read = b.read := by
  have at_ : f ∈ (inp c ms sg ix pid count).rest := (List.mem_zipIdx' mem).2 ▸ List.getElem_mem ..
  have acct := R.acct count at_
  have isM := (R.markets f at_).1
  obtain ⟨r, found⟩ := (R.listed count (List.mem_cons_of_mem _ List.mem_cons_self) R.taker).find_ok
    (a := (2 : Fin 4)) at_
  obtain ⟨q, foundQ⟩ := (R.listed count List.mem_cons_self R.loser).find_ok (a := (1 : Fin 4)) at_
  have P := (read_is R.sane R.taker acct 2 found).1
  have Q := (read_is R.sane R.loser acct 1 foundQ).1
  have upP := TradeLooks.upToDate_works R.sane R.taker isM R.upToDate.2 capT
  have upQ := TradeLooks.upToDate_works R.sane R.loser isM R.upToDate.1 capL
  obtain ⟨credit, creditIs⟩ := TradeLooks.credit_ok (R.sane.limits _ isM) (R.money count isM)
    (TradeDone.read c ((inp c ms sg ix pid count).key 2) f.key).unpaid
  have looks : ∃ s, (asks.look b.state b.read (call.legOf (inp c ms sg ix pid count) k)
      (Impl.TradeRecords.marketAsk.eval f.acct.data)
      (call.positionAt (Impl.TradeRecords.holdings 2) (c.acctOrEmpty ((inp c ms sg ix pid count).key 2)).data r)
      (call.positionAt (Impl.TradeRecords.holdings 1) (c.acctOrEmpty ((inp c ms sg ix pid count).key 1)).data q)).eval =
        .ok s := by
    rw [P, Q, acct]
    simp only [asks, lookCalc, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, _, ⟨(), upP, (), upQ, (), R.unpaid count at_, credit, creditIs, rfl⟩, rfl⟩
  obtain ⟨s, looked⟩ := looks
  unfold OfferCall.askOne
  dsimp only
  by_cases traded : call.traded (inp c ms sg ix pid count) k = true
  · refine ⟨{ b with offers := b.offers ++ [call.asks.offerWords ()], state := s }, Join.bind_ok.mpr ⟨r, found,
      Join.bind_ok.mpr ⟨q, foundQ, Join.bind_ok.mpr ⟨s, looked, ?_⟩⟩⟩, rfl⟩
    rw [ite_eq_left traded]
    rfl
  · refine ⟨{ b with state := s }, Join.bind_ok.mpr ⟨r, found, Join.bind_ok.mpr ⟨q, foundQ,
      Join.bind_ok.mpr ⟨s, looked, ?_⟩⟩⟩, rfl⟩
    rw [ite_eq_right traded]
    rfl

/-! ### Everything before the takeover -/

/-- **What is allowed passes**: the checks on the accounts and the first pass over the markets. -/
theorem before_works : ∃ b, call.before (inp c ms sg ix pid count) c.slot = .ok b := by
  have spec1 : VerifiedHandler.AccountSpec.Sat (inp c ms sg ix pid count) 1 Impl.TradeRecords.portfolioSpec :=
    CheckedCall.portfolio_ok (x := inp c ms sg ix pid count) R.loser rfl
      (R.sane.2.2.2 _ (.inr (.inr R.loser))) R.writable.1
  have spec2 : VerifiedHandler.AccountSpec.Sat (inp c ms sg ix pid count) 2 Impl.TradeRecords.portfolioSpec :=
    CheckedCall.portfolio_ok (x := inp c ms sg ix pid count) R.taker rfl
      (R.sane.2.2.2 _ (.inr (.inr R.taker))) R.writable.2
  have spec0 : VerifiedHandler.AccountSpec.Sat (inp c ms sg ix pid count) 0 Impl.TradeRecords.dexSpec :=
    CheckedCall.dex_ok (x := inp c ms sg ix pid count) R.dex rfl
      (R.sane.2.2.2 _ (.inl ⟨rfl, R.dex⟩))
  -- the taker's owner signs, and both portfolios are of this DEX
  obtain ⟨a, read, capT, capL⟩ : ∃ a, call.reads.read.eval (inp c ms sg ix pid count) = .ok a ∧
      a.capT = (portfolioAt c ((inp c ms sg ix pid count).key 2)).capital ∧
      a.capL = (portfolioAt c ((inp c ms sg ix pid count).key 1)).capital := by
    let word (n : Fin 4) (off : UInt64) : UInt64 := byteArrayReadU64 ((inp c ms sg ix pid count).acct n).data off.toNat
    refine ⟨⟨word 2 Rec.Portfolio.capitalOff, word 2 Rec.Portfolio.totalLockedMmOff, word 2 Rec.Portfolio.totalMmOff,
      word 2 Rec.Portfolio.totalImOff, word 1 Rec.Portfolio.capitalOff, word 1 Rec.Portfolio.totalLockedMmOff,
      word 1 Rec.Portfolio.totalMmOff, word 1 Rec.Portfolio.totalImOff, UInt64.ofNat ix.size⟩, ?_, rfl, rfl⟩
    change _ = Except.ok _
    simp only [call, reads, query_bind, query_pure, Query.signer, Query.same, Query.check, Query.word, Query.ixLen,
      Key.get, Except.ok.injEq, exists_eq_left', succeeds_test]
    exact ⟨(), ⟨R.signed, trivial⟩, (), ⟨decide_eq_true R.loser.2.2.2, trivial⟩, (),
      ⟨decide_eq_true R.taker.2.2.2, trivial⟩, (), ⟨decide_eq_true R.owner, trivial⟩, rfl⟩
  have pre : OfferCall.Rep.preEval call (inp c ms sg ix pid count) = .ok a := by
    unfold OfferCall.Rep.preEval
    rw [ite_eq_right (show ¬ call.reads.max < _ from Nat.not_lt.mpr R.few), ite_eq_right (Nat.not_lt.mpr (by
      change 1 + (inp c ms sg ix pid count).rest.length * 8 ≤ ix.size
      rw [R.data]
      omega))]
    refine (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ _ _).mpr ⟨fun s mem => ?_, fun s mem => ?_, read⟩
    · simp only [call, reads, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact spec0
      · exact spec1
      · exact spec2
    · simp only [call, reads, List.mem_cons, List.not_mem_nil, or_false] at mem
      rw [mem]
      exact R.two
  obtain ⟨b, fold⟩ := fold_works (I := fun b : OfferCall.Asked Read St => b.read = a)
    (f := call.askOne (inp c ms sg ix pid count)) (l := (inp c ms sg ix pid count).rest.zipIdx)
    (fun f mem b is => by
      obtain ⟨b', ok, same⟩ := R.looks count (f := f.1) (k := f.2) mem (b := b) (is ▸ capT) (is ▸ capL)
      exact ⟨b', ok, same.trans is⟩) ⟨a, [], call.asks.start a c.slot⟩ rfl
  have offers := Join.askFold_offers call (inp c ms sg ix pid count) _ _ _ fold
  refine ⟨b, (Join.before_iff call _ _ _).mpr ⟨a, pre, fun f mem => ?_, ⟨List.all_eq_true.mpr fun id mem => ?_,
    R.ids count⟩, fun _ => ?_, fun _ => ?_, fold, ?_⟩⟩
  · obtain ⟨is, written⟩ := R.markets f mem
    obtain ⟨acct, once⟩ := rest_entry count R.distinct mem
    exact CheckedCall.admit_ok rfl rfl acct once written is (R.sane.2.2.2 _ (.inr (.inl is)))
  · obtain ⟨f, at_, rfl⟩ := List.mem_map.mp mem
    rw [id_is (R.acct count at_)]
    exact bne_iff_ne.mpr (DexSol.numbered R.sane (R.markets f at_).1)
  · exact CheckedCall.covered_ok (R.listed count (List.mem_cons_of_mem _ List.mem_cons_self) R.taker)
  · exact CheckedCall.covered_ok (R.listed count List.mem_cons_self R.loser)
  · rw [offers, List.countP_eq_length_filter, R.asked]
    exact (by decide : 0 + 1 ≤ 8)

end

end Percolator.Core.Proofs.TakeoverRan
