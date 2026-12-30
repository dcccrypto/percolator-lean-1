import Percolator.Matchers.Proofs.LimitBookTradeExample

/-!
# The promise about a trade with our limit book is about something

The trade of `MakerIsSafeExample` on the chain that `LimitBookTradeExample.history` leaves.
-/
set_option autoImplicit false

namespace Percolator.LimitBook.Audit.Trade.Example
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.LimitBook
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (Call)
open Percolator.Core.Audit.TradeOp23.Example (accountsWith passed metas signers marketKeys)
open Percolator.Core.Proofs.TradeExamples (key)
open Percolator.Matchers.Audit.MatcherTrade
open Percolator.LimitBook.Proofs (effects quoteWorks)
open Percolator.Core.Proofs (RealCall)

/-! ### The request and the two quotes -/

/-- What Core asks: the book has answered nothing yet. -/
def asked : MatcherRequest := { MS.request with number := 1 }

def quotes : List LimitBook.Quote := [⟨101000000, 2000000⟩, ⟨101000000, 1000000⟩]

/-- A row that only the order in slot `i` can answer, at one price. -/
theorem only_answer (now : UInt64) (s : Orders) (a : MatcherRow) (i : Nat) (p n : UInt64) (side : a.takerBuys ≤ 1)
    (qty : 0 < a.qty) (mark : 0 < a.mark) (inside : i < 8) (can : CanAnswer now (s i) a p.toNat)
    (price : ∀ q, CanAnswer now (s i) a q → q = p.toNat) (others : ∀ k < 8, k ≠ i → ¬ ∃ q, CanAnswer now (s k) a q)
    (size : n = min a.qty (mostFor (s i) a)) (some_ : n ≠ 0) (whole : shrunk s i n a.makerContracts = s) :
    Answer now s a ⟨p, n⟩ (filled now s i n) := by
  refine ⟨side, qty, mark, i, inside, can, fun k small q other => ?_, size, some_,
    congrArg (fun t => filled now t i n) whole.symm⟩
  by_cases same : k = i
  · subst same
    rw [price q other]
    exact ⟨by unfold Better; split <;> exact Nat.lt_irrefl _, fun _ => Nat.le_refl _⟩
  · exact absurd ⟨q, other⟩ (others k small same)

/-- A fill of an order without a link changes only that order. -/
theorem filled_other (now : UInt64) (s : Orders) (i k : Nat) (q : UInt64) (link : (s i).link = NONE) (other : k ≠ i) :
    filled now s i q k = s k := by
  unfold filled
  dsimp only
  rw [ite_eq_right (fun c => absurd c.1 (by rw [link]; decide))]
  exact ite_eq_right other

private theorem cannot {now : UInt64} {r : Order} {a : MatcherRow} (no : r.active = 0 ∨ r.market ≠ a.marketId) :
    ¬ ∃ q, CanAnswer now r a q := fun ⟨_, can⟩ => no.elim can.1 (fun differ => differ can.2.1)

/-- A limit order at 101 can answer a row of its market that buys, at 101 only. -/
private theorem sells (now : UInt64) (r : Order) (a : MatcherRow)
    (same : r.market = a.marketId) (buys : a.takerBuys = 1) (young : a.oldPrice = 0)
    (mark : a.mark = 100000000) (band : a.bandBps = 500)
    (plain : r.active = 1 ∧ r.remaining = 5000000 ∧
      r.expiry = 0 ∧ r.buys = 0 ∧ r.flags = 0 ∧
      r.kind = LIMIT ∧ r.limit = 101000000) :
    CanAnswer now r a 101000000 ∧ ∀ q, CanAnswer now r a q → q = 101000000 := by
  obtain ⟨active, left, expiry, side, flags, kind, limit⟩ := plain
  have price : ∀ q, Price now r a.mark a.bandBps q → q = 101000000 := fun q h => by
    unfold Price at h
    dsimp only at h
    rw [ite_eq_left kind, ite_eq_right (show ¬r.flags &&& BETTER_PRICE ≠ 0 by
      rw [flags]; decide), limit] at h
    exact h.2
  refine ⟨?_, fun q can => price q can.2.2.2.2.2.2.2.2.1⟩
  unfold CanAnswer
  refine ⟨by rw [active]; decide, same, by rw [left]; decide, .inl expiry, by rw [side, buys]; decide,
    fun h => absurd (by rw [flags]; decide) h, young, fun h => absurd (by rw [flags]; decide) h, ?_, by decide,
    by decide, by rw [mark, band]; decide, fun h => absurd (by rw [flags]; decide) h,
    fun h => absurd (kind.symm.trans h) (by decide)⟩
  unfold Price
  dsimp only
  rw [ite_eq_left kind, ite_eq_right (show ¬r.flags &&& BETTER_PRICE ≠ 0 by
    rw [flags]; decide), limit]
  exact ⟨by decide, rfl⟩

/-- The two rows are answered by the two orders. -/
theorem answered (now : UInt64) (s : Orders) (zero : s 0 = order 0 1) (one : s 1 = order 1 2)
    (rest : ∀ n < 8, n ≠ 0 → n ≠ 1 → s n = empty) :
    ∃ after, Answers now s (asked.asks.map (·.asRow)) quotes after := by
  have none_ : empty.active = 0 := by decide +kernel
  have link : (s 0).link = NONE := by rw [zero]; decide +kernel
  have other : ∀ k, k ≠ 0 → filled now s 0 2000000 k = s k := fun k h => filled_other now s 0 k _ link h
  have plain : ∀ (slot : UInt8) (market : UInt64), slot = 0 ∧ market = 1 ∨ slot = 1 ∧ market = 2 →
      (order slot market).active = 1 ∧ (order slot market).remaining = 5000000 ∧ (order slot market).expiry = 0 ∧
      (order slot market).buys = 0 ∧ (order slot market).flags = 0 ∧ (order slot market).kind = LIMIT ∧
      (order slot market).limit = 101000000 := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel
  have first := sells now (order 0 1) ⟨1, 0, SIDE_LONG, 1, 2000000, 100000000, 500, 1000000⟩ (by decide +kernel) rfl rfl
    rfl rfl (plain 0 1 (.inl ⟨rfl, rfl⟩))
  have second := sells now (order 1 2) ⟨1, 0, SIDE_FLAT, 2, 1000000, 100000000, 500, 0⟩ (by decide +kernel) rfl rfl
    rfl rfl (plain 1 2 (.inr ⟨rfl, rfl⟩))
  refine ⟨_, _, only_answer now s ⟨1, 0, SIDE_LONG, 1, 2000000, 100000000, 500, 1000000⟩ 0 101000000 2000000
      (by decide) (by decide) (by decide) (by decide) (zero ▸ first.1) (fun q => zero ▸ first.2 q)
      (fun k small h => cannot ?_) (by rw [zero]; decide +kernel) (by decide) (shrunk_off _ _ _ _ ?_),
    _, only_answer now (filled now s 0 2000000) ⟨1, 0, SIDE_FLAT, 2, 1000000, 100000000, 500, 0⟩ 1 101000000 1000000
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun k small h => cannot ?_) ?_ (by decide)
      (shrunk_off _ _ _ _ ?_), rfl⟩
  rotate_left
  · rintro k (rfl | ⟨rfl, lt⟩)
    · rw [zero]; decide +kernel
    · rw [link] at lt; exact absurd lt (by decide)
  rotate_left 4
  · rintro k (rfl | ⟨rfl, lt⟩)
    · rw [other 1 (by decide), one]; decide +kernel
    · rw [other 1 (by decide), one] at lt; exact absurd lt (by decide +kernel)
  · by_cases k1 : k = 1
    · subst k1
      rw [one]
      exact .inr (by decide +kernel)
    · rw [rest k small h k1]
      exact .inl none_
  · rw [other 1 (by decide), one]
    exact second.1
  · rw [other 1 (by decide), one]
    exact second.2
  · by_cases k0 : k = 0
    · subst k0
      refine .inr ?_
      have market : (filled now s 0 2000000 0).market = (s 0).market := by
        unfold filled
        dsimp only
        rw [ite_eq_right (fun c => absurd c.1 (by rw [link]; decide))]
        rfl
      rw [market, zero]
      decide +kernel
    · rw [other k k0, rest k small k0 h]
      exact .inl none_
  · rw [other 1 (by decide), one]
    decide +kernel

/-! ### The book quotes: the call that Core will make -/

section
variable {c : Chain} {s : Orders}

theorem maker_size : (MS.chain.acctOrEmpty (key 51)).data.size = 904 := by decide +kernel

theorem sysvar_size : sysvar.data.size = 330 := by decide +kernel

theorem maker_record {c : Chain} {s : Orders} (at_ : BookAt c s) :
    c.acctOrEmpty (key 51) = MS.chain.acctOrEmpty (key 51) :=
  (at_.frame _ (by decide)).trans ((start_same _ _ (by decide)).trans (between_same _ (by decide)))

theorem sysvar_record {c : Chain} {s : Orders} (at_ : BookAt c s) :
    c.acctOrEmpty DslIxSysvar.sysvarInstructionsId = sysvar := by
  rw [at_.frame _ (by decide), start_same _ _ (by decide)]
  rfl

def quoting (at_ : BookAt c s) : Quoting where
  c := c
  pid := key 40
  sg := []
  ix := ⟨asked.bytes.toArray⟩
  metas := metasOf passed
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    obtain ⟨data, size, -, account⟩ := at_.account
    have maker : (c.acctOrEmpty (key 51)).data.size = 904 := by
      rw [maker_record at_]
      exact maker_size
    have instructions : (c.acctOrEmpty DslIxSysvar.sysvarInstructionsId).data.size = 330 := by
      rw [sysvar_record at_]
      exact sysvar_size
    refine TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide) (by decide +kernel) fun m hm => ?_
    simp only [metasOf, passed, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [account]; dsimp only; rw [size]; decide
    · rw [maker]; decide
    · rw [instructions]; decide
  opcode := ⟨by decide +kernel, by decide +kernel⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem rows_are (at_ : BookAt c s) : (quoting at_).rows = asked.asks.map (·.asRow) := by
  have count : (quoting at_).count = 2 := by
    change (byteArrayRead ⟨asked.bytes.toArray⟩ MatcherHead.count.toNat).toNat = 2
    rw [asked.count_bytes]
    rfl
  unfold Audit.Quoting.rows
  rw [count]
  exact asked.rows_bytes

theorem quoting_allowed (at_ : BookAt c s) (zero : s 0 = order 0 1) (one : s 1 = order 1 2)
    (rest : ∀ n, n ≠ 0 → n ≠ 1 → s n = empty) : (quoting at_).Allowed := by
  have count : (quoting at_).count = 2 := by
    change (byteArrayRead ⟨asked.bytes.toArray⟩ MatcherHead.count.toNat).toNat = 2
    rw [asked.count_bytes]
    rfl
  have keys : (view (quoting at_).book.old.data).head.owner = key 31 ∧
      (view (quoting at_).book.old.data).head.percolatorProg = key 1 ∧
      (view (quoting at_).book.old.data).head.dex = key 10 := ⟨at_.head.1, at_.head.2.1, at_.head.2.2.1⟩
  have maker : (quoting at_).portfolio.old = MS.chain.acctOrEmpty (key 51) := maker_record at_
  have instructions : (quoting at_).sysvar.old = sysvar := sysvar_record at_
  obtain ⟨after, answers⟩ := answered (quoting at_).c.slot (view (quoting at_).book.old.data).order
    ((at_.orders 0 (by decide)).trans zero) ((at_.orders 1 (by decide)).trans one)
    (fun n small h0 h1 => (at_.orders n small).trans (rest n h0 h1))
  refine ⟨rfl, by change [key 41, key 51, DslIxSysvar.sysvarInstructionsId].Nodup; decide, by omega, by omega,
    ?_, ?_, isBook at_, ?_, quotes, after, rows_are at_ ▸ answers⟩
  · change 16 + (quoting at_).count * 48 ≤ (⟨asked.bytes.toArray⟩ : ByteArray).size
    rw [count, asked.size_bytes]
    decide
  · change metaIsWritable (metasOf passed) (key 41) = true
    decide
  · unfold Audit.Quoting.FromPercolator
    simp only [keys.1, keys.2.1, keys.2.2, maker, instructions]
    refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by change _ = key 41; decide +kernel, by change DslIxSysvar.sysvarInstructionsId = _; decide,
      ?_⟩
    change CallerIs sysvar.data (key 1) (key 10) (key 51) (key 41)
    unfold CallerIs
    decide +kernel

end

/-! ### The trade and everything that the promise asks of it -/

theorem market_keys : ∀ k ∈ marketKeys, k ≠ key 41 ∧ k ≠ DslIxSysvar.sysvarInstructionsId := by decide +kernel

theorem fills_at : ∀ f ∈ MS.fills, f.market ∈ marketKeys ∧ f.buyer ∈ [key 50, key 51] ∧
    f.seller ∈ [key 50, key 51] := by decide +kernel

theorem _root_.Percolator.LimitBook.Audit.Trade.tradeGoesThroughNV : TradeGoesThroughNV := by
  obtain ⟨c, s, at_, zero, one, rest⟩ := history
  obtain ⟨data, size, -, account⟩ := at_.account
  have same : ∀ k, k ≠ key 41 → k ≠ DslIxSysvar.sysvarInstructionsId → c.acctOrEmpty k = MS.chain.acctOrEmpty k :=
    fun k first second => (at_.frame k first).trans ((start_same _ _ first).trans (between_same _ second))
  have clock : c.slot = MS.chain.slot := congrArg (·.1) at_.clock
  -- the book's own run of the quote
  have ran_ : (quoting at_).ok := quoteWorks dep (quoting at_) at_.reached rfl
    (by rw [rows_are at_]; decide +kernel) (quoting_allowed at_ zero one rest)
  obtain ⟨-, changed, only⟩ := effects.2.2.1 _ ran_
  obtain ⟨frame, book, size', -⟩ := after_call (quoting at_) ran_ (quoting at_).book rfl rfl changed rfl only
  obtain ⟨post, run, accepted⟩ := id ran_
  have committed : (quoting at_).committed = commitIx c (metasOf passed) [] post := by
    unfold Attempt.committed
    rw [(quoting at_).result_of_run run accepted]
    rfl
  have ran : CalleeRan (key 40) LimitBook.entry asked.bytes passed c (quoting at_).committed :=
    ⟨defaultCpiHandler, [], fun _ _ => none, [], ⟨asked.bytes.toArray⟩, post,
      defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil, List.toList_toArray .., fun k =>
        ⟨(nomatch ·), fun ⟨w, member⟩ => by
          simp only [passed, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, and_false, List.not_mem_nil, or_false]
            at member⟩,
      (quoting at_).fits, run, accepted, committed⟩
  have kept : ∀ a ∈ passed, ((quoting at_).committed.acctOrEmpty a.1).owner = (c.acctOrEmpty a.1).owner ∧
      ((quoting at_).committed.acctOrEmpty a.1).lamports = (c.acctOrEmpty a.1).lamports ∧
      ((quoting at_).committed.acctOrEmpty a.1).data.size = (c.acctOrEmpty a.1).data.size := by
    intro a member
    simp only [passed, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [book]
      exact ⟨rfl, rfl, size'⟩
    · rw [frame _ (show key 51 ≠ key 41 by decide)]
      exact ⟨rfl, rfl, rfl⟩
    · rw [frame _ (show DslIxSysvar.sysvarInstructionsId ≠ key 41 by decide)]
      exact ⟨rfl, rfl, rfl⟩
  have small : ∀ a ∈ passed, (c.acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
    intro a member
    simp only [passed, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [account]
      change data.size ≤ _
      rw [size]
      decide
    · rw [maker_record at_, maker_size]
      decide
    · rw [sysvar_record at_, sysvar_size]
      decide
  let real : RealCall := ⟨key 40, LimitBook.entry, asked.bytes, passed, c, (quoting at_).committed, ran, kept, small⟩
  have owner : ∀ a ∈ passed, a.2.1 = true → (c.acctOrEmpty a.1).owner ≠ key 1 := by
    intro a member writes
    simp only [passed, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [account]
      change key 40 ≠ key 1
      decide
    · cases writes
    · cases writes
  have bound : AgaveTxBounds c metas signers MS.data := by
    refine (TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide) (by decide +kernel) fun m hm => ?_)
    by_cases book_ : m.key = key 41
    · rw [book_, account]
      change data.size ≤ _
      rw [size]
      decide
    by_cases instructions : m.key = DslIxSysvar.sysvarInstructionsId
    · rw [instructions, sysvar_record at_, sysvar_size]
      decide
    rw [same _ book_ instructions]
    exact MS.setup.sizes m hm
  let t : Call :=
    { c := c, pid := key 1, sg := signers, ix := MS.data, metas := metas, cpi := real.cpi,
      linked := [pubkeyToBytes (key 40)], returns := fun _ _ => none, enough := by decide, fits := bound,
      opcode := by decide +kernel,
      policy := real.policy (show key 40 ≠ splTokenProgId by decide) (show key 40 ≠ systemProgId by decide) owner,
      unlinked := MS.trade.unlinked }
  have orders : t.orders = MS.orders := MS.orders_are
  -- everything that Core reads of an account outside of the two is as in the Core example
  have dex : c.acctOrEmpty (key 10) = MS.chain.acctOrEmpty (key 10) := same _ (by decide) (by decide)
  have taker : c.acctOrEmpty (key 50) = MS.chain.acctOrEmpty (key 50) := same _ (by decide) (by decide)
  have maker : c.acctOrEmpty (key 51) = MS.chain.acctOrEmpty (key 51) := maker_record at_
  have market : ∀ k ∈ marketKeys, c.acctOrEmpty k = MS.chain.acctOrEmpty k := fun k member =>
    same _ (market_keys k member).1 (market_keys k member).2
  have before : MS.trade.Allowed := Percolator.Core.Proofs.TradeWithMatcherPage.onlyIf MS.trade MS.happened
  have keys : MS.trade.keys = marketKeys := by decide +kernel
  have before_ := before
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -, -, -, h19, h20, h21, h22, h23⟩,
    few, lines, fresh, freshMaker, eight, eightMaker⟩ := before_
  have passed_ : Passed MS.chain (key 1) (key 10) (key 50) (key 51) marketKeys := keys ▸ h23
  have held : ∀ p ∈ [key 50, key 51], c.acctOrEmpty p = MS.chain.acctOrEmpty p := by
    intro p member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact taker
    · exact maker
  have legs : ∀ p ∈ [key 50, key 51], ∀ l ∈ positions MS.chain p,
      c.acctOrEmpty l.market = MS.chain.acctOrEmpty l.market := fun p member l there =>
    market _ (passed_.2.2.2 p member l there)
  have pos : ∀ p ∈ [key 50, key 51], positions c p = positions MS.chain p := fun p member => by
    unfold positions
    rw [held p member]
  have at50 : key 50 ∈ [key 50, key 51] := List.mem_cons_self
  have at51 : key 51 ∈ [key 50, key 51] := List.mem_cons_of_mem _ List.mem_cons_self
  have marketIs : ∀ k ∈ marketKeys, marketAt c k = marketAt MS.chain k := fun k member => by
    unfold marketAt
    rw [market k member]
  have portfolio : ∀ p ∈ [key 50, key 51], PortfolioOf MS.chain (key 1) (key 10) p →
      PortfolioOf c (key 1) (key 10) p := fun p member is => by
    unfold PortfolioOf portfolioAt at is ⊢
    rw [held p member]
    exact is
  have freshAt : ∀ p ∈ [key 50, key 51], ∀ except, Fresh MS.chain p except → Fresh c p except := by
    intro p member except is l there outside
    rw [pos p member] at there
    have := is l there outside
    dsimp only at this ⊢
    unfold portfolioAt at this ⊢
    rw [marketIs _ (passed_.2.2.2 p member l there), held p member]
    exact this
  have writable : ∀ m ∈ t.markets, m.writable := by
    have same : t.markets.map (·.writable) = MS.trade.markets.map (·.writable) := rfl
    intro m member
    have listed : m.writable ∈ MS.trade.markets.map (·.writable) := same ▸ List.mem_map_of_mem member
    obtain ⟨m', there, is⟩ := List.mem_map.mp listed
    exact is ▸ h6 m' there
  have allowed : t.Allowed := by
    refine ⟨⟨h1, h2, h3, h4, h5, writable, h7, ?_, portfolio _ at50 h9, portfolio _ at51 h10, h11, ?_, ?_, ?_, h15,
      ?_, ?_, ?_, h19, h20, h21, h22, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change DexOf c (key 1) (key 10)
      unfold DexOf
      rw [dex]
      exact h8
    · change (Rec.Portfolio.readBytes (c.acctOrEmpty (key 50)).data).owner = _
      rw [taker]
      exact h12
    · change (Rec.Portfolio.readBytes (c.acctOrEmpty (key 51)).data).owner ≠ _
      rw [maker]
      exact h13
    · change (Rec.Portfolio.readBytes (c.acctOrEmpty (key 51)).data).matcherCtx = _
      rw [maker]
      exact h14
    · change (c.acctOrEmpty (key 41)).owner = key 40
      rw [account]
    · change (c.acctOrEmpty (key 41)).lamports ≠ 0
      rw [account]
      change (1 : UInt64) ≠ 0
      decide
    · change MatcherAnswerAt.size ≤ (c.acctOrEmpty (key 41)).data.size
      rw [account]
      change _ ≤ data.size
      rw [size]
      decide
    · change Passed c (key 1) (key 10) (key 50) (key 51) t.keys
      rw [show t.keys = marketKeys from keys]
      obtain ⟨count, each, sorted, holds⟩ := passed_
      refine ⟨count, fun k member => ?_, ?_, fun p listed l there => holds p listed l (pos p listed ▸ there)⟩
      · have := each k member
        unfold MarketOf marketAt at this ⊢
        rw [market k member]
        exact this
      · have : marketKeys.map (fun k => (marketAt c k).marketId.toNat) =
            marketKeys.map (fun k => (marketAt MS.chain k).marketId.toNat) :=
          List.map_congr_left fun k member => by rw [marketIs k member]
        rw [this]
        exact sorted
    · rw [orders, ← MS.orders_are]
      exact few
    · intro o member
      have was : o ∈ MS.trade.orders := by
        rw [MS.orders_are, ← orders]
        exact member
      have inside : o.market ∈ marketKeys := by
        have all : o ∈ TradeText.orders MS.trade.keys MS.trade.ix := (List.mem_filter.mp was).1
        obtain ⟨⟨k, i⟩, here, rfl⟩ := List.mem_map.mp all
        exact keys ▸ List.fst_mem_of_mem_zipIdx here
      change o.price ≠ 0 ∧ 0 < (marketAt c o.market).markPrice ∧ ((marketAt c o.market).status = STATUS_ACTIVE ∨
        (marketAt c o.market).status = STATUS_WINDDOWN)
      rw [marketIs _ inside]
      exact lines o was
    · exact freshAt _ at50 _ fresh
    · exact freshAt _ at51 _ freshMaker
    · change EightPlaces c (key 50) _
      unfold EightPlaces
      rw [pos _ at50]
      exact eight
    · change EightPlaces c (key 51) _
      unfold EightPlaces
      rw [pos _ at51]
      exact eightMaker
  have sane : Sane c (key 1) (key 10) := by
    have first : Sane between (key 1) (key 10) :=
      MS.sane_frame (c := MS.chain) (x := DslIxSysvar.sysvarInstructionsId)
        (fun k other => between_same k other) (by decide +kernel) (by decide +kernel) (by decide) MS.sane
    refine MS.sane_frame (c := between) (x := key 41)
      (fun k other => (at_.frame k other).trans (start_same _ _ other)) (by decide +kernel) ?_ ?_ first
    · rw [account]
      change key 40 ≠ key 1
      decide
    · rw [clock]
      decide
  have covers : VaultCovers c (key 1) (key 10) (key 60) := fun ks once_ => by
    have foreign : ∀ (d : Chain) k, (d.acctOrEmpty k).owner ≠ key 1 → owedBy d (key 1) (key 10) k = 0 := by
      intro d k other
      unfold owedBy
      dsimp only
      rw [ite_eq_right fun is => other is.1, ite_eq_right fun is => other is.1]
    have each : ∀ k, owedBy c (key 1) (key 10) k = owedBy MS.chain (key 1) (key 10) k := by
      intro k
      by_cases book_ : k = key 41
      · subst book_
        rw [foreign c _ (by rw [account]; change key 40 ≠ key 1; decide), foreign MS.chain _ (by decide +kernel)]
      by_cases instructions : k = DslIxSysvar.sysvarInstructionsId
      · subst instructions
        rw [foreign c _ (by rw [sysvar_record at_]; decide), foreign MS.chain _ (by decide +kernel)]
      simp only [owedBy, MarketOf, PortfolioOf, marketAt, portfolioAt, same k book_ instructions]
      rfl
    have vault : tokens c (key 60) = tokens MS.chain (key 60) := by
      unfold tokens
      rw [same (key 60) (by decide) (by decide)]
    rw [vault]
    refine Nat.le_trans (Nat.le_of_eq ?_) (MS.covers ks once_)
    exact congrArg List.sum (List.map_congr_left fun k _ => each k)
  have wired : BookWired dep t (key 60) := by
    refine ⟨⟨real.deployed, sane, covers, ⟨fun m hm => ?_, MS.setup.count, MS.setup.packet, MS.setup.keys⟩, ?_⟩,
      at_.reached, rfl⟩
    · by_cases book_ : m.key = key 41
      · change (c.acctOrEmpty m.key).data.size ≤ _
        rw [book_, account]
        change data.size ≤ _
        rw [size]
        decide
      by_cases instructions : m.key = DslIxSysvar.sysvarInstructionsId
      · change (c.acctOrEmpty m.key).data.size ≤ _
        rw [instructions, sysvar_record at_, sysvar_size]
        decide
      change (c.acctOrEmpty m.key).data.size ≤ _
      rw [same _ book_ instructions]
      exact MS.setup.sizes m hm
    · change (c.acctOrEmpty (key 41)).executable = false
      rw [account]
  have sent : (TradeOp23.request c (key 51) (key 41) t.orders).bytes = asked.bytes := by
    have number : TradeOp23.number c (key 41) = 1 := by
      change (view (c.acctOrEmpty (key 41)).data).head.seq + 1 = 1
      rw [at_.head.2.2.2]
      rfl
    have rows : t.orders.map (TradeOp23.row c (key 51)) = MS.orders.map (TradeOp23.row MS.chain (key 51)) := by
      rw [orders]
      refine List.map_congr_left fun o member => ?_
      have inside : o.market ∈ marketKeys := by
        have all : o ∈ TradeText.orders MS.trade.keys MS.trade.ix :=
          (List.mem_filter.mp (show o ∈ MS.trade.orders by rw [MS.orders_are]; exact member)).1
        obtain ⟨⟨k, i⟩, here, rfl⟩ := List.mem_map.mp all
        exact keys ▸ List.fst_mem_of_mem_zipIdx here
      have legsSame : legsIn c (key 51) o.market = legsIn MS.chain (key 51) o.market := by
        unfold legsIn
        rw [pos _ at51]
      simp only [TradeOp23.row, position, legsSame, marketIs _ inside, Young, clock]
      rfl
    have was : MS.orders.map (TradeOp23.row MS.chain (key 51)) = MS.request.asks := by
      have asks := congrArg MatcherRequest.asks MS.request_is
      simp only [TradeOp23.request] at asks
      exact asks
    refine congrArg MatcherRequest.bytes ?_
    change MatcherRequest.mk (TradeOp23.number c (key 41)) (t.orders.map (TradeOp23.row c (key 51))) =
      MatcherRequest.mk 1 MS.request.asks
    rw [number, rows, was]
  have runs : MatcherAnswersIfRuns LimitBook.entry t := fun _ _ => by
    change Accepts real.cpi (key 40) (TradeOp23.request c (key 51) (key 41) t.orders).bytes passed c
    rw [sent]
    exact real.accepts (fun _ _ => rfl) rfl
  have lists : ListsThisCall t := by
    change CallerIs (c.acctOrEmpty DslIxSysvar.sysvarInstructionsId).data (key 1) (key 10) (key 51) (key 41)
    rw [sysvar_record at_]
    unfold CallerIs
    decide +kernel
  have makers : MakersBook dep t := by
    refine ⟨isBook at_, at_.head.2.1, at_.head.2.2.1, at_.head.1.trans ?_⟩
    change key 31 = (Rec.Portfolio.readBytes (c.acctOrEmpty (key 51)).data).owner
    rw [maker]
    decide +kernel
  have answers : OrdersAnswer t quotes := by
    have asRows : Audit.Trade.rows t = asked.asks.map (·.asRow) := by
      have count : t.orders.length = 2 := by
        rw [orders, MS.orders_two]
        rfl
      unfold Audit.Trade.rows
      rw [count]
      change (List.range 2).map (MatcherRequest.row ⟨(TradeOp23.request c (key 51) (key 41) t.orders).bytes.toArray⟩) =
        _
      rw [sent]
      exact asked.rows_bytes
    obtain ⟨after, is⟩ := answered c.slot (view (c.acctOrEmpty (key 41)).data).order
      ((at_.orders 0 (by decide)).trans zero) ((at_.orders 1 (by decide)).trans one)
      (fun n small h0 h1 => (at_.orders n small).trans (rest n h0 h1))
    exact ⟨List.cons_ne_nil _ _, after, asRows ▸ is⟩
  have can : CanTrade c (key 50) (key 51) MS.fills :=
    Percolator.Matchers.Proofs.canTrade_frame (c := MS.chain) clock held
      (fun f member => market _ (fills_at f member).1) legs (fun f member => (fills_at f member).2) MS.canTrade
  refine ⟨dep, t, key 60, quotes, allowed, wired, lists, runs, makers, answers, MS.limitsAllow, ?_⟩
  change CanTrade c t.taker.key t.maker.key (fillsOf MS.trade MS.offers)
  rw [MS.fills_are, show t.taker.key = key 50 from rfl, show t.maker.key = key 51 from rfl]
  exact can

end Percolator.LimitBook.Audit.Trade.Example

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.LimitBook.Audit.Trade."
