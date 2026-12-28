import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.TakeoverPasses

/-!
# An allowed takeover succeeds

`after_works`: if the calculation accepts the numbers of the records, the program writes its result back without an
error. Every sum over the records is a sum that the calculation has made, so it has 64 bits.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverRan

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Impl.TakeoverProgram
open Percolator.Core.Impl.TradeRecords (holdings positionWords bookWords)
open Percolator.Core.Proofs.TradeTable

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf marketAt portfolioAt positionIn

/-! ### The records -/

/-- The sums in the header, as sums over the eight places. -/
theorem header_sums {dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    (TradeDone.purseOf c p).locked.toNat = TradeRows.sumRec (·.lockedMm) (c.acctOrEmpty p).data ∧
    (TradeDone.purseOf c p).allMm.toNat = TradeRows.sumRec (·.cachedMm) (c.acctOrEmpty p).data ∧
    (TradeDone.purseOf c p).allIm.toNat = TradeRows.sumRec (·.cachedIm) (c.acctOrEmpty p).data := by
  have exact_ := (sane.2.1 p is).1
  have good := rows_ok sane is
  have total : ∀ f : Rec.Leg → UInt64, f noPosition = 0 →
      sumOf f (c.acctOrEmpty p).data = TradeRows.sumRec f (c.acctOrEmpty p).data := by
    intro f zero
    unfold sumOf TradeRows.sumRec
    refine congrArg List.sum (List.map_congr_left fun n m => ?_)
    dsimp only
    split
    · next free =>
      rw [good.free n (List.mem_range.mp m) free, zero]
      rfl
    · rfl
  unfold TradeDone.purseOf portfolioAt
  exact ⟨exact_.1.trans (total _ rfl), exact_.2.1.trans (total _ rfl), exact_.2.2.1.trans (total _ rfl)⟩

theorem sum_works {a : Fin 4} {d : ByteArray} {off : Nat} (f : Rec.Leg → UInt64)
    (at_ : ∀ j, byteArrayReadU64 d (136 + j * 96 + off) = f (positionIn d j))
    (small : TradeRows.sumRec f d < 2 ^ 64) : ∃ v, OfferCall.sumOf (holdings a) d off = .ok v := by
  have same : ((List.range 8).map fun j => (byteArrayReadU64 d (136 + j * 96 + off)).toNat).sum =
      TradeRows.sumRec f d := by
    unfold TradeRows.sumRec
    exact congrArg List.sum (List.map_congr_left fun j _ => congrArg UInt64.toNat (at_ j))
  rw [← same] at small
  exact ⟨_, ite_eq_left small⟩

/-- The three sums over the records of one portfolio can be computed. -/
theorem sums_work {a : Fin 4} {d : ByteArray} (lock : TradeRows.sumRec (·.lockedMm) d < 2 ^ 64)
    (mm : TradeRows.sumRec (·.cachedMm) d < 2 ^ 64) (im : TradeRows.sumRec (·.cachedIm) d < 2 ^ 64) :
    ∃ u v w, List.mapM (OfferCall.sumOf (holdings a) d) [88, 72, 80] = .ok [u, v, w] := by
  have words : ∀ n : Nat, byteArrayReadU64 d (136 + n * 96 + 88) = (positionIn d n).lockedMm ∧
      byteArrayReadU64 d (136 + n * 96 + 72) = (positionIn d n).cachedMm ∧
      byteArrayReadU64 d (136 + n * 96 + 80) = (positionIn d n).cachedIm := fun n => by
    rw [Words.positionIn_eq]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨u, h1⟩ := sum_works (a := a) (·.lockedMm) (fun n => (words n).1) lock
  obtain ⟨v, h2⟩ := sum_works (a := a) (·.cachedMm) (fun n => (words n).2.1) mm
  obtain ⟨w, h3⟩ := sum_works (a := a) (·.cachedIm) (fun n => (words n).2.2) im
  refine ⟨u, v, w, ?_⟩
  simp only [List.mapM_cons, List.mapM_nil, h1, h2, h3]
  rfl

/-- The top-up finds the record that was just written. -/
theorem top_works {a : Fin 4} {m : Bool} {d₀ T : ByteArray} (good : TradeRows.Good d₀) {key : Pubkey} {id : UInt64}
    {j : Nat} (placed_ : call.place (holdings a) d₀ id key = .ok (j, T)) (y : Impl.TradeFill.Position) (s : St) : ∃ F,
    call.topOne topUp m (holdings a) (OfferCall.put T (136 + j * 96) (positionWords y)) s id key = .ok (F, s) := by
  obtain ⟨-, -, -, each⟩ := TradeRows.Rows.fill (TradeRows.Rows.nil good) good (key := key) (id := id) (by simp) placed_
  obtain ⟨rs, -⟩ := each y
  obtain ⟨k, lt, is⟩ := rs.each _ (List.mem_singleton.mpr rfl : (⟨key, id, some y⟩ : TradeRows.Row) ∈ _)
  have found : call.find (holdings a) (OfferCall.put T (136 + j * 96) (positionWords y)) id key = .ok (some k) :=
    TradeRows.find_there rs.toGood lt is
  unfold OfferCall.topOne
  rw [found]
  exact ⟨_, rfl⟩

/-- What the calculation leaves of one side fits into the records and the header. -/
theorem side_works {dex p key : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) {a : Fin 4}
    {id : UInt64} {j : Nat} {T F : ByteArray} {m : Bool} {s s' : St} {y : Impl.TradeFill.Position}
    {q : Impl.TradeFill.Purse}
    (placed_ : call.place (holdings a) (c.acctOrEmpty p).data id key = .ok (j, T))
    (read_ : TradeDone.positionOf (positionIn T j) = TradeDone.read c p key) (sound : Sound y)
    (top : call.topOne topUp m (holdings a) (OfferCall.put T (136 + j * 96) (positionWords y)) s id key = .ok (F, s'))
    (locked : q.locked.toNat + (TradeDone.read c p key).lock.toNat =
      (TradeDone.purseOf c p).locked.toNat + y.lock.toNat)
    (allMm : q.allMm.toNat + (TradeDone.read c p key).mm.toNat = (TradeDone.purseOf c p).allMm.toNat + y.mm.toNat)
    (allIm : q.allIm.toNat + (TradeDone.read c p key).im.toNat = (TradeDone.purseOf c p).allIm.toNat + y.im.toNat) :
    ∃ u v w, List.mapM (OfferCall.sumOf (holdings a) F) [88, 72, 80] = .ok [u, v, w] := by
  obtain ⟨-, r, found, clear⟩ := top_record top
  have table := table_of (F := F) (rows_ok sane is) placed_ read_ sound found clear
  have one := table.sums _ _ TradeRows.reads_lock fun l s => (sound.flat l s).2.2
  have two := table.sums _ _ TradeRows.reads_mm fun l s => (sound.flat l s).1
  have three := table.sums _ _ TradeRows.reads_im fun l s => (sound.flat l s).2.1
  have h := header_sums sane is
  have b1 := q.locked.toNat_lt
  have b2 := q.allMm.toNat_lt
  have b3 := q.allIm.toNat_lt
  exact sums_work (by omega) (by omega) (by omega)

/-! ### Everything after the checks -/

variable (count : 4 ≤ ms.length) {vault : Pubkey} {e : TrailEntry} {i : Nat}

open Classical in
/-- **The rest succeeds.** `runs`: the calculation accepts the numbers of the records. -/
theorem after_works (bounds : AgaveTxBounds c ms sg ix) (R : Ready c ms ix pid vault (inp c ms sg ix pid count) e i)
    (active : (marketAt c e.key).status = STATUS_ACTIVE) (young : Young c (marketAt c e.key))
    (priced : Priced c ((inp c ms sg ix pid count).key 2))
    (holds : ∃ l ∈ positions c ((inp c ms sg ix pid count).key 1), l.market = e.key)
    (room : (positions c ((inp c ms sg ix pid count).key 2)).length < 8)
    (runs : ∀ gains : UInt64, gains.toNat = min (TakeoverText.Hit.gains ⟨c, c, pid,
        (inp c ms sg ix pid count).key 0, e.key, (inp c ms sg ix pid count).key 1, (inp c ms sg ix pid count).key 2,
        call.legOf (inp c ms sg ix pid count) i⟩ ((inp c ms sg ix pid count).key 1)) (2 ^ 64 - 1) →
      ∃ r, (Impl.Takeover.takeOver (TradeDone.termsOf (marketAt c e.key)) (marketAt c e.key).liqFeeBps
        (call.legOf (inp c ms sg ix pid count) i) gains true (TradeDone.bookOf (marketAt c e.key))
        (TradeDone.read c ((inp c ms sg ix pid count).key 1) e.key)
        (TradeDone.read c ((inp c ms sg ix pid count).key 2) e.key)
        (TradeDone.purseOf c ((inp c ms sg ix pid count).key 1))
        (TradeDone.purseOf c ((inp c ms sg ix pid count).key 2))).eval = .ok r)
    {b : OfferCall.Asked Read St} (did : call.before (inp c ms sg ix pid count) c.slot = .ok b) :
    ∃ out, call.after (inp c ms sg ix pid count) (inp c ms sg ix pid count) b () = .ok out := by
  have B := before_facts count bounds R.sane did
  have len : b.read.len = UInt64.ofNat ix.size := B.len
  have listedL := R.listed count List.mem_cons_self R.loser
  have listedT := R.listed count (List.mem_cons_of_mem _ List.mem_cons_self) R.taker
  have size := R.data
  have asked := R.asked
  have at_i : (e, i) ∈ (inp c ms sg ix pid count).rest.zipIdx := by
    have : (e, i) ∈ (inp c ms sg ix pid count).rest.zipIdx.filter
        fun a => call.traded (inp c ms sg ix pid count) a.2 := by
      rw [asked]
      exact List.mem_cons_self
    exact (List.mem_filter.mp this).1
  have traded : call.traded (inp c ms sg ix pid count) i = true := by
    have : (e, i) ∈ (inp c ms sg ix pid count).rest.zipIdx.filter
        fun a => call.traded (inp c ms sg ix pid count) a.2 := by
      rw [asked]
      exact List.mem_cons_self
    exact (List.mem_filter.mp this).2
  have sane := R.sane
  have up := R.upToDate
  have tp : ((inp c ms sg ix pid count).acct 2).data = (c.acctOrEmpty ((inp c ms sg ix pid count).key 2)).data := rfl
  have mq : ((inp c ms sg ix pid count).acct 1).data = (c.acctOrEmpty ((inp c ms sg ix pid count).key 1)).data := rfl
  clear R did
  generalize inp c ms sg ix pid count = x at *
  generalize x.key 1 = q at *
  generalize x.key 2 = p at *
  generalize x.key 0 = dex at *
  have at_ : e ∈ x.rest := (List.mem_zipIdx' at_i).2 ▸ List.getElem_mem ..
  have acct := B.accts e at_
  have isM := B.market e at_
  have id_ := id_is (c := c) acct
  have short := B.short
  -- the counters
  have flags : b.state.flags = flagsOf x.rest.length 0 false := by
    have start : (call.asks.start b.read c.slot).flags = flagsOf 0 0 false := rfl
    rw [B.passed.flags, start, flags_passed c p _ 0 false (by omega), Nat.zero_add, Bool.false_or,
      (priced_iff sane B.taker B.accts B.coveredT).mpr priced]
  -- the two places
  obtain ⟨⟨j, T⟩, placedT⟩ := listedT.place_ok (a := (2 : Fin 4)) at_ (.inr (by
    refine Classical.byContradiction fun none_ => ?_
    have all : positions c p = (List.range 8).map (positionIn (c.acctOrEmpty p).data) := by
      unfold positions
      refine List.filter_eq_self.mpr fun l mem => ?_
      obtain ⟨n, lt, rfl⟩ := List.mem_map.mp mem
      exact decide_eq_true fun free => none_ ⟨n, List.mem_range.mp lt, free⟩
    rw [all, List.length_map, List.length_range] at room
    exact Nat.lt_irrefl _ room))
  obtain ⟨⟨k, M⟩, placedM⟩ := listedL.place_ok (a := (1 : Fin 4)) at_ (.inl (by
    obtain ⟨l, mem, key⟩ := holds
    have number := ((sane.2.1 q B.loser).2.2.2 l mem).2.1
    obtain ⟨mapped, used⟩ := List.mem_filter.mp mem
    obtain ⟨n, lt, rfl⟩ := List.mem_map.mp mapped
    exact ⟨n, List.mem_range.mp lt, of_decide_eq_true used, by rw [id_, number, key]⟩))
  have readP : TradeDone.positionOf (positionIn T j) = TradeDone.read c p e.key := by
    rw [← TradeViews.position_eval (2 : Fin 4)]
    exact placed_read sane B.taker acct 2 placedT
  have readQ : TradeDone.positionOf (positionIn M k) = TradeDone.read c q e.key := by
    rw [← TradeViews.position_eval (1 : Fin 4)]
    exact placed_read sane B.loser acct 1 placedM
  -- the market, and what the first pass carried
  have mis : Rec.Market.readBytes e.acct.data = marketAt c e.key := by
    rw [acct]
    unfold marketAt
    rfl
  have terms : Impl.TradeRecords.termsOf (row.eval e.acct.data).w = TradeDone.termsOf (marketAt c e.key) :=
    (TradeViews.terms_eval e.acct.data).trans (by rw [mis])
  have book : Impl.TradeRecords.bookOf (row.eval e.acct.data).w = TradeDone.bookOf (marketAt c e.key) :=
    (TradeViews.book_eval e.acct.data).trans (by rw [mis])
  have fee : (row.eval e.acct.data).liqFeeBps = (marketAt c e.key).liqFeeBps := by
    rw [← mis]
    rfl
  have last_ : (row.eval e.acct.data).lastSlot = (marketAt c e.key).lastOracleSlot := by
    rw [← mis]
    rfl
  have stale_ : (row.eval e.acct.data).maxStale = (marketAt c e.key).maxStaleness := by
    rw [← mis]
    rfl
  have isActive_ : ((((row.eval e.acct.data).w.word0 >>> 32) &&& 0xFF) == 0) = true := by
    have a := TradeViews.active_is e.acct.data
    rw [mis] at a
    exact a.trans (beq_iff_eq.mpr active)
  have carried := B.passed.same
  have purseP : (⟨b.state.capT, b.state.lockT, b.state.mmT, b.state.imT, ⟨0, 0, 0, 0, false⟩⟩ :
      Impl.TradeFill.Purse) = TradeDone.purseOf c p := by
    obtain ⟨h1, h2, h3, h4, -⟩ := B.read
    rw [carried]
    unfold TradeDone.purseOf
    dsimp only
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  have purseQ : (⟨b.state.capL, b.state.lockL, b.state.mmL, b.state.imL, ⟨0, 0, 0, 0, false⟩⟩ :
      Impl.TradeFill.Purse) = TradeDone.purseOf c q := by
    obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := B.read
    rw [carried]
    unfold TradeDone.purseOf
    dsimp only
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  have slot_ : b.state.slot = c.slot := by
    rw [carried]
    rfl
  have young_ : (((b.state.flags >>> 32) &&& 1) == 0 &&
      Impl.Portfolio.young (Impl.TradeRecords.termsOf (row.eval e.acct.data).w).mark b.state.slot
        (row.eval e.acct.data).lastSlot (row.eval e.acct.data).maxStale) = true := by
    have fresh := (flags_read ⟨x.rest.length, by omega⟩ 0 false).2
    dsimp only [Fin.val_zero] at fresh
    have now : Impl.Portfolio.young (Impl.TradeRecords.termsOf (row.eval e.acct.data).w).mark b.state.slot
        (row.eval e.acct.data).lastSlot (row.eval e.acct.data).maxStale = youngM c (marketAt c e.key) := by
      rw [terms, slot_, last_, stale_]
      rfl
    rw [flags, fresh, now, (young_iff _).mpr young]
    rfl
  have once : (x.rest.map (·.key)).Nodup := by
    refine List.pairwise_map.mpr ((List.pairwise_map.mp B.rising).imp_of_mem fun {f g} mf mg lt same => ?_)
    have : call.idOf f = call.idOf g := by
      rw [id_is (B.accts f mf), id_is (B.accts g mg), same]
    rw [this] at lt
    exact Nat.lt_irrefl _ lt
  have gains_ : b.state.gains.toNat = min (TakeoverText.Hit.gains ⟨c, c, pid, dex, e.key, q, p, call.legOf x i⟩ q)
      (2 ^ 64 - 1) := by
    have zero : (call.asks.start b.read c.slot).gains = 0 := rfl
    rw [B.passed.gains (by rw [zero]; exact Nat.zero_le _), zero, UInt64.toNat_zero, Nat.zero_add]
    refine congrArg (Nat.min · _) ?_
    have passed_ := sum_passed sane B.loser (a := 1) (x := x) B.accts once B.coveredL
      (fun k u => if (marketAt c k).status = STATUS_ACTIVE ∧ Young c (marketAt c k) then u.toNat else 0)
      (fun k => by split <;> rfl)
    unfold TakeoverText.Hit.gains
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun f _ => ?_)) (passed_.trans
      (congrArg List.sum (List.map_congr_left fun l _ => ?_)))
    · unfold gainOf mkt
      refine same_ite ?_ _ _
      rw [Bool.and_eq_true, beq_iff_eq, young_iff]
    · exact same_ite Iff.rfl _ _
  -- the takeover itself
  obtain ⟨⟨m', ⟨x', p'⟩, y', q'⟩, run⟩ := runs b.state.gains gains_
  obtain ⟨between, steps⟩ := (TakeoverSteps.steps_iff (i := ⟨TradeDone.termsOf (marketAt c e.key),
    (marketAt c e.key).liqFeeBps, call.legOf x i, b.state.gains, true,
    TradeDone.bookOf (marketAt c e.key), TradeDone.read c q e.key, TradeDone.read c p e.key, TradeDone.purseOf c q,
    TradeDone.purseOf c p⟩) (o := ⟨m', x', p', y', q'⟩)).mp run
  have fine : TakeoverMoney.Fine ⟨TradeDone.termsOf (marketAt c e.key), (marketAt c e.key).liqFeeBps,
      call.legOf x i, b.state.gains, true, TradeDone.bookOf (marketAt c e.key),
      TradeDone.read c q e.key, TradeDone.read c p e.key, TradeDone.purseOf c q, TradeDone.purseOf c p⟩ :=
    ⟨TakeoverDone.limits_of (sane.limits _ isM),
      TakeoverDone.mark_of (marketAt c e.key) ▸ UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun z =>
        young.1 (UInt64.toNat_inj.mp z)),
      TakeoverDone.numbers sane B.loser isM up.1, TakeoverDone.numbers sane B.taker isM up.2,
      TakeoverDone.holds_of sane B.loser up.1 e.key, TakeoverDone.holds_of sane B.taker up.2 e.key⟩
  have F := TakeoverMoney.facts fine steps
  obtain ⟨s', took_, added, hand, -⟩ := F.hand
  have oneSides : (between.x.long = 0 ∨ between.x.short = 0) ∧ (between.y.long = 0 ∨ between.y.short = 0) := by
    have sides := hand.sides
    split at sides
    · exact ⟨.inr sides.2.2.2.1, .inr sides.2.2.2.2.2⟩
    · exact ⟨.inl sides.2.2.2.1, .inl sides.2.2.2.2.2⟩
  have soundX : Sound x' := sound_of oneSides.1 (hand.placed _ List.mem_cons_self).2 F.loser
  have soundY : Sound y' := sound_of oneSides.2
    (hand.placed _ (List.mem_cons_of_mem _ List.mem_cons_self)).2 F.taker
  -- the one step of the second pass
  let v : Stepped := ⟨⟨m', y', x', q'.free, p'.free⟩,
    { b.state with capT := q'.free, capL := p'.free, flags := b.state.flags + 1 }⟩
  have step : (stepCalc b.state (call.legOf x i) (row.eval e.acct.data)
      (Impl.TradeRecords.position.eval (OfferCall.record (holdings (2 : Fin 4)) T j))
      (Impl.TradeRecords.position.eval (OfferCall.record (holdings (1 : Fin 4)) M k))).eval = .ok v := by
    rw [placed_read sane B.taker acct 2 placedT, placed_read sane B.loser acct 1 placedM]
    simp only [stepCalc, takeCalc, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
    refine ⟨_, ⟨(), isActive_, ⟨m', ⟨x', p'⟩, y', q'⟩, ?_, rfl⟩, rfl⟩
    rw [young_, terms, book, fee, purseP, purseQ]
    exact run
  let d1 : OfferCall.Done St :=
    { taker := OfferCall.put T (136 + j * 96) (positionWords y')
      maker := OfferCall.put M (136 + k * 96) (positionWords x')
      markets := [] ++ [(e.key, OfferCall.put e.acct.data 0 (bookWords m'))]
      used := 1, state := v.next }
  have stepped : call.stepOne x x () ⟨(x.acct 2).data, (x.acct 1).data, [], 0, b.state⟩ (e, i) = .ok d1 := by
    unfold OfferCall.stepOne
    dsimp only
    rw [traded]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [tp, mq]
    exact Join.bind_ok.mpr ⟨(j, T), placedT, Join.bind_ok.mpr ⟨(k, M), placedM, Join.bind_ok.mpr ⟨v, step, rfl⟩⟩⟩
  -- the two records are found again
  obtain ⟨T2, topT⟩ := top_works (m := false) (rows_ok sane B.taker) placedT y' v.next
  obtain ⟨M2, topM⟩ := top_works (m := true) (rows_ok sane B.loser) placedM x' v.next
  let d3 : OfferCall.Done St := { d1 with taker := T2, maker := M2 }
  have topped : call.topBoth topUp x d1 (e, i) = .ok d3 := by
    unfold OfferCall.topBoth
    dsimp only
    rw [traded]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact Join.bind_ok.mpr ⟨(T2, v.next), topT, Join.bind_ok.mpr ⟨(M2, v.next), topM, rfl⟩⟩
  -- the sums over the records
  obtain ⟨lockT, mmT, imT, sumsT⟩ := side_works sane B.taker placedT readP soundY topT F.taker.locked F.taker.allMm
    F.taker.allIm
  obtain ⟨lockL, mmL, imL, sumsL⟩ := side_works sane B.loser placedM readQ soundX topM F.loser.locked F.loser.allMm
    F.loser.allIm
  -- one market was asked for, and the data has 8 bytes for each passed one
  have count_ : v.next.flags = flagsOf x.rest.length 1 false := by
    change b.state.flags + 1 = _
    rw [flags]
    exact flags_add ⟨x.rest.length, by omega⟩ 0 false
  have checked : (atEnd.check v.next b.read () [lockT, mmT, imT] [lockL, mmL, imL]).eval =
      .ok ⟨q'.free, lockT, mmT, imT, p'.free, lockL, mmL, imL⟩ := by
    have low := (flags_read ⟨x.rest.length, by omega⟩ 1 false).1
    have high := flags_len ⟨x.rest.length, by omega⟩ 1 false
    dsimp only at low high
    simp only [atEnd, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
    refine ⟨(), ?_, (), ?_, rfl⟩
    · rw [count_]
      exact beq_iff_eq.mpr low
    · rw [count_, len, size]
      refine beq_iff_eq.mpr (Eq.trans ?_ (congrArg (fun n => 1 + 8 * n) high.symm))
      refine UInt64.toNat_inj.mp ?_
      have e8 : (8 : UInt64).toNat = 8 := rfl
      have e1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' (show 1 + 8 * x.rest.length < 2 ^ 64 by omega),
        UInt64.toNat_ofNat_of_lt' (show x.rest.length < 2 ^ 64 by omega), e8, e1]
      omega
  -- all together
  have pass1 : x.rest.zipIdx.foldlM (call.stepOne x x ()) ⟨(x.acct 2).data, (x.acct 1).data, [], 0, b.state⟩ =
      .ok d1 := by
    rw [fold_filter (p := fun a : TrailEntry × Nat => call.traded x a.2) (step_skip x), asked, List.foldlM_cons,
      stepped]
    rfl
  have pass2 : x.rest.zipIdx.foldlM (call.topBoth topUp x) d1 = .ok d3 := by
    rw [fold_filter (p := fun a : TrailEntry × Nat => call.traded x a.2) (top_skip x), asked, List.foldlM_cons,
      topped]
    rfl
  let sums : Sums := ⟨q'.free, lockT, mmT, imT, p'.free, lockL, mmL, imL⟩
  refine ⟨d3.markets ++ [(x.key call.reads.taker.acc, OfferCall.put d3.taker 0 (atEnd.takerHead sums)),
    (x.key call.reads.maker.acc, OfferCall.put d3.maker 0 (atEnd.makerHead sums))], ?_⟩
  unfold OfferCall.after
  dsimp only
  exact Join.bind_ok.mpr ⟨d1, pass1, Join.bind_ok.mpr ⟨v.next, rfl, Join.bind_ok.mpr ⟨d3, pass2,
    Join.bind_ok.mpr ⟨_, sumsT, Join.bind_ok.mpr ⟨_, sumsL, Join.bind_ok.mpr ⟨sums, checked, rfl⟩⟩⟩⟩⟩⟩

end Percolator.Core.Proofs.TakeoverRan
