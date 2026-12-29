import Percolator.Core.Proofs.TradeTops
import Percolator.Core.Proofs.TradeEffects

/-!
# Everything after the call, for Op 11 and Op 23

`after_ok`: if the second pass, the settlement, the top-up and the checks succeed, the calculation (`TradeBatch.batch`)
succeeds on what both portfolios held before the call, and the tables hold its results.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeAfter

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeRecords (holdings bookWords)
open Percolator.Core.Impl.TradeFill (Position Purse)
open Percolator.Core.Proofs.TradeTable Percolator.Core.Proofs.TradeRows
open Percolator.Core.Proofs.TradeSums (loose locks Added resultOf results Records whole_ok ofBool)
open Percolator.Core.Proofs.TradePurse (topAll total Within)
open Percolator.Core.Proofs.TradeBatch (Offer Result takers lps batch run_ok run_keeps)
open Percolator.Core.Proofs.TradeFolds Percolator.Core.Proofs.TradeTops

/-! ### What different markets hold is part of the sum -/

theorem sum_le {g g' : Nat → Nat} (le : ∀ k, g k ≤ g' k) : ∀ n,
    ((List.range n).map g).sum ≤ ((List.range n).map g').sum
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := sum_le le n
    have := le n
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil]
    omega

theorem held_le {d : ByteArray} (good : TradeRows.Good d) {f : Rec.Leg → UInt64} {g : Position → UInt64}
    (rd : Reads f g) {ids : List UInt64} (nodup : ids.Nodup) :
    (ids.map fun id => (g (held d id)).toNat).sum ≤ sumRec f d := by
  let part (ids : List UInt64) (k : Nat) : Nat :=
    if (positionIn d k).active ≠ 0 ∧ (positionIn d k).marketId ∈ ids then (f (positionIn d k)).toNat else 0
  have exact_ : (ids.map fun id => (g (held d id)).toNat).sum ≤ ((List.range 8).map (part ids)).sum := by
    induction ids with
    | nil => exact Nat.zero_le _
    | cons id ids ih =>
      obtain ⟨new, nodup⟩ := List.nodup_cons.mp nodup
      have ih := ih nodup
      rw [List.map_cons, List.sum_cons]
      by_cases any : ∃ j, j < 8 ∧ (positionIn d j).active ≠ 0 ∧ (positionIn d j).marketId = id
      · obtain ⟨j, lt, used, is⟩ := any
        have same : ∀ k, k ≠ j → (if k < 8 then part (id :: ids) k else 0) = if k < 8 then part ids k else 0 := by
          intro k ne
          by_cases small : k < 8
          · rw [ite_eq_left small, ite_eq_left small]
            simp only [part, List.mem_cons]
            by_cases u : (positionIn d k).active ≠ 0
            · have other : (positionIn d k).marketId ≠ id := fun e =>
                ne (good.once k small j lt u used (e.trans is.symm))
              simp only [other, false_or]
            · simp only [u, false_and]
          · rw [ite_eq_right small, ite_eq_right small]
        have moved := sum_one same 8 lt
        have clip (h : Nat → Nat) : ((List.range 8).map fun k => if k < 8 then h k else 0) = (List.range 8).map h :=
          List.map_congr_left fun k hk => ite_eq_left (List.mem_range.mp hk)
        rw [clip, clip, ite_eq_left lt, ite_eq_left lt] at moved
        have now : part (id :: ids) j = (f (positionIn d j)).toNat :=
          ite_eq_left ⟨used, by rw [is]; exact List.mem_cons_self⟩
        have before : part ids j = 0 := ite_eq_right fun h => new (is ▸ h.2)
        rw [held_some good lt used is, ← rd.of]
        omega
      · rw [held_none fun j lt used is => any ⟨j, lt, used, is⟩, rd.zero]
        have grows := sum_le (g := part ids) (g' := part (id :: ids)) (fun k => by
          simp only [part, List.mem_cons]
          split
          · next h => rw [ite_eq_left ⟨h.1, .inr h.2⟩]; exact Nat.le_refl _
          · exact Nat.zero_le _) 8
        change 0 + _ ≤ _
        omega
  refine Nat.le_trans exact_ (sum_le (fun k => ?_) 8)
  simp only [part]
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-! ### A fill leaves fine positions -/

/-- What the market says of two positions, whichever of the two buys. -/
def SoundFor (f : Offer) : Prop :=
  if f.buys then TradeEffects.Sound f.book f.x f.y else TradeEffects.Sound f.book f.y f.x

theorem placed_fine {t : Impl.TradeStep.Terms} {b : Impl.TradeFill.Book} {lock money unpaid long short : UInt64}
    {x : Position} {freed : UInt64} (p : TradeFill.Placed t b lock money unpaid long short x freed)
    (one : x.long = 0 ∨ x.short = 0) : Fine x := by
  refine ⟨one, fun l s => ?_, UInt64.le_iff_toNat_le.mpr (by have := p.lock; omega)⟩
  have none_ : long + short = 0 := by rw [← p.units.1, ← p.units.2, l, s]; rfl
  have m := p.mm
  have i := p.im
  rw [none_] at m i
  exact ⟨UInt64.toNat_inj.mp m, UInt64.toNat_inj.mp i⟩

theorem run_fine {f : Offer} {r : Result} (ok : f.run.eval = .ok r) (sound : SoundFor f) : Fine r.x ∧ Fine r.y := by
  have done := run_ok ok
  unfold SoundFor at sound
  have ran := ok
  simp only [Offer.run, TradeFill.fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at ran
  obtain ⟨_, ⟨⟨m, a, b⟩, filled, rfl⟩, rfl⟩ := ran
  cases e : f.buys
  all_goals
    simp only [e, ite_true, ite_false, Bool.false_eq_true] at done sound filled ⊢
    have one := TradeEffects.one_side_after filled sound
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, pa, pb, -⟩ := done
  · exact ⟨placed_fine pb one.2, placed_fine pa one.1⟩
  · exact ⟨placed_fine pa one.1, placed_fine pb one.2⟩

/-! ### The sums over the records -/

theorem sum_ok {n : Nat} {a : Fin n} {d : ByteArray} {off : Nat} {f : Rec.Leg → UInt64} {v : UInt64}
    (reads : ∀ j, byteArrayReadU64 d (136 + j * 96 + off) = f (positionIn d j))
    (ok : OfferCall.sumOf (holdings a) d off = .ok v) : v.toNat = sumRec f d := by
  unfold OfferCall.sumOf at ok
  have same : ((List.range (holdings a).count.toNat).map fun j =>
      (byteArrayReadU64 d (OfferCall.recAt (holdings a) j + off)).toNat).sum = sumRec f d :=
    congrArg List.sum (List.map_congr_left fun j _ => congrArg UInt64.toNat (reads j))
  rw [same] at ok
  dsimp only at ok
  split at ok
  · next small =>
    rw [← Except.ok.inj ok]
    exact UInt64.toNat_ofNat_of_lt' small
  · cases ok

theorem sums_ok {n : Nat} {a : Fin n} {d : ByteArray} {vs : List UInt64}
    (ok : [Rec.Leg.lockedMmOff.toNat, Rec.Leg.cachedMmOff.toNat, Rec.Leg.cachedImOff.toNat].mapM
      (OfferCall.sumOf (holdings a) d) = .ok vs) :
    ∃ lock mm im, vs = [lock, mm, im] ∧ lock.toNat = sumRec (·.lockedMm) d ∧ mm.toNat = sumRec (·.cachedMm) d ∧
      im.toNat = sumRec (·.cachedIm) d := by
  simp only [List.mapM_cons, List.mapM_nil] at ok
  obtain ⟨lock, h1, ok⟩ := ok_bind ok
  obtain ⟨_, ok, e1⟩ := ok_bind ok
  obtain ⟨mm, h2, ok⟩ := ok_bind ok
  obtain ⟨_, ok, e2⟩ := ok_bind ok
  obtain ⟨im, h3, ok⟩ := ok_bind ok
  obtain ⟨_, ok, e3⟩ := ok_bind ok
  cases ok
  cases e3
  cases e2
  cases e1
  exact ⟨lock, mm, im, rfl, sum_ok (fun j => by rw [Words.positionIn_eq]; rfl) h1,
    sum_ok (fun j => by rw [Words.positionIn_eq]; rfl) h2, sum_ok (fun j => by rw [Words.positionIn_eq]; rfl) h3⟩

/-! ### Together -/

/-- What stands in the header of a portfolio, as a purse: `free` was read before the call, the sums are exact. -/
structure PurseOf (p : Purse) (free : UInt64) (d : ByteArray) : Prop where
  free : p.free = free
  start : p.sum = ⟨0, 0, 0, 0, false⟩
  locked : p.locked.toNat = sumRec (·.lockedMm) d
  mm : p.allMm.toNat = sumRec (·.cachedMm) d ∧ p.allMm.toNat ≤ 2 ^ 62
  im : p.allIm.toNat = sumRec (·.cachedIm) d ∧ p.allIm.toNat ≤ 2 ^ 62

/-- A purse, after a trade, whose sums are those of the records of `d`. -/
structure SumsOf (p : Purse) (d : ByteArray) : Prop where
  locked : p.locked.toNat = sumRec (·.lockedMm) d
  mm : p.allMm.toNat = sumRec (·.cachedMm) d
  im : p.allIm.toNat = sumRec (·.cachedIm) d

/-- One side, from the records before (`T`), after the fills (`T₁`) and after the top-up (`T₂`). `olds` and `news` are
its positions in the traded markets. -/
theorem side_records {p : Purse} {free t lock mm im : UInt64} {T T₁ T₂ : ByteArray} {l : List TradePurse.Fill}
    (purse : PurseOf p free T)
    (steps : ∀ f g, Reads f g → sumRec f T₁ + (l.map fun x => (g x.old).toNat).sum =
      sumRec f T + (l.map fun x => (g x.new).toNat).sum)
    (tops : ∀ f g, Reads f g → sumRec f T₂ + (l.map fun x => (g x.new).toNat).sum =
      sumRec f T₁ + ((topAll (loose t) (l.map (·.new))).2.map fun y => (g y).toNat).sum)
    (hl : lock.toNat = sumRec (·.lockedMm) T₂) (hm : mm.toNat = sumRec (·.cachedMm) T₂)
    (hi : im.toNat = sumRec (·.cachedIm) T₂) : Records p l t lock mm im := by
  have kept (g : Position → UInt64) (same : ∀ q x, g (Impl.TradeFill.topUp q x).2 = g x) :
      ∀ (xs : List Position) (q : Purse), ((topAll q xs).2.map fun y => (g y).toNat) = xs.map fun y => (g y).toNat := by
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro q
      have := ih (Impl.TradeFill.topUp q x).1
      simp only [topAll, List.map_cons, same, this]
  have l1 := steps _ _ reads_lock
  have l2 := tops _ _ reads_lock
  have m1 := steps _ _ reads_mm
  have m2 := tops _ _ reads_mm
  have i1 := steps _ _ reads_im
  have i2 := tops _ _ reads_im
  rw [kept (·.mm) (fun _ _ => rfl), List.map_map] at m2
  rw [kept (·.im) (fun _ _ => rfl), List.map_map] at i2
  have pl := purse.locked
  have pm := purse.mm.1
  have pi := purse.im.1
  simp only [Function.comp_def] at m2 i2
  constructor
  · simp only [total, locks]
    omega
  · simp only [total]
    omega
  · simp only [total]
    omega

/-- A top-up leaves fine positions. -/
theorem top_fine : ∀ {l : List Position} {p : Purse}, (∀ x ∈ l, Fine x) → ∀ x ∈ (topAll p l).2, Fine x
  | [], _, _, _, no => absurd no List.not_mem_nil
  | x :: l, p, each, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · have f := each x List.mem_cons_self
      refine ⟨f.one, f.flat, ?_⟩
      have short := UInt64.le_iff_toNat_le.mp f.short
      have more := Settle.least_toNat (x.mm - x.lock) p.free
      rw [UInt64.toNat_sub_of_le _ _ f.short] at more
      change x.lock + Impl.Settle.least (x.mm - x.lock) p.free ≤ x.mm
      have := x.mm.toNat_lt
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact top_fine (fun x hx => each x (List.mem_cons_of_mem _ hx)) y hy

section After
variable {n : Nat} {len : UInt64} {la : Nat} {L A o : Type} {h : Trade n len la L A Unit o} {a b : Fin n}
  {Good : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Impl.TradeRecords.Filled → Prop}
  {offer : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Offer}

/-- What each operation knows of its fills: `offer` is the fill as the calculation takes it. -/
structure Runs (Good : L → A → Impl.TradeRecords.Market → Position → Position → Impl.TradeRecords.Filled → Prop)
    (offer : L → A → Impl.TradeRecords.Market → Position → Position → Offer) : Prop where
  sides : ∀ l q w x y, (offer l q w x y).x = x ∧ (offer l q w x y).y = y
  run : ∀ l q w x y v, Good l q w x y v → (offer l q w x y).run.eval = .ok (resultOf v)

/-- Answer record `j`. -/
def answerAt (h : Trade n len la L A Unit o) (y : Query.Inputs (Fin n)) (j : Nat) : A :=
  h.asks.record.eval ((y.acct h.asks.answers).data.extract (h.asks.answerFirst + j * la)
    (h.asks.answerFirst + j * la + la))

/-- The fill in a passed market, `p.2` its number among the traded ones. -/
def offerAt (h : Trade n len la L A Unit o) (offer : L → A → Impl.TradeRecords.Market → Position → Position → Offer)
    (x y : Query.Inputs (Fin n)) (T M : ByteArray) (p : One × Nat) : Offer :=
  offer (h.legOf x p.1.i) (answerAt h y p.2) (Impl.TradeRecords.market.eval p.1.e.acct.data) (held T (idAt p.1.e))
    (held M (idAt p.1.e))

/-- What the premises say of a passed market: its sides hold both positions, and new margins are small. -/
structure MarketFine (offer : L → A → Impl.TradeRecords.Market → Position → Position → Offer) (T M : ByteArray)
    (e : TrailEntry) : Prop where
  sound : ∀ l q, SoundFor (offer l q (Impl.TradeRecords.market.eval e.acct.data) (held T (idAt e)) (held M (idAt e)))
  small : ∀ l q r, (offer l q (Impl.TradeRecords.market.eval e.acct.data) (held T (idAt e))
    (held M (idAt e))).run.eval = .ok r →
    (r.x.mm.toNat ≤ 2 ^ 57 ∧ r.x.im.toNat ≤ 2 ^ 57) ∧ r.y.mm.toNat ≤ 2 ^ 57 ∧ r.y.im.toNat ≤ 2 ^ 57

theorem total_le {l : List TradePurse.Fill} {f : TradePurse.Fill → UInt64} {k : Nat} (each : ∀ x ∈ l, (f x).toNat ≤ k) :
    total l f ≤ l.length * k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have := each x List.mem_cons_self
    have := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
    rw [TradePurse.total_cons, List.length_cons, Nat.succ_mul]
    omega

/-- What came out. `X` and `Y` are the purses and the positions of both sides after the trade. -/
structure Came (h : Trade n len la L A Unit o) (offer : L → A → Impl.TradeRecords.Market → Position → Position → Offer)
    (Good : L → A → Impl.TradeRecords.Market → Position → Position → Impl.TradeRecords.Filled → Prop) (a b : Fin n)
    (x y : Query.Inputs (Fin n)) (s : Impl.TradeRecords.St) (oldT oldM : Bool) (T M : ByteArray) (p q : Purse)
    (out : List (Pubkey × ByteArray)) (done : List One) (X Y : Purse × List Position) (T' M' : ByteArray) : Prop where
  which : (done.map fun z => (z.e, z.i)) = x.rest.zipIdx.filter fun p => h.traded x p.2
  good : ∀ p ∈ done.zipIdx, Good (h.legOf x p.1.i) (answerAt h y p.2)
    (Impl.TradeRecords.market.eval p.1.e.acct.data) (held T (idAt p.1.e)) (held M (idAt p.1.e)) p.1.v
  whole : (batch (!oldT) (!oldM) p q (done.zipIdx.map (offerAt h offer x y T M))).eval =
    .ok (done.zipIdx.map fun p => (offerAt h offer x y T M p, resultOf p.1.v), X, Y)
  lengths : X.2.length = done.length ∧ Y.2.length = done.length
  fine : (∀ w ∈ X.2, Fine w) ∧ ∀ w ∈ Y.2, Fine w
  rowsA : Rows T T' (rowsTop done X.2)
  rowsB : Rows M M' (rowsTop done Y.2)
  sumsA : SumsOf X.1 T'
  sumsB : SumsOf Y.1 M'
  out : out = (done.map fun z => (z.e.key, OfferCall.put z.e.acct.data 0 (bookWords z.v.book))) ++
    [(x.key a, OfferCall.put T' 0 (.put Rec.Portfolio.capitalOff X.1.free <|
        .put Rec.Portfolio.totalLockedMmOff X.1.locked <| .put Rec.Portfolio.totalMmOff X.1.allMm <|
        .put Rec.Portfolio.totalImOff X.1.allIm .nil)),
      (x.key b, OfferCall.put M' 0 (.put Rec.Portfolio.capitalOff Y.1.free <|
        .put Rec.Portfolio.totalLockedMmOff Y.1.locked <| .put Rec.Portfolio.totalMmOff Y.1.allMm <|
        .put Rec.Portfolio.totalImOff Y.1.allIm .nil))]
  /-- Before the top-up every traded market has its record: a closed position keeps its place until then. -/
  mid : (∃ T₁, Rows T T₁ (done.map rowA)) ∧ ∃ M₁, Rows M M₁ (done.map rowB)

theorem map_zipIdx {α β : Type} (f : α → β) (l : List α) (k : Nat) : (l.zipIdx k).map (fun p => f p.1) = l.map f := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => rw [List.zipIdx_cons, List.map_cons, List.map_cons, ih]

/-- The purse holds the traded positions, and the new margins fit. -/
theorem within_ok {p : Purse} {free : UInt64} {T : ByteArray} {l : List TradePurse.Fill} {ids : List UInt64}
    (purse : PurseOf p free T) (good : TradeRows.Good T) (nodup : ids.Nodup) (few : l.length ≤ 8)
    (olds : ∀ f : Position → UInt64, (l.map fun w => (f w.old).toNat) = ids.map fun id => (f (held T id)).toNat)
    (lock : ∀ w ∈ l, w.new.lock.toNat ≤ w.old.lock.toNat)
    (small : ∀ w ∈ l, w.new.mm.toNat ≤ 2 ^ 57 ∧ w.new.im.toNat ≤ 2 ^ 57) : Within p l := by
  have hl := held_le good reads_lock nodup
  have hm := held_le good reads_mm nodup
  have hi := held_le good reads_im nodup
  rw [← olds] at hl hm hi
  have m := total_le (f := (·.new.mm)) fun w hw => (small w hw).1
  have i := total_le (f := (·.new.im)) fun w hw => (small w hw).2
  have pl := purse.locked
  have pm := purse.mm
  have pi := purse.im
  refine ⟨?_, ?_, ?_, lock, ?_, ?_⟩
  · simp only [total]
    omega
  · simp only [total]
    omega
  · simp only [total]
    omega
  · omega
  · omega

/-- **Everything after the call.** `s` is the state after the first pass, with the two flags of a market without a
young price. -/
theorem after_ok (is : IsTrade h a b Good) (atEnd : h.atEnd = Impl.TradeRecords.atEnd)
    (runs : ∀ slot, Runs (Good slot) (offer slot))
    {x y : Query.Inputs (Fin n)} {asked : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St} {g : Unit}
    {out : List (Pubkey × ByteArray)} {p q : Purse} {oldT oldM : Bool} (goodT : TradeRows.Good (x.acct a).data)
    (goodM : TradeRows.Good (x.acct b).data) (nodup : (x.rest.map idAt).Nodup)
    (few : (x.rest.zipIdx.filter fun p => h.traded x p.2).length ≤ 8)
    (markets : ∀ e ∈ x.rest, MarketFine (offer asked.state.slot) (x.acct a).data (x.acct b).data e)
    (purseT : PurseOf p asked.read.capT (x.acct a).data) (purseM : PurseOf q asked.read.capM (x.acct b).data)
    (zero : asked.state.dT = 0 ∧ asked.state.fT = 0 ∧ asked.state.gT = 0 ∧ asked.state.pT = 0 ∧ asked.state.dM = 0 ∧
      asked.state.fM = 0 ∧ asked.state.gM = 0 ∧ asked.state.pM = 0)
    (counts : asked.state.counts.toNat = 2 ^ 32 * ofBool oldT + 2 ^ 33 * ofBool oldM)
    (ok : h.after x y asked g = .ok out) :
    ∃ done X Y T' M', Came h (offer asked.state.slot) (Good asked.state.slot) a b x y asked.state oldT oldM
        (x.acct a).data (x.acct b).data p q out done X Y
      T' M' := by
  unfold OfferCall.after at ok
  simp only [is.taker, is.maker, atEnd] at ok
  obtain ⟨d, steps, ok⟩ := ok_bind ok
  obtain ⟨s', settled_, ok⟩ := ok_bind ok
  obtain ⟨d', tops, ok⟩ := ok_bind ok
  obtain ⟨vs, sumsA, ok⟩ := ok_bind ok
  obtain ⟨ws, sumsB, ok⟩ := ok_bind ok
  obtain ⟨v, checked, ok⟩ := ok_bind ok
  have ids : (x.rest.zipIdx.map fun p => idAt p.1) = x.rest.map idAt := map_zipIdx ..
  obtain ⟨done, which, good, af⟩ := steps_ok is goodT goodM (Rows.nil goodT) (Rows.nil goodM) (by rwa [ids])
    (fun _ _ => ⟨List.not_mem_nil, List.not_mem_nil⟩) steps
  have small : done.length ≤ 8 := by
    have := congrArg List.length which
    rw [List.length_map] at this
    omega
  have member : ∀ z ∈ done, z.e ∈ x.rest := fun z hz => by
    have : (z.e, z.i) ∈ x.rest.zipIdx := (List.mem_filter.mp (which ▸ List.mem_map_of_mem hz)).1
    exact List.fst_mem_of_mem_zipIdx this
  have doneIds : (done.map (idAt ·.e)).Nodup := by
    have sub : (done.map (idAt ·.e)).Sublist (x.rest.map idAt) := by
      have := (List.filter_sublist (l := x.rest.zipIdx) (p := fun p => h.traded x p.2)).map fun p => idAt p.1
      rw [ids, ← which, List.map_map] at this
      exact this
    exact nodup.sublist sub
  have fills : ∀ p ∈ done.zipIdx, (offerAt h (offer asked.state.slot) x y (x.acct a).data (x.acct b).data p).run.eval =
      .ok (resultOf p.1.v) := fun p hp => (runs _).run _ _ _ _ _ _ (good p hp)
  have fine : ∀ z ∈ done, Fine z.v.a ∧ Fine z.v.b := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hp : (done[i], i) ∈ done.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    exact run_fine (fills _ hp) ((markets _ (member _ hz)).sound _ _)
  -- the fills as the calculation has them
  generalize hO : offerAt h (offer asked.state.slot) x y (x.acct a).data (x.acct b).data = O at fills
  have sides : ∀ p, (O p).x = held (x.acct a).data (idAt p.1.e) ∧ (O p).y = held (x.acct b).data (idAt p.1.e) :=
    fun p => hO ▸ (runs _).sides ..
  generalize hv : (done.zipIdx.map fun p => (O p, p.1.v)) = vs'
  have res : results vs' = done.zipIdx.map fun p => (O p, resultOf p.1.v) := by
    rw [← hv, results, List.map_map]
    rfl
  have oldA (f : Position → UInt64) : ((takers (results vs')).map fun w => (f w.old).toNat) =
      (done.map (idAt ·.e)).map fun id => (f (held (x.acct a).data id)).toNat := by
    simp only [res, takers, List.map_map, Function.comp_def, sides]
    exact map_zipIdx (fun z : One => (f (held (x.acct a).data (idAt z.e))).toNat) done 0
  have oldB (f : Position → UInt64) : ((lps (results vs')).map fun w => (f w.old).toNat) =
      (done.map (idAt ·.e)).map fun id => (f (held (x.acct b).data id)).toNat := by
    simp only [res, lps, List.map_map, Function.comp_def, sides]
    exact map_zipIdx (fun z : One => (f (held (x.acct b).data (idAt z.e))).toNat) done 0
  have newA : (takers (results vs')).map (·.new) = done.map (·.v.a) := by
    simp only [res, takers, List.map_map, Function.comp_def, resultOf]
    exact map_zipIdx (fun z : One => z.v.a) done 0
  have newB : (lps (results vs')).map (·.new) = done.map (·.v.b) := by
    simp only [res, lps, List.map_map, Function.comp_def, resultOf]
    exact map_zipIdx (fun z : One => z.v.b) done 0
  have resA : (results vs').map (·.2.x) = done.map (·.v.a) := by
    simp only [res, List.map_map, Function.comp_def, resultOf]
    exact map_zipIdx (fun z : One => z.v.a) done 0
  have resB : (results vs').map (·.2.y) = done.map (·.v.b) := by
    simp only [res, List.map_map, Function.comp_def, resultOf]
    exact map_zipIdx (fun z : One => z.v.b) done 0
  have long : (takers (results vs')).length = done.length ∧ (lps (results vs')).length = done.length := by
    simp only [res, takers, lps, List.length_map, List.length_zipIdx, and_self]
  have only : vs'.map (·.2) = done.map (·.v) := by
    rw [← hv, List.map_map]
    exact map_zipIdx (fun z : One => z.v) done 0
  have margins : ∀ p ∈ done.zipIdx, (p.1.v.a.mm.toNat ≤ 2 ^ 57 ∧ p.1.v.a.im.toNat ≤ 2 ^ 57) ∧
      p.1.v.b.mm.toNat ≤ 2 ^ 57 ∧ p.1.v.b.im.toNat ≤ 2 ^ 57 := fun p hp => by
    have run := fills p hp
    rw [← hO] at run
    exact (markets _ (member _ (List.fst_mem_of_mem_zipIdx hp))).small _ _ _ run
  have inT : Within p (takers (results vs')) := by
    refine within_ok purseT goodT doneIds (by omega) oldA (fun w hw => ?_) fun w hw => ?_
    all_goals
      rw [res, takers, List.map_map] at hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    · exact (run_keeps (fills p hp)).1.lock.1
    · exact (margins p hp).1
  have inM : Within q (lps (results vs')) := by
    refine within_ok purseM goodM doneIds (by omega) oldB (fun w hw => ?_) fun w hw => ?_
    all_goals
      rw [res, lps, List.map_map] at hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    · exact (run_keeps (fills p hp)).2.1.lock.1
    · exact (margins p hp).2
  -- the settlement
  change (Scalar.eval _) = _ at settled_
  simp only [Impl.TradeRecords.atEnd, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at settled_
  obtain ⟨t, setT, u, setM, rfl⟩ := settled_
  -- the top-up
  have rowIds (f : One → Row) (id_ : ∀ z, (f z).id = idAt z.e) :
      ((([] : List Row) ++ done.map f).map (·.id)).Nodup := by
    rw [List.nil_append, List.map_map]
    simpa only [Function.comp_def, id_] using doneIds
  have top := tops_ok is (d := { d with state := { d.state with fT := t, fM := u } })
    (T := (x.acct a).data)
    (M := (x.acct b).data) (rowsA := []) (rowsB := []) which
    af.taker af.maker (rowIds rowA fun _ => rfl) (rowIds rowB fun _ => rfl) fine tops
  dsimp only at top
  -- the sums and the checks
  obtain ⟨lockT, mmT, imT, rfl, la_, ma_, ia_⟩ := sums_ok sumsA
  obtain ⟨lockM, mmM, imM, rfl, lb_, mb_, ib_⟩ := sums_ok sumsB
  rw [top.state] at checked
  simp only [Impl.TradeRecords.atEnd, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at checked
  obtain ⟨_, checkT, _, checkM, rfl⟩ := checked
  have recT := side_records (l := takers (results vs')) (t := t) purseT (fun f g rd => by
      have := af.sumA f g rd
      have e := oldA g
      have e' : ((takers (results vs')).map fun w => (g w.new).toNat) = done.map fun z => (g z.v.a).toNat := by
        have := congrArg (List.map fun y => (g y).toNat) newA
        simpa only [List.map_map, Function.comp_def] using this
      rw [e, e', List.map_map]
      exact this) (fun f g rd => by
      have := top.sumA f g rd
      have e' : ((takers (results vs')).map fun w => (g w.new).toNat) = done.map fun z => (g z.v.a).toNat := by
        have := congrArg (List.map fun y => (g y).toNat) newA
        simpa only [List.map_map, Function.comp_def] using this
      rw [e', newA]
      exact this) la_ ma_ ia_
  have recM := side_records (l := lps (results vs')) (t := u) purseM (fun f g rd => by
      have := af.sumB f g rd
      have e := oldB g
      have e' : ((lps (results vs')).map fun w => (g w.new).toNat) = done.map fun z => (g z.v.b).toNat := by
        have := congrArg (List.map fun y => (g y).toNat) newB
        simpa only [List.map_map, Function.comp_def] using this
      rw [e, e', List.map_map]
      exact this) (fun f g rd => by
      have := top.sumB f g rd
      have e' : ((lps (results vs')).map fun w => (g w.new).toNat) = done.map fun z => (g z.v.b).toNat := by
        have := congrArg (List.map fun y => (g y).toNat) newB
        simpa only [List.map_map, Function.comp_def] using this
      rw [e', newB]
      exact this) lb_ mb_ ib_
  obtain ⟨X, Y, ran, ⟨x1, x2, x3, x4, x5⟩, y1, y2, y3, y4, y5⟩ := whole_ok (p := p) (q := q) (vs := vs')
    (s₀ := asked.state) (s := d.state) (by
      have := congrArg List.length only
      simp only [List.length_map] at this
      omega) (fun v hv' => by
      rw [← hv] at hv'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv'
      exact fills p hp) (only ▸ af.added) zero counts purseT.start purseM.start inT inM (purseT.free ▸ setT)
    (purseM.free ▸ setM) recT recM (by rw [resA]; exact checkT) (by rw [resB]; exact checkM)
  rw [resA] at x1 x5
  rw [resB] at y1 y5
  have offers : vs'.map (·.1) = done.zipIdx.map O := by
    rw [← hv, List.map_map]
    rfl
  rw [res, offers] at ran
  refine ⟨done, X, Y, d'.taker, d'.maker, which, good, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
    ⟨⟨_, af.taker⟩, ⟨_, af.maker⟩⟩⟩
  · rw [hO]
    exact ran
  · rw [x5, topAll_length, List.length_map]
  · rw [y5, topAll_length, List.length_map]
  · rw [x5]
    refine top_fine fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    exact (fine z hz).1
  · rw [y5]
    refine top_fine fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    exact (fine z hz).2
  · rw [x5]
    exact top.taker
  · rw [y5]
    exact top.maker
  · rw [x2, la_]
  · rw [x3, ma_]
  · rw [x4, ia_]
  · rw [y2, lb_]
  · rw [y3, mb_]
  · rw [y4, ib_]
  · rw [x1, x2, x3, x4, y1, y2, y3, y4, ← Except.ok.inj ok, top.markets, af.markets, List.nil_append]
    rfl
end After

end Percolator.Core.Proofs.TradeAfter
