import Percolator.Core.Proofs.TradeLook
import Percolator.Core.Proofs.TradeFolds

/-!
# The first pass of Op 11 and Op 23

`IsLook`: what the first passes of the two operations have in common. `walk_ok`: what an accepted pass over the passed
markets has checked (`Walked`), and what it hands on: the two flags "a market has no young price".
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeFirstPass

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeFill (Position pick)
open Percolator.Core.Impl.TradeRecords (holdings MarketAsk marketAsk upToDate staleOf)
open Percolator.Core.Proofs.TradeTable Percolator.Core.Proofs.TradeRows Percolator.Core.Proofs.TradeViews
open Percolator.Core.Proofs.TradeFolds (Trade idAt ok_bind)
open Percolator.Core.Proofs.TradeSums (ofBool)

/-! ### One market -/

/-- What one `look` has checked and added. `p` is the taker's position, `q` the maker's. `both`: the maker has to be
up to date in the traded markets too (Op 23). -/
structure Looked (both : Bool) (r : Impl.TradeRecords.Read) (qty : UInt64) (s s' : Impl.TradeRecords.St)
    (m : MarketAsk) (p q : Position) : Prop where
  state : s' = { s with
    counts := s.counts ||| ((staleOf m s.slot &&& pick (p.long ||| p.short ||| qty) 1 0) <<< 32) |||
      ((staleOf m s.slot &&& pick (q.long ||| q.short ||| qty) 1 0) <<< 33) }
  other : qty = 0 → (upToDate m p r.capT).eval = .ok () ∧ (upToDate m q r.capM).eval = .ok ()
  maker : both = true → (upToDate m q r.capM).eval = .ok ()

variable {n : Nat} {len : UInt64} {la : Nat} {L A γ o : Type}

/-- What the first passes of Op 11 and Op 23 have in common. -/
structure IsLook (h : Trade n len la L A γ o) (a b : Fin n) (both : Bool) : Prop where
  taker : h.reads.taker = holdings a
  maker : h.reads.maker = holdings b
  position : h.reads.position = Impl.TradeRecords.position
  row : h.reads.row = marketAsk
  start : ∀ r slot, h.asks.start r slot = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, slot⟩
  look : ∀ s r l m p q s', (h.asks.look s r l m p q).eval = .ok s' → Looked both r (h.reads.size l) s s' m p q

variable {h : Trade n len la L A γ o} {a b : Fin n} {both : Bool}

/-- The position that the pass reads is the one that is held, and it names this market. -/
theorem seen (is : h.reads.position = Impl.TradeRecords.position) {c : Fin n} {d : ByteArray}
    (good : TradeRows.Good d) {id : UInt64} {key : Pubkey} {r : Option Nat}
    (found : h.find (holdings c) d id key = .ok r) :
    h.positionAt (holdings c) d r = held d id ∧
      ∀ j < 8, (positionIn d j).active ≠ 0 → (positionIn d j).marketId = id → (positionIn d j).market = key := by
  unfold OfferCall.positionAt
  rw [is]
  cases r with
  | none =>
    have no := find_none found
    exact ⟨position_zeros.trans (held_none no).symm, fun j lt used same => absurd same (no j lt used)⟩
  | some i =>
    obtain ⟨lt, used, isId, isKey⟩ := find_some found
    refine ⟨(position_eval c d i).trans (held_some good lt used isId).symm, fun j ltj usedj same => ?_⟩
    rw [good.once j ltj i lt usedj used (same.trans isId.symm)]
    exact isKey

/-! ### The flags -/

/-- The word of the two flags: bit 32 for the taker, bit 33 for the maker. -/
def flags (x y : Bool) : UInt64 := (if x then (1 : UInt64) <<< 32 else 0) ||| (if y then (1 : UInt64) <<< 33 else 0)

theorem flags_nat (x y : Bool) : (flags x y).toNat = 2 ^ 32 * ofBool x + 2 ^ 33 * ofBool y := by
  revert x y
  decide

theorem flags_step (x y s p q : Bool) : flags x y ||| (((if s then (1 : UInt64) else 0) &&& if p then 1 else 0) <<< 32) |||
    (((if s then (1 : UInt64) else 0) &&& if q then 1 else 0) <<< 33) = flags (x || (s && p)) (y || (s && q)) := by
  revert x y s p q
  decide

theorem or_zero (x y : UInt64) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  simp only [← UInt64.toNat_inj, UInt64.toNat_or]
  exact Nat.or_eq_zero_iff

/-- The trader of the portfolio `d` has units in this market or trades it, and it is active without a young price. -/
def old (d : ByteArray) (slot : UInt64) (traded : Nat → Bool) (p : TrailEntry × Nat) : Bool :=
  staleOf (marketAsk.eval p.1.acct.data) slot != 0 &&
    ((held d (idAt p.1)).long != 0 || (held d (idAt p.1)).short != 0 || traded p.2)

theorem stale_bit (m : MarketAsk) (slot : UInt64) :
    staleOf m slot = if (staleOf m slot != 0) = true then 1 else 0 := by
  unfold staleOf
  split
  · rfl
  · rfl

theorem in_bit (x y qty : UInt64) :
    pick (x ||| y ||| qty) 1 0 = if (x != 0 || y != 0 || qty != 0) = true then 1 else 0 := by
  simp only [Proofs.TradeFill.pick_eq, or_zero]
  by_cases h1 : x = 0
  · by_cases h2 : y = 0
    · by_cases h3 : qty = 0 <;> simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-! ### All markets -/

/-- What has been checked of one passed market, for the portfolio `d` with this free money. -/
structure Seen (d : ByteArray) (capital : UInt64) (must : Bool) (e : TrailEntry) : Prop where
  key : ∀ j < 8, (positionIn d j).active ≠ 0 → (positionIn d j).marketId = idAt e → (positionIn d j).market = e.key
  fresh : must = true → (upToDate (marketAsk.eval e.acct.data) (held d (idAt e)) capital).eval = .ok ()

/-- The state `s'` after the pass over `l`, from `s`. -/
structure Walked (both : Bool) (r : Impl.TradeRecords.Read) (T M : ByteArray) (traded : Nat → Bool)
    (l : List (TrailEntry × Nat)) (s s' : Impl.TradeRecords.St) : Prop where
  state : s' = { s with counts := s'.counts }
  counts : ∀ x y, s.counts = flags x y →
    s'.counts = flags (x || l.any (old T s.slot traded)) (y || l.any (old M s.slot traded))
  first : ∀ p ∈ l, Seen T r.capT (!traded p.2) p.1
  second : ∀ p ∈ l, Seen M r.capM (!traded p.2 || both) p.1

theorem idOf_eq (is : IsLook h a b both) (e : TrailEntry) : h.idOf e = idAt e := by
  unfold OfferCall.idOf
  rw [is.taker]
  rfl

theorem look_one (is : IsLook h a b both) {x : Query.Inputs (Fin n)} (goodT : TradeRows.Good (x.acct a).data)
    (goodM : TradeRows.Good (x.acct b).data) {c c' : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}
    {p : TrailEntry × Nat} (run : h.askOne x c p = .ok c') :
    c'.read = c.read ∧ c'.offers.length = c.offers.length + (if h.traded x p.2 then 1 else 0) ∧
      Walked both c.read (x.acct a).data (x.acct b).data (h.traded x) [p] c.state c'.state := by
  obtain ⟨e, i⟩ := p
  unfold OfferCall.askOne at run
  simp only [is.taker, is.maker, is.row, idOf_eq is] at run
  obtain ⟨r1, f1, run⟩ := ok_bind run
  obtain ⟨r2, f2, run⟩ := ok_bind run
  obtain ⟨s', looked, run⟩ := ok_bind run
  have tAcc : (holdings a).acc = a := rfl
  have mAcc : (holdings b).acc = b := rfl
  rw [tAcc] at f1
  rw [mAcc] at f2
  obtain ⟨p1, k1⟩ := seen is.position goodT f1
  obtain ⟨p2, k2⟩ := seen is.position goodM f2
  rw [tAcc, mAcc, p1, p2] at looked
  have l := is.look _ _ _ _ _ _ _ looked
  have size : (h.reads.size (h.legOf x i) != 0) = h.traded x i := rfl
  have off (t : h.traded x i = false) : h.reads.size (h.legOf x i) = 0 := by
    rw [t] at size
    simpa using size
  have walked : Walked both c.read (x.acct a).data (x.acct b).data (h.traded x) [(e, i)] c.state s' := by
    refine ⟨?_, fun u v eq => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [l.state]
    · rw [l.state]
      dsimp only
      rw [in_bit, in_bit, stale_bit, size, eq, flags_step]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rfl
    · obtain rfl := List.mem_singleton.mp hp
      refine ⟨k1, fun must => ?_⟩
      exact (l.other (off (by simpa using must))).1
    · obtain rfl := List.mem_singleton.mp hp
      refine ⟨k2, fun must => ?_⟩
      rcases Bool.or_eq_true _ _ ▸ must with t | t
      · exact (l.other (off (by simpa using t))).2
      · exact l.maker t
  by_cases t : h.traded x i = true
  · rw [ite_eq_left t] at run
    obtain ⟨w, -, run⟩ := ok_bind run
    obtain rfl := Except.ok.inj run
    refine ⟨rfl, ?_, walked⟩
    simp [t]
  · rw [ite_eq_right t] at run
    obtain rfl := Except.ok.inj run
    refine ⟨rfl, ?_, walked⟩
    simp [t]

theorem Walked.nil {r : Impl.TradeRecords.Read} {T M : ByteArray} {traded : Nat → Bool}
    (s : Impl.TradeRecords.St) : Walked both r T M traded [] s s :=
  ⟨rfl, fun x y eq => by simpa using eq, fun _ no => absurd no List.not_mem_nil,
    fun _ no => absurd no List.not_mem_nil⟩

theorem Walked.append {r : Impl.TradeRecords.Read} {T M : ByteArray} {traded : Nat → Bool}
    {l l' : List (TrailEntry × Nat)} {s s' s'' : Impl.TradeRecords.St} (one : Walked both r T M traded l s s')
    (two : Walked both r T M traded l' s' s'') : Walked both r T M traded (l ++ l') s s'' := by
  have slot : s'.slot = s.slot := by rw [one.state]
  refine ⟨?_, fun x y eq => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [two.state, one.state]
  · rw [two.counts _ _ (one.counts x y eq), slot, List.any_append, List.any_append, Bool.or_assoc, Bool.or_assoc]
  · exact (List.mem_append.mp hp).elim (one.first p) (two.first p)
  · exact (List.mem_append.mp hp).elim (one.second p) (two.second p)

/-- **The first pass over the passed markets.** -/
theorem walk_ok (is : IsLook h a b both) {x : Query.Inputs (Fin n)} (goodT : TradeRows.Good (x.acct a).data)
    (goodM : TradeRows.Good (x.acct b).data) : ∀ {l : List (TrailEntry × Nat)}
    {c c' : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}, l.foldlM (h.askOne x) c = .ok c' →
    c'.read = c.read ∧ c'.offers.length = c.offers.length + (l.filter fun p => h.traded x p.2).length ∧
      Walked both c.read (x.acct a).data (x.acct b).data (h.traded x) l c.state c'.state
  | [], c, c', run => by
    obtain rfl := Except.ok.inj run
    exact ⟨rfl, rfl, Walked.nil _⟩
  | p :: l, c, c', run => by
    rw [List.foldlM_cons] at run
    obtain ⟨c1, one, run⟩ := ok_bind run
    obtain ⟨r1, o1, w1⟩ := look_one is goodT goodM one
    obtain ⟨r2, o2, w2⟩ := walk_ok is goodT goodM run
    rw [r1] at w2
    refine ⟨r2.trans r1, ?_, w1.append w2⟩
    rw [o2, o1, List.filter_cons]
    split
    · rw [List.length_cons]
      omega
    · omega

end Percolator.Core.Proofs.TradeFirstPass
