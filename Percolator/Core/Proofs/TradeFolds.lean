import Percolator.Core.Proofs.TradeViews
import Percolator.Core.Proofs.TradeSums

/-!
# The second pass of Op 11 and Op 23

`IsTrade`: what the two operations have in common. `steps_ok`: the pass over the traded markets fills each of them once,
from the positions that both portfolios held before the call, adds the tallies, and writes the results.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeFolds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.OfferCall (OfferCall)
open LeanSVM.Verify.OfferCall.OfferCall (record)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl (TradeRecords.St TradeRecords.Filled TradeRecords.Stepped TradeRecords.Read TradeRecords.Top
  TradeRecords.Sums TradeRecords.Held TradeRecords.MarketAsk TradeRecords.Market)
open Percolator.Core.Impl.TradeRecords (holdings bookWords positionWords)
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Proofs.TradeTable Percolator.Core.Proofs.TradeRows Percolator.Core.Proofs.TradeViews
open Percolator.Core.Proofs.TradeSums (Added)

abbrev Trade (n : Nat) (len : UInt64) (la : Nat) (L A γ o : Type) := OfferCall n len la 96 (Rec.Market.size.toNat) 18 TradeRecords.Read
  TradeRecords.MarketAsk Position L A γ TradeRecords.St o TradeRecords.Stepped (TradeRecords.Top TradeRecords.St) TradeRecords.Sums
  TradeRecords.Held TradeRecords.Market Position

variable {n : Nat} {len : UInt64} {la : Nat} {L A γ o : Type}

/-- What Op 11 and Op 23 have in common. `Good` is what each of them knows of a fill: the leg, the answer, the market
and both positions, and the result. -/
structure IsTrade (h : Trade n len la L A γ o) (a b : Fin n)
    (Good : UInt64 → L → A → TradeRecords.Market → Position → Position → TradeRecords.Filled → Prop) : Prop where
  taker : h.reads.taker = holdings a
  maker : h.reads.maker = holdings b
  position : h.perAnswer.position = Impl.TradeRecords.position
  row : h.perAnswer.row = Impl.TradeRecords.market
  step : ∀ s g l q w x y r, (h.perAnswer.step s g l q w x y).eval = .ok r → Good s.slot l q w x y r.filled ∧
    Added s (h.perAnswer.next r) [r.filled]
  marketWords : ∀ r, h.perAnswer.marketWords r = bookWords r.filled.book
  takerWords : ∀ r, h.perAnswer.takerWords r = positionWords r.filled.a
  makerWords : ∀ r, h.perAnswer.makerWords r = positionWords r.filled.b

/-- One traded market: the passed account, its place among the passed ones, and what the fill gave. -/
structure One where
  (e : TrailEntry) (i : Nat) (v : TradeRecords.Filled)

/-- The number of a passed market. -/
def idAt (e : TrailEntry) : UInt64 := byteArrayReadU64 e.acct.data 8

def rowA (z : One) : Row := ⟨z.e.key, idAt z.e, some z.v.a⟩
def rowB (z : One) : Row := ⟨z.e.key, idAt z.e, some z.v.b⟩

/-- What has been done after the traded markets `done`. `T` and `M` are the two portfolios before the call. -/
structure After (T M : ByteArray) (d₀ d : OfferCall.Done TradeRecords.St) (rowsA rowsB : List Row) (done : List One) :
    Prop where
  taker : Rows T d.taker (rowsA ++ done.map rowA)
  maker : Rows M d.maker (rowsB ++ done.map rowB)
  used : d.used = d₀.used + done.length
  markets : d.markets = d₀.markets ++
    done.map fun z => (z.e.key, OfferCall.put z.e.acct.data 0 (bookWords z.v.book))
  added : Added d₀.state d.state (done.map (·.v))
  sumA : ∀ f g, Reads f g → sumRec f d.taker + (done.map fun z => (g (held T (idAt z.e))).toNat).sum =
    sumRec f d₀.taker + (done.map fun z => (g z.v.a).toNat).sum
  sumB : ∀ f g, Reads f g → sumRec f d.maker + (done.map fun z => (g (held M (idAt z.e))).toNat).sum =
    sumRec f d₀.maker + (done.map fun z => (g z.v.b).toNat).sum

variable {h : Trade n len la L A γ o} {a b : Fin n}
  {Good : UInt64 → L → A → TradeRecords.Market → Position → Position → TradeRecords.Filled → Prop}

theorem ok_bind {α β : Type} {x : Except UInt64 α} {f : α → Except UInt64 β} {r : β} (ok : (x >>= f) = .ok r) :
    ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | error e => cases ok
  | ok v => exact ⟨v, rfl, ok⟩

theorem idOf_eq (is : IsTrade h a b Good) (e : TrailEntry) : h.idOf e = idAt e := by
  unfold OfferCall.idOf
  rw [is.taker]
  rfl

/-- One traded market. -/
theorem step_one (is : IsTrade h a b Good) {T M : ByteArray} (goodT : TradeRows.Good T) (goodM : TradeRows.Good M)
    {x y : Query.Inputs (Fin n)} {g : γ} {d d' : OfferCall.Done TradeRecords.St} {rowsA rowsB : List Row}
    (ra : Rows T d.taker rowsA) (rb : Rows M d.maker rowsB) {e : TrailEntry} {i : Nat} (traded : h.traded x i = true)
    (newA : idAt e ∉ rowsA.map (·.id)) (newB : idAt e ∉ rowsB.map (·.id))
    (run : h.stepOne x y g d (e, i) = .ok d') :
    ∃ v, Good d.state.slot (h.legOf x i) (h.asks.record.eval ((y.acct h.asks.answers).data.extract
        (h.asks.answerFirst + d.used * la) (h.asks.answerFirst + d.used * la + la)))
        (Impl.TradeRecords.market.eval e.acct.data) (held T (idAt e)) (held M (idAt e)) v ∧
      After T M d d' rowsA rowsB [⟨e, i, v⟩] := by
  unfold OfferCall.stepOne at run
  simp only [traded, Bool.not_true, Bool.false_eq_true, ite_false, is.taker, is.maker, idOf_eq is, is.position, is.row,
    is.marketWords, is.takerWords, is.makerWords, recAt_eq] at run
  obtain ⟨⟨j, t⟩, placeA, run⟩ := ok_bind run
  obtain ⟨⟨k, m⟩, placeB, run⟩ := ok_bind run
  obtain ⟨r, stepped, run⟩ := ok_bind run
  obtain ⟨seenA, -, -, doneA⟩ := ra.fill goodT newA placeA
  obtain ⟨seenB, -, -, doneB⟩ := rb.fill goodM newB placeB
  dsimp only at stepped
  rw [position_eval, position_eval, seenA, seenB] at stepped
  obtain ⟨well, added⟩ := is.step _ _ _ _ _ _ _ _ stepped
  have eq := Except.ok.inj run
  have now := (doneA r.filled.a)
  have now' := (doneB r.filled.b)
  dsimp only at now now'
  generalize OfferCall.put t (136 + j * 96) (positionWords r.filled.a) = T' at eq now
  generalize OfferCall.put m (136 + k * 96) (positionWords r.filled.b) = M' at eq now'
  subst eq
  refine ⟨r.filled, well, now.1, now'.1, rfl, rfl, added, fun f g' rd => ?_, fun f g' rd => ?_⟩
  · simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using
      now.2 f g' rd
  · simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using
      now'.2 f g' rd

theorem Added.join {s s' s'' : TradeRecords.St} {v : TradeRecords.Filled} {vs : List TradeRecords.Filled}
    (one : Added s s' [v]) (rest : Added s' s'' vs) : Added s s'' (v :: vs) := one.trans rest

/-- **The pass over the traded markets.** -/
theorem steps_ok (is : IsTrade h a b Good) {T M : ByteArray} (goodT : TradeRows.Good T) (goodM : TradeRows.Good M)
    {x y : Query.Inputs (Fin n)} {g : γ} : ∀ {l : List (TrailEntry × Nat)} {d d' : OfferCall.Done TradeRecords.St}
    {rowsA rowsB : List Row}, Rows T d.taker rowsA → Rows M d.maker rowsB →
    (l.map fun p => idAt p.1).Nodup → (∀ p ∈ l, idAt p.1 ∉ rowsA.map (·.id) ∧ idAt p.1 ∉ rowsB.map (·.id)) →
    l.foldlM (h.stepOne x y g) d = .ok d' →
    ∃ done : List One, (done.map fun z => (z.e, z.i)) = l.filter (fun p => h.traded x p.2) ∧
      (∀ p ∈ done.zipIdx d.used, Good d.state.slot (h.legOf x p.1.i)
          (h.asks.record.eval ((y.acct h.asks.answers).data.extract
        (h.asks.answerFirst + p.2 * la) (h.asks.answerFirst + p.2 * la + la)))
        (Impl.TradeRecords.market.eval p.1.e.acct.data) (held T (idAt p.1.e)) (held M (idAt p.1.e)) p.1.v) ∧
      After T M d d' rowsA rowsB done := by
  intro l
  induction l with
  | nil =>
    intro d d' rowsA rowsB ra rb _ _ run
    have eq := Except.ok.inj run
    subst eq
    refine ⟨[], rfl, fun p h => absurd h List.not_mem_nil, ?_, ?_, rfl, ?_, Added.refl _,
      fun _ _ _ => by simp only [List.map_nil], fun _ _ _ => by simp only [List.map_nil]⟩
    · rwa [List.map_nil, List.append_nil]
    · rwa [List.map_nil, List.append_nil]
    · rw [List.map_nil, List.append_nil]
  | cons p l ih =>
    obtain ⟨e, i⟩ := p
    intro d d' rowsA rowsB ra rb nodup new run
    rw [List.map_cons, List.nodup_cons] at nodup
    obtain ⟨d1, one, rest⟩ := ok_bind run
    have later := fun p hp => new p (List.mem_cons_of_mem (e, i) hp)
    by_cases tr : h.traded x i = true
    · have now := new (e, i) List.mem_cons_self
      obtain ⟨v, well, af⟩ := step_one is goodT goodM ra rb tr now.1 now.2 one
      have apart : ∀ p ∈ l, idAt p.1 ≠ idAt e := fun p hp same =>
        nodup.1 (List.mem_map.mpr ⟨p, hp, same⟩)
      obtain ⟨done, are, each, all⟩ := ih af.taker af.maker nodup.2 (fun p hp => by
        have := later p hp
        have := apart p hp
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, rowA, rowB]
        exact ⟨not_or.mpr ⟨(later p hp).1, this⟩, not_or.mpr ⟨(later p hp).2, this⟩⟩) rest
      refine ⟨⟨e, i, v⟩ :: done, ?_, ?_, ?_⟩
      · rw [List.map_cons, are, List.filter_cons_of_pos (by exact tr)]
      · intro p hp
        rw [List.zipIdx_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact well
        · have used := af.used
          have slot := af.added.slot
          exact slot ▸ each p (by rwa [used])
      · obtain ⟨t1, m1, u1, k1, s1, sa1, sb1⟩ := af
        obtain ⟨t2, m2, u2, k2, s2, sa2, sb2⟩ := all
        refine ⟨?_, ?_, ?_, ?_, s1.trans s2, fun f g' rd => ?_, fun f g' rd => ?_⟩
        · simpa only [List.map_cons, List.map_nil, List.append_assoc, List.singleton_append] using t2
        · simpa only [List.map_cons, List.map_nil, List.append_assoc, List.singleton_append] using m2
        · simp only [u2, u1, List.length_cons, List.length_nil]
          omega
        · rw [k2, k1]
          simp only [List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
        · have h1 := sa1 f g' rd
          have h2 := sa2 f g' rd
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1 h2 ⊢
          omega
        · have h1 := sb1 f g' rd
          have h2 := sb2 f g' rd
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1 h2 ⊢
          omega
    · have same : d1 = d := by
        unfold OfferCall.stepOne at one
        simp only [tr, Bool.not_false, ite_true] at one
        cases one
        rfl
      subst same
      obtain ⟨done, are, each, all⟩ := ih ra rb nodup.2 later rest
      exact ⟨done, by rw [are, List.filter_cons_of_neg (by exact tr)], each, all⟩

end Percolator.Core.Proofs.TradeFolds
