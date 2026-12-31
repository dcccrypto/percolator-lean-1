import LeanSVM.Verify.OfferCallModel
import LeanSVM.Verify.OfferCallWorks
import LeanSVM.Verify.Hygiene
import Percolator.Core.Proofs.OtherDexes
import Percolator.Core.Proofs.TradeCamePut

/-! # What a trade or a takeover writes

Only from the calculation, without a word about the state before. For Op 11, Op 23 and Op 15. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeKeys

open LeanSVM LeanSVM.Verify LeanSVM.Verify.OfferCall LeanSVM.Verify.Query
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeRecords (holdings bookWords positionWords)
open Percolator.Core.Proofs.OtherDexes
open Percolator.Core.Proofs.TradeCamePut (headWords)
open Percolator.Core.Proofs.TradeFolds (ok_bind)
open Percolator.Core.Proofs.TradeTable (Upd)

variable {n : Nat} {len : UInt64} {la ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}

/-- What the three have in common: the numbers of a market, of a position, and of a portfolio's header are written, and
    nothing else. -/
structure Plain (h : OfferCall n len la 96 (Rec.Market.size.toNat) ll α M P L A γ σ o ρ τ φ π μ κ) (a b : Fin n) : Prop where
  taker : h.reads.taker = holdings a
  maker : h.reads.maker = holdings b
  market : ∀ r, ∃ m, h.perAnswer.marketWords r = bookWords m
  position : ∀ r, (∃ y, h.perAnswer.takerWords r = positionWords y) ∧ ∃ y, h.perAnswer.makerWords r = positionWords y
  top : ∀ u, h.atEnd.topUp = some u → ∀ v, (∃ l, u.words v = .put Rec.Leg.lockedMmOff l .nil) ∨ u.words v = .nil
  head : ∀ v, (∃ p, h.atEnd.takerHead v = headWords p) ∧ ∃ p, h.atEnd.makerHead v = headWords p

variable {h : OfferCall n len la 96 (Rec.Market.size.toNat) ll α M P L A γ σ o ρ τ φ π μ κ} {a b : Fin n}

/-- The table `t` as the program changes it: the header stays. -/
def Low (d d' : ByteArray) : Prop := d'.size = d.size ∧ ∀ i < 136, byteArrayRead d' i = byteArrayRead d i

theorem Low.trans {d d' d'' : ByteArray} (one : Low d d') (two : Low d' d'') : Low d d'' :=
  ⟨two.1.trans one.1, fun i lt => (two.2 i lt).trans (one.2 i lt)⟩

private theorem low_of {d d' : ByteArray} {j : Nat} {l : Rec.Leg} (upd : Upd d d' j l) : Low d d' := ⟨upd.size, upd.head⟩

private theorem Low.refl (d : ByteArray) : Low d d := ⟨rfl, fun _ _ => rfl⟩

/-- A passed market that is traded, and what is written into it. -/
def Market (h : OfferCall n len la 96 (Rec.Market.size.toNat) ll α M P L A γ σ o ρ τ φ π μ κ) (x : Query.Inputs (Fin n))
    (p : Pubkey × ByteArray) : Prop :=
  ∃ q ∈ x.rest.zipIdx, h.traded x q.2 = true ∧ q.1.key = p.1 ∧ SameNames q.1.acct.data p.2

private theorem placed {d t : ByteArray} (size : d.size = 904) {i : Fin n} {id : UInt64} {key : Pubkey} {j : Nat}
    (ok : h.place (holdings i) d id key = .ok (j, t)) : j < 8 ∧ Low d t := by
  rcases TradeTable.placed size ok with ⟨found, rfl⟩ | ⟨-, lt, -, upd⟩
  · exact ⟨(TradeTable.find_some found).1, .refl _⟩
  · exact ⟨lt, low_of upd⟩

private theorem steps (plain : Plain h a b) {x y : Query.Inputs (Fin n)} {g : γ} :
    ∀ {l : List (TrailEntry × Nat)} {d d' : OfferCall.Done σ}, (∀ a ∈ l, a ∈ x.rest.zipIdx) →
      d.taker.size = 904 → d.maker.size = 904 → (∀ p ∈ d.markets, Market h x p) →
      l.foldlM (h.stepOne x y g) d = .ok d' →
      Low d.taker d'.taker ∧ Low d.maker d'.maker ∧ ∀ p ∈ d'.markets, Market h x p
  | [], _, _, _, _, _, had, ran => by
    cases ran
    exact ⟨.refl _, .refl _, had⟩
  | (e, i) :: l, d, d', all, sizeT, sizeM, had, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨m, one, rest⟩ := ok_bind ran
    unfold OfferCall.stepOne at one
    dsimp only at one
    split at one
    · cases one
      exact steps plain (fun b hb => all b (List.mem_cons_of_mem _ hb)) sizeT sizeM had rest
    rename_i asked
    rw [plain.taker, plain.maker] at one
    obtain ⟨⟨j, t⟩, placeT, one⟩ := ok_bind one
    obtain ⟨⟨k, u⟩, placeM, one⟩ := ok_bind one
    obtain ⟨v, -, one⟩ := ok_bind one
    obtain ⟨ltT, lowT⟩ := placed sizeT placeT
    obtain ⟨ltM, lowM⟩ := placed sizeM placeM
    obtain ⟨⟨yT, wordsT⟩, yM, wordsM⟩ := plain.position v
    obtain ⟨book, wordsB⟩ := plain.market v
    have putT := lowT.trans (low_of (TradeTable.put_position (lowT.1.trans sizeT) ltT yT))
    have putM := lowM.trans (low_of (TradeTable.put_position (lowM.1.trans sizeM) ltM yM))
    rw [← wordsT] at putT
    rw [← wordsM] at putM
    cases one
    obtain ⟨restT, restM, markets⟩ := steps plain (fun b hb => all b (List.mem_cons_of_mem _ hb))
      (putT.1.trans sizeT) (putM.1.trans sizeM) (fun p mem => by
        rcases List.mem_append.mp mem with old | new
        · exact had p old
        rw [List.mem_singleton.mp new]
        refine ⟨(e, i), all (e, i) List.mem_cons_self, by simpa using asked, rfl, ?_⟩
        rw [wordsB, TradeCamePut.put_zero]
        exact names_put (TradeCamePut.clear (TradeCamePut.bookOffs book) 8 96 (by decide))) rest
    exact ⟨putT.trans restT, putM.trans restM, markets⟩

private theorem top_one (plain : Plain h a b) {u : TopUp 96 σ π τ} (is : h.atEnd.topUp = some u) {maker : Bool}
    {i : Fin n} {d d' : ByteArray} {s s' : σ} {id : UInt64} {key : Pubkey} (size : d.size = 904)
    (ok : h.topOne u maker (holdings i) d s id key = .ok (d', s')) : Low d d' := by
  unfold OfferCall.topOne at ok
  obtain ⟨found, look, ok⟩ := ok_bind ok
  cases found with
  | none =>
    cases ok
    exact .refl _
  | some j =>
    have lt := (TradeTable.find_some look).1
    obtain ⟨v, -, ok⟩ := ok_bind ok
    have first : Low d (OfferCall.put d (OfferCall.recAt (holdings i) j) (u.words v)) := by
      rcases plain.top u is v with ⟨lock, words⟩ | words
      · rw [words]
        exact low_of (TradeTable.put_lock size lt lock)
      · rw [words]
        exact .refl _
    cases ok
    split
    · exact first.trans (low_of (TradeTable.erased (first.1.trans size) lt))
    · exact first

private theorem tops (plain : Plain h a b) {u : TopUp 96 σ π τ} (is : h.atEnd.topUp = some u)
    {x : Query.Inputs (Fin n)} : ∀ {l : List (TrailEntry × Nat)} {d d' : OfferCall.Done σ},
      d.taker.size = 904 → d.maker.size = 904 → l.foldlM (h.topBoth u x) d = .ok d' →
      Low d.taker d'.taker ∧ Low d.maker d'.maker ∧ d'.markets = d.markets
  | [], _, _, _, _, ran => by
    cases ran
    exact ⟨.refl _, .refl _, rfl⟩
  | (e, i) :: l, d, d', sizeT, sizeM, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨m, one, rest⟩ := ok_bind ran
    unfold OfferCall.topBoth at one
    dsimp only at one
    split at one
    · cases one
      exact tops plain is sizeT sizeM rest
    rw [plain.taker, plain.maker] at one
    obtain ⟨⟨t, s⟩, topT, one⟩ := ok_bind one
    obtain ⟨⟨k, s'⟩, topM, one⟩ := ok_bind one
    have lowT := top_one plain is sizeT topT
    have lowM := top_one plain is sizeM topM
    cases one
    obtain ⟨restT, restM, markets⟩ := tops plain is (lowT.1.trans sizeT) (lowM.1.trans sizeM) rest
    exact ⟨lowT.trans restT, lowM.trans restM, markets⟩

private theorem headed {d t : ByteArray} (low : Low d t) (p : Impl.TradeFill.Purse) :
    SameNames d (OfferCall.put t 0 (headWords p)) := by
  rw [TradeCamePut.put_zero]
  refine names_of ((Words.put_size ..).trans low.1) fun i l lt => ?_
  exact (Words.byte_other (TradeCamePut.clear (TradeCamePut.headOffs p) i 1 (by simp; omega)) t).trans
    (low.2 i (by omega))

/-- Everything that is written is one of the two portfolios or a traded market, and it still names its DEX. -/
theorem written (plain : Plain h a b) {x y : Query.Inputs (Fin n)} {c : OfferCall.Asked α σ} {g : γ}
    {out : List (Pubkey × ByteArray)} (sizeT : (x.acct a).data.size = 904) (sizeM : (x.acct b).data.size = 904)
    (ran : h.after x y c g = .ok out) : ∀ p ∈ out,
      p.1 = x.key a ∧ SameNames (x.acct a).data p.2 ∨ p.1 = x.key b ∧ SameNames (x.acct b).data p.2 ∨ Market h x p := by
  have tail : ∀ d : OfferCall.Done σ, Low (x.acct a).data d.taker → Low (x.acct b).data d.maker →
      (∀ p ∈ d.markets, Market h x p) → (do
      let takerSums ← h.atEnd.takerSums.mapM (OfferCall.sumOf (holdings a) d.taker)
      let makerSums ← h.atEnd.makerSums.mapM (OfferCall.sumOf (holdings b) d.maker)
      let v ← (h.atEnd.check d.state c.read g takerSums makerSums).eval
      return d.markets ++ [(x.key a, OfferCall.put d.taker 0 (h.atEnd.takerHead v)),
        (x.key b, OfferCall.put d.maker 0 (h.atEnd.makerHead v))]) = Except.ok out →
      ∀ p ∈ out, p.1 = x.key a ∧ SameNames (x.acct a).data p.2 ∨ p.1 = x.key b ∧ SameNames (x.acct b).data p.2 ∨
        Market h x p := by
    intro d lowT lowM first ran p mem
    obtain ⟨_, -, ran⟩ := ok_bind ran
    obtain ⟨_, -, ran⟩ := ok_bind ran
    obtain ⟨v, -, ran⟩ := ok_bind ran
    obtain ⟨⟨pT, headT⟩, pM, headM⟩ := plain.head v
    cases ran
    rcases List.mem_append.mp mem with m | two
    · exact .inr (.inr (first p m))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at two
    rcases two with rfl | rfl
    · exact .inl ⟨rfl, headT ▸ headed lowT pT⟩
    · exact .inr (.inl ⟨rfl, headM ▸ headed lowM pM⟩)
  unfold OfferCall.after at ran
  dsimp only at ran
  rw [plain.taker, plain.maker] at ran
  obtain ⟨d1, stepped, ran⟩ := ok_bind ran
  obtain ⟨s, -, ran⟩ := ok_bind ran
  obtain ⟨lowT, lowM, first⟩ := steps plain (fun a mem => mem) sizeT sizeM (by
    intro _ no
    cases no) stepped
  split at ran
  · exact tail { d1 with state := s } lowT lowM first ran
  · rename_i u is
    obtain ⟨d3, topped, ran⟩ := ok_bind ran
    obtain ⟨topT, topM, markets⟩ := tops plain is (d := { d1 with state := s }) (lowT.1.trans sizeT)
      (lowM.1.trans sizeM) topped
    exact tail d3 (lowT.trans topT) (lowM.trans topM) (markets ▸ first) ran

/-- **Such a call leaves the records of every other DEX alone.** `c₂` is the chain after the call to the matcher, `quiet`
    the accounts that no DEX has a record in. -/
theorem others {c c₂ c' after : Chain} {pid home : Pubkey} {out : List (Pubkey × ByteArray)} {quiet : List Pubkey}
    (replied : OfferCall.Replied c c₂ c' pid out)
    (records : ∀ p ∈ out, (MarketOf c pid home p.1 ∨ PortfolioOf c pid home p.1) ∧
      SameNames (c.acctOrEmpty p.1).data p.2)
    (same : ∀ k, k ∉ quiet → c₂.acctOrEmpty k = c.acctOrEmpty k)
    (apart : ∀ k ∈ quiet, ∀ x, ¬ RecordOf c pid x k ∧ ¬ RecordOf after pid x k)
    (ends : ∀ k, after.acctOrEmpty k = c'.acctOrEmpty k ∨ (after.acctOrEmpty k).data.size = 0)
    (stays : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k → after.acctOrEmpty k = c.acctOrEmpty k) :
    OthersStay c after pid home := by
  refine others_of fun k => ?_
  by_cases one : k ∈ quiet
  · exact .inr (.inr (apart k one))
  by_cases listed : k ∈ out.map Prod.fst
  rotate_left
  · exact .inl (stays k ((replied.others k listed (same k one ▸ Nat.le_add_right _ _)).trans (same k one)))
  obtain ⟨p, mem, rfl⟩ := List.mem_map.mp listed
  obtain ⟨was, names⟩ := records p mem
  refine .inr (.inl ⟨was, ?_⟩)
  rcases ends p.1 with now | gone
  · right
    rw [now]
    have long : (c₂.acctOrEmpty p.1).data.size ≠ 0 := by
      rw [same p.1 one]
      exact RecordOf.long (was.imp id .inl)
    cases get : c₂.accts p.1 with
    | none =>
      simp only [Chain.acctOrEmpty, get] at long
      exact absurd rfl long
    | some a =>
      have new := replied.written p mem a get
      have data : (c'.acctOrEmpty p.1).data = p.2 := by simp only [Chain.acctOrEmpty, new]
      exact data ▸ names
  · exact .inl gone

/-- An account that was not written, and that holds a record, is as before when the transaction ends. -/
theorem stays {c c' : Chain} {k : Pubkey} (same : c'.acctOrEmpty k = c.acctOrEmpty k) :
    (removeEmptied c c').acctOrEmpty k = c.acctOrEmpty k := by
  rw [← same]
  unfold removeEmptied Chain.acctOrEmpty
  dsimp only
  cases get : c'.accts k with
  | none => rfl
  | some a =>
    dsimp only
    rw [ite_eq_right]
    intro gone
    have is_ : c'.acctOrEmpty k = a := by
      unfold Chain.acctOrEmpty
      rw [get]
    refine gone.2 ?_
    rw [← is_, same]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Core.Proofs.TradeKeys

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeKeys."
