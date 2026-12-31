import Percolator.Core.Proofs.PortfolioWritten
import Percolator.Core.Proofs.PortfolioAttempt

/-!
# A successful refresh or mode 0 books what the pure steps compute

`PortfolioAttempt` says which accounts a successful call has. Here the numbers come in: the call reads one `Position`
for each passed market, and what it writes is the result of `refreshAll`, or for mode 0 of the walk that closes, for
the list of them.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioBooked
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Proofs.PortfolioAttempt
open Percolator.Core.Proofs.PortfolioWritten
open Percolator.Core.Impl.PortfolioWalk (walk Seen Place Written place seen placeWords add pay payOrClose refresh
  closeBroken)

variable {len : UInt64} {chk : Query (Fin 2) len.toNat Unit} {dec : State → Scalar State}
  {comp : State → Seen → Place → Scalar Written} {words : Written → LeanSVM.Writes}
  {cap : State → UInt64} {mk : State → LeanSVM.Writes → LeanSVM.Writes} {entry : Ptr → SolanaM Unit} {op : UInt8}

/-- No call writes into the used byte, the number or the address of a position's market. -/
theorem recordsKept : (walk len chk dec comp words cap mk).RecordsKept := by
  intro v f member
  have here : ∃ o ∈ [Rec.Leg.entryKOff, Rec.Leg.posPnlOff, Rec.Leg.cachedMmOff, Rec.Leg.cachedImOff,
    Rec.Leg.lockedMmOff], f.1 = o := by
    change f ∈ [(Rec.Leg.entryKOff, v.entryK), (Rec.Leg.posPnlOff, v.unpaid), (Rec.Leg.cachedMmOff, v.mm),
      (Rec.Leg.cachedImOff, v.im),
      (Rec.Leg.lockedMmOff, v.lock)] at member
    exact ⟨f.1, List.mem_map.mpr ⟨f, member, rfl⟩, rfl⟩
  obtain ⟨o, listed, eq⟩ := here
  rw [eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact (by decide : (56 + 8 ≤ 0 ∨ 0 + 1 ≤ 56) ∧ (56 + 8 ≤ 8 ∨ 8 + 8 ≤ 56) ∧ (56 + 8 ≤ 16 ∨ 16 + 32 ≤ 56))
  · exact (by decide : (64 + 8 ≤ 0 ∨ 0 + 1 ≤ 64) ∧ (64 + 8 ≤ 8 ∨ 8 + 8 ≤ 64) ∧ (64 + 8 ≤ 16 ∨ 16 + 32 ≤ 64))
  · exact (by decide : (72 + 8 ≤ 0 ∨ 0 + 1 ≤ 72) ∧ (72 + 8 ≤ 8 ∨ 8 + 8 ≤ 72) ∧ (72 + 8 ≤ 16 ∨ 16 + 32 ≤ 72))
  · exact (by decide : (80 + 8 ≤ 0 ∨ 0 + 1 ≤ 80) ∧ (80 + 8 ≤ 8 ∨ 8 + 8 ≤ 80) ∧ (80 + 8 ≤ 16 ∨ 16 + 32 ≤ 80))
  · exact (by decide : (88 + 8 ≤ 0 ∨ 0 + 1 ≤ 88) ∧ (88 + 8 ≤ 8 ∨ 8 + 8 ≤ 88) ∧ (88 + 8 ≤ 16 ∨ 16 + 32 ≤ 88))

/-! ### One position for each passed market -/

/-- The position in the record `j` of the portfolio data `t`. -/
def placeAt (t : ByteArray) (j : Nat) : Place :=
  place.eval (t.extract (Rec.Portfolio.size.toNat + j * Rec.Leg.size.toNat)
    (Rec.Portfolio.size.toNat + j * Rec.Leg.size.toNat + Rec.Leg.size.toNat))

/-- The record that holds the address `k`. -/
def recordOf (t : ByteArray) (k : Pubkey) : Nat :=
  ((List.range MAX_LEGS.toNat).find? fun j =>
    (Audit.positionIn t j).active != 0 && (Audit.positionIn t j).market == k).getD 0

/-- What the call reads for one market. -/
def seenAt (t : ByteArray) (k : Pubkey) (a : ChainAcct) : Seen := (seen (placeAt t (recordOf t k))).eval a.data

/-- The position that the market `k` belongs to, as the call reads it in this slot. -/
def positionAt (t : ByteArray) (slot : UInt64) (k : Pubkey) (a : ChainAcct) : Position :=
  whole (seenAt t k a) slot

theorem same_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, _, h, _, _, _ => nomatch h
  | x :: l, once, a, ha, b, hb, eq => by
    rw [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp ha with rfl | ia <;> rcases List.mem_cons.mp hb with rfl | ib
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, ib, eq.symm⟩) once.1
    · exact absurd (List.mem_map.mpr ⟨a, ia, eq⟩) once.1
    · exact same_of_map once.2 a ia b ib eq

/-- If no market is held twice, the record is the only one that holds the address. -/
theorem recordOf_eq {t : ByteArray}
    (once : ((((List.range MAX_LEGS.toNat).filter fun j => (Audit.positionIn t j).active != 0).map
      fun j => (Audit.positionIn t j).market)).Nodup) {j : Nat} (inside : j < MAX_LEGS.toNat)
    (used : ((Audit.positionIn t j).active != 0) = true) {k : Pubkey} (key : (Audit.positionIn t j).market = k) :
    recordOf t k = j := by
  unfold recordOf
  cases found : (List.range MAX_LEGS.toNat).find? fun j =>
      (Audit.positionIn t j).active != 0 && (Audit.positionIn t j).market == k with
  | none =>
    have := List.find?_eq_none.mp found j (List.mem_range.mpr inside)
    simp [used, key] at this
  | some i =>
    have holds := List.find?_some found
    rw [Bool.and_eq_true] at holds
    exact same_of_map once i (List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found, holds.1⟩) j
      (List.mem_filter.mpr ⟨List.mem_range.mpr inside, used⟩) ((beq_iff_eq.mp holds.2).trans key.symm)

/-! ### The first pass is `settleAll`, the second is `Portfolio.walk` -/

theorem looks {t : ByteArray} : ∀ {es : List TrailEntry} {s s' : State},
    (∀ e ∈ es, ∀ j, (walk len chk dec comp words cap mk).place t e = .ok j → recordOf t e.key = j) →
    es.foldlM ((walk len chk dec comp words cap mk).lookOne t) s = .ok s' →
    s'.c = s.c ∧ s'.d = s.d ∧ ∃ r, (settleAll ⟨s.a, s.b⟩ (es.map fun e => positionAt t s.d e.key e.acct)).eval =
      .ok (⟨s'.a, s'.b⟩, r)
  | [], _, _, _, h => by
    cases h
    exact ⟨rfl, rfl, [], rfl⟩
  | e :: es, s, s', named, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨next, first, rest⟩ := ok_bind h
    unfold Walk.lookOne at first
    obtain ⟨j, placed, first⟩ := ok_bind first
    obtain rfl := named e (List.mem_cons_self ..) j placed
    obtain ⟨c1, d1, q, one⟩ := add_ok (m := seenAt t e.key e.acct) (l := placeAt t (recordOf t e.key)) first
    obtain ⟨c2, d2, r, all⟩ := looks (fun a m => named a (List.mem_cons_of_mem _ m)) rest
    refine ⟨c2.trans c1, d2.trans d1, q :: r, ?_⟩
    rw [d1] at all
    simp only [List.map_cons, settleAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, one, _, all, rfl⟩

/-- What a turn notes about whether it closed its position. -/
abbrev Tally := State → Bool → Written → Prop

/-- The refresh closes nothing. -/
def noTally : Tally := fun _ _ _ => True

/-- Op 12 counts what it closed. -/
def closeTally : Tally := fun s shut v => v.spare = if shut then s.c + 1 else s.c

/-- One turn of the second pass settles one position and then does `last` with it. `cap` is the money that the turn
    may put into the lock, and it is what is left of it for the next turn. -/
def Turn (comp : State → Seen → Place → Scalar Written) (cap : State → UInt64) (last : Last) (tally : Tally) : Prop :=
  ∀ {s : State} {m : Seen} {l : Place} {v : Written}, (comp s m l).eval = .ok v →
    ∃ free spare q q' shut, (settleAndPayOne s.a (cap s) (whole m s.d)).eval = .ok (free, spare, q) ∧
      (last s m l q).eval = .ok (q', shut) ∧ PortfolioWritten.Writes s m l free shut q' v ∧
      cap ⟨v.free, v.debt, v.spare, v.slot⟩ = spare ∧ tally s shut v

theorem pay_turn : Turn pay (·.c) lastPay noTally := fun h => by
  obtain ⟨free, spare, q, one, written, next⟩ := pay_ok h
  exact ⟨free, spare, q, q, false, one, rfl, written, next, trivial⟩

theorem payOrClose_turn : Turn payOrClose (fun _ => 0) lastClose closeTally := fun h => by
  obtain ⟨free, spare, q, q', shut, one, done, written, zero, count⟩ := payOrClose_ok h
  exact ⟨free, spare, q, q', shut, one, done, written, zero.symm, count⟩

/-- What is written for the market `k` and its position: the numbers of the position `q'`, which `last` made of
    `q`. -/
structure Booked (comp : State → Seen → Place → Scalar Written) (last : Last) (tally : Tally) (t : ByteArray) (k :
    Pubkey)
    (a : ChainAcct) (s : State) (q q' : Position) (v : Written) : Prop where
  computed : (comp s (seenAt t k a) (placeAt t (recordOf t k))).eval = .ok v
  written : ∃ shut free, (last s (seenAt t k a) (placeAt t (recordOf t k)) q).eval = .ok (q', shut) ∧
    PortfolioWritten.Writes s (seenAt t k a) (placeAt t (recordOf t k)) free shut q' v
  counted : ∀ q2 shut, (last s (seenAt t k a) (placeAt t (recordOf t k)) q).eval = .ok (q2, shut) → tally s shut v

theorem turns {last : Last} {tally : Tally} (one : Turn comp cap last tally) {t : ByteArray} :
    ∀ (es : List (Pubkey × ChainAcct)) (state : Nat → State),
    (∀ (p : Nat) (lt : p < es.length), ∃ v,
      (comp (state p) (seenAt t es[p].1 es[p].2) (placeAt t (recordOf t es[p].1))).eval = .ok v ∧
      state (p + 1) = ⟨v.free, v.debt, v.spare, v.slot⟩) →
    ∃ u r : List Position, (Portfolio.walk Scalar.pure (state 0).a (cap (state 0))
        (es.map fun e => positionAt t (state 0).d e.1 e.2)).eval =
        .ok ((state es.length).a, cap (state es.length), u) ∧ u.length = es.length ∧ r.length = es.length ∧
      ∀ (p : Nat) (lt : p < es.length) (lu : p < u.length) (lr : p < r.length), ∃ v,
        Booked comp last tally t es[p].1 es[p].2 (state p) u[p] r[p] v ∧
        state (p + 1) = ⟨v.free, v.debt, v.spare, v.slot⟩
  | [], state, _ => ⟨[], [], rfl, rfl, rfl, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  | e :: es, state, h => by
    obtain ⟨v, computed, next⟩ := h 0 (Nat.zero_lt_succ _)
    obtain ⟨free, spare, q, q', shut, settled, done, written, isSpare, counted⟩ := one computed
    obtain ⟨u, r, before, lengths, length, each⟩ :=
      turns one es (fun p => state (p + 1)) fun p lt => h (p + 1) (Nat.succ_lt_succ lt)
    obtain ⟨isFree, isSlot, -⟩ := written.state
    refine ⟨q :: u, q' :: r, ?_, congrArg (· + 1) lengths, congrArg (· + 1) length, fun p lt lu lr => ?_⟩
    · have now : cap (state 1) = spare := next ▸ isSpare
      simp only [Nat.zero_add, now] at before
      rw [next] at before
      dsimp only at before
      rw [isFree, isSlot] at before
      simp only [List.map_cons, Portfolio.walk, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨_, settled, _, rfl, _, before, rfl⟩
    · cases p with
      | zero =>
        refine ⟨v, ⟨computed, ⟨_, _, done, written⟩, fun q2 shut2 again => ?_⟩, next⟩
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj (done.symm.trans again))
        exact counted
      | succ p => exact each p (Nat.lt_of_succ_lt_succ lt) (Nat.lt_of_succ_lt_succ lu) (Nat.lt_of_succ_lt_succ lr)

/-! ### The whole call -/

/-- The data of the portfolio before the call. -/
abbrev tableOf (d : Attempt entry op 2) : ByteArray := (d.c.acctOrEmpty (d.key 1)).data

/-- One position for each passed market, as the call reads them. -/
def mine (d : Attempt entry op 2) : List Position :=
  (d.passed Rec.Market.readBytes).map fun a => positionAt (tableOf d) d.c.slot a.key a.old

theorem used_markets (t : ByteArray) :
    (((List.range (walk len chk dec comp words cap mk).table.count.toNat).filter ((walk len chk dec comp words cap
        mk).inUse t)).map
      fun j => byteArrayReadPubkey t ((walk len chk dec comp words cap mk).recAt j +
        (walk len chk dec comp words cap mk).table.key.toNat)) =
    ((List.range MAX_LEGS.toNat).filter fun j => (Audit.positionIn t j).active != 0).map
      fun j => (Audit.positionIn t j).market :=
  (List.map_congr_left fun j _ => recMarket_eq t j).trans
    (congrArg (fun p => ((List.range MAX_LEGS.toNat).filter p).map fun j => (Audit.positionIn t j).market)
      (funext fun j => inUse_eq t j))

/-- Both passes of a successful call. The `p`-th passed market gets the numbers of `r[p]`, which
    `last` made of `u[p]`. -/
theorem booked {last : Last} {tally : Tally} (one : Turn comp cap last tally)
    (slot : ∀ {s s'}, (dec s).eval = .ok s' → s'.d = s.d)
    (wf : (walk len chk dec comp words cap mk).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((walk len chk dec comp words cap mk).entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls) (ok : d.ok) :
    ∃ (s1 : State) (state : Nat → State), ∃ settled free spare, ∃ u r : List Position,
      (settleAll ⟨byteArrayReadU64 (tableOf d) Rec.Portfolio.capitalOff.toNat, 0⟩ (mine d)).eval =
        .ok (⟨s1.a, s1.b⟩, settled) ∧ (seenBy d).rest.foldlM ((walk len chk dec comp words cap mk).lookOne (tableOf d))
        ((walk len chk dec comp words cap mk).start (byteArrayReadU64 (tableOf d) Rec.Portfolio.capitalOff.toNat)
            d.c.slot) =
          .ok s1 ∧ (dec s1).eval = .ok (state 0) ∧
      (Portfolio.walk Scalar.pure (state 0).a (cap (state 0)) (mine d)).eval = .ok (free, spare, u) ∧
      spare = cap (state (d.passed Rec.Market.readBytes).length) ∧
      (∀ p < (d.passed Rec.Market.readBytes).length, (state p).d = d.c.slot) ∧
      u.length = (d.passed Rec.Market.readBytes).length ∧ r.length = (d.passed Rec.Market.readBytes).length ∧
      ∀ (p : Nat) (lt : p < (d.passed Rec.Market.readBytes).length) (lu : p < u.length) (lr : p < r.length), ∃ v,
        let a := (d.passed Rec.Market.readBytes)[p]
        Booked comp last tally (tableOf d) a.key a.old (state p) u[p] r[p] v ∧
        state (p + 1) = ⟨v.free, v.debt, v.spare, v.slot⟩ ∧
        a.new = { a.old with data := afterWrites a.old (words v).words } := by
  have named := (walk len chk dec comp words cap mk).attempt_named wf d ran Rec.Market.readBytes
  obtain ⟨once, -, -⟩ := (walk len chk dec comp words cap mk).attempt_each wf d ran Rec.Market.readBytes
  obtain ⟨a, s1, state, read, looked, decided, each⟩ :=
    (walk len chk dec comp words cap mk).attempt_settles wf recordsKept d ran ok Rec.Market.readBytes
  obtain ⟨_, saw, -⟩ := (walk len chk dec comp words cap mk).attempt wf d ran
  obtain ⟨-, rfl⟩ := read_ok read
  have distinct := used_markets (len := len) (chk := chk) (dec := dec) (comp := comp) (words := words) (tableOf d) ▸
    named.nodup_iff.mpr once
  have record {j : Nat} {k : Pubkey} (inside : j < MAX_LEGS.toNat)
      (used : (walk len chk dec comp words cap mk).inUse (tableOf d) j = true)
      (key : byteArrayReadPubkey (tableOf d) ((walk len chk dec comp words cap mk).recAt j +
        (walk len chk dec comp words cap mk).table.key.toNat) = k) : recordOf (tableOf d) k = j :=
    recordOf_eq distinct inside ((inUse_eq _ j).symm.trans used) ((recMarket_eq _ j).symm.trans key)
  obtain ⟨-, now, settled, all⟩ := looks (fun e _ j placed => by
    obtain ⟨inside, used, -, key, -⟩ := Walk.place_ok placed
    exact record inside used key) looked
  have rows := congrArg (List.map fun p : Pubkey × ChainAcct => positionAt (tableOf d) d.c.slot p.1 p.2)
    (d.trailing_passed Rec.Market.readBytes)
  rw [List.map_map, List.map_map] at rows
  have numbers : (seenBy d).rest.map (fun e => positionAt (tableOf d) d.c.slot e.key e.acct) = mine d := rows
  have capital : byteArrayReadU64 ((seenBy d).acct 1).data Rec.Portfolio.capitalOff.toNat =
      byteArrayReadU64 (tableOf d) Rec.Portfolio.capitalOff.toNat := by
    rw [saw.acct, ← d.key_eq saw]
  let es := (d.passed Rec.Market.readBytes).map fun a => (a.key, a.old)
  have length : es.length = (d.passed Rec.Market.readBytes).length := List.length_map ..
  have at_ (p : Nat) (lt : p < es.length) : es[p] =
      ((d.passed Rec.Market.readBytes)[p]'(length ▸ lt) |>.key, ((d.passed Rec.Market.readBytes)[p]'(length ▸
        lt)).old) :=
    List.getElem_map ..
  obtain ⟨u, r, before, sizes, size, turned⟩ := turns one (t := tableOf d) es state fun p lt => by
    obtain ⟨j, v, inside, used, -, key, computed, next, -⟩ := each p (length ▸ lt)
    refine ⟨v, ?_, next⟩
    rw [at_ p lt]
    dsimp only
    rw [record inside used key]
    unfold seenAt
    rw [record inside used key]
    exact computed
  have here : (state 0).d = d.c.slot := (slot decided).trans now
  have listed : (es.map fun e => positionAt (tableOf d) (state 0).d e.1 e.2) = mine d := by
    rw [here, List.map_map]
    rfl
  refine ⟨s1, state, settled, _, _, u, r, ?_, capital ▸ looked, decided,
    listed ▸ before, by rw [length], fun p => ?_,
    sizes.trans length, size.trans length, fun p lt lu lr => ?_⟩
  · rw [← numbers, ← capital]
    exact all
  · induction p with
    | zero => exact fun _ => here
    | succ p ih =>
      intro lt
      have step := turned p (length ▸ by omega) (by omega) (by omega)
      obtain ⟨v, b, next⟩ := step
      obtain ⟨_, _, _, w⟩ := b.written
      rw [next]
      exact w.state.2.1.trans (ih (by omega))
  · obtain ⟨v, booked, next⟩ := turned p (length ▸ lt) lu lr
    obtain ⟨j, w, inside, used, -, key, computed, -, new⟩ := each p lt
    rw [at_ p (length ▸ lt)] at booked
    have same : v = w := by
      have := booked.computed
      unfold seenAt at this
      dsimp only at this
      rw [record inside used key] at this
      exact Except.ok.inj (this.symm.trans computed)
    exact ⟨v, booked, next, same ▸ new⟩

end Percolator.Core.Proofs.PortfolioBooked
