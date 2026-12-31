import Percolator.Core.Proofs.PortfolioLegs
import Percolator.Core.Proofs.ClearPositionRecords
import LeanSVM.Verify.ReadBytesInverse

/-!
# The portfolio after a refresh or mode 0

`PortfolioBooked` says what the passed markets get. Here the portfolio's own records follow: the record of each passed
market gets its numbers or becomes free, every other record stays, and the sums in the header are those of the records.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioTable
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslSubWordAndSize LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Audit.Positions Percolator.Core.Proofs.Words Percolator.Core.Proofs.PortfolioAttempt
open Percolator.Core.Audit (positionIn noPosition)
open Percolator.Core.Proofs.PortfolioBooked (placeAt tableOf)
open Percolator.Core.Proofs.PortfolioAttempt (markIf markWords markIf_words)
open Percolator.Core.Proofs.PortfolioLegs (placeAt_leg)
open Percolator.Core.Proofs.ClearPosition (clear_of apart_of put_append put_cons)
open Percolator.Core.Impl.PortfolioWalk (walk Seen Place Written place seen placeWords)

variable {len : UInt64} {chk : Query (Fin 2) len.toNat Unit} {dec : State → Scalar State}
  {comp : State → Seen → Place → Scalar Written} {words : Written → LeanSVM.Writes}
  {cap : State → UInt64} {marks : State → Bool} {entry : Ptr → SolanaM Unit} {op : UInt8}

/-! ### One record -/

/-- The record after its position was settled. -/
def written (l : Rec.Leg) (v : Written) : Rec.Leg :=
  if v.gone then noPosition
  else { l with entryK := v.entryK, posPnl := v.unpaid, cachedMm := v.mm, cachedIm := v.im, lockedMm := v.lock }

/-- The five numbers of the record that starts at `o`. -/
def five (o : Nat) (v : Written) : Contract.Words :=
  Walk.shift o [(56, v.entryK), (64, v.unpaid), (72, v.mm), (80, v.im), (88, v.lock)]
def zeros (o : Nat) : Contract.Words :=
  Walk.shift o ((List.range 12).map fun k => (UInt64.ofNat (8 * k), 0))
/-- All words that the call writes for one record. -/
def row (o : Nat) (v : Written) : Contract.Words := five o v ++ if v.gone then zeros o else []

theorem shift_places (o : Nat) (h : o < 2 ^ 32) (ws : Contract.Words) (small : ∀ w ∈ ws, w.1.toNat < 2 ^ 32) :
    (Walk.shift o ws).map (·.1.toNat) = ws.map (·.1.toNat + o) := by
  unfold Walk.shift
  rw [List.map_map]
  refine List.map_congr_left fun w m => ?_
  have := small w m
  dsimp only [Function.comp_apply]
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem five_places {o : Nat} (h : o < 2 ^ 32) (v : Written) :
    (five o v).map (·.1.toNat) = [56 + o, 64 + o, 72 + o, 80 + o, 88 + o] :=
  shift_places o h _ (by simp)

theorem zeros_places {o : Nat} (h : o < 2 ^ 32) :
    (zeros o).map (·.1.toNat) = (List.range 12).map fun k => 8 * k + o := by
  have small : ∀ w ∈ (List.range 12).map fun k => ((UInt64.ofNat (8 * k), 0) : UInt64 × UInt64),
      w.1.toNat < 2 ^ 32 := by decide
  refine (shift_places o h _ small).trans ?_
  rw [List.map_map]
  refine List.map_congr_left fun k m => ?_
  have := List.mem_range.mp m
  dsimp only [Function.comp_apply]
  rw [UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)]

theorem zeros_zero {o : Nat} : ∀ w ∈ zeros o, w.2 = 0 := fun w m => by
  obtain ⟨x, inside, eq⟩ := List.mem_map.mp m
  obtain ⟨k, -, is⟩ := List.mem_map.mp inside
  rw [← eq, ← is]

/-- The words of a record stay inside it. -/
theorem row_inside {o : Nat} (h : o < 2 ^ 32) (v : Written) :
    ∀ w ∈ row o v, o ≤ w.1.toNat ∧ w.1.toNat + 8 ≤ o + 96 := by
  intro w m
  rcases List.mem_append.mp m with m | m
  · have := five_places h v ▸ List.mem_map.mpr ⟨w, m, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  · split at m
    · have := zeros_places h ▸ List.mem_map.mpr ⟨w, m, rfl⟩
      obtain ⟨k, lt, eq⟩ := List.mem_map.mp this
      have := List.mem_range.mp lt
      omega
    · cases m

theorem byte_zero {ws : Contract.Words} (zero : ∀ w ∈ ws, w.2 = 0) {i : Nat} : ∀ {d : ByteArray}, i < d.size →
    (∃ w ∈ ws, w.1.toNat ≤ i ∧ i < w.1.toNat + 8) → byteArrayRead (put d ws) i = 0 := by
  induction ws with
  | nil => exact fun _ h => by simp at h
  | cons w ws ih =>
    intro d inside covered
    rw [put_cons]
    by_cases later : ∃ w ∈ ws, w.1.toNat ≤ i ∧ i < w.1.toNat + 8
    · exact ih (fun x m => zero x (List.mem_cons_of_mem _ m)) (by rwa [patch_size]) later
    · obtain ⟨x, m, here⟩ := covered
      rcases List.mem_cons.mp m with rfl | m
      · have clear : Clear ws i 1 := fun y my => by
          have : ¬ (y.1.toNat ≤ i ∧ i < y.1.toNat + 8) := fun g => later ⟨y, my, g⟩
          omega
        rw [byte_other clear, patch_byte inside, ite_eq_left here.1, zero x List.mem_cons_self]
        have all : ∀ k < 8, (u64ToLeBytes 0)[k]? = some 0 := by decide
        rw [all _ (by omega)]
        rfl
      · exact absurd ⟨x, m, here⟩ later

theorem leg_zero {d : ByteArray} {o : Nat} (h : ∀ i < 96, byteArrayRead d (o + i) = 0) : legFrom d o = noPosition := by
  have word (i : Nat) (hi : i + 8 ≤ 96) : byteArrayReadU64 d (o + i) = 0 := by
    unfold byteArrayReadU64 byteArrayReadU32
    simp only [Nat.add_assoc]
    rw [h i (by omega), h (i + 1) (by omega), h (i + 2) (by omega), h (i + 3) (by omega), h (i + 4) (by omega),
      h (i + (4 + 1)) (by omega), h (i + (4 + 2)) (by omega), h (i + (4 + 3)) (by omega)]
    rfl
  have key : byteArrayReadPubkey d (o + 16) = Pubkey.zero := by
    unfold byteArrayReadPubkey
    simp only [Nat.add_assoc]
    rw [word 16 (by omega), word (16 + 8) (by omega), word (16 + 16) (by omega), word (16 + 24) (by omega)]
    rfl
  have half : byteArrayReadU32 d (o + 4) = 0 := by
    unfold byteArrayReadU32
    simp only [Nat.add_assoc]
    rw [h 4 (by omega), h (4 + 1) (by omega), h (4 + 2) (by omega), h (4 + 3) (by omega)]
    rfl
  have pad : byteArrayReadU16 d (o + 2) = 0 := by
    unfold byteArrayReadU16
    simp only [Nat.add_assoc]
    rw [h 2 (by omega), h (2 + 1) (by omega)]
    rfl
  have first := h 0 (by omega)
  rw [Nat.add_zero] at first
  unfold legFrom
  rw [first, h 1 (by omega), pad, half, word 8 (by omega), key, word 48 (by omega),
    word 56 (by omega), word 64 (by omega), word 72 (by omega), word 80 (by omega), word 88 (by omega)]
  rfl

theorem leg_five {d : ByteArray} {o : Nat} (h : o < 2 ^ 32) (fits : o + 96 ≤ d.size) (v : Written) :
    legFrom (put d (five o v)) o = { legFrom d o with
      entryK := v.entryK, posPnl := v.unpaid, cachedMm := v.mm, cachedIm := v.im, lockedMm := v.lock } := by
  have offs := five_places h v
  have c (i n : Nat) (hi : i + n ≤ 56) : Clear (five o v) (o + i) n := clear_of offs fun a m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    omega
  have at_ (k : UInt64) (hk : k.toNat < 2 ^ 32) : (k + UInt64.ofNat o).toNat = o + k.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega),
      Nat.add_comm]
  have v_ (i : Nat) (hi : i ∈ [56, 64, 72, 80, 88]) : byteArrayReadU64 (put d (five o v)) (o + i) =
      if 88 = i then v.lock else if 80 = i then v.im else if 72 = i then v.mm else if 64 = i then v.unpaid
      else if 56 = i then v.entryK else byteArrayReadU64 d (o + i) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    refine (u64_put (apart_of offs fun a m => ?_) (by omega)).trans ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      omega
    · simp only [last, five, Walk.shift, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
        at_ 56 (by decide), at_ 64 (by decide), at_ 72 (by decide), at_ 80 (by decide), at_ 88 (by decide),
        Nat.add_left_cancel_iff]
      rfl
  have first : byteArrayRead (put d (five o v)) o = byteArrayRead d o := byte_other (c 0 1 (by omega)) d
  unfold legFrom
  rw [first, byte_other (c 1 1 (by omega)), u16_other (c 2 2 (by omega)),
    u32_other (c 4 4 (by omega)), u64_other (c 8 8 (by omega)), key_other (c 16 32 (by omega)), u64_other (c 48 8
      (by omega)),
    v_ 56 (by simp), v_ 64 (by simp), v_ 72 (by simp), v_ 80 (by simp), v_ 88 (by simp)]
  rfl

/-- What the call leaves of the record `j`. -/
theorem leg_row {d : ByteArray} {j : Nat} (hj : j < 8) (size : d.size = 904) (v : Written) :
    positionIn (put d (row (136 + j * 96) v)) j = written (positionIn d j) v := by
  rw [positionIn_eq, positionIn_eq]
  have h : 136 + j * 96 < 2 ^ 32 := by omega
  unfold row written
  rw [put_append]
  by_cases gone : v.gone = true
  · rw [ite_eq_left gone, ite_eq_left gone]
    refine leg_zero fun i lt => byte_zero zeros_zero (by rw [put_size]; omega) ?_
    · have listed : 8 * (i / 8) + (136 + j * 96) ∈ (zeros (136 + j * 96)).map (·.1.toNat) := by
        rw [zeros_places h]
        exact List.mem_map.mpr ⟨i / 8, List.mem_range.mpr (by omega), rfl⟩
      obtain ⟨w, m, eq⟩ := List.mem_map.mp listed
      exact ⟨w, m, by omega⟩
  · rw [ite_eq_right gone, ite_eq_right gone]
    have five := leg_five h (d := d) (by omega) v
    generalize 136 + j * 96 = o at *
    exact five

theorem leg_elsewhere {d : ByteArray} {j k : Nat} (hj : j < 8) (ne : k ≠ j) (v : Written) :
    positionIn (put d (row (136 + j * 96) v)) k = positionIn d k := by
  rw [positionIn_eq, positionIn_eq]
  refine leg_other (fun w m => ?_) d
  have := row_inside (o := 136 + j * 96) (by omega) v w m
  omega

theorem row_eq (j : Nat) (v : Written) :
    Walk.shift ((walk len chk dec comp words cap (markIf marks)).recAt j) ((placeWords v).words ++
      if v.gone then (List.range (Rec.Leg.size.toNat / 8)).map fun k => ((UInt64.ofNat (8 * k), 0) : UInt64 × UInt64)
      else []) = row (136 + j * 96) v := by
  unfold row Walk.shift
  rw [List.map_append]
  cases v.gone <;> rfl

theorem applyWords_eq (d : ByteArray) (ws : Contract.Words) : DslLifecycle.applyWordsBytes d ws = put d ws := by
  induction ws generalizing d with
  | nil => rfl
  | cons w ws ih => exact ih _

/-- If a record in use reads the same after its turn, not a single byte has changed. -/
theorem row_still {d : ByteArray} {j : Nat} (hj : j < 8) (used : (positionIn d j).active ≠ 0) {v : Written}
    (same : written (positionIn d j) v = positionIn d j) : put d (row (136 + j * 96) v) = d := by
  unfold written at same
  split at same
  · rw [← same] at used
    exact absurd rfl used
  · next kept =>
    unfold row
    rw [ite_eq_right kept, List.append_nil]
    rw [positionIn_eq] at same
    refine put_still fun w m => ?_
    have small : 136 + j * 96 < 2 ^ 32 := by omega
    generalize 136 + j * 96 = o at *
    have at_ (k : UInt64) (hk : k.toNat < 2 ^ 32) : (k + UInt64.ofNat o).toNat = o + k.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega),
        Nat.add_comm]
    simp only [five, Walk.shift, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact (congrArg Rec.Leg.entryK same).trans (congrArg (byteArrayReadU64 d) (at_ 56 (by decide)).symm)
    · exact (congrArg Rec.Leg.posPnl same).trans (congrArg (byteArrayReadU64 d) (at_ 64 (by decide)).symm)
    · exact (congrArg Rec.Leg.cachedMm same).trans (congrArg (byteArrayReadU64 d) (at_ 72 (by decide)).symm)
    · exact (congrArg Rec.Leg.cachedIm same).trans (congrArg (byteArrayReadU64 d) (at_ 80 (by decide)).symm)
    · exact (congrArg Rec.Leg.lockedMm same).trans (congrArg (byteArrayReadU64 d) (at_ 88 (by decide)).symm)

/-! ### One turn, and all turns -/

/-- What one turn does: the record `j` names the account, and `v` is computed from it as it stands in `t`. -/
structure TurnOf (comp : State → Seen → Place → Scalar Written) (t : ByteArray) (e : TrailEntry) (s : State) (j : Nat)
    (v : Written) : Prop where
  inside : j < 8
  used : (positionIn t j).active ≠ 0
  market : (positionIn t j).market = e.key
  computed : (comp s ((seen (placeAt t j)).eval e.acct.data) (placeAt t j)).eval = .ok v

/-- A record that reads the same gives the same turn. -/
theorem TurnOf.same {t u : ByteArray} {e : TrailEntry} {s : State} {j : Nat} {v : Written} (h : TurnOf comp u e s j v)
    (leg : positionIn u j = positionIn t j) : TurnOf comp t e s j v := by
  have place : placeAt u j = placeAt t j := by rw [placeAt_leg, placeAt_leg, leg]
  exact ⟨h.inside, leg ▸ h.used, leg ▸ h.market, place ▸ h.computed⟩

abbrev stateAfter (v : Written) : State := ⟨v.free, v.debt, v.spare, v.slot⟩

theorem turn {g g' : Walk.Done} {e : TrailEntry} (size : g.table.size = 904)
    (h : (walk len chk dec comp words cap (markIf marks)).writeStep g e = .ok g') :
    ∃ j v, TurnOf comp g.table e g.state j v ∧ g'.state = stateAfter v ∧
      g'.table = put g.table (row (136 + j * 96) v) ∧ g'.head = g.head ++ row (136 + j * 96) v ∧
      positionIn g'.table j = written (positionIn g.table j) v ∧ ∀ k ≠ j, positionIn g'.table k = positionIn g.table
        k := by
  unfold Walk.writeStep at h
  obtain ⟨j, placed, h⟩ := ok_bind h
  obtain ⟨⟨s, av, rv⟩, one, h⟩ := ok_bind h
  unfold Walk.writeOne at one
  obtain ⟨v, computed, one⟩ := ok_bind one
  obtain ⟨inside, used, -, key, -⟩ := Walk.place_ok placed
  cases one
  rw [inUse_eq] at used
  rw [recMarket_eq] at key
  have both := row_eq (cap := cap) (marks := marks) (len := len) (chk := chk) (dec := dec) (comp := comp) (words :=
      words) j v
  have table : g'.table = put g.table (row (136 + j * 96) v) := by
    cases h
    exact (applyWords_eq _ _).trans (congrArg (put g.table) both)
  have head : g'.head = g.head ++ row (136 + j * 96) v := by
    cases h
    exact congrArg (g.head ++ ·) both
  have state : g'.state = stateAfter v := by
    cases h
    rfl
  refine ⟨j, v, ⟨inside, by simpa using used, key, computed⟩, state, table, head, ?_, fun k ne => ?_⟩
  · rw [table]
    exact leg_row inside size v
  · rw [table]
    exact leg_elsewhere inside ne v

/-- After a turn its record is free or still holds its market, so no later turn finds it. -/
theorem not_again {l : Rec.Leg} {v : Written} {k : Pubkey} (used : (written l v).active ≠ 0)
    (market : (written l v).market = k) : l.market = k := by
  unfold written at used market
  split at used
  · exact absurd rfl used
  · next kept =>
    rw [ite_eq_right kept] at market
    exact market

/-- All turns. `js p` is the record of the `p`-th passed account and `state p` the state before its turn. -/
structure Turned (comp : State → Seen → Place → Scalar Written) (g g' : Walk.Done) (es : List TrailEntry)
    (state : Nat → State) (js : Nat → Nat) : Prop where
  first : state 0 = g.state
  last : state es.length = g'.state
  size : g'.table.size = 904
  words : ∃ h, g'.head = g.head ++ h ∧ g'.table = put g.table h ∧ Clear h 0 136
  each : ∀ (p : Nat) (lt : p < es.length), ∃ v, TurnOf comp g.table es[p] (state p) (js p) v ∧
    state (p + 1) = stateAfter v ∧ positionIn g'.table (js p) = written (positionIn g.table (js p)) v
  others : ∀ k, (∀ p < es.length, js p ≠ k) → positionIn g'.table k = positionIn g.table k
  still : (∀ p < es.length, positionIn g'.table (js p) = positionIn g.table (js p)) → g'.table = g.table

theorem turned : ∀ (es : List TrailEntry) {g g' : Walk.Done}, g.table.size = 904 → (es.map (·.key)).Nodup →
    es.foldlM (walk len chk dec comp words cap (markIf marks)).writeStep g = .ok g' → ∃ state js,
        Turned comp g g' es state js
  | [], g, _, size, _, h => by
    cases h
    exact ⟨fun _ => g.state, fun _ => 0, rfl, rfl, size, ⟨[], by simp, rfl, fun _ m => nomatch m⟩,
      fun _ lt => absurd lt (Nat.not_lt_zero _), fun _ _ => rfl, fun _ => rfl⟩
  | e :: es, g, g', size, once, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨g1, one, rest⟩ := ok_bind h
    rw [List.map_cons, List.nodup_cons] at once
    obtain ⟨j, v, here, next, table, head, legJ, legK⟩ := turn size one
    have size1 : g1.table.size = 904 := by rw [table, put_size, size]
    obtain ⟨state, js, first, last, size', ⟨ws, isHead, isTable, clear⟩, each, others, still⟩ :=
      turned es size1 once.2 rest
    have apart (p : Nat) (lt : p < es.length) : js p ≠ j := fun same => by
      obtain ⟨w, later, -, -⟩ := each p lt
      have used := later.used
      have market := later.market
      rw [same, legJ] at used market
      exact once.1 (here.market.symm.trans (not_again used market) ▸ List.mem_map.mpr ⟨_, List.getElem_mem lt, rfl⟩)
    refine ⟨fun n => n.casesOn g.state state, fun n => n.casesOn j js, rfl, last, size', ?_, fun p lt => ?_,
      fun k no => ?_, fun same => ?_⟩
    · refine ⟨row (136 + j * 96) v ++ ws, by rw [isHead, head, List.append_assoc], by rw [isTable, table, put_append],
        fun w m => ?_⟩
      rcases List.mem_append.mp m with m | m
      · have := row_inside (o := 136 + j * 96) (by have := here.inside; omega) v w m
        omega
      · exact clear w m
    · cases p with
      | zero => exact ⟨v, here, first.trans next, (others j apart).trans legJ⟩
      | succ p =>
        obtain ⟨w, later, then_, leg⟩ := each p (Nat.lt_of_succ_lt_succ lt)
        have same := legK _ (apart p (Nat.lt_of_succ_lt_succ lt))
        exact ⟨w, later.same same, then_, leg.trans (congrArg (written · w) same)⟩
    · have ne : k ≠ j := fun eq => no 0 (Nat.zero_lt_succ _) eq.symm
      exact (others k fun p lt => no (p + 1) (Nat.succ_lt_succ lt)).trans (legK k ne)
    · have first : positionIn g1.table j = positionIn g.table j := (others j apart).symm.trans (same 0
      (Nat.zero_lt_succ _))
      have now : g1.table = g.table := table.trans (row_still here.inside here.used (legJ.symm.trans first))
      refine (still fun p lt => ?_).trans now
      rw [now]
      exact same (p + 1) (Nat.succ_lt_succ lt)

/-! ### The whole call -/

/-- The sum of one number over all eight records. -/
def summed (t : ByteArray) (f : Rec.Leg → UInt64) : Nat := ((List.range 8).map fun j => (f (positionIn t j)).toNat).sum

theorem sum_ok {l : List Nat} {v : UInt64}
    (h : (if l.sum < 2 ^ 64 then .ok (UInt64.ofNat l.sum) else .error Err.arithmeticOverflow : Except UInt64 UInt64) =
      .ok v) : v.toNat = l.sum := by
  split at h
  · next small =>
    cases h
    exact UInt64.toNat_ofNat_of_lt' small
  · cases h

theorem header_words {d : ByteArray} (size : d.size = 904) (free locked mm im : UInt64) :
    Rec.Portfolio.readBytes (put d [(104, free), (112, locked), (120, mm), (128, im)]) =
      { Rec.Portfolio.readBytes d with capital := free, totalLockedMm := locked, totalMm := mm, totalIm := im } := by
  have offs : ([(104, free), (112, locked), (120, mm), (128, im)] : Contract.Words).map (·.1.toNat) =
    [104, 112, 120, 128] := rfl
  have c (o m : Nat) (h : ∀ a ∈ [104, 112, 120, 128], o + m ≤ a ∨ a + 8 ≤ o) := clear_of offs h
  have v (o : Nat) (h : (∀ a ∈ [104, 112, 120, 128], a = o ∨ o + 8 ≤ a ∨ a + 8 ≤ o) ∧ o + 8 ≤ 904) :=
    u64_put (apart_of offs h.1) (size ▸ h.2)
  svm_struct_congr
    [u32_other (c 4 4 (by decide)) d, key_other (c 8 32 (by decide)) d, key_other (c 40 32 (by decide)) d,
      key_other (c 72 32 (by decide)) d, v 104 (by decide), v 112 (by decide), v 120 (by decide), v 128 (by decide)]

/-- The same with the mark in front. -/
theorem header_marked {d : ByteArray} (size : d.size = 904) (b : Bool) (free locked mm im : UInt64) :
    Rec.Portfolio.readBytes (put d (markWords b ++ [(104, free), (112, locked), (120, mm), (128, im)])) =
      { Rec.Portfolio.readBytes d with
        bankrupt := if b then 1 else (Rec.Portfolio.readBytes d).bankrupt
        capital := free, totalLockedMm := locked, totalMm := mm, totalIm := im } := by
  cases b
  · exact header_words size free locked mm im
  have offs : (markWords true ++ [(104, free), (112, locked), (120, mm), (128, im)] : Contract.Words).map (·.1.toNat) =
    [0, 104, 112, 120, 128] := rfl
  have c (o m : Nat) (h : ∀ a ∈ [0, 104, 112, 120, 128], o + m ≤ a ∨ a + 8 ≤ o) := clear_of offs h
  have v (o : Nat) (h : (∀ a ∈ [0, 104, 112, 120, 128], a = o ∨ o + 8 ≤ a ∨ a + 8 ≤ o) ∧ o + 8 ≤ 904) :=
    u64_put (apart_of offs h.1) (size ▸ h.2)
  have word : byteArrayReadU64 (put d (markWords true ++ [(104, free), (112, locked), (120, mm), (128, im)])) 0 =
      Rec.Portfolio.bankruptWord := v 0 (by decide)
  have mark : byteArrayReadU32 (put d (markWords true ++ [(104, free), (112, locked), (120, mm), (128, im)])) 4 = 1 :=
    (LeanSVM.Verify.ReadBytesInverse.u64Of_inj (lo' := Rec.Portfolio.marker) (hi' := 1) word).2
  svm_struct_congr
    [mark, key_other (c 8 32 (by decide)) d, key_other (c 40 32 (by decide)) d,
      key_other (c 72 32 (by decide)) d, v 104 (by decide), v 112 (by decide), v 120 (by decide), v 128 (by decide)]

theorem header_other {ws : Contract.Words} (h : Clear ws 0 136) (d : ByteArray) :
    Rec.Portfolio.readBytes (put d ws) = Rec.Portfolio.readBytes d := by
  have c {o n : Nat} (le : o + n ≤ 136) : Clear ws o n := h.sub (Nat.zero_le _) (by omega)
  svm_struct_congr
    [u32_other (c (o := 4) (by decide)) d, key_other (c (o := 8) (by decide)) d,
      key_other (c (o := 40) (by decide)) d, key_other (c (o := 72) (by decide)) d,
      u64_other (c (o := 104) (by decide)) d, u64_other (c (o := 112) (by decide)) d,
      u64_other (c (o := 120) (by decide)) d, u64_other (c (o := 128) (by decide)) d]

/-- The portfolio data `t'` after the call, from the data `t` before it. -/
structure After (comp : State → Seen → Place → Scalar Written) (cap : State → UInt64) (marks : State → Bool)
    (passed : List (AttemptAccount Rec.Market))
    (t t' : ByteArray) (state : Nat → State) (js : Nat → Nat) : Prop where
  size : t'.size = 904
  marker : byteArrayReadU32 t' 0 = byteArrayReadU32 t 0
  each : ∀ (p : Nat) (lt : p < passed.length), js p < 8 ∧ (positionIn t (js p)).active ≠ 0 ∧
    (positionIn t (js p)).market = passed[p].key ∧ ∃ v,
      (comp (state p) ((seen (placeAt t (js p))).eval passed[p].old.data) (placeAt t (js p))).eval = .ok v ∧
      state (p + 1) = stateAfter v ∧ positionIn t' (js p) = written (positionIn t (js p)) v
  others : ∀ k < 8, (∀ p < passed.length, js p ≠ k) → positionIn t' k = positionIn t k
  header : ∃ locked mm im : UInt64, Rec.Portfolio.readBytes t' = { Rec.Portfolio.readBytes t with
      bankrupt := if marks (state passed.length) then 1 else (Rec.Portfolio.readBytes t).bankrupt
      capital := cap (state passed.length), totalLockedMm := locked, totalMm := mm, totalIm := im } ∧
    locked.toNat = summed t' (·.lockedMm) ∧ mm.toNat = summed t' (·.cachedMm) ∧ im.toNat = summed t' (·.cachedIm)
  /-- If header and records read the same, not a single byte has changed. -/
  still : Rec.Portfolio.readBytes t' = Rec.Portfolio.readBytes t → (∀ j < 8, positionIn t' j = positionIn t j) → t' = t

theorem table_after (wf : (walk len chk dec comp words cap (markIf marks)).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((walk len chk dec comp words cap (markIf marks)).entry getClockSlot) d.c d.metas d.sg d.ix d.pid
        d.committed
      d.calls) (ok : d.ok) :
    ∃ s1 state js, (seenBy d).rest.foldlM ((walk len chk dec comp words cap (markIf marks)).lookOne (tableOf d))
        ((walk len chk dec comp words cap (markIf marks)).start (byteArrayReadU64 (tableOf d)
            Rec.Portfolio.capitalOff.toNat) d.c.slot) =
          .ok s1 ∧ (dec s1).eval = .ok (state 0) ∧
      After comp cap marks (d.passed Rec.Market.readBytes) (tableOf d) (d.after.acctOrEmpty (d.key 1)).data state js :=
          by
  obtain ⟨facts, -⟩ := facts wf d ran
  obtain ⟨out, saw, -, evaluated, wrote, keys, olds, once, -⟩ := (walk len chk dec comp words cap (markIf
      marks)).attempt wf d ran
  have size : (tableOf d).size = 904 := facts.pfl.2.1
  have after := eval_afterChecks evaluated
  rw [saw.acct, ← d.key_eq saw] at after
  unfold afterChecks at after
  dsimp only at after
  obtain ⟨s1, looked, after⟩ := ok_bind after
  obtain ⟨s2, decided, after⟩ := ok_bind after
  obtain ⟨g, folded, after⟩ := ok_bind after
  obtain ⟨sums, summedUp, after⟩ := ok_bind after
  obtain ⟨state, js, first, last, size', ⟨ws, head, table, clear⟩, each, others, still⟩ := turned _ size once folded
  dsimp only at first head table each others still
  rw [List.nil_append] at head
  -- the three sums
  obtain ⟨locked, mm, im, rfl, isLocked, isMm, isIm⟩ : ∃ locked mm im : UInt64, sums = [locked, mm, im] ∧
      locked.toNat = summed g.table (·.lockedMm) ∧ mm.toNat = summed g.table (·.cachedMm) ∧
      im.toNat = summed g.table (·.cachedIm) := by
    have value {off : UInt64} {f : Rec.Leg → UInt64} {v : UInt64} (same : ∀ j, byteArrayReadU64 g.table
        ((walk len chk dec comp words cap (markIf marks)).recAt j + off.toNat) = f (positionIn g.table j))
        (h : (if ((List.range (walk len chk dec comp words cap (markIf marks)).table.count.toNat).map fun j =>
            (byteArrayReadU64 g.table
          ((walk len chk dec comp words cap (markIf marks)).recAt j + off.toNat)).toNat).sum < 2 ^ 64 then
          .ok (UInt64.ofNat ((List.range (walk len chk dec comp words cap (markIf marks)).table.count.toNat).map fun j
              =>
            (byteArrayReadU64 g.table ((walk len chk dec comp words cap (markIf marks)).recAt j +
                off.toNat)).toNat).sum)
          else .error Err.arithmeticOverflow : Except UInt64 UInt64) = .ok v) : v.toNat = summed g.table f := by
      refine (sum_ok h).trans (congrArg List.sum (List.map_congr_left fun j _ => ?_))
      rw [same]
    change List.mapM _ [Rec.Leg.lockedMmOff, Rec.Leg.cachedMmOff, Rec.Leg.cachedImOff] = _ at summedUp
    rw [List.mapM_cons, List.mapM_cons, List.mapM_cons, List.mapM_nil] at summedUp
    obtain ⟨a, ha, h⟩ := ok_bind summedUp
    obtain ⟨r1, h, e1⟩ := ok_bind h
    obtain ⟨b, hb, h⟩ := ok_bind h
    obtain ⟨r2, h, e2⟩ := ok_bind h
    obtain ⟨c, hc, h⟩ := ok_bind h
    obtain ⟨r3, h, e3⟩ := ok_bind h
    cases h
    cases e3
    cases e2
    cases e1
    exact ⟨a, b, c, rfl, value (fun j => by rw [positionIn_eq]; rfl) ha, value (fun j => by rw [positionIn_eq]; rfl) hb,
      value (fun j => by rw [positionIn_eq]; rfl) hc⟩
  -- what is written into the portfolio
  have listed : (d.key 1, ws ++ (markWords (marks g.state) ++
      [(104, cap g.state), (112, locked), (120, mm), (128, im)])) ∈ out := by
    cases after
    rw [head]
    have is : ((walk len chk dec comp words cap (markIf marks)).finish
        (byteArrayReadU64 (tableOf d) Rec.Portfolio.capitalOff.toNat) g.state [locked, mm, im]).words =
        markWords (marks g.state) ++ [(104, cap g.state), (112, locked), (120, mm), (128, im)] :=
      markIf_words ..
    rw [is]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have there := facts.pflThere
  obtain ⟨tail, isTail⟩ : ∃ tail : Contract.Words, tail = markWords (marks g.state) ++
      [(104, cap g.state), (112, locked), (120, mm), (128, im)] := ⟨_, rfl⟩
  rw [← isTail] at listed
  have offs : tail.map (·.1.toNat) = (if marks g.state then [0] else []) ++ [104, 112, 120, 128] := by
    rw [isTail]
    unfold markWords
    cases marks g.state <;> rfl
  have data : (d.after.acctOrEmpty (d.key 1)).data =
      put g.table tail := by
    have now : d.committed.acctOrEmpty (d.key 1) = { d.c.acctOrEmpty (d.key 1) with
        data := afterWrites (d.c.acctOrEmpty (d.key 1))
          (ws ++ tail) } := by
      cases get : d.c.accts (d.key 1) with
      | none => exact absurd (by simp [Chain.acctOrEmpty, get]) there
      | some a =>
        have written := wrote.written _ listed a get
        simp only [Chain.acctOrEmpty, get, written]
    rw [d.after_acct ok (.inl (by rw [now]; exact there)), now]
    dsimp only
    rw [afterWrites_eq, put_append, table]
  have leg (j : Nat) : positionIn (put g.table tail) j =
      positionIn g.table j := by
    rw [positionIn_eq, positionIn_eq]
    refine leg_other (clear_of offs fun a m => ?_) _
    split at m <;> simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m <;>
      omega
  have sum (f : Rec.Leg → UInt64) :
      summed (put g.table tail) f = summed g.table f :=
    congrArg List.sum (List.map_congr_left fun j _ => by rw [leg])
  have length := congrArg List.length (keys Rec.Market.readBytes)
  rw [List.length_map, List.length_map] at length
  refine ⟨s1, state, js, looked, first ▸ decided, ?_⟩
  rw [data]
  have old : byteArrayReadU32 (tableOf d) 0 = Rec.Portfolio.marker := facts.pfl.2.2.1
  have marker : byteArrayReadU32 (put g.table tail) 0 = byteArrayReadU32 (tableOf d) 0 := by
    cases marked : marks g.state
    · have low : Clear tail 0 4 := clear_of offs (by rw [marked]; decide)
      rw [u32_other low, table, u32_other (clear.sub (Nat.le_refl 0) (by decide))]
    · have word : byteArrayReadU64 (put g.table tail) 0 = Rec.Portfolio.bankruptWord := by
        refine (u64_put (apart_of offs (by rw [marked]; decide)) (by rw [size']; decide)).trans ?_
        rw [isTail, marked]
        rfl
      rw [old]
      exact (LeanSVM.Verify.ReadBytesInverse.u64Of_inj (lo' := Rec.Portfolio.marker) (hi' := 1) word).1
  refine ⟨by rw [put_size, size'], marker, fun p lt => ?_, fun k _ no => ?_, ⟨locked, mm, im, ?_, by rw [sum, isLocked],
    by rw [sum, isMm], by rw [sum, isIm]⟩, fun sameHeader sameLegs => ?_⟩
  · have ltRest : p < (seenBy d).rest.length := length ▸ lt
    have keyIs : (d.passed Rec.Market.readBytes)[p].key = (seenBy d).rest[p].key := by
      have h := congrArg (fun l => l[p]?) (keys Rec.Market.readBytes)
      simpa [lt, ltRest] using h
    have oldIs : (d.passed Rec.Market.readBytes)[p].old = (seenBy d).rest[p].acct := by
      have h := congrArg (fun l => l[p]?) (olds Rec.Market.readBytes)
      simpa [lt, ltRest] using h
    obtain ⟨v, here, next, leg'⟩ := each p ltRest
    exact ⟨here.inside, here.used, here.market.trans keyIs.symm, v, oldIs ▸ here.computed, next, (leg _).trans leg'⟩
  · exact (leg k).trans (others k (length ▸ no))
  · rw [isTail, header_marked size', length, last, table, header_other clear]
  · have now : g.table = tableOf d := still fun p lt => (leg _).symm.trans (sameLegs _ (by
      obtain ⟨_, here, -⟩ := each p lt
      exact here.inside))
    rw [isTail, header_marked size', now] at sameHeader
    rw [now]
    refine put_still fun w m => ?_
    rw [isTail] at m
    rcases List.mem_append.mp m with inMark | inSums
    · cases marked : marks g.state
      · rw [marked] at inMark
        cases inMark
      rw [marked] at inMark sameHeader
      cases List.mem_singleton.mp inMark
      have one : byteArrayReadU32 (tableOf d) 4 = 1 := (congrArg Rec.Portfolio.bankrupt sameHeader).symm
      change Rec.Portfolio.bankruptWord = (byteArrayReadU32 (tableOf d) 0).toUInt64 |||
        (byteArrayReadU32 (tableOf d) 4).toUInt64 <<< 32
      rw [old, one]
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inSums
      rcases inSums with rfl | rfl | rfl | rfl
      · exact congrArg Rec.Portfolio.capital sameHeader
      · exact congrArg Rec.Portfolio.totalLockedMm sameHeader
      · exact congrArg Rec.Portfolio.totalMm sameHeader
      · exact congrArg Rec.Portfolio.totalIm sameHeader

end Percolator.Core.Proofs.PortfolioTable
