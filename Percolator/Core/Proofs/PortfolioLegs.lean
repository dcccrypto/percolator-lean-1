import Percolator.Core.Proofs.PortfolioAmounts
import Percolator.Core.Proofs.PortfolioMarkets

/-!
# The positions that the refresh reads, in the words of the promises

`mine d` lists one `Position` for each passed market. The promises speak about the records of the portfolio (`Rec.Leg`)
and of the markets (`Rec.Market`). Here both are the same numbers.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioLegs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Impl.Settle
open Percolator.Core.Impl.Portfolio
open Percolator.Core.Audit (positionIn sideContracts sideUnits marginNeeded)
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.PortfolioBooked Percolator.Core.Proofs.PortfolioWritten
open Percolator.Core.Impl.PortfolioWalk (Seen Place Written place seen)
open Percolator.Core.Proofs.Settle (marginNat contractsNat accrued)

theorem extract_byte {t : ByteArray} {a n i : Nat} (lt : i < n) :
    byteArrayRead (t.extract a (a + n)) i = byteArrayRead t (a + i) := by
  unfold byteArrayRead
  by_cases h : a + i < t.size
  · have h' : i < (t.extract a (a + n)).size := by
      rw [ByteArray.size_extract]
      omega
    rw [dite_eq_left h', dite_eq_left h]
    exact ByteArray.getElem_extract ..
  · have h' : ¬ i < (t.extract a (a + n)).size := by
      rw [ByteArray.size_extract]
      omega
    rw [dite_eq_right h', dite_eq_right h]

theorem extract_u64 {t : ByteArray} {a n i : Nat} (h : i + 8 ≤ n) :
    byteArrayReadU64 (t.extract a (a + n)) i = byteArrayReadU64 t (a + i) := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc]
  rw [extract_byte (by omega), extract_byte (by omega), extract_byte (by omega), extract_byte (by omega),
    extract_byte (by omega), extract_byte (by omega), extract_byte (by omega), extract_byte (by omega)]

/-- The call reads the five numbers of the record. -/
theorem placeAt_leg (t : ByteArray) (j : Nat) :
    placeAt t j = ⟨(positionIn t j).side, (positionIn t j).rawBasis, (positionIn t j).entryK, (positionIn t j).posPnl,
      (positionIn t j).lockedMm⟩ := by
  rw [Words.positionIn_eq]
  change Place.mk (byteArrayRead (t.extract (136 + j * 96) (136 + j * 96 + 96)) 1)
    (byteArrayReadU64 (t.extract (136 + j * 96) (136 + j * 96 + 96)) 48)
    (byteArrayReadU64 (t.extract (136 + j * 96) (136 + j * 96 + 96)) 56)
    (byteArrayReadU64 (t.extract (136 + j * 96) (136 + j * 96 + 96)) 64)
    (byteArrayReadU64 (t.extract (136 + j * 96) (136 + j * 96 + 96)) 88) = _
  rw [extract_byte (by omega), extract_u64 (by omega), extract_u64 (by omega), extract_u64 (by omega),
    extract_u64 (by omega)]
  rfl

theorem young_iff {c : Chain} {m : Rec.Market} : young m.markPrice c.slot m.lastOracleSlot m.maxStaleness = true ↔
    Young c m := by
  unfold young Young
  rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    Percolator.Core.Proofs.Settle.excess_toNat]
  exact and_congr_right fun _ => by omega

/-- The position made of a record of the portfolio and its market, in this slot. -/
def positionOf (l : Rec.Leg) (m : Rec.Market) (slot : UInt64) : Position where
  terms := ⟨m.markPrice, m.imBps, m.mmBps, m.minMm, m.maxFrontBps.toUInt64, m.status == STATUS_ACTIVE⟩
  side := ⟨if l.side = SIDE_FLAT then l.entryK else index m l.side, sideContracts l m, sideUnits l m⟩
  pool := ⟨m.realizedPool, m.crossMarginBuffer, m.totalPosPnl, m.crossMarginLent⟩
  rest := ⟨if l.side = SIDE_LONG then m.oiShort else m.oiLong, if l.side = SIDE_LONG then m.rawBasisShort
      else m.rawBasisLong, m.bankruptcyBuffer, m.activeLegs,
    m.status == STATUS_WINDDOWN ||
      (m.status == STATUS_ACTIVE && young m.markPrice slot m.lastOracleSlot m.maxStaleness)⟩
  trader := ⟨l.lockedMm, l.rawBasis, l.entryK, l.posPnl, 0, 0⟩
  debt := 0

/-- One of two numbers that stand side by side in the market `d`, as the call reads it. -/
def pairAt (d : ByteArray) (short : Bool) (o : Nat) : UInt64 := byteArrayReadU64 d (o + if short then 8 else 0)

theorem whole_eq (l : Place) (d : ByteArray) (slot : UInt64) :
    let m := Rec.Market.readBytes d
    let short := l.side != SIDE_LONG
    whole ((seen l).eval d) slot =
      { terms := ⟨m.markPrice, m.imBps, m.mmBps, m.minMm, m.maxFrontBps.toUInt64, m.status == STATUS_ACTIVE⟩
        side := ⟨if l.side == SIDE_FLAT then l.entryK else pairAt d short Rec.Market.kLongOff.toNat,
          pairAt d short Rec.Market.oiLongOff.toNat, pairAt d short Rec.Market.rawBasisLongOff.toNat⟩
        pool := ⟨m.realizedPool, m.crossMarginBuffer, m.totalPosPnl, m.crossMarginLent⟩
        rest := ⟨pairAt d (!short) Rec.Market.oiLongOff.toNat, pairAt d (!short) Rec.Market.rawBasisLongOff.toNat,
          m.bankruptcyBuffer, m.activeLegs,
          m.status == STATUS_WINDDOWN ||
      (m.status == STATUS_ACTIVE && young m.markPrice slot m.lastOracleSlot m.maxStaleness)⟩
        trader := ⟨l.lock, l.units, l.entryK, l.unpaid, 0, 0⟩
        debt := 0 } := rfl

theorem positionAt_eq {t : ByteArray} {slot : UInt64} {k : Pubkey} {a : ChainAcct} :
    positionAt t slot k a = positionOf (positionIn t (recordOf t k)) (Rec.Market.readBytes a.data) slot := by
  unfold positionAt seenAt
  rw [placeAt_leg]
  generalize positionIn t (recordOf t k) = l
  rw [whole_eq]
  unfold positionOf sideContracts sideUnits index
  by_cases long : l.side = SIDE_LONG
  · simp only [long]
    rfl
  · have no : (l.side == SIDE_LONG) = false := beq_eq_false_iff_ne.mpr long
    simp only [bne, no, long, beq_iff_eq]
    rfl

/-! ### The same amounts -/

theorem ceil_same {a d : Nat} (h : 0 < d) : divUp a d = Proofs.Settle.ceilDiv a d := by
  unfold divUp
  simp only [Proofs.Settle.ceilDiv_eq]
  split
  · next none =>
    have : a = 0 := by omega
    rw [this, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · rfl

/-- Units of an open position are among the units of its side, so the side has some. -/
theorem margin_same {l : Rec.Leg} {m : Rec.Market} {slot : UInt64} {bps : UInt64}
    (held : l.rawBasis.toNat = 0 ∨ (sideUnits l m).toNat ≠ 0) :
    marginNat (positionOf l m slot).terms (positionOf l m slot).side l.rawBasis bps = marginNeeded l m bps := by
  unfold marginNat marginNeeded
  by_cases none : l.rawBasis = 0
  · rw [ite_eq_left none, ite_eq_left none]
  rw [ite_eq_right none, ite_eq_right none, Nat.max_comm]
  have some : (sideUnits l m).toNat ≠ 0 := held.resolve_left fun h => none (UInt64.toNat_inj.mp h)
  have n : contractsNat (positionOf l m slot).side l.rawBasis = contractsUp l m := by
    unfold contractsNat contractsUp
    rw [ite_eq_right some, ceil_same (Nat.pos_of_ne_zero some)]
    simp only [UInt64.le_iff_toNat_le]
    rfl
  rw [n, ceil_same (by decide), ceil_same (by decide), ceil_same (by decide)]
  rfl

theorem funds_same {l : Rec.Leg} {m : Rec.Market} {slot : UInt64} :
    fundsOf (positionOf l m slot).terms (positionOf l m slot).pool = funds m := by
  unfold fundsOf funds positionOf Positions.most
  dsimp only
  rw [UInt16.toNat_toUInt64]
  rfl

/-- What settling books: nothing for a flat position. -/
theorem booked_same {l : Rec.Leg} {m : Rec.Market} {slot : UInt64} :
    Proofs.Settle.booked (positionOf l m slot).side.k (positionOf l m slot).pool (positionOf l m slot).trader =
      if l.side = SIDE_FLAT then 0 else
        max (-(Positions.most : Int)) (min ((l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) /
          (POS_SCALE.toNat * K_SCALE.toNat)) (Positions.most - max m.totalPosPnl.toNat l.posPnl.toNat : Nat)) := by
  have b1 := m.totalPosPnl.toNat_lt
  have b2 := l.posPnl.toNat_lt
  unfold Proofs.Settle.booked accrued positionOf Positions.most
  dsimp only
  by_cases flat : l.side = SIDE_FLAT
  · rw [ite_eq_left flat, ite_eq_left flat, Int.sub_self, Int.mul_zero, Int.zero_ediv]
    omega
  · rw [ite_eq_right flat, ite_eq_right flat]
    generalize (l.rawBasis.toNat : Int) * _ / _ = x
    omega

/-! ### The list -/

variable {len : UInt64} {chk : Query (Fin 2) len.toNat Unit} {dec : State → Scalar State}
  {comp : State → Seen → Place → Scalar Written} {words : Written → LeanSVM.Writes}
  {cap : State → UInt64} {mk : State → LeanSVM.Writes → LeanSVM.Writes}
  {entry : Ptr → SolanaM Unit} {op : UInt8}

/-- The records of the passed markets, in the order in which the markets were passed. -/
def legs (d : Attempt entry op 2) : List Rec.Leg :=
  (d.passed Rec.Market.readBytes).map fun a => positionIn (tableOf d) (recordOf (tableOf d) a.key)

theorem legs_perm {t : ByteArray} {keys : List Pubkey}
    (once : keys.Nodup) (perm : keys.Perm (((List.range 8).map (positionIn t)).filter (·.active ≠ 0) |>.map
      (·.market))) :
    (keys.map fun k => positionIn t (recordOf t k)).Perm (((List.range 8).map (positionIn t)).filter (·.active ≠ 0)) ∧
    ∀ k ∈ keys, (positionIn t (recordOf t k)).market = k := by
  have here : ∀ k ∈ keys, (positionIn t (recordOf t k)).market = k ∧
      positionIn t (recordOf t k) ∈ ((List.range 8).map (positionIn t)).filter (·.active ≠ 0) := by
    intro k member
    obtain ⟨l, listed, isKey⟩ := List.mem_map.mp (perm.mem_iff.mp member)
    obtain ⟨inside, used⟩ := List.mem_filter.mp listed
    obtain ⟨j, lt, rfl⟩ := List.mem_map.mp inside
    unfold recordOf
    cases found : (List.range MAX_LEGS.toNat).find? fun j => (positionIn t j).active != 0 && (positionIn t j).market ==
      k with
    | none =>
      have := List.find?_eq_none.mp found j lt
      simp_all
    | some i =>
      have holds := List.find?_some found
      rw [Bool.and_eq_true] at holds
      refine ⟨beq_iff_eq.mp holds.2,
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, List.mem_of_find?_eq_some found, rfl⟩, ?_⟩⟩
      simpa using holds.1
  refine ⟨?_, fun k member => (here k member).1⟩
  have distinct := perm.nodup_iff.mp once
  have apart := List.Pairwise.of_map _ (fun a b other same => other (congrArg _ same)) distinct
  refine PortfolioAttempt.perm_of_subset apart (fun l member => ?_) ?_
  · have key := perm.mem_iff.mpr (List.mem_map.mpr ⟨l, member, rfl⟩)
    refine List.mem_map.mpr ⟨l.market, key, ?_⟩
    exact same_of_map distinct _ (here _ key).2 _ member (here _ key).1
  · rw [List.length_map, perm.length_eq, List.length_map]

/-- The passed markets are those of my positions, so the call reads exactly my positions. -/
theorem legs_of (d : Attempt entry op 2) (sane : Sane d.c d.pid (d.key 0))
    (pfl : PortfolioOf d.c d.pid (d.key 0) (d.key 1))
    (perm : ((d.passed Rec.Market.readBytes).map (·.key)).Perm ((positions d.c (d.key 1)).map (·.market)))
    (once : ((d.passed Rec.Market.readBytes).map (·.key)).Nodup)
    (up : ((d.passed Rec.Market.readBytes).map fun a => (marketAt d.c a.key).marketId.toNat).Pairwise (· < ·)) :
    mine d = (legs d).map (fun l => positionOf l (marketAt d.c l.market) d.c.slot) ∧
    (legs d).Perm (positions d.c (d.key 1)) ∧ (legs d).Pairwise (fun a b => a.marketId < b.marketId) ∧
    (legs d).map (·.market) = (d.passed Rec.Market.readBytes).map (·.key) := by
  obtain ⟨all, names⟩ := legs_perm once perm
  rw [List.map_map] at all
  have name : ∀ a ∈ d.passed Rec.Market.readBytes, (positionIn (tableOf d) (recordOf (tableOf d) a.key)).market =
    a.key :=
    fun a member => names _ (List.mem_map.mpr ⟨a, member, rfl⟩)
  have markets : (legs d).map (·.market) = (d.passed Rec.Market.readBytes).map (·.key) := by
    unfold legs
    rw [List.map_map]
    exact List.map_congr_left name
  refine ⟨?_, all, ?_, markets⟩
  · unfold mine legs
    rw [List.map_map]
    refine List.map_congr_left fun a member => ?_
    dsimp only [Function.comp_apply]
    rw [positionAt_eq, name a member]
    obtain ⟨m, -, -, rfl⟩ := PortfolioAttempt.mem_passed member
    rfl
  · unfold legs
    rw [List.pairwise_map] at up ⊢
    refine up.imp_of_mem fun {a b} ha hb less => ?_
    have id (a) (ha : a ∈ d.passed Rec.Market.readBytes) :
        (positionIn (tableOf d) (recordOf (tableOf d) a.key)).marketId = (marketAt d.c a.key).marketId := by
      have listed := all.mem_iff.mp (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have := ((sane.2.1 _ pfl).2.2.2 _ listed).2.1
      dsimp only [Function.comp_apply] at this
      rw [this, name a ha]
    rw [id a ha, id b hb]
    exact UInt64.lt_iff_toNat_lt.mpr less

/-- **The call reads exactly my positions**, in ascending market number, each with its market. -/
theorem mine_legs (wf : (Impl.PortfolioWalk.walk len chk dec comp words cap mk).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((Impl.PortfolioWalk.walk len chk dec comp words cap mk).entry getClockSlot) d.c d.metas d.sg d.ix
        d.pid
      d.committed d.calls) (sane : Sane d.c d.pid (d.key 0)) :
    mine d = (legs d).map (fun l => positionOf l (marketAt d.c l.market) d.c.slot) ∧
    (legs d).Perm (positions d.c (d.key 1)) ∧ (legs d).Pairwise (fun a b => a.marketId < b.marketId) ∧
    (legs d).map (·.market) = (d.passed Rec.Market.readBytes).map (·.key) := by
  obtain ⟨facts, -⟩ := PortfolioAttempt.facts wf d ran
  obtain ⟨once, -, -⟩ := (Impl.PortfolioWalk.walk len chk dec comp words cap mk).attempt_each wf d ran
      Rec.Market.readBytes
  exact legs_of d sane facts.pfl (PortfolioAttempt.markets_perm wf d ran sane) once facts.rising

/-- The positions before the `i`-th are the ones in older markets. -/
theorem older_take : ∀ {L : List Rec.Leg}, L.Pairwise (fun a b => a.marketId < b.marketId) → ∀ (i : Nat)
    (hi : i < L.length), L.filter (fun x => x.marketId < L[i].marketId) = L.take i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: L, up, i, hi => by
    rw [List.pairwise_cons] at up
    cases i with
    | zero =>
      refine List.filter_eq_nil_iff.mpr fun x member => ?_
      rw [decide_eq_true_eq, List.getElem_cons_zero, UInt64.lt_iff_toNat_lt]
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.lt_irrefl _
      · exact Nat.lt_asymm (UInt64.lt_iff_toNat_lt.mp (up.1 x later))
    | succ i =>
      have lt := Nat.lt_of_succ_lt_succ hi
      rw [List.getElem_cons_succ, List.filter_cons, ite_eq_left (decide_eq_true (up.1 _ (List.getElem_mem lt))),
        older_take up.2 i lt]
      rfl

theorem older_sum {L P : List Rec.Leg} (perm : L.Perm P) (up : L.Pairwise (fun a b => a.marketId < b.marketId))
    (f : Rec.Leg → Nat) (i : Nat) (hi : i < L.length) :
    ((P.filter fun x => x.marketId < L[i].marketId).map f).sum = ((L.take i).map f).sum := by
  rw [← older_take up i hi]
  exact ((perm.symm.filter _).map f).sum_nat

end Percolator.Core.Proofs.PortfolioLegs
