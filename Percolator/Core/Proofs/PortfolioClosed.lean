import Percolator.Core.Proofs.PortfolioMarkets

/-! # What the markets hold after broke positions were closed -/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioMarkets
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslSubWordAndSize LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Audit Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.Words Percolator.Core.Proofs.PortfolioAttempt Percolator.Core.Proofs.PortfolioBooked
open Percolator.Core.Proofs.ClearPosition (clear_of apart_of)
open Percolator.Core.Impl.PortfolioWalk (Written poolWords sideWords closeBroken)
open Percolator.Core.Proofs.PortfolioWritten (lastClose)

/-! ### The first word of a market: only its status byte is replaced -/

theorem setByte_bytes (w : UInt64) (b : UInt8) : u64ToLeBytes (setByte w 4 b) =
    [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8, b, (w >>> 40).toUInt8,
      (w >>> 48).toUInt8, (w >>> 56).toUInt8] := by
  have mask : (0xFFFFFFFFFFFFFFFF : UInt64) - ((0xFF : UInt64) <<< (8 * 4)) = 0xFFFFFF00FFFFFFFF := by decide
  have shift : (8 * 4 : UInt64) = 32 := by decide
  unfold setByte u64ToLeBytes
  rw [mask, shift]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | (exfalso; omega) | simp

theorem read_bytes (d : ByteArray) : u64ToLeBytes (byteArrayReadU64 d 0) =
    [byteArrayRead d 0, byteArrayRead d 1, byteArrayRead d 2, byteArrayRead d 3, byteArrayRead d 4, byteArrayRead d 5,
      byteArrayRead d 6, byteArrayRead d 7] :=
  u64_bytes d 0

theorem setByte_read (d : ByteArray) (b : UInt8) : u64ToLeBytes (setByte (byteArrayReadU64 d 0) 4 b) =
    [byteArrayRead d 0, byteArrayRead d 1, byteArrayRead d 2, byteArrayRead d 3, b, byteArrayRead d 5,
      byteArrayRead d 6, byteArrayRead d 7] := by
  rw [setByte_bytes]
  have bytes := read_bytes d
  unfold u64ToLeBytes at bytes
  simp only [List.cons.injEq, and_true] at bytes
  obtain ⟨h0, h1, h2, h3, -, h5, h6, h7⟩ := bytes
  rw [h0, h1, h2, h3, h5, h6, h7]

/-- Writing the status that is there already changes nothing. -/
theorem setByte_same (d : ByteArray) : setByte (byteArrayReadU64 d 0) 4 (byteArrayRead d 4) = byteArrayReadU64 d 0 :=
  u64ToLeBytes_injective ((setByte_read d _).trans (read_bytes d).symm)

/-! ### All words -/

/-- The fields that a closing call writes into the market `m`. -/
def puts (w : Written) (st : UInt8) (m : Rec.Market) : List Rec.Market.Put :=
  [.realizedPool w.cash, .crossMarginBuffer w.crossMarginBuffer, .totalPosPnl w.owed, .crossMarginLent w.lent,
    .header st m.reserved m.maxFrontBps, .windDownSlot w.since, .bankruptcyBuffer w.bankruptcyBuffer,
        .activeLegs w.openPositions] ++
  if w.side == SIDE_LONG then [.oiLong w.ownContracts, .rawBasisLong w.ownUnits,
    .oiShort w.otherContracts]
  else [.oiShort w.ownContracts, .rawBasisShort w.ownUnits, .oiLong w.otherContracts]

theorem words_eq {d : ByteArray} (tag : byteArrayReadU32 d 0 = Rec.Market.marker) {w : Written} {st : UInt8}
    (word : w.word0 = setByte (byteArrayReadU64 d 0) 4 st) :
    (poolWords w (sideWords w)).words = (Rec.Market.set (puts w st (Rec.Market.readBytes d))).words := by
  rw [header_word tag] at word
  unfold sideWords puts
  rw [word]
  cases w.side == SIDE_LONG <;> rfl

/-- The market after the call, if the position was long. -/
theorem market_long {d : ByteArray} (size : d.size = Rec.Market.size.toNat)
    (tag : byteArrayReadU32 d 0 = Rec.Market.marker) {w : Written} (side : (w.side == SIDE_LONG) = true) {st : UInt8}
    (word : w.word0 = setByte (byteArrayReadU64 d 0) 4 st) :
    Rec.Market.readBytes (put d (poolWords w (sideWords w)).words) =
      { withPool (Rec.Market.readBytes d) ⟨w.cash, w.crossMarginBuffer, w.owed, w.lent⟩ with
        status := st, windDownSlot := w.since, bankruptcyBuffer := w.bankruptcyBuffer, activeLegs := w.openPositions,
        oiLong := w.ownContracts, rawBasisLong := w.ownUnits, oiShort := w.otherContracts } := by
  refine (set_market size _ (words_eq tag word)).trans ?_
  unfold puts
  rw [side]
  rfl

/-- The market after the call, if the position was short or flat. -/
theorem market_short {d : ByteArray} (size : d.size = Rec.Market.size.toNat)
    (tag : byteArrayReadU32 d 0 = Rec.Market.marker) {w : Written} (side : (w.side == SIDE_LONG) = false) {st : UInt8}
    (word : w.word0 = setByte (byteArrayReadU64 d 0) 4 st) :
    Rec.Market.readBytes (put d (poolWords w (sideWords w)).words) =
      { withPool (Rec.Market.readBytes d) ⟨w.cash, w.crossMarginBuffer, w.owed, w.lent⟩ with
        status := st, windDownSlot := w.since, bankruptcyBuffer := w.bankruptcyBuffer, activeLegs := w.openPositions,
        oiShort := w.ownContracts, rawBasisShort := w.ownUnits, oiLong := w.otherContracts } := by
  refine (set_market size _ (words_eq tag word)).trans ?_
  unfold puts
  rw [side]
  rfl

/-! ### The call -/

/-- The market `m` with the numbers of the position `q`, which is long or not; `status` is given. -/
def withSides (long : Bool) (m : Rec.Market) (q : Position) (status : UInt8) : Rec.Market :=
  let m := { withPool m q.pool with
    status, bankruptcyBuffer := q.rest.bankruptcyBuffer, activeLegs := q.rest.openPositions }
  if long then { m with oiLong := q.side.contracts, rawBasisLong := q.side.units,
                        oiShort := q.rest.contracts }
  else { m with oiShort := q.side.contracts, rawBasisShort := q.side.units,
                oiLong := q.rest.contracts }

/-- The slot that the market keeps after a position was closed in the slot `now`. -/
def since (now : UInt64) (m : Rec.Market) (q : Position) : UInt64 :=
  if m.status == STATUS_ACTIVE && !q.terms.active then now else m.windDownSlot

/-- What the closing call leaves of the market `m` in the slot `now`. `shut` says whether it closed the position, and
    `q` is the position afterwards. -/
def Left (long : Bool) (now : UInt64) (m : Rec.Market) (shut : Bool) (q : Position) (m' : Rec.Market) : Prop :=
  if shut = false then
    m' = withSides long m q m.status
  else m' = { withSides long m q (if q.terms.active then STATUS_ACTIVE else STATUS_WINDDOWN) with
    windDownSlot := since now m q }

variable {entry : Ptr → SolanaM Unit} {op : UInt8}

/-- **What Op 12 computes and what the markets then hold.** The call reads one position for each passed market
    (`mine`). The free money is not more than the debts. `u` are the positions after all debts were paid as far as
    possible; `lastClose` makes `r` of them, and each market holds the numbers that it leaves. -/
theorem close_markets (wf : closeBroken.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok) :
    ∃ w s, ∃ u r : List Position, (settleAll ⟨(portfolioAt d.c (d.key 1)).capital, 0⟩ (mine d)).eval = .ok (w, s) ∧
      w.free.toNat ≤ w.debt.toNat ∧ (∃ left, (payAll w.free s).eval = .ok (left, u)) ∧
      u.length = (d.passed Rec.Market.readBytes).length ∧ r.length = (d.passed Rec.Market.readBytes).length ∧
      ∀ (p : Nat) (lt : p < (d.passed Rec.Market.readBytes).length) (lu : p < u.length) (lr : p < r.length),
        let a := (d.passed Rec.Market.readBytes)[p]
        let l := placeAt (tableOf d) (recordOf (tableOf d) a.key)
        ∃ shut, (lastClose ⟨0, 0, 0, d.c.slot⟩ (seenAt (tableOf d) a.key a.old) l u[p]).eval = .ok (r[p], shut) ∧
          Left (l.side == SIDE_LONG) d.c.slot (marketAt d.c a.key) shut r[p] (marketAt d.after a.key) := by
  obtain ⟨s1, state, settled, free, spare, u, r, first, -, decided, before, -, slots, lengths, length, each⟩ :=
    booked (cap := fun _ => 0) (mk := PortfolioAttempt.markIf (·.c != 0)) payOrClose_turn (fun h => by
      simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
      obtain ⟨_, -, rfl⟩ := h
      rfl) wf d ran ok
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at decided
  obtain ⟨_, broke, is⟩ := decided
  rw [← is] at before
  refine ⟨_, settled, u, r, first, UInt64.le_iff_toNat_le.mp (Portfolio.require_ok broke), ?_, lengths, length,
    fun p lt lu lr => ?_⟩
  · obtain ⟨t, paid, -, same⟩ := (Portfolio.walk_iff first).mp before
    rw [Portfolio.fillLocks_zero, Portfolio.each_pure] at same
    obtain rfl : t = u := Except.ok.inj same
    exact ⟨_, paid⟩
  · obtain ⟨v, ⟨-, ⟨shut, _, last, written⟩, -⟩, -, new⟩ := each p lt lu lr
    obtain ⟨facts, -⟩ := facts (cap := fun _ => 0) (mk := PortfolioAttempt.markIf (·.c != 0)) wf d ran
    have member := List.getElem_mem lt
    have size := (facts.market _ member).1.2.1
    have same : lastClose ⟨0, 0, 0, d.c.slot⟩ = lastClose (state p) := by
      unfold lastClose
      rw [slots p lt]
    refine ⟨shut, same ▸ last, ?_⟩
    generalize (d.passed Rec.Market.readBytes)[p] = a at *
    obtain ⟨m, -, -, isAt⟩ := mem_passed member
    have data := congrArg (fun a : ChainAcct => Rec.Market.readBytes a.data) new
    have old : marketAt d.c a.key = Rec.Market.readBytes a.old.data := by rw [isAt]; rfl
    have now : marketAt d.after a.key = Rec.Market.readBytes a.new.data := by rw [isAt]; rfl
    have fits : a.old.data.size = Rec.Market.size.toNat := by rw [isAt] at size ⊢; exact size
    have tag := (facts.market _ member).1.2.2.1
    replace tag : byteArrayReadU32 a.old.data 0 = Rec.Market.marker := by rw [isAt] at tag ⊢; exact tag
    rw [now, old]
    dsimp only at data
    rw [data, afterWrites_eq]
    obtain ⟨own, units, side⟩ := written.side
    obtain ⟨others, bankruptcyBuffer, legs⟩ := written.rest
    have word := written.status
    have dated := written.since
    rw [slots p lt] at dated
    have pool := written.pool
    change v.word0 = if shut = true then setByte (byteArrayReadU64 a.old.data 0) 4 _
      else byteArrayReadU64 a.old.data 0 at word
    unfold Left
    cases shut
    · rw [ite_eq_left rfl]
      simp only [Bool.false_eq_true, ↓reduceIte] at word
      rw [← setByte_same] at word
      replace dated : v.since = (Rec.Market.readBytes a.old.data).windDownSlot := by
        rw [dated]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rfl
      cases long : (placeAt (tableOf d) (recordOf (tableOf d) a.key)).side == SIDE_LONG
      · rw [market_short fits tag (by rw [side]; exact long) word]
        simp only [withSides, pool, own, units, others, bankruptcyBuffer, legs, dated, Bool.false_eq_true, ↓reduceIte]
        rfl
      · rw [market_long fits tag (by rw [side]; exact long) word]
        simp only [withSides, pool, own, units, others, bankruptcyBuffer, legs, dated, ↓reduceIte]
        rfl
    · rw [ite_eq_right (by decide)]
      simp only [↓reduceIte] at word
      replace dated : v.since = since d.c.slot (Rec.Market.readBytes a.old.data) r[p] := by
        rw [dated]
        simp only [Bool.true_and]
        rfl
      cases long : (placeAt (tableOf d) (recordOf (tableOf d) a.key)).side == SIDE_LONG
      · rw [market_short fits tag (by rw [side]; exact long) word]
        simp only [withSides, pool, own, units, others, bankruptcyBuffer, legs, dated, Bool.false_eq_true, ↓reduceIte]
      · rw [market_long fits tag (by rw [side]; exact long) word]
        simp only [withSides, pool, own, units, others, bankruptcyBuffer, legs, dated, ↓reduceIte]

end Percolator.Core.Proofs.PortfolioMarkets
